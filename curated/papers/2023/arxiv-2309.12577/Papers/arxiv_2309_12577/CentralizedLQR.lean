module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12577.MultiAgentSystem
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Centralized Infinite-Horizon LQR Foundations, Lemma 1, and Lemma 2

Formalizes the centralized LQR prerequisites and Lemmas 1–2 from `Optimal-Consensus0922.tex`
(`arXiv:2309.12577`):

- Paper sign-convention feedback gain `dareFeedbackGain A B R P = -Matrix.lqrGain A B R P`.
- General discrete-time ARE stability criterion `isStabilizingDARE_of_unique_posDef_dare`: any
  unique positive definite DARE solution `P` with `Q.PosSemidef` and `R.PosDef` makes the
  closed-loop matrix `A + B * K` Schur stable (`Matrix.IsStabilizingDARE`).
- Strict positivity coercivity lemma (`exists_pos_mul_dotProduct_le_of_posDef`) and finite-cost
  trajectory decay when `Q.PosDef`.
- Lemma 1 (`lemma1_centralizedErrorControl`): centralized optimal error-feedback controller
  Eqs. (9)–(12) achieving optimal cost
  `e(s)ᵀ P_e e(s)`, closed-loop stability, and multi-agent consensus under Assumption 1.
- Lemma 2 (`lemma2_centralizedStateControl`, `lemma2_centralizedStateControl_completeLaplacian`):
  centralized optimal state-feedback controller Eqs. (33)–(36) achieving optimal cost
  `X(s)ᵀ P X(s)`, closed-loop stability, state regulation to `0`, and consensus.

## Main declarations

- `Papers.arxiv_2309_12577.dareFeedbackGain`,
  `Papers.arxiv_2309_12577.isStabilizingDARE_of_unique_posDef_dare`,
  `Papers.arxiv_2309_12577.isStabilizingDARE_of_posDef_of_posDef_Q`,
  `Papers.arxiv_2309_12577.tendsto_pow_mulVec_zero_of_isSchurStable`.
- `Papers.arxiv_2309_12577.centralizedErrorGain`,
  `Papers.arxiv_2309_12577.closedLoopAgentTrajectory`,
  `Papers.arxiv_2309_12577.lemma1_centralizedErrorControl`,
  `Papers.arxiv_2309_12577.lemma1_centralizedErrorControl_posDef_Q`.
- `Papers.arxiv_2309_12577.stateStageCost`, `Papers.arxiv_2309_12577.stateCost`,
  `Papers.arxiv_2309_12577.centralizedStateGain`,
  `Papers.arxiv_2309_12577.lemma2_centralizedStateControl`,
  `Papers.arxiv_2309_12577.lemma2_centralizedStateControl_completeLaplacian`.

## Source correspondence

- `Optimal-Consensus0922.tex` Section 2.2 Lemma 1 (L720–740, Eqs. (9)–(12)).
- `Optimal-Consensus0922.tex` Section 3.3 Lemma 2 (L1234–1253, Eqs. (33)–(36)).

## Formalization Notes

- In Lemma 1 and Lemma 2, when `Q`
  (resp. `mathcalQ`) is only positive semidefinite rather than positive definite, optimality of
  `u*` holds over stabilizing/admissible trajectories (`e(k) → 0`, resp. `X(k) → 0`), whereas
  unconstrained non-stabilizing controls can achieve strictly lower cost (witnessed in
  `ErrataCounterexamples.lean`). When `Q.PosDef`, finite cost automatically forces `e(k) → 0`.
- Lemma 2 (`L1240`) writes `K = \mathcal{L} \otimes F`, which fails in general and is ill-typed
  for heterogeneous input dimensions; the genuine optimal gain formula Eq. (34) is
  `centralizedStateGain`.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2309_12577

/-! ### Paper feedback gain convention and trajectory shifts -/

section GainAndShift

variable {n m V : Type*}

/-- Paper-sign LQR feedback gain `K = -(R + Bᵀ P B)⁻¹ Bᵀ P A = -Matrix.lqrGain A B R P`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dareFeedbackGain [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix m n ℝ :=
  -Matrix.lqrGain A B R P

/-- Definitional formula for `dareFeedbackGain`. -/
theorem dareFeedbackGain_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    dareFeedbackGain A B R P = -Matrix.lqrGain A B R P := rfl

/-- Entrywise characterization of `dareFeedbackGain`. -/
@[simp]
lemma dareFeedbackGain_apply [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (i : m) (j : n) :
    dareFeedbackGain A B R P i j = -(Matrix.lqrGain A B R P i j) := rfl

/-- Closed-loop matrix identity `A + B * dareFeedbackGain A B R P = A - B * lqrGain A B R P`. -/
theorem add_mul_dareFeedbackGain [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    A + B * dareFeedbackGain A B R P = A - B * Matrix.lqrGain A B R P := by
  rw [dareFeedbackGain_def, Matrix.mul_neg, sub_eq_add_neg]

/-- Time-shift property for `Matrix.controlTrajectory`. -/
theorem controlTrajectory_add [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (s k : ℕ) :
    Matrix.controlTrajectory A B x₀ u (s + k) =
      Matrix.controlTrajectory A B (Matrix.controlTrajectory A B x₀ u s)
        (fun j ↦ u (s + j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, Matrix.controlTrajectory_succ, ih, Matrix.controlTrajectory_succ]

/-- Closed-loop discrete-time multi-agent trajectory generated by a state-feedback law
`u_i(k) = K_vec x(k) i`. -/
@[expose, nolint defsWithUnderscore]
def closedLoopAgentTrajectory [Fintype n] {p : V → Type*} [∀ i, Fintype (p i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (p i) ℝ)
    (K_vec : (V → n → ℝ) → ∀ i : V, p i → ℝ) (x₀ : V → n → ℝ) : ℕ → V → n → ℝ
  | 0 => x₀
  | k + 1 => fun i ↦
      A *ᵥ closedLoopAgentTrajectory A B K_vec x₀ k i +
        B i *ᵥ K_vec (closedLoopAgentTrajectory A B K_vec x₀ k) i

/-- Initial value of `closedLoopAgentTrajectory`. -/
@[simp]
lemma closedLoopAgentTrajectory_zero [Fintype n] {p : V → Type*} [∀ i, Fintype (p i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (p i) ℝ)
    (K_vec : (V → n → ℝ) → ∀ i : V, p i → ℝ) (x₀ : V → n → ℝ) :
    closedLoopAgentTrajectory A B K_vec x₀ 0 = x₀ := rfl

/-- One-step update of `closedLoopAgentTrajectory`. -/
@[simp]
lemma closedLoopAgentTrajectory_succ [Fintype n] {p : V → Type*} [∀ i, Fintype (p i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (p i) ℝ)
    (K_vec : (V → n → ℝ) → ∀ i : V, p i → ℝ) (x₀ : V → n → ℝ) (k : ℕ) (i : V) :
    closedLoopAgentTrajectory A B K_vec x₀ (k + 1) i =
      A *ᵥ closedLoopAgentTrajectory A B K_vec x₀ k i +
        B i *ᵥ K_vec (closedLoopAgentTrajectory A B K_vec x₀ k) i := rfl

/-- `closedLoopAgentTrajectory` coincides with `agentTrajectory` under the induced open-loop
control sequence `u k := K_vec (x k)`. -/
theorem closedLoopAgentTrajectory_eq_agentTrajectory [Fintype n] {p : V → Type*}
    [∀ i, Fintype (p i)] (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (p i) ℝ)
    (K_vec : (V → n → ℝ) → ∀ i : V, p i → ℝ) (x₀ : V → n → ℝ) (k : ℕ) :
    closedLoopAgentTrajectory A B K_vec x₀ k =
      agentTrajectory A B x₀ (fun j ↦ K_vec (closedLoopAgentTrajectory A B K_vec x₀ j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext i α
    rw [closedLoopAgentTrajectory_succ, agentTrajectory_succ, ih]

end GainAndShift

/-! ### Unique positive definite DARE solution implies stabilizing closed-loop -/

section DAREStability

/-- If `A` is Schur stable, then `(A ^ k) *ᵥ x → 0` as `k → ∞` for every vector `x`. -/
theorem tendsto_pow_mulVec_zero_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (x : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ x) atTop (𝓝 0) := by
  simpa only [Function.comp_def, zero_mulVec] using
    ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ x).tendsto 0).comp
      (Matrix.isSchurStable_iff.mp hA)

private lemma re_star_dotProduct_map_ofReal_mulVec {n : Type*} [Fintype n]
    (S : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ ((S.map Complex.ofRealHom) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posSemidef_quad_nonneg_real {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma map_ofReal_mul_matrix {l r s : Type*} [Fintype r]
    (M : Matrix l r ℝ) (N : Matrix r s ℝ) :
    (M * N).map Complex.ofRealHom = M.map Complex.ofRealHom * N.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_transpose {l r : Type*} (M : Matrix l r ℝ) :
    Mᵀ.map Complex.ofRealHom = (M.map Complex.ofRealHom)ᵀ := by
  ext i j; simp

private lemma map_ofReal_mulVec_re_im {l r : Type*} [Fintype r]
    (M : Matrix l r ℝ) (v : r → ℂ) :
    (fun i ↦ ((M.map Complex.ofRealHom *ᵥ v) i).re) = M *ᵥ (fun j ↦ (v j).re) ∧
      (fun i ↦ ((M.map Complex.ofRealHom *ᵥ v) i).im) = M *ᵥ (fun j ↦ (v j).im) := by
  constructor <;>
  · ext i
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

private lemma transpose_mul_vecMulVec_mul {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (p : n → ℝ) :
    Aᵀ * Matrix.vecMulVec p p * A = Matrix.vecMulVec (Aᵀ *ᵥ p) (Aᵀ *ᵥ p) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma transpose_mul_vecMulVec_eq_zero {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (p : n → ℝ) (hp : Bᵀ *ᵥ p = 0) :
    Bᵀ * Matrix.vecMulVec p p = 0 := by
  ext j i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  calc ∑ k : n, B k j * (p k * p i)
      = (∑ k : n, B k j * p k) * p i := by rw [Finset.sum_mul]; simp [mul_assoc]
    _ = (Bᵀ *ᵥ p) j * p i := rfl
    _ = 0 := by rw [hp]; simp

/-- **Unique positive definite DARE solution implies Schur stability**: if `Q ⪰ 0`, `R ≻ 0`,
`P ≻ 0` solves the DARE `riccatiStep A B Q R P = P`, and `P` is the unique positive definite
solution, then `P` is a stabilizing DARE solution (`(A - B * lqrGain A B R P).IsSchurStable`).
-/
theorem isStabilizingDARE_of_unique_posDef_dare {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (huniq : ∀ P' : Matrix n n ℝ, P'.PosDef → Matrix.riccatiStep A B Q R P' = P' → P' = P) :
    Matrix.IsStabilizingDARE A B Q R P := by
  rw [Matrix.isStabilizingDARE_iff]
  refine ⟨hP.posSemidef, hdare, ?_⟩
  rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
  intro z v hv_ne hAv
  let K : Matrix m n ℝ := Matrix.lqrGain A B R P
  let Acl : Matrix n n ℝ := A - B * K
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  let Bℂ : Matrix n m ℂ := B.map Complex.ofRealHom
  let Pℂ : Matrix n n ℂ := P.map Complex.ofRealHom
  let Qℂ : Matrix n n ℂ := Q.map Complex.ofRealHom
  let Kℂ : Matrix m n ℂ := K.map Complex.ofRealHom
  let Aclℂ : Matrix n n ℂ := Acl.map Complex.ofRealHom
  let x : n → ℝ := fun i ↦ (v i).re
  let y : n → ℝ := fun i ↦ (v i).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hxy
    apply hv_ne
    exact funext fun i ↦ Complex.ext (congrFun hxy.1 i) (congrFun hxy.2 i)
  have hPv_pos : 0 < (star v ⬝ᵥ (Pℂ *ᵥ v)).re := by
    rw [re_star_dotProduct_map_ofReal_mulVec]
    rcases hxy_ne with hx | hy
    · exact add_pos_of_pos_of_nonneg
        (by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx)
        (posSemidef_quad_nonneg_real hP.posSemidef y)
    · exact add_pos_of_nonneg_of_pos
        (posSemidef_quad_nonneg_real hP.posSemidef x)
        (by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hy)
  have hAv' : Aclℂ *ᵥ v = z • v := hAv
  have hstein : Matrix.steinLinearMap Acl P = Q + Kᵀ * R * K :=
    Matrix.steinLinearMap_of_dare hQ hR hP.posSemidef hdare
  have hbalance :
      (1 - ‖z‖ ^ 2) * (star v ⬝ᵥ (Pℂ *ᵥ v)).re =
        (x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y)) +
          ((K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) + (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y))) := by
    have hP_eq : P = Aclᵀ * P * Acl + (Q + Kᵀ * R * K) := by
      have h := hstein
      rw [Matrix.steinLinearMap_apply] at h
      exact eq_add_of_sub_eq' h
    have hmap_P : Pℂ = (Aclᵀ * P * Acl).map Complex.ofRealHom +
        (Q + Kᵀ * R * K).map Complex.ofRealHom := by
      conv_lhs => dsimp only [Pℂ]; rw [hP_eq]
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    have hAclPA : (star v ⬝ᵥ (((Aclᵀ * P * Acl).map Complex.ofRealHom) *ᵥ v)).re =
        ‖z‖ ^ 2 * (star v ⬝ᵥ (Pℂ *ᵥ v)).re := by
      have hmap_apa : (Aclᵀ * P * Acl).map Complex.ofRealHom = Aclℂᴴ * Pℂ * Aclℂ := by
        ext i j; simp [Aclℂ, Pℂ, Matrix.mul_apply]
      rw [hmap_apa, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose, star_star]
      rw [hAv', mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
      simp only [RCLike.star_def, smul_eq_mul]
      have hmul : starRingEnd ℂ z * (z * (star v ⬝ᵥ (Pℂ *ᵥ v))) =
          (Complex.normSq z : ℂ) * (star v ⬝ᵥ (Pℂ *ᵥ v)) := by
        rw [← mul_assoc, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj]
      rw [hmul, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
    have hQKR : (star v ⬝ᵥ (((Q + Kᵀ * R * K).map Complex.ofRealHom) *ᵥ v)).re =
        (x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y)) +
          ((K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) + (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y))) := by
      have hmap_sum : (Q + Kᵀ * R * K).map Complex.ofRealHom =
          Qℂ + (Kᵀ * R * K).map Complex.ofRealHom := by
        ext i j; simp only [Qℂ, Matrix.map_apply, Matrix.add_apply, map_add]
      rw [hmap_sum, add_mulVec, dotProduct_add, Complex.add_re,
        re_star_dotProduct_map_ofReal_mulVec Q v,
        re_star_dotProduct_map_ofReal_mulVec (Kᵀ * R * K) v]
      have hKx : x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) = (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec x Kᵀ (R *ᵥ (K *ᵥ x)), vecMul_transpose]
      have hKy : y ⬝ᵥ ((Kᵀ * R * K) *ᵥ y) = (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec y Kᵀ (R *ᵥ (K *ᵥ y)), vecMul_transpose]
      rw [hKx, hKy]
    have hre : (star v ⬝ᵥ (Pℂ *ᵥ v)).re =
        (star v ⬝ᵥ (((Aclᵀ * P * Acl).map Complex.ofRealHom) *ᵥ v)).re +
          (star v ⬝ᵥ (((Q + Kᵀ * R * K).map Complex.ofRealHom) *ᵥ v)).re := by
      conv_lhs => rw [hmap_P]
      simp only [add_mulVec, dotProduct_add, Complex.add_re]
    rw [hAclPA, hQKR] at hre
    linarith
  by_contra! hz_ge
  have hnorm_le : ‖z‖ ≤ 1 := by
    have hrhs_nn : 0 ≤ (x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y)) +
        ((K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) + (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y))) :=
      add_nonneg
        (add_nonneg (posSemidef_quad_nonneg_real hQ x) (posSemidef_quad_nonneg_real hQ y))
        (add_nonneg (posSemidef_quad_nonneg_real hR.posSemidef _)
          (posSemidef_quad_nonneg_real hR.posSemidef _))
    have h1_sub : 0 ≤ 1 - ‖z‖ ^ 2 := by
      nlinarith [hbalance, hrhs_nn, hPv_pos]
    nlinarith [norm_nonneg z]
  have hnorm_eq : ‖z‖ = 1 := le_antisymm hnorm_le hz_ge
  have hz_ne : z ≠ 0 := by intro hz; simp [hz] at hnorm_eq
  have hz_normSq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hnorm_eq, one_pow, ← sq, ← sq] at hns
    exact hns
  have hlhs0 : (1 - ‖z‖ ^ 2) * (star v ⬝ᵥ (Pℂ *ᵥ v)).re = 0 := by
    rw [hnorm_eq]; ring
  have hQ_nn_x := posSemidef_quad_nonneg_real hQ x
  have hQ_nn_y := posSemidef_quad_nonneg_real hQ y
  have hR_nn_x := posSemidef_quad_nonneg_real hR.posSemidef (K *ᵥ x)
  have hR_nn_y := posSemidef_quad_nonneg_real hR.posSemidef (K *ᵥ y)
  have hQx0 : Q *ᵥ x = 0 := hQ.dotProduct_mulVec_zero_iff.mp
    (by simpa only [star_trivial] using (by linarith : x ⬝ᵥ (Q *ᵥ x) = 0))
  have hQy0 : Q *ᵥ y = 0 := hQ.dotProduct_mulVec_zero_iff.mp
    (by simpa only [star_trivial] using (by linarith : y ⬝ᵥ (Q *ᵥ y) = 0))
  have hKx0 : K *ᵥ x = 0 := by
    have hRK : R *ᵥ (K *ᵥ x) = 0 := hR.posSemidef.dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using (by linarith : (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) = 0))
    exact hR.mulVec_injective (by simpa using hRK)
  have hKy0 : K *ᵥ y = 0 := by
    have hRK : R *ᵥ (K *ᵥ y) = 0 := hR.posSemidef.dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using (by linarith : (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y)) = 0))
    exact hR.mulVec_injective (by simpa using hRK)
  have hQℂv : Qℂ *ᵥ v = 0 := by
    ext i
    have h1 := congrFun hQx0 i
    have h2 := congrFun hQy0 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 h2
    simp only [Qℂ, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Pi.zero_apply, Complex.ext_iff, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    exact ⟨by simpa [x] using h1, by simpa [y] using h2⟩
  have hKℂv : Kℂ *ᵥ v = 0 := by
    ext i
    have h1 := congrFun hKx0 i
    have h2 := congrFun hKy0 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 h2
    simp only [Kℂ, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Pi.zero_apply, Complex.ext_iff, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    exact ⟨by simpa [x] using h1, by simpa [y] using h2⟩
  have hAv_orig : Aℂ *ᵥ v = z • v := by
    have hA_eq : Aℂ = Aclℂ + Bℂ * Kℂ := by
      ext i j; simp [Aclℂ, Acl, Aℂ, Bℂ, Kℂ, Matrix.mul_apply]
    rw [hA_eq, add_mulVec, ← mulVec_mulVec, hKℂv, mulVec_zero, add_zero, hAv']
  let w : n → ℂ := Pℂ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw
    have hPx0 : P *ᵥ x = 0 := by
      ext i
      have hre := congrArg Complex.re (congrFun hw i)
      simpa [w, Pℂ, x, Matrix.mulVec, dotProduct, Complex.re_sum] using hre
    have hPy0 : P *ᵥ y = 0 := by
      ext i
      have him := congrArg Complex.im (congrFun hw i)
      simpa [w, Pℂ, y, Matrix.mulVec, dotProduct, Complex.im_sum] using him
    rcases hxy_ne with hx | hy
    · exact hx (hP.mulVec_injective (by simpa using hPx0))
    · exact hy (hP.mulVec_injective (by simpa using hPy0))
  have hAclt_w : Aclℂᵀ *ᵥ w = (star z) • w := by
    have hmap_stein : Pℂ - Aclℂᵀ * Pℂ * Aclℂ = Qℂ + Kℂᵀ * R.map Complex.ofRealHom * Kℂ := by
      have hmap_lhs := congrArg (Matrix.map · Complex.ofRealHom)
        (by simpa [Matrix.steinLinearMap_apply] using hstein)
      ext i j
      have hij := congrFun (congrFun hmap_lhs i) j
      simpa [Pℂ, Aclℂ, Qℂ, Kℂ, Matrix.mul_apply] using hij
    have hw_step : w - z • (Aclℂᵀ *ᵥ w) = 0 := by
      have happ := congrArg (· *ᵥ v) hmap_stein
      rw [sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hAv', mulVec_smul,
        mulVec_smul, add_mulVec, hQℂv, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        hKℂv, mulVec_zero, mulVec_zero, add_zero] at happ
      exact happ
    have hz_star : star z * z = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_eq]
      norm_num
    calc Aclℂᵀ *ᵥ w
        = (star z * z) • (Aclℂᵀ *ᵥ w) := by rw [hz_star, one_smul]
      _ = (star z) • (z • (Aclℂᵀ *ᵥ w)) := (smul_smul (star z) z (Aclℂᵀ *ᵥ w)).symm
      _ = (star z) • w := by conv_lhs => rw [← sub_eq_zero.mp hw_step]
  have hBt_w : Bℂᵀ *ᵥ w = 0 := by
    have hS : IsUnit (Matrix.lqrControlHessian B R P) :=
      (Matrix.posDef_lqrControlHessian B hR hP.posSemidef).isUnit
    have hgain := Matrix.lqrControlHessian_mul_lqrGain A B hS
    have hmap_gain : (Matrix.lqrControlHessian B R P).map Complex.ofRealHom * Kℂ =
        Bℂᵀ * Pℂ * Aℂ := by
      have h := congrArg (Matrix.map · Complex.ofRealHom) hgain
      simpa [Kℂ, map_ofReal_mul_matrix, map_ofReal_transpose, Aℂ, Bℂ, Pℂ] using h
    have happ := congrArg (· *ᵥ v) hmap_gain
    rw [← mulVec_mulVec, hKℂv, mulVec_zero, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, hAv_orig, mulVec_smul, mulVec_smul] at happ
    exact smul_eq_zero.mp happ.symm |>.resolve_left hz_ne
  have hAt_w : Aℂᵀ *ᵥ w = (star z) • w := by
    have hAt_eq : Aℂᵀ = Aclℂᵀ + Kℂᵀ * Bℂᵀ := by
      have h := congrArg (Matrix.map · Complex.ofRealHom)
        (congrArg Matrix.transpose (show A = Acl + B * K by dsimp [Acl]; abel))
      simpa [Aℂ, Aclℂ, Bℂ, Kℂ, Matrix.transpose_add, Matrix.transpose_mul, Matrix.map_add,
        map_ofReal_mul_matrix, map_ofReal_transpose] using h
    rw [hAt_eq, add_mulVec, ← mulVec_mulVec, hBt_w, mulVec_zero, add_zero, hAclt_w]
  let p : n → ℝ := fun i ↦ (w i).re
  let q : n → ℝ := fun i ↦ (w i).im
  have hBtp : Bᵀ *ᵥ p = 0 := by
    have h := (map_ofReal_mulVec_re_im Bᵀ w).1
    have hBt_w' : Bᵀ.map Complex.ofRealHom *ᵥ w = 0 := by
      rwa [map_ofReal_transpose]
    rw [hBt_w'] at h
    ext i
    exact (congrFun h i).symm
  have hBtq : Bᵀ *ᵥ q = 0 := by
    have h := (map_ofReal_mulVec_re_im Bᵀ w).2
    have hBt_w' : Bᵀ.map Complex.ofRealHom *ᵥ w = 0 := by
      rwa [map_ofReal_transpose]
    rw [hBt_w'] at h
    ext i
    exact (congrFun h i).symm
  have hAtp : Aᵀ *ᵥ p = z.re • p + z.im • q := by
    ext i
    have hre := congrArg Complex.re (congrFun hAt_w i)
    have h1 := congrFun (map_ofReal_mulVec_re_im Aᵀ w).1 i
    rw [map_ofReal_transpose] at h1
    simp only [p, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre h1 ⊢
    linarith
  have hAtq : Aᵀ *ᵥ q = -(z.im • p) + z.re • q := by
    ext i
    have him := congrArg Complex.im (congrFun hAt_w i)
    have h2 := congrFun (map_ofReal_mulVec_re_im Aᵀ w).2 i
    rw [map_ofReal_transpose] at h2
    simp only [p, q, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at him h2 ⊢
    linarith
  let M : Matrix n n ℝ := Matrix.vecMulVec p p + Matrix.vecMulVec q q
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_vecMulVec,
      Matrix.transpose_vecMulVec]
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hM_symm) fun u ↦ ?_
    simp only [star_trivial, M, add_mulVec, dotProduct_add]
    have hsq : ∀ r : n → ℝ, u ⬝ᵥ (Matrix.vecMulVec r r *ᵥ u) = (r ⬝ᵥ u) ^ 2 := fun r ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      calc ∑ i : n, u i * ∑ j : n, r i * r j * u j
          = ∑ i : n, u i * (r i * ∑ j : n, r j * u j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : n, r i * u i) * (∑ j : n, r j * u j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [sq]
    rw [hsq p, hsq q]
    positivity
  have hM_ne : M ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    intro hM0
    have h0 : M i₀ i₀ = 0 := congrFun (congrFun hM0 i₀) i₀
    have hpos : 0 < (p i₀) ^ 2 + (q i₀) ^ 2 := by
      by_contra! hle
      have hp0 : p i₀ = 0 := by nlinarith
      have hq0 : q i₀ = 0 := by nlinarith
      exact hi₀ (Complex.ext hp0 hq0)
    have hii : M i₀ i₀ = (p i₀) ^ 2 + (q i₀) ^ 2 := by
      simp [M, Matrix.vecMulVec_apply, sq]
    linarith
  have hBtM : Bᵀ * M = 0 := by
    simp only [M, Matrix.mul_add, transpose_mul_vecMulVec_eq_zero B p hBtp,
      transpose_mul_vecMulVec_eq_zero B q hBtq, add_zero]
  have hMB : M * B = 0 := by
    have h := congrArg Matrix.transpose hBtM
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
      hM_symm.eq] at h
  have hAtMA : Aᵀ * M * A = M := by
    simp only [M, Matrix.mul_add, Matrix.add_mul,
      transpose_mul_vecMulVec_mul A p, transpose_mul_vecMulVec_mul A q, hAtp, hAtq]
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (p i * p j + q i * q j) * hz_normSq
  have hP'_dare : Matrix.riccatiStep A B Q R (P + M) = P + M := by
    have hBtPB : Bᵀ * (P + M) * B = Bᵀ * P * B := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Bᵀ M B, hMB, Matrix.mul_zero, add_zero]
    have hBtPA : Bᵀ * (P + M) * A = Bᵀ * P * A := by
      rw [Matrix.mul_add, Matrix.add_mul, hBtM, Matrix.zero_mul, add_zero]
    have hAtPB : Aᵀ * (P + M) * B = Aᵀ * P * B := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Aᵀ M B, hMB, Matrix.mul_zero, add_zero]
    have hAtPA : Aᵀ * (P + M) * A = Aᵀ * P * A + M := by
      rw [Matrix.mul_add, Matrix.add_mul, hAtMA]
    have hH : Matrix.lqrControlHessian B R (P + M) = Matrix.lqrControlHessian B R P := by
      rw [Matrix.lqrControlHessian_def, Matrix.lqrControlHessian_def, hBtPB]
    rw [Matrix.riccatiStep_def] at hdare
    rw [Matrix.riccatiStep_def, hH, hBtPA, hAtPB, hAtPA]
    calc Q + (Aᵀ * P * A + M) - Aᵀ * P * B * (Matrix.lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A)
        = (Q + Aᵀ * P * A - Aᵀ * P * B * (Matrix.lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A)) +
            M := by abel
      _ = P + M := by rw [hdare]
  have hP'_eq : P + M = P := huniq (P + M) (hP.add_posSemidef hM_psd) hP'_dare
  have hM0 : M = 0 := by simpa using congrArg (· - P) hP'_eq
  exact hM_ne hM0

/-- When `Q.PosDef`, any positive definite DARE solution `P` is automatically stabilizing (even
without a separate uniqueness assumption). -/
theorem isStabilizingDARE_of_posDef_of_posDef_Q {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep A B Q R P = P) :
    Matrix.IsStabilizingDARE A B Q R P := by
  rw [Matrix.isStabilizingDARE_iff]
  refine ⟨hP.posSemidef, hdare, ?_⟩
  have hstein := Matrix.steinLinearMap_of_dare hQ.posSemidef hR hP.posSemidef hdare
  have hRHS : (Q + (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P).PosDef := by
    refine hQ.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same (Matrix.lqrGain A B R P)
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, _, hP, hRHS, hstein⟩

/-- Positive definiteness gives a strict uniform lower quadratic bound
`c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x`. -/
theorem exists_pos_mul_dotProduct_le_of_posDef {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
  classical
  obtain ⟨a, _, ha, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ Q) continuous_const fun _ ↦ hQ
  refine ⟨a, ha, fun x ↦ ?_⟩
  have hx := (hbds () (WithLp.toLp 2 x)).1
  have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hquad : Q.toQuadraticForm' (WithLp.toLp 2 x) = x ⬝ᵥ (Q *ᵥ x) := by
    simp [Matrix.toQuadraticForm'_apply]
  rwa [hnorm, hquad] at hx

/-- If `Q.PosDef`, `R.PosDef`, and the infinite-horizon stage cost is `Summable`, then the state
sequence converges to `0`. -/
theorem tendsto_zero_of_summable_lqrStageCost_of_posDef_Q {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {x : ℕ → n → ℝ} {u : ℕ → m → ℝ}
    (hsum : Summable (fun k : ℕ ↦ x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k))) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_dotProduct_le_of_posDef hQ
  have hstage0 : Tendsto (fun k : ℕ ↦ x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hdot0 : Tendsto (fun k : ℕ ↦ x k ⬝ᵥ x k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ dotProduct_self_star_nonneg (x k)) (fun k ↦ ?_)
      (by simpa using hstage0.const_mul c⁻¹)
    have hRu : 0 ≤ u k ⬝ᵥ (R *ᵥ u k) := posSemidef_quad_nonneg_real hR.posSemidef (u k)
    have hQx : c * (x k ⬝ᵥ x k) ≤ x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k) :=
      (hbound (x k)).trans (le_add_of_nonneg_right hRu)
    calc x k ⬝ᵥ x k = c⁻¹ * (c * (x k ⬝ᵥ x k)) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k)) := by
          gcongr
  rw [tendsto_pi_nhds]
  intro i
  have hsq0 : Tendsto (fun k : ℕ ↦ (x k i) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg (x k i)) (fun k ↦ ?_) hdot0
    have hle : (x k i) ^ 2 ≤ ∑ j : n, (x k j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x k j)) (Finset.mem_univ i)
    simpa [dotProduct, sq] using hle
  have hnorm0 : Tendsto (fun k : ℕ ↦ ‖x k i‖) atTop (𝓝 0) := by
    have hsqrt := hsq0.sqrt
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0

end DAREStability

/-! ### Lemma 1: Centralized optimal control in error form -/

section Lemma1ErrorLQR

variable {V n : Type*} {m : V → Type*}

/-- Centralized error-feedback gain matrix
`K_e = -(R + \bar{B}ᵀ P_e \bar{B})⁻¹ \bar{B}ᵀ P_e \tilde{A}` (Eq. (10)).
-/
@[expose, nolint defsWithUnderscore]
noncomputable def centralizedErrorGain [Fintype V] [DecidableEq V] [Fintype n]
    [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)] (G : Digraph V) [DecidableRel G.Adj]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ) :
    Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ :=
  dareFeedbackGain (tildeAErr G A) (barB G B) (rDiag R) Pe

/-- Definitional formula for `centralizedErrorGain`. -/
theorem centralizedErrorGain_def [Fintype V] [DecidableEq V] [Fintype n]
    [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)] (G : Digraph V) [DecidableRel G.Adj]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ) :
    centralizedErrorGain G A B R Pe =
      dareFeedbackGain (tildeAErr G A) (barB G B) (rDiag R) Pe := rfl

/-- Closed-loop error trajectory under `u*(k) = K_e e(k)` satisfies
`e(k) = (tildeAErr + barB * K_e)^k *ᵥ e(0)`. -/
theorem errorVector_closedLoopAgentTrajectory [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
    (x₀ : V → n → ℝ) (k : ℕ) :
    errorVector G
        (closedLoopAgentTrajectory A B (fun x ↦ unstackInput (Ke *ᵥ errorVector G x)) x₀ k) =
      ((tildeAErr G A + barB G B * Ke) ^ k) *ᵥ errorVector G x₀ := by
  let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun x ↦ unstackInput (Ke *ᵥ errorVector G x)
  induction k with
  | zero => simp
  | succ k ih =>
    have hx_eq := closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ (k + 1)
    have hctrl := errorVector_agentTrajectory_eq_controlTrajectory G A B x₀
      (fun j ↦ K_vec (closedLoopAgentTrajectory A B K_vec x₀ j)) (k + 1)
    rw [hx_eq, hctrl, Matrix.controlTrajectory_succ]
    have hprev := errorVector_agentTrajectory_eq_controlTrajectory G A B x₀
      (fun j ↦ K_vec (closedLoopAgentTrajectory A B K_vec x₀ j)) k
    rw [← closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ k] at hprev
    rw [← hprev]
    have hstack : stackInput (K_vec (closedLoopAgentTrajectory A B K_vec x₀ k)) =
        Ke *ᵥ errorVector G (closedLoopAgentTrajectory A B K_vec x₀ k) := by
      simp [K_vec, stackInput_unstackInput]
    rw [hstack, ih, Matrix.mulVec_mulVec _ (barB G B) Ke, ← Matrix.add_mulVec,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- **Lemma 1 (L720–740)**: Under unique positive definite DARE solution `P_e` of Eq. (11):
1. `IsStabilizingDARE` holds and the closed-loop error matrix `\tilde{A} + \bar{B} K_e` is Schur
   stable.
2. Under the centralized optimal controller `u*(k) = K_e e(k)`, the stage cost is summable with
   infinite-horizon cost `J*(s, ∞) = e(s)ᵀ P_e e(s)` for every `s : ℕ`, and the multi-agent
   system achieves consensus under Assumption 1 (`G.IsStronglyConnected`).
3. For any stabilizing trajectory from `s` with summable cost, `e(s)ᵀ P_e e(s) ≤ J(s, ∞)`, with
   equality iff `u(s + k) = u*(s + k)` along the trajectory. -/
theorem lemma1_centralizedErrorControl [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosDef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe)
    (huniq : ∀ P' : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ,
      P'.PosDef →
      Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) P' = P' →
      P' = Pe) :
    let Ke := centralizedErrorGain G A B R Pe
    let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun x ↦ unstackInput (Ke *ᵥ errorVector G x)
    Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe ∧
      (tildeAErr G A + barB G B * Ke).IsSchurStable ∧
      (∀ (x₀ : V → n → ℝ) (s : ℕ),
        let xstar := closedLoopAgentTrajectory A B K_vec x₀
        let ustar : ℕ → ∀ i : V, m i → ℝ := fun k ↦ K_vec (xstar k)
        HasSum (fun k ↦ consensusStageCost G Q R (xstar (s + k)) (ustar (s + k)))
          (errorVector G (xstar s) ⬝ᵥ (Pe *ᵥ errorVector G (xstar s))) ∧
        consensusCost G Q R xstar ustar s =
          errorVector G (xstar s) ⬝ᵥ (Pe *ᵥ errorVector G (xstar s))) ∧
      (G.IsStronglyConnected → ∀ x₀ : V → n → ℝ,
        AchievesConsensus (closedLoopAgentTrajectory A B K_vec x₀)) ∧
      (∀ (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (s : ℕ),
        Tendsto (fun k ↦ errorVector G (agentTrajectory A B x₀ u (s + k))) atTop (𝓝 0) →
        Summable (fun k ↦
          consensusStageCost G Q R (agentTrajectory A B x₀ u (s + k)) (u (s + k))) →
        errorVector G (agentTrajectory A B x₀ u s) ⬝ᵥ
            (Pe *ᵥ errorVector G (agentTrajectory A B x₀ u s)) ≤
          consensusCost G Q R (agentTrajectory A B x₀ u) u s ∧
          (consensusCost G Q R (agentTrajectory A B x₀ u) u s =
            errorVector G (agentTrajectory A B x₀ u s) ⬝ᵥ
              (Pe *ᵥ errorVector G (agentTrajectory A B x₀ u s)) ↔
            ∀ k : ℕ, u (s + k) = K_vec (agentTrajectory A B x₀ u (s + k)))) := by
  intro Ke K_vec
  have htQ : (tildeQErr G Q).PosSemidef := posSemidef_tildeQ_err G hQ
  have htR : (rDiag R).PosDef := posDef_R_diag hR
  have hstabDARE : Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B)
      (tildeQErr G Q) (rDiag R) Pe :=
    isStabilizingDARE_of_unique_posDef_dare htQ htR hPe hdare huniq
  have hcl_stab : (tildeAErr G A + barB G B * Ke).IsSchurStable := by
    dsimp [Ke, centralizedErrorGain]
    rw [add_mul_dareFeedbackGain]
    exact (Matrix.isStabilizingDARE_iff.mp hstabDARE).2.2
  refine ⟨hstabDARE, hcl_stab, ?_, ?_, ?_⟩
  · intro x₀ s
    dsimp only
    let xstar := closedLoopAgentTrajectory A B K_vec x₀
    let ustar : ℕ → ∀ i : V, m i → ℝ := fun k ↦ K_vec (xstar k)
    have hhs := Matrix.hasSum_stageCost_of_isStabilizingDARE htQ htR hstabDARE
      (errorVector G (xstar s))
    have hA_eq : tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
        (rDiag R) Pe = tildeAErr G A + barB G B * Ke := by
      dsimp only [Ke, centralizedErrorGain]
      rw [add_mul_dareFeedbackGain]
    have htraj_s : ∀ k : ℕ, errorVector G (xstar (s + k)) =
        ((tildeAErr G A + barB G B * Ke) ^ k) *ᵥ errorVector G (xstar s) := fun k ↦ by
      have h1 : errorVector G (xstar (s + k)) =
          Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G x₀)
            (fun j ↦ stackInput (ustar j)) (s + k) := by
        dsimp only [xstar, ustar]
        rw [closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ (s + k),
          errorVector_agentTrajectory_eq_controlTrajectory]
      have h0 : errorVector G (xstar s) =
          Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G x₀)
            (fun j ↦ stackInput (ustar j)) s := by
        dsimp only [xstar, ustar]
        rw [closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ s,
          errorVector_agentTrajectory_eq_controlTrajectory]
      rw [h1, controlTrajectory_add, ← h0]
      induction k with
      | zero => simp
      | succ k ihk =>
        have hk' : errorVector G (xstar (s + k)) =
            Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G x₀)
              (fun j ↦ stackInput (ustar j)) (s + k) := by
          dsimp only [xstar, ustar]
          rw [closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ (s + k),
            errorVector_agentTrajectory_eq_controlTrajectory]
        have hk_val : errorVector G (xstar (s + k)) =
            ((tildeAErr G A + barB G B * Ke) ^ k) *ᵥ errorVector G (xstar s) := by
          rw [hk', controlTrajectory_add, ← h0]
          exact ihk hk'
        rw [Matrix.controlTrajectory_succ, ihk hk']
        have hst : stackInput (ustar (s + k)) = Ke *ᵥ errorVector G (xstar (s + k)) := by
          simp [ustar, K_vec, stackInput_unstackInput]
        rw [hst, hk_val, Matrix.mulVec_mulVec _ (barB G B) Ke, ← Matrix.add_mulVec,
          Matrix.mulVec_mulVec, ← pow_succ']
    have hstage_eq : ∀ k : ℕ,
        consensusStageCost G Q R (xstar (s + k)) (ustar (s + k)) =
          (((tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
            (rDiag R) Pe) ^ k) *ᵥ errorVector G (xstar s)) ⬝ᵥ
            (tildeQErr G Q *ᵥ
              (((tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
                (rDiag R) Pe) ^ k) *ᵥ errorVector G (xstar s))) +
            (-(Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe *ᵥ
              (((tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
                (rDiag R) Pe) ^ k) *ᵥ errorVector G (xstar s)))) ⬝ᵥ
              (rDiag R *ᵥ
                (-(Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe *ᵥ
                  (((tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
                    (rDiag R) Pe) ^ k) *ᵥ errorVector G (xstar s))))) := fun k ↦ by
      rw [consensusStageCost_eq_error_lqrStageCost, hA_eq, ← htraj_s k]
      have hst : stackInput (ustar (s + k)) =
          -(Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe *ᵥ
            errorVector G (xstar (s + k))) := by
        simp only [ustar, K_vec, stackInput_unstackInput, Ke, centralizedErrorGain,
          dareFeedbackGain_def, Matrix.neg_mulVec]
      rw [hst]
    have hhs' := hhs.congr_fun hstage_eq
    exact ⟨hhs', hhs'.tsum_eq⟩
  · intro hG x₀
    refine achievesConsensus_of_isStronglyConnected_of_edge_tendsto hG fun i j hij ↦ ?_
    have herr0 : Tendsto (fun k ↦ errorVector G (closedLoopAgentTrajectory A B K_vec x₀ k))
        atTop (𝓝 0) := by
      have ht := tendsto_pow_mulVec_zero_of_isSchurStable hcl_stab (errorVector G x₀)
      simpa only [K_vec, errorVector_closedLoopAgentTrajectory] using ht
    rw [tendsto_pi_nhds] at herr0 ⊢
    intro α
    simpa [errorVector_apply] using herr0 (⟨(i, j), hij⟩, α)
  · intro x₀ u s hx_lim hsum
    let x := agentTrajectory A B x₀ u
    let u_s : ℕ → (Σ i : V, m i) → ℝ := fun k ↦ stackInput (u (s + k))
    have htraj_s : ∀ k : ℕ, errorVector G (x (s + k)) =
        Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k := by
      intro k
      have hk := errorVector_agentTrajectory_eq_controlTrajectory G A B x₀ u (s + k)
      have hs := errorVector_agentTrajectory_eq_controlTrajectory G A B x₀ u s
      dsimp only [x]
      rw [hk, controlTrajectory_add, ← hs]
    have hlim' : Tendsto (Matrix.controlTrajectory (tildeAErr G A) (barB G B)
        (errorVector G (x s)) u_s) atTop (𝓝 0) :=
      hx_lim.congr fun k ↦ htraj_s k
    have hstage_eq : ∀ k : ℕ, consensusStageCost G Q R (x (s + k)) (u (s + k)) =
        Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k ⬝ᵥ
          (tildeQErr G Q *ᵥ
            Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k) +
          u_s k ⬝ᵥ (rDiag R *ᵥ u_s k) := fun k ↦ by
      rw [consensusStageCost_eq_error_lqrStageCost, ← htraj_s k]
    have hsum' : Summable (fun k ↦
        Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k ⬝ᵥ
          (tildeQErr G Q *ᵥ
            Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k) +
          u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) :=
      hsum.congr hstage_eq
    have hcost_eq : consensusCost G Q R x u s = ∑' k : ℕ,
        (Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k ⬝ᵥ
          (tildeQErr G Q *ᵥ
            Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k) +
          u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) := by
      rw [consensusCost_def]
      exact tsum_congr hstage_eq
    refine ⟨?_, ?_⟩
    · rw [hcost_eq]
      exact Matrix.le_tsum_stageCost_of_isStabilizingDARE htR hstabDARE hlim' hsum'
    · rw [hcost_eq, Matrix.tsum_stageCost_eq_iff_of_isStabilizingDARE htQ htR hstabDARE hlim' hsum']
      constructor
      · intro hu k
        have heq_fb : ∀ j : ℕ, Matrix.controlTrajectory (tildeAErr G A) (barB G B)
            (errorVector G (x s)) u_s j =
            ((tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
              (rDiag R) Pe) ^ j) *ᵥ errorVector G (x s) := fun j ↦ by
          rw [← Matrix.controlTrajectory_closedLoop_feedback (tildeAErr G A) (barB G B)
            (Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe) (errorVector G (x s)) j]
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, ihj, hu j,
              Matrix.controlTrajectory_closedLoop_feedback]
        have huk := hu k
        rw [← heq_fb k, ← htraj_s k] at huk
        have hun : u (s + k) = unstackInput (u_s k) := (unstackInput_stackInput _).symm
        rw [hun, huk]
        dsimp only [x]
        simp [K_vec, Ke, centralizedErrorGain, dareFeedbackGain_def, Matrix.neg_mulVec]
      · intro hu k
        have heq_fb : ∀ j : ℕ, Matrix.controlTrajectory (tildeAErr G A) (barB G B)
            (errorVector G (x s)) u_s j =
            ((tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
              (rDiag R) Pe) ^ j) *ᵥ errorVector G (x s) := fun j ↦ by
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [Matrix.controlTrajectory_succ, ihj]
            have hst : u_s j = -(Matrix.lqrGain (tildeAErr G A) (barB G B) (rDiag R) Pe *ᵥ
                (((tildeAErr G A - barB G B * Matrix.lqrGain (tildeAErr G A) (barB G B)
                  (rDiag R) Pe) ^ j) *ᵥ errorVector G (x s))) := by
              have hjk := hu j
              have hstj : u_s j = stackInput (u (s + j)) := rfl
              rw [hstj, hjk]
              simp only [K_vec, stackInput_unstackInput, Ke, centralizedErrorGain,
                dareFeedbackGain_def, Matrix.neg_mulVec]
              rw [show agentTrajectory A B x₀ u = x from rfl, htraj_s j, ihj]
            rw [hst, Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec _ (barB G B),
              ← Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
        have hjk := hu k
        have hstk : u_s k = stackInput (u (s + k)) := rfl
        rw [hstk, hjk]
        simp only [K_vec, stackInput_unstackInput, Ke, centralizedErrorGain,
          dareFeedbackGain_def, Matrix.neg_mulVec]
        rw [show agentTrajectory A B x₀ u = x from rfl, htraj_s k, heq_fb k]

/-- **Lemma 1 (`Q ≻ 0` unconditional optimality)**: when `Q.PosDef`, any finite-cost control
automatically satisfies `errorVector → 0`, so optimality holds without an explicit convergence
hypothesis or separate uniqueness assumption. -/
theorem lemma1_centralizedErrorControl_posDef_Q [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
    (hQ : Q.PosDef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosDef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe) :
    Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe ∧
      (∀ (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (s : ℕ),
        Summable (fun k ↦
          consensusStageCost G Q R (agentTrajectory A B x₀ u (s + k)) (u (s + k))) →
        errorVector G (agentTrajectory A B x₀ u s) ⬝ᵥ
            (Pe *ᵥ errorVector G (agentTrajectory A B x₀ u s)) ≤
          consensusCost G Q R (agentTrajectory A B x₀ u) u s) := by
  have htQ : (tildeQErr G Q).PosDef := posDef_tildeQ_err G hQ
  have htR : (rDiag R).PosDef := posDef_R_diag hR
  have hstab : Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q)
      (rDiag R) Pe :=
    isStabilizingDARE_of_posDef_of_posDef_Q htQ htR hPe hdare
  refine ⟨hstab, fun x₀ u s hsum ↦ ?_⟩
  let x := agentTrajectory A B x₀ u
  let u_s : ℕ → (Σ i : V, m i) → ℝ := fun k ↦ stackInput (u (s + k))
  have htraj_s : ∀ k : ℕ, errorVector G (x (s + k)) =
      Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k := by
    intro k
    have hk := errorVector_agentTrajectory_eq_controlTrajectory G A B x₀ u (s + k)
    have hs := errorVector_agentTrajectory_eq_controlTrajectory G A B x₀ u s
    dsimp only [x]
    rw [hk, controlTrajectory_add, ← hs]
  have hstage_eq : ∀ k : ℕ, consensusStageCost G Q R (x (s + k)) (u (s + k)) =
      errorVector G (x (s + k)) ⬝ᵥ (tildeQErr G Q *ᵥ errorVector G (x (s + k))) +
        u_s k ⬝ᵥ (rDiag R *ᵥ u_s k) := fun k ↦
    consensusStageCost_eq_error_lqrStageCost G Q R (x (s + k)) (u (s + k))
  have hsum' : Summable (fun k ↦
      errorVector G (x (s + k)) ⬝ᵥ (tildeQErr G Q *ᵥ errorVector G (x (s + k))) +
        u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) := hsum.congr hstage_eq
  have hlim : Tendsto (fun k ↦ errorVector G (x (s + k))) atTop (𝓝 0) :=
    tendsto_zero_of_summable_lqrStageCost_of_posDef_Q htQ htR hsum'
  have hlim' : Tendsto (Matrix.controlTrajectory (tildeAErr G A) (barB G B)
      (errorVector G (x s)) u_s) atTop (𝓝 0) :=
    hlim.congr fun k ↦ htraj_s k
  have hsum'' : Summable (fun k ↦
      Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k ⬝ᵥ
        (tildeQErr G Q *ᵥ
          Matrix.controlTrajectory (tildeAErr G A) (barB G B) (errorVector G (x s)) u_s k) +
        u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) :=
    hsum'.congr fun k ↦ by rw [htraj_s k]
  rw [consensusCost_def]
  rw [tsum_congr fun k ↦ by rw [hstage_eq k, htraj_s k]]
  exact Matrix.le_tsum_stageCost_of_isStabilizingDARE htR hstab hlim' hsum''

end Lemma1ErrorLQR

/-! ### Lemma 2: Centralized optimal control in stacked-state form -/

section Lemma2StateLQR

variable {V n : Type*} {m : V → Type*}

/-- Stacked-state stage cost `Xᵀ Q_state X + ∑ i, u_iᵀ R_i u_i` (Eq. (32)). -/
@[expose, nolint defsWithUnderscore]
def stateStageCost [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (Q_state : Matrix (V × n) (V × n) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) : ℝ :=
  stackState x ⬝ᵥ (Q_state *ᵥ stackState x) + ∑ i : V, u i ⬝ᵥ (R i *ᵥ u i)

/-- Definitional formula for `stateStageCost`. -/
theorem stateStageCost_def [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (Q_state : Matrix (V × n) (V × n) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) :
    stateStageCost Q_state R x u =
      stackState x ⬝ᵥ (Q_state *ᵥ stackState x) + ∑ i : V, u i ⬝ᵥ (R i *ᵥ u i) := rfl

/-- Infinite-horizon stacked-state cost functional
`∑' k, stateStageCost Q_state R (x (s + k)) (u (s + k))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateCost [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (Q_state : Matrix (V × n) (V × n) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : ℕ → V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (s : ℕ) : ℝ :=
  ∑' k : ℕ, stateStageCost Q_state R (x (s + k)) (u (s + k))

/-- Definitional formula for `stateCost`. -/
theorem stateCost_def [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (Q_state : Matrix (V × n) (V × n) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : ℕ → V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (s : ℕ) :
    stateCost Q_state R x u s =
      ∑' k : ℕ, stateStageCost Q_state R (x (s + k)) (u (s + k)) := rfl

/-- Equivalence between `stateStageCost` and the lifted `tildeB`/`rDiag` quadratic stage cost. -/
theorem stateStageCost_eq_lqrStageCost [Fintype V] [DecidableEq V] [Fintype n]
    [∀ i, Fintype (m i)] (Q_state : Matrix (V × n) (V × n) ℝ)
    (R : ∀ i : V, Matrix (m i) (m i) ℝ) (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) :
    stateStageCost Q_state R x u =
      stackState x ⬝ᵥ (Q_state *ᵥ stackState x) +
        stackInput u ⬝ᵥ (rDiag R *ᵥ stackInput u) := by
  rw [stateStageCost_def, dotProduct_R_diag_mulVec]
  simp

/-- Exact equality `stateStageCost (unweightedGraphStateCost G Q) R = consensusStageCost G Q R`
when `Q` is symmetric. -/
theorem stateStageCost_unweightedGraphStateCost_eq_consensusStageCost [Fintype V] [DecidableEq V]
    [Fintype n] [∀ i, Fintype (m i)] (G : Digraph V) [DecidableRel G.Adj]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) :
    stateStageCost (unweightedGraphStateCost G Q) R x u = consensusStageCost G Q R x u := by
  rw [stateStageCost_def, consensusStageCost_eq_nested_sum,
    sum_neighbor_error_quad_eq_unweightedGraphStateCost G hQ x]

/-- Centralized state-feedback gain matrix
`K = -(R + \tilde{B}ᵀ P \tilde{B})⁻¹ \tilde{B}ᵀ P \tilde{A}` (Eq. (34)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def centralizedStateGain [Fintype V] [DecidableEq V] [Fintype n]
    [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (R : ∀ i : V, Matrix (m i) (m i) ℝ) (P : Matrix (V × n) (V × n) ℝ) :
    Matrix (Σ i : V, m i) (V × n) ℝ :=
  dareFeedbackGain (tildeAState A) (tildeB B) (rDiag R) P

/-- Definitional formula for `centralizedStateGain`. -/
theorem centralizedStateGain_def [Fintype V] [DecidableEq V] [Fintype n] [∀ i, Fintype (m i)]
    [DecidableEq (Σ i, m i)] (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (R : ∀ i : V, Matrix (m i) (m i) ℝ) (P : Matrix (V × n) (V × n) ℝ) :
    centralizedStateGain A B R P =
      dareFeedbackGain (tildeAState A) (tildeB B) (rDiag R) P := rfl

/-- Closed-loop stacked state trajectory under `u*(k) = K X(k)` satisfies
`X(k) = (tildeAState + tildeB * K)^k *ᵥ X(0)`. -/
theorem stackState_closedLoopAgentTrajectory [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (K : Matrix (Σ i : V, m i) (V × n) ℝ) (x₀ : V → n → ℝ) (k : ℕ) :
    stackState
        (closedLoopAgentTrajectory A B (fun x ↦ unstackInput (K *ᵥ stackState x)) x₀ k) =
      ((tildeAState A + tildeB B * K) ^ k) *ᵥ stackState x₀ := by
  let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun x ↦ unstackInput (K *ᵥ stackState x)
  induction k with
  | zero => simp
  | succ k ih =>
    have hx_eq := closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ (k + 1)
    have hctrl := stackState_agentTrajectory_eq_controlTrajectory A B x₀
      (fun j ↦ K_vec (closedLoopAgentTrajectory A B K_vec x₀ j)) (k + 1)
    rw [hx_eq, hctrl, Matrix.controlTrajectory_succ]
    have hprev := stackState_agentTrajectory_eq_controlTrajectory A B x₀
      (fun j ↦ K_vec (closedLoopAgentTrajectory A B K_vec x₀ j)) k
    rw [← closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ k] at hprev
    rw [← hprev]
    have hstack : stackInput (K_vec (closedLoopAgentTrajectory A B K_vec x₀ k)) =
        K *ᵥ stackState (closedLoopAgentTrajectory A B K_vec x₀ k) := by
      simp [K_vec, stackInput_unstackInput]
    rw [hstack, ih, Matrix.mulVec_mulVec _ (tildeB B) K, ← Matrix.add_mulVec,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- **Lemma 2 (L1234–1253)**: Under unique positive definite DARE
solution `P` of Eq. (35) with `Q_state.PosSemidef`:
1. `IsStabilizingDARE` holds and `\tilde{A} + \tilde{B} K` is Schur stable.
2. Under `u*(k) = K X(k)`, `stateCost Q_state R x* u* s = X(s)ᵀ P X(s)`, all agent states
   converge to `0`, and hence the system achieves consensus.
3. For any stabilizing trajectory from `s` with summable cost, `X(s)ᵀ P X(s) ≤ J(s, ∞)`, with
   equality iff `u(s + k) = u*(s + k)`. -/
theorem lemma2_centralizedStateControl [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    {Q_state : Matrix (V × n) (V × n) ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {P : Matrix (V × n) (V × n) ℝ}
    (hQs : Q_state.PosSemidef) (hR : ∀ i, (R i).PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep (tildeAState A) (tildeB B) Q_state (rDiag R) P = P)
    (huniq : ∀ P' : Matrix (V × n) (V × n) ℝ, P'.PosDef →
      Matrix.riccatiStep (tildeAState A) (tildeB B) Q_state (rDiag R) P' = P' → P' = P) :
    let K := centralizedStateGain A B R P
    let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun x ↦ unstackInput (K *ᵥ stackState x)
    Matrix.IsStabilizingDARE (tildeAState A) (tildeB B) Q_state (rDiag R) P ∧
      (tildeAState A + tildeB B * K).IsSchurStable ∧
      (∀ (x₀ : V → n → ℝ) (s : ℕ),
        let xstar := closedLoopAgentTrajectory A B K_vec x₀
        let ustar : ℕ → ∀ i : V, m i → ℝ := fun k ↦ K_vec (xstar k)
        HasSum (fun k ↦ stateStageCost Q_state R (xstar (s + k)) (ustar (s + k)))
          (stackState (xstar s) ⬝ᵥ (P *ᵥ stackState (xstar s))) ∧
        stateCost Q_state R xstar ustar s =
          stackState (xstar s) ⬝ᵥ (P *ᵥ stackState (xstar s))) ∧
      (∀ (x₀ : V → n → ℝ) (i : V),
        Tendsto (fun k ↦ closedLoopAgentTrajectory A B K_vec x₀ k i) atTop (𝓝 0)) ∧
      (∀ x₀ : V → n → ℝ, AchievesConsensus (closedLoopAgentTrajectory A B K_vec x₀)) ∧
      (∀ (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (s : ℕ),
        Tendsto (fun k ↦ stackState (agentTrajectory A B x₀ u (s + k))) atTop (𝓝 0) →
        Summable (fun k ↦
          stateStageCost Q_state R (agentTrajectory A B x₀ u (s + k)) (u (s + k))) →
        stackState (agentTrajectory A B x₀ u s) ⬝ᵥ
            (P *ᵥ stackState (agentTrajectory A B x₀ u s)) ≤
          stateCost Q_state R (agentTrajectory A B x₀ u) u s ∧
          (stateCost Q_state R (agentTrajectory A B x₀ u) u s =
            stackState (agentTrajectory A B x₀ u s) ⬝ᵥ
              (P *ᵥ stackState (agentTrajectory A B x₀ u s)) ↔
            ∀ k : ℕ, u (s + k) = K_vec (agentTrajectory A B x₀ u (s + k)))) := by
  intro K K_vec
  have htR : (rDiag R).PosDef := posDef_R_diag hR
  have hstabDARE : Matrix.IsStabilizingDARE (tildeAState A) (tildeB B) Q_state (rDiag R) P :=
    isStabilizingDARE_of_unique_posDef_dare hQs htR hP hdare huniq
  have hcl_stab : (tildeAState A + tildeB B * K).IsSchurStable := by
    dsimp [K, centralizedStateGain]
    rw [add_mul_dareFeedbackGain]
    exact (Matrix.isStabilizingDARE_iff.mp hstabDARE).2.2
  have hzero : ∀ (x₀ : V → n → ℝ) (i : V),
      Tendsto (fun k ↦ closedLoopAgentTrajectory A B K_vec x₀ k i) atTop (𝓝 0) := by
    intro x₀ i
    have hX0 : Tendsto (fun k ↦ stackState (closedLoopAgentTrajectory A B K_vec x₀ k))
        atTop (𝓝 0) := by
      have ht := tendsto_pow_mulVec_zero_of_isSchurStable hcl_stab (stackState x₀)
      simpa only [K_vec, stackState_closedLoopAgentTrajectory] using ht
    rw [tendsto_pi_nhds] at hX0 ⊢
    intro α
    simpa [stackState_apply] using hX0 (i, α)
  refine ⟨hstabDARE, hcl_stab, ?_, hzero, ?_, ?_⟩
  · intro x₀ s
    dsimp only
    let xstar := closedLoopAgentTrajectory A B K_vec x₀
    let ustar : ℕ → ∀ i : V, m i → ℝ := fun k ↦ K_vec (xstar k)
    have hhs := Matrix.hasSum_stageCost_of_isStabilizingDARE hQs htR hstabDARE
      (stackState (xstar s))
    have hA_eq : tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
        (rDiag R) P = tildeAState A + tildeB B * K := by
      dsimp only [K, centralizedStateGain]
      rw [add_mul_dareFeedbackGain]
    have htraj_s : ∀ k : ℕ, stackState (xstar (s + k)) =
        ((tildeAState A + tildeB B * K) ^ k) *ᵥ stackState (xstar s) := fun k ↦ by
      have h1 : stackState (xstar (s + k)) =
          Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState x₀)
            (fun j ↦ stackInput (ustar j)) (s + k) := by
        dsimp only [xstar, ustar]
        rw [closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ (s + k),
          stackState_agentTrajectory_eq_controlTrajectory]
      have h0 : stackState (xstar s) =
          Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState x₀)
            (fun j ↦ stackInput (ustar j)) s := by
        dsimp only [xstar, ustar]
        rw [closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ s,
          stackState_agentTrajectory_eq_controlTrajectory]
      rw [h1, controlTrajectory_add, ← h0]
      induction k with
      | zero => simp
      | succ k ihk =>
        have hk' : stackState (xstar (s + k)) =
            Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState x₀)
              (fun j ↦ stackInput (ustar j)) (s + k) := by
          dsimp only [xstar, ustar]
          rw [closedLoopAgentTrajectory_eq_agentTrajectory A B K_vec x₀ (s + k),
            stackState_agentTrajectory_eq_controlTrajectory]
        have hk_val : stackState (xstar (s + k)) =
            ((tildeAState A + tildeB B * K) ^ k) *ᵥ stackState (xstar s) := by
          rw [hk', controlTrajectory_add, ← h0]
          exact ihk hk'
        rw [Matrix.controlTrajectory_succ, ihk hk']
        have hst : stackInput (ustar (s + k)) = K *ᵥ stackState (xstar (s + k)) := by
          simp [ustar, K_vec, stackInput_unstackInput]
        rw [hst, hk_val, Matrix.mulVec_mulVec _ (tildeB B) K, ← Matrix.add_mulVec,
          Matrix.mulVec_mulVec, ← pow_succ']
    have hstage_eq : ∀ k : ℕ,
        stateStageCost Q_state R (xstar (s + k)) (ustar (s + k)) =
          (((tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
            (rDiag R) P) ^ k) *ᵥ stackState (xstar s)) ⬝ᵥ
            (Q_state *ᵥ
              (((tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
                (rDiag R) P) ^ k) *ᵥ stackState (xstar s))) +
            (-(Matrix.lqrGain (tildeAState A) (tildeB B) (rDiag R) P *ᵥ
              (((tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
                (rDiag R) P) ^ k) *ᵥ stackState (xstar s)))) ⬝ᵥ
              (rDiag R *ᵥ
                (-(Matrix.lqrGain (tildeAState A) (tildeB B) (rDiag R) P *ᵥ
                  (((tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
                    (rDiag R) P) ^ k) *ᵥ stackState (xstar s))))) := fun k ↦ by
      rw [stateStageCost_eq_lqrStageCost, hA_eq, ← htraj_s k]
      have hst : stackInput (ustar (s + k)) =
          -(Matrix.lqrGain (tildeAState A) (tildeB B) (rDiag R) P *ᵥ
            stackState (xstar (s + k))) := by
        simp only [ustar, K_vec, stackInput_unstackInput, K, centralizedStateGain,
          dareFeedbackGain_def, Matrix.neg_mulVec]
      rw [hst]
    have hhs' := hhs.congr_fun hstage_eq
    exact ⟨hhs', hhs'.tsum_eq⟩
  · intro x₀
    exact achievesConsensus_of_tendsto_zero (hzero x₀)
  · intro x₀ u s hx_lim hsum
    let x := agentTrajectory A B x₀ u
    let u_s : ℕ → (Σ i : V, m i) → ℝ := fun k ↦ stackInput (u (s + k))
    have htraj_s : ∀ k : ℕ, stackState (x (s + k)) =
        Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s k := by
      intro k
      have hk := stackState_agentTrajectory_eq_controlTrajectory A B x₀ u (s + k)
      have hs := stackState_agentTrajectory_eq_controlTrajectory A B x₀ u s
      dsimp only [x]
      rw [hk, controlTrajectory_add, ← hs]
    have hlim' : Tendsto (Matrix.controlTrajectory (tildeAState A) (tildeB B)
        (stackState (x s)) u_s) atTop (𝓝 0) :=
      hx_lim.congr fun k ↦ htraj_s k
    have hstage_eq : ∀ k : ℕ, stateStageCost Q_state R (x (s + k)) (u (s + k)) =
        Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s k ⬝ᵥ
          (Q_state *ᵥ
            Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s k) +
          u_s k ⬝ᵥ (rDiag R *ᵥ u_s k) := fun k ↦ by
      rw [stateStageCost_eq_lqrStageCost, ← htraj_s k]
    have hsum' : Summable (fun k ↦
        Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s k ⬝ᵥ
          (Q_state *ᵥ
            Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s k) +
          u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) :=
      hsum.congr hstage_eq
    have hcost_eq : stateCost Q_state R x u s = ∑' k : ℕ,
        (Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s k ⬝ᵥ
          (Q_state *ᵥ
            Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s k) +
          u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) := by
      rw [stateCost_def]
      exact tsum_congr hstage_eq
    refine ⟨?_, ?_⟩
    · rw [hcost_eq]
      exact Matrix.le_tsum_stageCost_of_isStabilizingDARE htR hstabDARE hlim' hsum'
    · rw [hcost_eq, Matrix.tsum_stageCost_eq_iff_of_isStabilizingDARE hQs htR hstabDARE hlim' hsum']
      constructor
      · intro hu k
        have heq_fb : ∀ j : ℕ, Matrix.controlTrajectory (tildeAState A) (tildeB B)
            (stackState (x s)) u_s j =
            ((tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
              (rDiag R) P) ^ j) *ᵥ stackState (x s) := fun j ↦ by
          rw [← Matrix.controlTrajectory_closedLoop_feedback (tildeAState A) (tildeB B)
            (Matrix.lqrGain (tildeAState A) (tildeB B) (rDiag R) P) (stackState (x s)) j]
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, ihj, hu j,
              Matrix.controlTrajectory_closedLoop_feedback]
        have huk := hu k
        rw [← heq_fb k, ← htraj_s k] at huk
        have hun : u (s + k) = unstackInput (u_s k) := (unstackInput_stackInput _).symm
        rw [hun, huk]
        dsimp only [x]
        simp [K_vec, K, centralizedStateGain, dareFeedbackGain_def, Matrix.neg_mulVec]
      · intro hu k
        have heq_fb : ∀ j : ℕ, Matrix.controlTrajectory (tildeAState A) (tildeB B)
            (stackState (x s)) u_s j =
            ((tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
              (rDiag R) P) ^ j) *ᵥ stackState (x s) := fun j ↦ by
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [Matrix.controlTrajectory_succ, ihj]
            have hst : u_s j = -(Matrix.lqrGain (tildeAState A) (tildeB B) (rDiag R) P *ᵥ
                (((tildeAState A - tildeB B * Matrix.lqrGain (tildeAState A) (tildeB B)
                  (rDiag R) P) ^ j) *ᵥ stackState (x s))) := by
              have hjk := hu j
              have hstj : u_s j = stackInput (u (s + j)) := rfl
              rw [hstj, hjk]
              simp only [K_vec, stackInput_unstackInput, K, centralizedStateGain,
                dareFeedbackGain_def, Matrix.neg_mulVec]
              rw [show agentTrajectory A B x₀ u = x from rfl, htraj_s j, ihj]
            rw [hst, Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec _ (tildeB B),
              ← Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
        have hjk := hu k
        have hstk : u_s k = stackInput (u (s + k)) := rfl
        rw [hstk, hjk]
        simp only [K_vec, stackInput_unstackInput, K, centralizedStateGain,
          dareFeedbackGain_def, Matrix.neg_mulVec]
        rw [show agentTrajectory A B x₀ u = x from rfl, htraj_s k, heq_fb k]

/-- **Lemma 2 specialization to `completeLaplacianCost Q`** (Eq. (32)).
-/
theorem lemma2_centralizedStateControl_completeLaplacian [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {P : Matrix (V × n) (V × n) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := V) Q) (rDiag R) P = P)
    (huniq : ∀ P' : Matrix (V × n) (V × n) ℝ, P'.PosDef →
      Matrix.riccatiStep (tildeAState A) (tildeB B)
        (completeLaplacianCost (V := V) Q) (rDiag R) P' = P' → P' = P) :
    let K := centralizedStateGain A B R P
    let K_vec : (V → n → ℝ) → ∀ i : V, m i → ℝ := fun x ↦ unstackInput (K *ᵥ stackState x)
    Matrix.IsStabilizingDARE (tildeAState A) (tildeB B)
        (completeLaplacianCost (V := V) Q) (rDiag R) P ∧
      (tildeAState A + tildeB B * K).IsSchurStable ∧
      (∀ (x₀ : V → n → ℝ) (s : ℕ),
        let xstar := closedLoopAgentTrajectory A B K_vec x₀
        let ustar : ℕ → ∀ i : V, m i → ℝ := fun k ↦ K_vec (xstar k)
        stateCost (completeLaplacianCost (V := V) Q) R xstar ustar s =
          stackState (xstar s) ⬝ᵥ (P *ᵥ stackState (xstar s))) ∧
      (∀ x₀ : V → n → ℝ, AchievesConsensus (closedLoopAgentTrajectory A B K_vec x₀)) := by
  intro K K_vec
  have h1 := lemma2_centralizedStateControl A B (posSemidef_completeLaplacianCost hQ)
    hR hP hdare huniq
  refine ⟨h1.1, h1.2.1, fun x₀ s ↦ (h1.2.2.1 x₀ s).2, h1.2.2.2.2.1⟩

end Lemma2StateLQR

end Papers.arxiv_2309_12577
