module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Aren Karapetyan,
   Yueshan Li, Efe C. Balta, John Lygeros, "Predictive Linear Online Tracking for Unknown
   Targets", arXiv:2402.10036 (v1), https://arxiv.org/abs/2402.10036. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10036.Algorithms
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Autoregressive Companion Dynamics, Perturbation Lemma C.3, and Examples C.1–C.2

Formalization of Appendix C (`sections/appendices/proofs.tex`, lines 1–150) of `arXiv:2402.10036v1`:
companion state-space dynamics (`\eqref{app_eq:state_space_exosystem}`), mixed Frobenius–operator
norm bounds and transition norm bound $\|\Phi_{t+j|t}\| \le \sqrt{p} \max(M, 1)$, Perturbation
Lemma C.3 in both Frobenius and operator norms, ARX reduction, and
Examples C.1–C.2.

## Formalization Notes

In `proofs.tex` lines 124–128, 139, and 147, the variation bound writes $\sum_{j=2}^k \|S_{t+j}
- S_{t+j-1}\|$, omitting the leading $j = k + 1$ boundary term ($S_{t+k+1} - S_{t+k}$, the sole
summand for $k = 1$). Keeping all $k$ terms still visits each $\|S_m - S_{m-1}\|_F$ at most $k$
times, so $V_T^k \le \sqrt{p} k^2 \tilde{M}^2 V_T$ holds unchanged for all $k \in \mathbb{N}$.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_10036

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Companion State-Space Realization and Multi-Step Dynamics -/

/-- Squared Euclidean norm of the stacked regressor $z_t$ splits across the $p$ past lags. -/
theorem arRegressor_euclidNorm_sq {n : Type*} [Fintype n] (p : ℕ) (r : ℤ → n → ℝ) (t : ℤ) :
    euclidNorm (arRegressor p r t) ^ 2 = ∑ j : Fin p, euclidNorm (r (t - (j : ℤ))) ^ 2 := by
  simp only [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, arRegressor_apply]

/-- Under `HasBoundedTarget D_r p T r`, $\|z_t\| \le \sqrt{p} D_r$ for $-1 \le t \le T$. -/
theorem arRegressor_euclidNorm_le {n : Type*} [Fintype n] {D_r : ℝ} {p T : ℕ}
    {r : ℤ → n → ℝ} (hr : HasBoundedTarget D_r p T r) {t : ℤ}
    (ht_lo : -1 ≤ t) (ht_hi : t ≤ (T : ℤ)) :
    euclidNorm (arRegressor p r t) ≤ Real.sqrt (p : ℝ) * D_r := by
  obtain ⟨hDr, hr_bd⟩ := hasBoundedTarget_iff.mp hr
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hDr)).mp ?_
  rw [arRegressor_euclidNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact (Finset.sum_le_sum fun _ _ ↦
    pow_le_pow_left₀ (euclidNorm_nonneg _) (hr_bd _ (by omega) (by omega)) 2).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private lemma arOutputMatrix_transpose_mul_eq {n β : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p × n) β ℝ) :
    (arOutputMatrix p n)ᵀ * M = Matrix.of fun i b ↦ M (⟨0, hp⟩, i) b := by
  ext i b; simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply,
    arOutputMatrix_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨0, hp⟩]; · simp
  · exact fun j _ hj ↦ by simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Output readout $\mathcal{B}^\top z_t = r_t$ (`\eqref{app_eq:state_space_exosystem}`). -/
theorem arOutputMatrix_transpose_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (hp : 0 < p) (r : ℤ → n → ℝ) (t : ℤ) :
    (arOutputMatrix p n)ᵀ *ᵥ arRegressor p r t = r t := by
  ext i; simp only [mulVec, dotProduct, Fintype.sum_prod_type, transpose_apply,
    arOutputMatrix_apply, arRegressor_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨0, hp⟩]; · simp
  · exact fun j _ hj ↦ by simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma arOutputMatrix_transpose_mul_arStateMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (hp : 0 < p) (S : Matrix n (Fin p × n) ℝ) :
    (arOutputMatrix p n)ᵀ * arStateMatrix S = S := by
  rw [arOutputMatrix_transpose_mul_eq hp]; ext; simp

private lemma arOutputMatrix_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (hp : 0 < p) : (arOutputMatrix p n)ᵀ * arOutputMatrix p n = (1 : Matrix n n ℝ) := by
  rw [arOutputMatrix_transpose_mul_eq hp]; ext; simp [Matrix.one_apply]

private lemma l2_opNorm_le_of_mulVec_sq_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : β → ℝ, ∑ i : α, (A *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ j : β, x j ^ 2) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  have hx : (toEuclideanLin A x).ofLp = A *ᵥ x.ofLp := rfl
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', hx,
    Real.norm_eq_abs, sq_abs]
  exact h x.ofLp

private lemma l2_opNorm_transpose {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← (by ext; simp : Mᴴ = Mᵀ), Matrix.l2_opNorm_conjTranspose]

/-- The output selection matrix $\mathcal{B}$ has Euclidean operator norm at most $1$. -/
theorem arOutputMatrix_opNorm_le_one (p : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    ‖arOutputMatrix p n‖ ≤ 1 := by
  refine l2_opNorm_le_of_mulVec_sq_le (arOutputMatrix p n) zero_le_one fun x ↦ ?_
  rw [one_pow, one_mul, Fintype.sum_prod_type]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [Finset.sum_eq_single ⟨0, hp⟩]
    · exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by simp [mulVec, dotProduct])
    · exact fun j _ hj ↦ by simp [mulVec, dotProduct, show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The transposed output matrix $\mathcal{B}^\top$ has Euclidean operator norm at most $1$. -/
theorem arOutputMatrix_transpose_opNorm_le_one (p : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    ‖(arOutputMatrix p n)ᵀ‖ ≤ 1 := by
  rw [l2_opNorm_transpose]; exact arOutputMatrix_opNorm_le_one p n

private lemma shift_prod_eq_iff {n : Type*} {p : ℕ} {j : Fin p} (hj : 0 < (j : ℕ)) (i : n)
    (m : Fin p × n) : ((m.1 : ℕ) + 1 = (j : ℕ) ∧ i = m.2) ↔ m = (⟨(j : ℕ) - 1, by omega⟩, i) := by
  rcases m with ⟨_, _⟩; simp only [Prod.mk.injEq, Fin.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩⟩

/-- Companion state recursion $z_{t+1} = \mathcal{A}(S) z_t$
(`\eqref{app_eq:state_space_exosystem}`). -/
theorem arStateMatrix_mulVec_arRegressor {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} {S : Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} {t : ℤ}
    (h : r (t + 1) = S *ᵥ arRegressor p r t) :
    arStateMatrix S *ᵥ arRegressor p r t = arRegressor p r (t + 1) := by
  ext ⟨j, i⟩; rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · rw [show (arStateMatrix S *ᵥ arRegressor p r t) (j, i) = (S *ᵥ arRegressor p r t) i by
      simp [mulVec, dotProduct, hj0], ← congrFun h i, arRegressor_apply, hj0]; simp
  · simp only [mulVec, dotProduct, arStateMatrix_apply, Nat.ne_of_gt hjpos, ↓reduceIte,
      shift_prod_eq_iff hjpos i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      arRegressor_apply]
    exact congrArg (fun s ↦ r s i) (by omega)

/-- Every full-horizon AR trajectory is an AR trajectory on $0 \le t < T$. -/
theorem IsFullARTrajectory.isARTrajectory {n : Type*} [Fintype n] {p T : ℕ}
    {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    (hr : IsFullARTrajectory p T S r) : IsARTrajectory p T S r := by
  rw [isFullARTrajectory_iff] at hr; rw [isARTrajectory_iff]
  exact fun t ht ↦ by simpa using hr (t + 1) (by omega)

/-- Semigroup property $\Phi_{t+a+b|t} = \Phi_{t+a+b|t+a} \Phi_{t+a|t}$ of `arTransition`. -/
theorem arTransition_add {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) (a b : ℕ) :
    arTransition p S t (a + b) = arTransition p S (t + (a : ℤ)) b * arTransition p S t a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, arTransition_succ, ih, arTransition_succ, Matrix.mul_assoc,
      show (t + ((a + b : ℕ) : ℤ) + 1).toNat = (t + (a : ℤ) + (b : ℤ) + 1).toNat by omega]

/-- Multi-step companion propagation $z_{t+k} = \Phi_{t+k|t} z_t$ under `IsARTrajectory`. -/
theorem arTransition_mulVec_arRegressor {n : Type*} [Fintype n] [DecidableEq n]
    {p T : ℕ} {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    (hr : IsARTrajectory p T S r) {t k : ℕ} (hk : t + k ≤ T) :
    arTransition p S (t : ℤ) k *ᵥ arRegressor p r (t : ℤ) =
      arRegressor p r ((t : ℤ) + (k : ℤ)) := by
  rw [isARTrajectory_iff] at hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : r (((t : ℤ) + (k : ℤ)) + 1) =
        S (t + k + 1) *ᵥ arRegressor p r ((t : ℤ) + (k : ℤ)) := by
      simpa [Nat.cast_add, add_assoc] using hr (t + k) (by omega)
    rw [arTransition_succ, show ((t : ℤ) + (k : ℤ) + 1).toNat = t + k + 1 by omega,
      ← mulVec_mulVec, ih (by omega), arStateMatrix_mulVec_arRegressor hstep]
    exact congrArg (arRegressor p r) (by omega)

/-- Multi-step companion propagation $z_{t+k} = \Phi_{t+k|t} z_t$ under `IsFullARTrajectory`. -/
theorem arTransition_mulVec_arRegressor_full {n : Type*} [Fintype n] [DecidableEq n]
    {p T : ℕ} {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    (hr : IsFullARTrajectory p T S r) {t : ℤ} (ht : -1 ≤ t) {k : ℕ}
    (hk : t + (k : ℤ) ≤ (T : ℤ)) :
    arTransition p S t k *ᵥ arRegressor p r t = arRegressor p r (t + (k : ℤ)) := by
  rw [isFullARTrajectory_iff] at hr
  induction k with
  | zero => simp
  | succ k ih =>
    let m : ℕ := (t + (k : ℤ) + 1).toNat
    have hstep : r ((t + (k : ℤ)) + 1) = S m *ᵥ arRegressor p r (t + (k : ℤ)) := by
      have hrm := hr m (by omega)
      rwa [Int.toNat_of_nonneg (show 0 ≤ t + (k : ℤ) + 1 by omega), add_sub_cancel_right] at hrm
    rw [arTransition_succ, ← mulVec_mulVec, ih (by omega), arStateMatrix_mulVec_arRegressor hstep]
    exact congrArg (arRegressor p r) (by omega)

/-- Multi-step output prediction $r_{t+k} = S_{t+k|t} z_t$ under `IsARTrajectory`
(`proofs.tex:99`). -/
theorem multiStepMatrix_mulVec_arRegressor {n : Type*} [Fintype n] [DecidableEq n]
    {p T : ℕ} (hp : 0 < p) {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    (hr : IsARTrajectory p T S r) {t : ℤ} (ht : 0 ≤ t) {k : ℕ} (hk : t + (k : ℤ) ≤ (T : ℤ)) :
    multiStepMatrix p S t k *ᵥ arRegressor p r t = r (t + (k : ℤ)) := by
  rw [multiStepMatrix_def, ← mulVec_mulVec, ← Int.toNat_of_nonneg ht,
    arTransition_mulVec_arRegressor hr (by omega), arOutputMatrix_transpose_mulVec hp]

/-- Multi-step output prediction $r_{t+k} = S_{t+k|t} z_t$ under `IsFullARTrajectory`. -/
theorem multiStepMatrix_mulVec_arRegressor_full {n : Type*} [Fintype n] [DecidableEq n]
    {p T : ℕ} (hp : 0 < p) {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    (hr : IsFullARTrajectory p T S r) {t : ℤ} (ht : -1 ≤ t) {k : ℕ} (hk : t + (k : ℤ) ≤ (T : ℤ)) :
    multiStepMatrix p S t k *ᵥ arRegressor p r t = r (t + (k : ℤ)) := by
  rw [multiStepMatrix_def, ← mulVec_mulVec,
    arTransition_mulVec_arRegressor_full hr ht hk, arOutputMatrix_transpose_mulVec hp]

/-- One-step consistency $S_{t+1|t} = S_{t+1}$ (`formulation.tex:22`). -/
theorem multiStepMatrix_one {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (hp : 0 < p) (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) :
    multiStepMatrix p S t 1 = S (t + 1).toNat := by
  simp [multiStepMatrix_def, arOutputMatrix_transpose_mul_arStateMatrix hp]

/-! ### 2. Mixed Frobenius–Operator Submultiplicativity and Transition Norm Bounds -/

/-- Entrywise sum-of-squares formula $\|M\|_F^2 = \sum_{i, j} M_{ij}^2$ for `frobNorm`. -/
theorem frobNorm_sq_eq_sum {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobNorm M ^ 2 = ∑ i : α, ∑ j : β, M i j ^ 2 := by
  rw [frobNorm_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Transpose invariance $\|M^\top\|_F = \|M\|_F$ of `frobNorm`. -/
@[simp]
theorem frobNorm_transpose {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobNorm Mᵀ = frobNorm M :=
  (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp
    (by rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, Finset.sum_comm]; rfl)

private lemma frobNorm_sum_le {ι α β : Type*} [Fintype α] [Fintype β]
    (s : Finset ι) (f : ι → Matrix α β ℝ) : frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  simp_rw [frobNorm_def]
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := α) (n := β) (α := ℝ)
  exact norm_sum_le s f

/-- Euclidean operator-norm bound $\|A v\| \le \|A\| \|v\|$ in terms of `euclidNorm`. -/
theorem euclidNorm_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : β → ℝ) : euclidNorm (A *ᵥ x) ≤ ‖A‖ * euclidNorm x := by
  rw [euclidNorm_def, euclidNorm_def]; exact A.l2_opNorm_mulVec (WithLp.toLp 2 x)

/-- The Euclidean operator norm is bounded by the Frobenius norm: $\|M\| \le \|M\|_F$. -/
theorem opNorm_le_frobNorm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) : ‖M‖ ≤ frobNorm M := by
  refine l2_opNorm_le_of_mulVec_sq_le M (frobNorm_nonneg M) fun x ↦ ?_
  rw [frobNorm_sq_eq_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  let u : EuclideanSpace ℝ β := WithLp.toLp 2 (M i)
  let v : EuclideanSpace ℝ β := WithLp.toLp 2 x
  have hsq : (@inner ℝ _ _ u v) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← sq_abs (@inner ℝ _ _ u v), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  have hin : @inner ℝ _ _ u v = (M *ᵥ x) i := by
    simp only [u, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rwa [hin, show ‖u‖ ^ 2 = ∑ j : β, M i j ^ 2 by
      simp [u, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs],
    show ‖v‖ ^ 2 = ∑ j : β, x j ^ 2 by
      simp [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]] at hsq

/-- Left-operator / right-Frobenius submultiplicativity $\|A B\|_F \le \|A\| \|B\|_F$. -/
theorem frobNorm_mul_le_opNorm_mul_frobNorm {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    frobNorm (A * B) ≤ ‖A‖ * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (norm_nonneg A) (frobNorm_nonneg B))).mp ?_
  rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum]
  refine Finset.sum_comm.le.trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_comm]))
  rw [show ∑ i : α, (A * B) i k ^ 2 = euclidNorm (A *ᵥ fun j ↦ B j k) ^ 2 by
      rw [euclidNorm_sq]; simp [Matrix.mul_apply, mulVec, dotProduct, sq],
    show ∑ j : β, B j k ^ 2 = euclidNorm (fun j ↦ B j k) ^ 2 by
      rw [euclidNorm_sq, dotProduct]; simp [sq], ← mul_pow]
  exact pow_le_pow_left₀ (euclidNorm_nonneg _) (euclidNorm_mulVec_le A _) 2

/-- Left-Frobenius / right-operator submultiplicativity $\|B C\|_F \le \|B\|_F \|C\|$. -/
theorem frobNorm_mul_le_frobNorm_mul_opNorm {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq γ] (B : Matrix α β ℝ) (C : Matrix β γ ℝ) :
    frobNorm (B * C) ≤ frobNorm B * ‖C‖ := by
  classical
  rw [← frobNorm_transpose, transpose_mul]
  exact (frobNorm_mul_le_opNorm_mul_frobNorm Cᵀ Bᵀ).trans_eq
    (by rw [l2_opNorm_transpose, frobNorm_transpose, mul_comm])

/-- Two-sided operator / middle-Frobenius bound $\|A B C\|_F \le \|A\| \|B\|_F \|C\|$. -/
theorem frobNorm_mul_mul_le {α β γ δ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [Fintype δ] [DecidableEq δ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (C : Matrix γ δ ℝ) :
    frobNorm (A * B * C) ≤ ‖A‖ * frobNorm B * ‖C‖ :=
  (frobNorm_mul_le_frobNorm_mul_opNorm (A * B) C).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_le_opNorm_mul_frobNorm A B) (norm_nonneg C))

/-- Companion difference identity $\mathcal{A}(S_1) - \mathcal{A}(S_2) = \mathcal{B}(S_1 - S_2)$. -/
theorem arStateMatrix_sub_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (S₁ S₂ : Matrix n (Fin p × n) ℝ) :
    arStateMatrix S₁ - arStateMatrix S₂ = arOutputMatrix p n * (S₁ - S₂) := by
  ext ⟨j, i⟩ ki'; by_cases hj0 : (j : ℕ) = 0 <;> simp [Matrix.mul_apply, hj0]

/-- Companion Frobenius bound $\|\mathcal{A}(S_1) - \mathcal{A}(S_2)\|_F \le \|S_1 - S_2\|_F$. -/
theorem arStateMatrix_sub_frobNorm_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (S₁ S₂ : Matrix n (Fin p × n) ℝ) :
    frobNorm (arStateMatrix S₁ - arStateMatrix S₂) ≤ frobNorm (S₁ - S₂) := by
  rw [arStateMatrix_sub_eq]
  exact (frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (arOutputMatrix_opNorm_le_one p n) (frobNorm_nonneg _)).trans_eq
      (one_mul _))

private lemma sub_eq_arOutputMatrix_transpose_mul_sub {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (hp : 0 < p) (S₁ S₂ : Matrix n (Fin p × n) ℝ) :
    S₁ - S₂ = (arOutputMatrix p n)ᵀ * (arStateMatrix S₁ - arStateMatrix S₂) := by
  rw [arStateMatrix_sub_eq, ← Matrix.mul_assoc, arOutputMatrix_transpose_mul_self hp,
    Matrix.one_mul]

/-- Exact companion Frobenius perturbation identity for $p > 0$ (`proofs.tex:137-139`). -/
theorem arStateMatrix_sub_frobNorm_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (hp : 0 < p) (S₁ S₂ : Matrix n (Fin p × n) ℝ) :
    frobNorm (arStateMatrix S₁ - arStateMatrix S₂) = frobNorm (S₁ - S₂) :=
  le_antisymm (arStateMatrix_sub_frobNorm_le S₁ S₂)
    ((congrArg frobNorm (sub_eq_arOutputMatrix_transpose_mul_sub hp S₁ S₂)).le.trans
      ((frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (arOutputMatrix_transpose_opNorm_le_one p n)
          (frobNorm_nonneg _)).trans_eq (one_mul _))))

/-- Exact companion operator-norm perturbation identity for $p > 0$ (`proofs.tex:137-139`). -/
theorem arStateMatrix_sub_opNorm_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (hp : 0 < p) (S₁ S₂ : Matrix n (Fin p × n) ℝ) :
    ‖arStateMatrix S₁ - arStateMatrix S₂‖ = ‖S₁ - S₂‖ := by
  refine le_antisymm ?_ ?_
  · rw [arStateMatrix_sub_eq]; exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_right (arOutputMatrix_opNorm_le_one p n) (norm_nonneg _)).trans_eq
        (one_mul _))
  · exact (congrArg norm (sub_eq_arOutputMatrix_transpose_mul_sub hp S₁ S₂)).le.trans
      ((Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (arOutputMatrix_transpose_opNorm_le_one p n)
          (norm_nonneg _)).trans_eq (one_mul _)))

/-- Explicit row-block structure of $\Phi_{t+j|t}$ (`proofs.tex:141`). -/
theorem arTransition_row_block_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) (j : ℕ) (r_idx : Fin p) (i : n) (ki' : Fin p × n) :
    arTransition p S t j (r_idx, i) ki' =
      if (r_idx : ℕ) < j then multiStepMatrix p S t (j - (r_idx : ℕ)) i ki'
      else if (ki'.1 : ℕ) = (r_idx : ℕ) - j ∧ ki'.2 = i then 1 else 0 := by
  induction j generalizing r_idx with
  | zero =>
    simp only [arTransition_zero, Matrix.one_apply, Prod.ext_iff, Fin.ext_iff,
      Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, eq_comm]
  | succ j ih =>
    have hp : 0 < p := Nat.zero_lt_of_lt r_idx.isLt
    rcases Nat.eq_zero_or_pos (r_idx : ℕ) with hr0 | hrpos
    · simp only [show (r_idx : ℕ) < j + 1 by omega, ↓reduceIte,
        show j + 1 - (r_idx : ℕ) = j + 1 by omega, multiStepMatrix_def]
      rw [arTransition_succ, ← Matrix.mul_assoc, arOutputMatrix_transpose_mul_arStateMatrix hp]
      simp [Matrix.mul_apply, hr0]
    · simp only [arTransition_succ, Matrix.mul_apply, arStateMatrix_apply, Nat.ne_of_gt hrpos,
        ↓reduceIte, shift_prod_eq_iff hrpos i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ih ⟨(r_idx : ℕ) - 1, by omega⟩]
      by_cases hlt : (r_idx : ℕ) < j + 1
      · simp [hlt, show (r_idx : ℕ) - 1 < j by omega,
          show j - ((r_idx : ℕ) - 1) = j + 1 - (r_idx : ℕ) by omega]
      · simp [hlt, show ¬ ((r_idx : ℕ) - 1 < j) by omega,
          show (r_idx : ℕ) - 1 - j = (r_idx : ℕ) - (j + 1) by omega]

/-- Uniform operator-norm bound $\|\Phi_{t+j|t}\| \le \sqrt{p} \max(M, 1)$ (`proofs.tex:144`). -/
theorem arTransition_opNorm_le {n : Type*} [Fintype n] [DecidableEq n] {p T : ℕ} {M : ℝ}
    {S : ℕ → Matrix n (Fin p × n) ℝ} (hS : HasBoundedMultiStep p M T S)
    {t : ℤ} (ht : -1 ≤ t) {j : ℕ} (hj : t + (j : ℤ) ≤ (T : ℤ)) :
    ‖arTransition p S t j‖ ≤ Real.sqrt (p : ℝ) * max M 1 := by
  obtain ⟨_, hS_bd⟩ := hasBoundedMultiStep_iff.mp hS
  have hM1 : (0 : ℝ) ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
  refine l2_opNorm_le_of_mulVec_sq_le _ (mul_nonneg (Real.sqrt_nonneg _) hM1) fun x ↦ ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Fintype.sum_prod_type]
  have hx_eq : ∑ ki' : Fin p × n, x ki' ^ 2 = euclidNorm x ^ 2 := by
    rw [euclidNorm_sq, dotProduct]; simp only [sq]
  refine (Finset.sum_le_sum fun r_idx _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
  by_cases hlt : (r_idx : ℕ) < j
  · have hrow : ∀ i : n, (arTransition p S t j *ᵥ x) (r_idx, i) =
        (multiStepMatrix p S t (j - (r_idx : ℕ)) *ᵥ x) i := fun i ↦ by
      simp [mulVec, dotProduct, arTransition_row_block_eq, hlt]
    have hnorm_le : ‖multiStepMatrix p S t (j - (r_idx : ℕ))‖ ≤ max M 1 :=
      (mem_boundedOpBall_iff.mp
        (hS_bd t ht (by omega) (j - (r_idx : ℕ)) (by omega) (by omega))).trans (le_max_left M 1)
    have hvec := (euclidNorm_mulVec_le (multiStepMatrix p S t (j - (r_idx : ℕ))) x).trans
      (mul_le_mul_of_nonneg_right hnorm_le (euclidNorm_nonneg x))
    rw [show ∑ i : n, (arTransition p S t j *ᵥ x) (r_idx, i) ^ 2 =
        euclidNorm (multiStepMatrix p S t (j - (r_idx : ℕ)) *ᵥ x) ^ 2 by
      rw [euclidNorm_sq, dotProduct]; simp only [hrow, sq], hx_eq, ← mul_pow]
    exact pow_le_pow_left₀ (euclidNorm_nonneg _) hvec 2
  · let r_shift : Fin p := ⟨(r_idx : ℕ) - j, by omega⟩
    have hrow : ∀ i : n, (arTransition p S t j *ᵥ x) (r_idx, i) = x (r_shift, i) := fun i ↦ by
      have hiff : ∀ ki' : Fin p × n,
          ((ki'.1 : ℕ) = (r_idx : ℕ) - j ∧ ki'.2 = i) ↔ ki' = (r_shift, i) :=
        fun ⟨_, _⟩ ↦ by simp only [Prod.mk.injEq, Fin.ext_iff, r_shift]
      simp [mulVec, dotProduct, arTransition_row_block_eq, hlt, hiff]
    have hslice : ∑ i : n, x (r_shift, i) ^ 2 ≤ ∑ ki' : Fin p × n, x ki' ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun r' : Fin p ↦ ∑ i : n, x (r', i) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r_shift)
    simp only [hrow]
    exact hslice.trans ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [le_max_right M 1]) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-! ### 3. Perturbation Analysis: Lemma C.3 -/

private lemma sum_range_add_shift_le {N M : ℕ} (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (d : ℕ) (hd : N + d ≤ M) : ∑ i ∈ Finset.range N, f (i + d) ≤ ∑ m ∈ Finset.range M, f m := by
  rw [show ∑ i ∈ Finset.range N, f (i + d) =
    ∑ m ∈ (Finset.range N).map ⟨fun i ↦ i + d, fun _ _ h ↦ Nat.add_right_cancel h⟩, f m by
      rw [Finset.sum_map]; rfl]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ hf m)
  rcases Finset.mem_map.mp hm with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi ⊢; change i + d < M; omega

/-- Operator-norm $k$-step path length is bounded by the $k$-step Frobenius path length. -/
theorem multiStepPathLengthOp_le_frob {n : Type*} [Fintype n] [DecidableEq n]
    (p k T : ℕ) (S : ℕ → Matrix n (Fin p × n) ℝ) :
    multiStepPathLengthOp p k T S ≤ multiStepPathLengthFrob p k T S := by
  rw [multiStepPathLengthOp_def, multiStepPathLengthFrob_def]
  by_cases h1 : k = 0 ∨ T < 2 * k
  · simp only [h1, ↓reduceIte]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  · have h2 : ¬ (k = 0 ∨ T + 1 < 2 * k) := by omega
    simp only [h1, h2, ↓reduceIte]; push Not at h1 h2
    have hbij : ∑ t ∈ Finset.Icc k (T - k),
          ‖multiStepMatrix p S (t : ℤ) k - multiStepMatrix p S ((t : ℤ) - (k : ℤ)) k‖ =
        ∑ s ∈ Finset.Ico 1 (T + 2 - 2 * k), ‖multiStepMatrix p S ((k - 1 + s : ℕ) : ℤ) k -
            multiStepMatrix p S (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) k‖ := by
      refine Finset.sum_nbij (fun t ↦ t + 1 - k) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc, Finset.mem_Ico] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂; dsimp at heq; omega
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_Ico, Set.mem_image, Finset.mem_Icc] at hs ⊢
        exact ⟨k - 1 + s, ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Icc] at ht; rw [show k - 1 + (t + 1 - k) = t by omega]
    rw [hbij]
    exact (Finset.sum_le_sum fun _ _ ↦ opNorm_le_frobNorm _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2) (fun _ _ _ ↦ frobNorm_nonneg _))

/-- **Frobenius Perturbation Bound** (strengthened Frobenius form of Lemma C.3): $V_{T,F}^k \le
\sqrt{p} k^2 \max(M, 1)^2 V_T$. -/
theorem multiStepPathLengthFrob_le {n : Type*} [Fintype n] [DecidableEq n]
    {p T : ℕ} {M : ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    (hS : HasBoundedMultiStep p M T S) (k : ℕ) :
    multiStepPathLengthFrob p k T S ≤
      Real.sqrt (p : ℝ) * (k : ℝ) ^ 2 * max M 1 ^ 2 * dynamicsPathLength T S := by
  obtain ⟨_, hS_bd⟩ := hasBoundedMultiStep_iff.mp hS
  have hVT_nonneg : 0 ≤ dynamicsPathLength T S := by
    rw [dynamicsPathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  rw [multiStepPathLengthFrob_def]; split_ifs with htriv
  · positivity
  · push Not at htriv
    have hk : 1 ≤ k := Nat.pos_of_ne_zero htriv.1
    have hTk : 2 * k ≤ T + 1 := htriv.2
    let Δ : ℕ → ℝ := fun u ↦
      frobNorm (multiStepMatrix p S (u : ℤ) k - multiStepMatrix p S ((u : ℤ) - 1) k)
    have hstep1 : ∑ s ∈ Finset.range (T + 2 - 2 * k),
          frobNorm (multiStepMatrix p S ((k - 1 + s : ℕ) : ℤ) k -
            multiStepMatrix p S (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) k) ≤
        (k : ℝ) * ∑ u ∈ Finset.range (T + 1 - k), Δ u := by
      have hterm : ∀ s : ℕ, frobNorm (multiStepMatrix p S ((k - 1 + s : ℕ) : ℤ) k -
            multiStepMatrix p S (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) k) ≤
          ∑ m ∈ Finset.range k, Δ (s + m) := fun s ↦ by
        let f : ℕ → Matrix n (Fin p × n) ℝ := fun m ↦ multiStepMatrix p S ((s : ℤ) - 1 + (m : ℤ)) k
        rw [← (congrArg (fun z ↦ multiStepMatrix p S z k) (by omega) :
              f k = multiStepMatrix p S ((k - 1 + s : ℕ) : ℤ) k),
          ← (congrArg (fun z ↦ multiStepMatrix p S z k) (by omega) :
              f 0 = multiStepMatrix p S (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) k),
          ← Finset.sum_range_sub f k]
        refine (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ le_of_eq ?_)
        dsimp only [f, Δ]
        rw [show (s : ℤ) - 1 + ((m + 1 : ℕ) : ℤ) = ((s + m : ℕ) : ℤ) by omega,
          show (s : ℤ) - 1 + (m : ℤ) = ((s + m : ℕ) : ℤ) - 1 by omega]
      refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans ?_
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun m hm ↦ sum_range_add_shift_le (M := T + 1 - k) Δ
        (fun _ ↦ frobNorm_nonneg _) m (by rw [Finset.mem_range] at hm; omega)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hΔ_bound : ∀ u ∈ Finset.range (T + 1 - k), Δ u ≤ Real.sqrt (p : ℝ) * max M 1 ^ 2 *
          ∑ j ∈ Finset.range k, frobNorm (S (u + j + 1) - S (u + j)) := by
      intro u hu; rw [Finset.mem_range] at hu
      let H : ℕ → Matrix (Fin p × n) (Fin p × n) ℝ := fun j ↦
        arTransition p S ((u : ℤ) + (j : ℤ)) (k - j) * arTransition p S ((u : ℤ) - 1) j
      have htel : H 0 - H k = ∑ j ∈ Finset.range k, (H j - H (j + 1)) := by
        simpa [sub_eq_add_neg, add_comm] using (Finset.sum_range_sub (fun j ↦ -H j) k).symm
      have hdiff_eq : multiStepMatrix p S (u : ℤ) k - multiStepMatrix p S ((u : ℤ) - 1) k =
          ∑ j ∈ Finset.range k, (arOutputMatrix p n)ᵀ * (H j - H (j + 1)) := by
        rw [multiStepMatrix_def, multiStepMatrix_def, ← Matrix.mul_sub,
          ← (by simp [H] : H 0 = arTransition p S (u : ℤ) k),
          ← (by simp [H] : H k = arTransition p S ((u : ℤ) - 1) k), htel, Matrix.mul_sum]
      dsimp only [Δ]; rw [hdiff_eq, Finset.mul_sum]
      refine (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      have hHj : H j - H (j + 1) = arTransition p S ((u : ℤ) + (j : ℤ) + 1) (k - 1 - j) *
            (arStateMatrix (S (u + j + 1)) - arStateMatrix (S (u + j))) *
            arTransition p S ((u : ℤ) - 1) j := by
        have hsplit : arTransition p S ((u : ℤ) + (j : ℤ)) (1 + (k - 1 - j)) =
            arTransition p S ((u : ℤ) + (j : ℤ) + 1) (k - 1 - j) *
              arTransition p S ((u : ℤ) + (j : ℤ)) 1 := by
          simpa using arTransition_add p S ((u : ℤ) + (j : ℤ)) 1 (k - 1 - j)
        have h1 : arTransition p S ((u : ℤ) + (j : ℤ)) 1 = arStateMatrix (S (u + j + 1)) := by
          rw [arTransition_succ, arTransition_zero, Matrix.mul_one]
          exact congrArg (fun m ↦ arStateMatrix (S m)) (by omega)
        have h2 : arTransition p S ((u : ℤ) - 1) (j + 1) =
            arStateMatrix (S (u + j)) * arTransition p S ((u : ℤ) - 1) j := by
          rw [arTransition_succ, show ((u : ℤ) - 1 + (j : ℤ) + 1).toNat = u + j by omega]
        dsimp only [H]; rw [show k - j = 1 + (k - 1 - j) by omega, hsplit, h1, h2,
          show (u : ℤ) + ((j + 1 : ℕ) : ℤ) = (u : ℤ) + (j : ℤ) + 1 by omega,
          show k - (j + 1) = k - 1 - j by omega, ← Matrix.mul_assoc, ← Matrix.sub_mul,
          ← Matrix.mul_sub]
      let L := (arOutputMatrix p n)ᵀ * arTransition p S ((u : ℤ) + (j : ℤ) + 1) (k - 1 - j)
      have hL : ‖L‖ ≤ max M 1 := by
        rcases Nat.eq_zero_or_pos (k - 1 - j) with h0 | hpos
        · rw [show L = (arOutputMatrix p n)ᵀ by simp [L, h0]]
          exact (arOutputMatrix_transpose_opNorm_le_one p n).trans (le_max_right M 1)
        · rw [show L = multiStepMatrix p S ((u : ℤ) + (j : ℤ) + 1) (k - 1 - j) from
            (multiStepMatrix_def _ _ _ _).symm]
          exact (mem_boundedOpBall_iff.mp (hS_bd ((u : ℤ) + (j : ℤ) + 1) (by omega) (by omega)
            (k - 1 - j) hpos (by omega))).trans (le_max_left M 1)
      have hM_mid := arStateMatrix_sub_frobNorm_le (S (u + j + 1)) (S (u + j))
      have hR := arTransition_opNorm_le hS (t := (u : ℤ) - 1) (j := j) (by omega) (by omega)
      have hM1 : (0 : ℝ) ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
      rw [show (arOutputMatrix p n)ᵀ * (H j - H (j + 1)) =
        L * (arStateMatrix (S (u + j + 1)) - arStateMatrix (S (u + j))) *
          arTransition p S ((u : ℤ) - 1) j by rw [hHj]; simp only [L, Matrix.mul_assoc]]
      exact (frobNorm_mul_mul_le _ _ _).trans
        ((mul_le_mul (mul_le_mul hL hM_mid (frobNorm_nonneg _) hM1) hR
          (norm_nonneg _) (mul_nonneg hM1 (frobNorm_nonneg _))).trans_eq (by ring))
    have hstep3 : ∑ u ∈ Finset.range (T + 1 - k), Δ u ≤
        Real.sqrt (p : ℝ) * max M 1 ^ 2 * ((k : ℝ) * dynamicsPathLength T S) := by
      refine (Finset.sum_le_sum hΔ_bound).trans ?_; rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [dynamicsPathLength_def]
      exact sum_range_add_shift_le (fun m ↦ frobNorm (S (m + 1) - S m))
        (fun _ ↦ frobNorm_nonneg _) j (by rw [Finset.mem_range] at hj; omega)
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg k)).trans_eq (by ring))

/-- **Lemma C.3 (`\label{app_lem:perturbation}`, `proofs.tex:110-150`)**: under
`HasBoundedMultiStep p M T S`, $V_T^k \le \sqrt{p} k^2 \max(M, 1)^2 V_T$ for $k \in \mathbb{N}$. -/
theorem multiStepPathLengthOp_le {n : Type*} [Fintype n] [DecidableEq n]
    {p T : ℕ} {M : ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    (hS : HasBoundedMultiStep p M T S) (k : ℕ) :
    multiStepPathLengthOp p k T S ≤
      Real.sqrt (p : ℝ) * (k : ℝ) ^ 2 * max M 1 ^ 2 * dynamicsPathLength T S :=
  (multiStepPathLengthOp_le_frob p k T S).trans (multiStepPathLengthFrob_le hS k)

/-! ### 4. ARX Reduction and Trajectory Examples C.1 & C.2 -/

/-- ARX affine reduction $\tilde{S} \tilde{z} = S z + v$ (`proofs.tex:20-28`). -/
theorem arxMatrix_mulVec_arxRegressor {n α : Type*} [Fintype α]
    (S : Matrix n α ℝ) (v : n → ℝ) (z : α → ℝ) :
    arxMatrix S v *ᵥ arxRegressor z = S *ᵥ z + v := by
  ext i; simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Unstructured ARX realization $\tilde{S}_t = [0 \;\; r_t]$ with $V_T = L_T$ (`proofs.tex:90`). -/
theorem adversarial_arx_realization_and_pathLength {n : Type*} [Fintype n]
    (p T : ℕ) (r : ℤ → n → ℝ) :
    (∀ t : ℤ, r (t + 1) = arxMatrix (0 : Matrix n (Fin p × n) ℝ) (r (t + 1)) *ᵥ
        arxRegressor (arRegressor p r t)) ∧
    dynamicsPathLength T (fun t : ℕ ↦ arxMatrix (0 : Matrix n (Fin p × n) ℝ) (r (t : ℤ))) =
      targetPathLength T r := by
  refine ⟨fun t ↦ by rw [arxMatrix_mulVec_arxRegressor, zero_mulVec, zero_add], ?_⟩
  rw [dynamicsPathLength_def, targetPathLength_def]
  refine Finset.sum_congr rfl fun t _ ↦ (sq_eq_sq₀ (frobNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum, euclidNorm_sq, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fintype.sum_sum_type, Nat.cast_add, sq]

/-- Constant-velocity planar target (`\label{exmp:const v}`, `proofs.tex:33-44`). -/
def constVelTarget (z₀ y₀ vz vy T_s : ℝ) (t : ℤ) : Fin 4 → ℝ :=
  ![z₀ + (t : ℝ) * T_s * vz, y₀ + (t : ℝ) * T_s * vy, vz, vy]

/-- Definitional unfolding of `constVelTarget`. -/
theorem constVelTarget_def (z₀ y₀ vz vy T_s : ℝ) (t : ℤ) :
    constVelTarget z₀ y₀ vz vy T_s t =
      ![z₀ + (t : ℝ) * T_s * vz, y₀ + (t : ℝ) * T_s * vy, vz, vy] := by rfl

/-- Stationary AR(1) matrix $S(T_s)$ for a constant-velocity planar target (`proofs.tex:37-43`). -/
def constVelMatrixAR1 (T_s : ℝ) : Matrix (Fin 4) (Fin 1 × Fin 4) ℝ :=
  Matrix.of fun i ji ↦
    ![![(1 : ℝ), 0, T_s, 0], ![(0 : ℝ), 1, 0, T_s], ![(0 : ℝ), 0, 1, 0], ![(0 : ℝ), 0, 0, 1]] i ji.2

/-- Definitional unfolding of `constVelMatrixAR1`. -/
theorem constVelMatrixAR1_def (T_s : ℝ) :
    constVelMatrixAR1 T_s = Matrix.of fun i ji ↦
      ![![(1 : ℝ), 0, T_s, 0], ![(0 : ℝ), 1, 0, T_s],
        ![(0 : ℝ), 0, 1, 0], ![(0 : ℝ), 0, 0, 1]] i ji.2 := by rfl

/-- Discretization-independent AR(2) matrix $[S^{[1]} \;\; S^{[2]}]$ (`proofs.tex:47-58`). -/
def constVelMatrixAR2 : Matrix (Fin 4) (Fin 2 × Fin 4) ℝ :=
  Matrix.of fun i ji ↦
    if (ji.1 : ℕ) = 0 then
      ![![(2 : ℝ), 0, 0, 0], ![(0 : ℝ), 2, 0, 0], ![(0 : ℝ), 0, 1, 0], ![(0 : ℝ), 0, 0, 1]] i ji.2
    else
      ![![(-1 : ℝ), 0, 0, 0], ![(0 : ℝ), -1, 0, 0], ![(0 : ℝ), 0, 0, 0], ![(0 : ℝ), 0, 0, 0]] i ji.2

/-- Definitional unfolding of `constVelMatrixAR2`. -/
theorem constVelMatrixAR2_def :
    constVelMatrixAR2 = Matrix.of fun i ji ↦
      if (ji.1 : ℕ) = 0 then
        ![![(2 : ℝ), 0, 0, 0], ![(0 : ℝ), 2, 0, 0], ![(0 : ℝ), 0, 1, 0], ![(0 : ℝ), 0, 0, 1]] i ji.2
      else ![![(-1 : ℝ), 0, 0, 0], ![(0 : ℝ), -1, 0, 0],
        ![(0 : ℝ), 0, 0, 0], ![(0 : ℝ), 0, 0, 0]] i ji.2 := by rfl

/-- **Example C.1 (`\label{exmp:const v}`, `proofs.tex:33-61, 88`)**: `constVelTarget` satisfies
both the stationary AR(1) and $T_s$-independent AR(2) recursions with $V_T = 0$ and state path
length $L_T = T |T_s| \sqrt{v_z^2 + v_y^2}$. -/
theorem constVelocity_ar1_and_ar2 (z₀ y₀ vz vy T_s : ℝ) (T : ℕ) :
    IsFullARTrajectory 1 T (fun _ ↦ constVelMatrixAR1 T_s) (constVelTarget z₀ y₀ vz vy T_s) ∧
    dynamicsPathLength T (fun _ ↦ constVelMatrixAR1 T_s) = 0 ∧
    IsFullARTrajectory 2 T (fun _ ↦ constVelMatrixAR2) (constVelTarget z₀ y₀ vz vy T_s) ∧
    dynamicsPathLength T (fun _ ↦ constVelMatrixAR2) = 0 ∧
    targetPathLength T (constVelTarget z₀ y₀ vz vy T_s) =
      (T : ℝ) * |T_s| * Real.sqrt (vz ^ 2 + vy ^ 2) := by
  refine ⟨?_, by simp [dynamicsPathLength_def], ?_, by simp [dynamicsPathLength_def], ?_⟩
  · rw [isFullARTrajectory_iff]; intro t _; ext i; fin_cases i <;>
      simp [constVelTarget, constVelMatrixAR1, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_four] <;> ring
  · rw [isFullARTrajectory_iff]; intro t _; ext i; fin_cases i <;>
      simp [constVelTarget, constVelMatrixAR2, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_four] <;> ring
  · rw [targetPathLength_def]
    have hstep : ∀ t : ℕ, euclidNorm (constVelTarget z₀ y₀ vz vy T_s ((t : ℤ) + 1) -
        constVelTarget z₀ y₀ vz vy T_s (t : ℤ)) = |T_s| * Real.sqrt (vz ^ 2 + vy ^ 2) := fun t ↦ by
      refine (sq_eq_sq₀ (euclidNorm_nonneg _)
        (mul_nonneg (abs_nonneg T_s) (Real.sqrt_nonneg _))).mp ?_
      rw [euclidNorm_sq, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, constVelTarget]; norm_num; ring
    simp [hstep, mul_assoc]

/-- Stationary AR(1) matrix $S(T_s, \theta)$ for a planar circular target (`proofs.tex:66-72`). -/
def circularMatrixAR1 (T_s θ : ℝ) : Matrix (Fin 4) (Fin 1 × Fin 4) ℝ :=
  Matrix.of fun i ji ↦
    ![![(1 : ℝ), 0, T_s, 0], ![(0 : ℝ), 1, 0, T_s],
      ![0, 0, Real.cos θ, -Real.sin θ], ![0, 0, Real.sin θ, Real.cos θ]] i ji.2

/-- Definitional unfolding of `circularMatrixAR1`. -/
theorem circularMatrixAR1_def (T_s θ : ℝ) :
    circularMatrixAR1 T_s θ = Matrix.of fun i ji ↦
      ![![(1 : ℝ), 0, T_s, 0], ![(0 : ℝ), 1, 0, T_s],
        ![0, 0, Real.cos θ, -Real.sin θ], ![0, 0, Real.sin θ, Real.cos θ]] i ji.2 := by rfl

private def circularRolloutAux (S : Matrix (Fin 4) (Fin 1 × Fin 4) ℝ) (z_init : Fin 4 → ℝ) :
    ℕ → Fin 4 → ℝ
  | 0 => z_init
  | k + 1 => S *ᵥ fun ji ↦ circularRolloutAux S z_init k ji.2

/-- AR(1) rollout $r_t$ ($t \ge -1$) passing through initial state $r_0$ at $t = 0$ under
`circularMatrixAR1 T_s θ` (`\label{exmp:circular}`, `proofs.tex:62-75`). -/
def circularTarget (T_s θ : ℝ) (r₀ : Fin 4 → ℝ) (t : ℤ) : Fin 4 → ℝ :=
  let vx_prev := Real.cos θ * r₀ 2 + Real.sin θ * r₀ 3
  let vy_prev := -Real.sin θ * r₀ 2 + Real.cos θ * r₀ 3
  let r_neg1 : Fin 4 → ℝ := ![r₀ 0 - T_s * vx_prev, r₀ 1 - T_s * vy_prev, vx_prev, vy_prev]
  circularRolloutAux (circularMatrixAR1 T_s θ) r_neg1 (t + 1).toNat

@[simp]
theorem circularTarget_zero (T_s θ : ℝ) (r₀ : Fin 4 → ℝ) : circularTarget T_s θ r₀ 0 = r₀ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i <;>
    simp [circularTarget, circularRolloutAux, circularMatrixAR1, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_four]
  · linear_combination r₀ 2 * hcs
  · linear_combination r₀ 3 * hcs

/-- One-step AR(1) evolution $r_{t+1} = S(T_s, \theta) z_t$ of `circularTarget` for $-1 \le t$. -/
theorem circularTarget_step (T_s θ : ℝ) (r₀ : Fin 4 → ℝ) {t : ℤ} (ht : -1 ≤ t) :
    circularTarget T_s θ r₀ (t + 1) =
      circularMatrixAR1 T_s θ *ᵥ arRegressor 1 (circularTarget T_s θ r₀) t := by
  simp only [circularTarget, show (t + 1 + 1).toNat = (t + 1).toNat + 1 by omega,
    circularRolloutAux]
  congr 1; ext ⟨j, i⟩; fin_cases j; simp [circularTarget]

private lemma circularTarget_step_coords (T_s θ : ℝ) (r₀ : Fin 4 → ℝ) (t : ℕ) :
    let r := circularTarget T_s θ r₀
    r ((t : ℤ) + 1) 0 = r (t : ℤ) 0 + T_s * r (t : ℤ) 2 ∧
    r ((t : ℤ) + 1) 1 = r (t : ℤ) 1 + T_s * r (t : ℤ) 3 ∧
    r ((t : ℤ) + 1) 2 = Real.cos θ * r (t : ℤ) 2 - Real.sin θ * r (t : ℤ) 3 ∧
    r ((t : ℤ) + 1) 3 = Real.sin θ * r (t : ℤ) 2 + Real.cos θ * r (t : ℤ) 3 := by
  have hc := fun i ↦ congrFun (circularTarget_step T_s θ r₀ (t := (t : ℤ)) (by omega)) i
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp [circularMatrixAR1, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_four] at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Example C.2 (`\label{exmp:circular}`, `proofs.tex:62-75, 88`, `regret_analysis.tex:35`)**:
for $T_s > 0$ and $r_{0,2}^2 + r_{0,3}^2 > 0$, `circularTarget` satisfies the stationary AR(1)
recursion with $V_T = 0$ and linear state path length $c T \le L_T$ ($c > 0$). -/
theorem circularTarget_ar1_and_linear_pathLength {T_s : ℝ} (hTs : 0 < T_s) (θ : ℝ)
    {r₀ : Fin 4 → ℝ} (hspeed : 0 < r₀ 2 ^ 2 + r₀ 3 ^ 2) (T : ℕ) :
    let r := circularTarget T_s θ r₀
    let c := T_s * Real.sqrt (r₀ 2 ^ 2 + r₀ 3 ^ 2)
    IsFullARTrajectory 1 T (fun _ ↦ circularMatrixAR1 T_s θ) r ∧
    IsARTrajectory 1 T (fun _ ↦ circularMatrixAR1 T_s θ) r ∧
    dynamicsPathLength T (fun _ ↦ circularMatrixAR1 T_s θ) = 0 ∧
    0 < c ∧ c * (T : ℝ) ≤ targetPathLength T r := by
  intro r c
  have hfull : IsFullARTrajectory 1 T (fun _ ↦ circularMatrixAR1 T_s θ) r := by
    rw [isFullARTrajectory_iff]; intro t _
    simpa [r] using circularTarget_step T_s θ r₀ (t := (t : ℤ) - 1) (by omega)
  have hc_pos : 0 < c := mul_pos hTs (Real.sqrt_pos.mpr hspeed)
  have hspeed_nat : ∀ t : ℕ, (r (t : ℤ) 2) ^ 2 + (r (t : ℤ) 3) ^ 2 = r₀ 2 ^ 2 + r₀ 3 ^ 2 := by
    intro t; induction t with
    | zero => simp [r]
    | succ t ih =>
      obtain ⟨_, _, h2, h3⟩ := circularTarget_step_coords T_s θ r₀ t
      dsimp only [r] at ih ⊢; rw [show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by omega, h2, h3, ← ih]
      linear_combination ((circularTarget T_s θ r₀ (t : ℤ) 2) ^ 2 +
        (circularTarget T_s θ r₀ (t : ℤ) 3) ^ 2) * Real.cos_sq_add_sin_sq θ
  refine ⟨hfull, hfull.isARTrajectory, by simp [dynamicsPathLength_def], hc_pos, ?_⟩
  rw [targetPathLength_def, show c * (T : ℝ) = ∑ _t ∈ Finset.range T, c by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]]
  refine Finset.sum_le_sum fun t _ ↦ (sq_le_sq₀ hc_pos.le (euclidNorm_nonneg _)).mp ?_
  obtain ⟨h0, h1, _, _⟩ := circularTarget_step_coords T_s θ r₀ t
  have hc_sq : c ^ 2 = T_s ^ 2 * ((r (t : ℤ) 2) ^ 2 + (r (t : ℤ) 3) ^ 2) := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt hspeed.le, hspeed_nat t]
  rw [euclidNorm_sq, dotProduct, Fin.sum_univ_four]; dsimp only [r] at hc_sq ⊢
  simp only [Pi.sub_apply, h0, h1, add_sub_cancel_left]
  nlinarith [hc_sq,
    mul_self_nonneg (circularTarget T_s θ r₀ ((t : ℤ) + 1) 2 - circularTarget T_s θ r₀ (t : ℤ) 2),
    mul_self_nonneg (circularTarget T_s θ r₀ ((t : ℤ) + 1) 3 - circularTarget T_s θ r₀ (t : ℤ) 3)]

/-- Quarter-turn circular target ($\theta = \pi / 2$, Example C.2): jointly satisfies
`IsFullARTrajectory`, `HasBoundedTarget`, `HasBoundedMultiStep`, $V_T = 0$, and $c T \le L_T$. -/
theorem circularTarget_quarterTurn_bounded {T_s : ℝ} (hTs : 0 < T_s)
    {r₀ : Fin 4 → ℝ} (hspeed : 0 < r₀ 2 ^ 2 + r₀ 3 ^ 2) (T : ℕ) :
    let S := circularMatrixAR1 T_s (Real.pi / 2)
    let r := circularTarget T_s (Real.pi / 2) r₀
    let M := 2 * (1 + T_s)
    let D_r := M * euclidNorm r₀
    let c := T_s * Real.sqrt (r₀ 2 ^ 2 + r₀ 3 ^ 2)
    IsFullARTrajectory 1 T (fun _ ↦ S) r ∧ HasBoundedTarget D_r 1 T r ∧
    HasBoundedMultiStep 1 M T (fun _ ↦ S) ∧ dynamicsPathLength T (fun _ ↦ S) = 0 ∧
    0 < c ∧ c * (T : ℝ) ≤ targetPathLength T r := by
  intro S r M D_r c
  let A : Matrix (Fin 1 × Fin 4) (Fin 1 × Fin 4) ℝ := arStateMatrix S
  have hA4 : A ^ 4 = 1 := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [A, S, circularMatrixAR1, arStateMatrix_apply, pow_succ, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_four]
  have hAfrob : ∀ m : Fin 4, frobNorm (A ^ (m : ℕ)) ≤ M := fun m ↦ by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by dsimp [M]; positivity)).mp ?_
    rw [frobNorm_sq_eq_sum]; fin_cases m <;>
      simp [A, S, circularMatrixAR1, arStateMatrix_apply, pow_succ, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_four] <;> nlinarith
  have hAk_op : ∀ k : ℕ, ‖A ^ k‖ ≤ M := fun k ↦ by
    rw [show A ^ k = A ^ (k % 4) by
      conv_lhs => rw [← Nat.div_add_mod k 4]
      rw [pow_add, pow_mul, hA4, one_pow, one_mul]]
    exact (opNorm_le_frobNorm _).trans (hAfrob ⟨k % 4, Nat.mod_lt k (by omega)⟩)
  have htrans : ∀ (t : ℤ) (k : ℕ), arTransition 1 (fun _ ↦ S) t k = A ^ k := fun t k ↦ by
    induction k with | zero => simp | succ k ih => rw [arTransition_succ, ih, pow_succ']
  have hMS : HasBoundedMultiStep 1 M T (fun _ ↦ S) := by
    rw [hasBoundedMultiStep_iff]; refine ⟨by dsimp [M]; positivity, fun t _ _ k _ _ ↦ ?_⟩
    rw [mem_boundedOpBall_iff, multiStepMatrix_def, htrans]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul (arOutputMatrix_transpose_opNorm_le_one 1 (Fin 4)) (hAk_op k)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
  have hz_step : ∀ s : ℤ, -1 ≤ s → arRegressor 1 r (s + 1) = A *ᵥ arRegressor 1 r s := fun s hs ↦
    (arStateMatrix_mulVec_arRegressor (circularTarget_step T_s (Real.pi / 2) r₀ hs)).symm
  have hz_pow : ∀ k : ℕ, arRegressor 1 r ((k : ℤ) - 1) = (A ^ (k + 3)) *ᵥ arRegressor 1 r 0 := by
    intro k; induction k with
    | zero =>
      have h0 : arRegressor 1 r 0 = A *ᵥ arRegressor 1 r (-1) := by simpa using hz_step (-1) le_rfl
      simp [h0, mulVec_mulVec, ← pow_succ, hA4]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 by omega, hz_step _ (by omega), ih,
        mulVec_mulVec, ← pow_succ', show k + 3 + 1 = k + 1 + 3 by omega]
  have hreg_norm : ∀ s, euclidNorm (arRegressor 1 r s) = euclidNorm (r s) := fun s ↦
    (sq_eq_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp (by simp [arRegressor_euclidNorm_sq])
  have hBT : HasBoundedTarget D_r 1 T r := by
    rw [hasBoundedTarget_iff]
    refine ⟨mul_nonneg (by dsimp [M]; positivity) (euclidNorm_nonneg r₀), fun t ht _ ↦ ?_⟩
    have hnorm0 : euclidNorm (arRegressor 1 r 0) = euclidNorm r₀ :=
      (hreg_norm 0).trans (by simp [r])
    rw [← hreg_norm t, show t = (((t + 1).toNat : ℤ) - 1) by omega, hz_pow]
    exact (euclidNorm_mulVec_le _ _).trans
      (hnorm0 ▸ mul_le_mul_of_nonneg_right (hAk_op _) (euclidNorm_nonneg r₀))
  have hbase := circularTarget_ar1_and_linear_pathLength hTs (Real.pi / 2) hspeed T
  exact ⟨hbase.1, hBT, hMS, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2⟩

end Papers.arxiv_2402_10036
end
