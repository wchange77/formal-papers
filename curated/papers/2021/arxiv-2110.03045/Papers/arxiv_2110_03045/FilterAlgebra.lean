module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2110_03045.SpectralCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Recurrences and Iterate Averaging for the Kalman Filter and 3DVAR

Exact finite-step recurrences, precision updates, Kalman gain identities, and Cesàro
iterate-averaging decompositions into bias and variance components for the Kalman filter and 3DVAR
applied to the artificial linear inverse problem $y_n = A u^\dagger + \eta_n$.

## Main declarations

* `Papers.arxiv_2110_03045.iterateAvg`: Cesàro iterate average
  $\bar{u}_n = \frac{1}{n} \sum_{k=1}^n u_k$ and recursive update
  $\bar{u}_n = \frac{1}{n} u_n + \frac{n-1}{n} \bar{u}_{n-1}$.
* `Papers.arxiv_2110_03045.kalmanCovOp`, `Papers.arxiv_2110_03045.kalmanGainOp`,
  `Papers.arxiv_2110_03045.kalmanMeanOp`,
  `Papers.arxiv_2110_03045.kalmanGainOp_eq_cov_mul_adjoint`,
  `Papers.arxiv_2110_03045.kalmanPrecision_step`,
  `Papers.arxiv_2110_03045.kalmanCovOp_precision_eq`,
  `Papers.arxiv_2110_03045.kalmanGainOp_eq_inv_mul_adjoint`,
  `Papers.arxiv_2110_03045.kalmanMeanOp_eq`: general operator Kalman filter recursion and
  $n$-step identities of Lemma 2.4: precision additivity
  $C_n^{-1} = C_{n-1}^{-1} + \gamma^{-2} A^* A = C_0^{-1} + \gamma^{-2} n A^* A$, gain identities
  $K_n = (\gamma^2 C_{n-1}^{-1} + A^* A)^{-1} A^* = (\gamma^2 C_0^{-1} + n A^* A)^{-1} A^* =
  \gamma^{-2} C_n A^*$, and batch mean formula
  $m_n = (\gamma^2 n^{-1} C_0^{-1} + A^* A)^{-1}(A^* \bar{y}_n + \gamma^2 n^{-1} C_0^{-1} m_0)$.
* `Papers.arxiv_2110_03045.scalarKalmanCov`, `Papers.arxiv_2110_03045.scalarKalmanGain`,
  `Papers.arxiv_2110_03045.scalarKalmanMean`,
  `Papers.arxiv_2110_03045.scalarKalmanCov_eq`,
  `Papers.arxiv_2110_03045.scalarKalmanGain_eq`,
  `Papers.arxiv_2110_03045.scalarKalmanMean_eq`: closed-form scalar Kalman filter formulas.
* `Papers.arxiv_2110_03045.threeDVarStep`, `Papers.arxiv_2110_03045.threeDVarSeq`,
  `Papers.arxiv_2110_03045.iterateAvg_threeDVarSeq_eq`,
  `Papers.arxiv_2110_03045.threeDVarBiasTerm`, `Papers.arxiv_2110_03045.threeDVarVarTerm`,
  `Papers.arxiv_2110_03045.iterateAvg_threeDVarErrorSeq_eq`,
  `Papers.arxiv_2110_03045.threeDVarBiasTerm_eq_qFilter`,
  `Papers.arxiv_2110_03045.threeDVarVarTerm_eq_qFilter`: exact 3DVAR iterate-averaging expansion
  and bias-variance decomposition in terms of $q_{n,\alpha}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03045`):
* `\eqref{e:Kalman}`, `\eqref{e:3DVAR}`, `\eqref{e:iteravg1}`: `iterateAvg`, `kalmanCovOp`,
  `kalmanGainOp`, `kalmanMeanOp`, `threeDVarStep`, `threeDVarSeq`.
* `\label{l:KalmanIdent}` (Lemma 2.4): `kalmanPrecision_step`, `kalmanGainOp_eq_cov_mul_adjoint`,
  `kalmanCovOp_precision_eq`, `kalmanGainOp_eq_inv_mul_adjoint`, `kalmanMeanOp_eq`,
  `scalarKalmanCov_eq`, `scalarKalmanGain_eq`, `scalarKalmanMean_eq`.
* Lemma 2.5 (lines 553--558): `iterateAvg_threeDVarSeq_eq`.
* `\label{c:vbariter}` (Corollary 2.6): `threeDVarBiasTerm`, `threeDVarVarTerm`,
  `iterateAvg_threeDVarErrorSeq_eq`.
* `\label{l:avgident2}` (Lemma 2.8): `threeDVarBiasTerm_eq_qFilter`, `threeDVarVarTerm_eq_qFilter`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2110_03045

/-! ### Cesàro Iterate Averaging -/

section IterateAveraging

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cesàro iterate average $\bar{u}_n = \frac{1}{n} \sum_{k=1}^n u_k$ of a 1-indexed sequence
`k ↦ u (k + 1)`. At `n = 0`, it returns `0`. -/
noncomputable def iterateAvg (u : ℕ → V) (n : ℕ) : V :=
  ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, u (k + 1)

/-- Definitional unfolding of `iterateAvg`. -/
theorem iterateAvg_def (u : ℕ → V) (n : ℕ) :
    iterateAvg u n = ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, u (k + 1) := rfl

/-- At `n = 0`, `iterateAvg u 0 = 0`. -/
@[simp]
theorem iterateAvg_zero (u : ℕ → V) : iterateAvg u 0 = 0 := by
  simp [iterateAvg]

/-- At `n = 1`, `iterateAvg u 1 = u 1`. -/
@[simp]
theorem iterateAvg_one (u : ℕ → V) : iterateAvg u 1 = u 1 := by
  simp [iterateAvg]

/-- Recursive update $\bar{u}_{n+1} = \frac{1}{n+1} u_{n+1} + \frac{n}{n+1} \bar{u}_n$
corresponding to `\eqref{e:iteravg1}`. -/
theorem iterateAvg_succ (u : ℕ → V) (n : ℕ) :
    iterateAvg u (n + 1) =
      (((n + 1 : ℕ) : ℝ)⁻¹) • u (n + 1) +
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) • iterateAvg u n := by
  rw [iterateAvg, Finset.sum_range_succ, smul_add, add_comm]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [iterateAvg, smul_smul]
    congr 1
    field_simp [hn_ne]

/-- Linearity of `iterateAvg` under addition of sequences. -/
theorem iterateAvg_add (u v : ℕ → V) (n : ℕ) :
    iterateAvg (fun k ↦ u k + v k) n = iterateAvg u n + iterateAvg v n := by
  simp [iterateAvg, Finset.sum_add_distrib, smul_add]

/-- Linearity of `iterateAvg` under subtraction of sequences. -/
theorem iterateAvg_sub (u v : ℕ → V) (n : ℕ) :
    iterateAvg (fun k ↦ u k - v k) n = iterateAvg u n - iterateAvg v n := by
  simp [iterateAvg, Finset.sum_sub_distrib, smul_sub]

/-- `iterateAvg` of a constant sequence equals that constant for `n ≥ 1`. -/
theorem iterateAvg_const (c : V) {n : ℕ} (hn : 1 ≤ n) :
    iterateAvg (fun _ ↦ c) n = c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iterateAvg, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn_ne, one_smul]

/-- Clearing the `n⁻¹` denominator in `iterateAvg`: for `n ≥ 1`,
`(n : ℝ) • iterateAvg u n = ∑ k ∈ Finset.range n, u (k + 1)`. -/
theorem natCast_smul_iterateAvg (u : ℕ → V) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) • iterateAvg u n = ∑ k ∈ Finset.range n, u (k + 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iterateAvg, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]

end IterateAveraging

/-! ### General 3DVAR Recurrence and Iterate Averaging Decomposition -/

section ThreeDVarAlgebra

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Single step of the 3DVAR filter:
$u_n = \mathcal{K} y_n + (I - \mathcal{K} A) u_{n-1}$. -/
def threeDVarStep (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u : X) (y : Y) : X :=
  K y + (LinearMap.id (R := ℝ) (M := X) - K.comp A) u

/-- Definitional unfolding of `threeDVarStep`. -/
theorem threeDVarStep_def (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u : X) (y : Y) :
    threeDVarStep K A u y = K y + (LinearMap.id (R := ℝ) (M := X) - K.comp A) u := rfl

/-- The sequence of 3DVAR iterates `u_0, u_1, u_2, ...` starting from `u₀` with observations
`y 1, y 2, ...`. -/
def threeDVarSeq (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) : ℕ → X
  | 0 => u₀
  | n + 1 => threeDVarStep K A (threeDVarSeq K A u₀ y n) (y (n + 1))

/-- At `n = 0`, `threeDVarSeq K A u₀ y 0 = u₀`. -/
@[simp]
theorem threeDVarSeq_zero (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) :
    threeDVarSeq K A u₀ y 0 = u₀ := rfl

/-- Step equation for `threeDVarSeq`. -/
theorem threeDVarSeq_succ (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) (n : ℕ) :
    threeDVarSeq K A u₀ y (n + 1) =
      K (y (n + 1)) + (LinearMap.id (R := ℝ) (M := X) - K.comp A) (threeDVarSeq K A u₀ y n) :=
  rfl

/-- Explicit unrolled form of the `n`-th 3DVAR iterate:
$$u_n = \sum_{j=0}^{n-1} (I - \mathcal{K} A)^{n - 1 - j} \mathcal{K} y_{j+1}
  + (I - \mathcal{K} A)^n u_0.$$ -/
theorem threeDVarSeq_eq_sum (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) (n : ℕ) :
    threeDVarSeq K A u₀ y n =
      (∑ j ∈ Finset.range n,
        ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ (n - 1 - j)) (K (y (j + 1)))) +
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ n) u₀ := by
  let T : X →ₗ[ℝ] X := LinearMap.id (R := ℝ) (M := X) - K.comp A
  change threeDVarSeq K A u₀ y n =
    (∑ j ∈ Finset.range n, (T ^ (n - 1 - j)) (K (y (j + 1)))) + (T ^ n) u₀
  induction n with
  | zero => simp
  | succ m ih =>
    rw [threeDVarSeq_succ]
    change K (y (m + 1)) + T (threeDVarSeq K A u₀ y m) =
      (∑ j ∈ Finset.range (m + 1), (T ^ (m + 1 - 1 - j)) (K (y (j + 1)))) + (T ^ (m + 1)) u₀
    rw [ih, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_apply_eq_self, ← mul_apply_eq_comp, ← pow_succ']
    have hshift :
        ∑ j ∈ Finset.range m, T ((T ^ (m - 1 - j)) (K (y (j + 1)))) =
          ∑ j ∈ Finset.range m, (T ^ (m - j)) (K (y (j + 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      rw [← mul_apply_eq_comp, ← pow_succ', show m - 1 - j + 1 = m - j by omega]
    rw [hshift]
    abel

/-- Section 2 unlabelled lemma (lines 553--558 of `main.tex`):
$$\bar{u}_n = \sum_{k=0}^{n-1} \frac{n-k}{n} (I - \mathcal{K} A)^k \mathcal{K} \bar{y}_{n-k}
  + \sum_{k=0}^{n-1} \frac{1}{n} (I - \mathcal{K} A)^k (I - \mathcal{K} A) u_0.$$ -/
theorem iterateAvg_threeDVarSeq_eq (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y)
    (n : ℕ) :
    iterateAvg (threeDVarSeq K A u₀ y) n =
      (∑ k ∈ Finset.range n,
        (((n - k : ℕ) : ℝ) / (n : ℝ)) •
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (K (iterateAvg y (n - k)))) +
      ∑ k ∈ Finset.range n,
        ((n : ℝ)⁻¹) • ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k)
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) u₀) := by
  let T : X →ₗ[ℝ] X := LinearMap.id (R := ℝ) (M := X) - K.comp A
  change iterateAvg (threeDVarSeq K A u₀ y) n =
    (∑ k ∈ Finset.range n,
      (((n - k : ℕ) : ℝ) / (n : ℝ)) • (T ^ k) (K (iterateAvg y (n - k)))) +
    ∑ k ∈ Finset.range n, ((n : ℝ)⁻¹) • (T ^ k) (T u₀)
  have hsum_split :
      ∑ m ∈ Finset.range n, threeDVarSeq K A u₀ y (m + 1) =
        (∑ m ∈ Finset.range n,
          ∑ j ∈ Finset.range (m + 1), (T ^ (m - j)) (K (y (j + 1)))) +
        ∑ m ∈ Finset.range n, (T ^ (m + 1)) u₀ := by
    have hterm :
        ∀ m ∈ Finset.range n,
          threeDVarSeq K A u₀ y (m + 1) =
            (∑ j ∈ Finset.range (m + 1), (T ^ (m - j)) (K (y (j + 1)))) + (T ^ (m + 1)) u₀ := by
      intro m _
      simpa [T] using threeDVarSeq_eq_sum K A u₀ y (m + 1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [iterateAvg, hsum_split, smul_add]
  congr 1
  · have hsigma1 :
        ∑ m ∈ Finset.range n,
          ∑ j ∈ Finset.range (m + 1), (T ^ (m - j)) (K (y (j + 1))) =
        ∑ p ∈ (Finset.range n).sigma (fun m ↦ Finset.range (m + 1)),
          (T ^ (p.1 - p.2)) (K (y (p.2 + 1))) := by
      rw [Finset.sum_sigma]
    have hsigma2 :
        ∑ k ∈ Finset.range n,
          ∑ j ∈ Finset.range (n - k), (T ^ k) (K (y (j + 1))) =
        ∑ q ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
          (T ^ q.1) (K (y (q.2 + 1))) := by
      rw [Finset.sum_sigma]
    have hswap :
        ∑ p ∈ (Finset.range n).sigma (fun m ↦ Finset.range (m + 1)),
          (T ^ (p.1 - p.2)) (K (y (p.2 + 1))) =
        ∑ q ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
          (T ^ q.1) (K (y (q.2 + 1))) := by
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
        ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hm, hj⟩
        have hm' := Finset.mem_range.mp hm
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
          dsimp only at * <;> omega
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h_eq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hj₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hj₂⟩
        have hj₁' := Finset.mem_range.mp hj₁
        have hj₂' := Finset.mem_range.mp hj₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h_eq ⊢
        dsimp only at *
        omega
      · rintro ⟨a, b⟩ hq
        rcases Finset.mem_sigma.mp hq with ⟨hk, hj⟩
        have hk' := Finset.mem_range.mp hk
        have hj' := Finset.mem_range.mp hj
        refine ⟨⟨a + b, b⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, ?_⟩
        · dsimp only at *; omega
        · dsimp only at *; omega
        · simp
      · intro _ _
        rfl
    rw [hsigma1, hswap, ← hsigma2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hnk_pos : 1 ≤ n - k := by omega
    rw [← map_sum (T ^ k), ← map_sum K, ← natCast_smul_iterateAvg y hnk_pos, map_smul, map_smul,
      smul_smul, div_eq_mul_inv, mul_comm]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_apply_eq_comp]

/-- The deterministic bias component $\bar{I}_n^{\mathrm{bias}}$ of the iterate-averaged 3DVAR
error (`\eqref{e:bias2}`). -/
noncomputable def threeDVarBiasTerm (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (v₀ : X) (n : ℕ) : X :=
  ∑ k ∈ Finset.range n,
    ((n : ℝ)⁻¹) • ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k)
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) v₀)

/-- Definitional unfolding of `threeDVarBiasTerm`. -/
theorem threeDVarBiasTerm_def (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (v₀ : X) (n : ℕ) :
    threeDVarBiasTerm K A v₀ n =
      ∑ k ∈ Finset.range n,
        ((n : ℝ)⁻¹) • ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k)
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) v₀) := rfl

/-- The stochastic variance component $\bar{I}_n^{\mathrm{var}}$ of the iterate-averaged 3DVAR
error (`\eqref{e:var2}`). -/
noncomputable def threeDVarVarTerm (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (η : ℕ → Y) (n : ℕ) : X :=
  ∑ k ∈ Finset.range n,
    (((n - k : ℕ) : ℝ) / (n : ℝ)) •
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (K (iterateAvg η (n - k)))

/-- Corollary 2.6: for $y_k = A u^\dagger + \eta_k$ and
$v_k = u_k - u^\dagger$, the iterate-averaged error $\bar{v}_n = \bar{u}_n - u^\dagger$
decomposes into $\bar{I}_n^{\mathrm{var}} + \bar{I}_n^{\mathrm{bias}}$. -/
theorem iterateAvg_threeDVarErrorSeq_eq (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y)
    (u₀ u_true : X) (η : ℕ → Y) (n : ℕ) :
    iterateAvg (fun k ↦ threeDVarSeq K A u₀ (fun j ↦ A u_true + η j) k - u_true) n =
      threeDVarVarTerm K A η n + threeDVarBiasTerm K A (u₀ - u_true) n := by
  have hshift :
      ∀ k : ℕ,
        threeDVarSeq K A u₀ (fun j ↦ A u_true + η j) k - u_true =
          threeDVarSeq K A (u₀ - u_true) η k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [threeDVarSeq_succ, threeDVarSeq_succ, ← ih]
      simp only [map_add, map_sub, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      abel
  simp_rw [hshift]
  exact iterateAvg_threeDVarSeq_eq K A (u₀ - u_true) η n

/-- Lemma 2.8 (`\label{l:avgident2}`, bias identity `\eqref{e:bias2}`):
when $(I - \mathcal{K} A) v_0 = \Sigma^{1/2} \alpha (\alpha I + B^* B)^{-1} \Sigma^{-1/2} v_0$
and $(I - \mathcal{K} A)^k \Sigma^{1/2} w = \Sigma^{1/2} r_{k,\alpha}(B^* B) w$,
$$\bar{I}_n^{\mathrm{bias}} =
  \frac{\alpha}{n} \Sigma^{1/2} q_{n,\alpha}(B^* B) \Sigma^{-1/2} v_0.$$ -/
theorem threeDVarBiasTerm_eq_qFilter (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y)
    (sigmaHalf : X →ₗ[ℝ] X) (sigmaNegHalf : X →ₗ[ℝ] X)
    (rOp : ℕ → X →ₗ[ℝ] X) (qOp : ℕ → X →ₗ[ℝ] X)
    (α : ℝ) (v₀ : X) (n : ℕ)
    (hstep0 :
      (LinearMap.id (R := ℝ) (M := X) - K.comp A) v₀ = sigmaHalf (rOp 1 (sigmaNegHalf v₀)))
    (hpow : ∀ k : ℕ, ∀ w : X,
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (sigmaHalf (rOp 1 w)) =
        sigmaHalf (rOp (k + 1) w))
    (hrq : ∀ w : X, (∑ k ∈ Finset.range n, rOp (k + 1) w) = α • qOp n w) :
    threeDVarBiasTerm K A v₀ n =
      (α / (n : ℝ)) • sigmaHalf (qOp n (sigmaNegHalf v₀)) := by
  rw [threeDVarBiasTerm]
  simp_rw [hstep0, hpow]
  rw [← Finset.smul_sum, ← map_sum, hrq, map_smul, smul_smul, div_eq_inv_mul]

/-- Lemma 2.8 (`\label{l:avgident2}`, variance identity `\eqref{e:var2}`):
$$\bar{I}_n^{\mathrm{var}} =
  \frac{1}{n} \sum_{j=1}^n \Sigma^{1/2} q_{n - j + 1, \alpha}(B^* B) B^* \eta_j.$$ -/
theorem threeDVarVarTerm_eq_qFilter (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y)
    (sigmaHalf : X →ₗ[ℝ] X) (BAdj : Y →ₗ[ℝ] X)
    (rOp : ℕ → X →ₗ[ℝ] X) (qOp : ℕ → X →ₗ[ℝ] X)
    (α : ℝ) (hα : α ≠ 0) (η : ℕ → Y) (n : ℕ)
    (hK : ∀ y : Y, K y = (α⁻¹) • sigmaHalf (rOp 1 (BAdj y)))
    (hpow : ∀ k : ℕ, ∀ w : X,
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (sigmaHalf (rOp 1 w)) =
        sigmaHalf (rOp (k + 1) w))
    (hrq : ∀ m : ℕ, ∀ w : X, (∑ k ∈ Finset.range m, rOp (k + 1) w) = α • qOp m w) :
    threeDVarVarTerm K A η n =
      ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n,
        sigmaHalf (qOp (n - j) (BAdj (η (j + 1)))) := by
  rw [threeDVarVarTerm]
  have hterm :
      ∀ k ∈ Finset.range n,
        (((n - k : ℕ) : ℝ) / (n : ℝ)) •
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (K (iterateAvg η (n - k))) =
        ((n : ℝ)⁻¹) • (α⁻¹) •
          ∑ j ∈ Finset.range (n - k), sigmaHalf (rOp (k + 1) (BAdj (η (j + 1)))) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hnk : 1 ≤ n - k := by omega
    rw [div_eq_mul_inv, mul_comm, mul_smul,
      ← map_smul ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k),
      smul_comm ((n : ℝ)⁻¹), ← map_smul K,
      natCast_smul_iterateAvg η hnk, hK, map_smul, smul_smul, hpow,
      map_sum, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, mul_comm]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.smul_sum]
  congr 1
  have hsigma1 :
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n - k), sigmaHalf (rOp (k + 1) (BAdj (η (j + 1)))) =
      ∑ p ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
        sigmaHalf (rOp (p.1 + 1) (BAdj (η (p.2 + 1)))) := by
    rw [Finset.sum_sigma]
  have hsigma2 :
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - j), sigmaHalf (rOp (k + 1) (BAdj (η (j + 1)))) =
      ∑ q ∈ (Finset.range n).sigma (fun j ↦ Finset.range (n - j)),
        sigmaHalf (rOp (q.2 + 1) (BAdj (η (q.1 + 1)))) := by
    rw [Finset.sum_sigma]
  have hswap :
      ∑ p ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
        sigmaHalf (rOp (p.1 + 1) (BAdj (η (p.2 + 1)))) =
      ∑ q ∈ (Finset.range n).sigma (fun j ↦ Finset.range (n - j)),
        sigmaHalf (rOp (q.2 + 1) (BAdj (η (q.1 + 1)))) := by
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hk, hj⟩
      have hk' := Finset.mem_range.mp hk
      have hj' := Finset.mem_range.mp hj
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
        dsimp only at * <;> omega
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h_eq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h_eq ⊢
      exact ⟨h_eq.2, h_eq.1⟩
    · rintro ⟨a, b⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨hj, hk⟩
      have hj' := Finset.mem_range.mp hj
      have hk' := Finset.mem_range.mp hk
      refine ⟨⟨b, a⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, rfl⟩ <;>
        dsimp only at * <;> omega
    · intro _ _
      rfl
  rw [hsigma1, hswap, ← hsigma2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_sum, hrq, map_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]

end ThreeDVarAlgebra

/-! ### Kalman Filter Identities (Operator and Scalar Forms) -/

section KalmanAlgebra

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- General operator Kalman gain formula:
when $C_{n-1} A^* (A C_{n-1} A^* + \gamma^2 I)^{-1}$ satisfies the Woodbury push-through
relation $K_n (A C_{n-1} A^* + \gamma^2 I) = C_{n-1} A^*$, we have
$K_n = \gamma^{-2} C_n A^*$ where $C_n = (I - K_n A) C_{n-1}$. -/
theorem kalmanGainOp_eq_cov_mul_adjoint (A : X →L[ℝ] Y) (C_prev : X →L[ℝ] X)
    (K : Y →L[ℝ] X) (γ : ℝ)
    (hK_def : K.comp (A.comp (C_prev.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y) =
      C_prev.comp A.adjoint) :
    (γ ^ 2) • K = ((ContinuousLinearMap.id ℝ X - K.comp A).comp C_prev).comp A.adjoint := by
  ext y
  have h1 := DFunLike.congr_fun hK_def y
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, sub_apply] at h1 ⊢
  exact eq_sub_of_add_eq' h1

/-- Precision update identity for the operator Kalman filter:
if $C_n = (I - K_n A) C_{n-1}$ and $K_n = \gamma^{-2} C_n A^*$, then
$C_n P_{n-1} + \gamma^{-2} C_n A^* A = I$ whenever $C_{n-1} P_{n-1} = I$. -/
theorem kalmanPrecision_step (A : X →L[ℝ] Y) (C_prev C_next P_prev : X →L[ℝ] X)
    (K : Y →L[ℝ] X) (γ : ℝ)
    (hC_next : C_next = (ContinuousLinearMap.id ℝ X - K.comp A).comp C_prev)
    (hK : K = (γ ^ 2)⁻¹ • (C_next.comp A.adjoint))
    (hP : C_prev.comp P_prev = ContinuousLinearMap.id ℝ X) :
    C_next.comp (P_prev + (γ ^ 2)⁻¹ • (A.adjoint.comp A)) = ContinuousLinearMap.id ℝ X := by
  ext x
  have hCn := DFunLike.congr_fun hC_next (P_prev x)
  have hPx := DFunLike.congr_fun hP x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    add_apply, smul_apply, map_add, map_smul, hK] at hCn hPx ⊢
  rw [hPx] at hCn
  linear_combination (norm := module) hCn

/-- Operator Kalman filter covariance sequence $C_n$ (`\eqref{e:Kalman}`):
$C_{n+1} = (I - K_{n+1} A) C_n$. -/
noncomputable def kalmanCovOp (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) : ℕ → (X →L[ℝ] X)
  | 0 => C₀
  | n + 1 =>
    let C := kalmanCovOp A C₀ γ n
    let K := (C.comp A.adjoint).comp
      (Ring.inverse (A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y))
    (ContinuousLinearMap.id ℝ X - K.comp A).comp C

/-- Operator Kalman filter gain sequence $K_{n+1} = C_n A^* (A C_n A^* + \gamma^2 I)^{-1}$
(`\eqref{e:Kalman}`). -/
noncomputable def kalmanGainOp (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (n : ℕ) : Y →L[ℝ] X :=
  let C := kalmanCovOp A C₀ γ n
  (C.comp A.adjoint).comp
    (Ring.inverse (A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y))

/-- Operator Kalman filter mean sequence $m_n$ (`\eqref{e:Kalman}`):
$m_{n+1} = K_{n+1} y_{n+1} + (I - K_{n+1} A) m_n$. -/
noncomputable def kalmanMeanOp (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (m₀ : X) (y : ℕ → Y) :
    ℕ → X
  | 0 => m₀
  | n + 1 =>
    let K := kalmanGainOp A C₀ γ n
    K (y (n + 1)) + (ContinuousLinearMap.id ℝ X - K.comp A) (kalmanMeanOp A C₀ γ m₀ y n)

theorem kalmanCovOp_succ (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (n : ℕ) :
    kalmanCovOp A C₀ γ (n + 1) =
      (ContinuousLinearMap.id ℝ X - (kalmanGainOp A C₀ γ n).comp A).comp
        (kalmanCovOp A C₀ γ n) := rfl

private lemma comp_ring_inverse_of_isUnit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : H →L[ℝ] H} (hS : IsUnit S) :
    S.comp (Ring.inverse S) = ContinuousLinearMap.id ℝ H ∧
      (Ring.inverse S).comp S = ContinuousLinearMap.id ℝ H := by
  rcases hS with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  exact ⟨Units.mul_inv u, Units.inv_mul u⟩

theorem kalmanGainOp_eq_cov_succ_mul_adjoint (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0) (n : ℕ)
    (hS : IsUnit (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) :
    kalmanGainOp A C₀ γ n = (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ (n + 1)).comp A.adjoint) := by
  have hK_def :
      (kalmanGainOp A C₀ γ n).comp
        (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y) =
      (kalmanCovOp A C₀ γ n).comp A.adjoint := by
    calc
      (kalmanGainOp A C₀ γ n).comp
          (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
            (γ ^ 2) • ContinuousLinearMap.id ℝ Y)
          = ((kalmanCovOp A C₀ γ n).comp A.adjoint).comp
              ((Ring.inverse (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
                (γ ^ 2) • ContinuousLinearMap.id ℝ Y)).comp
                (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
                  (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) := by
              simp only [kalmanGainOp, ContinuousLinearMap.comp_assoc]
      _ = ((kalmanCovOp A C₀ γ n).comp A.adjoint).comp (ContinuousLinearMap.id ℝ Y) := by
              rw [(comp_ring_inverse_of_isUnit hS).2]
      _ = (kalmanCovOp A C₀ γ n).comp A.adjoint := ContinuousLinearMap.comp_id _
  have h1 :=
    kalmanGainOp_eq_cov_mul_adjoint A (kalmanCovOp A C₀ γ n) (kalmanGainOp A C₀ γ n) γ hK_def
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  calc
    kalmanGainOp A C₀ γ n = (γ ^ 2)⁻¹ • ((γ ^ 2) • kalmanGainOp A C₀ γ n) := by
      rw [smul_smul, inv_mul_cancel₀ hγ2, one_smul]
    _ = (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ (n + 1)).comp A.adjoint) := by
      rw [h1, kalmanCovOp_succ]

/-- **Lemma 2.4 (`\label{l:KalmanIdent}`, precision identities)**:
starting from $C_0$ with two-sided inverse $P_0 = C_0^{-1}$, at every step $n \ge 0$ the precision
operator $P_n := C_0^{-1} + \gamma^{-2} n A^* A$ satisfies
$C_n P_n = I$ and $P_n C_n = I$ (i.e., $C_n^{-1} = C_{n-1}^{-1} + \gamma^{-2} A^* A =
C_0^{-1} + \gamma^{-2} n A^* A$). -/
theorem kalmanCovOp_precision_eq (A : X →L[ℝ] Y) (C₀ P₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0)
    (hP₀_right : C₀.comp P₀ = ContinuousLinearMap.id ℝ X)
    (hP₀_left : P₀.comp C₀ = ContinuousLinearMap.id ℝ X)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) :
    let P_n : X →L[ℝ] X := P₀ + (n : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp A))
    (kalmanCovOp A C₀ γ n).comp P_n = ContinuousLinearMap.id ℝ X ∧
      P_n.comp (kalmanCovOp A C₀ γ n) = ContinuousLinearMap.id ℝ X := by
  induction n with
  | zero =>
    dsimp only
    simp [kalmanCovOp, hP₀_right, hP₀_left]
  | succ k ih =>
    dsimp only at ih ⊢
    let P_k : X →L[ℝ] X := P₀ + (k : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp A))
    have hP_succ :
        P₀ + ((k + 1 : ℕ) : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp A)) =
          P_k + (γ ^ 2)⁻¹ • (A.adjoint.comp A) := by
      dsimp only [P_k]
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [hP_succ]
    have hright :
        (kalmanCovOp A C₀ γ (k + 1)).comp (P_k + (γ ^ 2)⁻¹ • (A.adjoint.comp A)) =
          ContinuousLinearMap.id ℝ X :=
      kalmanPrecision_step A (kalmanCovOp A C₀ γ k) (kalmanCovOp A C₀ γ (k + 1)) P_k
        (kalmanGainOp A C₀ γ k) γ rfl (kalmanGainOp_eq_cov_succ_mul_adjoint A C₀ γ hγ k (hS k))
        ih.1
    refine ⟨hright, ?_⟩
    let S : Y →L[ℝ] Y :=
      A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y
    let Sinv : Y →L[ℝ] Y := Ring.inverse S
    have hSSinv : S.comp Sinv = ContinuousLinearMap.id ℝ Y :=
      (comp_ring_inverse_of_isUnit (hS k)).1
    have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
    ext x
    have hSSx : S (Sinv (A ((kalmanCovOp A C₀ γ k) x))) = A ((kalmanCovOp A C₀ γ k) x) :=
      DFunLike.congr_fun hSSinv (A ((kalmanCovOp A C₀ γ k) x))
    have hPkCk : P_k ((kalmanCovOp A C₀ γ k) x) = x := DFunLike.congr_fun ih.2 x
    have hPkCk' :
        P_k ((kalmanCovOp A C₀ γ k) (A.adjoint (Sinv (A ((kalmanCovOp A C₀ γ k) x))))) =
          A.adjoint (Sinv (A ((kalmanCovOp A C₀ γ k) x))) :=
      DFunLike.congr_fun ih.2 (A.adjoint (Sinv (A ((kalmanCovOp A C₀ γ k) x))))
    simp only [S, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hSSx
    simp only [kalmanCovOp_succ, kalmanGainOp, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, add_apply, smul_apply]
    dsimp only [P_k] at hPkCk hPkCk' ⊢
    simp only [map_sub]
    rw [hPkCk, hPkCk']
    have hterm :
        (γ ^ 2)⁻¹ • A.adjoint (A ((kalmanCovOp A C₀ γ k) x)) -
          (γ ^ 2)⁻¹ • A.adjoint
            (A ((kalmanCovOp A C₀ γ k) (A.adjoint (Sinv (A ((kalmanCovOp A C₀ γ k) x)))))) =
          A.adjoint (Sinv (A ((kalmanCovOp A C₀ γ k) x))) := by
      have hdiff :
          A ((kalmanCovOp A C₀ γ k) x) -
            A ((kalmanCovOp A C₀ γ k) (A.adjoint (Sinv (A ((kalmanCovOp A C₀ γ k) x))))) =
          (γ ^ 2) • Sinv (A ((kalmanCovOp A C₀ γ k) x)) :=
        sub_eq_of_eq_add' hSSx.symm
      rw [← smul_sub, ← map_sub, hdiff, map_smul, smul_smul, inv_mul_cancel₀ hγ2, one_smul]
    dsimp only [S, Sinv] at hterm ⊢
    rw [smul_sub, hterm, sub_add_cancel]

/-- **Lemma 2.4 (`\label{l:KalmanIdent}`, Kalman gain identities)**:
for every $n \ge 0$,
$$K_{n+1} = (\gamma^2 C_n^{-1} + A^* A)^{-1} A^*
  = (\gamma^2 C_0^{-1} + (n + 1) A^* A)^{-1} A^*
  = \gamma^{-2} C_{n+1} A^*.$$ -/
theorem kalmanGainOp_eq_inv_mul_adjoint (A : X →L[ℝ] Y) (C₀ P₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0)
    (hP₀_right : C₀.comp P₀ = ContinuousLinearMap.id ℝ X)
    (hP₀_left : P₀.comp C₀ = ContinuousLinearMap.id ℝ X)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) :
    let P_n : X →L[ℝ] X := P₀ + (n : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp A))
    let G_next : X →L[ℝ] X := γ ^ 2 • P₀ + ((n + 1 : ℕ) : ℝ) • (A.adjoint.comp A)
    (γ ^ 2 • P_n + A.adjoint.comp A).comp (kalmanGainOp A C₀ γ n) = A.adjoint ∧
      G_next.comp (kalmanGainOp A C₀ γ n) = A.adjoint ∧
      (IsUnit G_next → kalmanGainOp A C₀ γ n = (Ring.inverse G_next).comp A.adjoint) ∧
      kalmanGainOp A C₀ γ n = (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ (n + 1)).comp A.adjoint) := by
  intro P_n G_next
  have hK_cov := kalmanGainOp_eq_cov_succ_mul_adjoint A C₀ γ hγ n (hS n)
  have hprec := kalmanCovOp_precision_eq A C₀ P₀ γ hγ hP₀_right hP₀_left hS (n + 1)
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hG_eq : G_next = γ ^ 2 • (P₀ + ((n + 1 : ℕ) : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp A))) := by
    dsimp only [G_next]
    rw [smul_add, smul_smul, smul_smul]
    congr 1; congr 1
    field_simp [hγ2]
  have hG_step : G_next = γ ^ 2 • P_n + A.adjoint.comp A := by
    dsimp only [G_next, P_n]
    push_cast
    rw [smul_add, smul_smul, smul_smul, add_smul, one_smul, add_assoc]
    congr 1; congr 1
    field_simp [hγ2]
  have hGK : G_next.comp (kalmanGainOp A C₀ γ n) = A.adjoint := by
    ext y
    have hP_left := DFunLike.congr_fun hprec.2 (A.adjoint y)
    simp only [hG_eq, hK_cov, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      ContinuousLinearMap.id_apply] at hP_left ⊢
    rw [smul_smul, inv_mul_cancel₀ hγ2, one_smul]
    exact hP_left
  refine ⟨hG_step ▸ hGK, hGK, fun hUnit ↦ ?_, hK_cov⟩
  calc
    kalmanGainOp A C₀ γ n = (ContinuousLinearMap.id ℝ X).comp (kalmanGainOp A C₀ γ n) :=
      (ContinuousLinearMap.id_comp _).symm
    _ = ((Ring.inverse G_next).comp G_next).comp (kalmanGainOp A C₀ γ n) := by
      rw [(comp_ring_inverse_of_isUnit hUnit).2]
    _ = (Ring.inverse G_next).comp (G_next.comp (kalmanGainOp A C₀ γ n)) :=
      ContinuousLinearMap.comp_assoc _ _ _
    _ = (Ring.inverse G_next).comp A.adjoint := by rw [hGK]

/-- **Lemma 2.4 (`\label{l:KalmanIdent}`, batch mean identity)**:
for every $n \ge 1$, the $n$-th operator Kalman filter mean $m_n$ satisfies
$$(\gamma^2 n^{-1} C_0^{-1} + A^* A) m_n = A^* \bar{y}_n + \gamma^2 n^{-1} C_0^{-1} m_0,$$
and when $\gamma^2 n^{-1} C_0^{-1} + A^* A$ is invertible,
$$m_n = (\gamma^2 n^{-1} C_0^{-1} + A^* A)^{-1}(A^* \bar{y}_n + \gamma^2 n^{-1} C_0^{-1} m_0).$$ -/
theorem kalmanMeanOp_eq (A : X →L[ℝ] Y) (C₀ P₀ : X →L[ℝ] X) (γ : ℝ) (m₀ : X) (y : ℕ → Y)
    (hγ : γ ≠ 0)
    (hP₀_right : C₀.comp P₀ = ContinuousLinearMap.id ℝ X)
    (hP₀_left : P₀.comp C₀ = ContinuousLinearMap.id ℝ X)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) {n : ℕ} (hn : 1 ≤ n) :
    let M_n : X →L[ℝ] X := (γ ^ 2 * (n : ℝ)⁻¹) • P₀ + A.adjoint.comp A
    M_n (kalmanMeanOp A C₀ γ m₀ y n) =
      A.adjoint (iterateAvg y n) + ((γ ^ 2 * (n : ℝ)⁻¹) • P₀) m₀ ∧
      (IsUnit M_n →
        kalmanMeanOp A C₀ γ m₀ y n =
          (Ring.inverse M_n) (A.adjoint (iterateAvg y n) + ((γ ^ 2 * (n : ℝ)⁻¹) • P₀) m₀)) := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hscaled :
      ∀ k : ℕ,
        (γ ^ 2 • P₀ + (k : ℝ) • (A.adjoint.comp A)) (kalmanMeanOp A C₀ γ m₀ y k) =
          (k : ℝ) • A.adjoint (iterateAvg y k) + (γ ^ 2 • P₀) m₀ := by
    intro k
    induction k with
    | zero =>
      simp [kalmanMeanOp]
    | succ r ihr =>
      let P_r : X →L[ℝ] X := P₀ + (r : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp A))
      let P_succ : X →L[ℝ] X := P₀ + ((r + 1 : ℕ) : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp A))
      have hprec_r := kalmanCovOp_precision_eq A C₀ P₀ γ hγ hP₀_right hP₀_left hS r
      have hprec_succ := kalmanCovOp_precision_eq A C₀ P₀ γ hγ hP₀_right hP₀_left hS (r + 1)
      have hK_r := kalmanGainOp_eq_cov_succ_mul_adjoint A C₀ γ hγ r (hS r)
      have hG_r : γ ^ 2 • P₀ + (r : ℝ) • (A.adjoint.comp A) = γ ^ 2 • P_r := by
        dsimp only [P_r]
        rw [smul_add, smul_smul, smul_smul]
        congr 1; congr 1
        field_simp [hγ2]
      have hG_succ : γ ^ 2 • P₀ + ((r + 1 : ℕ) : ℝ) • (A.adjoint.comp A) = γ ^ 2 • P_succ := by
        dsimp only [P_succ]
        rw [smul_add, smul_smul, smul_smul]
        congr 1; congr 1
        field_simp [hγ2]
      have h_id_sub_KA :
          (ContinuousLinearMap.id ℝ X - (kalmanGainOp A C₀ γ r).comp A)
            (kalmanMeanOp A C₀ γ m₀ y r) =
          (kalmanCovOp A C₀ γ (r + 1)) (P_r (kalmanMeanOp A C₀ γ m₀ y r)) := by
        have h1 := DFunLike.congr_fun hprec_r.1 (kalmanMeanOp A C₀ γ m₀ y r)
        simp only [kalmanCovOp_succ, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply] at h1 ⊢
        rw [h1]
      rw [hG_succ, kalmanMeanOp, smul_apply, map_add, h_id_sub_KA, hK_r]
      have hterm1 :
          P_succ (((γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ (r + 1)).comp A.adjoint)) (y (r + 1))) =
            (γ ^ 2)⁻¹ • A.adjoint (y (r + 1)) := by
        simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul]
        congr 1
        exact DFunLike.congr_fun hprec_succ.2 (A.adjoint (y (r + 1)))
      have hterm2 :
          P_succ ((kalmanCovOp A C₀ γ (r + 1)) (P_r (kalmanMeanOp A C₀ γ m₀ y r))) =
            P_r (kalmanMeanOp A C₀ γ m₀ y r) :=
        DFunLike.congr_fun hprec_succ.2 (P_r (kalmanMeanOp A C₀ γ m₀ y r))
      rw [hterm1, hterm2, smul_add, smul_smul, mul_inv_cancel₀ hγ2, one_smul, ← smul_apply,
        ← hG_r, ihr, ← add_assoc]
      congr 1
      simp only [← map_add, ← map_smul]
      congr 1
      rw [natCast_smul_iterateAvg y (Nat.succ_pos r), Finset.sum_range_succ, add_comm]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · rw [natCast_smul_iterateAvg y hr]
  intro M_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hM_eq : M_n = (n : ℝ)⁻¹ • (γ ^ 2 • P₀ + (n : ℝ) • (A.adjoint.comp A)) := by
    dsimp only [M_n]
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · rw [mul_comm]
    · rw [inv_mul_cancel₀ hn_ne, one_smul]
  have hmain :
      M_n (kalmanMeanOp A C₀ γ m₀ y n) =
        A.adjoint (iterateAvg y n) + ((γ ^ 2 * (n : ℝ)⁻¹) • P₀) m₀ := by
    rw [hM_eq, smul_apply, hscaled n, smul_add, smul_smul, inv_mul_cancel₀ hn_ne, one_smul,
      smul_apply, smul_smul, mul_comm (n : ℝ)⁻¹]
    rfl
  refine ⟨hmain, fun hUnit ↦ ?_⟩
  have hinv := DFunLike.congr_fun (comp_ring_inverse_of_isUnit hUnit).2
    (kalmanMeanOp A C₀ γ m₀ y n)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hmain] at hinv
  exact hinv.symm

/-- Scalar Kalman filter covariance sequence $C_n$ starting from
$C_0 = \frac{\gamma^2}{\alpha} \sigma$. -/
noncomputable def scalarKalmanCov (A σ α γ : ℝ) : ℕ → ℝ
  | 0 => (γ ^ 2 / α) * σ
  | n + 1 =>
    let C := scalarKalmanCov A σ α γ n
    let K := C * A / (A ^ 2 * C + γ ^ 2)
    (1 - K * A) * C

/-- Scalar Kalman filter gain sequence $K_n$ (`\eqref{e:Kalman}`). -/
noncomputable def scalarKalmanGain (A σ α γ : ℝ) (n : ℕ) : ℝ :=
  let C := scalarKalmanCov A σ α γ n
  C * A / (A ^ 2 * C + γ ^ 2)

/-- Scalar Kalman filter mean sequence $m_n$ (`\eqref{e:Kalman}`). -/
noncomputable def scalarKalmanMean (A σ α γ m₀ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => m₀
  | n + 1 =>
    let K := scalarKalmanGain A σ α γ n
    K * y (n + 1) + (1 - K * A) * scalarKalmanMean A σ α γ m₀ y n

/-- Closed-form covariance identity (Lemma 2.4 `\label{l:KalmanIdent}`, scalar case):
$C_n = \left(\frac{\alpha}{\gamma^2 \sigma} + \frac{n A^2}{\gamma^2}\right)^{-1}
  = \frac{\gamma^2 \sigma}{\alpha + n A^2 \sigma}$. -/
theorem scalarKalmanCov_eq (A σ α γ : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    scalarKalmanCov A σ α γ n = γ ^ 2 * σ / (α + n * A ^ 2 * σ) := by
  induction n with
  | zero =>
    simp only [scalarKalmanCov, Nat.cast_zero, zero_mul, add_zero]
    ring
  | succ k ih =>
    simp only [scalarKalmanCov, ih]
    have hd1 : 0 < α + k * A ^ 2 * σ := by positivity
    have hd2 : 0 < α + (k + 1 : ℕ) * A ^ 2 * σ := by positivity
    have hγ2 : γ ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp [hd1.ne', hd2.ne', hγ2]
    ring

/-- Closed-form Kalman gain identity (Lemma 2.4 `\label{l:KalmanIdent}`, scalar case):
$K_{n+1} = \frac{A \sigma}{\alpha + (n + 1) A^2 \sigma}$. -/
theorem scalarKalmanGain_eq (A σ α γ : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    scalarKalmanGain A σ α γ n = A * σ / (α + (n + 1 : ℕ) * A ^ 2 * σ) := by
  simp only [scalarKalmanGain, scalarKalmanCov_eq A σ α γ hσ hα hγ n]
  have hd1 : 0 < α + n * A ^ 2 * σ := by positivity
  have hd2 : 0 < α + (n + 1 : ℕ) * A ^ 2 * σ := by positivity
  have hγ2 : γ ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp [hd1.ne', hd2.ne', hγ2]
  ring

/-- Closed-form batch mean formula (Lemma 2.4 `\label{l:KalmanIdent}`, scalar case):
for $n \ge 1$,
$$m_n = \frac{\alpha}{\alpha + n A^2 \sigma} m_0
  + \frac{n A \sigma}{\alpha + n A^2 \sigma} \bar{y}_n.$$ -/
theorem scalarKalmanMean_eq (A σ α γ m₀ : ℝ) (y : ℕ → ℝ)
    (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    scalarKalmanMean A σ α γ m₀ y n =
      (α / (α + n * A ^ 2 * σ)) * m₀ +
        (n * A * σ / (α + n * A ^ 2 * σ)) * iterateAvg y n := by
  induction n with
  | zero =>
    simp [scalarKalmanMean, div_self hα.ne']
  | succ k ih =>
    simp only [scalarKalmanMean, ih, scalarKalmanGain_eq A σ α γ hσ hα hγ k, iterateAvg_succ,
      smul_eq_mul]
    have hd1 : 0 < α + k * A ^ 2 * σ := by positivity
    have hd2 : 0 < α + (k + 1 : ℕ) * A ^ 2 * σ := by positivity
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
        iterateAvg_zero, zero_div, mul_zero]
      field_simp [hα.ne', hd2.ne']
      ring
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk1_ne' : (1 : ℝ) + k ≠ 0 := by positivity
      push_cast
      field_simp [hd1.ne', hd2.ne', hk_ne, hk1_ne, hk1_ne']
      ring

end KalmanAlgebra

end Papers.arxiv_2110_03045
