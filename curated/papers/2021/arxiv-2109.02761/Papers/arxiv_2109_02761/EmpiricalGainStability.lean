module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.Defs
public import Papers.arxiv_2109_02761.AnalyticEstimates

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Empirical Gain Stability on Compact Balls

This module proves deterministic Doeblin bounds, uniform Dobrushin contraction, row-difference
perturbation bounds, Lipschitz stability of the finite-particle diffusion map transition matrix,
uniform and Lipschitz bounds for the discrete Poisson potential, mean-square Lipschitz stability
of the empirical diffusion map gain, and linear fixed-point error stability for configurations
confined to a compact ball `B(0, R)` in `EuclideanSpace ℝ (Fin d)`.

All results in this file are proved under standard Lean axioms.
-/

open scoped BigOperators

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### Private Algebraic and Series Helpers -/

private lemma sq_sum_mul_le_sum_mul_sq {p a : Fin N → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k : Fin N, p k = 1) :
    (∑ k : Fin N, p k * a k) ^ 2 ≤ ∑ k : Fin N, p k * (a k) ^ 2 := by
  set c : ℝ := ∑ k : Fin N, p k * a k
  have hnn : 0 ≤ ∑ k : Fin N, p k * (a k - c) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
  have hexp : ∑ k : Fin N, p k * (a k - c) ^ 2 = (∑ k : Fin N, p k * (a k) ^ 2) - c ^ 2 := by
    have h1 : ∀ k, p k * (a k - c) ^ 2 =
        p k * (a k) ^ 2 - 2 * c * (p k * a k) + c ^ 2 * p k := fun k ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    dsimp only [c]; ring
  linarith

private lemma cauchy_schwarz_avg_sq [NeZero N] (f : Fin N → ℝ) :
    ((N : ℝ)⁻¹ * ∑ l : Fin N, f l) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, (f l) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  simpa only [← Finset.mul_sum] using sq_sum_mul_le_sum_mul_sq (p := fun _ : Fin N ↦ (N : ℝ)⁻¹)
    (a := f) (fun _ ↦ inv_nonneg.mpr hN_pos.le) (by simp [hN_pos.ne'])

private lemma abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable fun n ↦ |f n|) :
    |∑' n : ℕ, f n| ≤ ∑' n : ℕ, |f n| := by
  simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)

private lemma tsum_abs_le_of_le_geom {f : ℕ → ℝ} {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hle : ∀ n : ℕ, |f n| ≤ ρ ^ n * C) : |∑' n : ℕ, f n| ≤ C / (1 - ρ) := by
  have hg := (summable_geometric_of_lt_one hρ0 hρ1).mul_right C
  have hf := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hg
  have habs : |ρ| < 1 := by rwa [abs_of_nonneg hρ0]
  exact ((abs_tsum_le_tsum_abs hf).trans (hf.tsum_le_tsum hle hg)).trans_eq
    (by rw [tsum_mul_right, tsum_geometric_of_abs_lt_one habs, inv_mul_eq_div])

private lemma tsum_abs_le_of_le_geom_add_n_geom {f : ℕ → ℝ} {ρ A B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hle : ∀ n : ℕ, |f n| ≤ ρ ^ n * A + (n : ℝ) * ρ ^ (n - 1) * B) :
    |∑' n : ℕ, f n| ≤ A / (1 - ρ) + B / (1 - ρ) ^ 2 := by
  have habs : |ρ| < 1 := by rwa [abs_of_nonneg hρ0]
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs]
  have ha := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hb := hasSum_geometric_of_abs_lt_one habs; have hsum_A := hb.summable.mul_right A
  have hsum_n : Summable fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      ha.summable.add hb.summable
  have htsum_n : ∑' n : ℕ, (n : ℝ) * ρ ^ (n - 1) = (1 - ρ)⁻¹ ^ 2 := by
    rw [hsum_n.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ha.summable.tsum_add hb.summable, ha.tsum_eq, hb.tsum_eq]
    have h1m : 1 - ρ ≠ 0 := by linarith
    field_simp [h1m]; ring
  have hsum_B := hsum_n.mul_right B
  have hf := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle (hsum_A.add hsum_B)
  exact ((abs_tsum_le_tsum_abs hf).trans (hf.tsum_le_tsum hle (hsum_A.add hsum_B))).trans_eq
    (by rw [hsum_A.tsum_add hsum_B, tsum_mul_right, tsum_mul_right, hb.tsum_eq, htsum_n,
      inv_pow, inv_mul_eq_div, inv_mul_eq_div])

private lemma matrix_pow_sub_telescope (A B : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) :
    A ^ n - B ^ n = ∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show A ^ (n + 1) - B ^ (n + 1) = (A - B) * B ^ n + A * (A ^ n - B ^ n) by
      rw [pow_succ', pow_succ', Matrix.sub_mul, Matrix.mul_sub]; abel,
      ih, Finset.sum_range_succ', Finset.mul_sum,
      show A ^ 0 * (A - B) * B ^ (n + 1 - 1 - 0) = (A - B) * B ^ n by simp, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ']
    simp only [Matrix.mul_assoc]

private lemma markovMat_sub_split (ε : ℝ) (X Y : Fin N → EuclideanSpace ℝ (Fin d))
    (i j k : Fin N) :
    markovMat ε X i k - markovMat ε Y j k =
      (qTilde ε X i k - qTilde ε Y j k) / sEps ε Y j +
        markovMat ε X i k * (sEps ε Y j - sEps ε X i) / sEps ε Y j := by
  have h1 := (sEps_pos ε X i).ne'; have h2 := (sEps_pos ε Y j).ne'
  simp only [markovMat_apply]; field_simp [h1, h2]; ring

private lemma rInf_sub_eq_series [NeZero N] (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (k l : Fin N) :
    rInf ε X h k - rInf ε X h l = 2 * ε * (h (X k) - h (X l)) +
      ε * ∑' n : ℕ, (((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) k -
        ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) l) := by
  rw [rInf_apply, rInf_apply]; linarith [phiInf_sub_eq ε X h l k]

private lemma summable_hVec_row_diff [NeZero N] (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (k l : Fin N) :
    Summable (fun n : ℕ ↦ ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) k -
      ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) l) := by
  have hk := (summable_markovMat_pow_mulVec_centeredHVec ε X h k).comp_injective
    (add_left_injective 1)
  have hl := (summable_markovMat_pow_mulVec_centeredHVec ε X h l).comp_injective
    (add_left_injective 1)
  refine (hk.sub hl).congr fun n ↦ ?_
  have hch : centeredHVec ε X h = fun m ↦ hVec X h m - empMeanPi ε X h := by
    ext m; rw [centeredHVec_apply, hVec_apply]
  simp only [Function.comp_apply]
  rw [hch, markovMat_pow_mulVec_sub_const, markovMat_pow_mulVec_sub_const]; ring

private lemma hVec_osc_le {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {M_h : ℝ} (hbound : ∀ x, |h x| ≤ M_h) (a b : Fin N) :
    |hVec X h a - hVec X h b| ≤ 2 * M_h := by
  rw [hVec_apply, hVec_apply]; exact (abs_sub _ _).trans (by linarith [hbound (X a), hbound (X b)])

private lemma empGainInf_eq_cov_form (ε : ℝ) (Y : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    empGainInf ε Y h i = (1 / (2 * ε)) •
      ((∑ k : Fin N, (markovMat ε Y i k * (rInf ε Y h k - rInf ε Y h i)) • (Y k - Y i)) -
        (∑ l : Fin N, markovMat ε Y i l * (rInf ε Y h l - rInf ε Y h i)) •
          (∑ k : Fin N, markovMat ε Y i k • (Y k - Y i))) := by
  rw [empGainInf_apply, empGainOfR_eq_shifted]; congr 1
  have hre : ∀ j k : Fin N,
      (markovMat ε Y i j * markovMat ε Y i k * (rInf ε Y h j - rInf ε Y h k)) • (Y j - Y i) =
      (markovMat ε Y i k * (markovMat ε Y i j * (rInf ε Y h j - rInf ε Y h i))) • (Y j - Y i) -
      (markovMat ε Y i k * (rInf ε Y h k - rInf ε Y h i)) • (markovMat ε Y i j • (Y j - Y i)) :=
    fun j k ↦ by rw [smul_smul, ← sub_smul]; congr 1; ring
  simp_rw [hre, Finset.sum_sub_distrib]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_smul, ← Finset.sum_smul, sum_markovMat_eq_one, one_smul]
  · rw [Finset.sum_comm]; simp_rw [← Finset.smul_sum, ← Finset.sum_smul]

/-! ### Compact-Ball Doeblin Minorization and Dobrushin Contraction -/

/-- Minimum Gaussian kernel value `α_R = exp(-R² / ε)` on a ball of radius `R`. -/
def ballMinKernel (ε R : ℝ) : ℝ := Real.exp (-R ^ 2 / ε)
theorem ballMinKernel_def : ballMinKernel = fun ε R ↦ Real.exp (-R ^ 2 / ε) := by rfl
@[simp] theorem ballMinKernel_apply (ε R : ℝ) : ballMinKernel ε R = Real.exp (-R ^ 2 / ε) := by rfl
theorem ballMinKernel_pos (ε R : ℝ) : 0 < ballMinKernel ε R := Real.exp_pos _
theorem ballMinKernel_nonneg (ε R : ℝ) : 0 ≤ ballMinKernel ε R := (ballMinKernel_pos ε R).le
theorem ballMinKernel_le_one {ε R : ℝ} (hε : 0 < ε) : ballMinKernel ε R ≤ 1 := by
  rw [ballMinKernel_apply, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg R) hε.le)

/-- Uniform Dobrushin contraction rate `ρ_R = 1 - α_R^(3/2)` on a ball of radius `R`. -/
def dobrushinRate (ε R : ℝ) : ℝ := 1 - (ballMinKernel ε R) ^ ((3 : ℝ) / 2)
theorem dobrushinRate_def :
    dobrushinRate = fun ε R ↦ 1 - (ballMinKernel ε R) ^ ((3 : ℝ) / 2) := by rfl
@[simp] theorem dobrushinRate_apply (ε R : ℝ) :
    dobrushinRate ε R = 1 - (ballMinKernel ε R) ^ ((3 : ℝ) / 2) := by rfl
theorem dobrushinRate_lt_one (ε R : ℝ) : dobrushinRate ε R < 1 := by
  rw [dobrushinRate_apply]; linarith [Real.rpow_pos_of_pos (ballMinKernel_pos ε R) ((3 : ℝ) / 2)]
theorem dobrushinRate_nonneg {ε R : ℝ} (hε : 0 < ε) : 0 ≤ dobrushinRate ε R := by
  rw [dobrushinRate_apply]
  linarith [Real.rpow_le_one (ballMinKernel_nonneg ε R) (ballMinKernel_le_one hε)
    (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)]
theorem abs_dobrushinRate_lt_one {ε R : ℝ} (hε : 0 < ε) : |dobrushinRate ε R| < 1 := by
  rw [abs_of_nonneg (dobrushinRate_nonneg hε)]; exact dobrushinRate_lt_one ε R
theorem one_sub_dobrushinRate (ε R : ℝ) :
    1 - dobrushinRate ε R = (ballMinKernel ε R) ^ ((3 : ℝ) / 2) := by rw [dobrushinRate_apply]; ring
theorem ballMinKernel_rpow_three_halves_eq (ε R : ℝ) :
    (ballMinKernel ε R) ^ ((3 : ℝ) / 2) = ballMinKernel ε R * Real.sqrt (ballMinKernel ε R) := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (ballMinKernel_pos ε R),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Centered-midpoint bound for differences against any two rows of a row-stochastic matrix. -/
theorem abs_row_diff_mul_le_half_sum_abs [NeZero N] {p q v : Fin N → ℝ} {M : ℝ}
    (hp : ∑ m : Fin N, p m = 1) (hq : ∑ m : Fin N, q m = 1)
    (hv : ∀ i j : Fin N, |v i - v j| ≤ M) :
    |∑ m : Fin N, (p m - q m) * v m| ≤ (1 / 2) * M * ∑ m : Fin N, |p m - q m| := by
  set vmax := Finset.univ.sup' Finset.univ_nonempty v
  set vmin := Finset.univ.inf' Finset.univ_nonempty v; set mid : ℝ := (vmax + vmin) / 2
  obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  have hspan : vmax - vmin ≤ M := by
    dsimp only [vmax, vmin]; rw [himax, himin]; exact (le_abs_self _).trans (hv imax imin)
  have hv_mid : ∀ m : Fin N, |v m - mid| ≤ M / 2 := fun m ↦ by
    have := Finset.le_sup' v (Finset.mem_univ m); have := Finset.inf'_le v (Finset.mem_univ m)
    rw [abs_le]; dsimp only [mid]; constructor <;> linarith
  have hshift : ∑ m : Fin N, (p m - q m) * v m = ∑ m : Fin N, (p m - q m) * (v m - mid) := by
    have hzero : ∑ m : Fin N, (p m - q m) * mid = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp, hq, sub_self, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
  rw [hshift]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans ?_
  exact (Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (hv_mid m) (abs_nonneg _)).trans_eq (by rw [← Finset.sum_mul]; ring)

section BallDoeblin
variable {ε R : ℝ} (hε : 0 < ε) {X : Fin N → EuclideanSpace ℝ (Fin d)}
include hε

/-- Lower bound `ballMinKernel ε R ≤ gaussKernel ε (X i) (X j)` on `B(0, R)`. -/
theorem ballMinKernel_le_gaussKernel (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (i j : Fin N) :
    ballMinKernel ε R ≤ gaussKernel ε (X i) (X j) := by
  rw [ballMinKernel_apply, gaussKernel_apply]; apply Real.exp_le_exp.mpr
  have hdist : ‖X i - X j‖ ≤ 2 * R := by linarith [norm_sub_le (X i) (X j), hX i, hX j]
  have hsq : ‖X i - X j‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (X i - X j)]
  have hdiv : ‖X i - X j‖ ^ 2 / (4 * ε) ≤ R ^ 2 / ε :=
    (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq (by field_simp [hε.ne'])
  rw [neg_div, show -(1 / (4 * ε)) * ‖X i - X j‖ ^ 2 = -(‖X i - X j‖ ^ 2 / (4 * ε)) by ring]
  linarith

/-- Lower bound `ballMinKernel ε R * N ≤ empDegree ε X j` on `B(0, R)`. -/
theorem empDegree_ge_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (j : Fin N) :
    ballMinKernel ε R * (N : ℝ) ≤ empDegree ε X j := by
  rw [empDegree_apply, show ballMinKernel ε R * (N : ℝ) = ∑ _l : Fin N, ballMinKernel ε R by
    simp [mul_comm]]
  exact Finset.sum_le_sum fun l _ ↦ ballMinKernel_le_gaussKernel hε hX j l

/-- Two-sided bounds on `qTilde ε X i j` on `B(0, R)`. -/
theorem qTilde_bounds_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (i j : Fin N) :
    ballMinKernel ε R / Real.sqrt (N : ℝ) ≤ qTilde ε X i j ∧
      qTilde ε X i j ≤ 1 / Real.sqrt (ballMinKernel ε R * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hmin_pos := ballMinKernel_pos ε R; rw [qTilde_apply]
  exact ⟨div_le_div₀ (gaussKernel_nonneg ε (X i) (X j)) (ballMinKernel_le_gaussKernel hε hX i j)
      (Real.sqrt_pos.mpr (empDegree_pos ε X j)) (Real.sqrt_le_sqrt (empDegree_le_card hε.le X j)),
    div_le_div₀ zero_le_one (gaussKernel_le_one hε.le (X i) (X j))
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (empDegree_ge_on_ball hε hX j))⟩

/-- Two-sided bounds on `sEps ε X i` on `B(0, R)`. -/
theorem sEps_bounds_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (i : Fin N) :
    ballMinKernel ε R * Real.sqrt (N : ℝ) ≤ sEps ε X i ∧
      sEps ε X i ≤ Real.sqrt (N : ℝ) / Real.sqrt (ballMinKernel ε R) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hmin_pos := ballMinKernel_pos ε R
  have hsN := (Real.sqrt_pos.mpr hN_pos).ne'; have hsA := (Real.sqrt_pos.mpr hmin_pos).ne'
  rw [sEps_apply]; refine ⟨?_, ?_⟩
  · refine (Finset.sum_le_sum fun l _ ↦ (qTilde_bounds_on_ball hε hX i l).1).trans_eq' ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_eq_iff hsN, mul_assoc, Real.mul_self_sqrt hN_pos.le, mul_comm]
  · refine (Finset.sum_le_sum fun l _ ↦ (qTilde_bounds_on_ball hε hX i l).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul hmin_pos.le, mul_one_div]
    field_simp [hsN, hsA]; rw [Real.sq_sqrt hN_pos.le]

/-- Uniform Doeblin lower and upper bounds on `markovMat ε X i j` on `B(0, R)`. -/
theorem markovMat_bounds_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (i j : Fin N) :
    (ballMinKernel ε R) ^ ((3 : ℝ) / 2) / (N : ℝ) ≤ markovMat ε X i j ∧
      markovMat ε X i j ≤ 1 / ((ballMinKernel ε R) ^ ((3 : ℝ) / 2) * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hmin_pos := ballMinKernel_pos ε R
  have hsN := (Real.sqrt_pos.mpr hN_pos).ne'; have hsA := (Real.sqrt_pos.mpr hmin_pos).ne'
  obtain ⟨hq_lo, hq_hi⟩ := qTilde_bounds_on_ball hε hX i j
  obtain ⟨hs_lo, hs_hi⟩ := sEps_bounds_on_ball hε hX i
  rw [markovMat_apply]; refine ⟨?_, ?_⟩
  · refine (div_le_div₀ (qTilde_nonneg ε X i j) hq_lo (sEps_pos ε X i) hs_hi).trans_eq' ?_
    rw [ballMinKernel_rpow_three_halves_eq]
    field_simp [hN_pos.ne', hsN, hsA]; rw [Real.sq_sqrt hN_pos.le]
  · refine (div_le_div₀ (by positivity) hq_hi (by positivity) hs_lo).trans_eq ?_
    rw [Real.sqrt_mul hmin_pos.le, ballMinKernel_rpow_three_halves_eq]
    field_simp [hN_pos.ne', hmin_pos.ne', hsN, hsA]; rw [Real.sq_sqrt hN_pos.le]

/-- Total variation bound between any two rows of `markovMat ε X` on `B(0, R)`. -/
theorem sum_abs_markovMat_row_sub_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (k l : Fin N) :
    ∑ m : Fin N, |markovMat ε X k m - markovMat ε X l m| ≤ 2 * dobrushinRate ε R := by
  set c : ℝ := (ballMinKernel ε R) ^ ((3 : ℝ) / 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have hlo : ∀ a b : Fin N, 0 ≤ markovMat ε X a b - c / (N : ℝ) := fun a b ↦
    sub_nonneg.mpr (markovMat_bounds_on_ball hε hX a b).1
  have hsum_rem : ∀ a : Fin N, ∑ m : Fin N, (markovMat ε X a m - c / (N : ℝ)) = 1 - c := fun a ↦ by
    rw [Finset.sum_sub_distrib, sum_markovMat_eq_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_pos.ne']
  rw [show (∑ m : Fin N, |markovMat ε X k m - markovMat ε X l m|) =
      ∑ m : Fin N, |(markovMat ε X k m - c / (N : ℝ)) - (markovMat ε X l m - c / (N : ℝ))| from
    Finset.sum_congr rfl fun _ _ ↦ by ring_nf]
  refine (Finset.sum_le_sum fun m _ ↦ by
      simpa only [abs_of_nonneg (hlo k m), abs_of_nonneg (hlo l m)] using
        abs_sub (markovMat ε X k m - c / (N : ℝ)) (markovMat ε X l m - c / (N : ℝ))).trans_eq ?_
  rw [Finset.sum_add_distrib, hsum_rem k, hsum_rem l, dobrushinRate_apply]; dsimp only [c]; ring

/-- Single-step uniform Dobrushin oscillation contraction on `B(0, R)`. -/
theorem dobrushin_contraction_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    {v : Fin N → ℝ} {M : ℝ} (hv : ∀ i j : Fin N, |v i - v j| ≤ M) (k l : Fin N) :
    |(markovMat ε X).mulVec v k - (markovMat ε X).mulVec v l| ≤ dobrushinRate ε R * M := by
  have : NeZero N := ⟨(Fin.pos k).ne'⟩; have hM : 0 ≤ M := (abs_nonneg _).trans (hv k k)
  rw [show (markovMat ε X).mulVec v k - (markovMat ε X).mulVec v l =
      ∑ m : Fin N, (markovMat ε X k m - markovMat ε X l m) * v m by
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]]
  exact (abs_row_diff_mul_le_half_sum_abs (sum_markovMat_eq_one ε X k)
    (sum_markovMat_eq_one ε X l) hv).trans
    ((mul_le_mul_of_nonneg_left (sum_abs_markovMat_row_sub_le_on_ball hε hX k l)
      (by positivity)).trans_eq (by ring))

/-- Iterated uniform Dobrushin oscillation contraction for `(markovMat ε X) ^ n` on `B(0, R)`. -/
theorem dobrushin_contraction_pow_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (n : ℕ) {v : Fin N → ℝ} {M : ℝ} (hv : ∀ i j : Fin N, |v i - v j| ≤ M) (k l : Fin N) :
    |((markovMat ε X) ^ n).mulVec v k - ((markovMat ε X) ^ n).mulVec v l| ≤
      (dobrushinRate ε R) ^ n * M := by
  induction n generalizing k l with
  | zero => simpa using hv k l
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (dobrushin_contraction_on_ball hε hX (fun i j ↦ ih i j) k l).trans_eq
      (by rw [pow_succ', mul_assoc])

/-- Total variation contraction of row differences of `(markovMat ε X) ^ (n + 1)` on `B(0, R)`. -/
theorem sum_abs_markovMat_pow_succ_row_sub_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (n : ℕ) (k l : Fin N) :
    ∑ m : Fin N, |((markovMat ε X) ^ (n + 1)) k m - ((markovMat ε X) ^ (n + 1)) l m| ≤
      (dobrushinRate ε R) ^ n * ∑ m : Fin N, |markovMat ε X k m - markovMat ε X l m| := by
  have : NeZero N := ⟨(Fin.pos k).ne'⟩; set A := (markovMat ε X) ^ (n + 1)
  set s : Fin N → ℝ := fun m ↦ if 0 ≤ A k m - A l m then 1 else -1
  have hs_abs : ∀ m : Fin N, (A k m - A l m) * s m = |A k m - A l m| := fun m ↦ by
    dsimp only [s]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  have hs_osc : ∀ i j : Fin N, |s i - s j| ≤ 2 := fun i j ↦ by
    have hsi : |s i| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hsj : |s j| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    linarith [abs_sub (s i) (s j)]
  have hmul : A.mulVec s k - A.mulVec s l = ∑ m : Fin N, |A k m - A l m| := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, hs_abs]
  have hstep : A.mulVec s k - A.mulVec s l = ∑ m : Fin N,
      (markovMat ε X k m - markovMat ε X l m) * (((markovMat ε X) ^ n).mulVec s m) := by
    have hpow : A.mulVec s = (markovMat ε X).mulVec (((markovMat ε X) ^ n).mulVec s) := by
      dsimp only [A]; rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]; simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [← hmul, hstep]
  exact (le_abs_self _).trans
    ((abs_row_diff_mul_le_half_sum_abs (sum_markovMat_eq_one ε X k) (sum_markovMat_eq_one ε X l)
      (fun i j ↦ dobrushin_contraction_pow_on_ball hε hX n hs_osc i j)).trans_eq (by ring))

/-- Average-controlled row-difference bound for `(markovMat ε X) ^ n` (`n ≥ 1`) on `B(0, R)`. -/
theorem abs_markovMat_pow_mulVec_sub_le_avg (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin N → ℝ) (k l : Fin N) :
    |((markovMat ε X) ^ n).mulVec w k - ((markovMat ε X) ^ n).mulVec w l| ≤
      (dobrushinRate ε R) ^ (n - 1) * (2 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) *
        ((N : ℝ)⁻¹ * ∑ m : Fin N, |w m|) := by
  have hsingle : ∀ a : Fin N, |(markovMat ε X).mulVec w a| ≤
      (1 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) * ((N : ℝ)⁻¹ * ∑ m : Fin N, |w m|) := fun a ↦ by
    change |∑ m : Fin N, markovMat ε X a m * w m| ≤ _
    refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ by
      rw [abs_mul, abs_of_nonneg (markovMat_nonneg ε X a m)])).trans ?_
    exact (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (markovMat_bounds_on_ball hε hX a m).2 (abs_nonneg _)).trans_eq
      (by rw [← Finset.mul_sum]; ring)
  have hosc : ∀ i j : Fin N, |(markovMat ε X).mulVec w i - (markovMat ε X).mulVec w j| ≤
      (2 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) * ((N : ℝ)⁻¹ * ∑ m : Fin N, |w m|) := fun i j ↦
    (abs_sub _ _).trans ((add_le_add (hsingle i) (hsingle j)).trans_eq (by ring))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show ((markovMat ε X) ^ (m + 1)).mulVec w =
      ((markovMat ε X) ^ m).mulVec ((markovMat ε X).mulVec w) by
    rw [pow_succ, Matrix.mulVec_mulVec], Nat.add_sub_cancel]
  exact (dobrushin_contraction_pow_on_ball hε hX m hosc k l).trans_eq (by ring)

end BallDoeblin

/-! ### Lipschitz Stability of `markovMat` and Weighted Displacements on `B(0, R)` -/

/-- Explicit `N`-independent Lipschitz constant for `markovMat` on `B(0, R)`. -/
def lipTConst (ε R : ℝ) : ℝ := 3 * gaussLipConst ε / (ballMinKernel ε R) ^ (4 : ℝ)
theorem lipTConst_def :
    lipTConst = fun ε R ↦ 3 * gaussLipConst ε / (ballMinKernel ε R) ^ (4 : ℝ) := by rfl
@[simp] theorem lipTConst_apply (ε R : ℝ) :
    lipTConst ε R = 3 * gaussLipConst ε / (ballMinKernel ε R) ^ (4 : ℝ) := by rfl
theorem lipTConst_pos {ε : ℝ} (hε : 0 < ε) (R : ℝ) : 0 < lipTConst ε R :=
  div_pos (mul_pos (by norm_num) (gaussLipConst_pos hε))
    (Real.rpow_pos_of_pos (ballMinKernel_pos ε R) 4)
theorem lipTConst_nonneg {ε : ℝ} (hε : 0 < ε) (R : ℝ) : 0 ≤ lipTConst ε R := (lipTConst_pos hε R).le

/-- Explicit `N`-independent constant for `(∑_k |T_{ik} - T̄_{ik}|)²` on `B(0, R)`. -/
def lipTSqConst (ε R : ℝ) : ℝ := 8 * (lipTConst ε R) ^ 2
theorem lipTSqConst_def : lipTSqConst = fun ε R ↦ 8 * (lipTConst ε R) ^ 2 := by rfl
@[simp] theorem lipTSqConst_apply (ε R : ℝ) : lipTSqConst ε R = 8 * (lipTConst ε R) ^ 2 := by rfl
theorem lipTSqConst_pos {ε : ℝ} (hε : 0 < ε) (R : ℝ) : 0 < lipTSqConst ε R :=
  mul_pos (by norm_num) (pow_pos (lipTConst_pos hε R) 2)
theorem lipTSqConst_nonneg (ε R : ℝ) : 0 ≤ lipTSqConst ε R := by rw [lipTSqConst_apply]; positivity

/-- Explicit `N`-independent constant for `(∑_k ‖T_{ik}(X^k - X^i) - T̄_{ik}(X̄^k - X̄^i)‖)²`. -/
def lipTXSqConst (ε R : ℝ) : ℝ := 8 * R ^ 2 * lipTSqConst ε R + 4 / (ballMinKernel ε R) ^ (3 : ℝ)
theorem lipTXSqConst_def :
    lipTXSqConst = fun ε R ↦ 8 * R ^ 2 * lipTSqConst ε R + 4 / (ballMinKernel ε R) ^ (3 : ℝ) := by
  rfl
@[simp] theorem lipTXSqConst_apply (ε R : ℝ) :
    lipTXSqConst ε R = 8 * R ^ 2 * lipTSqConst ε R + 4 / (ballMinKernel ε R) ^ (3 : ℝ) := by rfl
theorem lipTXSqConst_pos (ε R : ℝ) : 0 < lipTXSqConst ε R :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (lipTSqConst_nonneg ε R))
    (div_pos (by norm_num) (Real.rpow_pos_of_pos (ballMinKernel_pos ε R) 3))
theorem lipTXSqConst_nonneg (ε R : ℝ) : 0 ≤ lipTXSqConst ε R := (lipTXSqConst_pos ε R).le

section LipTOnBall
variable {ε R : ℝ} (hε : 0 < ε) {X Xbar : Fin N → EuclideanSpace ℝ (Fin d)}
include hε

private lemma abs_empDegree_sub_le (i : Fin N) :
    |empDegree ε X i - empDegree ε Xbar i| ≤
      gaussLipConst ε * ((N : ℝ) * ‖X i - Xbar i‖ + ∑ l : Fin N, ‖X l - Xbar l‖) := by
  rw [empDegree_apply, empDegree_apply, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
    abs_gaussKernel_sub_le_add hε (X i) (X l) (Xbar i) (Xbar l))).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma abs_qTilde_sub_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R) (i k : Fin N) :
    |qTilde ε X i k - qTilde ε Xbar i k| ≤
      (gaussLipConst ε / ((ballMinKernel ε R) ^ ((3 : ℝ) / 2) * Real.sqrt (N : ℝ))) *
        (‖X i - Xbar i‖ + (3 / 2 : ℝ) * ‖X k - Xbar k‖ +
          (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hsqrtN_pos := Real.sqrt_pos.mpr hN_pos; have hL_nn := gaussLipConst_nonneg ε
  have hsum_nn : 0 ≤ ∑ l : Fin N, ‖X l - Xbar l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set α : ℝ := ballMinKernel ε R; have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hα32_pos : 0 < α ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hα_pos _
  have hα32_le_sqrt : α ^ ((3 : ℝ) / 2) ≤ Real.sqrt α := by
    dsimp only [α]; rw [ballMinKernel_rpow_three_halves_eq]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (ballMinKernel_le_one hε)
  set d₁ : ℝ := empDegree ε X k; set d₂ : ℝ := empDegree ε Xbar k
  have hsd₁_ge : Real.sqrt α * Real.sqrt (N : ℝ) ≤ Real.sqrt d₁ := by
    rw [← Real.sqrt_mul hα_pos.le]; exact Real.sqrt_le_sqrt (empDegree_ge_on_ball hε hX k)
  have hsd₂_ge : Real.sqrt α * Real.sqrt (N : ℝ) ≤ Real.sqrt d₂ := by
    rw [← Real.sqrt_mul hα_pos.le]; exact Real.sqrt_le_sqrt (empDegree_ge_on_ball hε hXbar k)
  have hsd₁_pos : 0 < Real.sqrt d₁ := Real.sqrt_pos.mpr (empDegree_pos ε X k)
  have hsd₂_pos : 0 < Real.sqrt d₂ := Real.sqrt_pos.mpr (empDegree_pos ε Xbar k)
  have hsplit : qTilde ε X i k - qTilde ε Xbar i k =
      (gaussKernel ε (X i) (X k) - gaussKernel ε (Xbar i) (Xbar k)) / Real.sqrt d₁ +
        gaussKernel ε (Xbar i) (Xbar k) * (Real.sqrt d₂ - Real.sqrt d₁) /
          (Real.sqrt d₁ * Real.sqrt d₂) := by
    rw [qTilde_apply, qTilde_apply]
    change gaussKernel ε (X i) (X k) / Real.sqrt d₁ -
        gaussKernel ε (Xbar i) (Xbar k) / Real.sqrt d₂ = _
    field_simp [hsd₁_pos.ne', hsd₂_pos.ne']; ring
  have hterm1 : |(gaussKernel ε (X i) (X k) - gaussKernel ε (Xbar i) (Xbar k)) / Real.sqrt d₁| ≤
      (gaussLipConst ε / (α ^ ((3 : ℝ) / 2) * Real.sqrt (N : ℝ))) *
        (‖X i - Xbar i‖ + ‖X k - Xbar k‖) := by
    rw [abs_div, abs_of_pos hsd₁_pos]
    exact (div_le_div₀ (mul_nonneg hL_nn (by positivity)) (abs_gaussKernel_sub_le_add hε _ _ _ _)
      (by positivity)
      ((mul_le_mul_of_nonneg_right hα32_le_sqrt hsqrtN_pos.le).trans hsd₁_ge)).trans_eq (by ring)
  have hsqrt_diff : |Real.sqrt d₂ - Real.sqrt d₁| = |d₂ - d₁| / (Real.sqrt d₂ + Real.sqrt d₁) := by
    have hprod : (Real.sqrt d₂ - Real.sqrt d₁) * (Real.sqrt d₂ + Real.sqrt d₁) = d₂ - d₁ := by
      nlinarith [Real.sq_sqrt (empDegree_pos ε X k).le, Real.sq_sqrt (empDegree_pos ε Xbar k).le]
    rw [← hprod, abs_mul, abs_of_pos (add_pos hsd₂_pos hsd₁_pos),
      mul_div_cancel_right₀ _ (add_pos hsd₂_pos hsd₁_pos).ne']
  have hden2 : 2 * (α ^ ((3 : ℝ) / 2) * (N : ℝ) * Real.sqrt (N : ℝ)) ≤
      (Real.sqrt d₂ + Real.sqrt d₁) * (Real.sqrt d₁ * Real.sqrt d₂) := by
    have hprod : α * (N : ℝ) ≤ Real.sqrt d₁ * Real.sqrt d₂ := by
      have : α * (N : ℝ) = (Real.sqrt α * Real.sqrt (N : ℝ)) * (Real.sqrt α * Real.sqrt (N : ℝ)) :=
        by nlinarith [Real.sq_sqrt hα_pos.le, Real.sq_sqrt hN_pos.le]
      rw [this]; exact mul_le_mul hsd₁_ge hsd₂_ge (by positivity) hsd₁_pos.le
    calc 2 * (α ^ ((3 : ℝ) / 2) * (N : ℝ) * Real.sqrt (N : ℝ))
        = (2 * (Real.sqrt α * Real.sqrt (N : ℝ))) * (α * (N : ℝ)) := by
          dsimp only [α]; rw [ballMinKernel_rpow_three_halves_eq]; ring
      _ ≤ _ := mul_le_mul (by linarith) hprod (by positivity) (by positivity)
  have hterm2 : |gaussKernel ε (Xbar i) (Xbar k) * (Real.sqrt d₂ - Real.sqrt d₁) /
      (Real.sqrt d₁ * Real.sqrt d₂)| ≤
      (gaussLipConst ε / (α ^ ((3 : ℝ) / 2) * Real.sqrt (N : ℝ))) *
        ((1 / 2 : ℝ) * ‖X k - Xbar k‖ +
          (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖)) := by
    rw [abs_div, abs_mul, abs_of_nonneg (gaussKernel_nonneg ε _ _),
      abs_of_pos (mul_pos hsd₁_pos hsd₂_pos), hsqrt_diff, mul_div_assoc', div_div,
      mul_comm (Real.sqrt d₂ + Real.sqrt d₁) (Real.sqrt d₁ * Real.sqrt d₂),
      mul_comm (Real.sqrt d₁ * Real.sqrt d₂)]
    have hprod_le : gaussKernel ε (Xbar i) (Xbar k) * |d₂ - d₁| ≤
        gaussLipConst ε * ((N : ℝ) * ‖X k - Xbar k‖ + ∑ l : Fin N, ‖X l - Xbar l‖) :=
      (mul_le_mul_of_nonneg_right (gaussKernel_le_one hε.le _ _) (abs_nonneg _)).trans
        (by rw [one_mul, abs_sub_comm]; exact abs_empDegree_sub_le hε k)
    exact (div_le_div₀ (mul_nonneg hL_nn (by positivity)) hprod_le (by positivity) hden2).trans_eq
      (by field_simp [hN_pos.ne', hsqrtN_pos.ne', hα32_pos.ne'])
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith [hterm1, hterm2])

/-- Entrywise Lipschitz stability of `markovMat` on `B(0, R)`. -/
theorem abs_markovMat_sub_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R) (i k : Fin N) :
    |markovMat ε X i k - markovMat ε Xbar i k| ≤
      (lipTConst ε R / (N : ℝ)) *
        (‖X i - Xbar i‖ + ‖X k - Xbar k‖ + (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hsqrtN_pos := Real.sqrt_pos.mpr hN_pos; have hL_nn := gaussLipConst_nonneg ε
  set α : ℝ := ballMinKernel ε R; have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hα4_pos : 0 < α ^ (4 : ℝ) := Real.rpow_pos_of_pos hα_pos 4
  have hα32_pos : 0 < α ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hα_pos _
  have hs_lo := (sEps_bounds_on_ball hε hXbar i).1; have hs_pos := sEps_pos ε Xbar i
  set avg : ℝ := (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖
  have havg_nn : 0 ≤ avg := mul_nonneg (inv_nonneg.mpr hN_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hs_diff : |sEps ε Xbar i - sEps ε X i| ≤
      (gaussLipConst ε * Real.sqrt (N : ℝ) / α ^ ((3 : ℝ) / 2)) * (‖X i - Xbar i‖ + 2 * avg) := by
    rw [abs_sub_comm, sEps_apply, sEps_apply, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ ↦ abs_qTilde_sub_le_on_ball hε hX hXbar i l)).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [avg]; field_simp [hN_pos.ne', hsqrtN_pos.ne', hα32_pos.ne']
    rw [Real.sq_sqrt hN_pos.le]; ring
  have hα4_eq : α ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) * α = α ^ (4 : ℝ) := by
    rw [← Real.rpow_add hα_pos, show ((3 : ℝ) / 2 + (3 : ℝ) / 2) = 3 by norm_num,
      ← Real.rpow_add_one hα_pos.ne']; norm_num
  have hα4_le : α ^ (4 : ℝ) ≤ α ^ ((3 : ℝ) / 2) * α := by
    rw [← hα4_eq]
    have h1 := Real.rpow_le_one hα_pos.le (ballMinKernel_le_one hε) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith [mul_pos hα32_pos hα_pos]
  have hterm1 : |(qTilde ε X i k - qTilde ε Xbar i k) / sEps ε Xbar i| ≤
      (gaussLipConst ε / (α ^ (4 : ℝ) * (N : ℝ))) *
        (‖X i - Xbar i‖ + (3 / 2 : ℝ) * ‖X k - Xbar k‖ + (1 / 2 : ℝ) * avg) := by
    rw [abs_div, abs_of_pos hs_pos]
    have hden : α ^ (4 : ℝ) * (N : ℝ) ≤
        (α ^ ((3 : ℝ) / 2) * Real.sqrt (N : ℝ)) * sEps ε Xbar i := by
      calc α ^ (4 : ℝ) * (N : ℝ)
          ≤ (α ^ ((3 : ℝ) / 2) * α) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [Real.mul_self_sqrt hN_pos.le]; exact mul_le_mul_of_nonneg_right hα4_le hN_pos.le
        _ = (α ^ ((3 : ℝ) / 2) * Real.sqrt (N : ℝ)) * (α * Real.sqrt (N : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs_lo (by positivity)
    calc |qTilde ε X i k - qTilde ε Xbar i k| / sEps ε Xbar i
        ≤ (gaussLipConst ε * (‖X i - Xbar i‖ + (3 / 2 : ℝ) * ‖X k - Xbar k‖ + (1 / 2 : ℝ) * avg)) /
            ((α ^ ((3 : ℝ) / 2) * Real.sqrt (N : ℝ)) * sEps ε Xbar i) := by
          rw [← div_div, ← div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (abs_qTilde_sub_le_on_ball hε hX hXbar i k) hs_pos.le
      _ ≤ (gaussLipConst ε * (‖X i - Xbar i‖ + (3 / 2 : ℝ) * ‖X k - Xbar k‖ + (1 / 2 : ℝ) * avg)) /
            (α ^ (4 : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg hL_nn (by positivity)) (by positivity) hden
      _ = _ := by ring
  have hterm2 : |markovMat ε X i k * (sEps ε Xbar i - sEps ε X i) / sEps ε Xbar i| ≤
      (gaussLipConst ε / (α ^ (4 : ℝ) * (N : ℝ))) * (‖X i - Xbar i‖ + 2 * avg) := by
    rw [abs_div, abs_mul, abs_of_nonneg (markovMat_nonneg ε X i k), abs_of_pos hs_pos]
    have hnum_nn : 0 ≤ (1 / (α ^ ((3 : ℝ) / 2) * (N : ℝ))) *
        ((gaussLipConst ε * Real.sqrt (N : ℝ) / α ^ ((3 : ℝ) / 2)) *
          (‖X i - Xbar i‖ + 2 * avg)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity))
    refine (div_le_div₀ hnum_nn
      (mul_le_mul (markovMat_bounds_on_ball hε hX i k).2 hs_diff (abs_nonneg _) (by positivity))
      (by positivity) hs_lo).trans_eq ?_
    field_simp [hN_pos.ne', hsqrtN_pos.ne', hα_pos.ne', hα32_pos.ne', hα4_pos.ne']
    rw [← hα4_eq]; ring
  rw [markovMat_sub_split ε X Xbar i i k, lipTConst_apply]
  have hfac_nn : 0 ≤ gaussLipConst ε / (α ^ (4 : ℝ) * (N : ℝ)) := by positivity
  calc |(qTilde ε X i k - qTilde ε Xbar i k) / sEps ε Xbar i +
          markovMat ε X i k * (sEps ε Xbar i - sEps ε X i) / sEps ε Xbar i|
      ≤ (gaussLipConst ε / (α ^ (4 : ℝ) * (N : ℝ))) *
          (2 * ‖X i - Xbar i‖ + (3 / 2 : ℝ) * ‖X k - Xbar k‖ + (5 / 2 : ℝ) * avg) :=
        (abs_add_le _ _).trans (by linarith [hterm1, hterm2])
    _ ≤ (gaussLipConst ε / (α ^ (4 : ℝ) * (N : ℝ))) *
          (3 * (‖X i - Xbar i‖ + ‖X k - Xbar k‖ + avg)) :=
        mul_le_mul_of_nonneg_left
          (by linarith [norm_nonneg (X i - Xbar i), norm_nonneg (X k - Xbar k), havg_nn]) hfac_nn
    _ = _ := by ring

/-- Row `ℓ¹` Lipschitz stability of `markovMat` on `B(0, R)`. -/
theorem sum_abs_markovMat_sub_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R) (i : Fin N) :
    ∑ k : Fin N, |markovMat ε X i k - markovMat ε Xbar i k| ≤
      lipTConst ε R * (‖X i - Xbar i‖ + 2 * ((N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  refine (Finset.sum_le_sum fun k _ ↦ abs_markovMat_sub_le_on_ball hε hX hXbar i k).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_pos.ne']; ring

/-- Squared row `ℓ¹` Lipschitz stability of `markovMat` on `B(0, R)`. -/
theorem sum_abs_markovMat_sub_sq_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R) (i : Fin N) :
    (∑ k : Fin N, |markovMat ε X i k - markovMat ε Xbar i k|) ^ 2 ≤
      lipTSqConst ε R *
        (‖X i - Xbar i‖ ^ 2 + (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖ ^ 2) := by
  have : NeZero N := ⟨(Fin.pos i).ne'⟩
  set a : ℝ := ‖X i - Xbar i‖; set b : ℝ := (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖
  have hb_nn : 0 ≤ b := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hsum := sum_abs_markovMat_sub_le_on_ball hε hX hXbar i
  have hcs := cauchy_schwarz_avg_sq (fun l : Fin N ↦ ‖X l - Xbar l‖)
  have hnn : 0 ≤ ∑ k : Fin N, |markovMat ε X i k - markovMat ε Xbar i k| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hab_nn : 0 ≤ a + 2 * b := by dsimp only [a]; linarith [norm_nonneg (X i - Xbar i)]
  have h1 : (∑ k : Fin N, |markovMat ε X i k - markovMat ε Xbar i k|) ^ 2 ≤
      (lipTConst ε R * (a + 2 * b)) ^ 2 := by nlinarith [mul_nonneg (lipTConst_nonneg hε R) hab_nn]
  rw [lipTSqConst_apply]; rw [mul_pow] at h1
  have hsq_ab : (a + 2 * b) ^ 2 ≤ 8 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg b]
  nlinarith [sq_nonneg (lipTConst ε R)]

/-- Squared row stability of `T_{ik}(X^k - X^i)` on `B(0, R)`. -/
theorem sum_norm_markovMat_smul_sub_sq_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R) (i : Fin N) :
    (∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
        markovMat ε Xbar i k • (Xbar k - Xbar i)‖) ^ 2 ≤
      lipTXSqConst ε R *
        (‖X i - Xbar i‖ ^ 2 + (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖ ^ 2) := by
  have : NeZero N := ⟨(Fin.pos i).ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hR : 0 ≤ R := (norm_nonneg (X i)).trans (hX i)
  set α : ℝ := ballMinKernel ε R; have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hα32_pos : 0 < α ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hα_pos _
  set S₁ : ℝ := ∑ k : Fin N, |markovMat ε X i k - markovMat ε Xbar i k|
  set S₂ : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, ‖X k - Xbar k‖
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS₂_nn : 0 ≤ S₂ := mul_nonneg (inv_nonneg.mpr hN_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hpt : ∀ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
      markovMat ε Xbar i k • (Xbar k - Xbar i)‖ ≤
      (2 * R) * |markovMat ε X i k - markovMat ε Xbar i k| +
        markovMat ε Xbar i k * (‖X k - Xbar k‖ + ‖X i - Xbar i‖) := fun k ↦ by
    rw [show markovMat ε X i k • (X k - X i) - markovMat ε Xbar i k • (Xbar k - Xbar i) =
        (markovMat ε X i k - markovMat ε Xbar i k) • (X k - X i) +
          markovMat ε Xbar i k • ((X k - Xbar k) - (X i - Xbar i)) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (markovMat_nonneg ε Xbar i k)]
    have h1 := mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (X k) (X i), hX k, hX i] :
      ‖X k - X i‖ ≤ 2 * R) (abs_nonneg (markovMat ε X i k - markovMat ε Xbar i k))
    have h2 := mul_le_mul_of_nonneg_left (norm_sub_le (X k - Xbar k) (X i - Xbar i))
      (markovMat_nonneg ε Xbar i k)
    linarith
  have hsum2 : ∑ k : Fin N, markovMat ε Xbar i k * (‖X k - Xbar k‖ + ‖X i - Xbar i‖) ≤
      (1 / α ^ ((3 : ℝ) / 2)) * (‖X i - Xbar i‖ + S₂) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
    have h1 : (1 : ℝ) ≤ 1 / α ^ ((3 : ℝ) / 2) :=
      (one_le_div hα32_pos).mpr (Real.rpow_le_one hα_pos.le (ballMinKernel_le_one hε) (by norm_num))
    have hle1 : ‖X i - Xbar i‖ ≤ (1 / α ^ ((3 : ℝ) / 2)) * ‖X i - Xbar i‖ := by
      nlinarith [norm_nonneg (X i - Xbar i)]
    have hle2 : ∑ k : Fin N, markovMat ε Xbar i k * ‖X k - Xbar k‖ ≤ (1 / α ^ ((3 : ℝ) / 2)) * S₂ :=
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (markovMat_bounds_on_ball hε hXbar i k).2 (norm_nonneg _)).trans_eq (by
          rw [← Finset.mul_sum]; dsimp only [S₂, α]; field_simp [hN_pos.ne', hα32_pos.ne'])
    linarith
  have hlin : ∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
      markovMat ε Xbar i k • (Xbar k - Xbar i)‖ ≤
      (2 * R) * S₁ + (1 / α ^ ((3 : ℝ) / 2)) * (‖X i - Xbar i‖ + S₂) :=
    ((Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])).trans (by linarith)
  have hα3_eq : (α ^ ((3 : ℝ) / 2)) ^ 2 = α ^ (3 : ℝ) := by
    rw [sq, ← Real.rpow_add hα_pos]; norm_num
  have hsq1 : (∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
      markovMat ε Xbar i k • (Xbar k - Xbar i)‖) ^ 2 ≤
      8 * R ^ 2 * S₁ ^ 2 + (4 / α ^ (3 : ℝ)) * (‖X i - Xbar i‖ ^ 2 + S₂ ^ 2) := by
    set u := (2 * R) * S₁; set v := (1 / α ^ ((3 : ℝ) / 2)) * (‖X i - Xbar i‖ + S₂)
    have hnn : 0 ≤ ∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
        markovMat ε Xbar i k • (Xbar k - Xbar i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hvu : (∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
        markovMat ε Xbar i k • (Xbar k - Xbar i)‖) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
      have : 0 ≤ u + v := by positivity
      nlinarith [sq_nonneg (u - v)]
    have hv2 : 2 * v ^ 2 ≤ (4 / α ^ (3 : ℝ)) * (‖X i - Xbar i‖ ^ 2 + S₂ ^ 2) := by
      dsimp only [v]; rw [mul_pow, one_div, inv_pow, hα3_eq, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖X i - Xbar i‖ - S₂)] :
        (‖X i - Xbar i‖ + S₂) ^ 2 ≤ 2 * (‖X i - Xbar i‖ ^ 2 + S₂ ^ 2))
        (inv_nonneg.mpr (Real.rpow_nonneg hα_pos.le 3))
      linarith
    have hu2 : 2 * u ^ 2 = 8 * R ^ 2 * S₁ ^ 2 := by dsimp only [u]; ring
    linarith
  have hS₁_sq := sum_abs_markovMat_sub_sq_le_on_ball hε hX hXbar i
  have hS₂_sq := cauchy_schwarz_avg_sq (fun l : Fin N ↦ ‖X l - Xbar l‖); rw [lipTXSqConst_apply]
  have hA := mul_le_mul_of_nonneg_left hS₁_sq (by positivity : 0 ≤ 8 * R ^ 2)
  have hB : (4 / α ^ (3 : ℝ)) * (‖X i - Xbar i‖ ^ 2 + S₂ ^ 2) ≤
      (4 / α ^ (3 : ℝ)) * (‖X i - Xbar i‖ ^ 2 + (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg (by norm_num) (Real.rpow_nonneg hα_pos.le 3))
  linarith

end LipTOnBall

/-! ### Uniform and Lipschitz Bounds for the Discrete Poisson Potential `rInf` on `B(0, R)` -/

/-- Uniform bound on `|rInf ε X h k - rInf ε X h l|` on `B(0, R)`. -/
def cGammaBall (ε R M_h : ℝ) : ℝ := 2 * ε * M_h * (2 + 1 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2))
theorem cGammaBall_def : cGammaBall = fun ε R M_h ↦
    2 * ε * M_h * (2 + 1 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) := by rfl
@[simp] theorem cGammaBall_apply (ε R M_h : ℝ) : cGammaBall ε R M_h =
    2 * ε * M_h * (2 + 1 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) := by rfl
theorem cGammaBall_nonneg {ε R M_h : ℝ} (hε : 0 < ε) (hM : 0 ≤ M_h) : 0 ≤ cGammaBall ε R M_h :=
  mul_nonneg (by positivity) (add_nonneg (by norm_num)
    (div_nonneg zero_le_one (Real.rpow_nonneg (ballMinKernel_nonneg ε R) _)))

/-- Lipschitz constant of `k ↦ rInf ε X h k` with respect to `‖X k - X l‖` on `B(0, R)`. -/
def cPhiBall (ε R L_h M_h : ℝ) : ℝ :=
  2 * ε * L_h + 2 * ε * M_h * gaussLipConst ε / (ballMinKernel ε R) ^ ((7 : ℝ) / 2)
theorem cPhiBall_def : cPhiBall = fun ε R L_h M_h ↦
    2 * ε * L_h + 2 * ε * M_h * gaussLipConst ε / (ballMinKernel ε R) ^ ((7 : ℝ) / 2) := by rfl
@[simp] theorem cPhiBall_apply (ε R L_h M_h : ℝ) : cPhiBall ε R L_h M_h =
    2 * ε * L_h + 2 * ε * M_h * gaussLipConst ε / (ballMinKernel ε R) ^ ((7 : ℝ) / 2) := by rfl
theorem cPhiBall_nonneg {ε R L_h M_h : ℝ} (hε : 0 < ε) (hL : 0 ≤ L_h) (hM : 0 ≤ M_h) :
    0 ≤ cPhiBall ε R L_h M_h :=
  add_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) (gaussLipConst_nonneg ε))
    (Real.rpow_nonneg (ballMinKernel_nonneg ε R) _))

section PhiLipOnBall
variable {ε R L_h M_h : ℝ} (hε : 0 < ε)
  {X : Fin N → EuclideanSpace ℝ (Fin d)} {h : EuclideanSpace ℝ (Fin d) → ℝ}
include hε

private lemma sum_abs_markovMat_row_sub_le_lip_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (k l : Fin N) :
    ∑ m : Fin N, |markovMat ε X k m - markovMat ε X l m| ≤
      (2 * gaussLipConst ε / (ballMinKernel ε R) ^ (2 : ℝ)) * ‖X k - X l‖ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have hsqrtN_pos := Real.sqrt_pos.mpr hN_pos; have hL_nn := gaussLipConst_nonneg ε
  set α : ℝ := ballMinKernel ε R; have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hα2_pos : 0 < α ^ (2 : ℝ) := Real.rpow_pos_of_pos hα_pos 2
  have hsqrtA_ne := (Real.sqrt_pos.mpr hα_pos).ne'
  have hs_lo := (sEps_bounds_on_ball hε hX l).1; have hs_pos := sEps_pos ε X l
  have hq_diff : ∀ m : Fin N, |qTilde ε X k m - qTilde ε X l m| ≤
      (gaussLipConst ε / Real.sqrt (α * (N : ℝ))) * ‖X k - X l‖ := fun m ↦ by
    rw [qTilde_apply, qTilde_apply, ← sub_div, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (empDegree_pos ε X m))]
    exact (div_le_div₀ (mul_nonneg hL_nn (norm_nonneg _))
      (abs_gaussKernel_sub_left_le hε (X k) (X l) (X m)) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (empDegree_ge_on_ball hε hX m))).trans_eq (by ring)
  have hs_diff : |sEps ε X l - sEps ε X k| ≤
      (gaussLipConst ε * Real.sqrt (N : ℝ) / Real.sqrt α) * ‖X k - X l‖ := by
    rw [abs_sub_comm, sEps_apply, sEps_apply, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ hq_diff m)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul hα_pos.le]
    field_simp [hsqrtN_pos.ne', hsqrtA_ne]; rw [Real.sq_sqrt hN_pos.le]
  have hα2_le : α ^ (2 : ℝ) ≤ α ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hα_pos (ballMinKernel_le_one hε) (by norm_num)
  have hsum_q : ∑ m : Fin N, |(qTilde ε X k m - qTilde ε X l m) / sEps ε X l| ≤
      (gaussLipConst ε / α ^ (2 : ℝ)) * ‖X k - X l‖ := by
    calc ∑ m : Fin N, |(qTilde ε X k m - qTilde ε X l m) / sEps ε X l|
        = (∑ m : Fin N, |qTilde ε X k m - qTilde ε X l m|) / sEps ε X l := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_div, abs_of_pos hs_pos]
      _ ≤ ((N : ℝ) * ((gaussLipConst ε / Real.sqrt (α * (N : ℝ))) * ‖X k - X l‖)) /
            (α * Real.sqrt (N : ℝ)) :=
          div_le_div₀ (by positivity)
            ((Finset.sum_le_sum fun m _ ↦ hq_diff m).trans_eq (by simp)) (by positivity) hs_lo
      _ = (gaussLipConst ε / α ^ ((3 : ℝ) / 2)) * ‖X k - X l‖ := by
          rw [Real.sqrt_mul hα_pos.le]; dsimp only [α]; rw [ballMinKernel_rpow_three_halves_eq]
          field_simp [hα_pos.ne', hsqrtN_pos.ne', hsqrtA_ne]; rw [Real.sq_sqrt hN_pos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hL_nn hα2_pos hα2_le) (norm_nonneg _)
  have hsum_s : ∑ m : Fin N, |markovMat ε X k m * (sEps ε X l - sEps ε X k) / sEps ε X l| ≤
      (gaussLipConst ε / α ^ (2 : ℝ)) * ‖X k - X l‖ := by
    calc ∑ m : Fin N, |markovMat ε X k m * (sEps ε X l - sEps ε X k) / sEps ε X l|
        = |sEps ε X l - sEps ε X k| / sEps ε X l := by
          have h1 : ∀ m, |markovMat ε X k m * (sEps ε X l - sEps ε X k) / sEps ε X l| =
              markovMat ε X k m * (|sEps ε X l - sEps ε X k| / sEps ε X l) := fun m ↦ by
            rw [abs_div, abs_mul, abs_of_nonneg (markovMat_nonneg ε X k m), abs_of_pos hs_pos,
              mul_div_assoc]
          simp_rw [h1, ← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
      _ ≤ ((gaussLipConst ε * Real.sqrt (N : ℝ) / Real.sqrt α) * ‖X k - X l‖) /
            (α * Real.sqrt (N : ℝ)) :=
          div_le_div₀ (by positivity) hs_diff (by positivity) hs_lo
      _ = (gaussLipConst ε / α ^ ((3 : ℝ) / 2)) * ‖X k - X l‖ := by
          dsimp only [α]; rw [ballMinKernel_rpow_three_halves_eq]
          field_simp [hα_pos.ne', hsqrtN_pos.ne', hsqrtA_ne]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hL_nn hα2_pos hα2_le) (norm_nonneg _)
  calc ∑ m : Fin N, |markovMat ε X k m - markovMat ε X l m|
      ≤ (∑ m : Fin N, |(qTilde ε X k m - qTilde ε X l m) / sEps ε X l|) +
          ∑ m : Fin N, |markovMat ε X k m * (sEps ε X l - sEps ε X k) / sEps ε X l| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ ↦ by
          rw [markovMat_sub_split ε X X k l m]; exact abs_add_le _ _
    _ ≤ (gaussLipConst ε / α ^ (2 : ℝ)) * ‖X k - X l‖ +
          (gaussLipConst ε / α ^ (2 : ℝ)) * ‖X k - X l‖ := add_le_add hsum_q hsum_s
    _ = _ := by ring

/-- Uniform bound on `|rInf ε X h k - rInf ε X h l|` on `B(0, R)`. -/
theorem abs_rInf_sub_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h) (k l : Fin N) :
    |rInf ε X h k - rInf ε X h l| ≤ cGammaBall ε R M_h := by
  have : NeZero N := ⟨(Fin.pos k).ne'⟩
  have htsum : |∑' n : ℕ, (((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) k -
        ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) l)| ≤
      2 * M_h / (ballMinKernel ε R) ^ ((3 : ℝ) / 2) := by
    rw [← one_sub_dobrushinRate ε R]
    refine tsum_abs_le_of_le_geom (dobrushinRate_nonneg hε) (dobrushinRate_lt_one ε R) fun n ↦ ?_
    refine (dobrushin_contraction_pow_on_ball hε hX (n + 1) (hVec_osc_le hbound) k l).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg (dobrushinRate_nonneg hε) n)
        (dobrushinRate_lt_one ε R).le) (by positivity)
  have hkl : |h (X k) - h (X l)| ≤ 2 * M_h := by
    simpa only [hVec_apply] using hVec_osc_le (X := X) hbound k l
  rw [rInf_sub_eq_series, cGammaBall_apply]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 * ε), abs_of_pos (by positivity : 0 < 2 * ε), abs_mul ε, abs_of_pos hε]
  have h1 := mul_le_mul_of_nonneg_left hkl (by positivity : 0 ≤ 2 * ε)
  have h2 := mul_le_mul_of_nonneg_left htsum hε.le
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Lipschitz bound on `|rInf ε X h k - rInf ε X h l|` in terms of `‖X k - X l‖` on `B(0, R)`. -/
theorem abs_rInf_sub_le_lip_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h)
    (hlip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (k l : Fin N) :
    |rInf ε X h k - rInf ε X h l| ≤ cPhiBall ε R L_h M_h * ‖X k - X l‖ := by
  have : NeZero N := ⟨(Fin.pos k).ne'⟩; have hα_pos := ballMinKernel_pos ε R
  have hα72 : (ballMinKernel ε R) ^ ((3 : ℝ) / 2) * (ballMinKernel ε R) ^ (2 : ℝ) =
      (ballMinKernel ε R) ^ ((7 : ℝ) / 2) := by rw [← Real.rpow_add hα_pos]; norm_num
  have hrow_lip := sum_abs_markovMat_row_sub_le_lip_on_ball hε hX k l
  have htsum : |∑' n : ℕ, (((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) k -
        ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) l)| ≤
      (2 * M_h * gaussLipConst ε / (ballMinKernel ε R) ^ ((7 : ℝ) / 2)) * ‖X k - X l‖ := by
    have h1 := tsum_abs_le_of_le_geom
      (f := fun n : ℕ ↦ ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) k -
        ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) l)
      (dobrushinRate_nonneg hε) (dobrushinRate_lt_one ε R)
      (C := 2 * M_h * gaussLipConst ε / (ballMinKernel ε R) ^ (2 : ℝ) * ‖X k - X l‖) fun n ↦ by
      rw [show ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) k -
          ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) l =
          ∑ m : Fin N, (((markovMat ε X) ^ (n + 1)) k m - ((markovMat ε X) ^ (n + 1)) l m) *
            hVec X h m by simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]]
      exact (abs_row_diff_mul_le_half_sum_abs (markovMat_pow_row_sum_eq_one ε X (n + 1) k)
        (markovMat_pow_row_sum_eq_one ε X (n + 1) l) (hVec_osc_le hbound)).trans
        ((mul_le_mul_of_nonneg_left
          ((sum_abs_markovMat_pow_succ_row_sub_le_on_ball hε hX n k l).trans
            (mul_le_mul_of_nonneg_left hrow_lip (pow_nonneg (dobrushinRate_nonneg hε) n)))
          (by positivity)).trans_eq (by ring))
    refine h1.trans_eq ?_; rw [one_sub_dobrushinRate, ← hα72]
    have hne1 := (Real.rpow_pos_of_pos hα_pos ((3 : ℝ) / 2)).ne'
    have hne2 := (Real.rpow_pos_of_pos hα_pos (2 : ℝ)).ne'; field_simp [hne1, hne2]
  rw [rInf_sub_eq_series, cPhiBall_apply]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 * ε), abs_of_pos (by positivity : 0 < 2 * ε), abs_mul ε, abs_of_pos hε]
  have h1 := mul_le_mul_of_nonneg_left (hlip (X k) (X l)) (by positivity : 0 ≤ 2 * ε)
  have h2 := mul_le_mul_of_nonneg_left htsum hε.le
  exact (add_le_add h1 h2).trans_eq (by ring)

end PhiLipOnBall

/-! ### Row-Difference Telescoping and Double-Difference Stability of `rInf` on `B(0, R)` -/

/-- Explicit `N`-independent local constant `C_{r1}` for `|(r_k - r_i) - (r̄_k - r̄_i)|`. -/
def cR1Ball (ε R L_h M_h : ℝ) : ℝ :=
  2 * ε * L_h + ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)
theorem cR1Ball_def : cR1Ball = fun ε R L_h M_h ↦
    2 * ε * L_h + ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((3 : ℝ) / 2) := by rfl
@[simp] theorem cR1Ball_apply (ε R L_h M_h : ℝ) : cR1Ball ε R L_h M_h =
    2 * ε * L_h + ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((3 : ℝ) / 2) := by rfl
theorem cR1Ball_nonneg {ε R L_h M_h : ℝ} (hε : 0 < ε) (hL : 0 ≤ L_h) (hM : 0 ≤ M_h) :
    0 ≤ cR1Ball ε R L_h M_h :=
  add_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) (lipTConst_nonneg hε R))
    (Real.rpow_nonneg (ballMinKernel_nonneg ε R) _))

/-- Explicit `N`-independent average-error constant `C_{r2}` for `|(r_k - r_i) - (r̄_k - r̄_i)|`. -/
def cR2Ball (ε R L_h M_h : ℝ) : ℝ :=
  2 * ε * L_h / (ballMinKernel ε R) ^ (3 : ℝ) +
    (4 * ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) +
    (6 * ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((9 : ℝ) / 2))
theorem cR2Ball_def : cR2Ball = fun ε R L_h M_h ↦
    2 * ε * L_h / (ballMinKernel ε R) ^ (3 : ℝ) +
      (4 * ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) +
      (6 * ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((9 : ℝ) / 2)) := by rfl
@[simp] theorem cR2Ball_apply (ε R L_h M_h : ℝ) : cR2Ball ε R L_h M_h =
    2 * ε * L_h / (ballMinKernel ε R) ^ (3 : ℝ) +
      (4 * ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) +
      (6 * ε * M_h * lipTConst ε R / (ballMinKernel ε R) ^ ((9 : ℝ) / 2)) := by rfl
theorem cR2Ball_nonneg {ε R L_h M_h : ℝ} (hε : 0 < ε) (hL : 0 ≤ L_h) (hM : 0 ≤ M_h) :
    0 ≤ cR2Ball ε R L_h M_h := by
  rw [cR2Ball_apply]; have hlt := lipTConst_nonneg hε R
  have ha := Real.rpow_nonneg (ballMinKernel_nonneg ε R)
  exact add_nonneg (add_nonneg (div_nonneg (by positivity) (ha _))
    (div_nonneg (mul_nonneg (by positivity) hlt) (ha _)))
    (div_nonneg (mul_nonneg (by positivity) hlt) (ha _))

section RRBarOnBall
variable {ε R L_h M_h : ℝ} (hε : 0 < ε)
  {X Xbar : Fin N → EuclideanSpace ℝ (Fin d)} {h : EuclideanSpace ℝ (Fin d) → ℝ}
include hε

/-- Row-difference telescoping bound for `(T^n - T̄^n) w` on `B(0, R)` (`n ≥ 1`). -/
theorem abs_markovMat_pow_sub_bar_le_on_ball
    (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R)
    {w : Fin N → ℝ} {M : ℝ} (hw : ∀ a b : Fin N, |w a - w b| ≤ M)
    {n : ℕ} (hn : 1 ≤ n) (k i : Fin N) :
    |(((markovMat ε X) ^ n).mulVec w k - ((markovMat ε X) ^ n).mulVec w i) -
        (((markovMat ε Xbar) ^ n).mulVec w k - ((markovMat ε Xbar) ^ n).mulVec w i)| ≤
      (1 / 2) * M * (dobrushinRate ε R) ^ (n - 1) *
          ((∑ l : Fin N, |markovMat ε X k l - markovMat ε Xbar k l|) +
            ∑ l : Fin N, |markovMat ε X i l - markovMat ε Xbar i l|) +
        ((n - 1 : ℕ) : ℝ) * (M / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) *
          (dobrushinRate ε R) ^ (n - 2) *
          ((N : ℝ)⁻¹ * ∑ m : Fin N, ∑ l : Fin N, |markovMat ε X m l - markovMat ε Xbar m l|) := by
  have : NeZero N := ⟨(Fin.pos k).ne'⟩
  set T := markovMat ε X; set Tb := markovMat ε Xbar
  set ρ := dobrushinRate ε R; set α := ballMinKernel ε R
  set τ : Fin N → ℝ := fun m ↦ ∑ l : Fin N, |T m l - Tb m l|
  have hM : 0 ≤ M := (abs_nonneg _).trans (hw k k); have hρ_nn := dobrushinRate_nonneg (R := R) hε
  have hdiff_eq : ((T ^ n).mulVec w k - (T ^ n).mulVec w i) -
      ((Tb ^ n).mulVec w k - (Tb ^ n).mulVec w i) =
      ∑ j ∈ Finset.range n, ((T ^ j * (T - Tb) * Tb ^ (n - 1 - j)).mulVec w k -
        (T ^ j * (T - Tb) * Tb ^ (n - 1 - j)).mulVec w i) := by
    have htele : (T ^ n).mulVec w - (Tb ^ n).mulVec w =
        ∑ j ∈ Finset.range n, (T ^ j * (T - Tb) * Tb ^ (n - 1 - j)).mulVec w := by
      rw [← Matrix.sub_mulVec, matrix_pow_sub_telescope T Tb n]
      ext a; simp only [Matrix.sum_mulVec, Finset.sum_apply]
    have hk := congrFun htele k; have hi := congrFun htele i
    simp only [Pi.sub_apply, Finset.sum_apply] at hk hi; rw [Finset.sum_sub_distrib]; linarith
  have hstep_v : ∀ (j : ℕ) (m : Fin N),
      |((T - Tb).mulVec ((Tb ^ (n - 1 - j)).mulVec w)) m| ≤
        (1 / 2) * (ρ ^ (n - 1 - j) * M) * τ m := fun j m ↦ by
    rw [show ((T - Tb).mulVec ((Tb ^ (n - 1 - j)).mulVec w)) m =
        ∑ l : Fin N, (T m l - Tb m l) * ((Tb ^ (n - 1 - j)).mulVec w l) by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]]
    exact abs_row_diff_mul_le_half_sum_abs (sum_markovMat_eq_one ε X m)
      (sum_markovMat_eq_one ε Xbar m)
      (fun a b ↦ dobrushin_contraction_pow_on_ball hε hXbar (n - 1 - j) hw a b)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hdiff_eq, Finset.sum_range_succ']
  have hj0 : |(T ^ 0 * (T - Tb) * Tb ^ (r + 1 - 1 - 0)).mulVec w k -
      (T ^ 0 * (T - Tb) * Tb ^ (r + 1 - 1 - 0)).mulVec w i| ≤
      (1 / 2) * M * ρ ^ r * (τ k + τ i) := by
    simp only [pow_zero, Matrix.one_mul, Nat.add_sub_cancel, Nat.sub_zero, ← Matrix.mulVec_mulVec]
    have hk0 := hstep_v 0 k; have hi0 := hstep_v 0 i
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at hk0 hi0
    exact (abs_sub _ _).trans (by linarith)
  have hrest : |∑ j ∈ Finset.range r,
      ((T ^ (j + 1) * (T - Tb) * Tb ^ (r + 1 - 1 - (j + 1))).mulVec w k -
        (T ^ (j + 1) * (T - Tb) * Tb ^ (r + 1 - 1 - (j + 1))).mulVec w i)| ≤
      (r : ℝ) * (M / α ^ ((3 : ℝ) / 2)) * ρ ^ (r + 1 - 2) * ((N : ℝ)⁻¹ * ∑ m : Fin N, τ m) := by
    have hterm : ∀ j ∈ Finset.range r,
        |(T ^ (j + 1) * (T - Tb) * Tb ^ (r + 1 - 1 - (j + 1))).mulVec w k -
          (T ^ (j + 1) * (T - Tb) * Tb ^ (r + 1 - 1 - (j + 1))).mulVec w i| ≤
        (M / α ^ ((3 : ℝ) / 2)) * ρ ^ (r + 1 - 2) * ((N : ℝ)⁻¹ * ∑ m : Fin N, τ m) := fun j hj ↦ by
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hmv : ∀ a : Fin N, (T ^ (j + 1) * (T - Tb) * Tb ^ (r + 1 - 1 - (j + 1))).mulVec w a =
          (T ^ (j + 1)).mulVec ((T - Tb).mulVec ((Tb ^ (r + 1 - 1 - (j + 1))).mulVec w)) a :=
        fun a ↦ by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hmv k, hmv i]
      have havg := abs_markovMat_pow_mulVec_sub_le_avg hε hX (Nat.succ_le_succ (Nat.zero_le j))
        ((T - Tb).mulVec ((Tb ^ (r + 1 - 1 - (j + 1))).mulVec w)) k i
      have hsum_v : ∑ m : Fin N,
          |(T - Tb).mulVec ((Tb ^ (r + 1 - 1 - (j + 1))).mulVec w) m| ≤
          (1 / 2) * (ρ ^ (r + 1 - 1 - (j + 1)) * M) * ∑ m : Fin N, τ m :=
        (Finset.sum_le_sum fun m _ ↦ hstep_v (j + 1) m).trans_eq (Finset.mul_sum _ _ _).symm
      refine (by simpa [T, ρ, α] using havg : _ ≤ _).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_v (inv_nonneg.mpr (Nat.cast_nonneg N)))
          (mul_nonneg (pow_nonneg hρ_nn j)
            (div_nonneg (by norm_num) (Real.rpow_nonneg (ballMinKernel_nonneg ε R) _)))).trans_eq
          ?_)
      calc ρ ^ j * (2 / α ^ ((3 : ℝ) / 2)) *
            ((N : ℝ)⁻¹ * ((1 / 2) * (ρ ^ (r + 1 - 1 - (j + 1)) * M) * ∑ m : Fin N, τ m))
          = (M / α ^ ((3 : ℝ) / 2)) * (ρ ^ j * ρ ^ (r + 1 - 1 - (j + 1))) *
              ((N : ℝ)⁻¹ * ∑ m : Fin N, τ m) := by ring
        _ = _ := by rw [← pow_add, show j + (r + 1 - 1 - (j + 1)) = r + 1 - 2 by omega]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  simp only [Nat.add_sub_cancel, Nat.sub_zero] at hj0 hrest ⊢
  exact (abs_add_le _ _).trans (by dsimp only [T, Tb, ρ, α, τ] at hj0 hrest ⊢; linarith)

/-- Double-difference Lipschitz stability of `rInf` on `B(0, R)`. -/
theorem abs_rInf_double_diff_le_on_ball
    (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R)
    (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h)
    (hlip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (i k : Fin N) :
    |(rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i)| ≤
      cR1Ball ε R L_h M_h * (‖X i - Xbar i‖ + ‖X k - Xbar k‖) +
        cR2Ball ε R L_h M_h * ((N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖) := by
  have : NeZero N := ⟨(Fin.pos k).ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  set T := markovMat ε X; set Tb := markovMat ε Xbar; set ρ := dobrushinRate ε R
  set α := ballMinKernel ε R; set τ : Fin N → ℝ := fun m ↦ ∑ l : Fin N, |T m l - Tb m l|
  set avgD : ℝ := (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖
  have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hdecomp : (rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i) =
      2 * ε * ((h (X k) - h (Xbar k)) - (h (X i) - h (Xbar i))) +
        ε * ∑' n : ℕ, (((T ^ (n + 1)).mulVec (hVec X h) k - (T ^ (n + 1)).mulVec (hVec X h) i) -
          ((Tb ^ (n + 1)).mulVec (hVec Xbar h) k - (Tb ^ (n + 1)).mulVec (hVec Xbar h) i)) := by
    rw [rInf_sub_eq_series, rInf_sub_eq_series]
    have hts := (summable_hVec_row_diff ε X h k i).tsum_sub (summable_hVec_row_diff ε Xbar h k i)
    dsimp only [T, Tb]; rw [hts]; ring
  set A : ℝ := M_h * (τ k + τ i) + (2 * L_h / α ^ ((3 : ℝ) / 2)) * avgD
  set B : ℝ := (2 * M_h / α ^ ((3 : ℝ) / 2)) * ((N : ℝ)⁻¹ * ∑ m : Fin N, τ m)
  have htsum : |∑' n : ℕ, (((T ^ (n + 1)).mulVec (hVec X h) k - (T ^ (n + 1)).mulVec (hVec X h) i) -
        ((Tb ^ (n + 1)).mulVec (hVec Xbar h) k - (Tb ^ (n + 1)).mulVec (hVec Xbar h) i))| ≤
      A / α ^ ((3 : ℝ) / 2) + B / α ^ (3 : ℝ) := by
    have hα3 : (α ^ ((3 : ℝ) / 2)) ^ 2 = α ^ (3 : ℝ) := by
      rw [sq, ← Real.rpow_add hα_pos]; norm_num
    rw [← hα3, ← one_sub_dobrushinRate ε R]
    refine tsum_abs_le_of_le_geom_add_n_geom (dobrushinRate_nonneg hε) (dobrushinRate_lt_one ε R)
      fun n ↦ ?_
    rw [show ((T ^ (n + 1)).mulVec (hVec X h) k - (T ^ (n + 1)).mulVec (hVec X h) i) -
        ((Tb ^ (n + 1)).mulVec (hVec Xbar h) k - (Tb ^ (n + 1)).mulVec (hVec Xbar h) i) =
        (((T ^ (n + 1)).mulVec (hVec X h) k - (T ^ (n + 1)).mulVec (hVec X h) i) -
          ((Tb ^ (n + 1)).mulVec (hVec X h) k - (Tb ^ (n + 1)).mulVec (hVec X h) i)) +
        ((Tb ^ (n + 1)).mulVec (hVec X h - hVec Xbar h) k -
          (Tb ^ (n + 1)).mulVec (hVec X h - hVec Xbar h) i) by
      simp only [Matrix.mulVec_sub, Pi.sub_apply]; ring]
    have hpart1 := abs_markovMat_pow_sub_bar_le_on_ball hε hX hXbar (hVec_osc_le (X := X) hbound)
      (Nat.succ_le_succ (Nat.zero_le n)) k i
    have hpart2 : |(Tb ^ (n + 1)).mulVec (hVec X h - hVec Xbar h) k -
        (Tb ^ (n + 1)).mulVec (hVec X h - hVec Xbar h) i| ≤
        ρ ^ n * ((2 * L_h / α ^ ((3 : ℝ) / 2)) * avgD) := by
      have hsum_h : ∑ m : Fin N, |(hVec X h - hVec Xbar h) m| ≤
          L_h * ∑ m : Fin N, ‖X m - Xbar m‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
        simp only [Pi.sub_apply, hVec_apply]; exact hlip (X m) (Xbar m)
      have havg := abs_markovMat_pow_mulVec_sub_le_avg hε hXbar
        (Nat.succ_le_succ (Nat.zero_le n)) (hVec X h - hVec Xbar h) k i
      exact (by simpa [Tb, ρ, α] using havg : _ ≤ _).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_h (inv_nonneg.mpr hN_pos.le))
          (mul_nonneg (pow_nonneg (dobrushinRate_nonneg hε) n)
            (div_nonneg (by norm_num) (Real.rpow_nonneg hα_pos.le _)))).trans_eq
          (by dsimp only [avgD]; ring))
    have h2 : n + 1 - 1 = n := Nat.add_sub_cancel n 1; have h3 : n + 1 - 2 = n - 1 := by omega
    simp only [T, Tb, h2, h3] at hpart1 ⊢
    exact (abs_add_le _ _).trans (by dsimp only [A, B]; linarith)
  have hτ_pt : ∀ m : Fin N, τ m ≤ lipTConst ε R * (‖X m - Xbar m‖ + 2 * avgD) :=
    fun m ↦ sum_abs_markovMat_sub_le_on_ball hε hX hXbar m
  have hτ_avg : (N : ℝ)⁻¹ * ∑ m : Fin N, τ m ≤ 3 * lipTConst ε R * avgD := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hτ_pt m)
      (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [avgD]; field_simp [hN_pos.ne']; ring
  have hα3 : α ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) = α ^ (3 : ℝ) := by
    rw [← Real.rpow_add hα_pos]; norm_num
  have hα92 : α ^ ((3 : ℝ) / 2) * α ^ (3 : ℝ) = α ^ ((9 : ℝ) / 2) := by
    rw [← Real.rpow_add hα_pos]; norm_num
  have hne32 := (Real.rpow_pos_of_pos hα_pos ((3 : ℝ) / 2)).ne'
  have hne3 := (Real.rpow_pos_of_pos hα_pos (3 : ℝ)).ne'
  have hne92 := (Real.rpow_pos_of_pos hα_pos ((9 : ℝ) / 2)).ne'
  have hA_le : A / α ^ ((3 : ℝ) / 2) ≤
      (M_h * lipTConst ε R / α ^ ((3 : ℝ) / 2)) * (‖X i - Xbar i‖ + ‖X k - Xbar k‖) +
        (4 * M_h * lipTConst ε R / α ^ ((3 : ℝ) / 2) + 2 * L_h / α ^ (3 : ℝ)) * avgD := by
    have hA_bd : A ≤ M_h * lipTConst ε R * (‖X i - Xbar i‖ + ‖X k - Xbar k‖ + 4 * avgD) +
        (2 * L_h / α ^ ((3 : ℝ) / 2)) * avgD := by
      have hτki : τ k + τ i ≤ lipTConst ε R * (‖X i - Xbar i‖ + ‖X k - Xbar k‖ + 4 * avgD) := by
        linarith [hτ_pt k, hτ_pt i]
      dsimp only [A]; nlinarith [mul_le_mul_of_nonneg_left hτki hM]
    exact (div_le_div_of_nonneg_right hA_bd (Real.rpow_nonneg hα_pos.le _)).trans_eq
      (by field_simp [hne32, hne3]; rw [← hα3]; ring)
  have hB_le : B / α ^ (3 : ℝ) ≤ (6 * M_h * lipTConst ε R / α ^ ((9 : ℝ) / 2)) * avgD := by
    have hB_bd : B ≤ (2 * M_h / α ^ ((3 : ℝ) / 2)) * (3 * lipTConst ε R * avgD) :=
      mul_le_mul_of_nonneg_left hτ_avg (div_nonneg (by positivity) (Real.rpow_nonneg hα_pos.le _))
    exact (div_le_div_of_nonneg_right hB_bd (Real.rpow_nonneg hα_pos.le _)).trans_eq
      (by field_simp [hne32, hne3, hne92]; rw [← hα92]; ring)
  have hhead : |2 * ε * ((h (X k) - h (Xbar k)) - (h (X i) - h (Xbar i)))| ≤
      2 * ε * L_h * (‖X i - Xbar i‖ + ‖X k - Xbar k‖) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hlip _ _) (hlip _ _)))
      (by positivity)).trans_eq (by ring)
  rw [hdecomp, cR1Ball_apply, cR2Ball_apply]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul ε, abs_of_pos hε]
  have h1 := mul_le_mul_of_nonneg_left htsum hε.le
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) hε.le
  calc _ ≤ 2 * ε * L_h * (‖X i - Xbar i‖ + ‖X k - Xbar k‖) +
        ε * (((M_h * lipTConst ε R / α ^ ((3 : ℝ) / 2)) * (‖X i - Xbar i‖ + ‖X k - Xbar k‖) +
          (4 * M_h * lipTConst ε R / α ^ ((3 : ℝ) / 2) + 2 * L_h / α ^ (3 : ℝ)) * avgD) +
          (6 * M_h * lipTConst ε R / α ^ ((9 : ℝ) / 2)) * avgD) := by linarith
    _ = _ := by dsimp only [α, avgD]; ring

/-- Sum-of-squares double-difference bound for `rInf` on `B(0, R)`. -/
theorem sum_sq_rInf_double_diff_le_on_ball
    (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R)
    (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h)
    (hL : 0 ≤ L_h) (hlip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (i : Fin N) :
    ∑ k : Fin N, ((rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i)) ^ 2 ≤
      4 * (cR1Ball ε R L_h M_h) ^ 2 * (N : ℝ) * ‖X i - Xbar i‖ ^ 2 +
        4 * ((cR1Ball ε R L_h M_h) ^ 2 + (cR2Ball ε R L_h M_h) ^ 2) *
          ∑ m : Fin N, ‖X m - Xbar m‖ ^ 2 := by
  have : NeZero N := ⟨(Fin.pos i).ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  set C1 := cR1Ball ε R L_h M_h; set C2 := cR2Ball ε R L_h M_h
  set avgD : ℝ := (N : ℝ)⁻¹ * ∑ l : Fin N, ‖X l - Xbar l‖
  have havg_nn : 0 ≤ avgD := mul_nonneg (inv_nonneg.mpr hN_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hpt : ∀ k : Fin N,
      ((rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i)) ^ 2 ≤
        4 * C1 ^ 2 * ‖X i - Xbar i‖ ^ 2 + 4 * C1 ^ 2 * ‖X k - Xbar k‖ ^ 2 +
          2 * C2 ^ 2 * avgD ^ 2 := fun k ↦ by
    have habs := abs_rInf_double_diff_le_on_ball hε hX hXbar hM hbound hlip i k
    set u := C1 * (‖X i - Xbar i‖ + ‖X k - Xbar k‖); set v := C2 * avgD
    have hu_nn : 0 ≤ u := mul_nonneg (cR1Ball_nonneg hε hL hM) (by positivity)
    have hv_nn : 0 ≤ v := mul_nonneg (cR2Ball_nonneg hε hL hM) havg_nn
    have hsq1 : ((rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i)) ^ 2 ≤
        2 * u ^ 2 + 2 * v ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i)),
        sq_nonneg (u - v)]
    have hu2 : 2 * u ^ 2 ≤ 4 * C1 ^ 2 * ‖X i - Xbar i‖ ^ 2 + 4 * C1 ^ 2 * ‖X k - Xbar k‖ ^ 2 := by
      dsimp only [u]; rw [mul_pow]
      nlinarith [sq_nonneg C1, sq_nonneg (‖X i - Xbar i‖ - ‖X k - Xbar k‖)]
    have hv2 : 2 * v ^ 2 = 2 * C2 ^ 2 * avgD ^ 2 := by dsimp only [v]; ring
    linarith
  have hN_avg : (N : ℝ) * avgD ^ 2 ≤ ∑ k : Fin N, ‖X k - Xbar k‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (cauchy_schwarz_avg_sq fun l : Fin N ↦ ‖X l - Xbar l‖)
      hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
  have hsum_nn : 0 ≤ ∑ m : Fin N, ‖X m - Xbar m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (Finset.sum_le_sum fun k _ ↦ hpt k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
  nlinarith [sq_nonneg C2]

end RRBarOnBall

/-! ### Uniform Bound and Mean-Square Lipschitz Stability of `empGainInf` on `B(0, R)` -/

/-- Explicit `N`-independent uniform bound on `‖empGainInf ε X h i‖` on `B(0, R)`. -/
def kBoundBall (ε R L_h M_h : ℝ) : ℝ := (2 * R ^ 2 / ε) * cPhiBall ε R L_h M_h
theorem kBoundBall_def :
    kBoundBall = fun ε R L_h M_h ↦ (2 * R ^ 2 / ε) * cPhiBall ε R L_h M_h := by rfl
@[simp] theorem kBoundBall_apply (ε R L_h M_h : ℝ) :
    kBoundBall ε R L_h M_h = (2 * R ^ 2 / ε) * cPhiBall ε R L_h M_h := by rfl
theorem kBoundBall_nonneg {ε R L_h M_h : ℝ} (hε : 0 < ε) (hL : 0 ≤ L_h) (hM : 0 ≤ M_h) :
    0 ≤ kBoundBall ε R L_h M_h := mul_nonneg (by positivity) (cPhiBall_nonneg hε hL hM)

/-- Explicit `N`-independent mean-square Lipschitz constant for `empGainInf` on `B(0, R)`. -/
def cKBall (ε R L_h M_h : ℝ) : ℝ :=
  (3 / ε ^ 2) * (2 * (cGammaBall ε R M_h) ^ 2 * (R ^ 2 * lipTSqConst ε R + lipTXSqConst ε R) +
    (4 * R ^ 2 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) *
      (8 * (cR1Ball ε R L_h M_h) ^ 2 + 4 * (cR2Ball ε R L_h M_h) ^ 2))
theorem cKBall_def : cKBall = fun ε R L_h M_h ↦
    (3 / ε ^ 2) * (2 * (cGammaBall ε R M_h) ^ 2 * (R ^ 2 * lipTSqConst ε R + lipTXSqConst ε R) +
      (4 * R ^ 2 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) *
        (8 * (cR1Ball ε R L_h M_h) ^ 2 + 4 * (cR2Ball ε R L_h M_h) ^ 2)) := by rfl
@[simp] theorem cKBall_apply (ε R L_h M_h : ℝ) : cKBall ε R L_h M_h =
    (3 / ε ^ 2) * (2 * (cGammaBall ε R M_h) ^ 2 * (R ^ 2 * lipTSqConst ε R + lipTXSqConst ε R) +
      (4 * R ^ 2 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2)) *
        (8 * (cR1Ball ε R L_h M_h) ^ 2 + 4 * (cR2Ball ε R L_h M_h) ^ 2)) := by rfl
theorem cKBall_nonneg {ε R L_h M_h : ℝ} (hε : 0 < ε) (hL : 0 ≤ L_h) (hM : 0 ≤ M_h) :
    0 ≤ cKBall ε R L_h M_h := by
  rw [cKBall_apply]
  have h1 : 0 ≤ R ^ 2 * lipTSqConst ε R + lipTXSqConst ε R :=
    add_nonneg (mul_nonneg (sq_nonneg R) (lipTSqConst_nonneg ε R)) (lipTXSqConst_nonneg ε R)
  have h2 : 0 ≤ 4 * R ^ 2 / (ballMinKernel ε R) ^ ((3 : ℝ) / 2) :=
    div_nonneg (by positivity) (Real.rpow_nonneg (ballMinKernel_nonneg ε R) _)
  have h3 := cGammaBall_nonneg (R := R) hε hM; have h4 := cR1Ball_nonneg (R := R) hε hL hM
  have h5 := cR2Ball_nonneg (R := R) hε hL hM; positivity

section GainStabilityOnBall
variable {ε R L_h M_h : ℝ} (hε : 0 < ε)
  {X Xbar : Fin N → EuclideanSpace ℝ (Fin d)} {h : EuclideanSpace ℝ (Fin d) → ℝ}
include hε

/-- Uniform bound on `‖empGainInf ε X h i‖` on `B(0, R)`. -/
theorem norm_empGainInf_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h)
    (hL : 0 ≤ L_h) (hlip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (i : Fin N) :
    ‖empGainInf ε X h i‖ ≤ kBoundBall ε R L_h M_h := by
  have hR : 0 ≤ R := (norm_nonneg (X i)).trans (hX i)
  have hcp_nn := cPhiBall_nonneg (R := R) hε hL hM
  rw [empGainInf_apply, empGainOfR_eq_shifted, kBoundBall_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
  have hterm : ∀ j k : Fin N,
      ‖(markovMat ε X i j * markovMat ε X i k * (rInf ε X h j - rInf ε X h k)) • (X j - X i)‖ ≤
        markovMat ε X i j * markovMat ε X i k * (4 * R ^ 2 * cPhiBall ε R L_h M_h) := fun j k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (markovMat_nonneg ε X i j), abs_of_nonneg (markovMat_nonneg ε X i k),
      mul_assoc (markovMat ε X i j * markovMat ε X i k)]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (markovMat_nonneg ε X i j) (markovMat_nonneg ε X i k))
    have hr : |rInf ε X h j - rInf ε X h k| ≤ cPhiBall ε R L_h M_h * (2 * R) :=
      (abs_rInf_sub_le_lip_on_ball hε hX hM hbound hlip j k).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (X j) (X k), hX j, hX k]) hcp_nn)
    exact (mul_le_mul hr (by linarith [norm_sub_le (X j) (X i), hX j, hX i] : ‖X j - X i‖ ≤ 2 * R)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum : ‖∑ j : Fin N, ∑ k : Fin N,
      (markovMat ε X i j * markovMat ε X i k * (rInf ε X h j - rInf ε X h k)) • (X j - X i)‖ ≤
      4 * R ^ 2 * cPhiBall ε R L_h M_h := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)).trans
      ((Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k).trans_eq ?_)
    have hpull : ∀ j : Fin N, ∑ k : Fin N,
        markovMat ε X i j * markovMat ε X i k * (4 * R ^ 2 * cPhiBall ε R L_h M_h) =
        markovMat ε X i j * (4 * R ^ 2 * cPhiBall ε R L_h M_h) := fun j ↦ by
      simp_rw [mul_assoc (markovMat ε X i j), mul_left_comm (markovMat ε X i j), ← Finset.sum_mul,
        sum_markovMat_eq_one, one_mul]
    simp_rw [hpull, ← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hε.ne']; ring)

private lemma norm_empGainInf_sub_sq_le_pointwise
    (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R)
    (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h) (i : Fin N) :
    ‖empGainInf ε Xbar h i - empGainInf ε X h i‖ ^ 2 ≤
      (3 / ε ^ 2) * ((cGammaBall ε R M_h) ^ 2 *
          (R ^ 2 * (∑ l : Fin N, |markovMat ε X i l - markovMat ε Xbar i l|) ^ 2 +
            (∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
              markovMat ε Xbar i k • (Xbar k - Xbar i)‖) ^ 2) +
        (4 * R ^ 2 / ((ballMinKernel ε R) ^ ((3 : ℝ) / 2) * (N : ℝ))) *
          ∑ k : Fin N,
            ((rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i)) ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg (X i)).trans (hX i)
  set Cg := cGammaBall ε R M_h; set α := ballMinKernel ε R
  have hCg_nn := cGammaBall_nonneg (R := R) hε hM
  set T : Fin N → ℝ := fun k ↦ markovMat ε X i k; set Tb : Fin N → ℝ := fun k ↦ markovMat ε Xbar i k
  set dr : Fin N → ℝ := fun k ↦ rInf ε X h k - rInf ε X h i
  set drb : Fin N → ℝ := fun k ↦ rInf ε Xbar h k - rInf ε Xbar h i
  set dX : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ X k - X i
  set dXb : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ Xbar k - Xbar i
  have hdiff_K : empGainInf ε X h i - empGainInf ε Xbar h i = (1 / (2 * ε)) •
      ((∑ k : Fin N, ((T k * dr k) • dX k - (Tb k * drb k) • dXb k)) -
        ((∑ l : Fin N, T l * dr l) • (∑ k : Fin N, T k • dX k) -
          (∑ l : Fin N, Tb l * drb l) • (∑ k : Fin N, Tb k • dXb k))) := by
    rw [empGainInf_eq_cov_form, empGainInf_eq_cov_form, ← smul_sub]; congr 1
    dsimp only [T, Tb, dr, drb, dX, dXb]; rw [Finset.sum_sub_distrib]; abel
  have hdr_bd : ∀ k : Fin N, |dr k| ≤ Cg := fun k ↦ abs_rInf_sub_le_on_ball hε hX hM hbound k i
  have hdXb_bd : ∀ k : Fin N, ‖dXb k‖ ≤ 2 * R := fun k ↦ by
    dsimp only [dXb]; linarith [norm_sub_le (Xbar k) (Xbar i), hXbar k, hXbar i]
  set B := ∑ l : Fin N, |T l - Tb l|; set E := ∑ k : Fin N, ‖T k • dX k - Tb k • dXb k‖
  set D := ∑ k : Fin N, |dr k - drb k| * Tb k
  have hD_sq : D ^ 2 ≤ (1 / (α ^ ((3 : ℝ) / 2) * (N : ℝ))) * ∑ k : Fin N, (dr k - drb k) ^ 2 := by
    rw [show D = ∑ k : Fin N, Tb k * |dr k - drb k| from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    have hcs :
        (∑ k : Fin N, Tb k * |dr k - drb k|) ^ 2 ≤ ∑ k : Fin N, Tb k * (dr k - drb k) ^ 2 := by
      simpa only [sq_abs] using sq_sum_mul_le_sum_mul_sq (p := Tb) (a := fun k ↦ |dr k - drb k|)
        (fun k ↦ markovMat_nonneg ε Xbar i k) (sum_markovMat_eq_one ε Xbar i)
    exact hcs.trans ((Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (markovMat_bounds_on_ball hε hXbar i k).2 (sq_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm)
  have hP1 : ‖∑ k : Fin N, ((T k * dr k) • dX k - (Tb k * drb k) • dXb k)‖ ≤
      Cg * E + (2 * R) * D := by
    have hpt : ∀ k : Fin N, ‖(T k * dr k) • dX k - (Tb k * drb k) • dXb k‖ ≤
        Cg * ‖T k • dX k - Tb k • dXb k‖ + (2 * R) * (|dr k - drb k| * Tb k) := fun k ↦ by
      rw [show (T k * dr k) • dX k - (Tb k * drb k) • dXb k =
          dr k • (T k • dX k - Tb k • dXb k) + (dr k - drb k) • (Tb k • dXb k) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (markovMat_nonneg ε Xbar i k)]
      have h1 := mul_le_mul_of_nonneg_right (hdr_bd k) (norm_nonneg (T k • dX k - Tb k • dXb k))
      have h2 := mul_le_mul_of_nonneg_left (hdXb_bd k)
        (mul_nonneg (abs_nonneg (dr k - drb k)) (markovMat_nonneg ε Xbar i k))
      linarith
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hpt k)).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hP2 : ‖(∑ l : Fin N, T l * dr l) • (∑ k : Fin N, T k • dX k) -
      (∑ l : Fin N, Tb l * drb l) • (∑ k : Fin N, Tb k • dXb k)‖ ≤
      Cg * E + (2 * R) * (Cg * B + D) := by
    set r1 := ∑ l : Fin N, T l * dr l; set r2 := ∑ l : Fin N, Tb l * drb l
    set x1 := ∑ k : Fin N, T k • dX k; set x2 := ∑ k : Fin N, Tb k • dXb k
    have hr1_bd : |r1| ≤ Cg := by
      have hsum : ∑ l : Fin N, |T l * dr l| ≤ ∑ l : Fin N, T l * Cg :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_of_nonneg (markovMat_nonneg ε X i l)]
          exact mul_le_mul_of_nonneg_left (hdr_bd l) (markovMat_nonneg ε X i l)
      exact ((Finset.abs_sum_le_sum_abs _ _).trans hsum).trans_eq
        (by rw [← Finset.sum_mul]; dsimp only [T]; rw [sum_markovMat_eq_one, one_mul])
    have hx2_bd : ‖x2‖ ≤ 2 * R := by
      have hsum : ∑ k : Fin N, ‖Tb k • dXb k‖ ≤ ∑ k : Fin N, Tb k * (2 * R) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (markovMat_nonneg ε Xbar i k)]
          exact mul_le_mul_of_nonneg_left (hdXb_bd k) (markovMat_nonneg ε Xbar i k)
      exact ((norm_sum_le _ _).trans hsum).trans_eq
        (by rw [← Finset.sum_mul]; dsimp only [Tb]; rw [sum_markovMat_eq_one, one_mul])
    have hx_diff : ‖x1 - x2‖ ≤ E := by
      dsimp only [x1, x2, E]; rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
    have hr_diff : |r1 - r2| ≤ Cg * B + D := by
      dsimp only [r1, r2]; rw [← Finset.sum_sub_distrib]
      have hsum : ∑ l : Fin N, |T l * dr l - Tb l * drb l| ≤
          ∑ l : Fin N, (Cg * |T l - Tb l| + |dr l - drb l| * Tb l) :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [show T l * dr l - Tb l * drb l = (T l - Tb l) * dr l + (dr l - drb l) * Tb l by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (markovMat_nonneg ε Xbar i l)]
          have := mul_le_mul_of_nonneg_right (hdr_bd l) (abs_nonneg (T l - Tb l)); linarith
      exact ((Finset.abs_sum_le_sum_abs _ _).trans hsum).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
    rw [show r1 • x1 - r2 • x2 = r1 • (x1 - x2) + (r1 - r2) • x2 by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul hr1_bd hx_diff (norm_nonneg _) hCg_nn
    have h2 := mul_le_mul hr_diff hx2_bd (norm_nonneg _)
      (add_nonneg (mul_nonneg hCg_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (markovMat_nonneg ε Xbar i _)))
    linarith
  have hnorm : ‖empGainInf ε Xbar h i - empGainInf ε X h i‖ ≤
      (1 / ε) * (Cg * E + R * Cg * B + 2 * R * D) := by
    rw [norm_sub_rev, hdiff_K, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hP1 hP2))
      (by positivity)).trans_eq (by field_simp [hε.ne']; ring)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hD_nn : 0 ≤ D :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (markovMat_nonneg ε Xbar i _)
  have hlin_nn : 0 ≤ (1 / ε) * (Cg * E + R * Cg * B + 2 * R * D) := by positivity
  have hsq3 : (Cg * E + R * Cg * B + 2 * R * D) ^ 2 ≤
      3 * (Cg ^ 2 * (R ^ 2 * B ^ 2 + E ^ 2) + 4 * R ^ 2 * D ^ 2) := by
    nlinarith [sq_nonneg (Cg * E - R * Cg * B), sq_nonneg (R * Cg * B - 2 * R * D),
      sq_nonneg (2 * R * D - Cg * E)]
  have h4D := (mul_le_mul_of_nonneg_left hD_sq (by positivity : 0 ≤ 4 * R ^ 2)).trans_eq
    (by ring : 4 * R ^ 2 * ((1 / (α ^ ((3 : ℝ) / 2) * (N : ℝ))) * ∑ k : Fin N, (dr k - drb k) ^ 2) =
      (4 * R ^ 2 / (α ^ ((3 : ℝ) / 2) * (N : ℝ))) * ∑ k : Fin N, (dr k - drb k) ^ 2)
  calc ‖empGainInf ε Xbar h i - empGainInf ε X h i‖ ^ 2
      ≤ ((1 / ε) * (Cg * E + R * Cg * B + 2 * R * D)) ^ 2 := by
        nlinarith [norm_nonneg (empGainInf ε Xbar h i - empGainInf ε X h i)]
    _ ≤ (3 / ε ^ 2) * (Cg ^ 2 * (R ^ 2 * B ^ 2 + E ^ 2) + 4 * R ^ 2 * D ^ 2) := by
        rw [mul_pow, one_div, inv_pow, ← one_div]
        exact (mul_le_mul_of_nonneg_left hsq3 (by positivity)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Mean-square Lipschitz stability of `empGainInf` on `B(0, R)`. -/
theorem avg_norm_sq_empGainInf_sub_le_on_ball [NeZero N]
    (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (hXbar : ∀ m : Fin N, ‖Xbar m‖ ≤ R)
    (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h)
    (hL : 0 ≤ L_h) (hlip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖empGainInf ε Xbar h i - empGainInf ε X h i‖ ^ 2 ≤
      cKBall ε R L_h M_h * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i - Xbar i‖ ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR : 0 ≤ R := (norm_nonneg (X ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)).trans (hX _)
  set Cg := cGammaBall ε R M_h; set C1 := cR1Ball ε R L_h M_h; set C2 := cR2Ball ε R L_h M_h
  set α := ballMinKernel ε R; set S2 : ℝ := ∑ m : Fin N, ‖X m - Xbar m‖ ^ 2
  have hα32_pos : 0 < α ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (ballMinKernel_pos ε R) _
  set avg2 : ℝ := (N : ℝ)⁻¹ * S2
  have hpt_sub : ∀ i : Fin N, ‖empGainInf ε Xbar h i - empGainInf ε X h i‖ ^ 2 ≤
      (3 / ε ^ 2) *
        (Cg ^ 2 * (R ^ 2 * lipTSqConst ε R + lipTXSqConst ε R) * (‖X i - Xbar i‖ ^ 2 + avg2) +
          (4 * R ^ 2 / α ^ ((3 : ℝ) / 2)) *
            (4 * C1 ^ 2 * ‖X i - Xbar i‖ ^ 2 + 4 * (C1 ^ 2 + C2 ^ 2) * avg2)) := fun i ↦ by
    have hB2 := mul_le_mul_of_nonneg_left
      (sum_abs_markovMat_sub_sq_le_on_ball hε hX hXbar i) (sq_nonneg R)
    have hE2 := sum_norm_markovMat_smul_sub_sq_le_on_ball hε hX hXbar i
    have h1 : Cg ^ 2 * (R ^ 2 * (∑ l : Fin N, |markovMat ε X i l - markovMat ε Xbar i l|) ^ 2 +
        (∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
          markovMat ε Xbar i k • (Xbar k - Xbar i)‖) ^ 2) ≤
        Cg ^ 2 * (R ^ 2 * lipTSqConst ε R + lipTXSqConst ε R) * (‖X i - Xbar i‖ ^ 2 + avg2) := by
      have : R ^ 2 * (∑ l : Fin N, |markovMat ε X i l - markovMat ε Xbar i l|) ^ 2 +
          (∑ k : Fin N, ‖markovMat ε X i k • (X k - X i) -
            markovMat ε Xbar i k • (Xbar k - Xbar i)‖) ^ 2 ≤
          (R ^ 2 * lipTSqConst ε R + lipTXSqConst ε R) * (‖X i - Xbar i‖ ^ 2 + avg2) := by
        dsimp only [avg2, S2]; linarith
      nlinarith [sq_nonneg Cg]
    have h2 : (4 * R ^ 2 / (α ^ ((3 : ℝ) / 2) * (N : ℝ))) *
        ∑ k : Fin N, ((rInf ε X h k - rInf ε X h i) - (rInf ε Xbar h k - rInf ε Xbar h i)) ^ 2 ≤
        (4 * R ^ 2 / α ^ ((3 : ℝ) / 2)) *
          (4 * C1 ^ 2 * ‖X i - Xbar i‖ ^ 2 + 4 * (C1 ^ 2 + C2 ^ 2) * avg2) :=
      (mul_le_mul_of_nonneg_left
        (sum_sq_rInf_double_diff_le_on_ball hε hX hXbar hM hbound hL hlip i)
        (by positivity)).trans_eq
        (by dsimp only [avg2]; field_simp [hN_pos.ne', hα32_pos.ne']; ring)
    exact (norm_empGainInf_sub_sq_le_pointwise hε hX hXbar hM hbound i).trans
      (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
  rw [cKBall_apply]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_sub i)
    (by positivity)).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [Cg, C1, C2, α, avg2, S2]; field_simp [hN_pos.ne']; ring
end GainStabilityOnBall

/-! ### Fixed-Point Linear Stability on `B(0, R)` -/

section FixedPointStabilityOnBall
variable {ε R : ℝ} (hε : 0 < ε) {X : Fin N → EuclideanSpace ℝ (Fin d)}
include hε

/-- General linear fixed-point error stability for `(I - T) e = c · 1 - η` on `B(0, R)`. -/
theorem abs_sub_of_sub_mulVec_eq_const_sub_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    {e η : Fin N → ℝ} {c : ℝ}
    (he : ∀ m : Fin N, e m - (markovMat ε X).mulVec e m = c - η m) (i j : Fin N) :
    |e i - e j| ≤ |η i| + |η j| +
      (2 / (ballMinKernel ε R) ^ (3 : ℝ)) * ((N : ℝ)⁻¹ * ∑ m : Fin N, |η m|) := by
  set T := markovMat ε X; set ρ := dobrushinRate ε R; set α := ballMinKernel ε R
  have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hρ_nn := dobrushinRate_nonneg (R := R) hε; have hρ_lt := dobrushinRate_lt_one ε R
  have hα3_eq : α ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) = α ^ (3 : ℝ) := by
    rw [← Real.rpow_add hα_pos]; norm_num
  have hiter : ∀ n : ℕ, e i - e j = ((T ^ n).mulVec e i - (T ^ n).mulVec e j) -
      ∑ m ∈ Finset.range n, ((T ^ m).mulVec η i - (T ^ m).mulVec η j) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hstep : ∀ a : Fin N, (T ^ n).mulVec e a - (T ^ (n + 1)).mulVec e a =
          c - (T ^ n).mulVec η a := fun a ↦ by
        rw [show (T ^ n).mulVec e a - (T ^ (n + 1)).mulVec e a =
            (T ^ n).mulVec (fun m ↦ e m - T.mulVec e m) a by
          rw [pow_succ, ← Matrix.mulVec_mulVec]
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib],
          show (fun m ↦ e m - T.mulVec e m) = fun m ↦ c - η m from funext he]
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        dsimp only [T]; rw [markovMat_pow_row_sum_eq_one, one_mul]
      rw [Finset.sum_range_succ]; linarith [hstep i, hstep j]
  set M : ℝ := 2 * ∑ m : Fin N, |e m|
  have hM_osc : ∀ a b : Fin N, |e a - e b| ≤ M := fun a b ↦ (abs_sub _ _).trans (by
    have ha := Finset.single_le_sum (f := fun m ↦ |e m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a)
    have hb := Finset.single_le_sum (f := fun m ↦ |e m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ b)
    dsimp only [M]; linarith)
  set B : ℝ := |η i| + |η j| + (2 / α ^ (3 : ℝ)) * ((N : ℝ)⁻¹ * ∑ m : Fin N, |η m|)
  have hle_n : ∀ n : ℕ, |e i - e j| ≤ ρ ^ (n + 1) * M + B := fun n ↦ by
    have hsplit : e i - e j = ((T ^ (n + 1)).mulVec e i - (T ^ (n + 1)).mulVec e j) - (η i - η j) -
        ∑ m ∈ Finset.range n, ((T ^ (m + 1)).mulVec η i - (T ^ (m + 1)).mulVec η j) := by
      rw [hiter (n + 1), Finset.sum_range_succ']; simp only [pow_zero, Matrix.one_mulVec]; ring
    have hgeom : ∑ m ∈ Finset.range n, ρ ^ m ≤ 1 / α ^ ((3 : ℝ) / 2) := by
      rw [geom_sum_eq hρ_lt.ne, show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) by
        have hne : ρ - 1 ≠ 0 := by linarith
        have hne' : 1 - ρ ≠ 0 := by linarith
        field_simp [hne, hne']; ring, one_sub_dobrushinRate]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_nn n])
        (Real.rpow_nonneg hα_pos.le _)
    have htail : |∑ m ∈ Finset.range n, ((T ^ (m + 1)).mulVec η i - (T ^ (m + 1)).mulVec η j)| ≤
        (2 / α ^ (3 : ℝ)) * ((N : ℝ)⁻¹ * ∑ m : Fin N, |η m|) := by
      set Kη : ℝ := (2 / α ^ ((3 : ℝ) / 2)) * ((N : ℝ)⁻¹ * ∑ k : Fin N, |η k|)
      have hKη_nn : 0 ≤ Kη := mul_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg hα_pos.le _))
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      have hterm : ∀ m ∈ Finset.range n,
          |(T ^ (m + 1)).mulVec η i - (T ^ (m + 1)).mulVec η j| ≤ ρ ^ m * Kη := fun m _ ↦
        (abs_markovMat_pow_mulVec_sub_le_avg hε hX
          (Nat.succ_le_succ (Nat.zero_le m)) η i j).trans_eq
          (by simp only [Nat.succ_sub_one]; dsimp only [T, ρ, α, Kη]; ring)
      refine ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm)).trans ?_
      refine (mul_le_mul_of_nonneg_right hgeom hKη_nn).trans_eq ?_
      have h1 := (Real.rpow_pos_of_pos hα_pos ((3 : ℝ) / 2)).ne'
      have h2 := (Real.rpow_pos_of_pos hα_pos (3 : ℝ)).ne'
      dsimp only [Kη]; field_simp [h1, h2]; rw [← hα3_eq]; ring
    rw [hsplit]
    have hhead := dobrushin_contraction_pow_on_ball hε hX (n + 1) hM_osc i j
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    dsimp only [T, ρ, B] at hhead ⊢; linarith [abs_sub (η i) (η j)]
  have htend : Filter.Tendsto (fun n : ℕ ↦ ρ ^ (n + 1) * M + B) Filter.atTop (nhds B) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ρ ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ) hρ_nn hρ_lt).comp
        (Filter.tendsto_add_atTop_nat 1)
    simpa only [zero_mul, zero_add] using (h0.mul_const M).add_const B
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hle_n)

/-- Fixed-point linear error stability for `e i = phiInf ε X h i - φ (X i)` on `B(0, R)`. -/
theorem abs_sub_fixedPoint_err_le_on_ball (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    {h φ : EuclideanSpace ℝ (Fin d) → ℝ} {η : Fin N → ℝ} {c : ℝ}
    (he : ∀ m : Fin N, (phiInf ε X h m - φ (X m)) -
      (markovMat ε X).mulVec (fun k ↦ phiInf ε X h k - φ (X k)) m = c - η m)
    (i j : Fin N) :
    |(phiInf ε X h i - φ (X i)) - (phiInf ε X h j - φ (X j))| ≤ |η i| + |η j| +
      (2 / (ballMinKernel ε R) ^ (3 : ℝ)) * ((N : ℝ)⁻¹ * ∑ m : Fin N, |η m|) :=
  abs_sub_of_sub_mulVec_eq_const_sub_on_ball hε hX he i j
end FixedPointStabilityOnBall
end
end
end Papers.arxiv_2109_02761
