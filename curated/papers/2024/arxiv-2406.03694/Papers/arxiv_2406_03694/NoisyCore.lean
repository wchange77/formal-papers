module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_03694.Basic
public import Papers.arxiv_2406_03694.Estimates

import PaperLib.Statistics.HighDimensional.BernoulliDesign
import Papers.arxiv_2406_03694.Concentration

/-!
# Shared High-Probability Event and Deterministic Estimates for Noisy DIP-SCI

Probabilistic good-sample event `IsNoisyGoodSample` and deterministic quadratic and frame-average
recovery estimates shared by Theorem 3.4 and Theorem 3.5 of `arXiv:2406.03694v1`.

## Main declarations

* `maskPoly`, `maskPoly_nonneg`, `maskPoly_pos`, `maskPoly_le`, `maskPoly_div_eq`,
  `p_sq_add_p_sub_sq_le`: mask variance polynomial $h(p) = p + (B - 1) p^2$ and algebraic
  identities.
* `noisyEps1`, `noisyEps2`, `noisyEpsZ1`, `noisyEpsZ2`, `noisyEpsO`, `noisyQuantRem`:
  concentration and quantization remainder parameters for noisy DIP-SCI recovery.
* `IsNoisyGoodSample`, `noisyGoodSample_prob_gt`: joint deterministic good-sample predicate
  $\mathcal{E} = \mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3 \cap \mathcal{E}_{z1} \cap
  \mathcal{E}_{z2} \cap \mathcal{E}_{z3}$ and high-probability union bound.
* `noisy_master_lower_upper`, `noisy_delta_q_bound`, `noisy_frameAverage_bound_raw`:
  deterministic master quadratic inequality and consequences for full-signal and frame-mean
  recovery errors.

## Source correspondence

Corresponds to `main.tex`:

* Section 6.4 (proof of Theorem 3.4): `maskPoly`, `noisyEps1`, `noisyEps2`, `noisyEpsZ1`,
  `noisyEpsZ2`, `noisyEpsO`, `noisyQuantRem`, `IsNoisyGoodSample`, `noisyGoodSample_prob_gt`,
  `noisy_master_lower_upper`, `noisy_delta_q_bound`.
* Section 6.5 (proof of Theorem 3.5): `noisy_frameAverage_bound_raw`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace unitInterval

namespace Papers.arxiv_2406_03694

/-! ### 1. Mask Polynomial and Noisy Concentration Parameters -/

/-- Mask variance polynomial `h(p) = p + (B - 1) p^2`. -/
def maskPoly (B : ℕ) (p : ℝ) : ℝ :=
  p + ((B : ℝ) - 1) * p ^ 2

lemma maskPoly_def (B : ℕ) (p : ℝ) : maskPoly B p = p + ((B : ℝ) - 1) * p ^ 2 := by rfl

@[simp] lemma maskPoly_zero (B : ℕ) : maskPoly B 0 = 0 := by simp [maskPoly]

@[simp] lemma maskPoly_one (B : ℕ) : maskPoly B 1 = B := by simp [maskPoly]

theorem maskPoly_nonneg {B : ℕ} {p : ℝ} (hB : 1 ≤ B) (hp : 0 ≤ p) : 0 ≤ maskPoly B p := by
  rw [maskPoly_def]
  have hB1 : (0 : ℝ) ≤ (B : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hB)
  positivity

theorem maskPoly_pos {B : ℕ} {p : ℝ} (hB : 1 ≤ B) (hp : 0 < p) : 0 < maskPoly B p := by
  rw [maskPoly_def]
  have hB1 : (0 : ℝ) ≤ (B : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hB)
  have hsq : 0 ≤ ((B : ℝ) - 1) * p ^ 2 := by positivity
  linarith

theorem maskPoly_le {B : ℕ} {p : ℝ} (hB : 1 ≤ B) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    maskPoly B p ≤ B := by
  rw [maskPoly_def]
  have hB1 : (0 : ℝ) ≤ (B : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hB)
  have hp2 : p ^ 2 ≤ p := by nlinarith [hp.1, hp.2]
  nlinarith [mul_le_mul_of_nonneg_left hp2 hB1]

theorem maskPoly_div_eq {B : ℕ} {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    maskPoly B p / (p * (1 - p)) = 1 + (B : ℝ) * p / (1 - p) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [maskPoly_def]; field_simp [hp0, h1p]; ring

theorem p_sq_add_p_sub_sq_le (B : ℕ) (p S : ℝ) :
    p ^ 2 * ((B : ℝ) * S) + (p - p ^ 2) * S = maskPoly B p * S := by
  rw [maskPoly_def]; ring

/-- Concentration parameter `ε₁ = B √(0.5 q k ln 2 / (2 n))` for the target signal error. -/
def noisyEps1 (B q k n : ℕ) : ℝ :=
  (B : ℝ) * √((0.5 : ℝ) * q * k * Real.log 2 / (2 * n))

lemma noisyEps1_def (B q k n : ℕ) :
    noisyEps1 B q k n = (B : ℝ) * √((0.5 : ℝ) * q * k * Real.log 2 / (2 * n)) := by rfl

/-- Concentration parameter `ε₂ = B √(1.5 q k ln 2 / (2 n))` for quantized grid points. -/
def noisyEps2 (B q k n : ℕ) : ℝ :=
  (B : ℝ) * √((1.5 : ℝ) * q * k * Real.log 2 / (2 * n))

lemma noisyEps2_def (B q k n : ℕ) :
    noisyEps2 B q k n = (B : ℝ) * √((1.5 : ℝ) * q * k * Real.log 2 / (2 * n)) := by rfl

/-- Noise inner-product parameter `ε_{z1} = √(0.5 q k ln 2 / (n B))` for the target signal. -/
def noisyEpsZ1 (B q k n : ℕ) : ℝ :=
  √((0.5 : ℝ) * q * k * Real.log 2 / ((n : ℝ) * B))

lemma noisyEpsZ1_def (B q k n : ℕ) :
    noisyEpsZ1 B q k n = √((0.5 : ℝ) * q * k * Real.log 2 / ((n : ℝ) * B)) := by rfl

/-- Noise inner-product parameter `ε_{z2} = √(1.5 q k ln 2 / (n B))` for quantized grid points. -/
def noisyEpsZ2 (B q k n : ℕ) : ℝ :=
  √((1.5 : ℝ) * q * k * Real.log 2 / ((n : ℝ) * B))

lemma noisyEpsZ2_def (B q k n : ℕ) :
    noisyEpsZ2 B q k n = √((1.5 : ℝ) * q * k * Real.log 2 / ((n : ℝ) * B)) := by rfl

/-- Combined concentration remainder `ε_o` for noisy DIP-SCI recovery. -/
def noisyEpsO (B q k n : ℕ) (ρ σ_z : ℝ) : ℝ :=
  ρ ^ 2 * (noisyEps1 B q k n + noisyEps2 B q k n) +
    2 * √2 * ρ * σ_z *
      (noisyEpsZ1 B q k n * √(noisyEps1 B q k n) + noisyEpsZ2 B q k n * √(noisyEps2 B q k n))

lemma noisyEpsO_def (B q k n : ℕ) (ρ σ_z : ℝ) :
    noisyEpsO B q k n ρ σ_z =
      ρ ^ 2 * (noisyEps1 B q k n + noisyEps2 B q k n) +
        2 * √2 * ρ * σ_z * (noisyEpsZ1 B q k n * √(noisyEps1 B q k n) +
          noisyEpsZ2 B q k n * √(noisyEps2 B q k n)) := by rfl

/-- Quantization error remainder `c_n` with the exact `2 √3 σ_z` noise factor. -/
def noisyQuantRem (B q k n : ℕ) (ρ σ_z L : ℝ) : ℝ :=
  (2 * √3 * σ_z + 2 * √(B : ℝ) * ρ * (√(B : ℝ) + √(noisyEps2 B q k n))) *
    L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / n)

lemma noisyQuantRem_def (B q k n : ℕ) (ρ σ_z L : ℝ) :
    noisyQuantRem B q k n ρ σ_z L =
      (2 * √3 * σ_z + 2 * √(B : ℝ) * ρ * (√(B : ℝ) + √(noisyEps2 B q k n))) *
        L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / n) := by rfl

theorem noisyEps1_nonneg (B q k n : ℕ) : 0 ≤ noisyEps1 B q k n := by
  rw [noisyEps1_def]; positivity

theorem noisyEps2_nonneg (B q k n : ℕ) : 0 ≤ noisyEps2 B q k n := by
  rw [noisyEps2_def]; positivity

theorem noisyEpsZ1_nonneg (B q k n : ℕ) : 0 ≤ noisyEpsZ1 B q k n := by
  rw [noisyEpsZ1_def]; positivity

theorem noisyEpsZ2_nonneg (B q k n : ℕ) : 0 ≤ noisyEpsZ2 B q k n := by
  rw [noisyEpsZ2_def]; positivity

theorem noisyEpsO_nonneg (B q k n : ℕ) {ρ σ_z : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) :
    0 ≤ noisyEpsO B q k n ρ σ_z := by
  rw [noisyEpsO_def]
  have := noisyEps1_nonneg B q k n; have := noisyEps2_nonneg B q k n
  have := noisyEpsZ1_nonneg B q k n; have := noisyEpsZ2_nonneg B q k n
  positivity

theorem noisyQuantRem_nonneg (B q k n : ℕ) {ρ σ_z L : ℝ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L) : 0 ≤ noisyQuantRem B q k n ρ σ_z L := by
  rw [noisyQuantRem_def]; positivity

/-! ### 2. High-Probability Good Event (`IsNoisyGoodSample`) -/

/-- Joint deterministic good-sample condition on a realized binary mask `D` and noise vector `z`. -/
def IsNoisyGoodSample (B n q k : ℕ) (p ρ σ_z : ℝ)
    (x xtilde : EuclideanSpace ℝ (Fin B × Fin n))
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n))
    (D : Fin B → Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i j, D i j = 0 ∨ D i j = 1) ∧
    (1 / (n : ℝ)) * ‖sciForward D (x - xtilde)‖ ^ 2 ≤
      (p ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xtilde) i‖ ^ 2 +
        ((p - p ^ 2) / n) * ‖x - xtilde‖ ^ 2 + (B : ℝ) * ρ ^ 2 * noisyEps1 B q k n ∧
    (∀ idx : Fin k → Fin (2 ^ q),
      (p ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g (quantizeCube q idx)) i‖ ^ 2 +
        ((p - p ^ 2) / n) * ‖x - g (quantizeCube q idx)‖ ^ 2 -
        (B : ℝ) * ρ ^ 2 * noisyEps2 B q k n ≤
        (1 / (n : ℝ)) * ‖sciForward D (x - g (quantizeCube q idx))‖ ^ 2) ∧
    (∀ idx : Fin k → Fin (2 ^ q),
      (1 / (n : ℝ)) * ‖sciForward D (x - g (quantizeCube q idx))‖ ^ 2 ≤
        (p ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g (quantizeCube q idx)) i‖ ^ 2 +
          ((p - p ^ 2) / n) * ‖x - g (quantizeCube q idx)‖ ^ 2 +
          (B : ℝ) * ρ ^ 2 * noisyEps2 B q k n) ∧
    |⟪z, sciForward D (x - xtilde)⟫| ≤
      noisyEpsZ1 B q k n * √(2 * (n : ℝ) * B) * σ_z * ‖sciForward D (x - xtilde)‖ ∧
    (∀ idx : Fin k → Fin (2 ^ q),
      |⟪z, sciForward D (x - g (quantizeCube q idx))⟫| ≤
        noisyEpsZ2 B q k n * √(2 * (n : ℝ) * B) * σ_z *
          ‖sciForward D (x - g (quantizeCube q idx))‖) ∧
    ‖z‖ ^ 2 ≤ 3 * (n : ℝ) * σ_z ^ 2

@[simp]
lemma isNoisyGoodSample_iff (B n q k : ℕ) (p ρ σ_z : ℝ)
    (x xtilde : EuclideanSpace ℝ (Fin B × Fin n))
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n))
    (D : Fin B → Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    IsNoisyGoodSample B n q k p ρ σ_z x xtilde g D z ↔
      (∀ i j, D i j = 0 ∨ D i j = 1) ∧
        (1 / (n : ℝ)) * ‖sciForward D (x - xtilde)‖ ^ 2 ≤
          (p ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xtilde) i‖ ^ 2 +
            ((p - p ^ 2) / n) * ‖x - xtilde‖ ^ 2 + (B : ℝ) * ρ ^ 2 * noisyEps1 B q k n ∧
        (∀ idx : Fin k → Fin (2 ^ q),
          (p ^ 2 / n) *
              ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g (quantizeCube q idx)) i‖ ^ 2 +
            ((p - p ^ 2) / n) * ‖x - g (quantizeCube q idx)‖ ^ 2 -
            (B : ℝ) * ρ ^ 2 * noisyEps2 B q k n ≤
            (1 / (n : ℝ)) * ‖sciForward D (x - g (quantizeCube q idx))‖ ^ 2) ∧
        (∀ idx : Fin k → Fin (2 ^ q),
          (1 / (n : ℝ)) * ‖sciForward D (x - g (quantizeCube q idx))‖ ^ 2 ≤
            (p ^ 2 / n) *
                ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g (quantizeCube q idx)) i‖ ^ 2 +
              ((p - p ^ 2) / n) * ‖x - g (quantizeCube q idx)‖ ^ 2 +
              (B : ℝ) * ρ ^ 2 * noisyEps2 B q k n) ∧
        |⟪z, sciForward D (x - xtilde)⟫| ≤
          noisyEpsZ1 B q k n * √(2 * (n : ℝ) * B) * σ_z * ‖sciForward D (x - xtilde)‖ ∧
        (∀ idx : Fin k → Fin (2 ^ q),
          |⟪z, sciForward D (x - g (quantizeCube q idx))⟫| ≤
            noisyEpsZ2 B q k n * √(2 * (n : ℝ) * B) * σ_z *
              ‖sciForward D (x - g (quantizeCube q idx))‖) ∧
        ‖z‖ ^ 2 ≤ 3 * (n : ℝ) * σ_z ^ 2 := by rfl

private lemma measureReal_union_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A B : Set Ω) : μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩) (measure_union_le A B)

private lemma measureReal_iUnion_fintype_le_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ι → Set Ω) :
    μ.real (⋃ i : ι, A i) ≤ ∑ i : ι, μ.real (A i) := by
  have hle : μ (⋃ i : ι, A i) ≤ ∑ i : ι, μ (A i) := by
    simpa using measure_biUnion_finset_le (Finset.univ : Finset ι) A
  have htop : (∑ i : ι, μ (A i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top μ (A i)).ne
  exact (ENNReal.toReal_mono htop hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (A i))

private lemma exp_scaled_eps_eq {B q k n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hB : 1 ≤ B) (hn : 1 ≤ n) :
    Real.exp (-2 * (n : ℝ) * ((B : ℝ) * √(c * q * k * Real.log 2 / (2 * n))) ^ 2 / (B : ℝ) ^ 2) =
      (2 : ℝ) ^ (-c * q * k) ∧
      Real.exp (-((n : ℝ) * B * (√(c * q * k * Real.log 2 / ((n : ℝ) * B))) ^ 2)) =
        (2 : ℝ) ^ (-c * q * k) := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; field_simp [hB0, hn0]
  · rw [Real.sq_sqrt (by positivity), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; field_simp [hB0, hn0]

private lemma card_quant_mul_rpow_eq (q k : ℕ) :
    (Fintype.card (Fin k → Fin (2 ^ q)) : ℝ) * (2 : ℝ) ^ (-(1.5 : ℝ) * q * k) =
      (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
  have hcard : (Fintype.card (Fin k → Fin (2 ^ q)) : ℝ) = (2 : ℝ) ^ ((q : ℝ) * k) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast, Nat.cast_mul]
  rw [hcard, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

/-- High-probability union bound: with `q = ⌈log₂ (log₂ n)⌉₊`, there exists a measurable event `G`
on which `IsNoisyGoodSample` holds pointwise and
`P(G) > 1 - (2^(-0.5 k log₂ (log₂ n) + 3) + exp (-0.3 n))`. -/
theorem noisyGoodSample_prob_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k) {p : unitInterval}
    {ρ σ_z : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z)
    {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    {θtilde : EuclideanSpace ℝ (Fin k)} (hθtilde : θtilde ∈ EuclideanSpace.unitCube k) :
    ∃ G : Set Ω, MeasurableSet G ∧
      (∀ ω ∈ G, IsNoisyGoodSample B n (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k (p : ℝ) ρ σ_z
        x (g θtilde) g (fun i j ↦ D i j ω) (WithLp.toLp 2 fun j ↦ Z j ω)) ∧
      1 - ((2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) +
          Real.exp (-0.3 * (n : ℝ))) < μ.real G := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  let q : ℕ := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hn1 : 1 ≤ n := by omega
  have hq1 : 1 ≤ q := Nat.one_le_ceil_iff.mpr (logb_two_logb_two_pos hn).2
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε1_pos : 0 < noisyEps1 B q k n := by rw [noisyEps1_def]; positivity
  have hε2_pos : 0 < noisyEps2 B q k n := by rw [noisyEps2_def]; positivity
  have hdiff_bdd : ∀ {θ : EuclideanSpace ℝ (Fin k)}, θ ∈ EuclideanSpace.unitCube k →
      ∀ i j, |(x - g θ) (i, j)| ≤ ρ := fun {θ} hθ i j ↦ by
    rw [PiLp.sub_apply]
    linarith [abs_sub (x (i, j)) (g θ (i, j)), hx_bdd i j, hg_bdd θ hθ i j]
  have hD_bin_ae : ∀ᵐ ω ∂μ, ∀ i j, D i j ω = 0 ∨ D i j ω = 1 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hD_law i j)
  have hD_meas : ∀ i j, AEMeasurable (D i j) μ := fun i j ↦ (hD_law i j).aemeasurable
  let S : Set Ω := {ω | IsNoisyGoodSample B n q k (p : ℝ) ρ σ_z x (g θtilde) g
    (fun i j ↦ D i j ω) (WithLp.toLp 2 fun j ↦ Z j ω)}
  let B0 : Set Ω := {ω | ¬ ∀ i j, D i j ω = 0 ∨ D i j ω = 1}
  let B1 : Set Ω := {ω | ((p : ℝ) ^ 2 / n) *
      ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - g θtilde) i‖ ^ 2 +
      (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖x - g θtilde‖ ^ 2 + (B : ℝ) * ρ ^ 2 * noisyEps1 B q k n <
      (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) (x - g θtilde)‖ ^ 2}
  let B2_idx : (Fin k → Fin (2 ^ q)) → Set Ω := fun idx ↦
    {ω | (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) (x - g (quantizeCube q idx))‖ ^ 2 <
      ((p : ℝ) ^ 2 / n) * ‖∑ i, (cubeVecEquiv B n).symm (x - g (quantizeCube q idx)) i‖ ^ 2 +
        (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖x - g (quantizeCube q idx)‖ ^ 2 -
        (B : ℝ) * ρ ^ 2 * noisyEps2 B q k n}
  let B3_idx : (Fin k → Fin (2 ^ q)) → Set Ω := fun idx ↦
    {ω | ((p : ℝ) ^ 2 / n) * ‖∑ i, (cubeVecEquiv B n).symm (x - g (quantizeCube q idx)) i‖ ^ 2 +
      (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖x - g (quantizeCube q idx)‖ ^ 2 +
      (B : ℝ) * ρ ^ 2 * noisyEps2 B q k n <
      (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) (x - g (quantizeCube q idx))‖ ^ 2}
  let Bz1 : Set Ω := {ω | noisyEpsZ1 B q k n * √(2 * (n : ℝ) * B) * σ_z *
      ‖sciForward (fun i j ↦ D i j ω) (x - g θtilde)‖ <
      |⟪WithLp.toLp 2 (fun j ↦ Z j ω), sciForward (fun i j ↦ D i j ω) (x - g θtilde)⟫|}
  let Bz2_idx : (Fin k → Fin (2 ^ q)) → Set Ω := fun idx ↦
    {ω | noisyEpsZ2 B q k n * √(2 * (n : ℝ) * B) * σ_z *
      ‖sciForward (fun i j ↦ D i j ω) (x - g (quantizeCube q idx))‖ <
      |⟪WithLp.toLp 2 (fun j ↦ Z j ω),
        sciForward (fun i j ↦ D i j ω) (x - g (quantizeCube q idx))⟫|}
  let Bz3 : Set Ω := {ω | (n : ℝ) * σ_z ^ 2 * (1 + 2) < ∑ j : Fin n, (Z j ω) ^ 2}
  have hSc_sub : Sᶜ ⊆ B0 ∪ B1 ∪ (⋃ idx, B2_idx idx) ∪ (⋃ idx, B3_idx idx) ∪
      Bz1 ∪ (⋃ idx, Bz2_idx idx) ∪ Bz3 := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hz1⟩, hz2⟩, hz3⟩
    apply hω; rw [mem_ofPred_eq, isNoisyGoodSample_iff]
    refine ⟨not_not.mp h0, not_lt.mp h1, fun idx ↦ not_lt.mp (h2 idx),
      fun idx ↦ not_lt.mp (h3 idx), not_lt.mp hz1, fun idx ↦ not_lt.mp (hz2 idx), ?_⟩
    have hnorm_z : ‖WithLp.toLp 2 (fun j ↦ Z j ω)‖ ^ 2 = ∑ j : Fin n, (Z j ω) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    have hz3' : ¬ (n : ℝ) * σ_z ^ 2 * (1 + 2) < ∑ j : Fin n, (Z j ω) ^ 2 := hz3
    linarith
  have hB0_zero : μ.real B0 = 0 := by
    have hnull : μ B0 = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hD_bin_ae.mono fun ω hω hnot ↦ hnot hω)
    simp [measureReal_def, hnull]
  have ⟨hexp1, hexpz1⟩ := exp_scaled_eps_eq (B := B) (q := q) (k := k) (n := n)
    (by norm_num : (0 : ℝ) ≤ 0.5) hB hn1
  have ⟨hexp2, hexpz2⟩ := exp_scaled_eps_eq (B := B) (q := q) (k := k) (n := n)
    (by norm_num : (0 : ℝ) ≤ 1.5) hB hn1
  have hB1_lt : μ.real B1 < (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
    have hlt := sciForward_norm_sq_upper_tail_lt hB hn1 hD_indep hD_law (x - g θtilde)
      hρ hε1_pos (hdiff_bdd hθtilde)
    rwa [noisyEps1_def, hexp1] at hlt
  have hne_idx : (Finset.univ : Finset (Fin k → Fin (2 ^ q))).Nonempty :=
    ⟨fun _ ↦ ⟨0, Nat.pos_of_ne_zero (by positivity)⟩, Finset.mem_univ _⟩
  have hB2_lt : μ.real (⋃ idx, B2_idx idx) < (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
    calc μ.real (⋃ idx, B2_idx idx)
        ≤ ∑ idx : Fin k → Fin (2 ^ q), μ.real (B2_idx idx) := measureReal_iUnion_fintype_le_sum _
      _ < ∑ _idx : Fin k → Fin (2 ^ q), (2 : ℝ) ^ (-(1.5 : ℝ) * q * k) :=
          Finset.sum_lt_sum_of_nonempty hne_idx fun idx _ ↦ by
            have hlt := sciForward_norm_sq_lower_tail_lt hB hn1 hD_indep hD_law
              (x - g (quantizeCube q idx)) hρ hε2_pos (hdiff_bdd (quantizeCube_mem_unitCube q idx))
            rwa [noisyEps2_def, hexp2] at hlt
      _ = (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact card_quant_mul_rpow_eq q k
  have hB3_lt : μ.real (⋃ idx, B3_idx idx) < (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
    calc μ.real (⋃ idx, B3_idx idx)
        ≤ ∑ idx : Fin k → Fin (2 ^ q), μ.real (B3_idx idx) := measureReal_iUnion_fintype_le_sum _
      _ < ∑ _idx : Fin k → Fin (2 ^ q), (2 : ℝ) ^ (-(1.5 : ℝ) * q * k) :=
          Finset.sum_lt_sum_of_nonempty hne_idx fun idx _ ↦ by
            have hlt := sciForward_norm_sq_upper_tail_lt hB hn1 hD_indep hD_law
              (x - g (quantizeCube q idx)) hρ hε2_pos (hdiff_bdd (quantizeCube_mem_unitCube q idx))
            rwa [noisyEps2_def, hexp2] at hlt
      _ = (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact card_quant_mul_rpow_eq q k
  have hBz1_le : μ.real Bz1 ≤ 2 * (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
    have hle := gaussianNoise_inner_tail_sci hσ (noisyEpsZ1_nonneg B q k n)
      hD_meas hD_bin_ae hZ_indep hZ_law hDZ_indep (x - g θtilde)
    rwa [noisyEpsZ1_def, hexpz1] at hle
  have hBz2_le : μ.real (⋃ idx, Bz2_idx idx) ≤ 2 * (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
    calc μ.real (⋃ idx, Bz2_idx idx)
        ≤ ∑ idx : Fin k → Fin (2 ^ q), μ.real (Bz2_idx idx) := measureReal_iUnion_fintype_le_sum _
      _ ≤ ∑ _idx : Fin k → Fin (2 ^ q), 2 * (2 : ℝ) ^ (-(1.5 : ℝ) * q * k) :=
          Finset.sum_le_sum fun idx _ ↦ by
            have hle := gaussianNoise_inner_tail_sci hσ (noisyEpsZ2_nonneg B q k n)
              hD_meas hD_bin_ae hZ_indep hZ_law hDZ_indep (x - g (quantizeCube q idx))
            rwa [noisyEpsZ2_def, hexpz2] at hle
      _ = 2 * (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linear_combination 2 * card_quant_mul_rpow_eq q k
  have hBz3_lt : μ.real Bz3 < Real.exp (-0.3 * (n : ℝ)) :=
    gaussianNoise_norm_sq_tail_lt hn1 hσ hZ_indep hZ_law
  have hSc_le : μ.real Sᶜ ≤ μ.real B0 + μ.real B1 + μ.real (⋃ idx, B2_idx idx) +
      μ.real (⋃ idx, B3_idx idx) + μ.real Bz1 + μ.real (⋃ idx, Bz2_idx idx) + μ.real Bz3 := by
    have hsub0 := measureReal_mono (μ := μ) hSc_sub
    have hu6 := measureReal_union_le_add (μ := μ)
      (B0 ∪ B1 ∪ (⋃ idx, B2_idx idx) ∪ (⋃ idx, B3_idx idx) ∪ Bz1 ∪ (⋃ idx, Bz2_idx idx)) Bz3
    have hu5 := measureReal_union_le_add (μ := μ)
      (B0 ∪ B1 ∪ (⋃ idx, B2_idx idx) ∪ (⋃ idx, B3_idx idx) ∪ Bz1) (⋃ idx, Bz2_idx idx)
    have hu4 := measureReal_union_le_add (μ := μ)
      (B0 ∪ B1 ∪ (⋃ idx, B2_idx idx) ∪ (⋃ idx, B3_idx idx)) Bz1
    have hu3 := measureReal_union_le_add (μ := μ)
      (B0 ∪ B1 ∪ (⋃ idx, B2_idx idx)) (⋃ idx, B3_idx idx)
    have hu2 := measureReal_union_le_add (μ := μ) (B0 ∪ B1) (⋃ idx, B2_idx idx)
    have hu1 := measureReal_union_le_add (μ := μ) B0 B1
    linarith
  have hrpow_pos : 0 < (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) := Real.rpow_pos_of_pos (by norm_num) _
  have h8_eq : 8 * (2 : ℝ) ^ (-(0.5 : ℝ) * q * k) = (2 : ℝ) ^ (-(0.5 : ℝ) * q * k + 3) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hrpow_mono : (2 : ℝ) ^ (-(0.5 : ℝ) * q * k + 3) ≤
      (2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hceil : Real.logb 2 (Real.logb 2 n) ≤ (q : ℝ) := Nat.le_ceil _
    nlinarith [hceil, hk_pos]
  let G : Set Ω := (toMeasurable μ Sᶜ)ᶜ
  have hG_prob : μ.real G = 1 - μ.real Sᶜ := by
    have hadd : μ (toMeasurable μ Sᶜ) + μ G = 1 := by
      simpa [G] using measure_add_measure_compl (μ := μ) (measurableSet_toMeasurable μ Sᶜ)
    have hreal : μ.real (toMeasurable μ Sᶜ) + μ.real G = 1 := by
      rw [measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd, ENNReal.toReal_one]
    have htm : μ.real (toMeasurable μ Sᶜ) = μ.real Sᶜ := by
      simp [measureReal_def, measure_toMeasurable]
    linarith
  refine ⟨G, (measurableSet_toMeasurable μ Sᶜ).compl, fun ω hω ↦ ?_, by linarith⟩
  by_contra hnot
  exact hω (subset_toMeasurable μ Sᶜ hnot)

/-! ### 3. Deterministic Consequences on `IsNoisyGoodSample` -/

/-- Any two bounded signals `|u (i, j)| ≤ ρ / 2` and `|v (i, j)| ≤ ρ / 2` satisfy
`‖u - v‖ ≤ ρ √(n B)`. -/
theorem norm_sub_le_rho_mul_sqrt {B n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {u v : EuclideanSpace ℝ (Fin B × Fin n)}
    (hu : ∀ i j, |u (i, j)| ≤ ρ / 2) (hv : ∀ i j, |v (i, j)| ≤ ρ / 2) :
    ‖u - v‖ ≤ ρ * √((n : ℝ) * B) := by
  have hsq : ‖u - v‖ ^ 2 ≤ (ρ * √((n : ℝ) * B)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ p : Fin B × Fin n, ‖(u - v) p‖ ^ 2
        ≤ ∑ _p : Fin B × Fin n, ρ ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          have hle : |u (p.1, p.2) - v (p.1, p.2)| ≤ ρ := by
            linarith [abs_sub (u (p.1, p.2)) (v (p.1, p.2)), hu p.1 p.2, hv p.1 p.2]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = ρ ^ 2 * ((n : ℝ) * B) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
  nlinarith [norm_nonneg (u - v), (by positivity : 0 ≤ ρ * √((n : ℝ) * B))]

private lemma sciForward_add_eq {B n : ℕ} (D : Fin B → Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin B × Fin n)) :
    sciForward D (u + v) = sciForward D u + sciForward D v := by
  ext j; simp [mul_add, Finset.sum_add_distrib]

private lemma sciForward_sub_eq {B n : ℕ} (D : Fin B → Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin B × Fin n)) :
    sciForward D (u - v) = sciForward D u - sciForward D v := by
  ext j; simp [mul_sub, Finset.sum_sub_distrib]

private lemma sum_cubeVecEquiv_symm_eq {B n : ℕ} (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    ∑ i : Fin B, (cubeVecEquiv B n).symm u i =
      WithLp.toLp 2 (fun j : Fin n ↦ ∑ i : Fin B, u (i, j)) := by
  ext j
  have hs : ∀ s : Finset (Fin B),
      (∑ i ∈ s, (cubeVecEquiv B n).symm u i) j = ∑ i ∈ s, u (i, j) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  exact hs Finset.univ

private lemma norm_sum_cubeVecEquiv_symm_sq_le {B n : ℕ}
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 ≤ (B : ℝ) * ‖u‖ ^ 2 := by
  rw [sum_cubeVecEquiv_symm_eq]; exact norm_sum_frames_sq_le u

private lemma frameAverage_eq_smul_sum {B n : ℕ} (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    frameAverage u = (B : ℝ)⁻¹ • ∑ i : Fin B, (cubeVecEquiv B n).symm u i := by
  ext j; rw [frameAverage_apply, PiLp.smul_apply, smul_eq_mul, sum_cubeVecEquiv_symm_eq]

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  have hsq : (√(a + b)) ^ 2 ≤ (√a + √b) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [(by positivity : 0 ≤ 2 * (√a * √b))]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Deterministic noisy basic inequality: for a DIP-SCI minimizer `xhat` on `y = H x + z` and any
`θtilde ∈ [0, 1]^k`,
`‖H(x - xhat_q)‖² ≤ ‖H(x - g θtilde)‖² + 2 |⟪z, H(x - xhat_q)⟫| + 2 |⟪z, H(x - g θtilde)⟫|
  + (2 ‖z‖ + 2 ‖H(x - xhat_q)‖) ‖H(xhat_q - xhat)‖`. -/
theorem noisy_measurement_quad_bounds {B n k : ℕ} {D : Fin B → Fin n → ℝ}
    {x xhat xhat_q : EuclideanSpace ℝ (Fin B × Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    (hmin : IsDipSciMinimizer (sciForward D x + z) D g xhat)
    {θtilde : EuclideanSpace ℝ (Fin k)} (hθtilde : θtilde ∈ EuclideanSpace.unitCube k) :
    ‖sciForward D (x - xhat_q)‖ ^ 2 ≤
      ‖sciForward D (x - g θtilde)‖ ^ 2 + 2 * |⟪z, sciForward D (x - xhat_q)⟫| +
        2 * |⟪z, sciForward D (x - g θtilde)⟫| +
        (2 * ‖z‖ + 2 * ‖sciForward D (x - xhat_q)‖) * ‖sciForward D (xhat_q - xhat)‖ := by
  rcases (isDipSciMinimizer_iff _ _ _ _).mp hmin with ⟨θhat, _hθhat, rfl, hopt⟩
  have hle_norm : ‖sciForward D (x - g θhat) + z‖ ≤ ‖sciForward D (x - g θtilde) + z‖ := by
    have h1 : sciForward D x + z - sciForward D (g θhat) = sciForward D (x - g θhat) + z := by
      rw [sciForward_sub_eq]; abel
    have h2 : sciForward D x + z - sciForward D (g θtilde) = sciForward D (x - g θtilde) + z := by
      rw [sciForward_sub_eq]; abel
    simpa [h1, h2] using hopt θtilde hθtilde
  have hsq_opt := pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_comm z _, real_inner_comm z _] at hsq_opt
  have hbd1 : ‖sciForward D (x - g θhat)‖ ^ 2 ≤ ‖sciForward D (x - g θtilde)‖ ^ 2 +
      2 * |⟪z, sciForward D (x - g θhat)⟫| + 2 * |⟪z, sciForward D (x - g θtilde)⟫| := by
    linarith [neg_abs_le ⟪z, sciForward D (x - g θhat)⟫,
      le_abs_self ⟪z, sciForward D (x - g θtilde)⟫]
  let uq := sciForward D (x - xhat_q); let wq := sciForward D (xhat_q - g θhat)
  have hdecomp : sciForward D (x - g θhat) = uq + wq := by
    dsimp [uq, wq]; rw [← sciForward_add_eq]; congr 1; abel
  have hinner_split : |⟪z, sciForward D (x - g θhat)⟫| ≤ |⟪z, uq⟫| + ‖z‖ * ‖wq‖ := by
    rw [hdecomp, inner_add_right]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_real_inner_le_norm z wq))
  have hnorm_lower : ‖uq‖ ^ 2 - 2 * ‖uq‖ * ‖wq‖ ≤ ‖sciForward D (x - g θhat)‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
    have hcs : -‖uq‖ * ‖wq‖ ≤ ⟪uq, wq⟫ := by
      linarith [neg_abs_le ⟪uq, wq⟫, abs_real_inner_le_norm uq wq]
    nlinarith [sq_nonneg ‖wq‖]
  dsimp [uq, wq] at hinner_split hnorm_lower; linarith

private lemma sciForward_norm_upper_of_event {B n : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    {p ρ ε d : ℝ} (hp0 : 0 ≤ p) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    {D : Fin B → Fin n → ℝ} {u : EuclideanSpace ℝ (Fin B × Fin n)}
    (hu_sq : ‖u‖ ^ 2 ≤ ((n : ℝ) * B) * d ^ 2)
    (hE : (1 / (n : ℝ)) * ‖sciForward D u‖ ^ 2 ≤
      (p ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
        ((p - p ^ 2) / n) * ‖u‖ ^ 2 + (B : ℝ) * ρ ^ 2 * ε) :
    ‖sciForward D u‖ ^ 2 ≤ ((n : ℝ) * B) * (maskPoly B p * d ^ 2 + ρ ^ 2 * ε) ∧
      ‖sciForward D u‖ ≤ √((n : ℝ) * B) * (√(maskPoly B p) * d + ρ * √ε) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnB_pos : 0 < (n : ℝ) * B := mul_pos hn_pos hB_pos
  have hmp_nn : 0 ≤ maskPoly B p := maskPoly_nonneg hB hp0
  have hsq : ‖sciForward D u‖ ^ 2 ≤ ((n : ℝ) * B) * (maskPoly B p * d ^ 2 + ρ ^ 2 * ε) := by
    have h1 := mul_le_mul_of_nonneg_left hE hn_pos.le
    have hpoly : p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 + (p - p ^ 2) * ‖u‖ ^ 2 ≤
        maskPoly B p * (((n : ℝ) * B) * d ^ 2) :=
      calc p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 + (p - p ^ 2) * ‖u‖ ^ 2
          ≤ p ^ 2 * ((B : ℝ) * ‖u‖ ^ 2) + (p - p ^ 2) * ‖u‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_sum_cubeVecEquiv_symm_sq_le u)
              (sq_nonneg p)) le_rfl
        _ = maskPoly B p * ‖u‖ ^ 2 := p_sq_add_p_sub_sq_le B p _
        _ ≤ maskPoly B p * (((n : ℝ) * B) * d ^ 2) := mul_le_mul_of_nonneg_left hu_sq hmp_nn
    have hr1 : (n : ℝ) * ((1 / (n : ℝ)) * ‖sciForward D u‖ ^ 2) = ‖sciForward D u‖ ^ 2 := by
      field_simp [hn_pos.ne']
    have hr2 : (n : ℝ) * ((p ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
        ((p - p ^ 2) / n) * ‖u‖ ^ 2 + (B : ℝ) * ρ ^ 2 * ε) =
        p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
          (p - p ^ 2) * ‖u‖ ^ 2 + (n : ℝ) * B * ρ ^ 2 * ε := by field_simp [hn_pos.ne']
    linarith
  refine ⟨hsq, ?_⟩
  calc ‖sciForward D u‖ = √(‖sciForward D u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(((n : ℝ) * B) * (maskPoly B p * d ^ 2 + ρ ^ 2 * ε)) := Real.sqrt_le_sqrt hsq
    _ = √((n : ℝ) * B) * √(maskPoly B p * d ^ 2 + ρ ^ 2 * ε) := Real.sqrt_mul hnB_pos.le _
    _ ≤ √((n : ℝ) * B) * (√(maskPoly B p * d ^ 2) + √(ρ ^ 2 * ε)) :=
        mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
    _ = √((n : ℝ) * B) * (√(maskPoly B p) * d + ρ * √ε) := by
        rw [Real.sqrt_mul hmp_nn, Real.sqrt_sq hd, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]

private lemma inner_z_upper_of_norm {B n : ℕ} (_hB : 1 ≤ B) (_hn : 1 ≤ n)
    {p ρ σ_z ε εz d : ℝ} (hσ : 0 ≤ σ_z) (hεz : 0 ≤ εz)
    {v z : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ √((n : ℝ) * B) * (√(maskPoly B p) * d + ρ * √ε))
    (hz : |⟪z, v⟫| ≤ εz * √(2 * (n : ℝ) * B) * σ_z * ‖v‖) :
    2 * |⟪z, v⟫| ≤
      ((n : ℝ) * B) * (εz * √(8 * maskPoly B p) * d * σ_z + 2 * √2 * ρ * σ_z * (εz * √ε)) := by
  have hnB_nn : 0 ≤ (n : ℝ) * B := by positivity
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt8 : 2 * √2 * √(maskPoly B p) = √(8 * maskPoly B p) := by
    rw [show 8 * maskPoly B p = 4 * (2 * maskPoly B p) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
  have hsqrt_2nB : √(2 * (n : ℝ) * B) * √((n : ℝ) * B) = √2 * ((n : ℝ) * B) := by
    rw [show 2 * (n : ℝ) * B = 2 * ((n : ℝ) * B) by ring, Real.sqrt_mul (by norm_num),
      mul_assoc, Real.mul_self_sqrt hnB_nn]
  have hmul := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ εz * √(2 * (n : ℝ) * B) * σ_z)
  have hstep : 2 * |⟪z, v⟫| ≤ 2 * (εz * √(2 * (n : ℝ) * B) * σ_z *
      (√((n : ℝ) * B) * (√(maskPoly B p) * d + ρ * √ε))) := by linarith
  refine hstep.trans_eq ?_
  calc 2 * (εz * √(2 * (n : ℝ) * B) * σ_z * (√((n : ℝ) * B) * (√(maskPoly B p) * d + ρ * √ε)))
      = 2 * εz * σ_z * (√(2 * (n : ℝ) * B) * √((n : ℝ) * B)) *
          (√(maskPoly B p) * d + ρ * √ε) := by ring
    _ = 2 * εz * σ_z * (√2 * ((n : ℝ) * B)) * (√(maskPoly B p) * d + ρ * √ε) := by rw [hsqrt_2nB]
    _ = ((n : ℝ) * B) * (εz * (2 * √2 * √(maskPoly B p)) * d * σ_z +
          2 * √2 * ρ * σ_z * (εz * √ε)) := by ring
    _ = ((n : ℝ) * B) * (εz * √(8 * maskPoly B p) * d * σ_z +
          2 * √2 * ρ * σ_z * (εz * √ε)) := by rw [hsqrt8]

/-- Master deterministic quadratic inequality on `IsNoisyGoodSample` with effective representation
error `min δ ρ`. -/
theorem noisy_master_lower_upper {B n q k : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    {p ρ σ_z L δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    {x xhat : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {D : Fin B → Fin n → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    {θtilde : EuclideanSpace ℝ (Fin k)} (hθtilde : θtilde ∈ EuclideanSpace.unitCube k)
    (hgood : IsNoisyGoodSample B n q k p ρ σ_z x (g θtilde) g D z)
    (hmin : IsDipSciMinimizer (sciForward D x + z) D g xhat)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hδ : (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ) :
    (∃ idx : Fin k → Fin (2 ^ q),
      let xhat_q := g (quantizeCube q idx)
      let Δ_q := (1 / √((n : ℝ) * B)) * ‖x - xhat_q‖
      let δ_eff := min δ ρ
      ‖xhat_q - xhat‖ ≤ L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ) ∧
        (p ^ 2 / ((n : ℝ) * B)) *
            ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 +
          (p - p ^ 2) * Δ_q ^ 2 ≤
          maskPoly B p * δ_eff ^ 2 +
            noisyEpsZ2 B q k n * √(8 * maskPoly B p) * σ_z * Δ_q +
            noisyEpsZ1 B q k n * √(8 * maskPoly B p) * δ_eff * σ_z +
            noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) := by
  rcases (isDipSciMinimizer_iff _ _ _ _).mp hmin with ⟨θhat, hθhat_mem, hxhat_eq, _⟩
  obtain ⟨idx, hidx_close⟩ := exists_quantizeCube_close q hθhat_mem
  refine ⟨idx, ?_⟩; dsimp only
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnB_pos : 0 < (n : ℝ) * B := mul_pos hn_pos hB_pos
  have hsqrt_nB_pos : 0 < √((n : ℝ) * B) := Real.sqrt_pos.mpr hnB_pos
  have hquant_err : ‖g (quantizeCube q idx) - xhat‖ ≤ L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ) := by
    have hdist := hg_lip.dist_le_mul _ (quantizeCube_mem_unitCube q idx) _ hθhat_mem
    rw [hxhat_eq, ← dist_eq_norm]
    calc dist (g (quantizeCube q idx)) (g θhat)
        ≤ (Real.toNNReal L : ℝ) * dist (quantizeCube q idx) θhat := hdist
      _ = L * ‖θhat - quantizeCube q idx‖ := by
          rw [Real.coe_toNNReal L hL, dist_comm, dist_eq_norm]
      _ ≤ L * ((2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ)) := mul_le_mul_of_nonneg_left hidx_close hL
      _ = L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ) := by ring
  refine ⟨hquant_err, ?_⟩
  rcases (isNoisyGoodSample_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hgood with
    ⟨hD_bin, hE1, hE2, hE3, hEz1, hEz2, hEz3⟩
  set xhat_q : EuclideanSpace ℝ (Fin B × Fin n) := g (quantizeCube q idx)
  set Δ_q : ℝ := (1 / √((n : ℝ) * B)) * ‖x - xhat_q‖
  set δ_eff : ℝ := min δ ρ
  have hρ_tilde : (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ ρ := by
    have hle := norm_sub_le_rho_mul_sqrt hρ hx_bdd (hg_bdd θtilde hθtilde)
    rw [one_div, inv_mul_le_iff₀ hsqrt_nB_pos]; linarith
  have hδ_eff_ge : (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ_eff := le_min hδ hρ_tilde
  have hδ_eff_nn : 0 ≤ δ_eff := le_trans (by positivity) hδ_eff_ge
  have htilde_sq : ‖x - g θtilde‖ ^ 2 ≤ ((n : ℝ) * B) * δ_eff ^ 2 := by
    have hmul : ‖x - g θtilde‖ ≤ √((n : ℝ) * B) * δ_eff := by
      have := mul_le_mul_of_nonneg_left hδ_eff_ge hsqrt_nB_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hsqrt_nB_pos.ne', one_mul] at this
    exact (pow_le_pow_left₀ (norm_nonneg _) hmul 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hnB_pos.le])
  have hΔq_nn : 0 ≤ Δ_q := by positivity
  have hΔq_le_ρ : Δ_q ≤ ρ := by
    have hle := norm_sub_le_rho_mul_sqrt hρ hx_bdd
      (hg_bdd (quantizeCube q idx) (quantizeCube_mem_unitCube q idx))
    change (1 / √((n : ℝ) * B)) * ‖x - g (quantizeCube q idx)‖ ≤ ρ
    rw [one_div, inv_mul_le_iff₀ hsqrt_nB_pos]; linarith
  have hxhatq_sq : ‖x - xhat_q‖ ^ 2 = ((n : ℝ) * B) * Δ_q ^ 2 := by
    have hd : Δ_q = (1 / √((n : ℝ) * B)) * ‖x - xhat_q‖ := rfl
    rw [hd, mul_pow, div_pow, one_pow, Real.sq_sqrt hnB_pos.le]; field_simp [hnB_pos.ne']
  obtain ⟨hH_tilde_sq, hH_tilde_norm⟩ := sciForward_norm_upper_of_event hB hn hp0 hρ
    (noisyEps1_nonneg B q k n) hδ_eff_nn htilde_sq hE1
  obtain ⟨_, hH_q_norm⟩ := sciForward_norm_upper_of_event hB hn hp0 hρ
    (noisyEps2_nonneg B q k n) hΔq_nn hxhatq_sq.le (hE3 idx)
  have hz1_bound := inner_z_upper_of_norm hB hn hσ (noisyEpsZ1_nonneg B q k n)
    hH_tilde_norm hEz1
  have hz2_bound := inner_z_upper_of_norm hB hn hσ (noisyEpsZ2_nonneg B q k n)
    hH_q_norm (hEz2 idx)
  have hz_norm : ‖z‖ ≤ √3 * √(n : ℝ) * σ_z := by
    have hsq : ‖z‖ ^ 2 ≤ (√3 * √(n : ℝ) * σ_z) ^ 2 :=
      hEz3.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn_pos.le])
    nlinarith [norm_nonneg z, (by positivity : 0 ≤ √3 * √(n : ℝ) * σ_z)]
  have hH_q_coarse : ‖sciForward D (x - xhat_q)‖ ≤
      √(n : ℝ) * √(B : ℝ) * (ρ * (√(B : ℝ) + √(noisyEps2 B q k n))) := by
    have hprod_le : √(maskPoly B p) * Δ_q ≤ √(B : ℝ) * ρ :=
      mul_le_mul (Real.sqrt_le_sqrt (maskPoly_le hB ⟨hp0, hp1⟩)) hΔq_le_ρ hΔq_nn (by positivity)
    rw [Real.sqrt_mul hn_pos.le] at hH_q_norm
    calc ‖sciForward D (x - xhat_q)‖
        ≤ √(n : ℝ) * √(B : ℝ) * (√(maskPoly B p) * Δ_q + ρ * √(noisyEps2 B q k n)) := hH_q_norm
      _ ≤ √(n : ℝ) * √(B : ℝ) * (√(B : ℝ) * ρ + ρ * √(noisyEps2 B q k n)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = √(n : ℝ) * √(B : ℝ) * (ρ * (√(B : ℝ) + √(noisyEps2 B q k n))) := by ring
  have hquant_prod : (2 * ‖z‖ + 2 * ‖sciForward D (x - xhat_q)‖) *
      ‖sciForward D (xhat_q - xhat)‖ ≤ ((n : ℝ) * B) * noisyQuantRem B q k n ρ σ_z L := by
    have hw_le : ‖sciForward D (xhat_q - xhat)‖ ≤
        (B : ℝ) * (L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ)) :=
      (norm_sciMatrix_mulVec_le_mul hB hD_bin (xhat_q - xhat)).trans
        (mul_le_mul_of_nonneg_left hquant_err hB_pos.le)
    have hsum_u : 2 * ‖z‖ + 2 * ‖sciForward D (x - xhat_q)‖ ≤
        √(n : ℝ) * (2 * √3 * σ_z + 2 * √(B : ℝ) * ρ * (√(B : ℝ) + √(noisyEps2 B q k n))) := by
      linarith
    refine (mul_le_mul hsum_u hw_le (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [noisyQuantRem_def, Real.sqrt_div (Nat.cast_nonneg k)]
    have hsqrtn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsqrtn_ne]; rw [Real.sq_sqrt hn_pos.le]; ring
  have hbasic := noisy_measurement_quad_bounds (xhat_q := xhat_q) hmin hθtilde
  have hE2_scaled : p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 +
      (p - p ^ 2) * (((n : ℝ) * B) * Δ_q ^ 2) - ((n : ℝ) * B) * (ρ ^ 2 * noisyEps2 B q k n) ≤
      ‖sciForward D (x - xhat_q)‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (hE2 idx) hn_pos.le
    have hr1 : (n : ℝ) * ((1 / (n : ℝ)) * ‖sciForward D (x - xhat_q)‖ ^ 2) =
        ‖sciForward D (x - xhat_q)‖ ^ 2 := by field_simp [hn_pos.ne']
    have hr2 : (n : ℝ) * ((p ^ 2 / n) *
          ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 +
        ((p - p ^ 2) / n) * ‖x - xhat_q‖ ^ 2 - (B : ℝ) * ρ ^ 2 * noisyEps2 B q k n) =
        p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 +
          (p - p ^ 2) * (((n : ℝ) * B) * Δ_q ^ 2) -
          ((n : ℝ) * B) * (ρ ^ 2 * noisyEps2 B q k n) := by rw [hxhatq_sq]; field_simp [hn_pos.ne']
    linarith
  have hcomb : p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 +
      ((n : ℝ) * B) * ((p - p ^ 2) * Δ_q ^ 2) ≤
      ((n : ℝ) * B) * (maskPoly B p * δ_eff ^ 2 +
        noisyEpsZ2 B q k n * √(8 * maskPoly B p) * σ_z * Δ_q +
        noisyEpsZ1 B q k n * √(8 * maskPoly B p) * δ_eff * σ_z +
        noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) := by
    rw [noisyEpsO_def]; linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hnB_pos.le
  have hlhs_eq : (p ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 +
      ((n : ℝ) * B) * ((p - p ^ 2) * Δ_q ^ 2)) / ((n : ℝ) * B) =
      (p ^ 2 / ((n : ℝ) * B)) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 +
        (p - p ^ 2) * Δ_q ^ 2 := by field_simp [hnB_pos.ne']
  rwa [hlhs_eq, mul_div_cancel_left₀ _ hnB_pos.ne'] at hdiv

/-- Full-signal noisy recovery bound deduced from `noisy_master_lower_upper` for `0 < p < 1` via
completing the square on `Δ_q`. -/
theorem noisy_delta_q_bound {B n q k : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    {p ρ σ_z L δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    {x xhat : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {D : Fin B → Fin n → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    {θtilde : EuclideanSpace ℝ (Fin k)} (hθtilde : θtilde ∈ EuclideanSpace.unitCube k)
    (hgood : IsNoisyGoodSample B n q k p ρ σ_z x (g θtilde) g D z)
    (hmin : IsDipSciMinimizer (sciForward D x + z) D g xhat)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hδ : (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ) :
    (1 / √((n : ℝ) * B)) * ‖x - xhat‖ ≤
      σ_z * noisyEpsZ2 B q k n * √(2 * maskPoly B p) / (p * (1 - p)) +
        √((1 / (p * (1 - p))) *
          (2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * maskPoly B p / (p * (1 - p)) +
            maskPoly B p * δ ^ 2 + noisyEpsZ1 B q k n * √(8 * maskPoly B p) * δ * σ_z +
            noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L)) +
        L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) := by
  obtain ⟨idx, hquant_err, hmaster⟩ := noisy_master_lower_upper hB hn hp0.le hp1.le hρ hσ hL
    hθtilde hgood hmin hg_lip hx_bdd hg_bdd hδ
  let xhat_q := g (quantizeCube q idx); let Δ_q := (1 / √((n : ℝ) * B)) * ‖x - xhat_q‖
  let δ_eff := min δ ρ
  have hp_prod_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hmp_nn : 0 ≤ maskPoly B p := maskPoly_nonneg hB hp0.le
  have hδ_eff_nn : 0 ≤ δ_eff := le_min (le_trans (by positivity) hδ) hρ
  have hδ_eff_le : δ_eff ≤ δ := min_le_left δ ρ
  have hfirst_nn : 0 ≤ (p ^ 2 / ((n : ℝ) * B)) *
      ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 := by positivity
  have hquad_δ : (p - p ^ 2) * Δ_q ^ 2 -
      noisyEpsZ2 B q k n * √(8 * maskPoly B p) * σ_z * Δ_q ≤
      maskPoly B p * δ ^ 2 + noisyEpsZ1 B q k n * √(8 * maskPoly B p) * δ * σ_z +
        noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L := by
    have hm1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_eff_nn hδ_eff_le 2) hmp_nn
    have hfac_nn : 0 ≤ noisyEpsZ1 B q k n * √(8 * maskPoly B p) := by
      have := noisyEpsZ1_nonneg B q k n; positivity
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_eff_le hfac_nn) hσ
    linarith
  let b : ℝ := σ_z * noisyEpsZ2 B q k n * √(2 * maskPoly B p) / (p * (1 - p))
  have hsqrt8_eq : √(8 * maskPoly B p) = 2 * √(2 * maskPoly B p) := by
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show 8 * maskPoly B p = 4 * (2 * maskPoly B p) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hcomplete : p * (1 - p) * (Δ_q - b) ^ 2 =
      (p - p ^ 2) * Δ_q ^ 2 - noisyEpsZ2 B q k n * √(8 * maskPoly B p) * σ_z * Δ_q +
        2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * maskPoly B p / (p * (1 - p)) := by
    dsimp [b]; rw [hsqrt8_eq]
    have hsq_b : (σ_z * noisyEpsZ2 B q k n * √(2 * maskPoly B p)) ^ 2 =
        σ_z ^ 2 * noisyEpsZ2 B q k n ^ 2 * (2 * maskPoly B p) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hp_prod_pos.ne']; rw [sub_sq, hsq_b]; ring
  let rad : ℝ := (1 / (p * (1 - p))) *
      (2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * maskPoly B p / (p * (1 - p)) +
        maskPoly B p * δ ^ 2 + noisyEpsZ1 B q k n * √(8 * maskPoly B p) * δ * σ_z +
        noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L)
  have hsq_le : (Δ_q - b) ^ 2 ≤ rad := by
    refine le_of_mul_le_mul_left ?_ hp_prod_pos
    dsimp [rad]; rw [← mul_assoc, mul_one_div_cancel hp_prod_pos.ne', one_mul]; linarith
  have hΔq_bound : Δ_q ≤ b + √rad := by
    have habs : Δ_q - b ≤ √rad := (le_abs_self _).trans
      ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq_le))
    linarith
  have hq_scaled : (1 / √((n : ℝ) * B)) * ‖xhat_q - xhat‖ ≤
      L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) := by
    calc (1 / √((n : ℝ) * B)) * ‖xhat_q - xhat‖
        ≤ (1 / √((n : ℝ) * B)) * (L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ)) :=
          mul_le_mul_of_nonneg_left hquant_err (by positivity)
      _ = L * (2 : ℝ) ^ (-(q : ℝ)) * (√(k : ℝ) / √((n : ℝ) * B)) := by ring
      _ = L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) := by
          rw [Real.sqrt_div (Nat.cast_nonneg k)]
  have htri_scaled : (1 / √((n : ℝ) * B)) * ‖x - xhat‖ ≤
      Δ_q + (1 / √((n : ℝ) * B)) * ‖xhat_q - xhat‖ := by
    dsimp [Δ_q]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub x xhat_q xhat)
      (by positivity)
  linarith

/-- Frame-average noisy recovery bound deduced from `noisy_master_lower_upper` for all `0 < p ≤ 1`
(including `p = 1`). -/
theorem noisy_frameAverage_bound_raw {B n q k : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    {p ρ σ_z L δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    {x xhat : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {D : Fin B → Fin n → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    {θtilde : EuclideanSpace ℝ (Fin k)} (hθtilde : θtilde ∈ EuclideanSpace.unitCube k)
    (hgood : IsNoisyGoodSample B n q k p ρ σ_z x (g θtilde) g D z)
    (hmin : IsDipSciMinimizer (sciForward D x + z) D g xhat)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hδ : (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ) :
    (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage xhat‖ ≤
      L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) +
        δ * √(1 + 1 / (p * B)) +
        (1 / (p * √(B : ℝ))) *
          √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B p) +
            noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) := by
  obtain ⟨idx, hquant_err, hmaster⟩ :=
    noisy_master_lower_upper hB hn hp0.le hp1 hρ hσ hL hθtilde hgood hmin hg_lip hx_bdd hg_bdd hδ
  let xhat_q := g (quantizeCube q idx); let Δ_q := (1 / √((n : ℝ) * B)) * ‖x - xhat_q‖
  let δ_eff := min δ ρ
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_nB_pos : 0 < √((n : ℝ) * B) := Real.sqrt_pos.mpr (mul_pos hn_pos hB_pos)
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ
  have hδ_eff_nn : 0 ≤ δ_eff := le_min hδ_nn hρ
  have hΔq_le_ρ : Δ_q ≤ ρ := by
    dsimp [Δ_q]
    have hle := norm_sub_le_rho_mul_sqrt hρ hx_bdd
      (hg_bdd (quantizeCube q idx) (quantizeCube_mem_unitCube q idx))
    rw [one_div, inv_mul_le_iff₀ hsqrt_nB_pos]; linarith
  have hp_sub_nn : 0 ≤ (p - p ^ 2) * Δ_q ^ 2 :=
    mul_nonneg (by nlinarith [hp0, hp1]) (sq_nonneg Δ_q)
  have hmp_nn : 0 ≤ maskPoly B p := maskPoly_nonneg hB hp0.le
  have hsum_sq_bound : (p ^ 2 / ((n : ℝ) * B)) *
      ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2 ≤
      maskPoly B p * δ ^ 2 +
        ((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B p) +
          noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) := by
    have hm1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_eff_nn (min_le_left δ ρ) 2) hmp_nn
    have hm2 : noisyEpsZ2 B q k n * √(8 * maskPoly B p) * σ_z * Δ_q ≤
        noisyEpsZ2 B q k n * √(8 * maskPoly B p) * σ_z * ρ :=
      mul_le_mul_of_nonneg_left hΔq_le_ρ (by have := noisyEpsZ2_nonneg B q k n; positivity)
    have hm3 : noisyEpsZ1 B q k n * √(8 * maskPoly B p) * δ_eff * σ_z ≤
        noisyEpsZ1 B q k n * √(8 * maskPoly B p) * ρ * σ_z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right δ ρ)
        (by have := noisyEpsZ1_nonneg B q k n; positivity)) hσ
    linarith
  have havg_norm_sq : ∀ u : EuclideanSpace ℝ (Fin B × Fin n),
      ‖frameAverage u‖ ^ 2 =
        (B : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 := fun u ↦ by
    rw [frameAverage_eq_smul_sum, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hB_pos.le), mul_pow]
  have havg_q_lhs : (1 / (n : ℝ)) * ‖frameAverage x - frameAverage xhat_q‖ ^ 2 =
      (1 / (p ^ 2 * B)) * ((p ^ 2 / ((n : ℝ) * B)) *
        ‖∑ i : Fin B, (cubeVecEquiv B n).symm (x - xhat_q) i‖ ^ 2) := by
    rw [← frameAverage_sub, havg_norm_sq]; field_simp [hp0.ne', hB_pos.ne', hn_pos.ne']
  have hmp_div_le : (1 / (p ^ 2 * B)) * maskPoly B p ≤ 1 + 1 / (p * B) := by
    rw [maskPoly_def]
    have h1 : (1 / (p ^ 2 * B)) * (p + ((B : ℝ) - 1) * p ^ 2) =
        ((B : ℝ) - 1) / B + 1 / (p * B) := by field_simp [hp0.ne', hB_pos.ne']; ring
    have h2 : ((B : ℝ) - 1) / B ≤ 1 := (div_le_one hB_pos).mpr (by linarith)
    linarith
  let rem : ℝ := (noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B p) +
      noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L
  have havg_q_sq : (1 / (n : ℝ)) * ‖frameAverage x - frameAverage xhat_q‖ ^ 2 ≤
      (1 + 1 / (p * B)) * δ ^ 2 + (1 / (p ^ 2 * B)) * rem := by
    rw [havg_q_lhs]
    linarith [mul_le_mul_of_nonneg_left hsum_sq_bound (by positivity : 0 ≤ 1 / (p ^ 2 * (B : ℝ))),
      mul_le_mul_of_nonneg_right hmp_div_le (sq_nonneg δ)]
  have havg_q_norm : (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage xhat_q‖ ≤
      δ * √(1 + 1 / (p * B)) + (1 / (p * √(B : ℝ))) * √rem := by
    have hlhs : (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage xhat_q‖ =
        √((1 / (n : ℝ)) * ‖frameAverage x - frameAverage xhat_q‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hlhs]
    calc √((1 / (n : ℝ)) * ‖frameAverage x - frameAverage xhat_q‖ ^ 2)
        ≤ √((1 + 1 / (p * B)) * δ ^ 2 + (1 / (p ^ 2 * B)) * rem) := Real.sqrt_le_sqrt havg_q_sq
      _ ≤ √((1 + 1 / (p * B)) * δ ^ 2) + √((1 / (p ^ 2 * B)) * rem) := by
          refine sqrt_add_le_add_sqrt (by positivity) ?_
          dsimp [rem]
          have := noisyEpsZ1_nonneg B q k n; have := noisyEpsZ2_nonneg B q k n
          have := noisyEpsO_nonneg B q k n hρ hσ; have := noisyQuantRem_nonneg B q k n hρ hσ hL
          positivity
      _ = δ * √(1 + 1 / (p * B)) + (1 / (p * √(B : ℝ))) * √rem := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ_nn, mul_comm √(1 + 1 / (p * B)) δ,
            Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
            Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
  have havg_quant : (1 / √(n : ℝ)) * ‖frameAverage xhat_q - frameAverage xhat‖ ≤
      L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) := by
    have hcs : ‖frameAverage xhat_q - frameAverage xhat‖ ^ 2 ≤
        (1 / (B : ℝ)) * ‖xhat_q - xhat‖ ^ 2 := by
      rw [← frameAverage_sub, havg_norm_sq]
      exact (mul_le_mul_of_nonneg_left (norm_sum_cubeVecEquiv_symm_sq_le _)
        (by positivity)).trans_eq (by field_simp [hB_pos.ne'])
    have hnorm_le : ‖frameAverage xhat_q - frameAverage xhat‖ ≤
        (1 / √(B : ℝ)) * ‖xhat_q - xhat‖ := by
      calc ‖frameAverage xhat_q - frameAverage xhat‖
          = √(‖frameAverage xhat_q - frameAverage xhat‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √((1 / (B : ℝ)) * ‖xhat_q - xhat‖ ^ 2) := Real.sqrt_le_sqrt hcs
        _ = (1 / √(B : ℝ)) * ‖xhat_q - xhat‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
              Real.sqrt_sq (norm_nonneg _)]
    calc (1 / √(n : ℝ)) * ‖frameAverage xhat_q - frameAverage xhat‖
        ≤ (1 / √(n : ℝ)) * ((1 / √(B : ℝ)) * ‖xhat_q - xhat‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ ≤ (1 / √(n : ℝ)) * ((1 / √(B : ℝ)) * (L * (2 : ℝ) ^ (-(q : ℝ)) * √(k : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hquant_err (by positivity)) (by positivity)
      _ = L * (2 : ℝ) ^ (-(q : ℝ)) * (√(k : ℝ) / (√(n : ℝ) * √(B : ℝ))) := by ring
      _ = L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) := by
          rw [← Real.sqrt_mul hn_pos.le, ← Real.sqrt_div (Nat.cast_nonneg k)]
  have htri_scaled : (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage xhat‖ ≤
      (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage xhat_q‖ +
        (1 / √(n : ℝ)) * ‖frameAverage xhat_q - frameAverage xhat‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)
  linarith

end Papers.arxiv_2406_03694
