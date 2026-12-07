module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Becker, Holger Hermanns, "Stability
   Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)",
   arXiv:2606.24880, https://arxiv.org/abs/2606.24880. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24880.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of Markov Jump Linear Systems (`main.tex` Section 2.1)

This module formalizes Section 2.1 of Lena Becker and Holger Hermanns, *Stability Checking of
Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)*
(`arXiv:2606.24880`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_24880.realSpectralRadius`: the real spectral radius
  `ρ(M) = (spectralRadius ℂ (M.map Complex.ofReal)).toReal` of a real square matrix.
* `Papers.arxiv_2606_24880.MJLS.IsMeanStable`: mean stability (MS) as defined in `main.tex`
  Definition (lines 445–449).
* `Papers.arxiv_2606_24880.MJLS.IsMeanSquareStable`: mean-square stability (MSS) as defined in
  `main.tex` Definition (lines 450–454).
* `Papers.arxiv_2606_24880.MJLS.IsCondMeanStable`: conditional mean stability
  (`E_{(x, θ)}[x(k) | θ(k) = θ'] → 0` for all `x, θ, θ'`), the sharp condition equivalent to
  `ρ(B_J) < 1`.

## Main results

* `Papers.arxiv_2606_24880.MJLS.isMeanStable_limit_eq_zero` and
  `Papers.arxiv_2606_24880.MJLS.isMeanSquareStable_limit_eq_zero`: when `0 < m`, any global
  moment limit must be `0` (`main.tex` line 458).
* `Papers.arxiv_2606_24880.MJLS.IsMeanSquareStable.isMeanStable`: MSS implies MS (`main.tex`
  line 456).
* `Papers.arxiv_2606_24880.tendsto_pow_zero_iff_realSpectralRadius_lt_one`:
  `M ^ k → 0 ↔ ρ(M) < 1`.
* `Papers.arxiv_2606_24880.MJLS.isMeanSquareStable_iff_realSpectralRadius_lt_one`:
  the MSS characterization of Theorem 1 (`thm:ms-and-mss-spectral-radius`).
* `Papers.arxiv_2606_24880.MJLS.isMeanStable_of_realSpectralRadius_lt_one` and
  `Papers.arxiv_2606_24880.MJLS.isCondMeanStable_iff_realSpectralRadius_lt_one`: the valid
  direction `ρ(B_J) < 1 → MS` and the sharp characterization `IsCondMeanStable ↔ ρ(B_J) < 1`
  (see `Counterexamples.lean` for a strictly-positive 3-mode counterexample to `MS → ρ(B_J) < 1`).
-/

public section

namespace Papers.arxiv_2606_24880

open Filter Topology
open scoped Matrix ENNReal

/-- The spectral radius `ρ(M) ∈ ℝ` of a real square matrix `M`, defined as the real value of the
complex spectral radius `spectralRadius ℂ (M.map Complex.ofReal)`. -/
noncomputable def realSpectralRadius {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (M.map Complex.ofReal)).toReal

section SpectralRadius

variable {ι : Type*} [Fintype ι]

private theorem tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa using h1.add h2

private theorem map_ofReal_pow [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ) :
    (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private theorem realSpectralRadius_eq_gelfandRadius [DecidableEq ι] (M : Matrix ι ι ℝ) :
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    realSpectralRadius M = gelfandRadius (M.map Complex.ofReal) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  unfold realSpectralRadius
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]

/-- The real spectral radius of any real matrix is nonnegative. -/
theorem realSpectralRadius_nonneg (M : Matrix ι ι ℝ) : 0 ≤ realSpectralRadius M :=
  ENNReal.toReal_nonneg

/-- On an empty index type, the spectral radius is `0`. -/
theorem realSpectralRadius_of_isEmpty [IsEmpty ι] (M : Matrix ι ι ℝ) :
    realSpectralRadius M = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [realSpectralRadius_eq_gelfandRadius]
  refine gelfandRadius_of_norm_nonpos (a := M.map Complex.ofReal) ?_
  have h0 : M.map Complex.ofReal = 0 := Subsingleton.elim _ _
  rw [h0, norm_zero]

/-- For every complex eigenpair `(μ, v)` of `M.map Complex.ofReal` with `v ≠ 0`,
`‖μ‖ ≤ realSpectralRadius M`. -/
theorem norm_le_realSpectralRadius_of_mulVec {M : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0) (heig : (M.map Complex.ofReal) *ᵥ v = μ • v) :
    ‖μ‖ ≤ realSpectralRadius M := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [realSpectralRadius_eq_gelfandRadius]
  have hpow : ∀ k : ℕ, ((M.map Complex.ofReal) ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ',
        mul_comm]
  have hex : ∃ i : ι, v i ≠ 0 := Function.ne_iff.mp hv
  rcases hex with ⟨i₀, hi₀⟩
  let vmax : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun j ↦ ‖v j‖)
  have hvmax_pos : 0 < vmax :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi₀)
      (Finset.le_sup' (f := fun j ↦ ‖v j‖) (Finset.mem_univ i₀))
  have hvle : ∀ j : ι, ‖v j‖ ≤ vmax := fun j ↦
    Finset.le_sup' (f := fun j ↦ ‖v j‖) (Finset.mem_univ j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun j ↦ ‖v j‖)
  have hbound : ∀ k : ℕ, ‖μ‖ ^ k ≤ ‖(M.map Complex.ofReal) ^ k‖ := by
    intro k
    have hmul : ‖μ‖ ^ k * vmax ≤ ‖(M.map Complex.ofReal) ^ k‖ * vmax := by
      have heq := congrFun (hpow k) j₀
      have h1 : ‖(((M.map Complex.ofReal) ^ k) *ᵥ v) j₀‖ = ‖μ‖ ^ k * vmax := by
        rw [heq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
        change ‖μ‖ ^ k * ‖v j₀‖ =
          ‖μ‖ ^ k * Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun j ↦ ‖v j‖)
        rw [hj₀]
      rw [← h1]
      calc ‖(((M.map Complex.ofReal) ^ k) *ᵥ v) j₀‖
          = ‖∑ c : ι, ((M.map Complex.ofReal) ^ k) j₀ c * v c‖ := rfl
        _ ≤ ∑ c : ι, ‖((M.map Complex.ofReal) ^ k) j₀ c * v c‖ := norm_sum_le _ _
        _ = ∑ c : ι, ‖((M.map Complex.ofReal) ^ k) j₀ c‖ * ‖v c‖ := by
            simp only [norm_mul]
        _ ≤ ∑ c : ι, ‖((M.map Complex.ofReal) ^ k) j₀ c‖ * vmax :=
            Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (hvle c) (norm_nonneg _)
        _ = (∑ c : ι, ‖((M.map Complex.ofReal) ^ k) j₀ c‖) * vmax := (Finset.sum_mul ..).symm
        _ ≤ ‖(M.map Complex.ofReal) ^ k‖ * vmax := by
            refine mul_le_mul_of_nonneg_right ?_ hvmax_pos.le
            have hrow : ∑ c : ι, ‖((M.map Complex.ofReal) ^ k) j₀ c‖ =
                ((∑ c : ι, ‖((M.map Complex.ofReal) ^ k) j₀ c‖₊ : NNReal) : ℝ) := by
              push_cast; rfl
            rw [hrow, Matrix.linfty_opNorm_def]
            exact_mod_cast Finset.le_sup (f := fun i ↦ ∑ c, ‖((M.map Complex.ofReal) ^ k) i c‖₊)
              (Finset.mem_univ j₀)
    exact le_of_mul_le_mul_right hmul hvmax_pos
  have hlim : Tendsto (fun k : ℕ ↦ (‖μ‖ ^ k) ^ (k : ℝ)⁻¹) atTop (𝓝 ‖μ‖) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    exact (Real.pow_rpow_inv_natCast (norm_nonneg μ) hk).symm
  refine le_of_tendsto_of_tendsto hlim (tendsto_gelfandRadius (M.map Complex.ofReal)) ?_
  filter_upwards [eventually_ne_atTop 0] with k _
  exact Real.rpow_le_rpow (by positivity) (hbound k) (by positivity)

private theorem tendsto_matrix_iff {α : Type*} {f : ℕ → Matrix α α ℝ} {A : Matrix α α ℝ} :
    Tendsto f atTop (𝓝 A) ↔ ∀ i j : α, Tendsto (fun k ↦ f k i j) atTop (𝓝 (A i j)) := by
  have h1 : Tendsto (fun k (i : α) ↦ (f k i : α → ℝ)) atTop (𝓝 fun i : α ↦ (A i : α → ℝ)) ↔
      ∀ i : α, Tendsto (fun k ↦ (f k i : α → ℝ)) atTop (𝓝 (A i : α → ℝ)) :=
    tendsto_pi_nhds
  exact h1.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-- Subcritical matrix powers decay geometrically: `ρ(M) < 1` iff `M ^ k → 0` as `k → ∞`. -/
theorem tendsto_pow_zero_iff_realSpectralRadius_lt_one [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 0) ↔ realSpectralRadius M < 1 := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [realSpectralRadius_eq_gelfandRadius]
  constructor
  · intro hpow
    have hentry : ∀ i j : ι, Tendsto (fun k : ℕ ↦ ‖((M.map Complex.ofReal) ^ k) i j‖)
        atTop (𝓝 0) := by
      intro i j
      have h1 : Tendsto (fun k : ℕ ↦ (M ^ k) i j) atTop (𝓝 0) :=
        tendsto_matrix_iff.mp hpow i j
      have h2 : (fun k : ℕ ↦ ‖((M.map Complex.ofReal) ^ k) i j‖) =
          fun k : ℕ ↦ ‖(M ^ k) i j‖ := by
        ext k
        rw [map_ofReal_pow, Matrix.map_apply, Complex.norm_real]
      rw [h2]
      simpa using h1.norm
    have hnorm : Tendsto (fun k : ℕ ↦ ‖(M.map Complex.ofReal) ^ k‖) atTop (𝓝 0) := by
      have hsum : Tendsto (fun k : ℕ ↦ ∑ i : ι, ∑ j : ι, ‖((M.map Complex.ofReal) ^ k) i j‖)
          atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ fun i _ ↦
          tendsto_finset_sum_zero Finset.univ fun j _ ↦ hentry i j
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hsum
      rw [Matrix.linfty_opNorm_def]
      rcases isEmpty_or_nonempty ι with _ | _
      · simp
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : ι ↦ ∑ j : ι, ‖((M.map Complex.ofReal) ^ k) i j‖₊)
        have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖((M.map Complex.ofReal) ^ k) i j‖₊) =
            ∑ j : ι, ‖((M.map Complex.ofReal) ^ k) i₀ j‖₊ := by
          rw [← Finset.sup'_eq_sup Finset.univ_nonempty, ← hi₀]
        rw [hsup]
        push_cast
        exact Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
          (Finset.mem_univ i₀)
    have hev : ∀ᶠ k : ℕ in atTop, ‖(M.map Complex.ofReal) ^ k‖ < 1 :=
      hnorm.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨k, hk1, hk2⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hgk : gelfandRadius (M.map Complex.ofReal) ^ k < 1 :=
      lt_of_le_of_lt (gelfandRadius_pow_le_norm_pow _ (Nat.ne_of_gt hk2)) hk1
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ gelfandRadius (M.map Complex.ofReal) ^ k := one_le_pow₀ hge
    linarith
  · intro hlt
    let r : ℝ := (gelfandRadius (M.map Complex.ofReal) + 1) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [gelfandRadius_nonneg (M.map Complex.ofReal)]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hgr : gelfandRadius (M.map Complex.ofReal) < r := by dsimp [r]; linarith
    obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (M.map Complex.ofReal) hgr
    rw [tendsto_matrix_iff]
    intro i j
    have hCr : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hCr)
    calc ‖(M ^ k) i j‖
        = ‖((M.map Complex.ofReal) ^ k) i j‖ := by
          rw [map_ofReal_pow, Matrix.map_apply, Complex.norm_real]
      _ ≤ ‖(M.map Complex.ofReal) ^ k‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
      _ ≤ C * r ^ k := hbound k

end SpectralRadius

namespace MJLS

variable {m n : ℕ} (J : MJLS m n)

/-- An MJLS `J` is **mean stable (MS)** iff there exists `μ ∈ ℝ^n` such that for all initial
states `(x, θ) ∈ S_J`, `E_{(x, θ)}[x(k)] → μ` as `k → ∞` (`main.tex` Definition, lines
445–449). -/
def IsMeanStable : Prop :=
  ∃ μ : Fin n → ℝ, ∀ s : MJLSState m n, Tendsto (fun k ↦ J.firstMoment s k) atTop (𝓝 μ)

/-- Characterization of `MJLS.IsMeanStable`. -/
theorem isMeanStable_iff :
    J.IsMeanStable ↔
      ∃ μ : Fin n → ℝ, ∀ s : MJLSState m n, Tendsto (fun k ↦ J.firstMoment s k) atTop (𝓝 μ) := by
  unfold IsMeanStable; rfl

/-- An MJLS `J` is **mean-square stable (MSS)** iff there exists `v ∈ ℝ^{n × n}` such that for
all initial states `(x, θ) ∈ S_J`, `V_{(x, θ)}[x(k)] → v` as `k → ∞` (`main.tex` Definition,
lines 450–454). -/
def IsMeanSquareStable : Prop :=
  ∃ v : Matrix (Fin n) (Fin n) ℝ,
    ∀ s : MJLSState m n, Tendsto (fun k ↦ J.secondMoment s k) atTop (𝓝 v)

/-- An MJLS `J` is **conditionally mean stable** iff for every initial state `(x, θ)` and every
mode `θ'`, `E_{(x, θ)}[x(k) | θ(k) = θ'] → 0` as `k → ∞`. This is the sharp condition equivalent
to `ρ(B_J) < 1` (Costa–Fragoso–Marques 2005). -/
def IsCondMeanStable : Prop :=
  ∀ s : MJLSState m n, ∀ θ' : Fin m, Tendsto (fun k ↦ J.condFirstMoment s k θ') atTop (𝓝 0)

/-- Characterization of `MJLS.IsCondMeanStable`. -/
theorem isCondMeanStable_iff :
    J.IsCondMeanStable ↔
      ∀ s : MJLSState m n, ∀ θ' : Fin m,
        Tendsto (fun k ↦ J.condFirstMoment s k θ') atTop (𝓝 0) := by
  unfold IsCondMeanStable; rfl

/-- Starting from `x = 0`, the continuous state stays `0` along every finite mode sequence. -/
theorem evolveState_zero_vec {k : ℕ} (θs : Fin (k + 1) → Fin m) (i : Fin (k + 1)) :
    J.evolveState 0 θs i = 0 := by
  rcases i with ⟨t, ht⟩
  induction t with
  | zero => exact J.evolveState_zero 0 θs
  | succ t ih =>
    have ht' : t < k := Nat.lt_of_succ_lt_succ ht
    have hsucc : (⟨t + 1, ht⟩ : Fin (k + 1)) = (⟨t, ht'⟩ : Fin k).succ := rfl
    rw [hsucc, J.evolveState_succ]
    have hcast : (⟨t, ht'⟩ : Fin k).castSucc = ⟨t, Nat.lt_of_succ_lt ht⟩ := rfl
    rw [hcast, ih (Nat.lt_of_succ_lt ht), Matrix.mulVec_zero]

/-- Starting from `(0, θ)`, the first moment vanishes identically at all times `k`. -/
@[simp]
theorem firstMoment_zero_vec (θ : Fin m) (k : ℕ) : J.firstMoment (0, θ) k = 0 := by
  rw [J.firstMoment_eq_sum_modes]
  refine Finset.sum_eq_zero fun θs _ ↦ ?_
  rw [J.evolveState_zero_vec, smul_zero]

/-- Starting from `(0, θ)`, the second moment vanishes identically at all times `k`. -/
@[simp]
theorem secondMoment_zero_vec (θ : Fin m) (k : ℕ) : J.secondMoment (0, θ) k = 0 := by
  rw [J.secondMoment_eq_sum_modes]
  refine Finset.sum_eq_zero fun θs _ ↦ ?_
  rw [J.evolveState_zero_vec]
  ext r c
  simp

/-- For any MJLS with at least one mode, the limit `μ` in mean stability must be `0` (`main.tex`
line 458). -/
theorem isMeanStable_limit_eq_zero [Nonempty (Fin m)] {μ : Fin n → ℝ}
    (h : ∀ s : MJLSState m n, Tendsto (fun k ↦ J.firstMoment s k) atTop (𝓝 μ)) :
    μ = 0 := by
  obtain ⟨θ₀⟩ := ‹Nonempty (Fin m)›
  have h0 : Tendsto (fun k ↦ J.firstMoment (0, θ₀) k) atTop (𝓝 0) := by
    simp only [J.firstMoment_zero_vec]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (h (0, θ₀)) h0

/-- For any MJLS with at least one mode, the limit `v` in mean-square stability must be `0`
(`main.tex` line 458). -/
theorem isMeanSquareStable_limit_eq_zero [Nonempty (Fin m)] {v : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ s : MJLSState m n, Tendsto (fun k ↦ J.secondMoment s k) atTop (𝓝 v)) :
    v = 0 := by
  obtain ⟨θ₀⟩ := ‹Nonempty (Fin m)›
  have h0 : Tendsto (fun k ↦ J.secondMoment (0, θ₀) k) atTop (𝓝 0) := by
    simp only [J.secondMoment_zero_vec]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (h (0, θ₀)) h0

/-- Mean stability implies convergence to `0` from every initial state. -/
theorem IsMeanStable.tendsto_zero {J : MJLS m n} (h : J.IsMeanStable) (s : MJLSState m n) :
    Tendsto (fun k ↦ J.firstMoment s k) atTop (𝓝 0) := by
  have : Nonempty (Fin m) := ⟨s.2⟩
  rcases h with ⟨μ, hμ⟩
  have h0 := J.isMeanStable_limit_eq_zero hμ
  simpa [h0] using hμ s

/-- Mean-square stability implies convergence to `0` from every initial state. -/
theorem IsMeanSquareStable.tendsto_zero {J : MJLS m n} (h : J.IsMeanSquareStable)
    (s : MJLSState m n) :
    Tendsto (fun k ↦ J.secondMoment s k) atTop (𝓝 0) := by
  have : Nonempty (Fin m) := ⟨s.2⟩
  rcases h with ⟨v, hv⟩
  have h0 := J.isMeanSquareStable_limit_eq_zero hv
  simpa [h0] using hv s

/-- The probabilities of all length-`k` mode paths starting at `θ` sum to `1`. -/
theorem sum_modeProb_eq_one (θ : Fin m) (k : ℕ) :
    ∑ θs : Fin (k + 1) → Fin m with θs 0 = θ, J.modeProb θs = 1 := by
  classical
  induction k with
  | zero =>
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ θ)]
    · exact J.modeProb_zero _
    · intro θs hθs hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
      exfalso
      apply hne
      funext i
      rw [Fin.eq_zero i]
      exact hθs
    · intro h; exact absurd (by simp) h
  | succ k ih =>
    have hbij :
        ∑ θs : Fin (k + 2) → Fin m with θs 0 = θ, J.modeProb θs =
        ∑ p ∈ (Finset.univ.filter fun θs : Fin (k + 1) → Fin m ↦ θs 0 = θ) ×ˢ
            (Finset.univ : Finset (Fin m)),
          J.modeProb (Fin.snoc (α := fun _ ↦ Fin m) p.1 p.2) := by
      refine (Finset.sum_bij (fun p _ ↦ Fin.snoc (α := fun _ ↦ Fin m) p.1 p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc (α := fun _ ↦ Fin m)]
        exact hp.1
      · intro p₁ _ p₂ _ heq
        refine Prod.ext ?_ ?_
        · funext i
          have hi := congrFun heq i.castSucc
          simpa [Fin.snoc_castSucc] using hi
        · have hl := congrFun heq (Fin.last (k + 1))
          simpa [Fin.snoc_last] using hl
      · intro θs hθs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
        refine ⟨(Fin.init θs, θs (Fin.last (k + 1))), ?_, Fin.snoc_init_self θs⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.init]
        exact ⟨hθs, trivial⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hstep : ∀ θs : Fin (k + 1) → Fin m,
        ∑ θ' : Fin m, J.modeProb (Fin.snoc (α := fun _ ↦ Fin m) θs θ') = J.modeProb θs := by
      intro θs
      simp_rw [J.modeProb_snoc, ← Finset.mul_sum, J.sum_transition_row, mul_one]
    simp_rw [hstep]
    exact ih

/-- Jensen / Cauchy–Schwarz inequality linking first and second moments:
`(E_{(x, θ)}[x(k)]_r)^2 ≤ V_{(x, θ)}[x(k)]_{r, r}`. -/
theorem firstMoment_sq_le_secondMoment_diag (s : MJLSState m n) (k : ℕ) (r : Fin n) :
    (J.firstMoment s k r) ^ 2 ≤ J.secondMoment s k r r := by
  classical
  let S : Finset (Fin (k + 1) → Fin m) := Finset.univ.filter fun θs ↦ θs 0 = s.2
  have hfirst : J.firstMoment s k r =
      ∑ θs ∈ S, Real.sqrt (J.modeProb θs) *
        (Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r) := by
    rw [J.firstMoment_eq_sum_modes, Finset.sum_apply]
    refine Finset.sum_congr rfl fun θs _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (J.modeProb_nonneg θs)]
  have hsecond : J.secondMoment s k r r =
      ∑ θs ∈ S, (Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r) ^ 2 := by
    rw [J.secondMoment_eq_sum_modes, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun θs _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (J.modeProb_nonneg θs), sq]
  have hprob : ∑ θs ∈ S, (Real.sqrt (J.modeProb θs)) ^ 2 = 1 := by
    have hterm : ∀ θs ∈ S, (Real.sqrt (J.modeProb θs)) ^ 2 = J.modeProb θs := fun θs _ ↦
      Real.sq_sqrt (J.modeProb_nonneg θs)
    rw [Finset.sum_congr rfl hterm]
    exact J.sum_modeProb_eq_one s.2 k
  rw [hfirst, hsecond]
  calc (∑ θs ∈ S, Real.sqrt (J.modeProb θs) *
          (Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r)) ^ 2
      ≤ (∑ θs ∈ S, (Real.sqrt (J.modeProb θs)) ^ 2) *
          ∑ θs ∈ S, (Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq S _ _
    _ = ∑ θs ∈ S, (Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r) ^ 2 := by
        rw [hprob, one_mul]

/-- Mean-square stability implies mean stability (`main.tex` line 456). -/
theorem IsMeanSquareStable.isMeanStable (h : J.IsMeanSquareStable) : J.IsMeanStable := by
  refine ⟨0, fun s ↦ ?_⟩
  rw [tendsto_pi_nhds]
  intro r
  have hdiag : Tendsto (fun k ↦ J.secondMoment s k r r) atTop (𝓝 0) :=
    tendsto_matrix_iff.mp (h.tendsto_zero s) r r
  have hsq : Tendsto (fun k ↦ (J.firstMoment s k r) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ J.firstMoment_sq_le_secondMoment_diag s k r) hdiag
  have habs : Tendsto (fun k ↦ |J.firstMoment s k r|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs _
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- Path product matrix `A_{θ_{k-1}} ⋯ A_{θ_0}` associated with a length-`k` mode sequence `θs`. -/
def pathMatrix {k : ℕ} (θs : Fin (k + 1) → Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  match k with
  | 0 => 1
  | k' + 1 => J.stateMatrix (θs (Fin.last k').castSucc) * pathMatrix (Fin.init θs)

private theorem pathMatrix_snoc {k : ℕ} (θs : Fin (k + 1) → Fin m) (θ' : Fin m) :
    J.pathMatrix (Fin.snoc (α := fun _ ↦ Fin m) θs θ') =
      J.stateMatrix (θs (Fin.last k)) * J.pathMatrix θs := by
  conv_lhs => unfold pathMatrix
  rw [Fin.snoc_castSucc (α := fun _ ↦ Fin m), Fin.init_snoc]

/-- Applying `pathMatrix θs` to initial state `x` produces the terminal state `x_k`. -/
theorem evolveState_last_eq_pathMatrix_mulVec (x : Fin n → ℝ) {k : ℕ}
    (θs : Fin (k + 1) → Fin m) :
    J.evolveState x θs (Fin.last k) = J.pathMatrix θs *ᵥ x := by
  induction k with
  | zero =>
    unfold pathMatrix
    simp
  | succ k ih =>
    have hsnoc : θs = Fin.snoc (α := fun _ ↦ Fin m) (Fin.init θs) (θs (Fin.last (k + 1))) :=
      (Fin.snoc_init_self θs).symm
    conv_lhs => rw [hsnoc]
    have hstep := J.evolveState_succ x (Fin.snoc (α := fun _ ↦ Fin m) (Fin.init θs)
      (θs (Fin.last (k + 1)))) (Fin.last k)
    have hsucc : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
    rw [hsucc] at hstep
    rw [hstep, Fin.snoc_castSucc (α := fun _ ↦ Fin m), J.evolveState_snoc, ih (Fin.init θs),
      Matrix.mulVec_mulVec]
    conv_rhs => rw [hsnoc, J.pathMatrix_snoc]

/-- Path-sum formula for every entry of `T_J ^ k`. -/
theorem secondMomentOp_pow_apply (k : ℕ) (j i : Fin m) (r c : Fin n × Fin n) :
    (J.secondMomentOp ^ k) (j, r) (i, c) =
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = i ∧ θs (Fin.last k) = j,
        J.modeProb θs * (J.pathMatrix θs r.1 c.1 * J.pathMatrix θs r.2 c.2) := by
  classical
  induction k generalizing j r with
  | zero =>
    rw [pow_zero]
    by_cases hji : j = i
    · subst hji
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ j)]
      · rw [J.modeProb_zero]
        unfold pathMatrix
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : r.1 ≠ c.1 ∨ r.2 ≠ c.2 := by
            by_contra hall; push Not at hall; exact hrc (Prod.ext hall.1 hall.2)
          rcases hne with h1 | h2
          · simp [Matrix.one_apply, h1, hrc]
          · simp [Matrix.one_apply, h2, hrc]
      · intro θs hθs hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
        exfalso; apply hne; funext t; rw [Fin.eq_zero t]; exact hθs.1
      · intro h; exact absurd (by simp) h
    · have hne : (j, r) ≠ (i, c) := fun h ↦ hji (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hne]
      symm
      refine Finset.sum_eq_zero fun θs hθs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
      exact absurd (hθs.2.symm.trans hθs.1) hji
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    have hbij :
        ∑ θs : Fin (k + 2) → Fin m with θs 0 = i ∧ θs (Fin.last (k + 1)) = j,
          J.modeProb θs * (J.pathMatrix θs r.1 c.1 * J.pathMatrix θs r.2 c.2) =
        ∑ θs : Fin (k + 1) → Fin m with θs 0 = i,
          J.modeProb (Fin.snoc (α := fun _ ↦ Fin m) θs j) *
            (J.pathMatrix (Fin.snoc (α := fun _ ↦ Fin m) θs j) r.1 c.1 *
              J.pathMatrix (Fin.snoc (α := fun _ ↦ Fin m) θs j) r.2 c.2) := by
      refine (Finset.sum_bij (fun θs _ ↦ Fin.snoc (α := fun _ ↦ Fin m) θs j) ?_ ?_ ?_ ?_).symm
      · intro θs hθs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs ⊢
        refine ⟨?_, Fin.snoc_last (α := fun _ ↦ Fin m) _ _⟩
        have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc (α := fun _ ↦ Fin m)]
        exact hθs
      · intro θ₁ _ θ₂ _ heq
        funext t
        have ht := congrFun heq t.castSucc
        simpa [Fin.snoc_castSucc] using ht
      · intro θs hθs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
        refine ⟨Fin.init θs, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.init]
          exact hθs.1
        · rw [← hθs.2]; exact Fin.snoc_init_self θs
      · intro _ _; rfl
    rw [hbij]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun θs : Fin (k + 1) → Fin m ↦ θs (Fin.last k))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun mid _ ↦ ?_
    simp_rw [J.secondMomentOp_apply, ih mid]
    have hrhs :
        ∑ θs ∈ (Finset.univ.filter fun θs : Fin (k + 1) → Fin m ↦ θs 0 = i).filter
            (fun θs ↦ θs (Fin.last k) = mid),
          J.modeProb (Fin.snoc (α := fun _ ↦ Fin m) θs j) *
            (J.pathMatrix (Fin.snoc (α := fun _ ↦ Fin m) θs j) r.1 c.1 *
              J.pathMatrix (Fin.snoc (α := fun _ ↦ Fin m) θs j) r.2 c.2) =
        ∑ θs : Fin (k + 1) → Fin m with θs 0 = i ∧ θs (Fin.last k) = mid,
          ∑ a : Fin n × Fin n,
            J.transition mid j * (J.stateMatrix mid r.1 a.1 * J.stateMatrix mid r.2 a.2) *
              (J.modeProb θs * (J.pathMatrix θs a.1 c.1 * J.pathMatrix θs a.2 c.2)) := by
      refine Finset.sum_congr (by ext θs; simp) fun θs hθs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
      rw [J.modeProb_snoc, J.pathMatrix_snoc, hθs.2, Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      ring
    rw [hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]

/-- Entrywise bound on `T_J ^ k` by diagonal entries of the uncentred second moments started from
standard basis vectors `e_{c₁}, e_{c₂}` in mode `i`. -/
theorem abs_secondMomentOp_pow_le (k : ℕ) (j i : Fin m) (r c : Fin n × Fin n) :
    |(J.secondMomentOp ^ k) (j, r) (i, c)| ≤
      J.secondMoment (Pi.single c.1 1, i) k r.1 r.1 +
        J.secondMoment (Pi.single c.2 1, i) k r.2 r.2 := by
  classical
  rw [J.secondMomentOp_pow_apply]
  have hdiag : ∀ (a u : Fin n),
      J.secondMoment (Pi.single a 1, i) k u u =
        ∑ θs : Fin (k + 1) → Fin m with θs 0 = i,
          J.modeProb θs * (J.pathMatrix θs u a) ^ 2 := by
    intro a u
    rw [J.secondMoment_eq_sum_modes, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun θs _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      J.evolveState_last_eq_pathMatrix_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, sq]
  rw [hdiag c.1 r.1, hdiag c.2 r.2, ← Finset.sum_add_distrib]
  calc |∑ θs : Fin (k + 1) → Fin m with θs 0 = i ∧ θs (Fin.last k) = j,
          J.modeProb θs * (J.pathMatrix θs r.1 c.1 * J.pathMatrix θs r.2 c.2)|
      ≤ ∑ θs : Fin (k + 1) → Fin m with θs 0 = i ∧ θs (Fin.last k) = j,
          |J.modeProb θs * (J.pathMatrix θs r.1 c.1 * J.pathMatrix θs r.2 c.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ θs : Fin (k + 1) → Fin m with θs 0 = i ∧ θs (Fin.last k) = j,
          (J.modeProb θs * (J.pathMatrix θs r.1 c.1) ^ 2 +
            J.modeProb θs * (J.pathMatrix θs r.2 c.2) ^ 2) := by
        refine Finset.sum_le_sum fun θs _ ↦ ?_
        have hp := J.modeProb_nonneg θs
        rw [abs_mul, abs_of_nonneg hp, abs_mul]
        have hab : |J.pathMatrix θs r.1 c.1| * |J.pathMatrix θs r.2 c.2| ≤
            (J.pathMatrix θs r.1 c.1) ^ 2 + (J.pathMatrix θs r.2 c.2) ^ 2 := by
          have hsq : 0 ≤ (|J.pathMatrix θs r.1 c.1| - |J.pathMatrix θs r.2 c.2|) ^ 2 := sq_nonneg _
          have ha2 : |J.pathMatrix θs r.1 c.1| ^ 2 = (J.pathMatrix θs r.1 c.1) ^ 2 := sq_abs _
          have hb2 : |J.pathMatrix θs r.2 c.2| ^ 2 = (J.pathMatrix θs r.2 c.2) ^ 2 := sq_abs _
          nlinarith [sq_nonneg (J.pathMatrix θs r.1 c.1), sq_nonneg (J.pathMatrix θs r.2 c.2)]
        nlinarith
    _ ≤ ∑ θs : Fin (k + 1) → Fin m with θs 0 = i,
          (J.modeProb θs * (J.pathMatrix θs r.1 c.1) ^ 2 +
            J.modeProb θs * (J.pathMatrix θs r.2 c.2) ^ 2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro θs hθs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs ⊢
          exact hθs.1
        · intro θs _ _
          have hp := J.modeProb_nonneg θs
          positivity

/-- **Theorem 1 (`thm:ms-and-mss-spectral-radius`, MSS part)**:
an MJLS `J` is mean-square stable if and only if `ρ(T_J) < 1`. -/
theorem isMeanSquareStable_iff_realSpectralRadius_lt_one :
    J.IsMeanSquareStable ↔ realSpectralRadius J.secondMomentOp < 1 := by
  rw [← tendsto_pow_zero_iff_realSpectralRadius_lt_one]
  constructor
  · intro hmss
    rw [tendsto_matrix_iff]
    rintro ⟨j, r⟩ ⟨i, c⟩
    have h1 : Tendsto (fun k ↦ J.secondMoment (Pi.single c.1 1, i) k r.1 r.1) atTop (𝓝 0) :=
      tendsto_matrix_iff.mp (hmss.tendsto_zero (Pi.single c.1 1, i)) r.1 r.1
    have h2 : Tendsto (fun k ↦ J.secondMoment (Pi.single c.2 1, i) k r.2 r.2) atTop (𝓝 0) :=
      tendsto_matrix_iff.mp (hmss.tendsto_zero (Pi.single c.2 1, i)) r.2 r.2
    have hsum : Tendsto (fun k ↦ J.secondMoment (Pi.single c.1 1, i) k r.1 r.1 +
        J.secondMoment (Pi.single c.2 1, i) k r.2 r.2) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum)
    rw [Real.norm_eq_abs]
    exact J.abs_secondMomentOp_pow_le k j i r c
  · intro hpow
    refine ⟨0, fun s ↦ ?_⟩
    rw [tendsto_matrix_iff]
    intro r₁ r₂
    have hEntry : ∀ j : Fin m,
        Tendsto (fun k ↦ ((J.secondMomentOp ^ k) *ᵥ
          modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1))) (j, (r₁, r₂)))
          atTop (𝓝 0) := by
      intro j
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finset_sum_zero Finset.univ fun p _ ↦ ?_
      simpa using (tendsto_matrix_iff.mp hpow (j, (r₁, r₂)) p).mul_const
        (modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1)) p)
    have hsum := tendsto_finset_sum_zero Finset.univ fun j _ ↦ hEntry j
    refine hsum.congr fun k ↦ ?_
    have hEq := congrFun (J.matVec_secondMoment_eq_blockSum_secondMomentOp_pow s k) (r₁, r₂)
    rw [matVec_apply, blockSum_apply] at hEq
    exact hEq.symm

/-- **Theorem 1 (`thm:ms-and-mss-spectral-radius`, MS sufficient condition)**:
if `ρ(B_J) < 1`, then `J` is mean stable. -/
theorem isMeanStable_of_realSpectralRadius_lt_one (hρ : realSpectralRadius J.meanOp < 1) :
    J.IsMeanStable := by
  have hpow := (tendsto_pow_zero_iff_realSpectralRadius_lt_one J.meanOp).mpr hρ
  refine ⟨0, fun s ↦ ?_⟩
  rw [tendsto_pi_nhds]
  intro r
  have hEntry : ∀ j : Fin m,
      Tendsto (fun k ↦ ((J.meanOp ^ k) *ᵥ modeKronVec s.2 s.1) (j, r)) atTop (𝓝 0) := by
    intro j
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finset_sum_zero Finset.univ fun p _ ↦ ?_
    simpa using (tendsto_matrix_iff.mp hpow (j, r) p).mul_const (modeKronVec s.2 s.1 p)
  have hsum := tendsto_finset_sum_zero Finset.univ fun j _ ↦ hEntry j
  refine hsum.congr fun k ↦ ?_
  have hEq := congrFun (J.firstMoment_eq_blockSum_meanOp_pow s k) r
  rw [blockSum_apply] at hEq
  exact hEq.symm

/-- **Sharp characterization of `ρ(B_J) < 1`** (repair of the MS part of
`thm:ms-and-mss-spectral-radius`): an MJLS `J` is conditionally mean stable if and only if
`ρ(B_J) < 1`. -/
theorem isCondMeanStable_iff_realSpectralRadius_lt_one :
    J.IsCondMeanStable ↔ realSpectralRadius J.meanOp < 1 := by
  rw [← tendsto_pow_zero_iff_realSpectralRadius_lt_one]
  constructor
  · intro hcms
    rw [tendsto_matrix_iff]
    rintro ⟨j, r⟩ ⟨i, c⟩
    have h1 := tendsto_pi_nhds.mp (hcms (Pi.single c 1, i) j) r
    refine h1.congr fun k ↦ ?_
    rw [← J.meanOp_pow_mulVec_modeKronVec (Pi.single c 1, i) k j r]
    have hmk : modeKronVec i (Pi.single c (1 : ℝ)) = Pi.single (i, c) (1 : ℝ) := by
      ext ⟨i', c'⟩
      rw [modeKronVec_apply]
      by_cases hi : i' = i
      · subst hi
        by_cases hc : c' = c
        · subst hc; simp
        · simp [hc]
      · have hne : (i', c') ≠ (i, c) := fun h ↦ hi (congrArg Prod.fst h)
        simp [hi, hne]
    rw [hmk, Matrix.mulVec_single_one, Matrix.col_apply]
  · intro hpow s j
    rw [tendsto_pi_nhds]
    intro r
    have hEntry : Tendsto (fun k ↦ ((J.meanOp ^ k) *ᵥ modeKronVec s.2 s.1) (j, r))
        atTop (𝓝 0) := by
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finset_sum_zero Finset.univ fun p _ ↦ ?_
      simpa using (tendsto_matrix_iff.mp hpow (j, r) p).mul_const (modeKronVec s.2 s.1 p)
    exact hEntry.congr fun k ↦ J.meanOp_pow_mulVec_modeKronVec s k j r

end MJLS

end Papers.arxiv_2606_24880
