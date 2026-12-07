module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari,
   "Multi-Dimensional Unlimited Sampling and Robust Reconstruction", arXiv:2209.06426 (v1),
   https://arxiv.org/abs/2209.06426. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06426.Defs
public import PaperLib.Analysis.Fourier.PaleyWienerBernstein
public import PaperLib.Analysis.Fourier.PaleyWienerEntire

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Unlimited Sampling, Alias-Free Lattice Geometry, and Bandlimited Slices

1D Unlimited Sampling (`\label{th:USF}`, `\label{eq:gamma_bound_hyst}`), alias-free lattice spectra
(`\label{eq:lattice_rec}`), and coordinate-slice Paley–Wiener, Bernstein, Lipschitz, and Nyquist
uniqueness theorems (`\label{prop:pw_for_slices}`, `\label{eq:Bernstein_multiD}`,
`\label{eq:Lipschitz_bound}` in `arXiv:2209.06426v1`: `1script.tex`, `Proofs/BdlSlices.tex`,
`Proofs/FoldSep.tex`).
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06426

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Unlimited Sampling Theorem and Constructive Iterated-Difference Step -/

section UnlimitedSampling

private theorem seqInner_fwdDiffKernel_eq_range_sum (γ : ℤ → ℝ) (N : ℕ) (m : ℤ) :
    seqInner γ (fun k : ℤ ↦ fwdDiffKernel N (k - m)) =
      ∑ j ∈ Finset.range (N + 1), γ (m + (j : ℤ)) * fwdDiffKernel N (j : ℤ) := by
  rw [seqInner_eq_sum_of_support_subset _ _ ((Finset.range (N + 1)).image fun j : ℕ ↦ m + (j : ℤ))
    fun k hk ↦ ?_, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · by_cases h0 : k - m < 0
    · exact fwdDiffKernel_eq_zero_of_lt_zero h0
    · exact fwdDiffKernel_eq_zero_of_gt (lt_of_not_ge fun hle ↦ hk (Finset.mem_image.mpr
        ⟨(k - m).toNat, Finset.mem_range.mpr (by omega), by omega⟩))

/-- Discrete-to-continuous bridge identifying sequence pairing against shifted `fwdDiffKernel N`
with the `N`-th iterated forward difference `(fwdDiff T)^[N]`. -/
theorem seqInner_fwdDiffKernel_eq_fwdDiff_iter (g : ℝ → ℝ) (T : ℝ) (N : ℕ) (m : ℤ) :
    seqInner (fun k : ℤ ↦ g ((k : ℝ) * T)) (fun k : ℤ ↦ fwdDiffKernel N (k - m)) =
      ((fwdDiff T)^[N] g) ((m : ℝ) * T) := by
  rw [seqInner_fwdDiffKernel_eq_range_sum, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [fwdDiffKernel_of_le (Finset.mem_range_succ_iff.mp hj), nsmul_eq_mul, zsmul_eq_mul,
    show (m : ℝ) * T + (j : ℝ) * T = (((m + (j : ℤ) : ℤ) : ℝ)) * T by push_cast; ring]
  push_cast; ring

/-- The `ℓ¹` norm of `fwdDiffKernel N` equals `2 ^ N`. -/
theorem sum_abs_fwdDiffKernel (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), |fwdDiffKernel N (j : ℤ)| = (2 : ℝ) ^ N := by
  have h : ∀ j ∈ Finset.range (N + 1), |fwdDiffKernel N (j : ℤ)| = (N.choose j : ℝ) := fun j hj ↦ by
    rw [fwdDiffKernel_of_le (Finset.mem_range_succ_iff.mp hj), abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one, one_pow, mul_one]
  rw [Finset.sum_congr rfl h, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private theorem pow_mul_le_pow_mul_exp {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    a ^ N ≤ (a * Real.exp 1) ^ N :=
  pow_le_pow_left₀ ha (le_mul_of_one_le_right ha (Real.one_le_exp zero_le_one)) N

private theorem exists_int_seqInner_fwdDiffKernel {u v : ℤ → ℝ} {c : ℝ}
    (huv : ∀ k : ℤ, ∃ q : ℤ, u k - v k = (q : ℝ) * c) (N : ℕ) (m : ℤ) :
    ∃ Q : ℤ, seqInner u (fun k ↦ fwdDiffKernel N (k - m)) =
      seqInner v (fun k ↦ fwdDiffKernel N (k - m)) + Q • c := by
  choose q hq using huv
  refine ⟨∑ j ∈ Finset.range (N + 1),
    q (m + (j : ℤ)) * ((N.choose j : ℤ) * (-1 : ℤ) ^ (N - j)), ?_⟩
  rw [seqInner_fwdDiffKernel_eq_range_sum, seqInner_fwdDiffKernel_eq_range_sum, zsmul_eq_mul,
    Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [fwdDiffKernel_of_le (Finset.mem_range_succ_iff.mp hj)]; push_cast
  linarith [congrArg (· * ((N.choose j : ℝ) * (-1 : ℝ) ^ (N - j))) (hq (m + (j : ℤ)))]

/-- **Bounded-noise USF recovery (`\label{eq:gamma_bound_hyst}`)**: when
`(T * Ω * e)^N ‖g‖_∞ + 2^N ‖η‖_∞ < λ`, applying `idealModulo lam` to the `N`-th finite difference
of `y[k] = M_λ(g(k T)) + η[k]` recovers that of `γ̃[k] = g(k T) + η[k]`. -/
theorem idealModulo_fwdDiff_noisy_samples_eq {Ω lam T : ℝ} {N : ℕ} (hlam : 0 < lam) (hΩ : 0 ≤ Ω)
    (hT : 0 < T) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) {η : ℤ → ℝ}
    (hη_bdd : BddAbove (Set.range fun k : ℤ ↦ |η k|))
    (hbound : (T * Ω * Real.exp 1) ^ N * supNorm g + (2 : ℝ) ^ N * supNorm η < lam) (m : ℤ) :
    idealModulo lam (seqInner (fun k : ℤ ↦ idealModulo lam (g ((k : ℝ) * T)) + η k)
      (fun k : ℤ ↦ fwdDiffKernel N (k - m))) =
      seqInner (fun k : ℤ ↦ g ((k : ℝ) * T) + η k) (fun k : ℤ ↦ fwdDiffKernel N (k - m)) := by
  obtain ⟨Q, hQ⟩ := exists_int_seqInner_fwdDiffKernel
    (u := fun k : ℤ ↦ idealModulo lam (g ((k : ℝ) * T)) + η k)
    (v := fun k : ℤ ↦ g ((k : ℝ) * T) + η k) (c := 2 * lam)
    (fun k ↦ ⟨-⌊g ((k : ℝ) * T) / (2 * lam) + 1 / 2⌋, by
      push_cast; linarith [sub_idealModulo_eq hlam.ne' (g ((k : ℝ) * T))]⟩) N m
  rw [hQ, idealModulo_add_two_mul_lam_zsmul hlam]
  have hsplit : seqInner (fun k : ℤ ↦ g ((k : ℝ) * T) + η k) (fun k ↦ fwdDiffKernel N (k - m)) =
      seqInner (fun k : ℤ ↦ g ((k : ℝ) * T)) (fun k ↦ fwdDiffKernel N (k - m)) +
        seqInner η (fun k ↦ fwdDiffKernel N (k - m)) := by
    simp only [seqInner_fwdDiffKernel_eq_range_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg_bdd : BddAbove (Set.range fun t : ℝ ↦ |g t|) := ⟨Real.sqrt (Ω / Real.pi) *
    ‖hg.memLp_two.toLp g‖, by rintro _ ⟨t, rfl⟩; exact hg.abs_le_sqrt_mul_lpNorm hΩ hg_cont t⟩
  have hg_le : |seqInner (fun k : ℤ ↦ g ((k : ℝ) * T)) (fun k ↦ fwdDiffKernel N (k - m))| ≤
      (T * Ω * Real.exp 1) ^ N * supNorm g := by
    rw [seqInner_fwdDiffKernel_eq_fwdDiff_iter]
    have h1 := hg.abs_fwdDiff_iter_le hΩ (supNorm_nonneg g) hg_cont (abs_le_supNorm hg_bdd) T N
      ((m : ℝ) * T)
    rw [abs_of_pos hT] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_mul_le_pow_mul_exp (mul_nonneg hT.le hΩ) N)
      (supNorm_nonneg g))
  have hη_le : |seqInner η (fun k ↦ fwdDiffKernel N (k - m))| ≤ (2 : ℝ) ^ N * supNorm η := by
    rw [seqInner_fwdDiffKernel_eq_range_sum, ← sum_abs_fwdDiffKernel, mul_comm, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le_supNorm hη_bdd _) (abs_nonneg _))
  have hlt : |seqInner (fun k : ℤ ↦ g ((k : ℝ) * T) + η k) (fun k ↦ fwdDiffKernel N (k - m))| <
      lam := by
    rw [hsplit]; exact (abs_add_le _ _).trans_lt ((add_le_add hg_le hη_le).trans_lt hbound)
  exact idealModulo_eq_self (abs_lt.mp hlt).1.le (abs_lt.mp hlt).2

/-- Recovery of the `N`-th finite difference of `ε[k] = g(k T) - M_λ(g(k T))` under
`\label{eq:gamma_bound_hyst}`. -/
theorem fwdDiff_idealModuloResidual_eq {Ω lam T : ℝ} {N : ℕ} (hlam : 0 < lam) (hΩ : 0 ≤ Ω)
    (hT : 0 < T) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) {η : ℤ → ℝ}
    (hη_bdd : BddAbove (Set.range fun k : ℤ ↦ |η k|))
    (hbound : (T * Ω * Real.exp 1) ^ N * supNorm g + (2 : ℝ) ^ N * supNorm η < lam) (m : ℤ) :
    seqInner (fun k : ℤ ↦ g ((k : ℝ) * T) - idealModulo lam (g ((k : ℝ) * T)))
      (fun k : ℤ ↦ fwdDiffKernel N (k - m)) =
      idealModulo lam (seqInner (fun k : ℤ ↦ idealModulo lam (g ((k : ℝ) * T)) + η k)
        (fun k : ℤ ↦ fwdDiffKernel N (k - m))) -
      seqInner (fun k : ℤ ↦ idealModulo lam (g ((k : ℝ) * T)) + η k)
        (fun k : ℤ ↦ fwdDiffKernel N (k - m)) := by
  rw [idealModulo_fwdDiff_noisy_samples_eq hlam hΩ hT hg_cont hg hη_bdd hbound m]
  simp only [seqInner_fwdDiffKernel_eq_range_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem eq_zero_of_isRealBandLimited_of_samples_eq_zero {Ω T : ℝ} (hΩ : 0 < Ω)
    (hT_pos : 0 < T) (hT : T ≤ Real.pi / Ω) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg : IsRealBandLimited Ω g) (hsamp : ∀ k : ℤ, g ((k : ℝ) * T) = 0) : g = 0 := by
  set σ : ℝ := Real.pi / T
  have hΩ_le : Ω ≤ σ := (le_div_iff₀ hT_pos).mpr <| by
    have := mul_le_mul_of_nonneg_right hT hΩ.le; rwa [div_mul_cancel₀ _ hΩ.ne', mul_comm] at this
  ext x; change g x = 0
  have hsum := hasSum_nyquist_sampling_of_isBandLimited (div_pos Real.pi_pos hT_pos)
    (by fun_prop : Continuous fun t : ℝ ↦ (g t : ℂ)) (hg.mono hΩ_le).toIsBandLimited x
  have hzero : (fun n : ℤ ↦
      (g ((n : ℝ) * Real.pi / σ) : ℂ) * (Real.sinc (σ * x - (n : ℝ) * Real.pi) : ℂ)) = 0 := by
    ext n; have hpt : (n : ℝ) * Real.pi / σ = (n : ℝ) * T := by
      dsimp only [σ]; field_simp [Real.pi_ne_zero, hT_pos.ne']
    simp [hpt, hsamp n]
  rw [hzero] at hsum; exact_mod_cast hsum.unique hasSum_zero

private theorem const_int_of_step_eq {u : ℤ → ℝ} (hstep : ∀ k : ℤ, u (k + 1) - u k = 0) (k : ℤ) :
    u k = u 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ m ih => linarith [hstep m]
  | pred m ih => have h := hstep (-(m : ℤ) - 1); rw [sub_add_cancel] at h; linarith

/-- **Unlimited Sampling Theorem (`\label{th:USF}`)**: any continuous `Ω`-bandlimited function
`f : ℝ → ℝ` (`0 < Ω`) is uniquely determined on `ℝ` by its centered ideal-modulo samples at period
`0 < T ≤ 1 / (2 * Ω * e)`. -/
theorem usf_eq_of_idealModulo_samples_eq {Ω lam T : ℝ} (hΩ : 0 < Ω) (hlam : 0 < lam)
    (hT_pos : 0 < T) (hT : T ≤ 1 / (2 * Ω * Real.exp 1)) {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₁ : IsRealBandLimited Ω f₁) (hf₂_cont : Continuous f₂)
    (hf₂ : IsRealBandLimited Ω f₂)
    (hsamp : ∀ k : ℤ, idealModulo lam (f₁ ((k : ℝ) * T)) = idealModulo lam (f₂ ((k : ℝ) * T))) :
    f₁ = f₂ := by
  set g : ℝ → ℝ := f₁ - f₂
  have hg_cont : Continuous g := hf₁_cont.sub hf₂_cont
  have hg : IsRealBandLimited Ω g := hf₁.sub hf₂
  let M : ℝ := Real.sqrt (Ω / Real.pi) * ‖hg.memLp_two.toLp g‖
  have hle_half : T * Ω ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * Ω * Real.exp 1)).mp hT
    nlinarith [Real.one_le_exp zero_le_one, mul_pos hT_pos hΩ]
  have hpow : Tendsto (fun N : ℕ ↦ (T * Ω) ^ N * (M + 1)) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).mul_const (M + 1)
  obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds (by positivity : 0 < 2 * lam))).exists
  have hN_zero : ∀ k : ℤ, ((fwdDiff T)^[N] g) ((k : ℝ) * T) = 0 := fun k ↦ by
    obtain ⟨m, hm⟩ := exists_int_seqInner_fwdDiffKernel (u := fun i : ℤ ↦ g ((i : ℝ) * T))
      (v := 0) (c := 2 * lam) (fun i ↦ ⟨⌊f₁ ((i : ℝ) * T) / (2 * lam) + 1 / 2⌋ -
        ⌊f₂ ((i : ℝ) * T) / (2 * lam) + 1 / 2⌋, by
        dsimp only [g, Pi.sub_apply, Pi.zero_apply]; push_cast
        linarith [sub_idealModulo_eq hlam.ne' (f₁ ((i : ℝ) * T)),
          sub_idealModulo_eq hlam.ne' (f₂ ((i : ℝ) * T)), hsamp i]⟩) N k
    rw [seqInner_fwdDiffKernel_eq_fwdDiff_iter, seqInner_fwdDiffKernel_eq_range_sum] at hm
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, zsmul_eq_mul] at hm
    have h1 := hg.abs_fwdDiff_iter_le hΩ.le (by positivity) hg_cont
      (hg.abs_le_sqrt_mul_lpNorm hΩ.le hg_cont) T N ((k : ℝ) * T)
    rw [abs_of_pos hT_pos] at h1
    have habs : |((fwdDiff T)^[N] g) ((k : ℝ) * T)| < 2 * lam :=
      (h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))).trans_lt hN
    rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)] at habs
    have hm_bds := abs_lt.mp (by exact_mod_cast (by nlinarith : |(m : ℝ)| < 1) : |m| < 1)
    simp [hm, show m = 0 by omega]
  have hdiff_atTop : ∀ n : ℕ,
      Tendsto (fun k : ℕ ↦ ((fwdDiff T)^[n] g) ((k : ℝ) * T)) atTop (nhds 0) := by
    intro n; induction n with
    | zero =>
      exact ((hg.tendsto_cocompact_of_continuous hg_cont).mono_left
        (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right)).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hT_pos)
    | succ n ih =>
      simpa [Function.iterate_succ_apply', fwdDiff, add_mul, one_mul] using
        ((tendsto_add_atTop_iff_nat 1).mpr ih).sub ih
  have hdown : ∀ d : ℕ, d ≤ N → ∀ k : ℤ, ((fwdDiff T)^[N - d] g) ((k : ℝ) * T) = 0 := by
    intro d hd; induction d with
    | zero => simpa using hN_zero
    | succ d ih =>
      set n : ℕ := N - (d + 1)
      let u : ℤ → ℝ := fun k ↦ ((fwdDiff T)^[n] g) ((k : ℝ) * T)
      have hconst := const_int_of_step_eq (u := u) fun k ↦ by
        have h0 := ih (by omega) k
        rw [show N - d = n + 1 by omega, Function.iterate_succ_apply'] at h0
        simpa [u, fwdDiff, add_mul, one_mul] using h0
      have hlim : Tendsto (fun _ : ℕ ↦ u 0) atTop (nhds 0) := (hdiff_atTop n).congr fun m ↦ by
        have hm := hconst (m : ℤ); dsimp only [u] at hm; rwa [Int.cast_natCast] at hm
      exact fun k ↦ (hconst k).trans (tendsto_const_nhds_iff.mp hlim)
  have hg0 := eq_zero_of_isRealBandLimited_of_samples_eq_zero hΩ hT_pos
    ((le_div_iff₀ hΩ).mpr (by linarith [Real.two_le_pi])) hg_cont hg (by simpa using hdown N le_rfl)
  ext x; exact sub_eq_zero.mp (congrFun hg0 x)

/-- Additive-constant corollary matching "(up to an additive constant)" in `\label{th:USF}`. -/
theorem usf_exists_const_of_idealModulo_samples_eq {Ω lam T : ℝ} (hΩ : 0 < Ω) (hlam : 0 < lam)
    (hT_pos : 0 < T) (hT : T ≤ 1 / (2 * Ω * Real.exp 1)) {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₁ : IsRealBandLimited Ω f₁) (hf₂_cont : Continuous f₂)
    (hf₂ : IsRealBandLimited Ω f₂)
    (hsamp : ∀ k : ℤ, idealModulo lam (f₁ ((k : ℝ) * T)) = idealModulo lam (f₂ ((k : ℝ) * T))) :
    ∃ c : ℝ, ∀ t : ℝ, f₁ t = f₂ t + c := by
  rw [usf_eq_of_idealModulo_samples_eq hΩ hlam hT_pos hT hf₁_cont hf₁ hf₂_cont hf₂ hsamp]
  exact ⟨0, fun _ ↦ (add_zero _).symm⟩

end UnlimitedSampling

/-! ### 2. Multi-Dimensional Alias-Free Lattice Condition -/

section AliasFreeLattice
variable {D : ℕ}

/-- Scaled spectral image `T Vᵀ · S = {diag(T) Vᵀ ω : ω ∈ S} ⊆ ℝ^D` (`1script.tex:188-205`). -/
def scaledLatticeSpectrum (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin D))) : Set (EuclideanSpace ℝ (Fin D)) :=
  (fun ω : EuclideanSpace ℝ (Fin D) ↦ WithLp.toLp 2 fun d ↦ T d * (Vᵀ.toEuclideanLin ω) d) '' S

theorem scaledLatticeSpectrum_def (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin D))) : scaledLatticeSpectrum V T S =
      (fun ω : EuclideanSpace ℝ (Fin D) ↦
        WithLp.toLp 2 fun d ↦ T d * (Vᵀ.toEuclideanLin ω) d) '' S := by rfl

@[simp] theorem mem_scaledLatticeSpectrum_iff {V : Matrix (Fin D) (Fin D) ℝ} {T : Fin D → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin D))} {ξ : EuclideanSpace ℝ (Fin D)} :
    ξ ∈ scaledLatticeSpectrum V T S ↔ ∃ ω ∈ S,
      (WithLp.toLp 2 fun d ↦ T d * (Vᵀ.toEuclideanLin ω) d) = ξ := by rfl

private theorem transpose_toEuclideanLin_dualLatticeMatrix {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) (x : EuclideanSpace ℝ (Fin D)) :
    Vᵀ.toEuclideanLin ((dualLatticeMatrix V).toEuclideanLin x) = x := by
  have hcomp : Vᵀ.toEuclideanLin.comp (dualLatticeMatrix V).toEuclideanLin =
      (Vᵀ * dualLatticeMatrix V).toEuclideanLin := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hmul : Vᵀ * dualLatticeMatrix V = 1 := by
    rw [dualLatticeMatrix_def, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul V hV,
      Matrix.transpose_one]
  simpa [hmul] using LinearMap.congr_fun hcomp x

/-- Periodic box identity `T Vᵀ (D + 2π n) = ∏_{d=1}^D (-T_d Ω_d, T_d Ω_d) + 2π k`. -/
theorem scaledLatticeSpectrum_shift_eq_pi_box {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {T Ω : Fin D → ℝ} (hT : ∀ d, T d ≠ 0) (k : Fin D → ℤ) :
    scaledLatticeSpectrum V T
      ((fun ω ↦ ω + (2 * Real.pi) • dualLatticePoint V T k) '' latticeSpectralRegion V Ω) =
      {ξ : EuclideanSpace ℝ (Fin D) | ∃ u : Fin D → ℝ, (∀ d, |u d| < Ω d) ∧
        ∀ d, ξ d = T d * u d + 2 * Real.pi * (k d : ℝ)} := by
  have hcoord (u : Fin D → ℝ) (d : Fin D) : T d * (Vᵀ.toEuclideanLin
      ((dualLatticeMatrix V).toEuclideanLin (WithLp.toLp 2 u) +
        (2 * Real.pi) • dualLatticePoint V T k)) d = T d * u d + 2 * Real.pi * (k d : ℝ) := by
    rw [dualLatticePoint_def, ← map_smul, ← map_add, transpose_toEuclideanLin_dualLatticeMatrix hV]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hTd := hT d; field_simp [hTd]
  ext ξ; rw [mem_scaledLatticeSpectrum_iff]; constructor
  · rintro ⟨_, ⟨ω₀, hω₀, rfl⟩, rfl⟩; obtain ⟨u, hu, rfl⟩ := mem_latticeSpectralRegion_iff.mp hω₀
    exact ⟨u, hu, fun d ↦ hcoord u d⟩
  · rintro ⟨u, hu, hξ⟩
    exact ⟨_, ⟨_, mem_latticeSpectralRegion_iff.mpr ⟨u, hu, rfl⟩, rfl⟩,
      by ext d; exact (hcoord u d).trans (hξ d).symm⟩

/-- **Multi-dimensional alias-free lattice condition (`\label{eq:lattice_rec}`)**: distinct dual
lattice shifts of `latticeSpectralRegion V Ω` have disjoint scaled spectra when `T d < π / Ω d`. -/
theorem disjoint_scaledLatticeSpectrum_of_lt_pi {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {T Ω : Fin D → ℝ} (hT_pos : ∀ d, 0 < T d) (hΩ_pos : ∀ d, 0 < Ω d)
    (hT_lt : ∀ d, T d < Real.pi / Ω d) {n₁ n₂ : EuclideanSpace ℝ (Fin D)}
    (hn₁ : n₁ ∈ dualSamplingLattice V T) (hn₂ : n₂ ∈ dualSamplingLattice V T) (hne : n₁ ≠ n₂) :
    Disjoint
      (scaledLatticeSpectrum V T ((fun ω ↦ ω + (2 * Real.pi) • n₁) '' latticeSpectralRegion V Ω))
      (scaledLatticeSpectrum V T
        ((fun ω ↦ ω + (2 * Real.pi) • n₂) '' latticeSpectralRegion V Ω)) := by
  obtain ⟨k₁, rfl⟩ := mem_dualSamplingLattice_iff.mp hn₁
  obtain ⟨k₂, rfl⟩ := mem_dualSamplingLattice_iff.mp hn₂
  rw [scaledLatticeSpectrum_shift_eq_pi_box hV (fun d ↦ (hT_pos d).ne') k₁,
    scaledLatticeSpectrum_shift_eq_pi_box hV (fun d ↦ (hT_pos d).ne') k₂, Set.disjoint_left]
  rintro ξ ⟨u₁, hu₁, hξ₁⟩ ⟨u₂, hu₂, hξ₂⟩
  refine hne (congrArg (dualLatticePoint V T) (funext fun d ↦ ?_))
  have hb (u : Fin D → ℝ) (hu : ∀ i, |u i| < Ω i) : |T d * u d| < Real.pi := by
    rw [abs_mul, abs_of_pos (hT_pos d)]
    exact (mul_lt_mul_of_pos_left (hu d) (hT_pos d)).trans ((lt_div_iff₀ (hΩ_pos d)).mp (hT_lt d))
  have heq : 2 * Real.pi * ((k₁ d - k₂ d : ℤ) : ℝ) = T d * u₂ d - T d * u₁ d := by
    push_cast; linarith [hξ₁ d, hξ₂ d]
  have habs : 2 * Real.pi * |((k₁ d - k₂ d : ℤ) : ℝ)| < 2 * Real.pi :=
    calc 2 * Real.pi * |((k₁ d - k₂ d : ℤ) : ℝ)|
        = |T d * u₂ d - T d * u₁ d| := by rw [← heq, abs_mul, abs_of_pos Real.two_pi_pos]
      _ < 2 * Real.pi := (abs_sub _ _).trans_lt (by linarith [hb u₁ hu₁, hb u₂ hu₂])
  have hk := abs_lt.mp (by exact_mod_cast (by nlinarith [Real.two_pi_pos] :
    |((k₁ d - k₂ d : ℤ) : ℝ)| < 1) : |k₁ d - k₂ d| < 1)
  omega

end AliasFreeLattice

/-! ### 3. Bandlimited Slices, Multi-D Bernstein Bounds, and Lipschitz Continuity -/

section SlicesAndBernstein
variable {D : ℕ}

/-- Algebraic closure: `0` lies in `IsLatticePaleyWiener V Ω`. -/
theorem isLatticePaleyWiener_zero (V : Matrix (Fin D) (Fin D) ℝ) (Ω : Fin D → ℝ) :
    IsLatticePaleyWiener V Ω 0 := by
  let zC : EuclideanSpace ℝ (Fin D) → ℂ := fun x ↦ (((0 : EuclideanSpace ℝ (Fin D) → ℝ) x : ℝ) : ℂ)
  have hm : MemLp zC 2 volume := by simp [zC]
  rw [isLatticePaleyWiener_iff]; refine ⟨continuous_const, hm, ?_⟩
  rw [show hm.toLp zC = 0 from Lp.ext <| by
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin D)))]
      with x hx hx0; simpa [zC, hx0] using hx, map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin D)))] with _ hω _
  exact hω

/-- Algebraic closure of `IsLatticePaleyWiener V Ω` under subtraction. -/
theorem IsLatticePaleyWiener.sub {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin D) → ℝ} (hf₁ : IsLatticePaleyWiener V Ω f₁)
    (hf₂ : IsLatticePaleyWiener V Ω f₂) : IsLatticePaleyWiener V Ω (f₁ - f₂) := by
  obtain ⟨hc₁, hm₁, hv₁⟩ := isLatticePaleyWiener_iff.mp hf₁
  obtain ⟨hc₂, hm₂, hv₂⟩ := isLatticePaleyWiener_iff.mp hf₂
  have hm : MemLp (fun x ↦ (((f₁ - f₂) x : ℝ) : ℂ)) 2 volume := by
    simpa [Pi.sub_def] using hm₁.sub hm₂
  rw [isLatticePaleyWiener_iff]; refine ⟨hc₁.sub hc₂, hm, ?_⟩
  rw [show hm.toLp _ = hm₁.toLp _ - hm₂.toLp _ from Lp.ext <| by
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_sub (hm₁.toLp _) (hm₂.toLp _), hm₁.coeFn_toLp,
      hm₂.coeFn_toLp] with x hx hsub hx₁ hx₂
    dsimp only [Pi.sub_apply] at hx hsub ⊢; rw [hx, hsub, hx₁, hx₂]; push_cast; rfl, map_sub]
  filter_upwards [hv₁, hv₂, Lp.coeFn_sub (Lp.bochnerPlancherelEquiv _ ℂ (hm₁.toLp _))
    (Lp.bochnerPlancherelEquiv _ ℂ (hm₂.toLp _))] with ω h₁ h₂ hsub hnot
  rw [hsub, Pi.sub_apply, h₁ hnot, h₂ hnot, sub_zero]

/-- If `∃ j, Ω j ≤ 0`, every `IsLatticePaleyWiener V Ω` function vanishes identically. -/
theorem eq_zero_of_isLatticePaleyWiener_of_nonpos {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) (hΩ : ∃ j, Ω j ≤ 0) :
    f = 0 := by
  obtain ⟨j, hj⟩ := hΩ; obtain ⟨hcont, hmem, hvan⟩ := isLatticePaleyWiener_iff.mp hf
  have hhat0 : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin D)) ℂ (hmem.toLp _) = 0 :=
    Lp.ext <| by
      filter_upwards [hvan, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin D)))]
        with ω hω h0; rw [h0]; refine hω fun hω' ↦ ?_
      obtain ⟨u, hu, -⟩ := mem_latticeSpectralRegion_iff.mp hω'
      exact not_lt_of_ge (hj.trans (abs_nonneg (u j))) (hu j)
  have hlp0 := (Lp.bochnerPlancherelEquiv _ ℂ).injective (hhat0.trans (map_zero _).symm)
  refine (hcont.ae_eq_iff_eq volume continuous_const).mp ?_
  filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin D)))]
    with x hx h0; exact Complex.ofReal_eq_zero.mp (hx.symm.trans (hlp0 ▸ h0))

private def matrixCLE (W : Matrix (Fin D) (Fin D) ℝ) (hW : IsUnit W.det) :
    EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) :=
  LinearEquiv.toContinuousLinearEquiv { W.toEuclideanLin with
    invFun := W⁻¹.toEuclideanLin
    left_inv := inv_toEuclideanLin_apply hW, right_inv := toEuclideanLin_inv_apply hW }

private theorem inner_dualLatticeMatrix_toEuclideanLin {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : IsUnit W.det) (ξ x : EuclideanSpace ℝ (Fin D)) :
    ⟪(dualLatticeMatrix W).toEuclideanLin ξ, W.toEuclideanLin x⟫_ℝ = ⟪ξ, x⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change (W.toEuclideanLin x).ofLp ⬝ᵥ ((dualLatticeMatrix W).toEuclideanLin ξ).ofLp =
    x.ofLp ⬝ᵥ ξ.ofLp
  simp only [dualLatticeMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [dotProduct_comm, dotProduct_comm x.ofLp, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW, Matrix.one_mulVec]

private theorem integrable_and_symm_of_vanish_region {V : Matrix (Fin D) (Fin D) ℝ}
    {Ω : Fin D → ℝ} (fHat : Lp (α := EuclideanSpace ℝ (Fin D)) ℂ 2 volume)
    (hvan : ∀ᵐ ω ∂volume, ω ∉ latticeSpectralRegion V Ω → fHat ω = 0) :
    Integrable (fHat : EuclideanSpace ℝ (Fin D) → ℂ) volume ∧
      (⇑((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin D)) ℂ).symm fHat) : _ → ℂ) =ᵐ[volume]
        bochnerFourierInv (fHat : _ → ℂ) := by
  obtain ⟨r, hr⟩ := (isBounded_latticeSpectralRegion V Ω).subset_closedBall 0
  have hvan_r : ∀ᵐ ω ∂volume, max r 0 < ‖ω‖ → fHat ω = 0 := by
    filter_upwards [hvan] with ω hω hlt; refine hω fun hm ↦ ?_
    have hle : ‖ω‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hm
    linarith [le_max_left r 0]
  exact ⟨Lp.integrable_of_ae_eq_zero_of_lt_norm fHat hvan_r,
    Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv fHat hvan_r⟩

private theorem bochnerFourierInv_spectrum_eq {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    let fHat := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin D)) ℂ
      (hf.memLp_complex.toLp fun x ↦ (f x : ℂ))
    Integrable (fHat : EuclideanSpace ℝ (Fin D) → ℂ) volume ∧
      (∀ᵐ ω ∂volume, ω ∉ latticeSpectralRegion V Ω → (fHat : _ → ℂ) ω = 0) ∧
      ∀ y : EuclideanSpace ℝ (Fin D), (f y : ℂ) = bochnerFourierInv (fHat : _ → ℂ) y := by
  obtain ⟨hcont, _, hvan⟩ := isLatticePaleyWiener_iff.mp hf
  set fHat := Lp.bochnerPlancherelEquiv _ ℂ (hf.memLp_complex.toLp fun x ↦ (f x : ℂ))
  obtain ⟨hint, hsym⟩ := integrable_and_symm_of_vanish_region fHat hvan
  rw [(Lp.bochnerPlancherelEquiv _ ℂ).symm_apply_apply] at hsym
  have hcont_inv : Continuous (bochnerFourierInv (fHat : _ → ℂ)) := by
    rw [funext (bochnerFourierInv_eq_smul_fourierInv (fHat : _ → ℂ))]
    exact (hint.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  exact ⟨hint, hvan, congrFun (((Complex.continuous_ofReal.comp hcont).ae_eq_iff_eq volume
    hcont_inv).mp (hf.memLp_complex.coeFn_toLp.symm.trans hsym))⟩

private theorem isLatticePaleyWiener_comp_toEuclideanLin {V W : Matrix (Fin D) (Fin D) ℝ}
    (hW : IsUnit W.det) {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) :
    IsLatticePaleyWiener (W⁻¹ * V) Ω (fun x ↦ f (W.toEuclideanLin x)) := by
  obtain ⟨_, hvan, hfeq⟩ := bochnerFourierInv_spectrum_eq hf
  set fHat := Lp.bochnerPlancherelEquiv _ ℂ (hf.memLp_complex.toLp fun x ↦ (f x : ℂ))
  have hB_det : IsUnit (dualLatticeMatrix W).det := by
    rw [dualLatticeMatrix_def, Matrix.det_transpose]; exact Matrix.isUnit_nonsing_inv_det W hW
  let eB := matrixCLE (dualLatticeMatrix W) hB_det
  have hdet_ne := eB.toLinearEquiv.isUnit_det'.ne_zero
  set dInv : ℝ := |(LinearMap.det eB.toLinearEquiv.toLinearMap)⁻¹|
  have hdInv_pos : 0 < dInv := abs_pos.mpr (inv_ne_zero hdet_ne)
  have hmap : Measure.map eB (volume : Measure (EuclideanSpace ℝ (Fin D))) =
      ENNReal.ofReal dInv • volume := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  let gHatLp : Lp (α := EuclideanSpace ℝ (Fin D)) ℂ 2 volume :=
    (dInv⁻¹ : ℂ) • Lp.compOfMapLeSmul ℂ eB.continuous.measurable ENNReal.ofReal_ne_top hmap.le fHat
  have hgHat_coe : (gHatLp : _ → ℂ) =ᵐ[volume] fun ξ ↦ (dInv⁻¹ : ℂ) * fHat (eB ξ) := by
    filter_upwards [Lp.coeFn_smul (dInv⁻¹ : ℂ)
      (Lp.compOfMapLeSmul ℂ eB.continuous.measurable ENNReal.ofReal_ne_top hmap.le fHat),
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) eB.continuous.measurable ENNReal.ofReal_ne_top hmap.le fHat]
      with ξ h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2, Function.comp_apply]
  have hgHat_van : ∀ᵐ ξ ∂volume, ξ ∉ latticeSpectralRegion (W⁻¹ * V) Ω → gHatLp ξ = 0 := by
    filter_upwards [hgHat_coe, (QuasiMeasurePreserving.of_map_le_smul eB.continuous.measurable
      hmap.le).tendsto_ae.eventually hvan] with ξ hcoe hv hnot
    rw [hcoe, hv fun hm ↦ hnot ?_, mul_zero]
    obtain ⟨u, hu, heq⟩ := mem_latticeSpectralRegion_iff.mp hm
    have hmat : Wᵀ * dualLatticeMatrix V = dualLatticeMatrix (W⁻¹ * V) := by
      rw [dualLatticeMatrix_def, dualLatticeMatrix_def, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv W hW, Matrix.transpose_mul]
    have hcomp : Wᵀ.toEuclideanLin.comp (dualLatticeMatrix V).toEuclideanLin =
        (dualLatticeMatrix (W⁻¹ * V)).toEuclideanLin := by
      simp [← hmat, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    exact mem_latticeSpectralRegion_iff.mpr ⟨u, hu,
      ((transpose_toEuclideanLin_dualLatticeMatrix hW ξ).symm.trans
        (congrArg Wᵀ.toEuclideanLin heq)).trans (LinearMap.congr_fun hcomp (WithLp.toLp 2 u))⟩
  have hinv_eq : ∀ x : EuclideanSpace ℝ (Fin D),
      bochnerFourierInv (gHatLp : _ → ℂ) x = (f (W.toEuclideanLin x) : ℂ) := fun x ↦ by
    rw [hfeq (W.toEuclideanLin x), bochnerFourierInv_def, bochnerFourierInv_def]; congr 1
    have hcongr : (∫ ξ, Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • gHatLp ξ) = dInv⁻¹ • ∫ ξ,
        Complex.exp ((⟪eB ξ, W.toEuclideanLin x⟫_ℝ : ℂ) * Complex.I) • fHat (eB ξ) := by
      rw [← integral_smul]; refine integral_congr_ae (hgHat_coe.mono fun ξ hξ ↦ ?_)
      have heB : eB ξ = (dualLatticeMatrix W).toEuclideanLin ξ := rfl
      dsimp only at hξ ⊢; rw [hξ, heB, inner_dualLatticeMatrix_toEuclideanLin hW ξ x,
        Complex.real_smul, Complex.ofReal_inv, smul_eq_mul, smul_eq_mul]; ring
    have hcov := integral_map_equiv (μ := volume) eB.toHomeomorph.toMeasurableEquiv
      (fun ω ↦ Complex.exp ((⟪ω, W.toEuclideanLin x⟫_ℝ : ℂ) * Complex.I) • (fHat : _ → ℂ) ω)
    simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
    rw [hcongr, ← hcov, hmap, integral_smul_measure, ENNReal.toReal_ofReal hdInv_pos.le, smul_smul,
      inv_mul_cancel₀ hdInv_pos.ne', one_smul]
  have hae_sym := (integrable_and_symm_of_vanish_region gHatLp hgHat_van).2.trans
    (.of_forall hinv_eq)
  have hmem := (Lp.memLp ((Lp.bochnerPlancherelEquiv _ ℂ).symm gHatLp)).ae_eq hae_sym
  refine isLatticePaleyWiener_iff.mpr
    ⟨hf.continuous.comp W.toEuclideanLin.toContinuousLinearMap.continuous, hmem, ?_⟩
  rwa [show hmem.toLp _ = (Lp.bochnerPlancherelEquiv _ ℂ).symm gHatLp from
    Lp.ext (hmem.coeFn_toLp.trans hae_sym.symm), (Lp.bochnerPlancherelEquiv _ ℂ).apply_symm_apply]

/-- Pulling back `f ∈ PW_Ω(ℝ^D)` along `V` yields `IsLatticePaleyWiener 1 Ω`
(`\label{eq:fourier_fv}`). -/
theorem isLatticePaleyWiener_latticePullback {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    IsLatticePaleyWiener 1 Ω (latticePullback V f) := by
  simpa only [Matrix.nonsing_inv_mul V hV, ← funext (latticePullback_def V f)] using
    isLatticePaleyWiener_comp_toEuclideanLin hV hf

/-- Equality of supremum norms `‖f_V‖_∞ = ‖f‖_∞` when `IsUnit V.det` (`1script.tex:240`). -/
theorem supNorm_latticePullback {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : supNorm (latticePullback V f) = supNorm f := by
  rw [supNorm_def, supNorm_def, funext (latticePullback_def V f)]
  exact (matrixCLE V hV).toEquiv.iSup_comp (g := fun y ↦ |f y|)

/-- First-coordinate reflection `reflectFirst V f` preserves `IsLatticePaleyWiener V Ω` and
`supNorm` when `IsUnit V.det`. -/
theorem isLatticePaleyWiener_reflectFirst [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) :
    IsLatticePaleyWiener V Ω (reflectFirst V f) ∧ supNorm (reflectFirst V f) = supNorm f := by
  let J : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal fun i ↦ if i.1 = 0 then (-1 : ℝ) else 1
  have hJJ : J * J = 1 := by
    ext i j; simp only [J, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  have hJ_det : IsUnit J.det :=
    isUnit_iff_exists_inv.mpr ⟨J.det, by rw [← Matrix.det_mul, hJJ, Matrix.det_one]⟩
  have hJ_inv : J⁻¹ = J := Matrix.inv_eq_left_inv hJJ
  have hpb_eq : latticePullback V (reflectFirst V f) =
      fun x ↦ latticePullback V f (J.toEuclideanLin x) := by
    ext x; rw [latticePullback_def, reflectFirst_def, inv_toEuclideanLin_apply hV,
      latticePullback_def]; congr 2
    ext ⟨i, hi⟩; simp only [J, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · change joinCoords (-headCoord x) (tailCoords x) 0 = _
      rw [joinCoords_apply_zero, headCoord_def]; simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      change joinCoords (-headCoord x) (tailCoords x) ⟨j + 1, hi⟩ = _
      rw [joinCoords_apply_succ _ _ ⟨j, by omega⟩, tailCoords_apply]; simp
  have hpwJ := isLatticePaleyWiener_comp_toEuclideanLin hJ_det
    (isLatticePaleyWiener_latticePullback hV hf)
  rw [hJ_inv, Matrix.mul_one, ← hpb_eq] at hpwJ
  obtain ⟨hc, hm, hv⟩ := isLatticePaleyWiener_iff.mp hpwJ
  have hpw1 : IsLatticePaleyWiener 1 Ω (latticePullback V (reflectFirst V f)) :=
    isLatticePaleyWiener_iff.mpr ⟨hc, hm, hv.mono fun ω hω hnot ↦ hω fun hmem ↦ hnot <| by
      obtain ⟨u, hu, rfl⟩ := mem_latticeSpectralRegion_iff.mp hmem
      refine mem_latticeSpectralRegion_iff.mpr ⟨fun d ↦ (if d.1 = 0 then -1 else 1) * u d,
        fun d ↦ by dsimp only; split_ifs <;> simpa using hu d, ?_⟩
      rw [dualLatticeMatrix_def, hJ_inv, Matrix.diagonal_transpose, dualLatticeMatrix_one]
      ext d; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]⟩
  have hpwV := isLatticePaleyWiener_comp_toEuclideanLin (Matrix.isUnit_nonsing_inv_det V hV) hpw1
  rw [Matrix.nonsing_inv_nonsing_inv V hV, Matrix.mul_one,
    show (fun y ↦ latticePullback V (reflectFirst V f) (V⁻¹.toEuclideanLin y)) = reflectFirst V f by
      ext y; rw [latticePullback_def, toEuclideanLin_inv_apply hV]] at hpwV
  refine ⟨hpwV, ?_⟩
  rw [← supNorm_latticePullback hV, ← supNorm_latticePullback hV f, hpb_eq, supNorm_def,
    supNorm_def]
  exact (matrixCLE J hJ_det).toEquiv.iSup_comp (g := fun z ↦ |latticePullback V f z|)

private theorem isRealBandLimited_coordSlice_one {Ω : Fin D → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : IsLatticePaleyWiener 1 Ω g) (d : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : IsRealBandLimited (Ω d) (coordSlice 1 g d x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos d).ne'
  obtain ⟨hgHat_int, hgHat_van, hgeq⟩ := bochnerFourierInv_spectrum_eq hg
  set gHat := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin (m + 1))) ℂ
    (hg.memLp_complex.toLp fun z ↦ (g z : ℂ))
  let x₀ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Function.update x.ofLp d 0)
  let c_m : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) : ℝ) / 2)
  let H₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
    fun ω ↦ (c_m : ℂ) * Complex.exp ((⟪ω, x₀⟫_ℝ : ℂ) * Complex.I) * gHat ω
  have hH₀_meas : AEStronglyMeasurable H₀ volume :=
    (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul continuous_const)).const_mul
      _).aestronglyMeasurable).mul hgHat_int.aestronglyMeasurable
  have hH₀_bd : ∀ ω, ‖H₀ ω‖ ≤ |c_m| * ‖(gHat : _ → ℂ) ω‖ := fun ω ↦ by
    dsimp only [H₀]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) d)
  have he_mp : MeasurePreserving e.symm volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (m + 1)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) d)).symm
  let H : ℝ × (Fin m → ℝ) → ℂ := fun p ↦ H₀ (e.symm p)
  have hH_int : Integrable H volume := (he_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr
    ((hgHat_int.norm.const_mul |c_m|).mono' hH₀_meas (.of_forall hH₀_bd))
  have hH_sq : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ‖H p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hH_int.aestronglyMeasurable).mp
      ((((Lp.memLp gHat).norm.const_mul |c_m|).mono' hH₀_meas
        (.of_forall hH₀_bd)).comp_measurePreserving he_mp)
  let K' : Set (Fin m → ℝ) := Set.univ.pi fun i ↦ Set.Icc (-Ω (d.succAbove i)) (Ω (d.succAbove i))
  have hK'_meas : MeasurableSet K' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hK'_fin : volume K' < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hH_supp : ∀ᵐ p : ℝ × (Fin m → ℝ) ∂volume, (Ω d < |p.1| ∨ p.2 ∉ K') → H p = 0 := by
    filter_upwards [he_mp.quasiMeasurePreserving.tendsto_ae.eventually hgHat_van] with p hp hcond
    have h0 : gHat (e.symm p) = 0 := hp fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := mem_latticeSpectralRegion_iff.mp hm
      have hu_eq : d.insertNth p.1 p.2 = u := by
        simpa [show (e.symm p).ofLp = d.insertNth p.1 p.2 from rfl, dualLatticeMatrix_one] using
          congrArg WithLp.ofLp heq
      rcases hcond with h1 | h2
      · have hd_eq : u d = p.1 := by rw [← hu_eq, Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
        linarith [hu d, hd_eq ▸ h1]
      · refine h2 fun i _ ↦ ?_
        have hi_eq : u (d.succAbove i) = p.2 i := by
          rw [← hu_eq, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
        exact abs_le.mp (hi_eq ▸ (hu (d.succAbove i)).le)
    simp [H, H₀, h0]
  let F_d : ℝ → ℂ := fun k ↦ ∫ ξ' : Fin m → ℝ, H (k, ξ')
  have hFd_meas : AEStronglyMeasurable F_d volume :=
    hH_int.aestronglyMeasurable.integral_prod_right'
  have hFd_supp : ∀ᵐ k : ℝ ∂volume, Ω d < |k| → F_d k = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hH_supp] with k hk hlt
    exact integral_eq_zero_of_ae (hk.mono fun _ hξ' ↦ hξ' (Or.inl hlt))
  let indK : (Fin m → ℝ) → ℝ := K'.indicator fun _ ↦ 1
  have hind_sq : (fun ξ' ↦ indK ξ' ^ 2) = indK := by
    ext ξ'; dsimp only [indK]; by_cases hm : ξ' ∈ K' <;> simp [hm]
  have hind_int : Integrable indK volume :=
    (integrable_indicator_iff hK'_meas).mpr (integrableOn_const (hs := hK'_fin.ne) (C := (1 : ℝ)))
  have hFd_mem : MemLp F_d 2 volume := (memLp_two_iff_integrable_sq_norm hFd_meas).mpr <| by
    refine (hH_sq.integral_prod_left.const_mul (volume.real K')).mono' (hFd_meas.norm.pow 2) ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hH_supp, hH_int.prod_right_ae, hH_sq.prod_right_ae]
      with k hk_supp hk_int hk_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((memLp_two_iff_integrable_sq_norm hind_int.aestronglyMeasurable).mpr
        (by simpa [hind_sq] using hind_int))
      ((memLp_two_iff_integrable_sq_norm hk_int.norm.aestronglyMeasurable).mpr
        (by simpa only [norm_norm] using hk_sq))
    have hind_eq : (∫ ξ', indK ξ' * ‖H (k, ξ')‖) = ∫ ξ', ‖H (k, ξ')‖ :=
      integral_congr_ae (hk_supp.mono fun ξ' hξ' ↦ by
        dsimp only [indK]; by_cases hm : ξ' ∈ K' <;> simp [hm, hξ', Or.inr])
    rw [hind_eq, hind_sq, show ∫ ξ', indK ξ' = volume.real K' from
      integral_indicator_one hK'_meas] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hcs
  have hslice_eq : (fun t : ℝ ↦ (coordSlice 1 g d x t : ℂ)) =
      fun t : ℝ ↦ angularInvFourier F_d (t : ℂ) := by
    ext t; let z_t : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Function.update x.ofLp d t)
    rw [show coordSlice 1 g d x t = g z_t by simp [coordSlice_def, z_t], hgeq z_t,
      bochnerFourierInv_def, Complex.real_smul, ← integral_const_mul,
      ← he_mp.integral_comp e.symm.measurableEmbedding
        (fun ω ↦ (c_m : ℂ) * (Complex.exp ((⟪ω, z_t⟫_ℝ : ℂ) * Complex.I) • (gHat : _ → ℂ) ω))]
    have hint_eq : (fun p : ℝ × (Fin m → ℝ) ↦
          (c_m : ℂ) * (Complex.exp ((⟪e.symm p, z_t⟫_ℝ : ℂ) * Complex.I) •
            (gHat : _ → ℂ) (e.symm p))) =
        fun p : ℝ × (Fin m → ℝ) ↦ H p * Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) := by
      ext ⟨k, ξ'⟩
      have hinner : ⟪e.symm (k, ξ'), z_t⟫_ℝ = ⟪e.symm (k, ξ'), x₀⟫_ℝ + k * t := by
        rw [PiLp.inner_apply, PiLp.inner_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ d),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
        have hsum : ∑ i ∈ Finset.univ.erase d, inner ℝ (e.symm (k, ξ') i) (z_t i) =
            ∑ i ∈ Finset.univ.erase d, inner ℝ (e.symm (k, ξ') i) (x₀ i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [z_t, x₀, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hsame : (e.symm (k, ξ')).ofLp d = k := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) d k ξ'
        rw [hsum]; simp only [z_t, x₀, RCLike.inner_apply, conj_trivial, Function.update_self,
          hsame]; ring
      dsimp only [H, H₀]; rw [hinner, smul_eq_mul,
        show ((⟪e.symm (k, ξ'), x₀⟫_ℝ + k * t : ℝ) : ℂ) * Complex.I =
          (⟪e.symm (k, ξ'), x₀⟫_ℝ : ℂ) * Complex.I + Complex.I * (k : ℂ) * (t : ℂ) by
            push_cast; ring, Complex.exp_add]; ring
    have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        H p * Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))) (volume.prod volume) :=
      hH_int.norm.mono' (hH_int.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun p : ℝ × (Fin m → ℝ) ↦
          Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))).aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [norm_mul, show Complex.I * (p.1 : ℂ) * (t : ℂ) = ((p.1 * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [hint_eq, show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
      integral_prod _ hprod_int, angularInvFourier_apply]
    exact integral_congr_ae (.of_forall fun k ↦ by dsimp only; exact integral_mul_const _ _)
  rw [isRealBandLimited_iff, hslice_eq]
  exact isBandLimited_angularInvFourier_of_support hFd_mem hFd_supp

/-- **Proposition 1 (`\label{prop:pw_for_slices}`, `1script.tex:221-224`)**: every lattice
coordinate slice `coordSlice V f d x` is continuous and `Ω d`-bandlimited when `IsUnit V.det`. -/
theorem isRealBandLimited_coordSlice {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (d : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    Continuous (coordSlice V f d x) ∧ IsRealBandLimited (Ω d) (coordSlice V f d x) := by
  have hcont : Continuous (coordSlice V f d x) := by
    rw [funext fun t ↦ (coordSlice_def V f d x t).trans (latticePullback_def V f _)]
    have hupd : Continuous fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp d t) :=
      (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
        by_cases h : i = d
        · subst h; simpa using continuous_id'
        · simpa [h] using continuous_const
    exact hf.continuous.comp (V.toEuclideanLin.toContinuousLinearMap.continuous.comp hupd)
  refine ⟨hcont, ?_⟩
  rw [show coordSlice V f d x = coordSlice 1 (latticePullback V f) d x by
    ext t; simp [coordSlice_def]]
  exact isRealBandLimited_coordSlice_one (isLatticePaleyWiener_latticePullback hV hf) d x

/-- **Proposition 1 (`\label{prop:pw_for_slices}`, first-coordinate slice `f_{x̄}`)**:
`firstSlice V f xbar` is continuous and `Ω 0`-bandlimited when `IsUnit V.det`. -/
theorem isRealBandLimited_firstSlice [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    Continuous (firstSlice V f xbar) ∧ IsRealBandLimited (Ω 0) (firstSlice V f xbar) := by
  rw [funext fun x₁ ↦ (coordSlice_zero_joinCoords V f 0 xbar x₁).symm]
  exact isRealBandLimited_coordSlice hV hf 0 (joinCoords 0 xbar)

/-- One-dimensional `IsLatticePaleyWiener 1` formulation of Proposition 1 (`PW_{Ω_d}(ℝ)`). -/
theorem isLatticePaleyWiener_one_coordSlice {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (d : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    IsLatticePaleyWiener 1 (fun _ : Fin 1 ↦ Ω d)
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ coordSlice V f d x (u 0)) := by
  obtain ⟨hcont, hbl⟩ := isRealBandLimited_coordSlice hV hf d x
  rw [isLatticePaleyWiener_one_iff_real]
  exact ⟨hcont.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous, hbl⟩

private theorem abs_coordSlice_le_supNorm {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) (d : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) (s : ℝ) : |coordSlice V f d x s| ≤ supNorm f := by
  rw [coordSlice_def, latticePullback_apply]; exact hf.abs_le_supNorm _

/-- **Multi-D Bernstein partial-derivative bound (`\label{eq:Bernstein_multiD}`)**:
`|∂_{x_d} f_V(x)| ≤ Ω d * supNorm f` for `0 ≤ Ω d`. -/
theorem abs_deriv_coordSlice_le {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    {d : Fin D} (hΩd : 0 ≤ Ω d) (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    |deriv (coordSlice V f d x) t| ≤ Ω d * supNorm f := by
  obtain ⟨hcont, hbl⟩ := isRealBandLimited_coordSlice hV hf d x
  exact hbl.abs_deriv_le hΩd (supNorm_nonneg f) hcont (abs_coordSlice_le_supNorm hf d x) t

/-- **Multi-D Bernstein forward-difference bound** along coordinate slice `d`. -/
theorem abs_fwdDiff_iter_coordSlice_le {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    {d : Fin D} (hΩd : 0 ≤ Ω d) (step : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    |((fwdDiff step)^[N] (coordSlice V f d x)) t| ≤ (|step| * Ω d) ^ N * supNorm f := by
  obtain ⟨hcont, hbl⟩ := isRealBandLimited_coordSlice hV hf d x
  exact hbl.abs_fwdDiff_iter_le hΩd (supNorm_nonneg f) hcont (abs_coordSlice_le_supNorm hf d x)
    step N t

/-- Exponential-factor Bernstein forward-difference bound `(step * Ω d * e) ^ N * supNorm f`. -/
theorem abs_fwdDiff_iter_coordSlice_le_exp {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    {d : Fin D} (hΩd : 0 ≤ Ω d) {step : ℝ} (hstep : 0 ≤ step) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    |((fwdDiff step)^[N] (coordSlice V f d x)) t| ≤ (step * Ω d * Real.exp 1) ^ N * supNorm f := by
  have h1 := abs_fwdDiff_iter_coordSlice_le hV hf hΩd step N x t; rw [abs_of_nonneg hstep] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_mul_le_pow_mul_exp (mul_nonneg hstep hΩd) N)
    (supNorm_nonneg f))

/-- Tight `(step * Ω d) ^ N * supNorm f` bound on `seqInner` of discrete slice samples. -/
theorem abs_seqInner_coordSlice_fwdDiffKernel_le_pow {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) {d : Fin D} (hΩd : 0 ≤ Ω d) {step : ℝ} (hstep : 0 ≤ step)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin D)) (m : ℤ) :
    |seqInner (fun k : ℤ ↦ coordSlice V f d x (step * (k : ℝ)))
      (fun k : ℤ ↦ fwdDiffKernel N (k - m))| ≤ (step * Ω d) ^ N * supNorm f := by
  rw [show (fun k : ℤ ↦ coordSlice V f d x (step * (k : ℝ))) =
    fun k : ℤ ↦ coordSlice V f d x ((k : ℝ) * step) from funext fun _ ↦ by rw [mul_comm],
    seqInner_fwdDiffKernel_eq_fwdDiff_iter]
  simpa [abs_of_nonneg hstep] using
    abs_fwdDiff_iter_coordSlice_le hV hf hΩd step N x ((m : ℝ) * step)

/-- Bound `(step * Ω d * e) ^ N * supNorm f` on `seqInner` of discrete slice samples. -/
theorem abs_seqInner_coordSlice_fwdDiffKernel_le {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    {d : Fin D} (hΩd : 0 ≤ Ω d) {step : ℝ} (hstep : 0 ≤ step) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) (m : ℤ) :
    |seqInner (fun k : ℤ ↦ coordSlice V f d x (step * (k : ℝ)))
      (fun k : ℤ ↦ fwdDiffKernel N (k - m))| ≤ (step * Ω d * Real.exp 1) ^ N * supNorm f :=
  (abs_seqInner_coordSlice_fwdDiffKernel_le_pow hV hf hΩd hstep N x m).trans
    (mul_le_mul_of_nonneg_right (pow_mul_le_pow_mul_exp (mul_nonneg hstep hΩd) N)
      (supNorm_nonneg f))

private theorem differentiable_latticePullback {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    Differentiable ℝ (latticePullback V f) := by
  rw [funext (latticePullback_def V f)]
  exact ((hf.contDiff 1).comp V.toEuclideanLin.toContinuousLinearMap.contDiff).differentiable
    one_ne_zero

/-- Euclidean operator-norm bound `‖fderiv ℝ (latticePullback V f) c‖ ≤ ‖Ω‖_2 * supNorm f`
(`Proofs/FoldSep.tex:25-28`). -/
theorem norm_fderiv_latticePullback_le {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (c : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (latticePullback V f) c‖ ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f := by
  let g := latticePullback V f
  have hg_diff : Differentiable ℝ g := differentiable_latticePullback hf
  let eb : Fin D → EuclideanSpace ℝ (Fin D) := fun d ↦ WithLp.toLp 2 (Pi.single d (1 : ℝ))
  have hcoord : ∀ d : Fin D, |fderiv ℝ g c (eb d)| ≤ Ω d * supNorm f := fun d ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin D) := fun t ↦ c + (t - c d) • eb d
    have hγ_eq : g ∘ γ = coordSlice V f d c := by
      ext t; dsimp only [Function.comp_apply, g, γ, eb]; rw [coordSlice_def]
      congr 1; ext i; by_cases hi : i = d
      · subst hi; simp
      · simp [hi]
    have hγ_deriv : HasDerivAt γ (eb d) (c d) := by
      simpa [γ] using (((hasDerivAt_id (c d)).sub_const (c d)).smul_const (eb d)).const_add c
    have hcomp := (hg_diff (γ (c d))).hasFDerivAt.comp_hasDerivAt (c d) hγ_deriv
    rw [← show deriv (coordSlice V f d c) (c d) = fderiv ℝ g c (eb d) by
      rw [← hγ_eq, hcomp.deriv, show γ (c d) = c by simp [γ]]]
    exact abs_deriv_coordSlice_le hV hf (hΩ d) c (c d)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (supNorm_nonneg f)) fun v ↦ ?_
  have hv_sum : v = ∑ d : Fin D, v d • eb d := by ext i; simp [eb, Pi.single_apply]
  rw [Real.norm_eq_abs, show fderiv ℝ g c v = ∑ d : Fin D, v d * fderiv ℝ g c (eb d) by
    conv_lhs => rw [hv_sum]; simp [map_sum, map_smul]]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun d : Fin D ↦ |v d|) Ω
  rw [show Real.sqrt (∑ d : Fin D, |v d| ^ 2) = ‖v‖ by
    rw [← Real.sqrt_sq (norm_nonneg v), PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs],
    show Real.sqrt (∑ d : Fin D, Ω d ^ 2) = ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))),
      PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]] at hcs
  calc |∑ d : Fin D, v d * fderiv ℝ g c (eb d)|
      ≤ ∑ d : Fin D, |v d| * (Ω d * supNorm f) := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun d _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord d) (abs_nonneg _))
    _ = supNorm f * ∑ d : Fin D, |v d| * Ω d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ supNorm f * (‖v‖ * ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖) :=
        mul_le_mul_of_nonneg_left hcs (supNorm_nonneg f)
    _ = ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f * ‖v‖ := by ring

/-- **Global multi-D Lipschitz bound (`\label{eq:Lipschitz_bound}`, `Proofs/FoldSep.tex:31-33`)**:
`|f_V(x) - f_V(y)| ≤ ‖Ω‖_2 * supNorm f * ‖x - y‖`. -/
theorem abs_latticePullback_sub_le {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (x y : EuclideanSpace ℝ (Fin D)) :
    |latticePullback V f x - latticePullback V f y| ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f * ‖x - y‖ :=
  Real.norm_eq_abs _ ▸ Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun c _ ↦ differentiable_latticePullback hf c)
    (fun c _ ↦ norm_fderiv_latticePullback_le hV hΩ hf c) convex_univ (mem_univ y) (mem_univ x)

/-- Joint `(x₁, x̄)` Lipschitz bound for `firstSlice V f` (`Proofs/FoldSep.tex:38-44`). -/
theorem abs_firstSlice_sub_le {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (xbar ybar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ y₁ : ℝ) :
    |firstSlice V f xbar x₁ - firstSlice V f ybar y₁| ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
        ‖joinCoords x₁ xbar - joinCoords y₁ ybar‖ := by
  rw [firstSlice_def, firstSlice_def]
  exact abs_latticePullback_sub_le hV hΩ hf (joinCoords x₁ xbar) (joinCoords y₁ ybar)

/-- Single-variable `x₁`-Lipschitz bound for `firstSlice V f xbar` (`Proofs/FoldSep.tex:56-60`). -/
theorem abs_firstSlice_sub_le_first [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (xbar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ y₁ : ℝ) :
    |firstSlice V f xbar x₁ - firstSlice V f xbar y₁| ≤ Ω 0 * supNorm f * |x₁ - y₁| := by
  rw [funext fun t ↦ (coordSlice_zero_joinCoords V f 0 xbar t).symm]
  obtain ⟨hcont, hbl⟩ := isRealBandLimited_coordSlice hV hf 0 (joinCoords 0 xbar)
  have hdiff := (hbl.contDiff_of_continuous hcont 1).differentiable one_ne_zero
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Set.univ) (fun t _ ↦ hdiff t)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using
      abs_deriv_coordSlice_le hV hf hΩ₀ (joinCoords 0 xbar) t)
    convex_univ (mem_univ y₁) (mem_univ x₁)

/-- **Multi-dimensional lattice Nyquist sampling uniqueness (`\label{eq:lattice_rec}`)**: if
`IsUnit V.det`, `0 < Ω d`, `0 < T d`, and `T d ≤ π / Ω d`, lattice samples uniquely determine
`f`. -/
theorem eq_of_isLatticePaleyWiener_of_latticeSamples_eq {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω T : Fin D → ℝ} (hΩ : ∀ d, 0 < Ω d) (hT_pos : ∀ d, 0 < T d)
    (hT : ∀ d, T d ≤ Real.pi / Ω d) {f₁ f₂ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf₁ : IsLatticePaleyWiener V Ω f₁) (hf₂ : IsLatticePaleyWiener V Ω f₂)
    (hsamp : ∀ k : Fin D → ℤ, f₁ (latticePoint V T k) = f₂ (latticePoint V T k)) :
    f₁ = f₂ := by
  set f := f₁ - f₂
  have hf : IsLatticePaleyWiener V Ω f := hf₁.sub hf₂
  have hf_lat : ∀ k : Fin D → ℤ,
      latticePullback V f (WithLp.toLp 2 fun d ↦ T d * (k d : ℝ)) = 0 := fun k ↦ by
    simpa [f, latticePullback_def, latticePoint_def, sub_eq_zero] using hsamp k
  have hind : ∀ (S : Finset (Fin D)) (x : EuclideanSpace ℝ (Fin D)),
      (∀ d ∉ S, ∃ k_d : ℤ, x d = T d * (k_d : ℝ)) → latticePullback V f x = 0 := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro x hx; choose k hk using fun d : Fin D ↦ hx d (Finset.notMem_empty d)
      rw [show x = WithLp.toLp 2 fun d ↦ T d * (k d : ℝ) by ext d; exact hk d]; exact hf_lat k
    | insert d₀ S _ ih =>
      intro x hx; obtain ⟨hcont, hbl⟩ := isRealBandLimited_coordSlice hV hf d₀ x
      have hslice : ∀ m : ℤ, coordSlice V f d₀ x ((m : ℝ) * T d₀) = 0 := fun m ↦ by
        rw [coordSlice_def]
        refine ih (WithLp.toLp 2 (Function.update x.ofLp d₀ ((m : ℝ) * T d₀))) fun d hd ↦ ?_
        by_cases hdd₀ : d = d₀
        · subst hdd₀; exact ⟨m, by simp [mul_comm]⟩
        · obtain ⟨k_d, hk_d⟩ := hx d (fun h ↦ (Finset.mem_insert.mp h).elim hdd₀ hd)
          exact ⟨k_d, by simpa [hdd₀] using hk_d⟩
      simpa [coordSlice_def] using congrFun (eq_zero_of_isRealBandLimited_of_samples_eq_zero
        (hΩ d₀) (hT_pos d₀) (hT d₀) hcont hbl hslice) (x d₀)
  ext y; have hy : f y = latticePullback V f (V⁻¹.toEuclideanLin y) := by
    rw [latticePullback_def, toEuclideanLin_inv_apply hV]
  exact sub_eq_zero.mp (hy.trans (hind Finset.univ (V⁻¹.toEuclideanLin y) fun _ hd ↦
    False.elim (hd (Finset.mem_univ _))))

end SlicesAndBernstein

end Papers.arxiv_2209_06426
