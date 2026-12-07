module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2206_09916.DelayedConsensus

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Admissible Delay Bounds, Convergence Rates, and Acceleration for Delayed Consensus

Formalization of the delay-free (`d = 0`) contraction rate, sharp admissible delay stability
criterion, exponential disagreement decay and sharpness, delay-induced convergence acceleration,
subcritical delay monotonicity, and $K_2$ witnesses from Sections III and IV (and the Appendix)
of Esteki, Moradian, and Kia, *The fastest linearly converging discrete-time average consensus
using buffered information* (`arXiv:2206.09916v1`), building on
`Papers.arxiv_2206_09916.DelayedConsensus`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_09916`:

- `kuruklisMaxRootMod_lt_abs_one_sub_iff`, `not_kuruklisMaxRootMod_lt_abs_one_sub_one`.
- `consensusDelayFactor_zero_eq`, `consensusDelayFactor_zero_of_le_inv_lapLambdaMax`,
  `consensusDelayTraj_zero_norm_le`, `consensusDelayTraj_zero_tendsto`.
- `consensusDelayFactor_lt_one_iff`, `mul_lapLambdaMax_lt_two_mul_sin_iff`,
  `consensusDelayTraj_norm_bound_of_gt_factor`,
  `exists_not_norm_bound_consensusDelayTraj_of_lt_factor`,
  `consensusDelayTraj_tendsto_of_consensusDelayFactor_lt_one`,
  `consensusDelayTraj_tendsto_iff_consensusDelayFactor_lt_one`,
  `consensusDelayTraj_tendsto_iff`, `exists_not_tendsto_consensusDelayTraj_of_sin_le`.
- `consensusDelayFactor_lt_zero_iff`, `consensusDelayFactor_lt_zero_of_mode_bounds`,
  `consensusDelayFactor_eq_of_le_kuruklisCrit`,
  `consensusDelayFactor_succ_lt_of_lt_kuruklisCrit`.
- `completeGraph_two_delay_acceleration_witness`,
  `completeGraph_two_one_step_delay_instability_witness`,
  `completeGraph_two_supercritical_delay_nonmonotone_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`):
  - Section III (`main.tex:444-460`, Eq. (6) at `main.tex:421`):
    `consensusDelayFactor_zero_eq`, `consensusDelayFactor_zero_of_le_inv_lapLambdaMax`,
    `consensusDelayTraj_zero_tendsto`.
  - Section IV, Lemma IV.1 and Eq. (14) (`main.tex:514-522`):
    `consensusDelayFactor_lt_one_iff`, `mul_lapLambdaMax_lt_two_mul_sin_iff`,
    `consensusDelayTraj_tendsto_iff`, `exists_not_tendsto_consensusDelayTraj_of_sin_le`.
  - Section IV & Appendix, Theorem IV.1 and Eq. (16) (`main.tex:530-536, 702-714`):
    `kuruklisMaxRootMod_lt_abs_one_sub_iff`, `consensusDelayFactor_lt_zero_iff`,
    `consensusDelayFactor_lt_zero_of_mode_bounds`,
    `consensusDelayFactor_succ_lt_of_lt_kuruklisCrit`.

## Formalization Notes

Two discrepancies in `arXiv:2206.09916v1` are resolved with repaired statements and $K_2$
witnesses: (1) Lemma IV.1 and Eq. (14) (`main.tex:514-522`) write $d > \hat{d}$ (making $\bar{d}$
the first unstable delay and claiming $\delta \lambda_N \in [1, 2)$ tolerates $d = 1$); the sharp
condition is $d < \hat{d}$ ($\delta \lambda_N < 2 \sin(\pi / (4d + 2))$).
(2) Theorem IV.1 and Eq. (16) (`main.tex:530-536, 702-714`) write
$\sin(d\phi) / \sin((d + 1)\phi) = 1 / |1 - \delta \lambda_i|$ instead of $|1 - \delta \lambda_i|$,
omit $\delta \lambda_i \ne 1$, and invert monotonicity ($d^d / (d + 1)^{d + 1} < \delta \lambda_i$
instead of $< (d + 1)^{d + 1} / (d + 2)^{d + 2}$).
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Matrix
open scoped Topology Matrix InnerProductSpace Polynomial

/-- **Sharp per-mode delay acceleration criterion**: for `1 ≤ d` and `c ∈ (0, 2)` with `c ≠ 1`,
`kuruklisMaxRootMod c d < |1 - c|` holds if and only if `(d : ℝ) < |1 - c| / (1 - |1 - c|)` and
`(d : ℝ) < log (c / sqrt ((1 - c)^2 + 1 - 2 |1 - c| cos φ)) / log |1 - c|` where
`φ = kuruklisAngle d |1 - c|`. -/
theorem kuruklisMaxRootMod_lt_abs_one_sub_iff {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : 0 < c) (hc2 : c < 2) (hc1 : c ≠ 1) :
    kuruklisMaxRootMod c d < |1 - c| ↔
      (d : ℝ) < |1 - c| / (1 - |1 - c|) ∧
        let φ := kuruklisAngle d |1 - c|
        (d : ℝ) <
          Real.log (c / Real.sqrt ((1 - c) ^ 2 + 1 - 2 * |1 - c| * Real.cos φ)) /
            Real.log |1 - c| := by
  set ρ : ℝ := |1 - c|; set a : ℝ := 1 / ρ
  have hρ_pos : 0 < ρ := abs_pos.mpr (sub_ne_zero.mpr hc1.symm)
  have hρ_lt_one : ρ < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt_one
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have ha_ne : a ≠ 0 := one_div_ne_zero hρ_pos.ne'
  have ha_abs : |a| = 1 / ρ := abs_of_pos (one_div_pos.mpr hρ_pos)
  have hinv_a : 1 / |a| = ρ := by rw [ha_abs, one_div_one_div]
  have hiff1 : |a| < (d + 1 : ℝ) / d ↔ (d : ℝ) < ρ / (1 - ρ) := by
    rw [ha_abs, div_lt_div_iff₀ hρ_pos hd_pos, lt_div_iff₀ h1mρ_pos]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlb : kuruklisLowerBound d a < c := by
    rw [kuruklisLowerBound_def, ha_abs, show (1 / ρ - 1) / (1 / ρ) ^ (d + 1) = (1 - ρ) * ρ ^ d by
      rw [one_div, inv_pow, pow_succ]; field_simp [hρ_pos.ne']]
    have hpow_lt : ρ ^ d < 1 := pow_lt_one₀ hρ_pos.le hρ_lt_one (by omega)
    have hle_c : 1 - ρ ≤ c := by have := le_abs_self (1 - c); dsimp [ρ] at *; linarith
    exact (by nlinarith : (1 - ρ) * ρ ^ d < 1 - ρ).trans_le hle_c
  set φ : ℝ := kuruklisAngle d ρ; set Q : ℝ := (1 - c) ^ 2 + 1 - 2 * ρ * Real.cos φ
  have hQ_pos : 0 < Q := by
    have := (sq_abs (1 - c)).symm; have := Real.cos_le_one φ; have := sq_pos_of_pos h1mρ_pos
    dsimp [Q, ρ] at *; nlinarith
  have hsqrtQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
  have hub_eq : kuruklisUpperBound d a = Real.sqrt Q * ρ ^ d := by
    rw [kuruklisUpperBound_def, hinv_a, ha_abs]
    change Real.sqrt ((1 / ρ) ^ 2 + 1 - 2 * (1 / ρ) * Real.cos φ) / (1 / ρ) ^ (d + 1) = _
    have hrad : (1 / ρ) ^ 2 + 1 - 2 * (1 / ρ) * Real.cos φ = Q / ρ ^ 2 := by
      have hsq : (1 - c) ^ 2 = ρ ^ 2 := (sq_abs (1 - c)).symm
      dsimp [Q]; rw [hsq]; field_simp [hρ_pos.ne']; ring
    rw [hrad, Real.sqrt_div hQ_pos.le, Real.sqrt_sq hρ_pos.le, one_div, inv_pow, pow_succ]
    field_simp [hρ_pos.ne']
  have hneg_log_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt_one)
  have hiff2 : c < kuruklisUpperBound d a ↔ (d : ℝ) < Real.log (c / Real.sqrt Q) / Real.log ρ := by
    rw [hub_eq, ← div_lt_iff₀' hsqrtQ_pos,
      ← Real.log_lt_log_iff (div_pos hc0 hsqrtQ_pos) (pow_pos hρ_pos d), Real.log_pow,
      show Real.log (c / Real.sqrt Q) / Real.log ρ = (-Real.log (c / Real.sqrt Q)) / (-Real.log ρ)
        by rw [neg_div_neg_eq], lt_div_iff₀ hneg_log_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmain := kuruklisMaxRootMod_lt_inv_abs_iff hd hc0 ha_ne
  rw [hinv_a] at hmain; rw [hmain, hiff1, hiff2]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hlb, h3⟩⟩

/-- At the deadbeat parameter `c = 1`, no delay `d : ℕ` can achieve a convergence factor
strictly smaller than `|1 - 1| = 0`. -/
theorem not_kuruklisMaxRootMod_lt_abs_one_sub_one {d : ℕ} :
    ¬ kuruklisMaxRootMod 1 d < |1 - (1 : ℝ)| := by
  rw [sub_self, abs_zero, not_lt]; exact kuruklisMaxRootMod_nonneg 1 d

/-! ### 3. Delay-Free (`d = 0`), Admissible Delay Range, Convergence, and Acceleration -/

section ScalarShiftBasis

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_weights_upper_unitriangular {d : ℕ}
    (W : Fin (d + 1) → Fin (d + 1) → ℝ) (hdiag : ∀ m : Fin (d + 1), W m m = 1)
    (hzero : ∀ j m : Fin (d + 1), (j : ℕ) < (m : ℕ) → W j m = 0) (x₀ : Fin (d + 1) → ℝ) :
    ∃ α : Fin (d + 1) → ℝ, ∀ m : Fin (d + 1), ∑ j : Fin (d + 1), α j * W j m = x₀ m := by
  have haux : ∀ r : ℕ, r ≤ d + 1 → ∃ α : Fin (d + 1) → ℝ,
      (∀ j : Fin (d + 1), (j : ℕ) < d + 1 - r → α j = 0) ∧
      (∀ m : Fin (d + 1), d + 1 - r ≤ (m : ℕ) → ∑ j : Fin (d + 1), α j * W j m = x₀ m) := by
    intro r; induction r with
    | zero => exact fun _ ↦ ⟨0, fun _ _ ↦ rfl, fun m hm ↦ absurd m.isLt (by omega)⟩
    | succ r ih =>
      intro hr; obtain ⟨α', hsupp, hmatch⟩ := ih (by omega)
      let m₀ : Fin (d + 1) := ⟨d - r, by omega⟩
      have hm₀_val : (m₀ : ℕ) = d - r := rfl
      let c₀ : ℝ := x₀ m₀ - ∑ j : Fin (d + 1), α' j * W j m₀
      let α : Fin (d + 1) → ℝ := fun j ↦ α' j + if j = m₀ then c₀ else 0
      refine ⟨α, fun j hj ↦ ?_, fun m hm ↦ ?_⟩
      · have hjm : j ≠ m₀ := fun h ↦ by subst h; omega
        simp only [α, hjm, ↓reduceIte, add_zero]; exact hsupp j (by omega)
      · rw [show (∑ j : Fin (d + 1), α j * W j m) =
            (∑ j : Fin (d + 1), α' j * W j m) + c₀ * W m₀ m by
          simp only [α, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
        rcases eq_or_ne m m₀ with rfl | hne
        · rw [hdiag m₀]; dsimp [c₀]; ring
        · have hne_val : (m : ℕ) ≠ d - r := fun hv ↦ hne (Fin.ext hv)
          rw [hzero m₀ m (by omega), mul_zero, add_zero]; exact hmatch m (by omega)
  obtain ⟨α, _, hmatch⟩ := haux (d + 1) le_rfl; exact ⟨α, fun m ↦ hmatch m (by omega)⟩

private lemma roots_kuruklisPoly_norm_lt_of_scalar_tendsto {c δ γ : ℝ} {d : ℕ} (hγ : 0 < γ)
    (htend : Tendsto (fun k : ℕ ↦ (γ⁻¹) ^ k *
      delayDiffTraj (Matrix.of fun _ _ : Fin 1 ↦ -c) δ d
        (fun t _ ↦ if t = 0 then 1 else 0) k 0) atTop (𝓝 0)) :
    ∀ s : ℂ, (kuruklisPoly (δ * c) d).IsRoot s → ‖s‖ < γ := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -c
  let e₀ : ℤ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
  let φ : Fin (d + 1) → ℤ → Fin 1 → ℝ := fun j t ↦ delayDiffTraj B δ d e₀ (t + (j : ℤ))
  have hφ_traj : ∀ (j : Fin (d + 1)) (k : ℤ), delayDiffTraj B δ d (φ j) k = φ j k := fun j ↦
    delayDiffTraj_unique B δ d (φ j) (φ j) (fun _ _ ↦ rfl) fun t ht ↦ by
      dsimp [φ]; rw [show t + 1 + (j : ℤ) = (t + (j : ℤ)) + 1 by omega,
        show t - (d : ℤ) + (j : ℤ) = (t + (j : ℤ)) - (d : ℤ) by omega,
        delayDiffTraj_succ B δ d e₀ (by omega)]
  have hspan_tendsto : ∀ ψ : ℤ → Fin 1 → ℝ,
      Tendsto (fun k : ℕ ↦ (γ⁻¹) ^ k * delayDiffTraj B δ d ψ k 0) atTop (𝓝 0) := fun ψ ↦ by
    let W : Fin (d + 1) → Fin (d + 1) → ℝ := fun j m ↦ φ j (-(m : ℤ)) 0
    obtain ⟨α, hα⟩ := exists_weights_upper_unitriangular W
      (fun m ↦ by dsimp [W, φ]; rw [neg_add_cancel,
        delayDiffTraj_le_zero B δ d e₀ le_rfl]; simp [e₀])
      (fun j m hlt ↦ by
        have hneg : -(m : ℤ) + (j : ℤ) < 0 := by omega
        dsimp [W, φ]; rw [delayDiffTraj_le_zero B δ d e₀ hneg.le]; simp [e₀, hneg.ne])
      (fun m ↦ ψ (-(m : ℤ)) 0)
    have hinit : (fun p : Fin (d + 1) × Fin 1 ↦ ψ (-(p.1 : ℤ)) p.2) =
        ∑ j : Fin (d + 1), α j • (fun p : Fin (d + 1) × Fin 1 ↦ φ j (-(p.1 : ℤ)) p.2) := by
      ext ⟨m, u⟩; rw [Subsingleton.elim u 0, Finset.sum_apply]
      simpa [Pi.smul_apply, smul_eq_mul, W] using (hα m).symm
    have hlin : ∀ k : ℕ, delayDiffTraj B δ d ψ k 0 =
        ∑ j : Fin (d + 1), α j * delayDiffTraj B δ d e₀ ((k : ℤ) + (j : ℤ)) 0 := fun k ↦ by
      have hlift := congr_fun (delayDiffTraj_lifted_eq B δ d ψ k) (0, 0)
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hlift; rw [hlift, hinit, mulVec_sum]
      simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlj := congr_fun (delayDiffTraj_lifted_eq B δ d (φ j) k) (0, 0)
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hlj; rw [← hlj, hφ_traj j k]
    refine (tendsto_sum_zero (Finset.univ : Finset (Fin (d + 1)))
      (f := fun j k ↦ α j * γ ^ (j : ℕ) * ((γ⁻¹) ^ (k + (j : ℕ)) *
        delayDiffTraj B δ d e₀ ((k + (j : ℕ) : ℕ) : ℤ) 0)) fun j _ ↦ by
        simpa using (htend.comp (tendsto_add_atTop_nat (j : ℕ))).const_mul
          (α j * γ ^ (j : ℕ))).congr fun k ↦ ?_
    rw [hlin k, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Nat.cast_add,
      pow_add]
    have hinv_pow : γ ^ (j : ℕ) * (γ⁻¹) ^ (j : ℕ) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hγ.ne', one_pow]
    calc _ = (γ ^ (j : ℕ) * (γ⁻¹) ^ (j : ℕ)) *
          ((γ⁻¹) ^ k * (α j * delayDiffTraj B δ d e₀ ((k : ℤ) + (j : ℤ)) 0)) := by ring
      _ = _ := by rw [hinv_pow, one_mul]
  intro s hs; by_cases hs0 : s = 0
  · subst hs0; simpa using hγ
  · have hroot : s ^ (d + 1) = s ^ d - ((δ * c : ℝ) : ℂ) := by
      linear_combination (isRoot_kuruklisPoly_iff (δ * c) d s).mp hs
    let u : ℤ → ℂ := fun t ↦ s ^ (t + (d : ℤ)).toNat
    have hu_step : ∀ t : ℤ, 0 ≤ t → u (t + 1) = u t - ((δ * c : ℝ) : ℂ) * u (t - (d : ℤ)) :=
      fun t ht ↦ by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      dsimp [u]; rw [show ((n : ℤ) + 1 + (d : ℤ)).toNat = n + (d + 1) by omega,
        show ((n : ℤ) + (d : ℤ)).toNat = n + d by omega,
        show ((n : ℤ) - (d : ℤ) + (d : ℤ)).toNat = n by omega,
        pow_add s n (d + 1), pow_add s n d, hroot]; ring
    have hproj_eq : ∀ (f : ℂ → ℝ), (∀ z w, f (z - w) = f z - f w) →
        (∀ (a : ℝ) z, f (a * z) = a * f z) → ∀ k : ℕ,
        delayDiffTraj B δ d (fun t _ ↦ f (u t)) k 0 = f (s ^ (k + d)) := fun f hf_sub hf_mul k ↦ by
      have hk := congr_fun (delayDiffTraj_unique B δ d (fun t _ ↦ f (u t)) (fun t _ ↦ f (u t))
        (fun _ _ ↦ rfl) (fun t ht ↦ by
          ext i; have hmv : ∀ g : Fin 1 → ℝ, (B *ᵥ g) i = -c * g 0 := fun g ↦ by
            simp [B, mulVec, dotProduct]
          have hf_step : f (u (t + 1)) = f (u t) - δ * c * f (u (t - d)) := by
            rw [hu_step t ht, hf_sub, hf_mul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmv, hf_step]; ring) k) 0
      simpa [u, show ((k : ℤ) + (d : ℤ)).toNat = k + d by omega] using hk
    have hsq_tend := by
      simpa using (((hspan_tendsto fun t _ ↦ (u t).re).congr fun k ↦ by
        rw [hproj_eq Complex.re (fun _ _ ↦ Complex.sub_re _ _) (fun _ _ ↦ by simp) k]).pow 2).add
        (((hspan_tendsto fun t _ ↦ (u t).im).congr fun k ↦ by
          rw [hproj_eq Complex.im (fun _ _ ↦ Complex.sub_im _ _) (fun _ _ ↦ by simp) k]).pow 2)
    have hnorm_sq_eq : ∀ k : ℕ,
        ((γ⁻¹) ^ k * (s ^ (k + d)).re) ^ 2 + ((γ⁻¹) ^ k * (s ^ (k + d)).im) ^ 2 =
          ‖s‖ ^ (2 * d) * ((‖s‖ / γ) ^ 2) ^ k := fun k ↦ by
      have hns : (s ^ (k + d)).re ^ 2 + (s ^ (k + d)).im ^ 2 = ‖s‖ ^ (2 * (k + d)) := by
        have h1 := Complex.sq_norm (s ^ (k + d))
        rw [Complex.normSq_apply, norm_pow, ← pow_mul, mul_comm _ 2] at h1; linarith
      calc _ = ((γ⁻¹) ^ k) ^ 2 * ((s ^ (k + d)).re ^ 2 + (s ^ (k + d)).im ^ 2) := by ring
        _ = ((γ⁻¹) ^ 2) ^ k * ‖s‖ ^ (2 * k + 2 * d) := by
              rw [hns, ← pow_mul, ← pow_mul, mul_comm k 2, mul_add]
        _ = ‖s‖ ^ (2 * d) * (((γ⁻¹) ^ 2) ^ k * (‖s‖ ^ 2) ^ k) := by rw [pow_add, pow_mul]; ring
        _ = _ := by congr 1; rw [← mul_pow]; congr 1; rw [div_eq_mul_inv]; ring
    have hsd_ne : ‖s‖ ^ (2 * d) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mpr hs0).ne'
    have hpow_tend : Tendsto (fun k : ℕ ↦ ((‖s‖ / γ) ^ 2) ^ k) atTop (𝓝 0) := by
      simpa [hsd_ne] using (hsq_tend.congr hnorm_sq_eq).const_mul (‖s‖ ^ (2 * d))⁻¹
    have hsq_lt : (‖s‖ / γ) ^ 2 < 1 := by
      simpa [Real.norm_of_nonneg (sq_nonneg (‖s‖ / γ))] using
        tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow_tend
    exact (div_lt_one hγ).mp ((sq_lt_one_iff₀ (div_nonneg (norm_nonneg s) hγ.le)).mp hsq_lt)

end ScalarShiftBasis

section NontrivialConsensus

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

omit [DecidableEq V] in
private lemma univ_disagreement_nonempty :
    (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty :=
  ⟨⟨0, Nat.sub_pos_of_lt Fintype.one_lt_card⟩, Finset.mem_univ _⟩

private lemma consensusDelayFactor_eq_sup'_kuruklis (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    consensusDelayFactor A δ d =
      Finset.univ.sup' univ_disagreement_nonempty fun m : Fin (Fintype.card V - 1) ↦
        kuruklisMaxRootMod
          (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d := by
  rw [consensusDelayFactor_def]; simp only [univ_disagreement_nonempty, ↓reduceDIte]
  exact Finset.sup'_congr univ_disagreement_nonempty rfl fun m _ ↦
    modeFactor_eq_kuruklisMaxRootMod A δ d m

private lemma consensusDelayFactor_lt_iff_forall (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) {R : ℝ} :
    consensusDelayFactor A δ d < R ↔ ∀ m : Fin (Fintype.card V - 1),
      kuruklisMaxRootMod (δ * ascOutLapEigenvalues A ⟨m.1 +
        1, Nat.add_lt_of_lt_sub m.isLt⟩) d < R := by
  rw [consensusDelayFactor_eq_sup'_kuruklis, Finset.sup'_lt_iff]; simp

private lemma le_consensusDelayFactor_mode (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (m : Fin (Fintype.card V - 1)) :
    kuruklisMaxRootMod (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d ≤
      consensusDelayFactor A δ d := by
  rw [consensusDelayFactor_eq_sup'_kuruklis]; exact Finset.le_sup' (fun k : Fin (Fintype.card V -
    1) ↦
    kuruklisMaxRootMod (δ * ascOutLapEigenvalues A ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩) d)
    (Finset.mem_univ m)

private lemma exists_mode_eq_consensusDelayFactor (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    ∃ m : Fin (Fintype.card V - 1),
      kuruklisMaxRootMod (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d =
        consensusDelayFactor A δ d := by
  rw [consensusDelayFactor_eq_sup'_kuruklis]; obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup'
    univ_disagreement_nonempty (fun k : Fin (Fintype.card V - 1) ↦ kuruklisMaxRootMod
      (δ * ascOutLapEigenvalues A ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩) d)
  exact ⟨m, hm.symm⟩

/-- Delay-free convergence factor formula: on a nontrivial vertex set,
`consensusDelayFactor A δ 0 = max |1 - δ * lapLambdaTwo A| |1 - δ * lapLambdaMax A|`. -/
theorem consensusDelayFactor_zero_eq (A : Matrix V V ℝ) (δ : ℝ) :
    consensusDelayFactor A δ 0 = max |1 - δ * lapLambdaTwo A| |1 - δ * lapLambdaMax A| := by
  let f : Fin (Fintype.card V - 1) → ℝ := fun m ↦
    |1 - δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩|
  have hsup : consensusDelayFactor A δ 0 = Finset.univ.sup' univ_disagreement_nonempty f := by
    rw [consensusDelayFactor_eq_sup'_kuruklis]
    exact Finset.sup'_congr univ_disagreement_nonempty rfl fun m _ ↦ kuruklisMaxRootMod_zero _
  rw [hsup]; refine le_antisymm ?_ ?_
  · refine Finset.sup'_le univ_disagreement_nonempty f fun m _ ↦ ?_
    set lam := ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
    obtain ⟨hlo, hhi⟩ := ascOutLapEigenvalues_mem_Icc A
      (i := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) (Nat.succ_pos m.1)
    change |1 - δ * lam| ≤ max |1 - δ * lapLambdaTwo A| |1 - δ * lapLambdaMax A|
    set x := 1 - δ * lam; set a := 1 - δ * lapLambdaTwo A; set b := 1 - δ * lapLambdaMax A
    rw [abs_le]
    have := le_max_left |a| |b|; have := le_max_right |a| |b|
    have := le_abs_self a; have := neg_le_abs a; have := le_abs_self b; have := neg_le_abs b
    rcases le_or_gt 0 δ with hδ | hδ
    · have : b ≤ x := by dsimp [b, x]; nlinarith
      have : x ≤ a := by dsimp [a, x]; nlinarith
      exact ⟨by linarith, by linarith⟩
    · have : a ≤ x := by dsimp [a, x]; nlinarith
      have : x ≤ b := by dsimp [b, x]; nlinarith
      exact ⟨by linarith, by linarith⟩
  · have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
    let m₂ : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
    let mN : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by omega⟩
    have hmN : f mN = |1 - δ * lapLambdaMax A| := by
      dsimp only [f]; rw [show (⟨mN.1 + 1, Nat.add_lt_of_lt_sub mN.isLt⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
          Fin.ext (by dsimp [mN]; omega), ← lapLambdaMax_def]
    exact max_le ((by dsimp only [f, m₂]; rw [lapLambdaTwo_def] :
      f m₂ = |1 - δ * lapLambdaTwo A|) ▸ Finset.le_sup' f (Finset.mem_univ m₂))
      (hmN ▸ Finset.le_sup' f (Finset.mem_univ mN))

/-- Small-stepsize simplification: for `0 < δ ≤ 1 / lapLambdaMax A` on a connected undirected
weighted graph, `consensusDelayFactor A δ 0 = 1 - δ * lapLambdaTwo A`. -/
theorem consensusDelayFactor_zero_of_le_inv_lapLambdaMax {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / lapLambdaMax A) :
    consensusDelayFactor A δ 0 = 1 - δ * lapLambdaTwo A := by
  have hlam2_pos : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hlam2_le : lapLambdaTwo A ≤ lapLambdaMax A := lapLambdaTwo_le_lapLambdaMax A
  have hmul_le : δ * lapLambdaMax A ≤ 1 := (le_div_iff₀ (hlam2_pos.trans_le hlam2_le)).mp hδ1
  have hmul2_le : δ * lapLambdaTwo A ≤ δ * lapLambdaMax A :=
    mul_le_mul_of_nonneg_left hlam2_le hδ0.le
  rw [consensusDelayFactor_zero_eq, abs_of_nonneg (by linarith : 0 ≤ 1 - δ * lapLambdaTwo A),
    abs_of_nonneg (by linarith : 0 ≤ 1 - δ * lapLambdaMax A), max_eq_left (by linarith)]

private lemma disagreement_norm_sq_eq {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (δ : ℝ) (d : ℕ) (r : V → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (fun v ↦ consensusDelayTraj A δ d r k v - (∑ w, r w) / Fintype.card V)‖ ^ 2 =
      ∑ m : Fin (Fintype.card V - 1), (consensusDelayTraj A δ d r k ⬝ᵥ
        ⇑(consensusEigenbasis A hA ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) ^ 2 := by
  let B := consensusEigenbasis A hA
  let idx : Fin (Fintype.card V - 1) → Fin (Fintype.card V) :=
    fun m ↦ ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  have hidx_inj : Function.Injective idx := fun m₁ m₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [idx] at this; omega)
  let c : Fin (Fintype.card V - 1) → ℝ := fun m ↦ consensusDelayTraj A δ d r k ⬝ᵥ ⇑(B (idx m))
  let errLp : EuclideanSpace ℝ V :=
    WithLp.toLp 2 (fun v ↦ consensusDelayTraj A δ d r k v - (∑ w, r w) / Fintype.card V)
  have herr_sum : errLp = ∑ m : Fin (Fintype.card V - 1), c m • B (idx m) := by
    apply PiLp.ext; intro v
    have hexp := congr_fun (consensusDelayTraj_modal_expansion A hA δ d r (Int.natCast_nonneg k)) v
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply] at hexp ⊢; dsimp [errLp, c, B, idx]; linarith
  have horth : ∀ i j : Fin (Fintype.card V - 1), ⟪B (idx i), B (idx j)⟫_ℝ = if i =
    j then 1 else 0 :=
    fun i j ↦ by
      rw [orthonormal_iff_ite.mp B.orthonormal (idx i) (idx j)]
      by_cases hij : i = j <;> simp [hij, hidx_inj.eq_iff]
  change ‖errLp‖ ^ 2 = ∑ m, c m ^ 2
  rw [← real_inner_self_eq_norm_sq, herr_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; have hterm : ∀ j : Fin (Fintype.card V - 1),
      ⟪c i • B (idx i), c j • B (idx j)⟫_ℝ = if i = j then c i ^ 2 else 0 := fun j ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, horth i j]; by_cases hij : i =
      j <;> simp [hij, sq]
  simp_rw [hterm]; simp

/-- Exact Euclidean contraction of the disagreement error in the delay-free (`d = 0`) case:
for every `k : ℕ`, `‖x(k) - avg‖₂ ≤ (consensusDelayFactor A δ 0) ^ k * ‖r - avg‖₂`. -/
theorem consensusDelayTraj_zero_norm_le {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (δ : ℝ) (r : V → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (fun v ↦ consensusDelayTraj A δ 0 r k v - (∑ w, r w) / Fintype.card V)‖ ≤
      consensusDelayFactor A δ 0 ^ k *
        ‖WithLp.toLp 2 (fun v ↦ r v - (∑ w, r w) / Fintype.card V)‖ := by
  let B := consensusEigenbasis A hA
  let idx : Fin (Fintype.card V - 1) → Fin (Fintype.card V) :=
    fun m ↦ ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  have hc_pow : ∀ (m : Fin (Fintype.card V - 1)) (n : ℕ), consensusDelayTraj A δ 0 r n ⬝ᵥ
      ⇑(B (idx m)) = (1 - δ * ascOutLapEigenvalues A (idx m)) ^ n * (r ⬝ᵥ ⇑(B (idx m))) := by
    intro m n; induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, dotProduct_consensusDelayTraj_eigenbasis_succ A hA δ 0 r
        (idx m) (Int.natCast_nonneg n), Nat.cast_zero, sub_zero, ih, pow_succ']; ring
  refine le_of_sq_le_sq ?_
    (mul_nonneg (pow_nonneg (consensusDelayFactor_nonneg A δ 0) k) (norm_nonneg _))
  rw [mul_pow, disagreement_norm_sq_eq hA δ 0 r k, show ‖WithLp.toLp 2 (fun v ↦
      r v - (∑ w, r w) / Fintype.card V)‖ ^ 2 = ∑ m : Fin (Fintype.card V - 1),
      (r ⬝ᵥ ⇑(B (idx m))) ^ 2 by simpa [B, idx] using disagreement_norm_sq_eq hA δ 0 r 0,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  change (consensusDelayTraj A δ 0 r k ⬝ᵥ ⇑(B (idx m))) ^ 2 ≤
    (consensusDelayFactor A δ 0 ^ k) ^ 2 * (r ⬝ᵥ ⇑(B (idx m))) ^ 2
  rw [hc_pow m k, mul_pow, ← pow_mul, ← pow_mul, show (1 - δ * ascOutLapEigenvalues A (idx m)) ^
      (k * 2) = |1 - δ * ascOutLapEigenvalues A (idx m)| ^ (k * 2) by
    rw [mul_comm k 2, pow_mul, pow_mul, sq_abs]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [idx] using le_consensusDelayFactor_mode A δ 0 m) (k * 2)) (sq_nonneg _)

/-- **Sharp admissible delay stability criterion**: for a connected undirected weighted graph on a
nontrivial vertex set, `0 < δ`, and `d : ℕ`, `consensusDelayFactor A δ d < 1` holds if and only if
`δ < 2 / lapLambdaMax A` when `d = 0` and `δ * lapLambdaMax A < 2 * sin (π / (4d + 2))` when
`1 ≤ d`. -/
theorem consensusDelayFactor_lt_one_iff {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    consensusDelayFactor A δ d < 1 ↔ if d = 0 then δ < 2 / lapLambdaMax A
      else δ * lapLambdaMax A < 2 * Real.sin (Real.pi / (4 * d + 2)) := by
  have hlam2_pos : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hlam2_le : lapLambdaTwo A ≤ lapLambdaMax A := lapLambdaTwo_le_lapLambdaMax A
  have hlamN_pos : 0 < lapLambdaMax A := hlam2_pos.trans_le hlam2_le
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte, consensusDelayFactor_zero_eq, max_lt_iff, abs_lt, lt_div_iff₀ hlamN_pos]
    refine ⟨fun ⟨_, hN_lo, _⟩ ↦ by linarith, fun hN ↦ ?_⟩
    have : 0 < δ * lapLambdaTwo A := mul_pos hδ hlam2_pos
    have : δ * lapLambdaTwo A ≤ δ * lapLambdaMax A := mul_le_mul_of_nonneg_left hlam2_le hδ.le
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [hd, ↓reduceIte]; have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    rw [consensusDelayFactor_lt_iff_forall]; constructor
    · intro hall; have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
      let mN : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by omega⟩
      have hmN : ascOutLapEigenvalues A ⟨mN.1 + 1, Nat.add_lt_of_lt_sub mN.isLt⟩ =
          lapLambdaMax A := by rw [lapLambdaMax_def]; congr 1; exact Fin.ext (by dsimp [mN]; omega)
      have hlt := hall mN
      rwa [hmN, kuruklisMaxRootMod_lt_iff,
        kuruklis_roots_norm_lt_one_iff hd1 (mul_pos hδ hlamN_pos)] at hlt
    · intro hsin m
      obtain ⟨hlo, hhi⟩ := ascOutLapEigenvalues_mem_Icc A
        (i := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) (Nat.succ_pos m.1)
      rw [kuruklisMaxRootMod_lt_iff,
        kuruklis_roots_norm_lt_one_iff hd1 (mul_pos hδ (hlam2_pos.trans_le hlo))]
      exact (mul_le_mul_of_nonneg_left hhi hδ.le).trans_lt hsin

/-- **Repaired arcsin delay-bound equivalence**: for `1 ≤ d` and `0 < δ`, the unit-disk condition
`δ * lapLambdaMax A < 2 * sin (π / (4d + 2))` holds if and only if `δ * lapLambdaMax A < 2` and
`(d : ℝ) < (π / (2 * arcsin (δ * lapLambdaMax A / 2)) - 1) / 2`. -/
theorem mul_lapLambdaMax_lt_two_mul_sin_iff {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d) :
    δ * lapLambdaMax A < 2 * Real.sin (Real.pi / (4 * d + 2)) ↔
      δ * lapLambdaMax A < 2 ∧
        (d : ℝ) < (Real.pi / (2 * Real.arcsin (δ * lapLambdaMax A / 2)) - 1) / 2 := by
  set c := δ * lapLambdaMax A; set θ := Real.pi / (4 * (d : ℝ) + 2)
  have hc_pos : 0 < c :=
    mul_pos hδ ((lapLambdaTwo_pos hA).trans_le (lapLambdaTwo_le_lapLambdaMax A))
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < 4 * (d : ℝ) + 2 := by positivity
  have hθ_lt : θ < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hθ_Icc : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [div_pos Real.pi_pos hden_pos, Real.pi_pos], hθ_lt.le⟩
  have hsin_lt_one : Real.sin θ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin hθ_Icc ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ_lt
  have harcsin_pos : 0 < Real.arcsin (c / 2) := Real.arcsin_pos.mpr (half_pos hc_pos)
  constructor
  · intro hlt; refine ⟨by linarith, ?_⟩
    have hmul := (lt_div_iff₀ hden_pos).mp (by
      rw [← Real.strictMonoOn_sin.lt_iff_lt (Real.arcsin_mem_Icc _) hθ_Icc,
        Real.sin_arcsin (by linarith) (by linarith)]; linarith : Real.arcsin (c / 2) < θ)
    have hdiv : 2 * (d : ℝ) + 1 < Real.pi / (2 * Real.arcsin (c / 2)) := by
      rw [lt_div_iff₀ (mul_pos zero_lt_two harcsin_pos)]; linarith
    linarith
  · rintro ⟨hc_lt_two, hd_lt⟩
    have hmul := (lt_div_iff₀ (mul_pos zero_lt_two harcsin_pos)).mp
      (by linarith : 2 * (d : ℝ) + 1 < Real.pi / (2 * Real.arcsin (c / 2)))
    have hsin_lt : c / 2 < Real.sin θ := by
      rw [← Real.sin_arcsin (by linarith : -1 ≤ c / 2) (by linarith : c / 2 ≤ 1)]
      exact Real.strictMonoOn_sin (Real.arcsin_mem_Icc _) hθ_Icc
        (by dsimp [θ]; rw [lt_div_iff₀ hden_pos]; linarith)
    linarith

/-- **Exponential Euclidean decay bound**: for every `γ > consensusDelayFactor A δ d`, there exists
`C > 0` such that `‖x(k) - avg‖₂ ≤ C * γ ^ k * ‖r - avg‖₂` for all `r : V → ℝ` and `k : ℕ`. -/
theorem consensusDelayTraj_norm_bound_of_gt_factor {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) {γ : ℝ}
    (hγ : consensusDelayFactor A δ d < γ) :
    ∃ C > 0, ∀ (r : V → ℝ) (k : ℕ),
      ‖WithLp.toLp 2 (fun v ↦ consensusDelayTraj A δ d r k v - (∑ w, r w) / Fintype.card V)‖ ≤
        C * γ ^ k * ‖WithLp.toLp 2 (fun v ↦ r v - (∑ w, r w) / Fintype.card V)‖ := by
  open scoped Matrix.Norms.Frobenius in
  let W := Fin (Fintype.card V - 1)
  have : Nonempty W := ⟨⟨0, Nat.sub_pos_of_lt Fintype.one_lt_card⟩⟩
  have : Nonempty (Fin (d + 1) × W) := ⟨(0, Classical.arbitrary W)⟩
  let M := delayCompanionMatrix (-disagreementLaplacian A) δ d; let Mℂ := M.map Complex.ofRealHom
  have hgr_eq : gelfandRadius Mℂ = consensusDelayFactor A δ d := by
    rw [← delayAsympFactor_neg_disagreementLaplacian, delayAsympFactor_def,
      spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg Mℂ)]
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Mℂ (hgr_eq ▸ hγ)
  refine ⟨C, hC, fun r k ↦ ?_⟩
  let B := consensusEigenbasis A hA
  let idx : W → Fin (Fintype.card V) := fun m ↦ ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  let ψz : ℤ → W → ℝ := fun t ↦ if t = 0 then fun m ↦ r ⬝ᵥ ⇑(B (idx m)) else 0
  have hz_eq : ∀ (m : W) (t : ℤ), consensusDelayTraj A δ d r t ⬝ᵥ ⇑(B (idx m)) =
      delayDiffTraj (-disagreementLaplacian A) δ d ψz t m := fun m t ↦ by
    refine congr_fun (delayDiffTraj_unique (-disagreementLaplacian A) δ d ψz
      (fun s m' ↦ consensusDelayTraj A δ d r s ⬝ᵥ ⇑(B (idx m'))) (fun s hs ↦ ?_)
      (fun s hs ↦ ?_) t).symm m
    · ext m'; rcases hs.lt_or_eq with hlt | rfl
      · simp [ψz, hlt, hlt.ne]
      · simp [ψz]
    · ext m'; rw [dotProduct_consensusDelayTraj_eigenbasis_succ A hA δ d r (idx m') hs]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mulVec, Pi.neg_apply,
        disagreementLaplacian_def, mulVec_diagonal, idx]; ring
  let x₀ : Fin (d + 1) × W → ℝ := fun p ↦ ψz (-(p.1 : ℤ)) p.2
  have hx₀_norm : ‖WithLp.toLp 2 x₀‖ =
      ‖WithLp.toLp 2 (fun v ↦ r v - (∑ w, r w) / Fintype.card V)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h0 := disagreement_norm_sq_eq hA δ d r 0; simp only [Nat.cast_zero,
      consensusDelayTraj_zero] at h0
    rw [EuclideanSpace.norm_sq_eq, h0, Fintype.sum_prod_type,
      Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (fun h0' ↦ absurd (Finset.mem_univ 0) h0')]
    · exact Finset.sum_congr rfl fun m _ ↦ by simp [x₀, ψz, B, idx, Real.norm_eq_abs, sq_abs]
    · exact Finset.sum_eq_zero fun m _ ↦ by
        have hj_val : (j : ℕ) ≠ 0 := fun hv ↦ hj (Fin.ext hv)
        have hne : -((j : ℕ) : ℤ) ≠ 0 := by omega
        simp only [x₀, ψz, hne, ↓reduceIte, Pi.zero_apply, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hstep_le : ‖WithLp.toLp 2 (fun v ↦
      consensusDelayTraj A δ d r k v - (∑ w, r w) / Fintype.card V)‖ ≤
      ‖WithLp.toLp 2 ((M ^ k) *ᵥ x₀)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [disagreement_norm_sq_eq hA δ d r k, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j : Fin (d + 1) ↦ ∑ m : W, ‖((M ^ k) *ᵥ x₀) (j, m)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlift := congr_fun (delayDiffTraj_lifted_eq (-disagreementLaplacian A) δ d ψz k) (0, m)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hlift
    change (consensusDelayTraj A δ d r k ⬝ᵥ ⇑(B (idx m))) ^ 2 = ‖((M ^ k) *ᵥ x₀) (0, m)‖ ^ 2
    rw [hz_eq m k, hlift, Real.norm_eq_abs, sq_abs]
  have hmv_le : ‖WithLp.toLp 2 ((M ^ k) *ᵥ x₀)‖ ≤ ‖M ^ k‖ * ‖WithLp.toLp 2 x₀‖ := by
    rw [← frobenius_norm_replicateCol (ι := Unit) ((M ^ k) *ᵥ x₀),
      ← frobenius_norm_replicateCol (ι := Unit) x₀, ← show (M ^ k) * replicateCol Unit x₀ =
        replicateCol Unit ((M ^ k) *ᵥ x₀) by ext p u; simp [mulVec, dotProduct, Matrix.mul_apply]]
    exact frobenius_norm_mul (M ^ k) (replicateCol Unit x₀)
  refine hstep_le.trans (hmv_le.trans (hx₀_norm ▸ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  have hmap : Mℂ ^ k = (M ^ k).map Complex.ofRealHom := by
    simpa [Mℂ] using (map_pow Complex.ofRealHom.mapMatrix M k).symm
  rw [← frobenius_norm_map_eq (M ^ k) Complex.ofRealHom Complex.norm_real, ← hmap]; exact hpow k

private lemma scalar_mode_traj_eq {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (δ : ℝ) (d : ℕ) (m : Fin (Fintype.card V - 1)) (k : ℕ) :
    consensusDelayTraj A δ d ⇑(consensusEigenbasis A hA ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) k ⬝ᵥ
        ⇑(consensusEigenbasis A hA ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) =
      delayDiffTraj (Matrix.of fun _ _ : Fin 1 ↦
          -ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) δ d
        (fun t _ ↦ if t = 0 then 1 else 0) k 0 := by
  let m' : Fin (Fintype.card V) := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  have hsc := dotProduct_consensusDelayTraj_eq_scalar_delayDiffTraj A hA δ d
    ⇑(consensusEigenbasis A hA m') m' k
  rw [consensusEigenbasis_dotProduct_self A hA m'] at hsc; exact hsc

/-- **Sharpness of `consensusDelayFactor` on zero-history consensus trajectories**: for any rate
`0 ≤ γ < consensusDelayFactor A δ d`, there exists an initial state `r : V → ℝ` whose disagreement
error is not `O(γ^k)`. -/
theorem exists_not_norm_bound_consensusDelayTraj_of_lt_factor {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < consensusDelayFactor A δ d) :
    ∃ r : V → ℝ, ¬ ∃ C > 0, ∀ k : ℕ,
      ‖WithLp.toLp 2 (fun v ↦ consensusDelayTraj A δ d r k v - (∑ w, r w) / Fintype.card V)‖ ≤
        C * γ ^ k := by
  obtain ⟨m, hm_eq⟩ := exists_mode_eq_consensusDelayFactor A δ d
  let m' : Fin (Fintype.card V) := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  let r : V → ℝ := ⇑(consensusEigenbasis A hA m')
  refine ⟨r, ?_⟩; rintro ⟨C, _, hbound⟩
  have hsum_r : ∑ w, r w = 0 := consensusEigenbasis_orth_one A hA (Nat.succ_pos m.1)
  set γ' : ℝ := (γ + consensusDelayFactor A δ d) / 2
  have hγ'_gt : γ < γ' := by dsimp [γ']; linarith
  have hγ'_lt : γ' < consensusDelayFactor A δ d := by dsimp [γ']; linarith
  have hγ'_pos : 0 < γ' := hγ0.trans_lt hγ'_gt
  have hcoord_le : ∀ k : ℕ, |delayDiffTraj (Matrix.of fun _ _ : Fin 1 ↦ -ascOutLapEigenvalues A m')
      δ d (fun t _ ↦ if t = 0 then 1 else 0) k 0| ≤ C * γ ^ k := fun k ↦ by
    have hsq := disagreement_norm_sq_eq hA δ d r k; rw [hsum_r, zero_div] at hsq
    have hle_sum : |consensusDelayTraj A δ d r k ⬝ᵥ r| ^ 2 ≤
        ‖WithLp.toLp 2 (fun v ↦ consensusDelayTraj A δ d r k v - 0)‖ ^ 2 := by
      rw [sq_abs, hsq]; exact Finset.single_le_sum (f := fun j : Fin (Fintype.card V - 1) ↦
        (consensusDelayTraj A δ d r k ⬝ᵥ ⇑(consensusEigenbasis A hA
          ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
    rw [← scalar_mode_traj_eq hA δ d m k]
    exact (le_of_sq_le_sq hle_sum (norm_nonneg _)).trans (by simpa [hsum_r] using hbound k)
  have htend0 : Tendsto (fun k : ℕ ↦ (γ'⁻¹) ^ k * delayDiffTraj (Matrix.of fun _ _ : Fin 1 ↦
      -ascOutLapEigenvalues A m') δ d (fun t _ ↦ if t = 0 then 1 else 0) k 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hγ0 hγ'_pos.le) ((div_lt_one hγ'_pos).mpr hγ'_gt)).const_mul C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hγ'_pos) k)]
    calc _ ≤ (γ'⁻¹) ^ k * (C * γ ^ k) :=
          mul_le_mul_of_nonneg_left (hcoord_le k) (pow_nonneg (inv_nonneg.mpr hγ'_pos.le) k)
      _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring
  have hmod_le : kuruklisMaxRootMod (δ * ascOutLapEigenvalues A m') d ≤ γ' :=
    kuruklisMaxRootMod_le_iff.mpr fun s hs ↦
      (roots_kuruklisPoly_norm_lt_of_scalar_tendsto hγ'_pos htend0 s hs).le
  rw [hm_eq] at hmod_le; linarith

/-- If `consensusDelayFactor A δ d < 1`, then for every initial state `r : V → ℝ` and vertex
`v : V`, `consensusDelayTraj A δ d r k v` converges to `(∑ w, r w) / Fintype.card V` as `k → ∞`. -/
theorem consensusDelayTraj_tendsto_of_consensusDelayFactor_lt_one {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} {d : ℕ}
    (hfac : consensusDelayFactor A δ d < 1) (r : V → ℝ) (v : V) :
    Tendsto (fun k : ℕ ↦ consensusDelayTraj A δ d r k v) atTop
      (𝓝 ((∑ w, r w) / Fintype.card V)) := by
  set γ := (consensusDelayFactor A δ d + 1) / 2
  have hγ_gt : consensusDelayFactor A δ d < γ := by dsimp [γ]; linarith
  obtain ⟨C, _, hbound⟩ := consensusDelayTraj_norm_bound_of_gt_factor hA δ d hγ_gt
  let R₀ := ‖WithLp.toLp 2 (fun w ↦ r w - (∑ u, r u) / Fintype.card V)‖
  have hpow0 : Tendsto (fun k : ℕ ↦ C * γ ^ k * R₀) atTop (𝓝 0) := by
    simpa [mul_assoc] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      ((consensusDelayFactor_nonneg A δ d).trans hγ_gt.le) (by dsimp [γ]; linarith)).const_mul
      C).mul_const R₀
  simpa using (squeeze_zero_norm (fun k : ℕ ↦ (PiLp.norm_apply_le
    (WithLp.toLp 2 (fun w ↦ consensusDelayTraj A δ d r k w - (∑ u, r u) / Fintype.card V))
    v).trans (hbound r k)) hpow0).add_const ((∑ w, r w) / Fintype.card V)

/-- Delay-free average consensus convergence: for `0 < δ < 2 / lapLambdaMax A` on a connected
undirected weighted graph, `consensusDelayTraj A δ 0 r k v` converges to
`(∑ w, r w) / Fintype.card V` as `k → ∞`. -/
theorem consensusDelayTraj_zero_tendsto {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2 / lapLambdaMax A) (r : V → ℝ) (v : V) :
    Tendsto (fun k : ℕ ↦ consensusDelayTraj A δ 0 r k v) atTop
      (𝓝 ((∑ w, r w) / Fintype.card V)) :=
  consensusDelayTraj_tendsto_of_consensusDelayFactor_lt_one hA
    ((consensusDelayFactor_lt_one_iff hA hδ0 0).mpr hδ2) r v

/-- **Asymptotic average consensus equivalence**: every initial state `r : V → ℝ` converges
pointwise under `consensusDelayTraj A δ d` to its vertex average if and only if
`consensusDelayFactor A δ d < 1`. -/
theorem consensusDelayTraj_tendsto_iff_consensusDelayFactor_lt_one {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) :
    (∀ (r : V → ℝ) (v : V), Tendsto (fun k : ℕ ↦ consensusDelayTraj A δ d r k v) atTop
      (𝓝 ((∑ w, r w) / Fintype.card V))) ↔ consensusDelayFactor A δ d < 1 := by
  refine ⟨fun hall ↦ ?_, fun hlt r v ↦
    consensusDelayTraj_tendsto_of_consensusDelayFactor_lt_one hA hlt r v⟩
  rw [consensusDelayFactor_lt_iff_forall]; intro m
  let m' : Fin (Fintype.card V) := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  let r : V → ℝ := ⇑(consensusEigenbasis A hA m')
  have hsum_r : ∑ w, r w = 0 := consensusEigenbasis_orth_one A hA (Nat.succ_pos m.1)
  have hpi : Tendsto (fun k : ℕ ↦ consensusDelayTraj A δ d r k) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun v ↦ by simpa [hsum_r] using hall r v
  have hcont : Continuous (fun x : V → ℝ ↦ x ⬝ᵥ r) := by simp only [dotProduct]; fun_prop
  have hsc_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ)⁻¹ ^ k *
      delayDiffTraj (Matrix.of fun _ _ : Fin 1 ↦ -ascOutLapEigenvalues A m') δ d
        (fun t _ ↦ if t = 0 then 1 else 0) k 0) atTop (𝓝 0) :=
    ((by simpa [Function.comp_def] using (hcont.tendsto 0).comp hpi :
      Tendsto (fun k : ℕ ↦ consensusDelayTraj A δ d r k ⬝ᵥ r) atTop (𝓝 0))).congr fun k ↦ by
      simpa using scalar_mode_traj_eq hA δ d m k
  exact kuruklisMaxRootMod_lt_iff.mpr
    (roots_kuruklisPoly_norm_lt_of_scalar_tendsto zero_lt_one hsc_tend)

/-- **Full bidirectional trajectory stability theorem**: for `0 < δ` and `d : ℕ` on a connected
undirected weighted graph over `[Nontrivial V]`, every initial state converges to its vertex
average iff `δ < 2 / lapLambdaMax A` (`d = 0`) or `δ * lapLambdaMax A < 2 * sin (π / (4d + 2))`
(`1 ≤ d`). -/
theorem consensusDelayTraj_tendsto_iff {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    (∀ (r : V → ℝ) (v : V), Tendsto (fun k : ℕ ↦ consensusDelayTraj A δ d r k v) atTop
      (𝓝 ((∑ w, r w) / Fintype.card V))) ↔
      if d = 0 then δ < 2 / lapLambdaMax A
      else δ * lapLambdaMax A < 2 * Real.sin (Real.pi / (4 * d + 2)) :=
  (consensusDelayTraj_tendsto_iff_consensusDelayFactor_lt_one hA δ d).trans
    (consensusDelayFactor_lt_one_iff hA hδ d)

/-- **Instability beyond the admissible delay bound**: for `1 ≤ d`, `0 < δ`, and
`2 * sin (π / (4d + 2)) ≤ δ * lapLambdaMax A`, some initial state `r : V → ℝ` and vertex `v : V`
fail to converge to the vertex average. -/
theorem exists_not_tendsto_consensusDelayTraj_of_sin_le {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d)
    (hle : 2 * Real.sin (Real.pi / (4 * d + 2)) ≤ δ * lapLambdaMax A) :
    ∃ (r : V → ℝ) (v : V), ¬ Tendsto (fun k : ℕ ↦ consensusDelayTraj A δ d r k v) atTop
      (𝓝 ((∑ w, r w) / Fintype.card V)) := by
  by_contra hnot; push Not at hnot
  have hlt := (consensusDelayTraj_tendsto_iff hA hδ d).mp hnot
  have hd0 : d ≠ 0 := by omega
  simp only [hd0, ↓reduceIte] at hlt; linarith

/-! ### 4. Graph-Level Delay Acceleration and Subcritical Monotonicity -/

/-- Exact graph-level criterion for delay `d : ℕ` to achieve a strictly smaller disagreement
convergence factor than the delay-free (`d = 0`) consensus algorithm. -/
theorem consensusDelayFactor_lt_zero_iff (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    consensusDelayFactor A δ d < consensusDelayFactor A δ 0 ↔
      ∀ m : Fin (Fintype.card V - 1), kuruklisMaxRootMod
        (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d <
        max |1 - δ * lapLambdaTwo A| |1 - δ * lapLambdaMax A| := by
  rw [consensusDelayFactor_zero_eq, consensusDelayFactor_lt_iff_forall]

/-- **Global graph delay-acceleration theorem**: for `1 ≤ d` and `0 < δ < 2 / lapLambdaMax A` on a
connected undirected weighted graph, if every disagreement mode `m` has `δ * λ_{m+1} ≠ 1` and
satisfies the Kuruklis log-angle delay bound, then
`consensusDelayFactor A δ d < consensusDelayFactor A δ 0` and `consensusDelayFactor A δ 0 < 1`. -/
theorem consensusDelayFactor_lt_zero_of_mode_bounds {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2 / lapLambdaMax A)
    {d : ℕ} (hd : 1 ≤ d)
    (hmodes : ∀ m : Fin (Fintype.card V - 1),
      let c := δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩
      c ≠ 1 ∧ (d : ℝ) < |1 - c| / (1 - |1 - c|) ∧
        (d : ℝ) < Real.log (c / Real.sqrt ((1 - c) ^ 2 + 1 -
          2 * |1 - c| * Real.cos (kuruklisAngle d |1 - c|))) / Real.log |1 - c|) :
    consensusDelayFactor A δ d < consensusDelayFactor A δ 0 ∧ consensusDelayFactor A δ 0 < 1 := by
  have hlam2_pos : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hlamN_pos : 0 < lapLambdaMax A := hlam2_pos.trans_le (lapLambdaTwo_le_lapLambdaMax A)
  refine ⟨(consensusDelayFactor_lt_iff_forall A δ d).mpr fun m ↦ ?_, by
    simpa using (consensusDelayFactor_lt_one_iff hA hδ0 0).mpr hδ2⟩
  obtain ⟨hlo, hhi⟩ := ascOutLapEigenvalues_mem_Icc A
    (i := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) (Nat.succ_pos m.1)
  obtain ⟨hc1, hb1, hb2⟩ := hmodes m
  exact ((kuruklisMaxRootMod_lt_abs_one_sub_iff hd (mul_pos hδ0 (hlam2_pos.trans_le hlo))
    ((mul_le_mul_of_nonneg_left hhi hδ0.le).trans_lt ((lt_div_iff₀ hlamN_pos).mp hδ2)) hc1).mpr
    ⟨hb1, hb2⟩).trans_le (by simpa using le_consensusDelayFactor_mode A δ 0 m)
/-- Closed-form subcritical factor evaluation: for `1 ≤ d`, `0 < δ`, and
`δ * lapLambdaMax A ≤ kuruklisCrit d`,
`consensusDelayFactor A δ d = kuruklisMaxRootMod (δ * lapLambdaTwo A) d`. -/
theorem consensusDelayFactor_eq_of_le_kuruklisCrit {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d)
    (hcrit : δ * lapLambdaMax A ≤ kuruklisCrit d) :
    consensusDelayFactor A δ d = kuruklisMaxRootMod (δ * lapLambdaTwo A) d := by
  refine le_antisymm ?_ (by simpa [lapLambdaTwo_def] using
    le_consensusDelayFactor_mode A δ d ⟨0, Nat.sub_pos_of_lt Fintype.one_lt_card⟩)
  rw [consensusDelayFactor_eq_sup'_kuruklis]; refine Finset.sup'_le _ _ fun m _ ↦ ?_
  obtain ⟨hlo, hhi⟩ := ascOutLapEigenvalues_mem_Icc A
    (i := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) (Nat.succ_pos m.1)
  exact (kuruklisMaxRootMod_strictAntiOn hd).antitoneOn
    ⟨mul_pos hδ (lapLambdaTwo_pos hA),
      (mul_le_mul_of_nonneg_left (lapLambdaTwo_le_lapLambdaMax A) hδ.le).trans hcrit⟩
    ⟨mul_pos hδ ((lapLambdaTwo_pos hA).trans_le hlo),
      (mul_le_mul_of_nonneg_left hhi hδ.le).trans hcrit⟩ (mul_le_mul_of_nonneg_left hlo hδ.le)
/-- **Subcritical delay-monotonicity theorem**: for `1 ≤ d`, `0 < δ`, and
`δ * lapLambdaMax A < kuruklisCrit (d + 1)`, increasing delay from `d` to `d + 1` strictly
decreases the disagreement convergence factor:
`consensusDelayFactor A δ (d + 1) < consensusDelayFactor A δ d`. -/
theorem consensusDelayFactor_succ_lt_of_lt_kuruklisCrit {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d)
    (hcrit : δ * lapLambdaMax A < kuruklisCrit (d + 1)) :
    consensusDelayFactor A δ (d + 1) < consensusDelayFactor A δ d := by
  rw [consensusDelayFactor_lt_iff_forall]; intro m
  obtain ⟨hlo, hhi⟩ := ascOutLapEigenvalues_mem_Icc A
    (i := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) (Nat.succ_pos m.1)
  exact (kuruklisMaxRootMod_strictAnti_delay hd (mul_pos hδ ((lapLambdaTwo_pos hA).trans_le hlo))
    ((mul_le_mul_of_nonneg_left hhi hδ.le).trans_lt hcrit)).trans_le
    (le_consensusDelayFactor_mode A δ d m)
end NontrivialConsensus
/-! ### 5. Concrete Graph Witnesses on $K_2$ -/
section CompleteGraphTwoWitnesses
private lemma completeGraph_two_consensusDelayFactor_eq (δ : ℝ) (d : ℕ) :
    consensusDelayFactor ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) δ d =
      kuruklisMaxRootMod (2 * δ) d := by
  let A₂ := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
  rw [consensusDelayFactor_eq_sup'_kuruklis]
  let m₀ : Fin (Fintype.card (Fin 2) - 1) := ⟨0, by decide⟩
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2) - 1))) = {m₀} := by
    ext m; fin_cases m; rfl
  have hlam : ascOutLapEigenvalues A₂ ⟨m₀.1 + 1, Nat.add_lt_of_lt_sub m₀.isLt⟩ = 2 := by
    rw [show (⟨m₀.1 + 1, Nat.add_lt_of_lt_sub m₀.isLt⟩ : Fin (Fintype.card (Fin 2))) =
      ⟨1, by decide⟩ from rfl, ← lapLambdaTwo_def]; exact completeGraph_two_adjMatrix_lapLambdaTwo
  rw [Finset.sup'_congr univ_disagreement_nonempty huniv fun _ _ ↦ rfl, Finset.sup'_singleton,
    hlam, mul_comm]
/-- **Concrete delay-acceleration and convergence witness on $K_2$**: for stepsize `δ = 1 / 10`
and delay `d = 1`, `consensusDelayFactor A (1 / 10) 1 < consensusDelayFactor A (1 / 10) 0 < 1`,
and every initial state converges to the two-agent average `(r 0 + r 1) / 2`. -/
theorem completeGraph_two_delay_acceleration_witness :
    let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    consensusDelayFactor A (1 / 10) 1 < consensusDelayFactor A (1 / 10) 0 ∧
      consensusDelayFactor A (1 / 10) 0 < 1 ∧ ∀ (r : Fin 2 → ℝ) (v : Fin 2),
        Tendsto (fun k : ℕ ↦ consensusDelayTraj A (1 / 10) 1 r k v) atTop
          (𝓝 ((∑ w, r w) / Fintype.card (Fin 2))) := by
  dsimp only; let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
  have hf0 : consensusDelayFactor A (1 / 10) 0 = 4 / 5 := by
    rw [completeGraph_two_consensusDelayFactor_eq, kuruklisMaxRootMod_zero]; norm_num
  have hf1 : consensusDelayFactor A (1 / 10) 1 = (1 + Real.sqrt (1 / 5)) / 2 := by
    rw [completeGraph_two_consensusDelayFactor_eq, kuruklisMaxRootMod_one_eq]
    simp only [show (2 * (1 / 10) : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]; congr 2; norm_num
  have hlt10 : consensusDelayFactor A (1 / 10) 1 < consensusDelayFactor A (1 / 10) 0 := by
    have : Real.sqrt (1 / 5 : ℝ) < 3 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hf1, hf0]; linarith
  have hlt01 : consensusDelayFactor A (1 / 10) 0 < 1 := by rw [hf0]; norm_num
  exact ⟨hlt10, hlt01, fun r v ↦ consensusDelayTraj_tendsto_of_consensusDelayFactor_lt_one
    completeGraph_two_adjMatrix_isUndirectedConnectedGraph (hlt10.trans hlt01) r v⟩
/-- **Admissible-delay discrepancy counterexample on $K_2$**: at stepsize
`δ = 3 / 4 ∈ (0, 2 / λ_N)`, the delay-free system is stable (`0 < δ < 2 / λ_N`), yet one-step
delayed feedback `d = 1` has `consensusDelayFactor A (3 / 4) 1 > 1` and fails to converge to
consensus. -/
theorem completeGraph_two_one_step_delay_instability_witness :
    let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    0 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 2 / lapLambdaMax A ∧
      1 < consensusDelayFactor A (3 / 4) 1 ∧ ∃ (r : Fin 2 → ℝ) (v : Fin 2),
        ¬ Tendsto (fun k : ℕ ↦ consensusDelayTraj A (3 / 4) 1 r k v) atTop
            (𝓝 ((∑ w, r w) / Fintype.card (Fin 2))) := by
  dsimp only; let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
  have hf1 : consensusDelayFactor A (3 / 4) 1 = Real.sqrt (3 / 2) := by
    rw [completeGraph_two_consensusDelayFactor_eq, kuruklisMaxRootMod_one_eq]
    simp only [show ¬ (2 * (3 / 4) : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]; congr 1; norm_num
  have hgt1 : 1 < consensusDelayFactor A (3 / 4) 1 := by
    rw [hf1, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, by rw [completeGraph_two_adjMatrix_lapLambdaMax]; norm_num, hgt1, ?_⟩
  by_contra hall; push Not at hall
  linarith [(consensusDelayTraj_tendsto_iff_consensusDelayFactor_lt_one
    completeGraph_two_adjMatrix_isUndirectedConnectedGraph (3 / 4) 1).mp hall]
/-- **Supercritical delay-monotonicity discrepancy counterexample on $K_2$**: at `δ = 3 / 20` and
`d = 1`, `kuruklisCrit 1 < δ * lapLambdaTwo A` (`1 / 4 < 3 / 10`), yet the convergence factor
strictly increases from `d = 1` to `d = 2`:
`consensusDelayFactor A (3 / 20) 1 < consensusDelayFactor A (3 / 20) 2`. -/
theorem completeGraph_two_supercritical_delay_nonmonotone_witness :
    let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    0 < (3 / 20 : ℝ) ∧ (3 / 20 : ℝ) < 2 / lapLambdaMax A ∧
      kuruklisCrit 1 < (3 / 20 : ℝ) * lapLambdaTwo A ∧
      consensusDelayFactor A (3 / 20) 1 < consensusDelayFactor A (3 / 20) 2 := by
  dsimp only; let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
  have hf1 : consensusDelayFactor A (3 / 20) 1 = Real.sqrt (3 / 10) := by
    rw [completeGraph_two_consensusDelayFactor_eq, kuruklisMaxRootMod_one_eq]
    simp only [show ¬ (2 * (3 / 20) : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]; congr 1; norm_num
  have hf2_ge : (2 / 3 : ℝ) ≤ consensusDelayFactor A (3 / 20) 2 := by
    rw [completeGraph_two_consensusDelayFactor_eq]
    have hge := div_le_kuruklisMaxRootMod (d := 2) (by omega) (c := 2 * (3 / 20)) (by norm_num)
    norm_num at hge ⊢; exact hge
  have hsqrt_lt : Real.sqrt (3 / 10 : ℝ) < 2 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, by rw [completeGraph_two_adjMatrix_lapLambdaMax]; norm_num,
    by rw [kuruklisCrit_one, completeGraph_two_adjMatrix_lapLambdaTwo]; norm_num,
    by linarith [hf1, hf2_ge, hsqrt_lt]⟩
end CompleteGraphTwoWitnesses

end Papers.arxiv_2206_09916
