module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan M. Lawrie, "Which Waveguide Network
   Realizes a Prescribed Transmission Profile? An Exact Forward Construction", arXiv:2606.23645
   (v1), https://arxiv.org/abs/2606.23645v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23645.FourierSeries1D
public import Papers.arxiv_2606_23645.InfiniteLayerCascade
public import Papers.arxiv_2606_23645.ParameterSynthesis

/-!
# Exact Inverse Design of One-Dimensional Waveguide Network Filters

Formalizes the end-to-end 1D parameter synthesis and inverse filter construction of Section V
(*Inverse Design of the Filter Transmission Profile*, equations (37)–(49)) of Tristan M. Lawrie,
*Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward
Construction* (`arXiv:2606.23645v1`), built on `FourierSeries1D`, `InfiniteLayerCascade`, and
`ParameterSynthesis`.

## Main declarations

- `activeModes1D`, `mem_activeModes1D_iff`: active connection orders $p \in \mathbb{N}$ carrying
  nonzero Fourier harmonics (omitting $(a_p, b_p) = (0, 0)$ where $n_p = \infty$ and $t_p = 1$).
- `exists_resonantIndex1D_arctan`: parity selection for principal-branch $\arctan(b_p / a_p)$
  (`main.tex`, line 1263).
- `exact_forward_construction_support_1D`: unrestricted 1D exact forward construction realizing
  every continuous $2\pi/\ell$-periodic passive profile $T_{\mathrm{mag}} : \mathbb{R} \to (0, 1]$
  with summable Fourier series on `supportFilterMetricGraph1D` via `subtypeFilterTransmission` and
  `layerTransmission` (equations (37)–(49)).
- `exact_forward_construction_1D`: full $\mathbb{N}$-indexed 1D exact forward construction on
  `filterMetricGraph1D` via `infiniteFilterTransmission` when all Fourier harmonics are nonzero.
- `concrete_single_harmonic_filter_1D`: concrete finite-valency 1D filter realization on
  `finsetCascadeTransmission {0, 1}` with non-vanishing reactance denominators.
- `poissonIntensity1D`, `poisson_infinite_filter_1D`: smooth strictly passive 1D Poisson intensity
  profile satisfying all hypotheses of `exact_forward_construction_1D` jointly across all
  $p \in \mathbb{N}$.

## Source correspondence

- Compiled LaTeX `main.tex`, Section V (`sec: Fourier
  Representation`, lines 921–1268), equations (37)–(49) (`eq:F_from_Tmag`, `eq:F_Fourier`,
  `expansion`, and line 1263).

## Formalization Notes

- Equation (47) (`main.tex`, line 1043) writes $\phi_p = \arctan(b_p / a_p)$, which coincides with
  `synthMagneticPhase` upon choosing the parity of $q_p$ whenever $a_p \ne 0$
  (`exists_resonantIndex1D_arctan`), while pure sine modes ($a_p = 0, b_p \ne 0$) require
  $\phi_p = \pm\pi/2$ (`synthMagneticPhaseArctan_pure_sine_counterexample` in
  `ParameterSynthesis`).
-/

public section

namespace Papers.arxiv_2606_23645

open Complex Set

section ExactForwardConstruction1D

/-- Active 1D connection orders $p \in \mathbb{N}$ whose target reactance Fourier harmonic is
nonzero ($a_0 \ne 0$ at $p = 0$, and $a_p \ne 0 \lor b_p \ne 0$ for $p \ge 1$). -/
def activeModes1D (ℓ : ℝ) (F : ℝ → ℝ) : Set ℕ :=
  {p : ℕ | (p = 0 ∧ fourierCosZero1D ℓ F ≠ 0) ∨
    (1 ≤ p ∧ (fourierCos1D ℓ F p ≠ 0 ∨ fourierSin1D ℓ F p ≠ 0))}

lemma activeModes1D_def (ℓ : ℝ) (F : ℝ → ℝ) :
    activeModes1D ℓ F =
      {p : ℕ | (p = 0 ∧ fourierCosZero1D ℓ F ≠ 0) ∨
        (1 ≤ p ∧ (fourierCos1D ℓ F p ≠ 0 ∨ fourierSin1D ℓ F p ≠ 0))} := by rfl

/-- Membership characterization of `activeModes1D`. -/
@[simp]
theorem mem_activeModes1D_iff (ℓ : ℝ) (F : ℝ → ℝ) (p : ℕ) :
    p ∈ activeModes1D ℓ F ↔
      (p = 0 ∧ fourierCosZero1D ℓ F ≠ 0) ∨
        (1 ≤ p ∧ (fourierCos1D ℓ F p ≠ 0 ∨ fourierSin1D ℓ F p ≠ 0)) := by rfl

/-- Whenever $a_p \ne 0$, there exists a nonnegative resonant index
$q_p \ge \mathrm{minResonantIndex1D}(k, n_p, \ell, p)$ for which `synthMagneticPhase` coincides
with principal-branch `synthMagneticPhaseArctan`. -/
theorem exists_resonantIndex1D_arctan {k ℓ a b : ℝ} (ha : a ≠ 0) (p : ℕ) :
    ∃ q : ℤ, 0 ≤ q ∧
      minResonantIndex1D k (synthRefractiveIndex a b) ℓ p ≤ q ∧
      synthMagneticPhase a b q = synthMagneticPhaseArctan a b := by
  obtain ⟨q, hq0, hqB, hsign⟩ := exists_resonantIndex_arctan_sign ha
    (minResonantIndex1D k (synthRefractiveIndex a b) ℓ p : ℝ)
  exact ⟨q, hq0, Int.cast_le.mp hqB, synthMagneticPhase_eq_arctan hsign⟩

/-- Unrestricted 1D exact forward construction: for every continuous $2\pi/\ell$-periodic passive
transmission intensity $T_{\mathrm{mag}} : \mathbb{R} \to (0, 1]$ whose target reactance
$F = \sqrt{1 / T_{\mathrm{mag}} - 1}$ has summable cosine and sine Fourier coefficients, the
synthesized waveguide network on `activeModes1D ℓ F` defines a periodic metric multigraph
`supportFilterMetricGraph1D` with positive refractive indices, positive non-resonant bond lengths
exceeding $p \ell$ for $p \ge 1$, and exact transmission intensity
$|T(k, k_y)|^2 = T_{\mathrm{mag}}(k_y)$ for all $k_y \in \mathbb{R}$. -/
theorem exact_forward_construction_support_1D {k ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (T_mag : ℝ → ℝ)
    (hcont : Continuous T_mag)
    (hper : ∀ ky, T_mag (ky + 2 * Real.pi / ℓ) = T_mag ky)
    (hpos : ∀ ky, 0 < T_mag ky)
    (hle : ∀ ky, T_mag ky ≤ 1)
    (hsumm_cos : Summable (fun p : ℕ ↦
      fourierCos1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) (p + 1)))
    (hsumm_sin : Summable (fun p : ℕ ↦
      fourierSin1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) (p + 1)))
    (q : ℕ → ℤ)
    (hq0 : 0 ≤ q 0)
    (hq : ∀ p ∈ activeModes1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)), 1 ≤ p →
      minResonantIndex1D k
        (synthRefractiveIndex
          (fourierCos1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) p)
          (fourierSin1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) p))
        ℓ p ≤ q p) :
    let F := fun ky ↦ reactanceOfIntensity (T_mag ky)
    let S := activeModes1D ℓ F
    let a₀ := fourierCosZero1D ℓ F
    let a := fun p ↦ fourierCos1D ℓ F p
    let b := fun p ↦ fourierSin1D ℓ F p
    let n : ℕ → ℝ := fun p ↦
      if p = 0 then synthRefractiveIndex a₀ 0
      else synthRefractiveIndex (a p) (b p)
    let φ : ℕ → ℝ := fun p ↦
      if p = 0 then synthMagneticPhase a₀ 0 (q 0)
      else synthMagneticPhase (a p) (b p) (q p)
    let ℓ_seq : ℕ → ℝ := fun p ↦ synthBondLength k (n p) (q p)
    (∀ p : S, 0 < n p.1) ∧
    (∃ hℓ_pos : ∀ p : S, 0 < ℓ_seq p.1,
      ∀ (m : ℤ) (p : S), 1 ≤ p.1 →
        (p.1 : ℝ) * ℓ ≤
          (supportFilterMetricGraph1D S (fun p ↦ ℓ_seq p.1) hℓ_pos).edgeLen (m, p)) ∧
    (∀ p : S, n p.1 * Real.sin (k * n p.1 * ℓ_seq p.1) ≠ 0) ∧
    (∀ ky : ℝ,
      ‖subtypeFilterTransmission (fun p : S ↦
        layerTransmission (k : ℂ) (n p.1 : ℂ) (ℓ_seq p.1 : ℂ)
          (ky : ℂ) (ℓ : ℂ) (φ p.1 : ℂ) p.1)‖ ^ 2 = T_mag ky) := by
  intro F S a₀ a b n φ ℓ_seq
  have hcontF : Continuous F := continuous_reactanceOfIntensity_comp hcont hpos
  have hn_pos (p : S) : 0 < n p.1 := by
    rcases (mem_activeModes1D_iff ℓ F p.1).mp p.2 with ⟨hp0, ha0⟩ | ⟨hp1, hab⟩
    · simp only [n, hp0, ↓reduceIte]; exact synthRefractiveIndex_pos (Or.inl ha0)
    · simp only [n, show p.1 ≠ 0 by omega, ↓reduceIte]
      exact synthRefractiveIndex_pos hab
  have hℓ_pos (p : S) : 0 < ℓ_seq p.1 := by
    rw [synthBondLength_pos_iff hk (hn_pos p)]
    rcases (mem_activeModes1D_iff ℓ F p.1).mp p.2 with ⟨hp0, _⟩ | ⟨hp1, _⟩
    · rwa [hp0]
    · have hn_eq : n p.1 = synthRefractiveIndex (a p.1) (b p.1) := by
        simp only [n, show p.1 ≠ 0 by omega, ↓reduceIte]
      have hmin0 := minResonantIndex1D_nonneg hk (hn_pos p) hℓ (p := p.1)
      rw [hn_eq] at hmin0
      exact hmin0.trans (hq p.1 p.2 hp1)
  have hlen (m : ℤ) (p : S) (hp1 : 1 ≤ p.1) :
      (p.1 : ℝ) * ℓ ≤
        (supportFilterMetricGraph1D S (fun p ↦ ℓ_seq p.1) hℓ_pos).edgeLen (m, p) := by
    rcases (mem_activeModes1D_iff ℓ F p.1).mp p.2 with ⟨hp0, _⟩ | ⟨_, hab⟩
    · omega
    · simp only [supportFilterMetricGraph1D_edgeLen, ℓ_seq, n, show p.1 ≠ 0 by omega, ↓reduceIte]
      exact minResonantIndex1D_spec hk (synthRefractiveIndex_pos hab) (hq p.1 p.2 hp1)
  have hsin_ne (p : S) : n p.1 * Real.sin (k * n p.1 * ℓ_seq p.1) ≠ 0 :=
    mul_sin_synthBondLength_ne_zero hk.ne' (hn_pos p).ne' (q p.1)
  refine ⟨hn_pos, ⟨hℓ_pos, hlen⟩, hsin_ne, fun ky ↦ ?_⟩
  have hfour := hasSum_fourier1D_of_summable ℓ F hℓ hcontF
    (fun ky' ↦ by simp only [F, hper ky']) hsumm_cos hsumm_sin ky
  let g_mode : ℕ → ℝ := fun p ↦
    if p = 0 then a₀ else a p * Real.cos (ky * p * ℓ) + b p * Real.sin (ky * p * ℓ)
  have hsum_all : HasSum g_mode (F ky) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [g_mode, Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    simpa [add_comm 1] using hfour
  have hsupp : Function.support g_mode ⊆ S := fun p hp ↦ by
    rw [Function.mem_support] at hp
    cases p with
    | zero =>
      simp only [g_mode, ↓reduceIte] at hp
      exact (mem_activeModes1D_iff ℓ F 0).mpr (Or.inl ⟨rfl, hp⟩)
    | succ m =>
      simp only [g_mode, Nat.succ_ne_zero, ↓reduceIte] at hp
      refine (mem_activeModes1D_iff ℓ F (m + 1)).mpr (Or.inr ⟨by omega, ?_⟩)
      by_contra hnot
      push Not at hnot
      exact hp (by rw [show a (m + 1) = 0 from hnot.1, show b (m + 1) = 0 from hnot.2]; ring)
  have hsum_sub : HasSum (fun p : S ↦ g_mode p.1) (F ky) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hsum_all
  have hreac (p : S) :
      layerReactance (k : ℂ) (n p.1 : ℂ) (ℓ_seq p.1 : ℂ) (ky : ℂ) (ℓ : ℂ) (φ p.1 : ℂ) p.1 =
        (g_mode p.1 : ℂ) := by
    rcases (mem_activeModes1D_iff ℓ F p.1).mp p.2 with ⟨hp0, ha0⟩ | ⟨hp1, hab⟩
    · simp only [hp0, n, φ, ℓ_seq, g_mode, ↓reduceIte]
      exact layerReactance_zero_synth hk.ne' ha0 (q 0)
    · simp only [n, φ, ℓ_seq, g_mode, show p.1 ≠ 0 by omega, ↓reduceIte]
      exact layerReactance_synth hk.ne' hab p.1 (q p.1)
  have hsum_c : HasSum (fun p : S ↦
      layerReactance (k : ℂ) (n p.1 : ℂ) (ℓ_seq p.1 : ℂ) (ky : ℂ) (ℓ : ℂ) (φ p.1 : ℂ) p.1)
      (F ky : ℂ) :=
    (Complex.ofRealCLM.hasSum hsum_sub).congr_fun fun p ↦ by simp [hreac p]
  rw [subtypeFilterTransmission_eq_transmissionOfReactance _ _
    (fun p : S ↦ (one_div_layerTransmission_sub_one_real p.1 (hsin_ne p)).2)
    hsum_c.summable, hsum_c.tsum_eq]
  exact normSq_transmissionOfReactance_reactanceOfIntensity (hpos ky) (hle ky)

/-- Full $\mathbb{N}$-indexed 1D exact forward construction: for any continuous $2\pi/\ell$-periodic
prescribed transmission intensity $T_{\mathrm{mag}} : \mathbb{R} \to (0, 1]$ whose target reactance
$F = \sqrt{1/T_{\mathrm{mag}} - 1}$ has $a_0 \ne 0$, non-vanishing Fourier modes
$(a_p, b_p) \ne (0, 0)$ for all $p \ge 1$, and summable cosine and sine coefficients, the
synthesized 1D waveguide network parameters $(n_p, \phi_p, \ell_p)$ yield positive refractive
indices, positive non-resonant bond lengths defining `filterMetricGraph1D` whose $p \ge 1$ edges
exceed $p \ell$, and realize $|T(k, k_y)|^2 = T_{\mathrm{mag}}(k_y)$ identically via
`infiniteFilterTransmission` on `layerTransmission`. -/
theorem exact_forward_construction_1D {k ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (T_mag : ℝ → ℝ)
    (hcont : Continuous T_mag)
    (hper : ∀ ky, T_mag (ky + 2 * Real.pi / ℓ) = T_mag ky)
    (hpos : ∀ ky, 0 < T_mag ky)
    (hle : ∀ ky, T_mag ky ≤ 1)
    (ha₀ : fourierCosZero1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) ≠ 0)
    (hab : ∀ p : ℕ, 1 ≤ p →
      fourierCos1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) p ≠ 0 ∨
        fourierSin1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) p ≠ 0)
    (hsumm_cos : Summable (fun p : ℕ ↦
      fourierCos1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) (p + 1)))
    (hsumm_sin : Summable (fun p : ℕ ↦
      fourierSin1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) (p + 1)))
    (q : ℕ → ℤ)
    (hq0 : 0 ≤ q 0)
    (hq : ∀ p : ℕ, 1 ≤ p →
      minResonantIndex1D k
        (synthRefractiveIndex
          (fourierCos1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) p)
          (fourierSin1D ℓ (fun ky ↦ reactanceOfIntensity (T_mag ky)) p))
        ℓ p ≤ q p) :
    let F := fun ky ↦ reactanceOfIntensity (T_mag ky)
    let a₀ := fourierCosZero1D ℓ F
    let a := fun p ↦ fourierCos1D ℓ F p
    let b := fun p ↦ fourierSin1D ℓ F p
    let n : ℕ → ℝ := fun p ↦
      if p = 0 then synthRefractiveIndex a₀ 0
      else synthRefractiveIndex (a p) (b p)
    let φ : ℕ → ℝ := fun p ↦
      if p = 0 then synthMagneticPhase a₀ 0 (q 0)
      else synthMagneticPhase (a p) (b p) (q p)
    let ℓ_seq : ℕ → ℝ := fun p ↦ synthBondLength k (n p) (q p)
    (∀ p : ℕ, 0 < n p) ∧
    (∃ hℓ_pos : ∀ p : ℕ, 0 < ℓ_seq p,
      ∀ (m : ℤ) (p : ℕ), 1 ≤ p →
        (p : ℝ) * ℓ ≤ (filterMetricGraph1D ℓ_seq hℓ_pos).edgeLen (m, p)) ∧
    (∀ p : ℕ, n p * Real.sin (k * n p * ℓ_seq p) ≠ 0) ∧
    (∀ ky : ℝ,
      ‖infiniteFilterTransmission (fun p ↦
        layerTransmission (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ)
          (ky : ℂ) (ℓ : ℂ) (φ p : ℂ) p)‖ ^ 2 = T_mag ky) := by
  intro F a₀ a b n φ ℓ_seq
  have hcontF : Continuous F := continuous_reactanceOfIntensity_comp hcont hpos
  have hn_pos : ∀ p : ℕ, 0 < n p := fun p ↦ by
    cases p with
    | zero => simp only [n, ↓reduceIte]; exact synthRefractiveIndex_pos (Or.inl ha₀)
    | succ m =>
      simp only [n, Nat.succ_ne_zero, ↓reduceIte]
      exact synthRefractiveIndex_pos (hab (m + 1) (by omega))
  have hℓ_pos : ∀ p : ℕ, 0 < ℓ_seq p := fun p ↦ by
    rw [synthBondLength_pos_iff hk (hn_pos p)]
    cases p with
    | zero => exact hq0
    | succ m =>
      have hn_eq : n (m + 1) = synthRefractiveIndex (a (m + 1)) (b (m + 1)) := by
        simp only [n, Nat.succ_ne_zero, ↓reduceIte]
      have hmin0 := minResonantIndex1D_nonneg hk (hn_pos (m + 1)) hℓ (p := m + 1)
      rw [hn_eq] at hmin0; exact hmin0.trans (hq (m + 1) (by omega))
  have hlen : ∀ (m : ℤ) (p : ℕ), 1 ≤ p →
      (p : ℝ) * ℓ ≤ (filterMetricGraph1D ℓ_seq hℓ_pos).edgeLen (m, p) := fun _ p hp ↦ by
    simp only [filterMetricGraph1D_edgeLen, ℓ_seq, n, show p ≠ 0 by omega, ↓reduceIte]
    exact minResonantIndex1D_spec hk (synthRefractiveIndex_pos (hab p hp)) (hq p hp)
  have hsin_ne : ∀ p : ℕ, n p * Real.sin (k * n p * ℓ_seq p) ≠ 0 := fun p ↦
    mul_sin_synthBondLength_ne_zero hk.ne' (hn_pos p).ne' (q p)
  refine ⟨hn_pos, ⟨hℓ_pos, hlen⟩, hsin_ne, fun ky ↦ ?_⟩
  have hfour := hasSum_fourier1D_of_summable ℓ F hℓ hcontF
    (fun ky' ↦ by simp only [F, hper ky']) hsumm_cos hsumm_sin ky
  let g_mode : ℕ → ℝ := fun p ↦ a p * Real.cos (ky * p * ℓ) + b p * Real.sin (ky * p * ℓ)
  have hterm0 : layerReactance (k : ℂ) (n 0 : ℂ) (ℓ_seq 0 : ℂ)
      (ky : ℂ) (ℓ : ℂ) (φ 0 : ℂ) 0 = (a₀ : ℂ) := by
    simp only [n, φ, ℓ_seq, ↓reduceIte]; exact layerReactance_zero_synth hk.ne' ha₀ (q 0)
  have hterm_succ : ∀ m : ℕ,
      layerReactance (k : ℂ) (n (m + 1) : ℂ) (ℓ_seq (m + 1) : ℂ)
        (ky : ℂ) (ℓ : ℂ) (φ (m + 1) : ℂ) (m + 1) = (g_mode (m + 1) : ℂ) := fun m ↦ by
    simp only [n, φ, ℓ_seq, Nat.succ_ne_zero, ↓reduceIte, g_mode]
    exact layerReactance_synth hk.ne' (hab (m + 1) (by omega)) (m + 1) (q (m + 1))
  have hsum_real : HasSum (fun p : ℕ ↦ if p = 0 then a₀ else g_mode p) (F ky) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    simpa [g_mode, add_comm 1] using hfour
  have hterm_eq : (fun p : ℕ ↦
      layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (ky : ℂ) (ℓ : ℂ) (φ p : ℂ) p) =
      (fun p : ℕ ↦ ((if p = 0 then a₀ else g_mode p : ℝ) : ℂ)) := by
    funext p; cases p with | zero => simp [hterm0] | succ m => simp [hterm_succ m]
  have hsum_complex : HasSum (fun p : ℕ ↦
      layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (ky : ℂ) (ℓ : ℂ) (φ p : ℂ) p)
      (F ky : ℂ) := by rw [hterm_eq]; exact Complex.ofRealCLM.hasSum hsum_real
  rw [infiniteFilterTransmission_layerTransmission_eq_transmissionOfReactance
    n ℓ_seq φ k ky ℓ hsin_ne hsum_complex.summable, hsum_complex.tsum_eq]
  exact normSq_transmissionOfReactance_reactanceOfIntensity (hpos ky) (hle ky)

end ExactForwardConstruction1D

section Witnesses1D

/-- Concrete finite-valency 1D filter realization for
$T_{\mathrm{mag}}(k_y) = 1 / (1 + (2 + \cos k_y + \sin k_y)^2)$ at $k = 1$, $\ell = 1$ on active
connections `{0, 1}` via `finsetCascadeTransmission`, verifying
$n_p \sin(k n_p \ell_p) \ne 0$ and $\ell_1 \ge 1 \cdot \ell$ on every active connection. -/
theorem concrete_single_harmonic_filter_1D :
    let active : Finset ℕ := {0, 1}
    let T_mag : ℝ → ℝ := fun ky ↦ 1 / (1 + (2 + Real.cos ky + Real.sin ky) ^ 2)
    let n : ℕ → ℝ := fun p ↦ if p = 0 then synthRefractiveIndex 2 0 else synthRefractiveIndex 1 1
    let φ : ℕ → ℝ := fun p ↦
      if p = 0 then synthMagneticPhase 2 0 0 else synthMagneticPhase 1 1 0
    let ℓ_seq : ℕ → ℝ := fun p ↦ synthBondLength 1 (n p) 0
    (∀ p ∈ active, 0 < n p ∧ 0 < ℓ_seq p) ∧
    (∀ p ∈ active, 1 ≤ p → (p : ℝ) * 1 ≤ ℓ_seq p) ∧
    (∀ p ∈ active, n p * Real.sin (1 * n p * ℓ_seq p) ≠ 0) ∧
    (∀ ky, 0 < T_mag ky ∧ T_mag ky ≤ 1) ∧
    (∀ ky : ℝ,
      ‖finsetCascadeTransmission active (fun p ↦
        layerTransmission 1 (n p : ℂ) (ℓ_seq p : ℂ) (ky : ℂ) 1 (φ p : ℂ) p)‖ ^ 2 =
        T_mag ky) := by
  intro active T_mag n φ ℓ_seq
  have hn_pos : ∀ p ∈ active, 0 < n p := fun p hp ↦ by
    simp only [active, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp only [n, ↓reduceIte]; exact synthRefractiveIndex_pos (Or.inl (by norm_num))
    · simp only [n, one_ne_zero, ↓reduceIte]; exact synthRefractiveIndex_pos (Or.inl one_ne_zero)
  have hℓ_pos : ∀ p ∈ active, 0 < ℓ_seq p := fun p hp ↦
    (synthBondLength_pos_iff zero_lt_one (hn_pos p hp)).mpr le_rfl
  have hsin_active : ∀ p ∈ active, n p * Real.sin (1 * n p * ℓ_seq p) ≠ 0 := fun p hp ↦
    mul_sin_synthBondLength_ne_zero one_ne_zero (hn_pos p hp).ne' 0
  refine ⟨fun p hp ↦ ⟨hn_pos p hp, hℓ_pos p hp⟩, fun p hp _ ↦ ?_, hsin_active,
    fun ky ↦ ?_, fun ky ↦ ?_⟩
  · simp only [active, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · omega
    · simp only [Nat.cast_one, mul_one, ℓ_seq, n, one_ne_zero, ↓reduceIte, synthBondLength_def,
        synthRefractiveIndex_def, Int.cast_zero, zero_add, one_mul, one_div, div_inv_eq_mul]
      have hsq : (1 : ℝ) ≤ Real.sqrt (1 ^ 2 + 1 ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      calc
        (1 : ℝ) = (2 * 1) * 2⁻¹ := by norm_num
        _ ≤ (Real.pi * Real.sqrt (1 ^ 2 + 1 ^ 2)) * 2⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul Real.two_le_pi hsq zero_le_one Real.pi_pos.le) (by norm_num)
  · have hden : 1 ≤ 1 + (2 + Real.cos ky + Real.sin ky) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact ⟨div_pos zero_lt_one (by linarith), (div_le_one (by linarith)).mpr hden⟩
  · have heq := finsetCascadeTransmission_layerTransmission_eq active n ℓ_seq φ 1 ky 1 hsin_active
    simp only [Complex.ofReal_one] at heq; rw [heq]
    dsimp only [active]; rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have hr0 : layerReactance 1 (n 0 : ℂ) (ℓ_seq 0 : ℂ) (ky : ℂ) 1 (φ 0 : ℂ) 0 = (2 : ℂ) := by
      simp only [n, φ, ℓ_seq, ↓reduceIte]
      simpa using layerReactance_zero_synth (k := 1) (ky := ky) (ℓ := 1)
        one_ne_zero (by norm_num : (2 : ℝ) ≠ 0) 0
    have hr1 : layerReactance 1 (n 1 : ℂ) (ℓ_seq 1 : ℂ) (ky : ℂ) 1 (φ 1 : ℂ) 1 =
        ((Real.cos ky + Real.sin ky : ℝ) : ℂ) := by
      simp only [n, φ, ℓ_seq, one_ne_zero, ↓reduceIte]
      simpa using layerReactance_synth (k := 1) (ky := ky) (ℓ := 1)
        one_ne_zero (Or.inl one_ne_zero : (1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0) 1 0
    rw [hr0, hr1, show (2 : ℂ) + ((Real.cos ky + Real.sin ky : ℝ) : ℂ) =
      ((2 + Real.cos ky + Real.sin ky : ℝ) : ℂ) by push_cast; ring,
      normSq_transmissionOfReactance_real]

/-- Smooth strictly passive 1D target transmission intensity
$T_{\mathrm{mag}}(k_y) = 1 / (1 + \mathrm{poissonReactance1D}(\ell, k_y)^2)$. -/
noncomputable def poissonIntensity1D (ℓ ky : ℝ) : ℝ :=
  1 / (1 + poissonReactance1D ℓ ky ^ 2)

lemma poissonIntensity1D_def (ℓ ky : ℝ) :
    poissonIntensity1D ℓ ky = 1 / (1 + poissonReactance1D ℓ ky ^ 2) := by rfl

/-- Joint infinite-harmonic 1D non-vacuity theorem: for every $k > 0$ and $\ell > 0$,
`poissonIntensity1D ℓ` satisfies every hypothesis of `exact_forward_construction_1D` jointly
across all $p \in \mathbb{N}$ and produces a concrete `filterMetricGraph1D` realizing
`poissonIntensity1D ℓ` across all $k_y \in \mathbb{R}$. -/
theorem poisson_infinite_filter_1D {k ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    let F := fun ky ↦ reactanceOfIntensity (poissonIntensity1D ℓ ky)
    F = poissonReactance1D ℓ ∧
    fourierCosZero1D ℓ F = 1 ∧
    (∀ p : ℕ,
      fourierCos1D ℓ F (p + 1) = 2 * (2⁻¹ : ℝ) ^ (p + 1) ∧
        fourierSin1D ℓ F (p + 1) = 0) ∧
    ∃ n ℓ_seq φ : ℕ → ℝ,
      (∀ p : ℕ, 0 < n p) ∧
      (∃ hℓ_pos : ∀ p : ℕ, 0 < ℓ_seq p,
        ∀ (m : ℤ) (p : ℕ), 1 ≤ p →
          (p : ℝ) * ℓ ≤ (filterMetricGraph1D ℓ_seq hℓ_pos).edgeLen (m, p)) ∧
      (∀ p : ℕ, n p * Real.sin (k * n p * ℓ_seq p) ≠ 0) ∧
      (∀ ky : ℝ,
        ‖infiniteFilterTransmission (fun p ↦
          layerTransmission (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ)
            (ky : ℂ) (ℓ : ℂ) (φ p : ℂ) p)‖ ^ 2 = poissonIntensity1D ℓ ky) := by
  intro F
  have hF_nonneg : ∀ ky, 0 ≤ poissonReactance1D ℓ ky := fun ky ↦ by
    rw [poissonReactance1D_def]
    have hden : 0 < 5 - 4 * Real.cos (ky * ℓ) := by linarith [Real.cos_le_one (ky * ℓ)]
    positivity
  have hF_eq : F = poissonReactance1D ℓ := funext fun ky ↦ by
    dsimp only [F]
    rw [poissonIntensity1D_def, reactanceOfIntensity_one_div_one_add_sq (hF_nonneg ky)]
  obtain ⟨ha0, hcos, hsin⟩ := fourier_poissonReactance1D hℓ
  have hcontT : Continuous (poissonIntensity1D ℓ) := by
    have hrew : poissonIntensity1D ℓ = fun ky ↦ 1 / (1 + poissonReactance1D ℓ ky ^ 2) :=
      funext (poissonIntensity1D_def ℓ)
    rw [hrew]
    exact continuous_const.div
      (continuous_const.add ((continuous_poissonReactance1D ℓ).pow 2)) fun _ ↦ by positivity
  have hper : ∀ ky, poissonIntensity1D ℓ (ky + 2 * Real.pi / ℓ) = poissonIntensity1D ℓ ky :=
    fun ky ↦ by rw [poissonIntensity1D_def, poissonIntensity1D_def,
      periodic_poissonReactance1D hℓ.ne']
  have hpos : ∀ ky, 0 < poissonIntensity1D ℓ ky := fun ky ↦ by
    rw [poissonIntensity1D_def]; positivity
  have hle : ∀ ky, poissonIntensity1D ℓ ky ≤ 1 := fun ky ↦ by
    rw [poissonIntensity1D_def]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have ha₀ : fourierCosZero1D ℓ F ≠ 0 := by rw [hF_eq, ha0]; exact one_ne_zero
  have hab : ∀ p : ℕ, 1 ≤ p → fourierCos1D ℓ F p ≠ 0 ∨ fourierSin1D ℓ F p ≠ 0 := fun p hp ↦ by
    cases p with
    | zero => omega
    | succ m => exact Or.inl (by rw [hF_eq, hcos]; positivity)
  have hsumm_cos : Summable (fun p : ℕ ↦ fourierCos1D ℓ F (p + 1)) := by
    have hg : Summable (fun p : ℕ ↦ (2⁻¹ : ℝ) ^ p) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((hg.mul_left (2⁻¹ : ℝ)).mul_left 2).congr fun p ↦ by
      rw [hF_eq, hcos p, pow_succ']
  have hsumm_sin : Summable (fun p : ℕ ↦ fourierSin1D ℓ F (p + 1)) :=
    summable_zero.congr fun p ↦ by rw [hF_eq, hsin]
  let q : ℕ → ℤ := fun p ↦
    if p = 0 then 0
    else minResonantIndex1D k (synthRefractiveIndex (fourierCos1D ℓ F p) (fourierSin1D ℓ F p)) ℓ p
  have hq0 : 0 ≤ q 0 := by simp [q]
  have hq : ∀ p : ℕ, 1 ≤ p →
      minResonantIndex1D k (synthRefractiveIndex (fourierCos1D ℓ F p) (fourierSin1D ℓ F p)) ℓ p ≤
        q p := fun p hp ↦ by
    dsimp only [q]; simp [show p ≠ 0 by omega]
  have hmain := exact_forward_construction_1D hk hℓ (poissonIntensity1D ℓ) hcontT hper hpos hle
    ha₀ hab hsumm_cos hsumm_sin q hq0 hq
  dsimp only at hmain
  exact ⟨hF_eq, by rw [hF_eq, ha0], fun p ↦ ⟨by rw [hF_eq, hcos], by rw [hF_eq, hsin]⟩,
    _, _, _, hmain⟩

end Witnesses1D

end Papers.arxiv_2606_23645
