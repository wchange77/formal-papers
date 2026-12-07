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

public import Papers.arxiv_2606_23645.HalfLatticeFourier2D
public import Papers.arxiv_2606_23645.InfiniteLayerCascade
public import Papers.arxiv_2606_23645.ParameterSynthesis

/-!
# Exact Inverse Design of Two-Dimensional Waveguide Network Filters

Formalizes the 2D scattering cascade and end-to-end 2D inverse filter construction of Section VI
(*Extension to a $2D$ Filter*, equations (50)–(55)) of Tristan M. Lawrie, *Which Waveguide Network
Realizes a Prescribed Transmission Profile? An Exact Forward Construction* (`arXiv:2606.23645v1`),
built on `HalfLatticeFourier2D`, `InfiniteLayerCascade`, and `ParameterSynthesis`.

## Main declarations

- `modeReactance2D`, `layerTransmission2D`, `one_div_layerTransmission2D_sub_one_real`,
  `finsetFilterTransmission2D`, `infiniteFilterTransmission2D`, `filterTransmission2D`,
  `infiniteFilterTransmission2D_eq_filterTransmission2D`: 2D single-connection transmission and
  reactance and equivalence between zero-spacing cascades and the half-lattice reactance series
  (equation (50)).
- `activeModes2D`, `mem_activeModes2D_iff`: active half-lattice modes $(p, q) \in \Omega$ carrying
  nonzero Fourier harmonics.
- `modeReactance2D_synth`, `exists_resonantIndex2D_arctan`: 2D harmonic reactance recovery and
  parity selection for principal-branch $\arctan(b_{p,q} / a_{p,q})$ (equation (53)).
- `exact_forward_construction_support_2D`: unrestricted 2D exact forward construction realizing
  every continuous $2\pi/\ell$-periodic passive profile $T_{\mathrm{mag}} : \mathbb{R}^2 \to (0, 1]$
  with summable half-lattice Fourier series on `supportFilterMetricGraph2D` via
  `subtypeFilterTransmission` and `layerTransmission2D` (equations (50)–(55)).
- `exact_forward_construction_2D`: full $\Omega$-indexed 2D exact forward construction on
  `filterMetricGraph2D` via both `infiniteFilterTransmission2D` and `filterTransmission2D`.
- `concrete_single_harmonic_filter_2D`: finite-valency 2D filter realization including pure-sine
  mode $(0, 1)$.
- `poissonIntensity2D`, `poisson_infinite_filter_2D`: smooth strictly passive 2D Poisson intensity
  satisfying all hypotheses of `exact_forward_construction_2D` jointly across $\Omega$.

## Source correspondence

- Compiled LaTeX `main.tex`, Section VI (`sec: Extension to 2D`,
  lines 1269–1398), equations (50)–(55), and Figure 4 (`2D_Panel_plus_Results.pdf`).

## Formalization Notes

- Equation (53) (`main.tex`, line 1368) writes $\phi_{p,q} = \arctan(b_{p,q} / a_{p,q})$, which
  coincides with `synthMagneticPhase` upon choosing the parity of $Q_{p,q}$ whenever
  $a_{p,q} \ne 0$ (`exists_resonantIndex2D_arctan`), while pure sine modes ($a_{p,q} = 0$,
  $b_{p,q} \ne 0$) require $\phi_{p,q} = \pm\pi/2$.
- Equation (55) (`main.tex`, line 1394) writes $Q_{p,q} \in \mathbb{Z}^+$, though $Q_{p,q} = 0$ is
  already admissible whenever $k n_{p,q} \ell \sqrt{p^2 + q^2} / \pi \le 1/2$
  (`minResonantIndex2D_nonneg`).
-/

public section

namespace Papers.arxiv_2606_23645

open Complex Set

section ScatteringAndCascade2D

/-- Reactance contribution of a single 2D waveguide connection $(p, q)$. -/
noncomputable def modeReactance2D (k n_pq ℓ_pq k_y k_z ℓ φ_pq : ℝ) (p q : ℤ) : ℝ :=
  (Real.cos (k_y * p * ℓ + k_z * q * ℓ - φ_pq) - Real.cos (k * n_pq * ℓ_pq)) /
    (n_pq * Real.sin (k * n_pq * ℓ_pq))

lemma modeReactance2D_def (k n_pq ℓ_pq k_y k_z ℓ φ_pq : ℝ) (p q : ℤ) :
    modeReactance2D k n_pq ℓ_pq k_y k_z ℓ φ_pq p q =
      (Real.cos (k_y * p * ℓ + k_z * q * ℓ - φ_pq) - Real.cos (k * n_pq * ℓ_pq)) /
        (n_pq * Real.sin (k * n_pq * ℓ_pq)) := by rfl

/-- Single-connection 2D layer transmission amplitude $t_{p,q}$ for lattice offset $(p, q)$. -/
noncomputable def layerTransmission2D (k n_pq ℓ_pq k_y k_z ℓ φ_pq : ℂ) (p q : ℤ) : ℂ :=
  (I * n_pq * Complex.sin (k * n_pq * ℓ_pq)) /
    (Complex.cos (k_y * p * ℓ + k_z * q * ℓ - φ_pq) - Complex.cos (k * n_pq * ℓ_pq) +
      I * n_pq * Complex.sin (k * n_pq * ℓ_pq))

lemma layerTransmission2D_def (k n_pq ℓ_pq k_y k_z ℓ φ_pq : ℂ) (p q : ℤ) :
    layerTransmission2D k n_pq ℓ_pq k_y k_z ℓ φ_pq p q =
      (I * n_pq * Complex.sin (k * n_pq * ℓ_pq)) /
        (Complex.cos (k_y * p * ℓ + k_z * q * ℓ - φ_pq) - Complex.cos (k * n_pq * ℓ_pq) +
          I * n_pq * Complex.sin (k * n_pq * ℓ_pq)) := by rfl

/-- Away from standing-wave bond resonances ($n_{p,q} \sin(k n_{p,q} \ell_{p,q}) \neq 0$),
`layerTransmission2D` is nonzero and satisfies $1 / t_{p,q} - 1 = -i F_{p,q}$. -/
theorem one_div_layerTransmission2D_sub_one_real {k n_pq ℓ_pq k_y k_z ℓ φ_pq : ℝ} (p q : ℤ)
    (hsin : n_pq * Real.sin (k * n_pq * ℓ_pq) ≠ 0) :
    layerTransmission2D (k : ℂ) (n_pq : ℂ) (ℓ_pq : ℂ) (k_y : ℂ) (k_z : ℂ) (ℓ : ℂ) (φ_pq : ℂ)
        p q ≠ 0 ∧
      1 / layerTransmission2D (k : ℂ) (n_pq : ℂ) (ℓ_pq : ℂ) (k_y : ℂ) (k_z : ℂ) (ℓ : ℂ)
          (φ_pq : ℂ) p q - 1 =
        -I * (modeReactance2D k n_pq ℓ_pq k_y k_z ℓ φ_pq p q : ℂ) := by
  have h := one_div_layerTransmission_sub_one_real (k := k) (n_p := n_pq) (ℓ_p := ℓ_pq)
    (k_y := k_y * p + k_z * q) (ℓ := ℓ) (φ_p := φ_pq) 1 hsin
  have hl : layerTransmission2D (k : ℂ) (n_pq : ℂ) (ℓ_pq : ℂ) (k_y : ℂ) (k_z : ℂ) (ℓ : ℂ)
      (φ_pq : ℂ) p q =
      layerTransmission (k : ℂ) (n_pq : ℂ) (ℓ_pq : ℂ) ((k_y * p + k_z * q : ℝ) : ℂ) (ℓ : ℂ)
        (φ_pq : ℂ) 1 := by
    rw [layerTransmission2D_def, layerTransmission_def]; push_cast; ring_nf
  have hr : (modeReactance2D k n_pq ℓ_pq k_y k_z ℓ φ_pq p q : ℂ) =
      layerReactance (k : ℂ) (n_pq : ℂ) (ℓ_pq : ℂ) ((k_y * p + k_z * q : ℝ) : ℂ) (ℓ : ℂ)
        (φ_pq : ℂ) 1 := by
    rw [modeReactance2D_def, layerReactance_def]; push_cast; ring_nf
  rwa [← hl, ← hr] at h

/-- Zero-spacing cascade transmission of a finite active set $s \subset \mathbb{Z}^2$ of 2D
waveguide connections: $T_s = \bigl(\sum_{(p,q) \in s} (1 / t_{p,q} - 1) + 1\bigr)^{-1}$. -/
noncomputable def finsetFilterTransmission2D (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ → ℂ) : ℂ :=
  1 / (∑ pq ∈ s, (1 / t pq - 1) + 1)

lemma finsetFilterTransmission2D_def (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ → ℂ) :
    finsetFilterTransmission2D s t = 1 / (∑ pq ∈ s, (1 / t pq - 1) + 1) := by rfl

/-- Zero-spacing cascade transmission of an infinite 2D waveguide filter over $\Omega$:
$T = \bigl(\sum_{(p,q) \in \Omega} (1 / t_{p,q} - 1) + 1\bigr)^{-1}$. -/
noncomputable def infiniteFilterTransmission2D (t : halfLattice2D → ℂ) : ℂ :=
  1 / (∑' pq : halfLattice2D, (1 / t pq - 1) + 1)

lemma infiniteFilterTransmission2D_def (t : halfLattice2D → ℂ) :
    infiniteFilterTransmission2D t = 1 / (∑' pq : halfLattice2D, (1 / t pq - 1) + 1) := by rfl

/-- Total transmission coefficient $T(k, k_y, k_z)$ of the 2D periodic waveguide network summed
over the half-lattice $\Omega$. -/
noncomputable def filterTransmission2D (k k_y k_z ℓ : ℝ) (n ℓ_mat φ : ℤ × ℤ → ℝ) : ℂ :=
  1 / (1 - I * ∑' pq : halfLattice2D,
    (modeReactance2D k (n pq.1) (ℓ_mat pq.1) k_y k_z ℓ (φ pq.1) pq.1.1 pq.1.2 : ℂ))

lemma filterTransmission2D_def (k k_y k_z ℓ : ℝ) (n ℓ_mat φ : ℤ × ℤ → ℝ) :
    filterTransmission2D k k_y k_z ℓ n ℓ_mat φ =
      1 / (1 - I * ∑' pq : halfLattice2D,
        (modeReactance2D k (n pq.1) (ℓ_mat pq.1) k_y k_z ℓ (φ pq.1) pq.1.1 pq.1.2 : ℂ)) := by rfl

/-- `filterTransmission2D` coincides with `transmissionOfReactance` at the total reactance. -/
theorem filterTransmission2D_eq_transmissionOfReactance (k k_y k_z ℓ : ℝ)
    (n ℓ_mat φ : ℤ × ℤ → ℝ) :
    filterTransmission2D k k_y k_z ℓ n ℓ_mat φ =
      transmissionOfReactance (∑' pq : halfLattice2D,
        (modeReactance2D k (n pq.1) (ℓ_mat pq.1) k_y k_z ℓ (φ pq.1) pq.1.1 pq.1.2 : ℂ)) := by
  rw [filterTransmission2D_def, transmissionOfReactance_def]

/-- Exact reactance-sum representation of `finsetFilterTransmission2D` on `layerTransmission2D`
for any finite set $s \subset \mathbb{Z}^2$ of non-singular 2D waveguide connections. -/
theorem finsetFilterTransmission2D_eq_transmissionOfReactance
    (s : Finset (ℤ × ℤ)) (k k_y k_z ℓ : ℝ) (n ℓ_mat φ : ℤ × ℤ → ℝ)
    (hsin : ∀ pq ∈ s, n pq * Real.sin (k * n pq * ℓ_mat pq) ≠ 0) :
    finsetFilterTransmission2D s (fun pq ↦
      layerTransmission2D (k : ℂ) (n pq : ℂ) (ℓ_mat pq : ℂ) (k_y : ℂ) (k_z : ℂ) (ℓ : ℂ)
        (φ pq : ℂ) pq.1 pq.2) =
      transmissionOfReactance (∑ pq ∈ s,
        (modeReactance2D k (n pq) (ℓ_mat pq) k_y k_z ℓ (φ pq) pq.1 pq.2 : ℂ)) := by
  rw [finsetFilterTransmission2D_def, transmissionOfReactance_def,
    Finset.sum_congr rfl fun pq hpq ↦
      (one_div_layerTransmission2D_sub_one_real pq.1 pq.2 (hsin pq hpq)).2,
    ← Finset.mul_sum]
  ring_nf

/-- Equality between the infinite-connection 2D cascade `infiniteFilterTransmission2D` on
`layerTransmission2D` and the reactance series `filterTransmission2D`. -/
theorem infiniteFilterTransmission2D_eq_filterTransmission2D
    (k k_y k_z ℓ : ℝ) (n ℓ_mat φ : ℤ × ℤ → ℝ)
    (hsin : ∀ pq : halfLattice2D, n pq.1 * Real.sin (k * n pq.1 * ℓ_mat pq.1) ≠ 0)
    (hsumm : Summable (fun pq : halfLattice2D ↦
      modeReactance2D k (n pq.1) (ℓ_mat pq.1) k_y k_z ℓ (φ pq.1) pq.1.1 pq.1.2)) :
    infiniteFilterTransmission2D (fun pq ↦
      layerTransmission2D (k : ℂ) (n pq.1 : ℂ) (ℓ_mat pq.1 : ℂ) (k_y : ℂ) (k_z : ℂ) (ℓ : ℂ)
        (φ pq.1 : ℂ) pq.1.1 pq.1.2) =
      filterTransmission2D k k_y k_z ℓ n ℓ_mat φ := by
  rw [infiniteFilterTransmission2D_def, filterTransmission2D_def]
  simp_rw [(one_div_layerTransmission2D_sub_one_real _ _ (hsin _)).2]
  rw [((Complex.summable_ofReal.mpr hsumm).hasSum.mul_left (-I)).tsum_eq]; ring_nf

end ScatteringAndCascade2D

section ExactForwardConstruction2D

/-- Active 2D half-lattice offsets $(p, q) \in \Omega$ whose target reactance Fourier harmonic is
nonzero ($a_{0,0} \ne 0$ at $(0, 0)$, and $a_{p,q} \ne 0 \lor b_{p,q} \ne 0$ for
$(p, q) \in \Omega \setminus \{(0, 0)\}$). -/
def activeModes2D (ℓ : ℝ) (F : ℝ → ℝ → ℝ) : Set (ℤ × ℤ) :=
  {pq : ℤ × ℤ | pq ∈ halfLattice2D ∧
    ((pq = (0, 0) ∧ fourierCosZero2D ℓ F ≠ 0) ∨
      (pq ≠ (0, 0) ∧ (fourierCos2D ℓ F pq.1 pq.2 ≠ 0 ∨ fourierSin2D ℓ F pq.1 pq.2 ≠ 0)))}

lemma activeModes2D_def (ℓ : ℝ) (F : ℝ → ℝ → ℝ) :
    activeModes2D ℓ F =
      {pq : ℤ × ℤ | pq ∈ halfLattice2D ∧
        ((pq = (0, 0) ∧ fourierCosZero2D ℓ F ≠ 0) ∨
          (pq ≠ (0, 0) ∧ (fourierCos2D ℓ F pq.1 pq.2 ≠ 0 ∨ fourierSin2D ℓ F pq.1 pq.2 ≠ 0)))} := by
  rfl

/-- Membership characterization of `activeModes2D`. -/
@[simp]
theorem mem_activeModes2D_iff (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (pq : ℤ × ℤ) :
    pq ∈ activeModes2D ℓ F ↔ pq ∈ halfLattice2D ∧
      ((pq = (0, 0) ∧ fourierCosZero2D ℓ F ≠ 0) ∨
        (pq ≠ (0, 0) ∧ (fourierCos2D ℓ F pq.1 pq.2 ≠ 0 ∨ fourierSin2D ℓ F pq.1 pq.2 ≠ 0))) := by
  rfl

/-- Evaluating `modeReactance2D` at synthesized $(n_{p,q}, \phi_{p,q}, \ell_{p,q})$ recovers
$a_{p,q}\cos(k_y p\ell + k_z q\ell) + b_{p,q}\sin(k_y p\ell + k_z q\ell)$. -/
theorem modeReactance2D_synth {k ky kz ℓ a b : ℝ} (hk : k ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (p q Q : ℤ) :
    modeReactance2D k (synthRefractiveIndex a b)
      (synthBondLength k (synthRefractiveIndex a b) Q) ky kz ℓ
      (synthMagneticPhase a b Q) p q =
    a * Real.cos (ky * p * ℓ + kz * q * ℓ) + b * Real.sin (ky * p * ℓ + kz * q * ℓ) := by
  have h1 := layerReactance_synth (k := k) (ky := ky * p + kz * q) (ℓ := ℓ) hk hab 1 Q
  have hlhs : layerReactance (k : ℂ) (synthRefractiveIndex a b : ℂ)
      (synthBondLength k (synthRefractiveIndex a b) Q : ℂ) ((ky * p + kz * q : ℝ) : ℂ) (ℓ : ℂ)
      (synthMagneticPhase a b Q : ℂ) 1 =
      (modeReactance2D k (synthRefractiveIndex a b)
        (synthBondLength k (synthRefractiveIndex a b) Q) ky kz ℓ
        (synthMagneticPhase a b Q) p q : ℂ) := by
    rw [layerReactance_def, modeReactance2D_def]; push_cast; ring_nf
  rw [hlhs] at h1; simpa [add_mul] using Complex.ofReal_inj.mp h1

/-- Whenever $a_{p,q} \neq 0$, there exists a nonnegative resonant index
$Q_{p,q} \ge \mathrm{minResonantIndex2D}(k, n_{p,q}, \ell, p, q)$ for which `synthMagneticPhase`
coincides with principal-branch `synthMagneticPhaseArctan`. -/
theorem exists_resonantIndex2D_arctan {k ℓ a b : ℝ} (ha : a ≠ 0) (p q : ℤ) :
    ∃ Q : ℤ, 0 ≤ Q ∧ minResonantIndex2D k (synthRefractiveIndex a b) ℓ p q ≤ Q ∧
      synthMagneticPhase a b Q = synthMagneticPhaseArctan a b := by
  obtain ⟨Q, hQ0, hQB, hsign⟩ := exists_resonantIndex_arctan_sign ha
    (minResonantIndex2D k (synthRefractiveIndex a b) ℓ p q : ℝ)
  exact ⟨Q, hQ0, Int.cast_le.mp hQB, synthMagneticPhase_eq_arctan hsign⟩

private def halfLatticeZeroEquiv :
    Unit ⊕ {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ≃ halfLattice2D where
  toFun | Sum.inl () => ⟨(0, 0), zero_mem_halfLattice2D⟩ | Sum.inr pq => ⟨pq.1, pq.2.1⟩
  invFun pq := if h0 : pq.1 = (0, 0) then Sum.inl () else Sum.inr ⟨pq.1, pq.2, h0⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨pq, hpq, h0⟩ => by dsimp only; split_ifs with h0'; exacts [absurd h0' h0, rfl]
  right_inv pq := by dsimp only; split_ifs with h0; exacts [Subtype.ext h0.symm, rfl]

private def activeModes2DEquiv (ℓ : ℝ) (F : ℝ → ℝ → ℝ) :
    activeModes2D ℓ F ≃ {pq : halfLattice2D // pq.1 ∈ activeModes2D ℓ F} where
  toFun pq := ⟨⟨pq.1, pq.2.1⟩, pq.2⟩
  invFun pq := ⟨pq.1.1, pq.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unrestricted 2D exact forward construction: for every continuous $2\pi/\ell$-periodic passive
transmission intensity $T_{\mathrm{mag}} : \mathbb{R}^2 \to (0, 1]$ whose target reactance
$F = \sqrt{1 / T_{\mathrm{mag}} - 1}$ has summable half-lattice cosine and sine Fourier
coefficients, the synthesized waveguide network on `activeModes2D ℓ F` defines a periodic metric
multigraph `supportFilterMetricGraph2D` with positive refractive indices, positive non-resonant
bond lengths exceeding $\ell \sqrt{p^2 + q^2}$ off the origin, and exact transmission intensity
$|T(k, k_y, k_z)|^2 = T_{\mathrm{mag}}(k_y, k_z)$ for all $(k_y, k_z) \in \mathbb{R}^2$. -/
theorem exact_forward_construction_support_2D {k ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (T_mag : ℝ → ℝ → ℝ)
    (hcont : Continuous (Function.uncurry T_mag))
    (hper_y : ∀ ky kz, T_mag (ky + 2 * Real.pi / ℓ) kz = T_mag ky kz)
    (hper_z : ∀ ky kz, T_mag ky (kz + 2 * Real.pi / ℓ) = T_mag ky kz)
    (hpos : ∀ ky kz, 0 < T_mag ky kz) (hle : ∀ ky kz, T_mag ky kz ≤ 1)
    (hsumm_cos : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierCos2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1.1 pq.1.2))
    (hsumm_sin : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierSin2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1.1 pq.1.2))
    (Q : ℤ × ℤ → ℤ) (hQ0 : 0 ≤ Q (0, 0))
    (hQ : ∀ pq ∈ activeModes2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)),
      pq ≠ (0, 0) →
      minResonantIndex2D k
        (synthRefractiveIndex
          (fourierCos2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1 pq.2)
          (fourierSin2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1 pq.2))
        ℓ pq.1 pq.2 ≤ Q pq) :
    let F := fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)
    let S := activeModes2D ℓ F
    let a₀₀ := fourierCosZero2D ℓ F
    let a := fun p q ↦ fourierCos2D ℓ F p q
    let b := fun p q ↦ fourierSin2D ℓ F p q
    let n : ℤ × ℤ → ℝ := fun pq ↦
      if pq = (0, 0) then synthRefractiveIndex a₀₀ 0
      else synthRefractiveIndex (a pq.1 pq.2) (b pq.1 pq.2)
    let φ : ℤ × ℤ → ℝ := fun pq ↦
      if pq = (0, 0) then synthMagneticPhase a₀₀ 0 (Q (0, 0))
      else synthMagneticPhase (a pq.1 pq.2) (b pq.1 pq.2) (Q pq)
    let ℓ_mat : ℤ × ℤ → ℝ := fun pq ↦ synthBondLength k (n pq) (Q pq)
    (∀ pq : S, 0 < n pq.1) ∧
    (∃ hℓ_pos : ∀ pq : S, 0 < ℓ_mat pq.1,
      ∀ (mn : ℤ × ℤ) (pq : S), pq.1 ≠ (0, 0) →
        euclideanSeparation2D ℓ pq.1.1 pq.1.2 ≤
          (supportFilterMetricGraph2D S (fun pq ↦ ℓ_mat pq.1) hℓ_pos).edgeLen (mn, pq)) ∧
    (∀ pq : S, n pq.1 * Real.sin (k * n pq.1 * ℓ_mat pq.1) ≠ 0) ∧
    (∀ ky kz : ℝ,
      ‖subtypeFilterTransmission (fun pq : S ↦
        layerTransmission2D (k : ℂ) (n pq.1 : ℂ) (ℓ_mat pq.1 : ℂ) (ky : ℂ) (kz : ℂ) (ℓ : ℂ)
          (φ pq.1 : ℂ) pq.1.1 pq.1.2)‖ ^ 2 = T_mag ky kz) := by
  intro F S a₀₀ a b n φ ℓ_mat
  have hcontF : Continuous (Function.uncurry F) :=
    continuous_reactanceOfIntensity_comp hcont fun p ↦ hpos p.1 p.2
  have hn_pos (pq : S) : 0 < n pq.1 := by
    rcases ((mem_activeModes2D_iff ℓ F pq.1).mp pq.2).2 with ⟨h0, ha0⟩ | ⟨hne, hab⟩
    · simp only [n, h0, ↓reduceIte]; exact synthRefractiveIndex_pos (Or.inl ha0)
    · simp only [n, hne, ↓reduceIte]; exact synthRefractiveIndex_pos hab
  have hℓ_pos (pq : S) : 0 < ℓ_mat pq.1 := by
    rw [synthBondLength_pos_iff hk (hn_pos pq)]
    rcases ((mem_activeModes2D_iff ℓ F pq.1).mp pq.2).2 with ⟨h0, _⟩ | ⟨hne, _⟩
    · rwa [h0]
    · have hmin0 := minResonantIndex2D_nonneg pq.1.1 pq.1.2 hk (hn_pos pq) hℓ
      have hn_eq : n pq.1 = synthRefractiveIndex (a pq.1.1 pq.1.2) (b pq.1.1 pq.1.2) := by
        simp [n, hne]
      rw [hn_eq] at hmin0
      exact hmin0.trans (hQ pq.1 pq.2 hne)
  have hlen (mn : ℤ × ℤ) (pq : S) (hne : pq.1 ≠ (0, 0)) :
      euclideanSeparation2D ℓ pq.1.1 pq.1.2 ≤
        (supportFilterMetricGraph2D S (fun pq ↦ ℓ_mat pq.1) hℓ_pos).edgeLen (mn, pq) := by
    rcases ((mem_activeModes2D_iff ℓ F pq.1).mp pq.2).2 with ⟨h0, _⟩ | ⟨_, hab⟩
    · exact absurd h0 hne
    · simp only [supportFilterMetricGraph2D_edgeLen, ℓ_mat, n, hne, ↓reduceIte]
      exact minResonantIndex2D_spec hk (synthRefractiveIndex_pos hab) (hQ pq.1 pq.2 hne)
  have hsin_ne (pq : S) : n pq.1 * Real.sin (k * n pq.1 * ℓ_mat pq.1) ≠ 0 :=
    mul_sin_synthBondLength_ne_zero hk.ne' (hn_pos pq).ne' (Q pq.1)
  refine ⟨hn_pos, ⟨hℓ_pos, hlen⟩, hsin_ne, fun ky kz ↦ ?_⟩
  have hfour := hasSum_fourier2D_of_summable ℓ F hℓ hcontF
    (fun ky' kz' ↦ by simp only [F, hper_y ky' kz'])
    (fun ky' kz' ↦ by simp only [F, hper_z ky' kz']) hsumm_cos hsumm_sin ky kz
  let g_omega : halfLattice2D → ℝ := fun pq ↦
    if pq.1 = (0, 0) then a₀₀
    else a pq.1.1 pq.1.2 * Real.cos (ky * pq.1.1 * ℓ + kz * pq.1.2 * ℓ) +
      b pq.1.1 pq.1.2 * Real.sin (ky * pq.1.1 * ℓ + kz * pq.1.2 * ℓ)
  have hsum_pos : HasSum (fun pq ↦ g_omega (halfLatticeZeroEquiv (Sum.inr pq))) (F ky kz - a₀₀) :=
    hfour.congr_fun fun pq ↦ by
      have h0 : pq.1 ≠ (0, 0) := fun h ↦ pq.2.2 h
      simp [g_omega, halfLatticeZeroEquiv, h0, a, b]
  have h0_sum : HasSum (fun _ : Unit ↦ g_omega (halfLatticeZeroEquiv (Sum.inl ()))) a₀₀ := by
    simp [g_omega, halfLatticeZeroEquiv]
  have hsum_omega : HasSum g_omega (F ky kz) := by
    simpa [add_sub_cancel] using
      (halfLatticeZeroEquiv.hasSum_iff (f := g_omega)).mp (h0_sum.sum hsum_pos)
  let S_omega : Set halfLattice2D := {pq : halfLattice2D | pq.1 ∈ S}
  have hsupp : Function.support g_omega ⊆ S_omega := fun pq hpq ↦ by
    rw [Function.mem_support] at hpq
    by_cases h0 : pq.1 = (0, 0)
    · simp only [g_omega, h0, ↓reduceIte] at hpq
      exact ⟨pq.2, Or.inl ⟨h0, hpq⟩⟩
    · simp only [g_omega, h0, ↓reduceIte] at hpq
      refine ⟨pq.2, Or.inr ⟨h0, ?_⟩⟩
      by_contra hnot
      push Not at hnot
      exact hpq (by rw [show a pq.1.1 pq.1.2 = 0 from hnot.1,
        show b pq.1.1 pq.1.2 = 0 from hnot.2]; ring)
  have hsum_sub_omega : HasSum (fun pq : S_omega ↦ g_omega pq.1) (F ky kz) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hsum_omega
  have hsum_sub : HasSum (fun pq : S ↦ g_omega ⟨pq.1, pq.2.1⟩) (F ky kz) :=
    (activeModes2DEquiv ℓ F).hasSum_iff.mpr hsum_sub_omega
  have hreac (pq : S) :
      modeReactance2D k (n pq.1) (ℓ_mat pq.1) ky kz ℓ (φ pq.1) pq.1.1 pq.1.2 =
        g_omega ⟨pq.1, pq.2.1⟩ := by
    rcases ((mem_activeModes2D_iff ℓ F pq.1).mp pq.2).2 with ⟨h0, ha0⟩ | ⟨hne, hab⟩
    · simp only [h0, n, φ, ℓ_mat, g_omega, ↓reduceIte]
      rw [modeReactance2D_synth hk.ne' (Or.inl ha0) 0 0 (Q (0, 0))]; simp [a₀₀, F]
    · simp only [n, φ, ℓ_mat, g_omega, hne, ↓reduceIte]
      exact modeReactance2D_synth hk.ne' hab pq.1.1 pq.1.2 (Q pq.1)
  have hsum_c : HasSum (fun pq : S ↦
      (modeReactance2D k (n pq.1) (ℓ_mat pq.1) ky kz ℓ (φ pq.1) pq.1.1 pq.1.2 : ℂ))
      (F ky kz : ℂ) :=
    (Complex.ofRealCLM.hasSum hsum_sub).congr_fun fun pq ↦ by simp [hreac pq]
  rw [subtypeFilterTransmission_eq_transmissionOfReactance _ _
    (fun pq : S ↦ (one_div_layerTransmission2D_sub_one_real pq.1.1 pq.1.2 (hsin_ne pq)).2)
    hsum_c.summable, hsum_c.tsum_eq]
  exact normSq_transmissionOfReactance_reactanceOfIntensity (hpos ky kz) (hle ky kz)

/-- Full $\Omega$-indexed 2D exact forward construction: for any continuous $2\pi/\ell$-periodic
prescribed transmission intensity $T_{\mathrm{mag}} : \mathbb{R}^2 \to (0, 1]$ whose target
reactance $F = \sqrt{1/T_{\mathrm{mag}} - 1}$ has non-vanishing summable Fourier modes on $\Omega$,
synthesized parameters $(n_{p,q}, \phi_{p,q}, \ell_{p,q})$ yield positive refractive indices,
positive non-resonant bond lengths on `filterMetricGraph2D` exceeding $\ell \sqrt{p^2 + q^2}$ off
the origin, and $|T(k, k_y, k_z)|^2 = T_{\mathrm{mag}}(k_y, k_z)$ in both cascade and series
forms. -/
theorem exact_forward_construction_2D {k ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (T_mag : ℝ → ℝ → ℝ)
    (hcont : Continuous (Function.uncurry T_mag))
    (hper_y : ∀ ky kz, T_mag (ky + 2 * Real.pi / ℓ) kz = T_mag ky kz)
    (hper_z : ∀ ky kz, T_mag ky (kz + 2 * Real.pi / ℓ) = T_mag ky kz)
    (hpos : ∀ ky kz, 0 < T_mag ky kz) (hle : ∀ ky kz, T_mag ky kz ≤ 1)
    (ha₀₀ : fourierCosZero2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) ≠ 0)
    (hab : ∀ pq ∈ halfLattice2D \ {(0, 0)},
      fourierCos2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1 pq.2 ≠ 0 ∨
        fourierSin2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1 pq.2 ≠ 0)
    (hsumm_cos : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierCos2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1.1 pq.1.2))
    (hsumm_sin : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierSin2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1.1 pq.1.2))
    (Q : ℤ × ℤ → ℤ) (hQ0 : 0 ≤ Q (0, 0))
    (hQ : ∀ pq ∈ halfLattice2D \ {(0, 0)},
      minResonantIndex2D k
        (synthRefractiveIndex
          (fourierCos2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1 pq.2)
          (fourierSin2D ℓ (fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)) pq.1 pq.2))
        ℓ pq.1 pq.2 ≤ Q pq) :
    let F := fun ky kz ↦ reactanceOfIntensity (T_mag ky kz)
    let a₀₀ := fourierCosZero2D ℓ F
    let a := fun p q ↦ fourierCos2D ℓ F p q
    let b := fun p q ↦ fourierSin2D ℓ F p q
    let n : ℤ × ℤ → ℝ := fun pq ↦
      if pq = (0, 0) then synthRefractiveIndex a₀₀ 0
      else synthRefractiveIndex (a pq.1 pq.2) (b pq.1 pq.2)
    let φ : ℤ × ℤ → ℝ := fun pq ↦
      if pq = (0, 0) then synthMagneticPhase a₀₀ 0 (Q (0, 0))
      else synthMagneticPhase (a pq.1 pq.2) (b pq.1 pq.2) (Q pq)
    let ℓ_mat : ℤ × ℤ → ℝ := fun pq ↦ synthBondLength k (n pq) (Q pq)
    (∀ pq ∈ halfLattice2D, 0 < n pq) ∧
    (∃ hℓ_pos : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1,
      ∀ (mn : ℤ × ℤ) (pq : ℤ × ℤ) (hpq : pq ∈ halfLattice2D \ {(0, 0)}),
        euclideanSeparation2D ℓ pq.1 pq.2 ≤
          (filterMetricGraph2D ℓ_mat hℓ_pos).edgeLen (mn, ⟨pq, hpq.1⟩)) ∧
    (∀ pq ∈ halfLattice2D, n pq * Real.sin (k * n pq * ℓ_mat pq) ≠ 0) ∧
    (∀ ky kz : ℝ,
      ‖infiniteFilterTransmission2D (fun pq ↦
        layerTransmission2D (k : ℂ) (n pq.1 : ℂ) (ℓ_mat pq.1 : ℂ) (ky : ℂ) (kz : ℂ) (ℓ : ℂ)
          (φ pq.1 : ℂ) pq.1.1 pq.1.2)‖ ^ 2 = T_mag ky kz ∧
      ‖filterTransmission2D k ky kz ℓ n ℓ_mat φ‖ ^ 2 = T_mag ky kz) := by
  intro F a₀₀ a b n φ ℓ_mat
  have hcontF : Continuous (Function.uncurry F) :=
    continuous_reactanceOfIntensity_comp hcont fun p ↦ hpos p.1 p.2
  have hn_pos (pq : ℤ × ℤ) (hpq : pq ∈ halfLattice2D) : 0 < n pq := by
    by_cases h0 : pq = (0, 0) <;> simp only [n, h0, ↓reduceIte]
    · exact synthRefractiveIndex_pos (Or.inl ha₀₀)
    · exact synthRefractiveIndex_pos (hab pq ⟨hpq, h0⟩)
  have hℓ_pos (pq : halfLattice2D) : 0 < ℓ_mat pq.1 := by
    rw [synthBondLength_pos_iff hk (hn_pos pq.1 pq.2)]
    by_cases h0 : pq.1 = (0, 0)
    · rwa [h0]
    · have hmin0 := minResonantIndex2D_nonneg pq.1.1 pq.1.2 hk (hn_pos pq.1 pq.2) hℓ
      have hn_eq : n pq.1 = synthRefractiveIndex (a pq.1.1 pq.1.2) (b pq.1.1 pq.1.2) := by
        simp [n, h0]
      rw [hn_eq] at hmin0
      exact hmin0.trans (hQ pq.1 ⟨pq.2, h0⟩)
  have hlen (mn pq : ℤ × ℤ) (hpq : pq ∈ halfLattice2D \ {(0, 0)}) :
      euclideanSeparation2D ℓ pq.1 pq.2 ≤
        (filterMetricGraph2D ℓ_mat hℓ_pos).edgeLen (mn, ⟨pq, hpq.1⟩) := by
    have h0 : pq ≠ (0, 0) := fun h ↦ hpq.2 h
    simp only [filterMetricGraph2D_edgeLen, ℓ_mat, n, h0, ↓reduceIte]
    exact minResonantIndex2D_spec hk (synthRefractiveIndex_pos (hab pq hpq)) (hQ pq hpq)
  have hsin_ne (pq : ℤ × ℤ) (hpq : pq ∈ halfLattice2D) :
      n pq * Real.sin (k * n pq * ℓ_mat pq) ≠ 0 :=
    mul_sin_synthBondLength_ne_zero hk.ne' (hn_pos pq hpq).ne' (Q pq)
  refine ⟨hn_pos, ⟨hℓ_pos, hlen⟩, hsin_ne, fun ky kz ↦ ?_⟩
  have hfour := hasSum_fourier2D_of_summable ℓ F hℓ hcontF
    (fun ky' kz' ↦ by simp only [F, hper_y ky' kz'])
    (fun ky' kz' ↦ by simp only [F, hper_z ky' kz']) hsumm_cos hsumm_sin ky kz
  let g_omega : halfLattice2D → ℝ := fun pq ↦
    modeReactance2D k (n pq.1) (ℓ_mat pq.1) ky kz ℓ (φ pq.1) pq.1.1 pq.1.2
  have hsum_pos : HasSum (fun pq ↦ g_omega (halfLatticeZeroEquiv (Sum.inr pq))) (F ky kz - a₀₀) :=
    hfour.congr_fun fun pq ↦ by
      have h0 : pq.1 ≠ (0, 0) := fun h ↦ pq.2.2 h
      change modeReactance2D k (n pq.1) (ℓ_mat pq.1) ky kz ℓ (φ pq.1) pq.1.1 pq.1.2 = _
      simp only [n, φ, ℓ_mat, h0, ↓reduceIte]
      exact modeReactance2D_synth hk.ne' (hab pq.1 pq.2) pq.1.1 pq.1.2 (Q pq.1)
  have h0_sum : HasSum (fun _ : Unit ↦ g_omega (halfLatticeZeroEquiv (Sum.inl ()))) a₀₀ := by
    have hterm0 : modeReactance2D k (n (0, 0)) (ℓ_mat (0, 0)) ky kz ℓ (φ (0, 0)) 0 0 = a₀₀ := by
      simp only [n, φ, ℓ_mat, ↓reduceIte]
      rw [modeReactance2D_synth hk.ne' (Or.inl ha₀₀) 0 0 (Q (0, 0))]; simp [a₀₀, F]
    simp [g_omega, halfLatticeZeroEquiv, hterm0]
  have hsum_omega : HasSum g_omega (F ky kz) := by
    simpa [add_sub_cancel] using
      (halfLatticeZeroEquiv.hasSum_iff (f := g_omega)).mp (h0_sum.sum hsum_pos)
  have htsumC : (∑' pq : halfLattice2D, (g_omega pq : ℂ)) = (F ky kz : ℂ) := by
    rw [← Complex.ofReal_tsum, hsum_omega.tsum_eq]
  have hnorm : ‖filterTransmission2D k ky kz ℓ n ℓ_mat φ‖ ^ 2 = T_mag ky kz := by
    rw [filterTransmission2D_eq_transmissionOfReactance, htsumC]
    exact normSq_transmissionOfReactance_reactanceOfIntensity (hpos ky kz) (hle ky kz)
  rw [infiniteFilterTransmission2D_eq_filterTransmission2D k ky kz ℓ n ℓ_mat φ
    (fun pq ↦ hsin_ne pq.1 pq.2) hsum_omega.summable, hnorm]
  exact ⟨rfl, rfl⟩

end ExactForwardConstruction2D

section Witnesses2D

/-- Concrete finite-valency 2D filter realization for
$T_{\mathrm{mag}}(k_y, k_z) = 1 / (1 + (2 + \cos k_y + \sin k_z)^2)$ at $k = 1$, $\ell = 1$ on
active connections $\{(0, 0), (1, 0), (0, 1)\}$ including pure-sine mode $(0, 1)$, verifying
$n_{p,q} \sin(k n_{p,q} \ell_{p,q}) \neq 0$ on every active connection. -/
theorem concrete_single_harmonic_filter_2D :
    let active : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
    let T_mag : ℝ → ℝ → ℝ := fun ky kz ↦ 1 / (1 + (2 + Real.cos ky + Real.sin kz) ^ 2)
    let n : ℤ × ℤ → ℝ := fun pq ↦ if pq = (0, 0) then 1 / 2 else 1
    let φ : ℤ × ℤ → ℝ := fun pq ↦ if pq = (0, 1) then Real.pi / 2 else 0
    let ℓ_mat : ℤ × ℤ → ℝ := fun pq ↦ if pq = (0, 0) then Real.pi else Real.pi / 2
    (∀ pq ∈ active, pq ∈ halfLattice2D ∧ 0 < n pq ∧ 0 < ℓ_mat pq) ∧
    (∀ pq ∈ active, pq ≠ (0, 0) → euclideanSeparation2D 1 pq.1 pq.2 ≤ ℓ_mat pq) ∧
    (∀ pq ∈ active, n pq * Real.sin (1 * n pq * ℓ_mat pq) ≠ 0) ∧
    (∀ ky kz, 0 < T_mag ky kz ∧ T_mag ky kz ≤ 1) ∧
    (∀ ky kz : ℝ,
      ‖finsetFilterTransmission2D active (fun pq ↦
        layerTransmission2D 1 (n pq : ℂ) (ℓ_mat pq : ℂ) (ky : ℂ) (kz : ℂ) 1
          (φ pq : ℂ) pq.1 pq.2)‖ ^ 2 = T_mag ky kz) := by
  intro active T_mag n φ ℓ_mat
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hsin_active (pq : ℤ × ℤ) (hpq : pq ∈ active) :
      n pq * Real.sin (1 * n pq * ℓ_mat pq) ≠ 0 := by
    simp only [active, Finset.mem_insert, Finset.mem_singleton] at hpq
    rcases hpq with rfl | rfl | rfl
    · simp only [n, ℓ_mat, ↓reduceIte, show (1 : ℝ) * (1 / 2) * Real.pi = Real.pi / 2 by ring,
        Real.sin_pi_div_two]; norm_num
    · simp [n, ℓ_mat, Real.sin_pi_div_two]
    · simp [n, ℓ_mat, Real.sin_pi_div_two]
  refine ⟨fun pq hpq ↦ ?_, fun pq hpq hne ↦ ?_, hsin_active, fun ky kz ↦ ?_, fun ky kz ↦ ?_⟩
  · simp only [active, Finset.mem_insert, Finset.mem_singleton] at hpq
    rcases hpq with rfl | rfl | rfl
    · exact ⟨zero_mem_halfLattice2D, by simp [n], by simp [ℓ_mat, Real.pi_pos]⟩
    · exact ⟨(mem_halfLattice2D_iff _).mpr (Or.inr (Or.inl zero_lt_one)), by simp [n],
        by simpa [ℓ_mat] using hpi2⟩
    · exact ⟨(mem_halfLattice2D_iff _).mpr (Or.inr (Or.inr ⟨rfl, zero_lt_one⟩)), by simp [n],
        by simpa [ℓ_mat] using hpi2⟩
  · rw [euclideanSeparation2D_def]
    simp only [active, Finset.mem_insert, Finset.mem_singleton] at hpq
    rcases hpq with rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [ℓ_mat]; linarith [Real.two_le_pi]
    · simp [ℓ_mat]; linarith [Real.two_le_pi]
  · have hden : 1 ≤ 1 + (2 + Real.cos ky + Real.sin kz) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact ⟨div_pos zero_lt_one (by linarith), (div_le_one (by linarith)).mpr hden⟩
  · have heq := finsetFilterTransmission2D_eq_transmissionOfReactance active 1 ky kz 1 n ℓ_mat φ
      hsin_active
    simp only [Complex.ofReal_one] at heq
    rw [heq, show active = {(0, 0), (1, 0), (0, 1)} from rfl, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hm00 : modeReactance2D 1 (n (0, 0)) (ℓ_mat (0, 0)) ky kz 1 (φ (0, 0)) 0 0 = 2 := by
      simp [n, ℓ_mat, φ, modeReactance2D_def, show (2⁻¹ : ℝ) * Real.pi = Real.pi / 2 by ring]
    have hm10 : modeReactance2D 1 (n (1, 0)) (ℓ_mat (1, 0)) ky kz 1 (φ (1, 0)) 1 0 =
        Real.cos ky := by simp [n, ℓ_mat, φ, modeReactance2D_def]
    have hm01 : modeReactance2D 1 (n (0, 1)) (ℓ_mat (0, 1)) ky kz 1 (φ (0, 1)) 0 1 =
        Real.sin kz := by simp [n, ℓ_mat, φ, modeReactance2D_def, Real.cos_sub]
    rw [hm00, hm10, hm01, show ((2 : ℝ) : ℂ) + ((Real.cos ky : ℂ) + (Real.sin kz : ℂ)) =
      ((2 + Real.cos ky + Real.sin kz : ℝ) : ℂ) by push_cast; ring,
      normSq_transmissionOfReactance_real]

/-- Smooth strictly passive 2D target transmission intensity
$T_{\mathrm{mag}}(k_y, k_z) = 1 / (1 + \mathrm{poissonReactance2D}(\ell, k_y, k_z)^2)$. -/
noncomputable def poissonIntensity2D (ℓ ky kz : ℝ) : ℝ :=
  1 / (1 + poissonReactance2D ℓ ky kz ^ 2)

lemma poissonIntensity2D_def (ℓ ky kz : ℝ) :
    poissonIntensity2D ℓ ky kz = 1 / (1 + poissonReactance2D ℓ ky kz ^ 2) := by rfl

/-- Joint infinite-harmonic 2D non-vacuity theorem: for every $k > 0$ and $\ell > 0$,
`poissonIntensity2D ℓ` satisfies every hypothesis of `exact_forward_construction_2D` jointly across
all modes in $\Omega$ and admits synthesized network parameters $(n, \ell_{\mathrm{mat}}, \phi)$ on
`filterMetricGraph2D` realizing `poissonIntensity2D ℓ` identically on $\mathbb{R}^2$. -/
theorem poisson_infinite_filter_2D {k ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    let F := fun ky kz ↦ reactanceOfIntensity (poissonIntensity2D ℓ ky kz)
    F = poissonReactance2D ℓ ∧
    fourierCosZero2D ℓ F = 1 ∧
    (∀ pq ∈ halfLattice2D \ {(0, 0)},
      fourierCos2D ℓ F pq.1 pq.2 = 2 * (2⁻¹ : ℝ) ^ (pq.1.natAbs + pq.2.natAbs) ∧
        fourierSin2D ℓ F pq.1 pq.2 = 0) ∧
    ∃ n ℓ_mat φ : ℤ × ℤ → ℝ,
      (∀ pq ∈ halfLattice2D, 0 < n pq) ∧
      (∃ hℓ_pos : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1,
        ∀ (mn : ℤ × ℤ) (pq : ℤ × ℤ) (hpq : pq ∈ halfLattice2D \ {(0, 0)}),
          euclideanSeparation2D ℓ pq.1 pq.2 ≤
            (filterMetricGraph2D ℓ_mat hℓ_pos).edgeLen (mn, ⟨pq, hpq.1⟩)) ∧
      (∀ pq ∈ halfLattice2D, n pq * Real.sin (k * n pq * ℓ_mat pq) ≠ 0) ∧
      (∀ ky kz : ℝ,
        ‖infiniteFilterTransmission2D (fun pq ↦
          layerTransmission2D (k : ℂ) (n pq.1 : ℂ) (ℓ_mat pq.1 : ℂ) (ky : ℂ) (kz : ℂ) (ℓ : ℂ)
            (φ pq.1 : ℂ) pq.1.1 pq.1.2)‖ ^ 2 = poissonIntensity2D ℓ ky kz ∧
        ‖filterTransmission2D k ky kz ℓ n ℓ_mat φ‖ ^ 2 = poissonIntensity2D ℓ ky kz) := by
  intro F
  have hF_nonneg (ky kz : ℝ) : 0 ≤ poissonReactance2D ℓ ky kz := by
    rw [poissonReactance2D_def]
    have hy : 0 < 5 - 4 * Real.cos (ky * ℓ) := by linarith [Real.cos_le_one (ky * ℓ)]
    have hz : 0 < 5 - 4 * Real.cos (kz * ℓ) := by linarith [Real.cos_le_one (kz * ℓ)]
    positivity
  have hF_eq : F = poissonReactance2D ℓ := funext fun ky ↦ funext fun kz ↦ by
    dsimp only [F]
    rw [poissonIntensity2D_def, reactanceOfIntensity_one_div_one_add_sq (hF_nonneg ky kz)]
  obtain ⟨h00, hcos, hsin⟩ := fourier_poissonReactance2D hℓ
  have hsumm_cos : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierCos2D ℓ F pq.1.1 pq.1.2) :=
    (summable_fourierCos2D_poissonReactance2D hℓ).congr fun _ ↦ by rw [hF_eq]
  have hsumm_sin : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierSin2D ℓ F pq.1.1 pq.1.2) := summable_zero.congr fun _ ↦ by rw [hF_eq, hsin]
  let Q : ℤ × ℤ → ℤ := fun pq ↦ if pq = (0, 0) then 0
    else minResonantIndex2D k (synthRefractiveIndex (fourierCos2D ℓ F pq.1 pq.2)
      (fourierSin2D ℓ F pq.1 pq.2)) ℓ pq.1 pq.2
  have hcontT : Continuous (Function.uncurry (poissonIntensity2D ℓ)) := by
    have hrew : Function.uncurry (poissonIntensity2D ℓ) = fun p : ℝ × ℝ ↦
        1 / (1 + Function.uncurry (poissonReactance2D ℓ) p ^ 2) := by
      ext ⟨ky, kz⟩; exact poissonIntensity2D_def ℓ ky kz
    rw [hrew]
    exact continuous_const.div
      (continuous_const.add ((continuous_poissonReactance2D ℓ).pow 2)) fun _ ↦ by positivity
  have ha₀₀ : fourierCosZero2D ℓ F ≠ 0 := by rw [hF_eq, h00]; exact one_ne_zero
  have hab : ∀ pq ∈ halfLattice2D \ {(0, 0)},
      fourierCos2D ℓ F pq.1 pq.2 ≠ 0 ∨ fourierSin2D ℓ F pq.1 pq.2 ≠ 0 :=
    fun pq _ ↦ Or.inl (by rw [hF_eq, hcos]; positivity)
  have hQ : ∀ pq ∈ halfLattice2D \ {(0, 0)},
      minResonantIndex2D k (synthRefractiveIndex (fourierCos2D ℓ F pq.1 pq.2)
        (fourierSin2D ℓ F pq.1 pq.2)) ℓ pq.1 pq.2 ≤ Q pq := fun pq hpq ↦ by
    have h0 : pq ≠ (0, 0) := fun h ↦ hpq.2 h
    simp only [Q, h0, ↓reduceIte]
    exact le_rfl
  have hmain := exact_forward_construction_2D hk hℓ (poissonIntensity2D ℓ) hcontT
    (fun ky kz ↦ by
      rw [poissonIntensity2D_def, poissonIntensity2D_def, periodic_poissonReactance2D_y hℓ.ne'])
    (fun ky kz ↦ by
      rw [poissonIntensity2D_def, poissonIntensity2D_def, periodic_poissonReactance2D_z hℓ.ne'])
    (fun ky kz ↦ by rw [poissonIntensity2D_def]; positivity)
    (fun ky kz ↦ by
      rw [poissonIntensity2D_def]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _)))
    ha₀₀ hab hsumm_cos hsumm_sin Q (by simp [Q]) hQ
  let n : ℤ × ℤ → ℝ := fun pq ↦ if pq = (0, 0) then synthRefractiveIndex (fourierCosZero2D ℓ F) 0
    else synthRefractiveIndex (fourierCos2D ℓ F pq.1 pq.2) (fourierSin2D ℓ F pq.1 pq.2)
  let φ : ℤ × ℤ → ℝ := fun pq ↦
    if pq = (0, 0) then synthMagneticPhase (fourierCosZero2D ℓ F) 0 (Q (0, 0))
    else synthMagneticPhase (fourierCos2D ℓ F pq.1 pq.2) (fourierSin2D ℓ F pq.1 pq.2) (Q pq)
  let ℓ_mat : ℤ × ℤ → ℝ := fun pq ↦ synthBondLength k (n pq) (Q pq)
  exact ⟨hF_eq, by rw [hF_eq, h00], fun pq _ ↦ ⟨by rw [hF_eq, hcos], by rw [hF_eq, hsin]⟩,
    n, ℓ_mat, φ, hmain⟩

end Witnesses2D

end Papers.arxiv_2606_23645
