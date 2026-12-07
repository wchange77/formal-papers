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

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Papers.arxiv_2606_23645.QuantumGraphLayer

/-!
# Scattering from a Filter Formed of an Infinite Number of Connections

Formalizes Section IV (*Scattering from a Filter Formed of an Infinite Number of Connections*,
equations (29)–(36)) of Tristan M. Lawrie, *Which Waveguide Network Realizes a Prescribed
Transmission Profile? An Exact Forward Construction* (`arXiv:2606.23645v1`).

## Main declarations

- `twoLayerTransmission`, `twoLayerReflectionLeft`, `twoLayerReflectionRight`: scattering matrix
  entries of two symmetric filter layers coupled by an inter-layer phase $\Psi = e^{i k \epsilon}$
  (equations (29)–(32)).
- `coupledTwoLayerScattering_eq`: exact algebraic elimination of the interior lead amplitudes
  $a_{1,r}^{\mathrm{in}}, a_{1,r}^{\mathrm{out}}, a_{2,l}^{\mathrm{in}}, a_{2,l}^{\mathrm{out}}$
  (equations (29)–(32)).
- `hasSum_twoLayerTrajectory`, `tsum_twoLayerTrajectory_eq`: convergence of the geometric
  multiple-scattering trajectory sum $\sum_{j=0}^{\infty} t_2 \Psi (r_2 \Psi r_1 \Psi)^j t_1 =
  t_2 \Psi t_1 / (1 - r_1 r_2 \Psi^2)$ when $\|r_1 r_2 \Psi^2\| < 1$ (equation (32)).
- `zeroSpacingTransmission`, `twoLayerTransmission_at_one_eq`,
  `tendsto_twoLayerTransmission_zero_spacing`: the zero-spacing limit $\epsilon \to 0^+$
  ($\Psi \to 1$) yielding $T_{1,2} = (1/t_1 + 1/t_2 - 1)^{-1}$ (equation (33)), together with
  additivity of boundary reactance `reactanceOfTransmission_zeroSpacingTransmission`.
- `threeLayerZeroSpacing_eq`, `finsetCascadeTransmission`, `finsetCascadeTransmission_insert`,
  `finsetCascadeTransmission_layerTransmission_eq`: three-layer and finite-set cascade recursion
  (equation (34)) and exact finite-cascade reactance sum on `layerTransmission`.
- `infiniteFilterTransmission`, `infiniteFilterTransmission_layerTransmission_eq_series`,
  `infiniteFilterTransmission_layerTransmission_eq_transmissionOfReactance`,
  `subtypeFilterTransmission`, `subtypeFilterTransmission_eq_transmissionOfReactance`:
  infinite-connection filter transmission
  $T(k, k_y) = \bigl(\sum_{p=0}^\infty (1/t_p - 1) + 1\bigr)^{-1} =
  (1 - i \sum_{p=0}^\infty F_p)^{-1}$ proved directly for `layerTransmission` and arbitrary
  connection index sets (equations (35)–(36)).

## Source correspondence

- Compiled LaTeX `main.tex`, Section IV (`sec: Scattering from a
  filter with an infinite number of internal connections`, lines 848–919), equations (29)–(36)
  (`eq: Transmission across two resonators`, `Total Transmission`).

## Formalization Notes

- In `main.tex`, line 888 (equation (32)), the intermediate series
  display prints $t_2 \Psi \sum_{j=0}^{\infty} [r_2 \Psi r_1 \Psi]^j t_0$, whereas the expanded
  terms on lines 884–886 and the closed form on line 889 have $t_1$ on the right.
-/

public section

namespace Papers.arxiv_2606_23645

open Complex Filter Topology

section TwoLayerCoupling

/-- Transmission coefficient $T_{1,2} = T_{2,1} = t_2 \Psi t_1 / (1 - r_1 r_2 \Psi^2)$ across
two symmetric filter layers coupled by an inter-layer propagation phase $\Psi$. -/
noncomputable def twoLayerTransmission (t₁ r₁ t₂ r₂ Ψ : ℂ) : ℂ :=
  (t₂ * Ψ * t₁) / (1 - r₁ * r₂ * Ψ ^ 2)

lemma twoLayerTransmission_def (t₁ r₁ t₂ r₂ Ψ : ℂ) :
    twoLayerTransmission t₁ r₁ t₂ r₂ Ψ = (t₂ * Ψ * t₁) / (1 - r₁ * r₂ * Ψ ^ 2) := by rfl

/-- Left-port reflection coefficient $R_{1,1} = r_1 + t_1^2 r_2 \Psi^2 / (1 - r_1 r_2 \Psi^2)$
of two coupled symmetric filter layers. -/
noncomputable def twoLayerReflectionLeft (t₁ r₁ r₂ Ψ : ℂ) : ℂ :=
  r₁ + (t₁ ^ 2 * r₂ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2)

lemma twoLayerReflectionLeft_def (t₁ r₁ r₂ Ψ : ℂ) :
    twoLayerReflectionLeft t₁ r₁ r₂ Ψ =
      r₁ + (t₁ ^ 2 * r₂ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2) := by rfl

/-- Right-port reflection coefficient $R_{2,2} = r_2 + t_2^2 r_1 \Psi^2 / (1 - r_1 r_2 \Psi^2)$
of two coupled symmetric filter layers. -/
noncomputable def twoLayerReflectionRight (t₂ r₁ r₂ Ψ : ℂ) : ℂ :=
  r₂ + (t₂ ^ 2 * r₁ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2)

lemma twoLayerReflectionRight_def (t₂ r₁ r₂ Ψ : ℂ) :
    twoLayerReflectionRight t₂ r₁ r₂ Ψ =
      r₂ + (t₂ ^ 2 * r₁ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2) := by rfl

/-- Reciprocity $T_{1,2} = T_{2,1}$ of the two-layer coupled transmission coefficient. -/
theorem twoLayerTransmission_symm (t₁ r₁ t₂ r₂ Ψ : ℂ) :
    twoLayerTransmission t₁ r₁ t₂ r₂ Ψ = twoLayerTransmission t₂ r₂ t₁ r₁ Ψ := by
  unfold twoLayerTransmission
  ring

/-- Elimination of the interior outgoing wave amplitudes $a_{1,r}^{\mathrm{out}}$ and
$a_{2,l}^{\mathrm{out}}$ in the two-layer coupling system. -/
theorem coupledTwoLayer_interior_eq
    {a₁l_in a₁r_in a₁r_out a₂l_in a₂l_out a₂r_in t₁ r₁ t₂ r₂ Ψ : ℂ}
    (h1r : a₁r_out = t₁ * a₁l_in + r₁ * a₁r_in)
    (h2l : a₂l_out = r₂ * a₂l_in + t₂ * a₂r_in)
    (hc1 : a₁r_in = Ψ * a₂l_out)
    (hc2 : a₂l_in = Ψ * a₁r_out)
    (hden : 1 - r₁ * r₂ * Ψ ^ 2 ≠ 0) :
    a₁r_out = (t₁ * a₁l_in + r₁ * t₂ * Ψ * a₂r_in) / (1 - r₁ * r₂ * Ψ ^ 2) ∧
      a₂l_out = (t₁ * r₂ * Ψ * a₁l_in + t₂ * a₂r_in) / (1 - r₁ * r₂ * Ψ ^ 2) := by
  have sub1 : a₁r_out = t₁ * a₁l_in + r₁ * (Ψ * (r₂ * (Ψ * a₁r_out) + t₂ * a₂r_in)) := by
    conv_lhs => rw [h1r, hc1, h2l, hc2]
  have eq1 : a₁r_out * (1 - r₁ * r₂ * Ψ ^ 2) = t₁ * a₁l_in + r₁ * t₂ * Ψ * a₂r_in := by
    linear_combination sub1
  have sub2 : a₂l_out = r₂ * (Ψ * (t₁ * a₁l_in + r₁ * (Ψ * a₂l_out))) + t₂ * a₂r_in := by
    conv_lhs => rw [h2l, hc2, h1r, hc1]
  have eq2 : a₂l_out * (1 - r₁ * r₂ * Ψ ^ 2) = t₁ * r₂ * Ψ * a₁l_in + t₂ * a₂r_in := by
    linear_combination sub2
  exact ⟨(eq_div_iff hden).mpr eq1, (eq_div_iff hden).mpr eq2⟩

/-- Eliminating the internal lead amplitudes between two symmetric layers coupled by phase $\Psi$
yields the $2 \times 2$ scattering relations with entries `twoLayerReflectionLeft`,
`twoLayerTransmission`, and `twoLayerReflectionRight`. -/
theorem coupledTwoLayerScattering_eq
    {a₁l_in a₁l_out a₁r_in a₁r_out a₂l_in a₂l_out a₂r_in a₂r_out t₁ r₁ t₂ r₂ Ψ : ℂ}
    (h1l : a₁l_out = r₁ * a₁l_in + t₁ * a₁r_in)
    (h1r : a₁r_out = t₁ * a₁l_in + r₁ * a₁r_in)
    (h2l : a₂l_out = r₂ * a₂l_in + t₂ * a₂r_in)
    (h2r : a₂r_out = t₂ * a₂l_in + r₂ * a₂r_in)
    (hc1 : a₁r_in = Ψ * a₂l_out)
    (hc2 : a₂l_in = Ψ * a₁r_out)
    (hden : 1 - r₁ * r₂ * Ψ ^ 2 ≠ 0) :
    a₁l_out = twoLayerReflectionLeft t₁ r₁ r₂ Ψ * a₁l_in +
        twoLayerTransmission t₁ r₁ t₂ r₂ Ψ * a₂r_in ∧
      a₂r_out = twoLayerTransmission t₁ r₁ t₂ r₂ Ψ * a₁l_in +
        twoLayerReflectionRight t₂ r₁ r₂ Ψ * a₂r_in := by
  obtain ⟨ha1r, ha2l⟩ := coupledTwoLayer_interior_eq h1r h2l hc1 hc2 hden
  unfold twoLayerReflectionLeft twoLayerReflectionRight twoLayerTransmission
  refine ⟨?_, ?_⟩
  · rw [h1l, hc1, ha2l]
    field_simp [hden]
    ring
  · rw [h2r, hc2, ha1r]
    field_simp [hden]
    ring

/-- When $\|r_1 r_2 \Psi^2\| < 1$, the multiple-scattering trajectory series
$\sum_{j=0}^{\infty} t_2 \Psi (r_2 \Psi r_1 \Psi)^j t_1$ converges to
`twoLayerTransmission t₁ r₁ t₂ r₂ Ψ`. -/
theorem hasSum_twoLayerTrajectory {t₁ r₁ t₂ r₂ Ψ : ℂ} (h : ‖r₁ * r₂ * Ψ ^ 2‖ < 1) :
    HasSum (fun j : ℕ ↦ t₂ * Ψ * (r₂ * Ψ * r₁ * Ψ) ^ j * t₁)
      (twoLayerTransmission t₁ r₁ t₂ r₂ Ψ) := by
  have hloop : r₂ * Ψ * r₁ * Ψ = r₁ * r₂ * Ψ ^ 2 := by ring
  have hnorm : ‖r₂ * Ψ * r₁ * Ψ‖ < 1 := by rwa [hloop]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (t₂ * Ψ) |>.mul_right t₁
  have hsum : t₂ * Ψ * (1 - r₂ * Ψ * r₁ * Ψ)⁻¹ * t₁ = twoLayerTransmission t₁ r₁ t₂ r₂ Ψ := by
    unfold twoLayerTransmission
    rw [hloop, div_eq_mul_inv]
    ring
  rwa [hsum] at hgeom

/-- `tsum` form of the two-layer multiple-scattering trajectory expansion. -/
theorem tsum_twoLayerTrajectory_eq {t₁ r₁ t₂ r₂ Ψ : ℂ} (h : ‖r₁ * r₂ * Ψ ^ 2‖ < 1) :
    (∑' j : ℕ, t₂ * Ψ * (r₂ * Ψ * r₁ * Ψ) ^ j * t₁) = twoLayerTransmission t₁ r₁ t₂ r₂ Ψ :=
  (hasSum_twoLayerTrajectory h).tsum_eq

/-- Multiple-scattering trajectory sum for the left-port reflection correction
$t_1^2 r_2 \Psi^2 / (1 - r_1 r_2 \Psi^2)$ in $R_{1,1}$. -/
theorem hasSum_twoLayerReflectionLeftTrajectory {t₁ r₁ r₂ Ψ : ℂ}
    (h : ‖r₁ * r₂ * Ψ ^ 2‖ < 1) :
    HasSum (fun j : ℕ ↦ t₁ * Ψ * r₂ * Ψ * (r₁ * Ψ * r₂ * Ψ) ^ j * t₁)
      ((t₁ ^ 2 * r₂ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2)) := by
  have hloop : r₁ * Ψ * r₂ * Ψ = r₁ * r₂ * Ψ ^ 2 := by ring
  have hnorm : ‖r₁ * Ψ * r₂ * Ψ‖ < 1 := by rwa [hloop]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (t₁ * Ψ * r₂ * Ψ) |>.mul_right t₁
  have hsum : t₁ * Ψ * r₂ * Ψ * (1 - r₁ * Ψ * r₂ * Ψ)⁻¹ * t₁ =
      (t₁ ^ 2 * r₂ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2) := by
    rw [hloop, div_eq_mul_inv]
    ring
  rwa [hsum] at hgeom

/-- Multiple-scattering trajectory sum for the right-port reflection correction
$t_2^2 r_1 \Psi^2 / (1 - r_1 r_2 \Psi^2)$ in $R_{2,2}$. -/
theorem hasSum_twoLayerReflectionRightTrajectory {t₂ r₁ r₂ Ψ : ℂ}
    (h : ‖r₁ * r₂ * Ψ ^ 2‖ < 1) :
    HasSum (fun j : ℕ ↦ t₂ * Ψ * r₁ * Ψ * (r₂ * Ψ * r₁ * Ψ) ^ j * t₂)
      ((t₂ ^ 2 * r₁ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2)) := by
  have hloop : r₂ * Ψ * r₁ * Ψ = r₁ * r₂ * Ψ ^ 2 := by ring
  have hnorm : ‖r₂ * Ψ * r₁ * Ψ‖ < 1 := by rwa [hloop]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (t₂ * Ψ * r₁ * Ψ) |>.mul_right t₂
  have hsum : t₂ * Ψ * r₁ * Ψ * (1 - r₂ * Ψ * r₁ * Ψ)⁻¹ * t₂ =
      (t₂ ^ 2 * r₁ * Ψ ^ 2) / (1 - r₁ * r₂ * Ψ ^ 2) := by
    rw [hloop, div_eq_mul_inv]
    ring
  rwa [hsum] at hgeom

end TwoLayerCoupling

section ZeroSpacingLimit

/-- Zero-spacing double-layer transmission coefficient
$T_{1,2} = T_{2,1} = (1 / t_1 + 1 / t_2 - 1)^{-1}$. -/
noncomputable def zeroSpacingTransmission (t₁ t₂ : ℂ) : ℂ :=
  1 / (1 / t₁ + 1 / t₂ - 1)

lemma zeroSpacingTransmission_def (t₁ t₂ : ℂ) :
    zeroSpacingTransmission t₁ t₂ = 1 / (1 / t₁ + 1 / t₂ - 1) := by rfl

/-- Symmetry $T_{1,2} = T_{2,1}$ of the zero-spacing transmission composition. -/
theorem zeroSpacingTransmission_comm (t₁ t₂ : ℂ) :
    zeroSpacingTransmission t₁ t₂ = zeroSpacingTransmission t₂ t₁ := by
  unfold zeroSpacingTransmission
  ring_nf

/-- Rational form $(t_1 t_2) / (t_1 + t_2 - t_1 t_2)$ of `zeroSpacingTransmission` when
$t_1, t_2 \ne 0$. -/
theorem zeroSpacingTransmission_eq_mul_div {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    zeroSpacingTransmission t₁ t₂ = (t₁ * t₂) / (t₁ + t₂ - t₁ * t₂) := by
  unfold zeroSpacingTransmission
  field_simp [ht₁, ht₂]
  ring_nf

/-- At unit inter-layer phase $\Psi = 1$ with single-layer reflection relations
$r_1 = t_1 - 1$ and $r_2 = t_2 - 1$, the coupled two-layer transmission reduces to
`zeroSpacingTransmission t₁ t₂`. -/
theorem twoLayerTransmission_at_one_eq {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    twoLayerTransmission t₁ (t₁ - 1) t₂ (t₂ - 1) 1 = zeroSpacingTransmission t₁ t₂ := by
  unfold twoLayerTransmission zeroSpacingTransmission
  have h1 : 1 - (t₁ - 1) * (t₂ - 1) * 1 ^ 2 = t₁ + t₂ - t₁ * t₂ := by ring
  rw [h1]
  field_simp [ht₁, ht₂]
  ring

/-- Continuity of the coupled two-layer transmission in the inter-layer phase $\Psi$ at $\Psi = 1$
whenever $t_1 + t_2 - t_1 t_2 \ne 0$. -/
theorem continuousAt_twoLayerTransmission_at_one {t₁ t₂ : ℂ} (hden : t₁ + t₂ - t₁ * t₂ ≠ 0) :
    ContinuousAt (fun Ψ : ℂ ↦ twoLayerTransmission t₁ (t₁ - 1) t₂ (t₂ - 1) Ψ) 1 := by
  unfold twoLayerTransmission
  have hnum : ContinuousAt (fun Ψ : ℂ ↦ t₂ * Ψ * t₁) 1 :=
    (continuous_const.mul continuous_id |>.mul continuous_const).continuousAt
  have hdenom : ContinuousAt (fun Ψ : ℂ ↦ 1 - (t₁ - 1) * (t₂ - 1) * Ψ ^ 2) 1 :=
    (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt
  have hne : 1 - (t₁ - 1) * (t₂ - 1) * (1 : ℂ) ^ 2 ≠ 0 := by
    convert hden using 1
    ring
  exact hnum.div hdenom hne

/-- Setting $\Psi(\epsilon) = e^{i k \epsilon}$ and $r_j = t_j - 1$, the coupled two-layer
transmission converges to `zeroSpacingTransmission t₁ t₂` in the zero-spacing limit
$\epsilon \to 0^+$. -/
theorem tendsto_twoLayerTransmission_zero_spacing (k : ℂ) {t₁ t₂ : ℂ}
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (hden : t₁ + t₂ - t₁ * t₂ ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ twoLayerTransmission t₁ (t₁ - 1) t₂ (t₂ - 1) (exp (I * k * ε)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (zeroSpacingTransmission t₁ t₂)) := by
  have hΨ : Tendsto (fun ε : ℝ ↦ exp (I * k * (ε : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun ε : ℝ ↦ exp (I * k * (ε : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have h0 : exp (I * k * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt
  have hcomp := (continuousAt_twoLayerTransmission_at_one hden).tendsto.comp hΨ
  rwa [twoLayerTransmission_at_one_eq ht₁ ht₂] at hcomp

/-- Additivity of boundary reactance under zero-spacing layer coupling:
$F(T_{1,2}) = F(t_1) + F(t_2)$. -/
theorem reactanceOfTransmission_zeroSpacingTransmission (t₁ t₂ : ℂ) :
    reactanceOfTransmission (zeroSpacingTransmission t₁ t₂) =
      reactanceOfTransmission t₁ + reactanceOfTransmission t₂ := by
  rw [reactanceOfTransmission_def, reactanceOfTransmission_def, reactanceOfTransmission_def]
  unfold zeroSpacingTransmission
  rw [one_div_one_div]
  ring

/-- Composing two interfaces with boundary reactances $F_1$ and $F_2$ at zero spacing produces an
effective interface with boundary reactance $F_1 + F_2$. -/
theorem zeroSpacingTransmission_transmissionOfReactance (F₁ F₂ : ℂ) :
    zeroSpacingTransmission (transmissionOfReactance F₁) (transmissionOfReactance F₂) =
      transmissionOfReactance (F₁ + F₂) := by
  rw [transmissionOfReactance_def, transmissionOfReactance_def, transmissionOfReactance_def]
  unfold zeroSpacingTransmission
  rw [one_div_one_div, one_div_one_div]
  ring_nf

end ZeroSpacingLimit

section FiniteAndInfiniteCascade

/-- Three-layer zero-spacing recursion
$T_{1,3} = (1 / T_{1,2} + 1 / t_3 - 1)^{-1} = (1 / t_1 + 1 / t_2 + 1 / t_3 - 2)^{-1}$. -/
theorem threeLayerZeroSpacing_eq (t₁ t₂ t₃ : ℂ) :
    zeroSpacingTransmission (zeroSpacingTransmission t₁ t₂) t₃ =
      1 / (1 / t₁ + 1 / t₂ + 1 / t₃ - 2) := by
  unfold zeroSpacingTransmission
  rw [one_div_one_div]
  ring_nf

/-- Transmission coefficient of a finite set $s \subset \mathbb{N}$ of zero-spacing filter layers:
$T_s = \bigl(\sum_{p \in s} (1 / t_p - 1) + 1\bigr)^{-1}$. -/
noncomputable def finsetCascadeTransmission (s : Finset ℕ) (t : ℕ → ℂ) : ℂ :=
  1 / (∑ p ∈ s, (1 / t p - 1) + 1)

lemma finsetCascadeTransmission_def (s : Finset ℕ) (t : ℕ → ℂ) :
    finsetCascadeTransmission s t = 1 / (∑ p ∈ s, (1 / t p - 1) + 1) := by rfl

/-- Empty-cascade base case $T_{\emptyset} = 1$. -/
@[simp]
theorem finsetCascadeTransmission_empty (t : ℕ → ℂ) :
    finsetCascadeTransmission ∅ t = 1 := by
  simp [finsetCascadeTransmission]

/-- Single-layer base case $T_{\{p\}} = t_p$. -/
@[simp]
theorem finsetCascadeTransmission_singleton (p : ℕ) (t : ℕ → ℂ) :
    finsetCascadeTransmission {p} t = t p := by
  simp only [finsetCascadeTransmission, Finset.sum_singleton]
  have h : 1 / t p - 1 + 1 = 1 / t p := by ring
  rw [h, one_div_one_div]

/-- Inductive recursion for adding a new zero-spacing layer $p \notin s$ to a finite cascade. -/
theorem finsetCascadeTransmission_insert {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) (t : ℕ → ℂ) :
    finsetCascadeTransmission (insert p s) t =
      zeroSpacingTransmission (finsetCascadeTransmission s t) (t p) := by
  unfold finsetCascadeTransmission zeroSpacingTransmission
  rw [Finset.sum_insert hp, one_div_one_div]
  ring_nf

/-- Boundary reactance of a finite zero-spacing cascade equals the sum of the layer reactances. -/
theorem reactanceOfTransmission_finsetCascadeTransmission (s : Finset ℕ) (t : ℕ → ℂ) :
    reactanceOfTransmission (finsetCascadeTransmission s t) =
      ∑ p ∈ s, reactanceOfTransmission (t p) := by
  simp_rw [reactanceOfTransmission_def]
  unfold finsetCascadeTransmission
  rw [one_div_one_div, add_sub_cancel_right, Finset.mul_sum]

/-- Exact reactance-sum representation of a finite cascade of real-parameter quantum graph layers
away from bond resonances ($n_p \sin(k n_p \ell_p) \neq 0$ for $p \in s$). -/
theorem finsetCascadeTransmission_layerTransmission_eq (s : Finset ℕ)
    (n ℓ_seq φ : ℕ → ℝ) (k k_y ℓ : ℝ)
    (hsin : ∀ p ∈ s, n p * Real.sin (k * n p * ℓ_seq p) ≠ 0) :
    finsetCascadeTransmission s (fun p ↦
        layerTransmission (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p) =
      transmissionOfReactance (∑ p ∈ s,
        layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p) := by
  rw [finsetCascadeTransmission_def, transmissionOfReactance_def]
  have hsum : (∑ p ∈ s,
      (1 / layerTransmission (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ)
        (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p - 1)) =
      ∑ p ∈ s,
        -I * layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p :=
    Finset.sum_congr rfl fun p hp ↦ (one_div_layerTransmission_sub_one_real p (hsin p hp)).2
  rw [hsum, ← Finset.mul_sum]
  ring_nf

/-- Zero-spacing cascade transmission coefficient
$T = \bigl(\sum_{i \in \iota} (1 / t_i - 1) + 1\bigr)^{-1}$ over an arbitrary index type $\iota$ of
internal waveguide connections. -/
noncomputable def subtypeFilterTransmission {ι : Type*} (t : ι → ℂ) : ℂ :=
  1 / (∑' i : ι, (1 / t i - 1) + 1)

lemma subtypeFilterTransmission_def {ι : Type*} (t : ι → ℂ) :
    subtypeFilterTransmission t = 1 / (∑' i : ι, (1 / t i - 1) + 1) := by rfl

/-- When each connection $i \in \iota$ has boundary reactance $F_i$ satisfying
$1 / t_i - 1 = -i F_i$ and $\sum_{i \in \iota} F_i$ is summable, `subtypeFilterTransmission t`
equals `transmissionOfReactance (∑' i : ι, F i)`. -/
theorem subtypeFilterTransmission_eq_transmissionOfReactance {ι : Type*}
    (t F : ι → ℂ)
    (ht : ∀ i : ι, 1 / t i - 1 = -I * F i)
    (hsumm : Summable F) :
    subtypeFilterTransmission t = transmissionOfReactance (∑' i : ι, F i) := by
  rw [subtypeFilterTransmission_def, transmissionOfReactance_def]
  have hterm : (fun i : ι ↦ 1 / t i - 1) = fun i : ι ↦ -I * F i := funext ht
  rw [hterm, (hsumm.hasSum.mul_left (-I)).tsum_eq]
  ring_nf

/-- Transmission coefficient $T(k, k_y) = \bigl(\sum_{p=0}^{\infty} (1 / t_p - 1) + 1\bigr)^{-1}$
of a filter formed of countably many internal connections indexed by $\mathbb{N}$. -/
noncomputable def infiniteFilterTransmission (t : ℕ → ℂ) : ℂ :=
  1 / (∑' p : ℕ, (1 / t p - 1) + 1)

lemma infiniteFilterTransmission_def (t : ℕ → ℂ) :
    infiniteFilterTransmission t = 1 / (∑' p : ℕ, (1 / t p - 1) + 1) := by rfl

/-- Convergence of finite-subset cascade transmissions to `infiniteFilterTransmission t` along
`Finset ℕ` when $\sum_{p=0}^\infty (1/t_p - 1)$ is summable and
$\sum_{p=0}^\infty (1/t_p - 1) + 1 \ne 0$. -/
theorem tendsto_finsetCascadeTransmission_infiniteFilterTransmission {t : ℕ → ℂ}
    (hsumm : Summable (fun p : ℕ ↦ 1 / t p - 1))
    (hden : ∑' p : ℕ, (1 / t p - 1) + 1 ≠ 0) :
    Tendsto (fun s : Finset ℕ ↦ finsetCascadeTransmission s t)
      atTop (nhds (infiniteFilterTransmission t)) := by
  unfold finsetCascadeTransmission infiniteFilterTransmission
  exact tendsto_const_nhds.div (hsumm.hasSum.add_const 1) hden

/-- Equality between the infinite-connection cascade transmission on `layerTransmission` and the
harmonic reactance series representation:
$$T(k, k_y) = \frac{1}{\sum_{p=0}^{\infty} (1/t_p - 1) + 1} =
  \frac{1}{1 - i \sum_{p=0}^{\infty} \frac{\cos(k_y p \ell - \phi_p) - \cos(k n_p \ell_p)}
  {n_p \sin(k n_p \ell_p)}}.$$ -/
theorem infiniteFilterTransmission_layerTransmission_eq_series
    (n ℓ_seq φ : ℕ → ℝ) (k k_y ℓ : ℝ)
    (hsin : ∀ p : ℕ, n p * Real.sin (k * n p * ℓ_seq p) ≠ 0)
    (hsumm : Summable (fun p : ℕ ↦
      layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p)) :
    infiniteFilterTransmission (fun p ↦
      layerTransmission (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p) =
      1 / (1 - I * ∑' p : ℕ,
        layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p) := by
  rw [infiniteFilterTransmission_def, ← subtypeFilterTransmission_def,
    subtypeFilterTransmission_eq_transmissionOfReactance _ _
      (fun p ↦ (one_div_layerTransmission_sub_one_real p (hsin p)).2) hsumm,
    transmissionOfReactance_def]

/-- Rewriting the infinite-connection filter transmission in the standard boundary-reactance form
`transmissionOfReactance`. -/
theorem infiniteFilterTransmission_layerTransmission_eq_transmissionOfReactance
    (n ℓ_seq φ : ℕ → ℝ) (k k_y ℓ : ℝ)
    (hsin : ∀ p : ℕ, n p * Real.sin (k * n p * ℓ_seq p) ≠ 0)
    (hsumm : Summable (fun p : ℕ ↦
      layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p)) :
    infiniteFilterTransmission (fun p ↦
      layerTransmission (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p) =
      transmissionOfReactance (∑' p : ℕ,
        layerReactance (k : ℂ) (n p : ℂ) (ℓ_seq p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ p : ℂ) p) := by
  rw [transmissionOfReactance_def]
  exact infiniteFilterTransmission_layerTransmission_eq_series n ℓ_seq φ k k_y ℓ hsin hsumm

end FiniteAndInfiniteCascade

end Papers.arxiv_2606_23645
