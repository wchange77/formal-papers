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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Scattering Through a Thin Interface and Boundary Reactance

Formalizes Section II (*Transmission Through an Ideal Interface*) of Tristan M. Lawrie,
*Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward
Construction* (`arXiv:2606.23645v1`).

## Main declarations

- `leftHalfSpace`, `rightHalfSpace`: the semi-infinite half-spaces $\Omega_-$ and $\Omega_+$.
- `helmholtzResidual2D`: residual $(\partial_x^2 + \partial_y^2 + k^2)\phi(x, y)$ of the 2D
  time-independent Helmholtz equation.
- `longitudinalWavenumber1D`: propagating longitudinal wavenumber $k_x = \sqrt{k^2 - k_y^2}$
  satisfying $k_x^2 + k_y^2 = k^2$ for $k_y^2 \le k^2$.
- `leftHalfSpaceField`, `rightHalfSpaceField`: plane-wave scattering ansatz in $\Omega_-$ and
  $\Omega_+$ with incident amplitude $1$, reflection $R$, and transmission $T$.
- `leftHalfSpaceField_helmholtz`, `rightHalfSpaceField_helmholtz`: verification that the
  plane-wave fields satisfy the 2D Helmholtz equation whenever $k_x^2 + k_y^2 = k^2$.
- `interface_continuity_iff`: continuity at $x = 0$ holds if and only if $T = 1 + R$.
- `robin_jump_reactance_eq`, `interface_robin_jump_iff`: the Robin jump condition
  $\partial_x\phi_+(0^+,y) - \partial_x\phi_-(0^-,y) = -k^2 \alpha(k_y)\phi(0,y)$ across $x = 0$
  identifies the boundary reactance $F(k_y) = i(1/T(k_y) - 1) = k^2 \alpha(k_y) / (2 k_x)$.
- `transmissionOfReactance`, `reflectionOfReactance`: scattering coefficients in terms of $F$.
- `passive_energy_conservation`, `normSq_reflection_add_transmission_eq_one_iff`,
  `passive_transmission_bounds`: passive energy conservation $|R|^2 + |T|^2 = 1$ (holding if and
  only if $\mathrm{Im}(F) = 0$) and intensity bounds $0 < |T|^2 \le 1$.

## Source correspondence

- Compiled LaTeX `main.tex`, Section II (`sec: A Standard
  Representation`, lines 625–691), equations (1)–(9).

## Formalization Notes

None for Section II (note: equation `\eqref{eq:continuity}` prints $\psi(0^+,y)=\psi(0^-,y)$ for
the field $\phi$ introduced in the preceding display).
-/

public section

namespace Papers.arxiv_2606_23645

open Complex

section HalfSpaceFields

/-- Left semi-infinite half-space $\Omega_- = \{(x, y) \in \mathbb{R}^2 : x < 0\}$. -/
def leftHalfSpace : Set (ℝ × ℝ) := {p | p.1 < 0}

lemma leftHalfSpace_def : leftHalfSpace = {p : ℝ × ℝ | p.1 < 0} := by rfl

@[simp]
lemma mem_leftHalfSpace_iff (p : ℝ × ℝ) : p ∈ leftHalfSpace ↔ p.1 < 0 := by rfl

/-- Right semi-infinite half-space $\Omega_+ = \{(x, y) \in \mathbb{R}^2 : x > 0\}$. -/
def rightHalfSpace : Set (ℝ × ℝ) := {p | 0 < p.1}

lemma rightHalfSpace_def : rightHalfSpace = {p : ℝ × ℝ | 0 < p.1} := by rfl

@[simp]
lemma mem_rightHalfSpace_iff (p : ℝ × ℝ) : p ∈ rightHalfSpace ↔ 0 < p.1 := by rfl

/-- Disjointness of the left and right half-spaces $\Omega_-$ and $\Omega_+$. -/
theorem disjoint_leftHalfSpace_rightHalfSpace : Disjoint leftHalfSpace rightHalfSpace := by
  rw [Set.disjoint_iff]
  rintro ⟨x, y⟩ ⟨hx1, hx2⟩
  exact lt_asymm (mem_leftHalfSpace_iff _ |>.mp hx1) (mem_rightHalfSpace_iff _ |>.mp hx2)

/-- Propagating longitudinal wavenumber $k_x = \sqrt{k^2 - k_y^2}$ in 2D half-space scattering. -/
noncomputable def longitudinalWavenumber1D (k k_y : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 - k_y ^ 2)

lemma longitudinalWavenumber1D_def (k k_y : ℝ) :
    longitudinalWavenumber1D k k_y = Real.sqrt (k ^ 2 - k_y ^ 2) := by rfl

/-- Nonnegativity of `longitudinalWavenumber1D`. -/
theorem longitudinalWavenumber1D_nonneg (k k_y : ℝ) : 0 ≤ longitudinalWavenumber1D k k_y :=
  Real.sqrt_nonneg _

/-- Dispersion relation $k_x^2 + k_y^2 = k^2$ for propagating plane waves with $k_y^2 \le k^2$. -/
theorem longitudinalWavenumber1D_sq_add_sq {k k_y : ℝ} (h : k_y ^ 2 ≤ k ^ 2) :
    longitudinalWavenumber1D k k_y ^ 2 + k_y ^ 2 = k ^ 2 := by
  rw [longitudinalWavenumber1D_def, Real.sq_sqrt (sub_nonneg.mpr h), sub_add_cancel]

/-- Strict positivity $k_x > 0$ for non-grazing propagating plane waves with $k_y^2 < k ^ 2$. -/
theorem longitudinalWavenumber1D_pos {k k_y : ℝ} (h : k_y ^ 2 < k ^ 2) :
    0 < longitudinalWavenumber1D k k_y :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

/-- The 2D Helmholtz differential operator residual $(\partial_x^2 + \partial_y^2 + k^2)\phi(x,y)$
evaluated via nested real derivatives in $x$ and $y$. -/
noncomputable def helmholtzResidual2D (k : ℂ) (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun u ↦ deriv (fun s ↦ φ s y) u) x +
    deriv (fun v ↦ deriv (fun t ↦ φ x t) v) y + k ^ 2 * φ x y

lemma helmholtzResidual2D_def (k : ℂ) (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    helmholtzResidual2D k φ x y =
      deriv (fun u ↦ deriv (fun s ↦ φ s y) u) x +
        deriv (fun v ↦ deriv (fun t ↦ φ x t) v) y + k ^ 2 * φ x y := by rfl

/-- Plane-wave field in the left half-space $\Omega_- = \{(x,y) \in \mathbb{R}^2 : x < 0\}$
consisting of a unit-amplitude incident wave and a reflected wave of amplitude $R$. -/
noncomputable def leftHalfSpaceField (k_x k_y R : ℂ) (x y : ℝ) : ℂ :=
  exp (I * (k_x * x + k_y * y)) + R * exp (I * (-k_x * x + k_y * y))

lemma leftHalfSpaceField_def (k_x k_y R : ℂ) (x y : ℝ) :
    leftHalfSpaceField k_x k_y R x y =
      exp (I * (k_x * x + k_y * y)) + R * exp (I * (-k_x * x + k_y * y)) := by rfl

/-- Plane-wave field in the right half-space $\Omega_+ = \{(x,y) \in \mathbb{R}^2 : x > 0\}$
consisting of a transmitted wave of amplitude $T$. -/
noncomputable def rightHalfSpaceField (k_x k_y T : ℂ) (x y : ℝ) : ℂ :=
  T * exp (I * (k_x * x + k_y * y))

lemma rightHalfSpaceField_def (k_x k_y T : ℂ) (x y : ℝ) :
    rightHalfSpaceField k_x k_y T x y = T * exp (I * (k_x * x + k_y * y)) := by rfl

private lemma hasDerivAt_planeWave_x (c k_x k_y : ℂ) (y : ℝ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * exp (I * (k_x * s + k_y * y)))
      (c * (I * k_x) * exp (I * (k_x * x + k_y * y))) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ I * (k_x * (s : ℂ) + k_y * y)) (I * k_x) x := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [mul_add, add_mul] using ((hs.const_mul k_x).add_const (k_y * y)).const_mul I
  have hexp := ((Complex.hasDerivAt_exp _).comp x hlin).const_mul c
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hexp

private lemma hasDerivAt_planeWave_y (c k_x k_y : ℂ) (x : ℝ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * exp (I * (k_x * x + k_y * t)))
      (c * (I * k_y) * exp (I * (k_x * x + k_y * y))) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ I * (k_x * x + k_y * (t : ℂ))) (I * k_y) y := by
    have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa [mul_add, add_mul] using ((ht.const_mul k_y).const_add (k_x * x)).const_mul I
  have hexp := ((Complex.hasDerivAt_exp _).comp y hlin).const_mul c
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hexp

/-- First $x$-derivative of `rightHalfSpaceField`. -/
theorem deriv_x_rightHalfSpaceField (k_x k_y T : ℂ) (x y : ℝ) :
    deriv (fun s ↦ rightHalfSpaceField k_x k_y T s y) x =
      T * (I * k_x) * exp (I * (k_x * x + k_y * y)) :=
  (hasDerivAt_planeWave_x T k_x k_y y x).deriv

/-- First $x$-derivative of `leftHalfSpaceField`. -/
theorem deriv_x_leftHalfSpaceField (k_x k_y R : ℂ) (x y : ℝ) :
    deriv (fun s ↦ leftHalfSpaceField k_x k_y R s y) x =
      I * k_x * exp (I * (k_x * x + k_y * y)) +
        R * (I * (-k_x)) * exp (I * (-k_x * x + k_y * y)) := by
  have h1 := hasDerivAt_planeWave_x 1 k_x k_y y x
  have h2 := hasDerivAt_planeWave_x R (-k_x) k_y y x
  have hsum : HasDerivAt (fun s ↦ leftHalfSpaceField k_x k_y R s y)
      (1 * (I * k_x) * exp (I * (k_x * x + k_y * y)) +
        R * (I * (-k_x)) * exp (I * (-k_x * x + k_y * y))) x := by
    simpa [leftHalfSpaceField] using h1.fun_add h2
  rw [hsum.deriv]
  ring

/-- The transmitted plane-wave field satisfies the 2D Helmholtz equation whenever
$k_x^2 + k_y^2 = k^2$. -/
theorem rightHalfSpaceField_helmholtz {k k_x k_y : ℂ} (hdisp : k_x ^ 2 + k_y ^ 2 = k ^ 2)
    (T : ℂ) (x y : ℝ) :
    helmholtzResidual2D k (rightHalfSpaceField k_x k_y T) x y = 0 := by
  have hdx : (fun u : ℝ ↦ deriv (fun s ↦ rightHalfSpaceField k_x k_y T s y) u) =
      (fun u : ℝ ↦ (T * (I * k_x)) * exp (I * (k_x * u + k_y * y))) := by
    funext u; exact deriv_x_rightHalfSpaceField k_x k_y T u y
  have hdy : (fun v : ℝ ↦ deriv (fun t ↦ rightHalfSpaceField k_x k_y T x t) v) =
      (fun v : ℝ ↦ (T * (I * k_y)) * exp (I * (k_x * x + k_y * v))) := by
    funext v
    exact (hasDerivAt_planeWave_y T k_x k_y x v).deriv
  unfold helmholtzResidual2D
  rw [hdx, hdy, (hasDerivAt_planeWave_x (T * (I * k_x)) k_x k_y y x).deriv,
    (hasDerivAt_planeWave_y (T * (I * k_y)) k_x k_y x y).deriv]
  unfold rightHalfSpaceField
  have hI : I ^ 2 = -1 := I_sq
  calc
    T * (I * k_x) * (I * k_x) * exp (I * (k_x * x + k_y * y)) +
        T * (I * k_y) * (I * k_y) * exp (I * (k_x * x + k_y * y)) +
        k ^ 2 * (T * exp (I * (k_x * x + k_y * y)))
      = T * (I ^ 2 * (k_x ^ 2 + k_y ^ 2) + k ^ 2) * exp (I * (k_x * x + k_y * y)) := by ring
    _ = 0 := by rw [hI, hdisp]; ring

/-- The incident-plus-reflected plane-wave field in $\Omega_-$ satisfies the 2D Helmholtz
equation whenever $k_x^2 + k_y^2 = k^2$. -/
theorem leftHalfSpaceField_helmholtz {k k_x k_y : ℂ} (hdisp : k_x ^ 2 + k_y ^ 2 = k ^ 2)
    (R : ℂ) (x y : ℝ) :
    helmholtzResidual2D k (leftHalfSpaceField k_x k_y R) x y = 0 := by
  have hdx : (fun u : ℝ ↦ deriv (fun s ↦ leftHalfSpaceField k_x k_y R s y) u) =
      (fun u : ℝ ↦ (I * k_x) * exp (I * (k_x * u + k_y * y)) +
        (R * (I * (-k_x))) * exp (I * (-k_x * u + k_y * y))) := by
    funext u; exact deriv_x_leftHalfSpaceField k_x k_y R u y
  have hdy : (fun v : ℝ ↦ deriv (fun t ↦ leftHalfSpaceField k_x k_y R x t) v) =
      (fun v : ℝ ↦ (I * k_y) * exp (I * (k_x * x + k_y * v)) +
        (R * (I * k_y)) * exp (I * (-k_x * x + k_y * v))) := by
    funext v
    have h1 := hasDerivAt_planeWave_y 1 k_x k_y x v
    have h2 := hasDerivAt_planeWave_y R (-k_x) k_y x v
    have hsum : HasDerivAt (fun t ↦ leftHalfSpaceField k_x k_y R x t)
        (1 * (I * k_y) * exp (I * (k_x * x + k_y * v)) +
          R * (I * k_y) * exp (I * (-k_x * x + k_y * v))) v := by
      simpa [leftHalfSpaceField] using h1.fun_add h2
    rw [hsum.deriv]
    ring
  have hdxx : deriv (fun u ↦ deriv (fun s ↦ leftHalfSpaceField k_x k_y R s y) u) x =
      (I * k_x) * (I * k_x) * exp (I * (k_x * x + k_y * y)) +
        (R * (I * (-k_x))) * (I * (-k_x)) * exp (I * (-k_x * x + k_y * y)) := by
    rw [hdx]
    exact ((hasDerivAt_planeWave_x (I * k_x) k_x k_y y x).add
      (hasDerivAt_planeWave_x (R * (I * (-k_x))) (-k_x) k_y y x)).deriv
  have hdyy : deriv (fun v ↦ deriv (fun t ↦ leftHalfSpaceField k_x k_y R x t) v) y =
      (I * k_y) * (I * k_y) * exp (I * (k_x * x + k_y * y)) +
        (R * (I * k_y)) * (I * k_y) * exp (I * (-k_x * x + k_y * y)) := by
    rw [hdy]
    exact ((hasDerivAt_planeWave_y (I * k_y) k_x k_y x y).add
      (hasDerivAt_planeWave_y (R * (I * k_y)) (-k_x) k_y x y)).deriv
  unfold helmholtzResidual2D
  rw [hdxx, hdyy]
  unfold leftHalfSpaceField
  have hI : I ^ 2 = -1 := I_sq
  calc
    (I * k_x) * (I * k_x) * exp (I * (k_x * x + k_y * y)) +
        (R * (I * (-k_x))) * (I * (-k_x)) * exp (I * (-k_x * x + k_y * y)) +
        ((I * k_y) * (I * k_y) * exp (I * (k_x * x + k_y * y)) +
          (R * (I * k_y)) * (I * k_y) * exp (I * (-k_x * x + k_y * y))) +
        k ^ 2 * (exp (I * (k_x * x + k_y * y)) + R * exp (I * (-k_x * x + k_y * y)))
      = (I ^ 2 * (k_x ^ 2 + k_y ^ 2) + k ^ 2) * exp (I * (k_x * x + k_y * y)) +
          R * (I ^ 2 * (k_x ^ 2 + k_y ^ 2) + k ^ 2) * exp (I * (-k_x * x + k_y * y)) := by ring
    _ = 0 := by rw [hI, hdisp]; ring

/-- Propagating specialization: with $k_x = \sqrt{k^2 - k_y^2}$ and $k_y^2 \le k^2$, both
`leftHalfSpaceField` and `rightHalfSpaceField` satisfy the 2D Helmholtz equation. -/
theorem halfSpaceFields_helmholtz_of_le {k k_y : ℝ} (h : k_y ^ 2 ≤ k ^ 2)
    (R T : ℂ) (x y : ℝ) :
    helmholtzResidual2D (k : ℂ)
        (leftHalfSpaceField (longitudinalWavenumber1D k k_y) k_y R) x y = 0 ∧
      helmholtzResidual2D (k : ℂ)
        (rightHalfSpaceField (longitudinalWavenumber1D k k_y) k_y T) x y = 0 := by
  have hdisp : (longitudinalWavenumber1D k k_y : ℂ) ^ 2 + (k_y : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
    exact_mod_cast longitudinalWavenumber1D_sq_add_sq h
  exact ⟨leftHalfSpaceField_helmholtz hdisp R x y, rightHalfSpaceField_helmholtz hdisp T x y⟩

end HalfSpaceFields

section BoundaryReactance

/-- Continuity of the plane-wave field across the interface $x = 0$ at any transverse coordinate
$y \in \mathbb{R}$ holds if and only if $T = 1 + R$. -/
theorem interface_continuity_iff (k_x k_y R T : ℂ) (y : ℝ) :
    rightHalfSpaceField k_x k_y T 0 y = leftHalfSpaceField k_x k_y R 0 y ↔ T = 1 + R := by
  simp only [rightHalfSpaceField, leftHalfSpaceField, Complex.ofReal_zero, mul_zero, zero_add]
  have hexp : exp (I * (k_y * y)) ≠ 0 := Complex.exp_ne_zero _
  calc
    T * exp (I * (k_y * y)) = exp (I * (k_y * y)) + R * exp (I * (k_y * y))
      ↔ T * exp (I * (k_y * y)) = (1 + R) * exp (I * (k_y * y)) := by ring_nf
    _ ↔ T = 1 + R := mul_left_inj' hexp

/-- Uniform continuity of the plane-wave field along the entire interface $x = 0$ holds if and
only if $T = 1 + R$. -/
theorem interface_continuity_forall_iff (k_x k_y R T : ℂ) :
    (∀ y : ℝ, rightHalfSpaceField k_x k_y T 0 y = leftHalfSpaceField k_x k_y R 0 y) ↔
      T = 1 + R :=
  ⟨fun h ↦ (interface_continuity_iff k_x k_y R T 0).mp (h 0),
   fun h y ↦ (interface_continuity_iff k_x k_y R T y).mpr h⟩

/-- Boundary reactance $F(T) := i(1/T - 1)$ associated with a transmission amplitude $T$. -/
noncomputable def reactanceOfTransmission (T : ℂ) : ℂ :=
  I * (1 / T - 1)

lemma reactanceOfTransmission_def (T : ℂ) :
    reactanceOfTransmission T = I * (1 / T - 1) := by rfl

/-- Transmission amplitude $T(F) := 1 / (1 - i F)$ determined by a boundary reactance $F$. -/
noncomputable def transmissionOfReactance (F : ℂ) : ℂ :=
  1 / (1 - I * F)

lemma transmissionOfReactance_def (F : ℂ) :
    transmissionOfReactance F = 1 / (1 - I * F) := by rfl

/-- Reflection amplitude $R(F) := i F / (1 - i F) = T(F) - 1$ determined by $F$. -/
noncomputable def reflectionOfReactance (F : ℂ) : ℂ :=
  (I * F) / (1 - I * F)

lemma reflectionOfReactance_def (F : ℂ) :
    reflectionOfReactance F = (I * F) / (1 - I * F) := by rfl

/-- Under continuity $T = 1 + R$, the Robin jump condition
$\partial_x \phi_+(0^+,y) - \partial_x \phi_-(0^-,y) = -k^2 \alpha \phi(0,y)$ at any $y \in
\mathbb{R}$ holds if and only if $F = i(1/T - 1) = k^2 \alpha / (2 k_x)$. -/
theorem interface_robin_jump_iff {k k_x k_y α R T : ℂ} (hkx : k_x ≠ 0) (hT : T ≠ 0)
    (hcont : T = 1 + R) (y : ℝ) :
    deriv (fun s ↦ rightHalfSpaceField k_x k_y T s y) 0 -
        deriv (fun s ↦ leftHalfSpaceField k_x k_y R s y) 0 =
        -k ^ 2 * α * rightHalfSpaceField k_x k_y T 0 y ↔
      reactanceOfTransmission T = k ^ 2 * α / (2 * k_x) := by
  rw [deriv_x_rightHalfSpaceField, deriv_x_leftHalfSpaceField, rightHalfSpaceField_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_add]
  have hR : R = T - 1 := by linear_combination -hcont
  rw [hR]
  have hexp : exp (I * (k_y * y)) ≠ 0 := Complex.exp_ne_zero _
  have h2kx : 2 * k_x ≠ 0 := mul_ne_zero two_ne_zero hkx
  have hI : I ^ 2 = -1 := I_sq
  constructor
  · intro hjump
    have hcancel : 2 * I * k_x * (T - 1) = -k ^ 2 * α * T :=
      mul_right_cancel₀ hexp (by linear_combination hjump)
    rw [reactanceOfTransmission_def]
    field_simp [hT, h2kx]
    linear_combination -hcancel
  · intro hreac
    rw [reactanceOfTransmission_def] at hreac
    have hpoly : I * (1 - T) * (2 * k_x) = k ^ 2 * α * T := by
      have h1 := (div_eq_div_iff hT h2kx).mp (by
        have hrew : I * (1 / T - 1) = I * (1 - T) / T := by field_simp [hT]
        rwa [← hrew])
      exact h1
    linear_combination -exp (I * (k_y * y)) * hpoly

/-- Forward Robin jump implication along the entire interface $x = 0$. -/
theorem robin_jump_reactance_eq {k k_x k_y α R T : ℂ} (hkx : k_x ≠ 0) (hT : T ≠ 0)
    (hcont : T = 1 + R)
    (hjump : ∀ y : ℝ, deriv (fun s ↦ rightHalfSpaceField k_x k_y T s y) 0 -
      deriv (fun s ↦ leftHalfSpaceField k_x k_y R s y) 0 =
      -k ^ 2 * α * rightHalfSpaceField k_x k_y T 0 y) :
    reactanceOfTransmission T = k ^ 2 * α / (2 * k_x) :=
  (interface_robin_jump_iff hkx hT hcont 0).mp (hjump 0)

/-- Inverse relation between `transmissionOfReactance` and `reactanceOfTransmission`. -/
@[simp]
theorem reactanceOfTransmission_transmissionOfReactance (F : ℂ) :
    reactanceOfTransmission (transmissionOfReactance F) = F := by
  unfold reactanceOfTransmission transmissionOfReactance
  have hI : I ^ 2 = -1 := I_sq
  field_simp
  linear_combination -F * hI

/-- Inverse relation recovering $T$ from `reactanceOfTransmission T`. -/
theorem transmissionOfReactance_reactanceOfTransmission {T : ℂ} (hT : T ≠ 0) :
    transmissionOfReactance (reactanceOfTransmission T) = T := by
  unfold transmissionOfReactance reactanceOfTransmission
  have hI : I ^ 2 = -1 := I_sq
  have hden : 1 - I * (I * (1 / T - 1)) ≠ 0 := by
    have : 1 - I * (I * (1 / T - 1)) = 1 / T := by
      linear_combination -(1 / T - 1) * hI
    rw [this]
    exact one_div_ne_zero hT
  field_simp [hT, hden]
  linear_combination (1 - T) * hI

/-- Exact identity $1 - I \cdot \mathrm{reactanceOfTransmission}(T) = 1 / T$. -/
theorem one_sub_I_mul_reactanceOfTransmission (T : ℂ) :
    1 - I * reactanceOfTransmission T = 1 / T := by
  unfold reactanceOfTransmission
  have hI : I ^ 2 = -1 := I_sq
  linear_combination -(1 / T - 1) * hI

/-- Continuity relation $R(F) = T(F) - 1$. -/
theorem transmissionOfReactance_sub_one {F : ℂ} (hF : 1 - I * F ≠ 0) :
    transmissionOfReactance F - 1 = reflectionOfReactance F := by
  unfold transmissionOfReactance reflectionOfReactance
  field_simp [hF]
  ring

/-- For a real boundary reactance $F \in \mathbb{R}$, the denominator $1 - i F$ is nonzero. -/
theorem one_sub_I_mul_ofReal_ne_zero (F : ℝ) : 1 - I * (F : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- Squared norm of $1 - i F$ for real $F$. -/
theorem normSq_one_sub_I_mul_ofReal (F : ℝ) :
    ‖1 - I * (F : ℂ)‖ ^ 2 = 1 + F ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- Squared transmission intensity $|T(F)|^2 = 1 / (1 + F^2)$ for real reactance
$F \in \mathbb{R}$. -/
theorem normSq_transmissionOfReactance_real (F : ℝ) :
    ‖transmissionOfReactance (F : ℂ)‖ ^ 2 = 1 / (1 + F ^ 2) := by
  rw [transmissionOfReactance_def, norm_div, div_pow, norm_one, one_pow,
    normSq_one_sub_I_mul_ofReal]

/-- Squared reflection intensity $|R(F)|^2 = F^2 / (1 + F^2)$ for real reactance
$F \in \mathbb{R}$. -/
theorem normSq_reflectionOfReactance_real (F : ℝ) :
    ‖reflectionOfReactance (F : ℂ)‖ ^ 2 = F ^ 2 / (1 + F ^ 2) := by
  rw [reflectionOfReactance_def, norm_div, div_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, normSq_one_sub_I_mul_ofReal]

/-- Passive energy conservation $|R|^2 + |T|^2 = 1$ when the boundary reactance $F$ is real. -/
theorem passive_energy_conservation (F : ℝ) :
    ‖reflectionOfReactance (F : ℂ)‖ ^ 2 + ‖transmissionOfReactance (F : ℂ)‖ ^ 2 = 1 := by
  rw [normSq_reflectionOfReactance_real, normSq_transmissionOfReactance_real]
  have hpos : 1 + F ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Exact passivity characterization: for $1 - i F \neq 0$, lossless energy conservation
$|R(F)|^2 + |T(F)|^2 = 1$ holds if and only if $F$ is real-valued ($\mathrm{Im}(F) = 0$). -/
theorem normSq_reflection_add_transmission_eq_one_iff {F : ℂ} (hF : 1 - I * F ≠ 0) :
    ‖reflectionOfReactance F‖ ^ 2 + ‖transmissionOfReactance F‖ ^ 2 = 1 ↔ F.im = 0 := by
  rw [reflectionOfReactance_def, transmissionOfReactance_def, norm_div, norm_div, div_pow, div_pow,
    norm_mul, norm_I, one_mul, norm_one, one_pow]
  have hden_pos : 0 < ‖1 - I * F‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hF)
  rw [← add_div, div_eq_one_iff_eq hden_pos.ne']
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, sub_neg_eq_add, Complex.sub_im, Complex.one_im,
    Complex.mul_im]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-- Passive transmission bounds $0 < |T|^2 \le 1$ for every real reactance $F \in \mathbb{R}$. -/
theorem passive_transmission_bounds (F : ℝ) :
    0 < ‖transmissionOfReactance (F : ℂ)‖ ^ 2 ∧ ‖transmissionOfReactance (F : ℂ)‖ ^ 2 ≤ 1 := by
  rw [normSq_transmissionOfReactance_real]
  have hpos : 0 < 1 + F ^ 2 := by positivity
  refine ⟨div_pos zero_lt_one hpos, ?_⟩
  rw [div_le_one hpos]
  linarith [sq_nonneg F]

end BoundaryReactance

end Papers.arxiv_2606_23645
