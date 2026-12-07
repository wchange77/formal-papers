module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Marc Gauger, Felix
   Krieg, Jannis Clausius, Stephan ten Brink, "Phase-Equivariant Polar Coded Modulation",
   arXiv:2305.01972 (v1), https://arxiv.org/abs/2305.01972. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Blind Phase Estimation for Fourfold-Symmetric Constellations

This module formalizes the blind carrier phase estimation framework of Geiselhart, Gauger,
Krieg, Clausius, and ten Brink (*Phase-Equivariant Polar Coded Modulation*):

1. Fourfold phase decomposition $\phi = \phi_{\mathrm{i}} + \phi_{\mathrm{f}}$ into a quadrant
   multiple $\phi_{\mathrm{i}} = m \frac{\pi}{2}$ with $m \in \mathbb{Z}/4\mathbb{Z}$ and a
   fractional fine phase offset $\phi_{\mathrm{f}} \in [0, \pi/2)$.
2. Maximum Likelihood (ML) blind phase log-likelihood over a complex constellation
   $\mathcal{K} \subset \mathbb{C}$, its $\pi/2$-periodicity under fourfold rotational
   invariance of $\mathcal{K}$, its $2\pi$-periodicity for arbitrary $\mathcal{K}$, and the
   existence of a global maximizer in $[0, 2\pi)$ whenever $\mathcal{K}$ is nonempty.
3. Viterbi–Viterbi Phase Estimation (VVPE) for $M$-PSK constellations and the fourfold rotational
   invariance of the $M = 4$ estimator under $\pi/2$ phase shifts.
4. Rice–Rice–Cowley (RRC) 16-QAM three-ring decomposition into inner (4 points), middle
   (8 points split into two 4-point QPSK sub-constellations), and outer (4 points) rings,
   establishing their $\pi/2$-rotational closure, mutual disjointness, cardinalities, and
   squared-amplitude rings.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_01972

open scoped BigOperators

public section

/-! ### Fourfold Phase Decomposition -/

/-- The coarse quadrant multiple $\phi_{\mathrm{i}} = m \frac{\pi}{2}$ associated with a
quadrant index $m \in \mathbb{Z}/4\mathbb{Z}$. -/
@[expose] noncomputable def phaseIntegerPart (m : ZMod 4) : ℝ :=
  (m.val : ℝ) * (Real.pi / 2)

theorem phaseIntegerPart_def :
    phaseIntegerPart = fun m : ZMod 4 ↦ (m.val : ℝ) * (Real.pi / 2) :=
  rfl

@[simp]
theorem phaseIntegerPart_apply (m : ZMod 4) :
    phaseIntegerPart m = (m.val : ℝ) * (Real.pi / 2) :=
  rfl

theorem phaseIntegerPart_zero : phaseIntegerPart 0 = 0 := by
  simp [phaseIntegerPart]

theorem phaseIntegerPart_nonneg (m : ZMod 4) : 0 ≤ phaseIntegerPart m := by
  rw [phaseIntegerPart_apply]
  exact mul_nonneg (Nat.cast_nonneg _) (by positivity)

theorem phaseIntegerPart_lt_two_pi (m : ZMod 4) : phaseIntegerPart m < 2 * Real.pi := by
  rw [phaseIntegerPart_apply]
  have hm : (m.val : ℝ) < 4 := by exact_mod_cast ZMod.val_lt m
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- The quadrant index $m = \lfloor \phi / (\pi/2) \rfloor \bmod 4 \in \mathbb{Z}/4\mathbb{Z}$
of a real carrier phase offset $\phi$. -/
@[expose] noncomputable def phaseQuadrant (ϕ : ℝ) : ZMod 4 :=
  (⌊ϕ / (Real.pi / 2)⌋ : ZMod 4)

theorem phaseQuadrant_def :
    phaseQuadrant = fun ϕ : ℝ ↦ (⌊ϕ / (Real.pi / 2)⌋ : ZMod 4) :=
  rfl

@[simp]
theorem phaseQuadrant_apply (ϕ : ℝ) :
    phaseQuadrant ϕ = (⌊ϕ / (Real.pi / 2)⌋ : ZMod 4) :=
  rfl

/-- The fractional (fine) phase offset $\phi_{\mathrm{f}} \in [0, \pi/2)$ obtained by reducing
$\phi$ modulo $\pi/2$. -/
@[expose] noncomputable def phaseFractionalPart (ϕ : ℝ) : ℝ :=
  ϕ - (⌊ϕ / (Real.pi / 2)⌋ : ℝ) * (Real.pi / 2)

theorem phaseFractionalPart_def :
    phaseFractionalPart = fun ϕ : ℝ ↦ ϕ - (⌊ϕ / (Real.pi / 2)⌋ : ℝ) * (Real.pi / 2) :=
  rfl

@[simp]
theorem phaseFractionalPart_apply (ϕ : ℝ) :
    phaseFractionalPart ϕ = ϕ - (⌊ϕ / (Real.pi / 2)⌋ : ℝ) * (Real.pi / 2) :=
  rfl

/-- The fractional phase offset $\phi_{\mathrm{f}}$ is always nonnegative. -/
theorem phaseFractionalPart_nonneg (ϕ : ℝ) : 0 ≤ phaseFractionalPart ϕ := by
  rw [phaseFractionalPart_apply]
  have hpi : 0 < Real.pi / 2 := by positivity
  have hle : (⌊ϕ / (Real.pi / 2)⌋ : ℝ) ≤ ϕ / (Real.pi / 2) := Int.floor_le _
  have hmul : (⌊ϕ / (Real.pi / 2)⌋ : ℝ) * (Real.pi / 2) ≤ ϕ :=
    (le_div_iff₀ hpi).mp hle
  linarith

/-- The fractional phase offset $\phi_{\mathrm{f}}$ is strictly less than $\pi / 2$. -/
theorem phaseFractionalPart_lt_pi_div_two (ϕ : ℝ) : phaseFractionalPart ϕ < Real.pi / 2 := by
  rw [phaseFractionalPart_apply]
  have hpi : 0 < Real.pi / 2 := by positivity
  have hlt : ϕ / (Real.pi / 2) < (⌊ϕ / (Real.pi / 2)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul : ϕ < ((⌊ϕ / (Real.pi / 2)⌋ : ℝ) + 1) * (Real.pi / 2) :=
    (div_lt_iff₀ hpi).mp hlt
  linarith

/-- Every real phase $\phi$ decomposes modulo $2\pi$ as
$\phi = \phi_{\mathrm{i}} + \phi_{\mathrm{f}} + 2\pi k$ with $k \in \mathbb{Z}$. -/
theorem exists_phase_decomposition (ϕ : ℝ) :
    ∃ k : ℤ, ϕ = phaseIntegerPart (phaseQuadrant ϕ) +
      phaseFractionalPart ϕ + (k : ℝ) * (2 * Real.pi) := by
  set q : ℤ := ⌊ϕ / (Real.pi / 2)⌋
  refine ⟨q / 4, ?_⟩
  rw [phaseIntegerPart_apply, phaseQuadrant_apply, phaseFractionalPart_apply]
  have hval : ((q : ZMod 4).val : ℤ) = q % 4 := ZMod.val_intCast q
  have hdiv : q % 4 + 4 * (q / 4) = q := Int.emod_add_mul_ediv q 4
  have hcast : (((q : ZMod 4).val : ℤ) : ℝ) + 4 * ((q / 4 : ℤ) : ℝ) = (q : ℝ) := by
    exact_mod_cast (hval ▸ hdiv)
  simp only [Int.cast_natCast] at hcast
  calc
    ϕ = (q : ℝ) * (Real.pi / 2) + (ϕ - (q : ℝ) * (Real.pi / 2)) := by ring
    _ = (((q : ZMod 4).val : ℝ) + 4 * ((q / 4 : ℤ) : ℝ)) * (Real.pi / 2) +
          (ϕ - (q : ℝ) * (Real.pi / 2)) := by rw [hcast]
    _ = ((q : ZMod 4).val : ℝ) * (Real.pi / 2) + (ϕ - (q : ℝ) * (Real.pi / 2)) +
          ((q / 4 : ℤ) : ℝ) * (2 * Real.pi) := by ring

/-- For $\phi \in [0, 2\pi)$, the decomposition holds exactly without an extra $2\pi$ multiple:
$\phi = \phi_{\mathrm{i}} + \phi_{\mathrm{f}}$. -/
theorem phase_decomposition_Ico {ϕ : ℝ} (h₀ : 0 ≤ ϕ) (h₂ : ϕ < 2 * Real.pi) :
    ϕ = phaseIntegerPart (phaseQuadrant ϕ) + phaseFractionalPart ϕ := by
  have hpi : 0 < Real.pi / 2 := by positivity
  set q : ℤ := ⌊ϕ / (Real.pi / 2)⌋
  have hq0 : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg h₀ hpi.le)
  have hq4 : q < 4 := by
    rw [Int.floor_lt, div_lt_iff₀ hpi]
    norm_num
    linarith
  have hval : ((q : ZMod 4).val : ℤ) = q := by
    rw [ZMod.val_intCast]
    change q % 4 = q
    exact Int.emod_eq_of_lt hq0 hq4
  have hcast : (((q : ZMod 4).val : ℤ) : ℝ) = (q : ℝ) := by exact_mod_cast hval
  simp only [Int.cast_natCast] at hcast
  rw [phaseIntegerPart_apply, phaseQuadrant_apply, phaseFractionalPart_apply, hcast]
  ring

/-- Advancing $\phi$ by $\pi / 2$ increments the quadrant index by
$1 \in \mathbb{Z}/4\mathbb{Z}$. -/
theorem phaseQuadrant_add_pi_div_two (ϕ : ℝ) :
    phaseQuadrant (ϕ + Real.pi / 2) = phaseQuadrant ϕ + 1 := by
  rw [phaseQuadrant_apply, phaseQuadrant_apply]
  have hpi : (Real.pi / 2) ≠ 0 := by positivity
  have hdiv : (ϕ + Real.pi / 2) / (Real.pi / 2) = ϕ / (Real.pi / 2) + 1 := by
    rw [add_div, div_self hpi]
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]

/-- Advancing $\phi$ by $\pi / 2$ leaves the fractional phase $\phi_{\mathrm{f}}$ invariant. -/
theorem phaseFractionalPart_add_pi_div_two (ϕ : ℝ) :
    phaseFractionalPart (ϕ + Real.pi / 2) = phaseFractionalPart ϕ := by
  rw [phaseFractionalPart_apply, phaseFractionalPart_apply]
  have hpi : (Real.pi / 2) ≠ 0 := by positivity
  have hdiv : (ϕ + Real.pi / 2) / (Real.pi / 2) = ϕ / (Real.pi / 2) + 1 := by
    rw [add_div, div_self hpi]
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

/-! ### Maximum Likelihood (ML) Blind Phase Estimation -/

/-- The Maximum Likelihood blind phase log-likelihood function
$$\ell(\phi) = \sum_{i=0}^{N_{\mathrm{c}}-1} \ln \sum_{x \in \mathcal{K}}
\exp\left(-\frac{\lvert y_i - x e^{j\phi} \rvert^2}{2\sigma^2}\right)$$
for received symbols $y$, constellation $\mathcal{K}$, and noise variance $\sigma^2$. -/
@[expose] noncomputable def mlPhaseLogLikelihood {Nc : ℕ} (K : Finset ℂ) (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) : ℝ :=
  ∑ i : Fin Nc, Real.log (∑ x ∈ K,
    Real.exp (-‖y i - x * Complex.exp (Complex.I * (ϕ : ℂ))‖ ^ 2 / (2 * σsq)))

theorem mlPhaseLogLikelihood_def {Nc : ℕ} :
    @mlPhaseLogLikelihood Nc =
      fun (K : Finset ℂ) (σsq : ℝ) (y : Fin Nc → ℂ) (ϕ : ℝ) ↦
        ∑ i : Fin Nc, Real.log (∑ x ∈ K,
          Real.exp (-‖y i - x * Complex.exp (Complex.I * (ϕ : ℂ))‖ ^ 2 / (2 * σsq))) :=
  rfl

@[simp]
theorem mlPhaseLogLikelihood_apply {Nc : ℕ} (K : Finset ℂ) (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood K σsq y ϕ =
      ∑ i : Fin Nc, Real.log (∑ x ∈ K,
        Real.exp (-‖y i - x * Complex.exp (Complex.I * (ϕ : ℂ))‖ ^ 2 / (2 * σsq))) :=
  rfl

private theorem exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
  have h : Complex.I * (Real.pi / 2) = (Real.pi / 2 : ℂ) * Complex.I := mul_comm _ _
  rw [h]
  exact Complex.exp_pi_div_two_mul_I

/-- If the constellation $\mathcal{K}$ is closed under counterclockwise $\pi/2$ rotation
$x \mapsto x e^{j\pi/2}$, then the ML log-likelihood is $\pi/2$-periodic. -/
theorem mlPhaseLogLikelihood_add_pi_div_two {Nc : ℕ} {K : Finset ℂ}
    (hK : ∀ x ∈ K, x * Complex.exp (Complex.I * (Real.pi / 2)) ∈ K)
    (σsq : ℝ) (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood K σsq y (ϕ + Real.pi / 2) = mlPhaseLogLikelihood K σsq y ϕ := by
  rw [mlPhaseLogLikelihood_apply, mlPhaseLogLikelihood_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  let rot : ℂ → ℂ := fun x ↦ x * Complex.exp (Complex.I * (Real.pi / 2))
  have hrot_inj : Function.Injective rot :=
    fun a b hab ↦ mul_right_cancel₀ (Complex.exp_ne_zero _) hab
  have himg_sub : K.image rot ⊆ K := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact hK x hx
  have himg_eq : K.image rot = K :=
    Finset.eq_of_subset_of_card_le himg_sub
      (le_of_eq (Finset.card_image_of_injective K hrot_inj).symm)
  refine Finset.sum_bij (fun x _ ↦ rot x) (fun x hx ↦ hK x hx)
    (fun a _ b _ hab ↦ hrot_inj hab) ?_ ?_
  · intro z hz
    rw [← himg_eq] at hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro x _
    have hexp :
        x * Complex.exp (Complex.I * ((ϕ + Real.pi / 2 : ℝ) : ℂ)) =
          rot x * Complex.exp (Complex.I * (ϕ : ℂ)) := by
      dsimp [rot]
      rw [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, mul_add,
        Complex.exp_add]
      ring
    rw [hexp]

/-- Adding any quadrant multiple $\phi_{\mathrm{i}} = m \frac{\pi}{2}$ preserves the ML
log-likelihood when $\mathcal{K}$ is $\pi/2$-rotationally closed. -/
theorem mlPhaseLogLikelihood_add_quadrant {Nc : ℕ} {K : Finset ℂ}
    (hK : ∀ x ∈ K, x * Complex.exp (Complex.I * (Real.pi / 2)) ∈ K)
    (σsq : ℝ) (y : Fin Nc → ℂ) (ϕ : ℝ) (m : ZMod 4) :
    mlPhaseLogLikelihood K σsq y (ϕ + phaseIntegerPart m) = mlPhaseLogLikelihood K σsq y ϕ := by
  rw [phaseIntegerPart_apply]
  induction m.val with
  | zero => simp
  | succ n ih =>
    have hstep :
        ϕ + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (ϕ + (n : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast
      ring
    rw [hstep, mlPhaseLogLikelihood_add_pi_div_two hK, ih]

/-- For every constellation $\mathcal{K}$, the ML phase log-likelihood is $2\pi$-periodic. -/
theorem mlPhaseLogLikelihood_add_two_pi {Nc : ℕ} (K : Finset ℂ) (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood K σsq y (ϕ + 2 * Real.pi) = mlPhaseLogLikelihood K σsq y ϕ := by
  rw [mlPhaseLogLikelihood_apply, mlPhaseLogLikelihood_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I * ((ϕ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ϕ : ℂ)) := by
    have harg :
        Complex.I * ((ϕ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (ϕ : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Shifting $\phi$ by any integer multiple $2\pi k$ leaves the ML log-likelihood unchanged. -/
theorem mlPhaseLogLikelihood_add_int_mul_two_pi {Nc : ℕ} (K : Finset ℂ) (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) (k : ℤ) :
    mlPhaseLogLikelihood K σsq y (ϕ + (k : ℝ) * (2 * Real.pi)) =
      mlPhaseLogLikelihood K σsq y ϕ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep :
        ϕ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (ϕ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast
      ring
    rw [hstep, mlPhaseLogLikelihood_add_two_pi, ih]
  | pred n ih =>
    have hstep :
        (ϕ + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          ϕ + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [← ih, ← hstep, mlPhaseLogLikelihood_add_two_pi]

/-- For any fourfold-symmetric constellation $\mathcal{K}$, the ML log-likelihood at $\phi$
depends only on the fractional phase offset $\phi_{\mathrm{f}} \in [0, \pi/2)$. -/
theorem mlPhaseLogLikelihood_eq_fractional {Nc : ℕ} {K : Finset ℂ}
    (hK : ∀ x ∈ K, x * Complex.exp (Complex.I * (Real.pi / 2)) ∈ K)
    (σsq : ℝ) (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood K σsq y ϕ = mlPhaseLogLikelihood K σsq y (phaseFractionalPart ϕ) := by
  obtain ⟨k, hk⟩ := exists_phase_decomposition ϕ
  conv_lhs => rw [hk]
  rw [mlPhaseLogLikelihood_add_int_mul_two_pi, add_comm (phaseIntegerPart _),
    mlPhaseLogLikelihood_add_quadrant hK]

/-- Whenever the constellation $\mathcal{K}$ is nonempty, there exists a Maximum Likelihood
phase estimate $\hat{\phi} \in [0, 2\pi)$ maximizing $\ell(\phi)$ over all $\phi \in \mathbb{R}$. -/
theorem exists_mlPhaseEstimate {Nc : ℕ} {K : Finset ℂ} (hK : K.Nonempty)
    (σsq : ℝ) (y : Fin Nc → ℂ) :
    ∃ ϕ_hat ∈ Set.Ico 0 (2 * Real.pi), ∀ ϕ : ℝ,
      mlPhaseLogLikelihood K σsq y ϕ ≤ mlPhaseLogLikelihood K σsq y ϕ_hat := by
  have hsum_cont :
      ∀ (s : Finset ℂ) (g : ℂ → ℝ → ℝ),
        (∀ x ∈ s, Continuous (g x)) → Continuous (fun ϕ : ℝ ↦ ∑ x ∈ s, g x ϕ) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hg_ins : Continuous (fun ϕ : ℝ ↦ g a ϕ + ∑ x ∈ s, g x ϕ) :=
        (hg a (Finset.mem_insert_self a s)).add
          (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))
      simpa [Finset.sum_insert ha] using hg_ins
  have hcont : Continuous (fun ϕ : ℝ ↦ mlPhaseLogLikelihood K σsq y ϕ) := by
    rw [mlPhaseLogLikelihood_def]
    have hterm :
        ∀ i : Fin Nc, Continuous (fun ϕ : ℝ ↦ Real.log (∑ x ∈ K,
          Real.exp (-‖y i - x * Complex.exp (Complex.I * (ϕ : ℂ))‖ ^ 2 / (2 * σsq)))) := by
      intro i
      refine Continuous.log ?_ fun ϕ ↦ ?_
      · refine hsum_cont K _ fun x _ ↦ ?_
        refine Real.continuous_exp.comp ?_
        refine Continuous.div_const ?_ _
        refine Continuous.neg ?_
        refine (Continuous.norm ?_).pow 2
        refine continuous_const.sub (continuous_const.mul ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      · exact ne_of_gt (Finset.sum_pos (fun x _ ↦ Real.exp_pos _) hK)
    induction (Finset.univ : Finset (Fin Nc)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      have hadd :
          Continuous (fun ϕ : ℝ ↦
            Real.log (∑ x ∈ K,
              Real.exp (-‖y i - x * Complex.exp (Complex.I * (ϕ : ℂ))‖ ^ 2 / (2 * σsq))) +
            ∑ j ∈ s, Real.log (∑ x ∈ K,
              Real.exp (-‖y j - x * Complex.exp (Complex.I * (ϕ : ℂ))‖ ^ 2 / (2 * σsq)))) :=
        (hterm i).add ih
      simpa [Finset.sum_insert hi] using hadd
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    Set.nonempty_Icc.mpr (by positivity)
  obtain ⟨ϕ₀, hϕ₀_mem, hϕ₀_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hIco_bound :
      ∃ ϕ_hat ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        ∀ ϕ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          mlPhaseLogLikelihood K σsq y ϕ ≤ mlPhaseLogLikelihood K σsq y ϕ_hat := by
    rcases lt_or_eq_of_le hϕ₀_mem.2 with hlt | heq
    · exact ⟨ϕ₀, ⟨hϕ₀_mem.1, hlt⟩, fun ϕ hϕ ↦ hϕ₀_max hϕ⟩
    · refine ⟨0, ⟨le_rfl, by positivity⟩, fun ϕ hϕ ↦ ?_⟩
      have h0 : mlPhaseLogLikelihood K σsq y 0 = mlPhaseLogLikelihood K σsq y ϕ₀ := by
        rw [heq]
        have hper := (mlPhaseLogLikelihood_add_two_pi K σsq y 0).symm
        simpa using hper
      rw [h0]
      exact hϕ₀_max hϕ
  obtain ⟨ϕ_hat, hϕ_hat_mem, hϕ_hat_max⟩ := hIco_bound
  refine ⟨ϕ_hat, hϕ_hat_mem, fun ϕ ↦ ?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊ϕ / (2 * Real.pi)⌋
  set ϕ' : ℝ := ϕ - (k : ℝ) * (2 * Real.pi)
  have hϕ'_nonneg : 0 ≤ ϕ' := by
    have hle : (k : ℝ) * (2 * Real.pi) ≤ ϕ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    dsimp [ϕ']
    linarith
  have hϕ'_le : ϕ' ≤ 2 * Real.pi := by
    have hlt : ϕ < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    dsimp [ϕ']
    linarith
  have hper : mlPhaseLogLikelihood K σsq y ϕ = mlPhaseLogLikelihood K σsq y ϕ' := by
    have hsplit : ϕ = ϕ' + (k : ℝ) * (2 * Real.pi) := by dsimp [ϕ']; ring
    rw [hsplit, mlPhaseLogLikelihood_add_int_mul_two_pi]
  rw [hper]
  exact hϕ_hat_max ϕ' ⟨hϕ'_nonneg, hϕ'_le⟩

/-! ### Viterbi–Viterbi Phase Estimation (VVPE) -/

/-- The normalized $M$-th power $z^M / \lvert z \rvert^{M-1}$ (defined as $0$ at $z = 0$) used
in the Viterbi–Viterbi phase estimator. -/
@[expose] noncomputable def vvpeNormalizedPower (M : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ M / (‖z‖ : ℂ) ^ (M - 1)

theorem vvpeNormalizedPower_def :
    vvpeNormalizedPower = fun (M : ℕ) (z : ℂ) ↦
      if z = 0 then 0 else z ^ M / (‖z‖ : ℂ) ^ (M - 1) :=
  rfl

@[simp]
theorem vvpeNormalizedPower_apply (M : ℕ) (z : ℂ) :
    vvpeNormalizedPower M z = if z = 0 then 0 else z ^ M / (‖z‖ : ℂ) ^ (M - 1) :=
  rfl

theorem vvpeNormalizedPower_zero (M : ℕ) : vvpeNormalizedPower M 0 = 0 := by
  simp [vvpeNormalizedPower]

/-- The Viterbi–Viterbi blind fine phase estimate
$$\hat{\phi}_{\mathrm{f}} = \frac{1}{M} \arctan\left(
\frac{\sum_{i=0}^{N_{\mathrm{c}}-1} \mathrm{Im}\bigl(y_i^M / \lvert y_i \rvert^{M-1}\bigr)}
     {\sum_{i=0}^{N_{\mathrm{c}}-1} \mathrm{Re}\bigl(y_i^M / \lvert y_i \rvert^{M-1}\bigr)}
\right).$$ -/
@[expose] noncomputable def vvpeEstimate {Nc : ℕ} (M : ℕ) (y : Fin Nc → ℂ) : ℝ :=
  (1 / (M : ℝ)) * Real.arctan
    ((∑ i : Fin Nc, (vvpeNormalizedPower M (y i)).im) /
     (∑ i : Fin Nc, (vvpeNormalizedPower M (y i)).re))

theorem vvpeEstimate_def {Nc : ℕ} :
    @vvpeEstimate Nc = fun (M : ℕ) (y : Fin Nc → ℂ) ↦
      (1 / (M : ℝ)) * Real.arctan
        ((∑ i : Fin Nc, (vvpeNormalizedPower M (y i)).im) /
         (∑ i : Fin Nc, (vvpeNormalizedPower M (y i)).re)) :=
  rfl

@[simp]
theorem vvpeEstimate_apply {Nc : ℕ} (M : ℕ) (y : Fin Nc → ℂ) :
    vvpeEstimate M y =
      (1 / (M : ℝ)) * Real.arctan
        ((∑ i : Fin Nc, (vvpeNormalizedPower M (y i)).im) /
         (∑ i : Fin Nc, (vvpeNormalizedPower M (y i)).re)) :=
  rfl

/-- Rotating any complex sample by $e^{j\pi/2} = j$ preserves its normalized fourth power. -/
theorem vvpeNormalizedPower_four_mul_exp_pi_div_two (z : ℂ) :
    vvpeNormalizedPower 4 (z * Complex.exp (Complex.I * (Real.pi / 2))) =
      vvpeNormalizedPower 4 z := by
  rw [exp_I_mul_pi_div_two, vvpeNormalizedPower_apply, vvpeNormalizedPower_apply]
  have hzero : z * Complex.I = 0 ↔ z = 0 := mul_eq_zero_iff_right Complex.I_ne_zero
  by_cases hz : z = 0
  · simp [hz]
  · have hzi : z * Complex.I ≠ 0 := mt hzero.mp hz
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzi),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    have hnorm : ‖z * Complex.I‖ = ‖z‖ := by simp
    have hpow : (z * Complex.I) ^ 4 = z ^ 4 := by
      calc
        (z * Complex.I) ^ 4 = z ^ 4 * (Complex.I ^ 2) ^ 2 := by ring
        _ = z ^ 4 := by simp
    rw [hnorm, hpow]

/-- The $M = 4$ Viterbi–Viterbi phase estimator is invariant under rotating every received
symbol by $e^{j\pi/2}$, exhibiting its fourfold rotational phase ambiguity. -/
theorem vvpeEstimate_four_invariant_pi_div_two {Nc : ℕ} (y : Fin Nc → ℂ) :
    vvpeEstimate 4 (fun i ↦ y i * Complex.exp (Complex.I * (Real.pi / 2))) =
      vvpeEstimate 4 y := by
  rw [vvpeEstimate_apply, vvpeEstimate_apply]
  simp only [vvpeNormalizedPower_four_mul_exp_pi_div_two]

private theorem exp_I_mul_phaseIntegerPart_succ (m : ℕ) :
    Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((m : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (Real.pi / 2)) := by
  have harg :
      Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * (((m : ℝ) * (Real.pi / 2) : ℝ) : ℂ) +
          Complex.I * (Real.pi / 2) := by
    push_cast
    ring
  rw [harg, Complex.exp_add]

/-- Rotating every received symbol by any quadrant multiple $e^{j m \pi / 2}$ leaves the
$M = 4$ Viterbi–Viterbi phase estimate invariant. -/
theorem vvpeEstimate_four_invariant_quadrant {Nc : ℕ} (y : Fin Nc → ℂ) (m : ZMod 4) :
    vvpeEstimate 4 (fun i ↦ y i * Complex.exp (Complex.I * phaseIntegerPart m)) =
      vvpeEstimate 4 y := by
  rw [phaseIntegerPart_apply]
  induction m.val with
  | zero => simp
  | succ n ih =>
    have hmul :
        (fun i ↦ y i *
          Complex.exp (Complex.I * ((((n + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ))) =
        (fun i ↦ (y i *
          Complex.exp (Complex.I * (((n : ℝ) * (Real.pi / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (Real.pi / 2))) := by
      funext i
      rw [exp_I_mul_phaseIntegerPart_succ, mul_assoc]
    rw [hmul, vvpeEstimate_four_invariant_pi_div_two, ih]

/-! ### Rice–Rice–Cowley (RRC) 16-QAM Three-Ring Decomposition -/

/-- The innermost amplitude ring $\{\pm 1 \pm j\}$ of the 16-QAM constellation
(radius $\sqrt{2}$). -/
@[expose] noncomputable def rrcInnerRing : Finset ℂ :=
  {1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I}

theorem rrcInnerRing_def :
    rrcInnerRing = {1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I} :=
  rfl

@[simp]
theorem rrcInnerRing_apply :
    rrcInnerRing = {1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I} :=
  rfl

/-- The first QPSK sub-constellation $\{3 + j, -1 + 3j, -3 - j, 1 - 3j\}$ on the middle
amplitude ring of 16-QAM. -/
@[expose] noncomputable def rrcMiddleSubA : Finset ℂ :=
  {3 + Complex.I, -1 + 3 * Complex.I, -3 - Complex.I, 1 - 3 * Complex.I}

theorem rrcMiddleSubA_def :
    rrcMiddleSubA = {3 + Complex.I, -1 + 3 * Complex.I, -3 - Complex.I, 1 - 3 * Complex.I} :=
  rfl

@[simp]
theorem rrcMiddleSubA_apply :
    rrcMiddleSubA = {3 + Complex.I, -1 + 3 * Complex.I, -3 - Complex.I, 1 - 3 * Complex.I} :=
  rfl

/-- The second QPSK sub-constellation $\{1 + 3j, -3 + j, -1 - 3j, 3 - j\}$ on the middle
amplitude ring of 16-QAM. -/
@[expose] noncomputable def rrcMiddleSubB : Finset ℂ :=
  {1 + 3 * Complex.I, -3 + Complex.I, -1 - 3 * Complex.I, 3 - Complex.I}

theorem rrcMiddleSubB_def :
    rrcMiddleSubB = {1 + 3 * Complex.I, -3 + Complex.I, -1 - 3 * Complex.I, 3 - Complex.I} :=
  rfl

@[simp]
theorem rrcMiddleSubB_apply :
    rrcMiddleSubB = {1 + 3 * Complex.I, -3 + Complex.I, -1 - 3 * Complex.I, 3 - Complex.I} :=
  rfl

/-- The middle amplitude ring of the 16-QAM constellation (radius $\sqrt{10}$), partitioned
into the two QPSK sub-constellations `rrcMiddleSubA` and `rrcMiddleSubB`. -/
@[expose] noncomputable def rrcMiddleRing : Finset ℂ :=
  rrcMiddleSubA ∪ rrcMiddleSubB

theorem rrcMiddleRing_def :
    rrcMiddleRing = rrcMiddleSubA ∪ rrcMiddleSubB :=
  rfl

@[simp]
theorem rrcMiddleRing_apply :
    rrcMiddleRing = rrcMiddleSubA ∪ rrcMiddleSubB :=
  rfl

/-- The outermost amplitude ring $\{\pm 3 \pm 3j\}$ of the 16-QAM constellation
(radius $3\sqrt{2}$). -/
@[expose] noncomputable def rrcOuterRing : Finset ℂ :=
  {3 + 3 * Complex.I, -3 + 3 * Complex.I, -3 - 3 * Complex.I, 3 - 3 * Complex.I}

theorem rrcOuterRing_def :
    rrcOuterRing =
      {3 + 3 * Complex.I, -3 + 3 * Complex.I, -3 - 3 * Complex.I, 3 - 3 * Complex.I} :=
  rfl

@[simp]
theorem rrcOuterRing_apply :
    rrcOuterRing =
      {3 + 3 * Complex.I, -3 + 3 * Complex.I, -3 - 3 * Complex.I, 3 - 3 * Complex.I} :=
  rfl

/-- The innermost 16-QAM ring is closed under multiplication by $e^{j\pi/2}$. -/
theorem rrcInnerRing_rot_closed :
    ∀ z ∈ rrcInnerRing, z * Complex.exp (Complex.I * (Real.pi / 2)) ∈ rrcInnerRing := by
  intro z hz
  rw [exp_I_mul_pi_div_two]
  simp only [rrcInnerRing_apply, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; right; ring_nf; simp [Complex.I_sq]; ring
  · left; ring_nf; simp [Complex.I_sq]; ring

/-- The first middle-ring QPSK sub-constellation is closed under multiplication by $e^{j\pi/2}$. -/
theorem rrcMiddleSubA_rot_closed :
    ∀ z ∈ rrcMiddleSubA, z * Complex.exp (Complex.I * (Real.pi / 2)) ∈ rrcMiddleSubA := by
  intro z hz
  rw [exp_I_mul_pi_div_two]
  simp only [rrcMiddleSubA_apply, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; right; ring_nf; simp [Complex.I_sq]; ring
  · left; ring_nf; simp [Complex.I_sq]; ring

/-- The second middle-ring QPSK sub-constellation is closed under multiplication by $e^{j\pi/2}$. -/
theorem rrcMiddleSubB_rot_closed :
    ∀ z ∈ rrcMiddleSubB, z * Complex.exp (Complex.I * (Real.pi / 2)) ∈ rrcMiddleSubB := by
  intro z hz
  rw [exp_I_mul_pi_div_two]
  simp only [rrcMiddleSubB_apply, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; right; ring_nf; simp [Complex.I_sq]; ring
  · left; ring_nf; simp [Complex.I_sq]; ring

/-- The middle 16-QAM ring is closed under multiplication by $e^{j\pi/2}$. -/
theorem rrcMiddleRing_rot_closed :
    ∀ z ∈ rrcMiddleRing, z * Complex.exp (Complex.I * (Real.pi / 2)) ∈ rrcMiddleRing := by
  intro z hz
  rw [rrcMiddleRing_apply, Finset.mem_union] at hz ⊢
  rcases hz with hA | hB
  · exact Or.inl (rrcMiddleSubA_rot_closed z hA)
  · exact Or.inr (rrcMiddleSubB_rot_closed z hB)

/-- The outermost 16-QAM ring is closed under multiplication by $e^{j\pi/2}$. -/
theorem rrcOuterRing_rot_closed :
    ∀ z ∈ rrcOuterRing, z * Complex.exp (Complex.I * (Real.pi / 2)) ∈ rrcOuterRing := by
  intro z hz
  rw [exp_I_mul_pi_div_two]
  simp only [rrcOuterRing_apply, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; left; ring_nf; simp [Complex.I_sq]; ring
  · right; right; right; ring_nf; simp [Complex.I_sq]; ring
  · left; ring_nf; simp [Complex.I_sq]; ring

private theorem complex_ne_of_coord_ne {z w : ℂ} (hne : z.re ≠ w.re ∨ z.im ≠ w.im) : z ≠ w := by
  intro h
  rcases hne with hre | him
  · exact hre (congrArg Complex.re h)
  · exact him (congrArg Complex.im h)

/-- The two QPSK sub-constellations forming the middle 16-QAM ring are disjoint. -/
theorem rrcMiddleSub_disjoint : Disjoint rrcMiddleSubA rrcMiddleSubB := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  simp only [rrcMiddleSubA_apply, rrcMiddleSubB_apply, Finset.mem_insert,
    Finset.mem_singleton] at hzA hzB
  rcases hzA with rfl | rfl | rfl | rfl <;>
    rcases hzB with h | h | h | h <;>
    exact absurd h (complex_ne_of_coord_ne (by norm_num))

/-- Every point on the inner ring has squared norm $2$. -/
theorem rrcInnerRing_normSq {z : ℂ} (hz : z ∈ rrcInnerRing) : ‖z‖ ^ 2 = 2 := by
  simp only [rrcInnerRing_apply, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
    norm_num

/-- Every point on the middle ring has squared norm $10$. -/
theorem rrcMiddleRing_normSq {z : ℂ} (hz : z ∈ rrcMiddleRing) : ‖z‖ ^ 2 = 10 := by
  simp only [rrcMiddleRing_apply, rrcMiddleSubA_apply, rrcMiddleSubB_apply,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
    norm_num

/-- Every point on the outer ring has squared norm $18$. -/
theorem rrcOuterRing_normSq {z : ℂ} (hz : z ∈ rrcOuterRing) : ‖z‖ ^ 2 = 18 := by
  simp only [rrcOuterRing_apply, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
    norm_num

/-- The inner and middle 16-QAM rings are disjoint. -/
theorem rrcInner_middle_disjoint : Disjoint rrcInnerRing rrcMiddleRing := by
  rw [Finset.disjoint_left]
  intro z hzI hzM
  have h1 := rrcInnerRing_normSq hzI
  have h2 := rrcMiddleRing_normSq hzM
  linarith

/-- The inner and outer 16-QAM rings are disjoint. -/
theorem rrcInner_outer_disjoint : Disjoint rrcInnerRing rrcOuterRing := by
  rw [Finset.disjoint_left]
  intro z hzI hzO
  have h1 := rrcInnerRing_normSq hzI
  have h2 := rrcOuterRing_normSq hzO
  linarith

/-- The middle and outer 16-QAM rings are disjoint. -/
theorem rrcMiddle_outer_disjoint : Disjoint rrcMiddleRing rrcOuterRing := by
  rw [Finset.disjoint_left]
  intro z hzM hzO
  have h1 := rrcMiddleRing_normSq hzM
  have h2 := rrcOuterRing_normSq hzO
  linarith

private theorem card_four_finset {a b c d : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset ℂ).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hcd]
  · simp [hbc, hbd]
  · simp [hab, hac, had]

/-- The inner 16-QAM ring has cardinality $4$. -/
theorem rrcInnerRing_card : rrcInnerRing.card = 4 := by
  rw [rrcInnerRing_apply]
  refine card_four_finset ?_ ?_ ?_ ?_ ?_ ?_ <;> exact complex_ne_of_coord_ne (by norm_num)

/-- The first middle-ring QPSK sub-constellation has cardinality $4$. -/
theorem rrcMiddleSubA_card : rrcMiddleSubA.card = 4 := by
  rw [rrcMiddleSubA_apply]
  refine card_four_finset ?_ ?_ ?_ ?_ ?_ ?_ <;> exact complex_ne_of_coord_ne (by norm_num)

/-- The second middle-ring QPSK sub-constellation has cardinality $4$. -/
theorem rrcMiddleSubB_card : rrcMiddleSubB.card = 4 := by
  rw [rrcMiddleSubB_apply]
  refine card_four_finset ?_ ?_ ?_ ?_ ?_ ?_ <;> exact complex_ne_of_coord_ne (by norm_num)

/-- The middle 16-QAM ring has cardinality $8 = 4 + 4$. -/
theorem rrcMiddleRing_card : rrcMiddleRing.card = 8 := by
  rw [rrcMiddleRing_apply, Finset.card_union_of_disjoint rrcMiddleSub_disjoint,
    rrcMiddleSubA_card, rrcMiddleSubB_card]

/-- The outer 16-QAM ring has cardinality $4$. -/
theorem rrcOuterRing_card : rrcOuterRing.card = 4 := by
  rw [rrcOuterRing_apply]
  refine card_four_finset ?_ ?_ ?_ ?_ ?_ ?_ <;> exact complex_ne_of_coord_ne (by norm_num)

/-- The three amplitude rings partition $16$ distinct constellation points. -/
theorem rrc_union_card : (rrcInnerRing ∪ rrcMiddleRing ∪ rrcOuterRing).card = 16 := by
  have h12 : Disjoint (rrcInnerRing ∪ rrcMiddleRing) rrcOuterRing :=
    Finset.disjoint_union_left.mpr ⟨rrcInner_outer_disjoint, rrcMiddle_outer_disjoint⟩
  rw [Finset.card_union_of_disjoint h12,
    Finset.card_union_of_disjoint rrcInner_middle_disjoint,
    rrcInnerRing_card, rrcMiddleRing_card, rrcOuterRing_card]

end

end Papers.arxiv_2305_01972
