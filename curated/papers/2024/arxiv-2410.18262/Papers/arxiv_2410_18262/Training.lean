module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priscilla Canizares, Davide Murari,
   Carola-Bibiane Schönlieb, Ferdia Sherry, Zakhar Shumaylov, "Hamiltonian Matching for
   Symplectic Neural Integrators", arXiv:2410.18262 (v1), https://arxiv.org/abs/2410.18262.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18262.SympFlow

/-!
# Training SympFlow with Hamiltonian Matching and Long-Time Extension

Formalization of Sections 2.2–2.3 (lines 218–235) of Canizares, Murari, Schönlieb, Sherry, and
Shumaylov, *Hamiltonian Matching for Symplectic Neural Integrators* (`arXiv:2410.18262v1`), proved
under standard Lean axioms on top of `Papers.arxiv_2410_18262.SympFlow`.

## Mathematical overview

1. **Forward invariance and physics-informed + Hamiltonian matching loss (Section 2.3)**:
   - Energy sublevel sets of a differentiable autonomous Hamiltonian are forward invariant under
     its exact flow (`isForwardInvariant_sublevel_of_autonomous`).
   - Nonnegativity and zero-loss characterizations for the physics-informed loss $\mathcal{L}_1$,
     the Hamiltonian matching loss $\mathcal{L}_2$, and the combined objective
     $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$.
   - Consistency and converse characterization: an $L$-layer $C^2$ SympFlow network ($1 \le L$)
     generates an exact autonomous Hamiltonian flow of $H$ if and only if its network Hamiltonian
     $\mathcal{H}(\bar{\psi})(t, x)$ matches $H(x)$ up to a purely time-dependent spatial offset
     $c(t)$ (`isAutonomousHamiltonianFlow_sympFlowNetwork_of_hamiltonian_matched`,
     `exists_time_offset_of_isAutonomousHamiltonianFlow_sympFlowNetwork`), in which case
     $\mathcal{L}_1(\bar{\psi}) = 0$ (and $\mathcal{L}(\bar{\psi}) = 0$ when $c \equiv 0$).

2. **Long-time extension (`\label{eq:longTimeExtension}`, Section 2.3)**:
   Given a SympFlow $\bar{\psi}$ on $[0, \Delta t]$, its extension
   $$\psi_t(x_0) := \bar{\psi}_{t - \Delta t\lfloor t / \Delta t \rfloor} \circ
     \left(\bar{\psi}_{\Delta t}\right)^{\lfloor t / \Delta t \rfloor}(x_0)$$
   satisfies $t - \Delta t\lfloor t / \Delta t \rfloor \in [0, \Delta t)$, agrees with
   $\bar{\psi}_t$ on $[0, \Delta t)$, satisfies $\psi_{t + \Delta t} = \psi_t \circ
   \bar{\psi}_{\Delta t}$, preserves symplecticity, Liouville phase-space volume, forward
   invariance, and exact autonomous energy, and recovers the exact Hamiltonian flow identically
   whenever $\bar{\psi}$ has the flow semigroup property or is a globally Lipschitz autonomous
   Hamiltonian flow (`longTimeExtension_eq_of_semigroup`, `longTimeExtension_eq_of_lipschitz`).

## Main declarations

- `hamiltonianMatchingLoss_nonneg`, `hamiltonianMatchingLoss_eq_zero_iff`,
  `isForwardInvariant_sublevel_of_autonomous`, `physicsInformedLoss_nonneg`,
  `totalSympFlowLoss_nonneg`, `physicsInformedLoss_eq_zero_iff`,
  `totalSympFlowLoss_eq_zero_iff`, `physicsInformedLoss_eq_zero_of_isAutonomousHamiltonianFlow`:
  nonnegativity, zero-loss equivalences, and energy-sublevel forward invariance.
- `isAutonomousHamiltonianFlow_sympFlowNetwork_of_hamiltonian_matched`,
  `exists_time_offset_of_isAutonomousHamiltonianFlow_sympFlowNetwork`,
  `physicsInformedLoss_sympFlowNetwork_eq_zero_of_hamiltonian_matched`,
  `totalSympFlowLoss_sympFlowNetwork_eq_zero_of_hamiltonian_matched`: exact equivalence between
  Hamiltonian matching (up to a time-dependent offset) and autonomous Hamiltonian flow generation.
- `longTimeExtension_remainder_mem_Ico`, `longTimeExtension_zero`,
  `longTimeExtension_of_mem_Ico`, `longTimeExtension_nat_mul`, `longTimeExtension_add_step`,
  `isForwardInvariant_longTimeExtension`, `longTimeExtension_eq_of_semigroup`,
  `longTimeExtension_eq_of_lipschitz`, `isSymplecticMap_longTimeExtension`,
  `isSymplecticMap_longTimeExtension_sympFlowNetwork`, `measurePreserving_longTimeExtension`,
  `measurePreserving_longTimeExtension_sympFlowNetwork`,
  `energy_conserved_longTimeExtension_of_autonomous`,
  `energy_conserved_longTimeExtension_sympFlowNetwork`: long-time extension identities,
  symplecticity, Liouville volume preservation, and exact energy conservation.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_18262

open MeasureTheory TauCeti
open scoped BigOperators

noncomputable section

/-! ### Forward invariance and training losses $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}$ -/

section ForwardInvariance

variable {V : Type*}

/-- The Hamiltonian matching loss $\mathcal{L}_2$ is always nonnegative. -/
theorem hamiltonianMatchingLoss_nonneg (Hnet : ℝ → V × V → ℝ) (H : V × V → ℝ) {M : ℕ}
    (t : Fin M → ℝ) (x : Fin M → V × V) :
    0 ≤ hamiltonianMatchingLoss Hnet H t x := by
  rw [hamiltonianMatchingLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For $M > 0$, $\mathcal{L}_2(\bar{\psi}) = 0$ if and only if the network Hamiltonian agrees
with the target Hamiltonian at every collocation point $(t_i, x^i)$. -/
theorem hamiltonianMatchingLoss_eq_zero_iff (Hnet : ℝ → V × V → ℝ) (H : V × V → ℝ) {M : ℕ}
    (hM : 0 < M) (t : Fin M → ℝ) (x : Fin M → V × V) :
    hamiltonianMatchingLoss Hnet H t x = 0 ↔
      ∀ i : Fin M, Hnet (t i) (x i) = H (x i) := by
  have hM' : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [hamiltonianMatchingLoss_def, mul_eq_zero, or_iff_right hM',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end ForwardInvariance

section Losses

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every energy sublevel set $\Omega_E = \{x \in V \times V \mid H(x) \le E\}$ of a differentiable
autonomous Hamiltonian $H$ is forward invariant under any exact autonomous Hamiltonian flow
$\phi_{H, t}$. -/
theorem isForwardInvariant_sublevel_of_autonomous {H : V × V → ℝ} {φ : ℝ → V × V → V × V}
    (hφ : IsAutonomousHamiltonianFlow H φ) (hH : Differentiable ℝ H) (E : ℝ) :
    IsForwardInvariant φ {x : V × V | H x ≤ E} := by
  intro t _ x hx
  change H (φ t x) ≤ E
  rwa [hφ.energy_conserved hH t x]

/-- The physics-informed loss $\mathcal{L}_1$ is always nonnegative. -/
theorem physicsInformedLoss_nonneg (ψ : ℝ → V × V → V × V) (H : V × V → ℝ) {N : ℕ}
    (t : Fin N → ℝ) (x₀ : Fin N → V × V) :
    0 ≤ physicsInformedLoss ψ H t x₀ := by
  rw [physicsInformedLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ phaseSqNorm_nonneg _)

/-- The combined SympFlow training loss $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$ is always
nonnegative. -/
theorem totalSympFlowLoss_nonneg (layers : ℕ → SympFlowLayer V) (L : ℕ) (H : V × V → ℝ)
    {N M : ℕ} (t₁ : Fin N → ℝ) (x₀ : Fin N → V × V)
    (t₂ : Fin M → ℝ) (x : Fin M → V × V) :
    0 ≤ totalSympFlowLoss layers L H t₁ x₀ t₂ x := by
  rw [totalSympFlowLoss_def, sympFlowHamiltonianMatchingLoss_def]
  exact add_nonneg (physicsInformedLoss_nonneg _ H t₁ x₀)
    (hamiltonianMatchingLoss_nonneg _ H t₂ x)

/-- For $N > 0$, $\mathcal{L}_1(\bar{\psi}) = 0$ if and only if the Hamiltonian ODE residual
vanishes at every collocation point $(t_i, x_0^i)$. -/
theorem physicsInformedLoss_eq_zero_iff (ψ : ℝ → V × V → V × V) (H : V × V → ℝ) {N : ℕ}
    (hN : 0 < N) (t : Fin N → ℝ) (x₀ : Fin N → V × V) :
    physicsInformedLoss ψ H t x₀ = 0 ↔
      ∀ i : Fin N,
        _root_.deriv (fun s ↦ ψ s (x₀ i)) (t i) = hamiltonianGradField H (ψ (t i) (x₀ i)) := by
  have hN' : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [physicsInformedLoss_def, mul_eq_zero, or_iff_right hN',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ phaseSqNorm_nonneg _)]
  simp [sub_eq_zero]

/-- For $N > 0$ and $M > 0$, $\mathcal{L}(\bar{\psi}) = \mathcal{L}_1(\bar{\psi}) +
\mathcal{L}_2(\bar{\psi}) = 0$ if and only if both the Hamiltonian ODE residual vanishes at every
physics-informed collocation point $(t_{1, i}, x_0^i)$ and $\mathcal{H}(\bar{\psi})$ matches $H$
at every matching collocation point $(t_{2, j}, x^j)$. -/
theorem totalSympFlowLoss_eq_zero_iff (layers : ℕ → SympFlowLayer V) (L : ℕ) (H : V × V → ℝ)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (t₁ : Fin N → ℝ) (x₀ : Fin N → V × V)
    (t₂ : Fin M → ℝ) (x : Fin M → V × V) :
    totalSympFlowLoss layers L H t₁ x₀ t₂ x = 0 ↔
      (∀ i : Fin N,
        _root_.deriv (fun s ↦ sympFlowNetworkFlow layers L s (x₀ i)) (t₁ i) =
          hamiltonianGradField H (sympFlowNetworkFlow layers L (t₁ i) (x₀ i))) ∧
      (∀ j : Fin M, sympFlowNetworkHamiltonian layers L (t₂ j) (x j) = H (x j)) := by
  rw [totalSympFlowLoss_def, sympFlowHamiltonianMatchingLoss_def,
    add_eq_zero_iff_of_nonneg (physicsInformedLoss_nonneg _ H t₁ x₀)
      (hamiltonianMatchingLoss_nonneg _ H t₂ x),
    physicsInformedLoss_eq_zero_iff _ H hN t₁ x₀,
    hamiltonianMatchingLoss_eq_zero_iff _ H hM t₂ x]

/-- Any exact autonomous Hamiltonian flow of $H$ has identically zero physics-informed loss
$\mathcal{L}_1 = 0$ on every collocation dataset. -/
theorem physicsInformedLoss_eq_zero_of_isAutonomousHamiltonianFlow
    {H : V × V → ℝ} {φ : ℝ → V × V → V × V}
    (hφ : IsAutonomousHamiltonianFlow H φ) {N : ℕ}
    (t : Fin N → ℝ) (x₀ : Fin N → V × V) :
    physicsInformedLoss φ H t x₀ = 0 := by
  rw [physicsInformedLoss_def]
  have hsum : (∑ i : Fin N,
      phaseSqNorm (_root_.deriv (fun s ↦ φ s (x₀ i)) (t i) -
        hamiltonianGradField H (φ (t i) (x₀ i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(hφ.hasDerivAt (t i) (x₀ i)).deriv, sub_self, phaseSqNorm_zero]
  rw [hsum, mul_zero]

/-- If an $L$-layer $C^2$ SympFlow architecture ($1 \le L$) has network Hamiltonian
$\mathcal{H}(\bar{\psi})$ matching the target autonomous Hamiltonian $H$ up to a time-dependent
spatial offset $c(t)$ (i.e. $\mathcal{H}(\bar{\psi})(t, x) = H(x) + c(t)$ for all $t, x$), then
the network flow $\bar{\psi}_t$ is an exact autonomous Hamiltonian flow of $H$. -/
theorem isAutonomousHamiltonianFlow_sympFlowNetwork_of_hamiltonian_matched
    {layers : ℕ → SympFlowLayer V} {L : ℕ} {H : V × V → ℝ} {c : ℝ → ℝ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    (hmatch : ∀ t x, sympFlowNetworkHamiltonian layers L t x = H x + c t) :
    IsAutonomousHamiltonianFlow H (fun t x ↦ sympFlowNetworkFlow layers L t x) where
  hasDerivAt t x := by
    have hexact := isExactHamiltonianFlow_sympFlowNetwork hL hlayers
    have hfun : sympFlowNetworkHamiltonian layers L t = fun y ↦ H y + c t :=
      funext (hmatch t)
    simpa only [hfun, hamiltonianGradField_add_const] using hexact.hasDerivAt t x
  apply_zero x := (isExactHamiltonianFlow_sympFlowNetwork hL hlayers).apply_zero x

/-- Conversely, if an $L$-layer $C^2$ SympFlow architecture ($1 \le L$) generates an exact
autonomous Hamiltonian flow of a differentiable Hamiltonian $H$, then its network Hamiltonian
$\mathcal{H}(\bar{\psi})(t, x)$ agrees with $H(x)$ up to a purely time-dependent spatial offset
$c(t)$. -/
theorem exists_time_offset_of_isAutonomousHamiltonianFlow_sympFlowNetwork
    {layers : ℕ → SympFlowLayer V} {L : ℕ} {H : V × V → ℝ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    (hH : Differentiable ℝ H)
    (hflow : IsAutonomousHamiltonianFlow H (fun t x ↦ sympFlowNetworkFlow layers L t x)) :
    ∃ c : ℝ → ℝ, ∀ t x, sympFlowNetworkHamiltonian layers L t x = H x + c t := by
  have hexact := isExactHamiltonianFlow_sympFlowNetwork hL hlayers
  have hdiff_net : ∀ t, Differentiable ℝ (sympFlowNetworkHamiltonian layers L t) := by
    intro t
    rw [sympFlowNetworkHamiltonian_eq_suffix layers hL]
    exact differentiable_sympFlowSuffixHamiltonian hL hlayers t
  have hexact_H : IsExactHamiltonianFlow (fun _ ↦ H) (sympFlowNetworkFlow layers L) :=
    { apply_zero := hflow.apply_zero
      hasDerivAt := hflow.hasDerivAt
      differentiable_uncurry := hexact.differentiable_uncurry
      differentiable_symm := hexact.differentiable_symm
      isSymplectic := hexact.isSymplectic }
  refine ⟨fun t ↦ sympFlowNetworkHamiltonian layers L t 0 - H 0, fun t x ↦ ?_⟩
  have hconst := eq_add_const_of_isExactHamiltonianFlow_eq hdiff_net (fun _ ↦ hH)
    hexact hexact_H t x 0
  exact sub_eq_iff_eq_add'.mp hconst

/-- If an $L$-layer $C^2$ SympFlow architecture ($1 \le L$) matches the target Hamiltonian $H$ up
to a time-dependent spatial offset $c(t)$, then its physics-informed loss
$\mathcal{L}_1(\bar{\psi})$ vanishes on every collocation dataset. -/
theorem physicsInformedLoss_sympFlowNetwork_eq_zero_of_hamiltonian_matched
    {layers : ℕ → SympFlowLayer V} {L : ℕ} {H : V × V → ℝ} {c : ℝ → ℝ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    (hmatch : ∀ t x, sympFlowNetworkHamiltonian layers L t x = H x + c t)
    {N : ℕ} (t : Fin N → ℝ) (x₀ : Fin N → V × V) :
    physicsInformedLoss (fun s y ↦ sympFlowNetworkFlow layers L s y) H t x₀ = 0 :=
  physicsInformedLoss_eq_zero_of_isAutonomousHamiltonianFlow
    (isAutonomousHamiltonianFlow_sympFlowNetwork_of_hamiltonian_matched hL hlayers hmatch) t x₀

/-- If an $L$-layer $C^2$ SympFlow architecture ($1 \le L$) matches the target Hamiltonian $H$
identically ($\mathcal{H}(\bar{\psi})(t, x) = H(x)$ for all $t, x$), then the total SympFlow
training objective $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$ vanishes identically on every
collocation dataset. -/
theorem totalSympFlowLoss_sympFlowNetwork_eq_zero_of_hamiltonian_matched
    {layers : ℕ → SympFlowLayer V} {L : ℕ} {H : V × V → ℝ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    (hmatch : ∀ t x, sympFlowNetworkHamiltonian layers L t x = H x)
    {N M : ℕ} (t₁ : Fin N → ℝ) (x₀ : Fin N → V × V)
    (t₂ : Fin M → ℝ) (x : Fin M → V × V) :
    totalSympFlowLoss layers L H t₁ x₀ t₂ x = 0 := by
  rw [totalSympFlowLoss_def,
    physicsInformedLoss_sympFlowNetwork_eq_zero_of_hamiltonian_matched hL hlayers
      (c := fun _ ↦ 0) (fun t y ↦ by rw [hmatch t y, add_zero]) t₁ x₀,
    sympFlowHamiltonianMatchingLoss_def, hamiltonianMatchingLoss_def]
  simp [hmatch]

end Losses

/-! ### Long-time extension (`\label{eq:longTimeExtension}`, Section 2.3) -/

section LongTimeExtension

variable {V : Type*}

/-- For $\Delta t > 0$ and $t \ge 0$, the fractional remainder time
$t - \Delta t\lfloor t / \Delta t \rfloor$ always lies in the half-open training interval
$[0, \Delta t)$. -/
theorem longTimeExtension_remainder_mem_Ico {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t) :
    t - Δt * (Nat.floor (t / Δt) : ℝ) ∈ Set.Ico 0 Δt := by
  have hdiv : 0 ≤ t / Δt := div_nonneg ht hΔt.le
  have hle : (Nat.floor (t / Δt) : ℝ) ≤ t / Δt := Nat.floor_le hdiv
  have hlt : t / Δt < (Nat.floor (t / Δt) : ℝ) + 1 := Nat.lt_floor_add_one (t / Δt)
  have hmul_le : Δt * (Nat.floor (t / Δt) : ℝ) ≤ t := by
    have := mul_le_mul_of_nonneg_left hle hΔt.le
    rwa [mul_div_cancel₀ t hΔt.ne'] at this
  have hmul_lt : t < Δt * (Nat.floor (t / Δt) : ℝ) + Δt := by
    have := mul_lt_mul_of_pos_left hlt hΔt
    rwa [mul_div_cancel₀ t hΔt.ne', mul_add, mul_one] at this
  exact ⟨sub_nonneg.mpr hmul_le, sub_lt_iff_lt_add'.mpr hmul_lt⟩

/-- On the initial training horizon $t \in [0, \Delta t)$ (with $\Delta t > 0$), the long-time
extension coincides with $\bar{\psi}_t$. -/
theorem longTimeExtension_of_mem_Ico (ψ : ℝ → V × V → V × V) {Δt t : ℝ}
    (hΔt : 0 < Δt) (ht : t ∈ Set.Ico 0 Δt) (x₀ : V × V) :
    longTimeExtension ψ Δt t x₀ = ψ t x₀ := by
  have hdiv : t / Δt < 1 := (div_lt_one hΔt).mpr ht.2
  have hfloor : Nat.floor (t / Δt) = 0 := Nat.floor_eq_zero.mpr hdiv
  rw [longTimeExtension_def, hfloor]
  simp

/-- For $\Delta t > 0$, at initial time $t = 0$, $\psi_0(x_0) = \bar{\psi}_0(x_0)$. -/
theorem longTimeExtension_zero (ψ : ℝ → V × V → V × V) {Δt : ℝ} (hΔt : 0 < Δt) (x₀ : V × V) :
    longTimeExtension ψ Δt 0 x₀ = ψ 0 x₀ :=
  longTimeExtension_of_mem_Ico ψ hΔt ⟨le_rfl, hΔt⟩ x₀

/-- At any integer multiple $t = k \Delta t$ ($k \in \mathbb{N}$, $\Delta t > 0$), if
$\bar{\psi}_0 = \mathrm{id}$, then $\psi_{k \Delta t}(x_0) = (\bar{\psi}_{\Delta t})^k(x_0)$. -/
theorem longTimeExtension_nat_mul {ψ : ℝ → V × V → V × V} {Δt : ℝ}
    (hΔt : 0 < Δt) (hzero : ∀ x, ψ 0 x = x) (k : ℕ) (x₀ : V × V) :
    longTimeExtension ψ Δt ((k : ℝ) * Δt) x₀ = (ψ Δt)^[k] x₀ := by
  have hdiv : (k : ℝ) * Δt / Δt = (k : ℝ) := mul_div_cancel_right₀ (k : ℝ) hΔt.ne'
  have hfloor : Nat.floor ((k : ℝ) * Δt / Δt) = k := by
    rw [hdiv, Nat.floor_natCast]
  rw [longTimeExtension_def, hfloor]
  have hsub : (k : ℝ) * Δt - Δt * (k : ℝ) = 0 := by ring
  rw [hsub, hzero]

/-- Advancing time by one step $\Delta t > 0$ pre-composes $\psi_t$ with $\bar{\psi}_{\Delta t}$:
$\psi_{t + \Delta t}(x_0) = \psi_t(\bar{\psi}_{\Delta t}(x_0))$ for all $t \ge 0$. -/
theorem longTimeExtension_add_step (ψ : ℝ → V × V → V × V) {Δt t : ℝ}
    (hΔt : 0 < Δt) (ht : 0 ≤ t) (x₀ : V × V) :
    longTimeExtension ψ Δt (t + Δt) x₀ = longTimeExtension ψ Δt t (ψ Δt x₀) := by
  have hdiv : (t + Δt) / Δt = t / Δt + 1 := by
    rw [add_div, div_self hΔt.ne']
  have hfloor : Nat.floor ((t + Δt) / Δt) = Nat.floor (t / Δt) + 1 := by
    rw [hdiv, Nat.floor_add_one (div_nonneg ht hΔt.le)]
  have hrem : t + Δt - Δt * (Nat.floor ((t + Δt) / Δt) : ℝ) =
      t - Δt * (Nat.floor (t / Δt) : ℝ) := by
    rw [hfloor, Nat.cast_add, Nat.cast_one]
    ring
  rw [longTimeExtension_def, hrem, hfloor, Function.iterate_succ_apply, longTimeExtension_def]

/-- If $\Omega \subset V \times V$ is invariant under $\bar{\psi}_s$ for every $s \in [0, \Delta t]$
(with $\Delta t > 0$), then $\Omega$ is forward invariant under the long-time extension $\psi_t$
for all $t \ge 0$. -/
theorem isForwardInvariant_longTimeExtension {ψ : ℝ → V × V → V × V} {Δt : ℝ} {Ω : Set (V × V)}
    (hΔt : 0 < Δt) (hΩ : ∀ s ∈ Set.Icc 0 Δt, Set.MapsTo (ψ s) Ω Ω) :
    IsForwardInvariant (longTimeExtension ψ Δt) Ω := by
  intro t ht x hx
  rw [longTimeExtension_def]
  have hstep : Set.MapsTo (ψ Δt) Ω Ω := hΩ Δt ⟨hΔt.le, le_rfl⟩
  have hiter : ∀ k : ℕ, ((ψ Δt)^[k] x) ∈ Ω := by
    intro k
    induction k with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep ih
  have hrem := longTimeExtension_remainder_mem_Ico hΔt ht
  exact hΩ _ ⟨hrem.1, hrem.2.le⟩ (hiter (Nat.floor (t / Δt)))

/-- If a family $\phi : \mathbb{R} \to V \times V \to V \times V$ satisfies the autonomous flow
semigroup property $\phi_{s + r}(x) = \phi_s(\phi_r(x))$ for all $s, r \ge 0$ and $\phi_0(x) = x$,
then its long-time extension from any step size $\Delta t > 0$ recovers $\phi_t$ identically for
all $t \ge 0$. -/
theorem longTimeExtension_eq_of_semigroup {φ : ℝ → V × V → V × V} {Δt : ℝ}
    (hΔt : 0 < Δt) (hzero : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s r : ℝ⦄, 0 ≤ s → 0 ≤ r → ∀ x, φ (s + r) x = φ s (φ r x))
    {t : ℝ} (ht : 0 ≤ t) (x₀ : V × V) :
    longTimeExtension φ Δt t x₀ = φ t x₀ := by
  have hiter : ∀ (k : ℕ) (x : V × V), (φ Δt)^[k] x = φ (Δt * (k : ℝ)) x := by
    intro k
    induction k with
    | zero =>
      intro x
      simp [hzero]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x,
        ← hadd hΔt.le (mul_nonneg hΔt.le (Nat.cast_nonneg n)) x]
      congr 1
      push_cast
      ring
  have hrem := longTimeExtension_remainder_mem_Ico hΔt ht
  rw [longTimeExtension_def, hiter,
    ← hadd hrem.1 (mul_nonneg hΔt.le (Nat.cast_nonneg _)) x₀, sub_add_cancel]

end LongTimeExtension

section LongTimeSymplecticity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- If every map $\bar{\psi}_s$ for $s \in [0, \Delta t]$ is a symplectic map on phase space,
then for every $\Delta t > 0$ and every $t \ge 0$, the long-time extension $\psi_t$ is a
symplectic map satisfying $[D\psi_t(x)]^\top \mathbf{J} [D\psi_t(x)] = \mathbf{J}$. -/
theorem isSymplecticMap_longTimeExtension {ψ : ℝ → V × V → V × V} {Δt t : ℝ}
    (hΔt : 0 < Δt) (ht : 0 ≤ t) (hψ : ∀ s ∈ Set.Icc 0 Δt, IsSymplecticMap (ψ s)) :
    IsSymplecticMap (longTimeExtension ψ Δt t) := by
  have hrem := longTimeExtension_remainder_mem_Ico hΔt ht
  have hrem_symp : IsSymplecticMap (ψ (t - Δt * (Nat.floor (t / Δt) : ℝ))) :=
    hψ _ ⟨hrem.1, hrem.2.le⟩
  have hstep_symp : IsSymplecticMap (ψ Δt) := hψ Δt ⟨hΔt.le, le_rfl⟩
  have hfun : longTimeExtension ψ Δt t =
      ψ (t - Δt * (Nat.floor (t / Δt) : ℝ)) ∘ (ψ Δt)^[Nat.floor (t / Δt)] :=
    funext fun x₀ ↦ longTimeExtension_def ψ Δt t x₀
  rw [hfun]
  exact hrem_symp.comp (hstep_symp.iterate (Nat.floor (t / Δt)))

/-- For any $L$-layer $C^2$ SympFlow architecture ($1 \le L$), the long-time extension $\psi_t$ from
any step size $\Delta t > 0$ is a symplectic phase-space map for every $t \ge 0$. -/
theorem isSymplecticMap_longTimeExtension_sympFlowNetwork {layers : ℕ → SympFlowLayer V} {L : ℕ}
    {Δt t : ℝ} (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    (hΔt : 0 < Δt) (ht : 0 ≤ t) :
    IsSymplecticMap (longTimeExtension (fun s x ↦ sympFlowNetworkFlow layers L s x) Δt t) :=
  isSymplecticMap_longTimeExtension hΔt ht fun s _ ↦
    (isExactHamiltonianFlow_sympFlowNetwork hL hlayers).isSymplecticMap s

/-- If every time slice $\bar{\psi}_s : V \times V \simeq V \times V$ for $s \in [0, \Delta t]$ is
symplectic, then for every $\Delta t > 0$ and $t \ge 0$, the long-time extension $\psi_t$
preserves every additive Haar measure $\mu$ on phase space $V \times V$. -/
theorem measurePreserving_longTimeExtension {ψ : ℝ → V × V ≃ V × V} {Δt t : ℝ}
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    (hΔt : 0 < Δt) (ht : 0 ≤ t) (hψ : ∀ s ∈ Set.Icc 0 Δt, IsSymplecticMap (ψ s)) :
    MeasurePreserving (longTimeExtensionEquiv ψ Δt t) μ μ := by
  have hfun : (longTimeExtensionEquiv ψ Δt t : V × V → V × V) =
      longTimeExtension (fun s x ↦ ψ s x) Δt t :=
    funext (longTimeExtensionEquiv_apply ψ Δt t)
  refine measurePreserving_of_isSymplecticMap (φ := longTimeExtensionEquiv ψ Δt t) ?_
  rw [hfun]
  exact isSymplecticMap_longTimeExtension hΔt ht hψ

/-- For any $L$-layer $C^2$ SympFlow architecture ($1 \le L$), the long-time extension $\psi_t$
from any step size $\Delta t > 0$ preserves every additive Haar measure $\mu$ on phase space
$V \times V$ for every $t \ge 0$. -/
theorem measurePreserving_longTimeExtension_sympFlowNetwork
    {layers : ℕ → SympFlowLayer V} {L : ℕ} {Δt t : ℝ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    (hΔt : 0 < Δt) (ht : 0 ≤ t) :
    MeasurePreserving (longTimeExtensionEquiv (sympFlowNetworkFlow layers L) Δt t) μ μ :=
  measurePreserving_longTimeExtension hΔt ht fun s _ ↦
    (isExactHamiltonianFlow_sympFlowNetwork hL hlayers).isSymplecticMap s

/-- The long-time extension of any exact autonomous Hamiltonian flow of a differentiable
Hamiltonian $\tilde{H}$ exactly conserves $\tilde{H}$ for all $\Delta t > 0$ and $t \ge 0$. -/
theorem energy_conserved_longTimeExtension_of_autonomous
    {Htilde : V × V → ℝ} {φ : ℝ → V × V → V × V}
    (hφ : IsAutonomousHamiltonianFlow Htilde φ) (hH : Differentiable ℝ Htilde)
    {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t) (x₀ : V × V) :
    Htilde (longTimeExtension φ Δt t x₀) = Htilde x₀ :=
  isForwardInvariant_longTimeExtension hΔt (Ω := {y | Htilde y = Htilde x₀})
    (fun s _ y hy ↦ by
      change Htilde (φ s y) = Htilde x₀
      rw [hφ.energy_conserved hH s y, hy]) ht rfl

/-- If an $L$-layer $C^2$ SympFlow architecture ($1 \le L$) matches a differentiable autonomous
Hamiltonian $\tilde{H}$ up to a time-dependent spatial offset $c(t)$, then its long-time
extension exactly conserves $\tilde{H}$ for every $\Delta t > 0$ and $t \ge 0$. -/
theorem energy_conserved_longTimeExtension_sympFlowNetwork
    {layers : ℕ → SympFlowLayer V} {L : ℕ} {Htilde : V × V → ℝ} {c : ℝ → ℝ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    (hH : Differentiable ℝ Htilde)
    (hmatch : ∀ t x, sympFlowNetworkHamiltonian layers L t x = Htilde x + c t)
    {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t) (x₀ : V × V) :
    Htilde (longTimeExtension (fun s x ↦ sympFlowNetworkFlow layers L s x) Δt t x₀) =
      Htilde x₀ :=
  energy_conserved_longTimeExtension_of_autonomous
    (isAutonomousHamiltonianFlow_sympFlowNetwork_of_hamiltonian_matched hL hlayers hmatch)
    hH hΔt ht x₀

/-- For any exact autonomous Hamiltonian flow $\phi$ whose Hamiltonian vector field is globally
Lipschitz, the long-time extension from any positive step size $\Delta t > 0$ agrees identically
with $\phi_t$ for all $t \ge 0$. -/
theorem longTimeExtension_eq_of_lipschitz
    {H : V × V → ℝ} {K : NNReal} {φ : ℝ → V × V → V × V}
    (hX : LipschitzWith K ((stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hφ : IsAutonomousHamiltonianFlow H φ) {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t)
    (x₀ : V × V) :
    longTimeExtension φ Δt t x₀ = φ t x₀ :=
  longTimeExtension_eq_of_semigroup hΔt hφ.apply_zero
    (fun _ _ _ _ x ↦ hamiltonianFlow_semigroup_of_lipschitz hX hφ _ _ x) ht x₀

end LongTimeSymplecticity

end

end Papers.arxiv_2410_18262
