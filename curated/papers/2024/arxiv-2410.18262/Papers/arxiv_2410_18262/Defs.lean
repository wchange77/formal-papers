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

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2410_18262.HamiltonianFlow

/-!
# Core Definitions for SympFlow Architecture, Losses, and Long-Time Extension

Core types, definitions, and definitional equations for Sections 2.1–2.3 of Canizares, Murari,
Schönlieb, Sherry, and Shumaylov, *Hamiltonian Matching for Symplectic Neural Integrators*
(`arXiv:2410.18262v1`).
-/

public section

namespace Papers.arxiv_2410_18262

open ContinuousLinearMap InnerProductSpace MeasureTheory PaperLib TauCeti
open scoped InnerProductSpace Gradient ContDiff BigOperators

noncomputable section

section FlowCompositionRecall

variable {V : Type*}

/-- Pointwise composition $\psi_t = \phi_{H_t^2, t} \circ \phi_{H_t^1, t}$ of two time-dependent
phase-space flow families. -/
abbrev compFlow (φ₂ φ₁ : ℝ → V × V ≃ V × V) (t : ℝ) : V × V ≃ V × V :=
  Dynamics.Hamiltonian.compFlow φ₂ φ₁ t

/-- Composed time-dependent Hamiltonian $H_t^3(x) = H_t^2(x) + H_t^1(\phi_{H_t^2, t}^{-1}(x))$
from Proposition 1. -/
abbrev composedHamiltonian (H₂ H₁ : ℝ → V × V → ℝ) (φ₂ : ℝ → V × V ≃ V × V)
    (t : ℝ) (x : V × V) : ℝ :=
  Dynamics.Hamiltonian.composedHamiltonian H₂ H₁ φ₂ t x

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Exact time-dependent Hamiltonian flow $\phi_{H_t, t} : V \times V \simeq V \times V$
(starting from time $0$) of $H : \mathbb{R} \to V \times V \to \mathbb{R}$. -/
abbrev IsExactHamiltonianFlow (H : ℝ → V × V → ℝ) (φ : ℝ → V × V ≃ V × V) : Prop :=
  Dynamics.Hamiltonian.IsExactHamiltonianFlow H φ

end FlowCompositionRecall

section PotentialHamiltonians

variable {V : Type*}

/-- Time-dependent position Hamiltonian $H_{\mathrm{p}, t}(q, p) = \dot{V}_{\mathrm{p}}(t, q)$. -/
def posHamiltonian (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) : ℝ :=
  _root_.deriv (fun s ↦ Vp s x.1) t

@[simp, grind =]
theorem posHamiltonian_apply (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    posHamiltonian Vp t x = _root_.deriv (fun s ↦ Vp s x.1) t := by rfl

/-- Time-dependent momentum Hamiltonian $H_{\mathrm{m}, t}(q, p) = \dot{V}_{\mathrm{m}}(t, p)$. -/
def momHamiltonian (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) : ℝ :=
  _root_.deriv (fun s ↦ Vm s x.2) t

@[simp, grind =]
theorem momHamiltonian_apply (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    momHamiltonian Vm t x = _root_.deriv (fun s ↦ Vm s x.2) t := by rfl

end PotentialHamiltonians

section PotentialFlows

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Position flow map $\phi_{\mathrm{p}, t}(q, p)$. -/
def posFlow (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) : V × V :=
  (x.1, x.2 - (∇ (Vp t) x.1 - ∇ (Vp 0) x.1))

@[simp, grind =]
theorem posFlow_apply (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    posFlow Vp t x = (x.1, x.2 - (∇ (Vp t) x.1 - ∇ (Vp 0) x.1)) := by rfl

/-- Explicit spatial inverse $\phi_{\mathrm{p}, t}^{-1}(q, p)$ of the position flow map. -/
def posFlowInv (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) : V × V :=
  (x.1, x.2 + (∇ (Vp t) x.1 - ∇ (Vp 0) x.1))

@[simp, grind =]
theorem posFlowInv_apply (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    posFlowInv Vp t x = (x.1, x.2 + (∇ (Vp t) x.1 - ∇ (Vp 0) x.1)) := by rfl

/-- Position flow map bundled as a phase-space equivalence $V \times V \simeq V \times V$. -/
def posFlowEquiv (Vp : ℝ → V → ℝ) (t : ℝ) : V × V ≃ V × V where
  toFun := posFlow Vp t
  invFun := posFlowInv Vp t
  left_inv x := by ext <;> simp [posFlow_apply, posFlowInv_apply]
  right_inv x := by ext <;> simp [posFlow_apply, posFlowInv_apply]

@[simp, grind =]
theorem posFlowEquiv_apply (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    posFlowEquiv Vp t x = (x.1, x.2 - (∇ (Vp t) x.1 - ∇ (Vp 0) x.1)) := by rfl

@[simp, grind =]
theorem posFlowEquiv_symm_apply (Vp : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    (posFlowEquiv Vp t).symm x = (x.1, x.2 + (∇ (Vp t) x.1 - ∇ (Vp 0) x.1)) := by rfl

/-- Momentum flow map $\phi_{\mathrm{m}, t}(q, p)$. -/
def momFlow (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) : V × V :=
  (x.1 + (∇ (Vm t) x.2 - ∇ (Vm 0) x.2), x.2)

@[simp, grind =]
theorem momFlow_apply (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    momFlow Vm t x = (x.1 + (∇ (Vm t) x.2 - ∇ (Vm 0) x.2), x.2) := by rfl

/-- Explicit spatial inverse $\phi_{\mathrm{m}, t}^{-1}(q, p)$ of the momentum flow map. -/
def momFlowInv (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) : V × V :=
  (x.1 - (∇ (Vm t) x.2 - ∇ (Vm 0) x.2), x.2)

@[simp, grind =]
theorem momFlowInv_apply (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    momFlowInv Vm t x = (x.1 - (∇ (Vm t) x.2 - ∇ (Vm 0) x.2), x.2) := by rfl

/-- Momentum flow map bundled as a phase-space equivalence $V \times V \simeq V \times V$. -/
def momFlowEquiv (Vm : ℝ → V → ℝ) (t : ℝ) : V × V ≃ V × V where
  toFun := momFlow Vm t
  invFun := momFlowInv Vm t
  left_inv x := by ext <;> simp [momFlow_apply, momFlowInv_apply]
  right_inv x := by ext <;> simp [momFlow_apply, momFlowInv_apply]

@[simp, grind =]
theorem momFlowEquiv_apply (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    momFlowEquiv Vm t x = (x.1 + (∇ (Vm t) x.2 - ∇ (Vm 0) x.2), x.2) := by rfl

@[simp, grind =]
theorem momFlowEquiv_symm_apply (Vm : ℝ → V → ℝ) (t : ℝ) (x : V × V) :
    (momFlowEquiv Vm t).symm x = (x.1 - (∇ (Vm t) x.2 - ∇ (Vm 0) x.2), x.2) := by rfl

end PotentialFlows

section SympFlowArchitecture

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Single alternated SympFlow layer pair $(V_{\mathrm{p}}, V_{\mathrm{m}})$. -/
@[ext]
structure SympFlowLayer (V : Type*) where
  /-- Time-dependent position potential $V_{\mathrm{p}}^i : \mathbb{R} \to V \to \mathbb{R}$. -/
  Vp : ℝ → V → ℝ
  /-- Time-dependent momentum potential $V_{\mathrm{m}}^i : \mathbb{R} \to V \to \mathbb{R}$. -/
  Vm : ℝ → V → ℝ

/-- Joint $C^2$ regularity predicate on a SympFlow layer pair $(V_{\mathrm{p}}, V_{\mathrm{m}})$. -/
structure SympFlowLayer.IsC2 (layer : SympFlowLayer V) : Prop where
  /-- Joint $C^2$ regularity of $V_{\mathrm{p}}$. -/
  contDiff_Vp : ContDiff ℝ 2 (Function.uncurry layer.Vp)
  /-- Joint $C^2$ regularity of $V_{\mathrm{m}}$. -/
  contDiff_Vm : ContDiff ℝ 2 (Function.uncurry layer.Vm)

/-- Flow map $\phi_t^i = \phi_{\mathrm{m}, t}^i \circ \phi_{\mathrm{p}, t}^i$ of a single
alternated SympFlow layer pair. -/
def layerFlow (layer : SympFlowLayer V) : ℝ → V × V ≃ V × V :=
  compFlow (momFlowEquiv layer.Vm) (posFlowEquiv layer.Vp)

@[simp, grind =]
theorem layerFlow_apply (layer : SympFlowLayer V) (t : ℝ) (x : V × V) :
    layerFlow layer t x = momFlowEquiv layer.Vm t (posFlowEquiv layer.Vp t x) :=
  Dynamics.Hamiltonian.compFlow_apply _ _ t x

@[simp, grind =]
theorem layerFlow_symm_apply (layer : SympFlowLayer V) (t : ℝ) (x : V × V) :
    (layerFlow layer t).symm x =
      (posFlowEquiv layer.Vp t).symm ((momFlowEquiv layer.Vm t).symm x) :=
  Dynamics.Hamiltonian.compFlow_symm_apply _ _ t x

/-- Explicit Hamiltonian $H_t^i(q, p)$ of a single alternated SympFlow layer pair. -/
def layerHamiltonian (layer : SympFlowLayer V) (t : ℝ) (x : V × V) : ℝ :=
  _root_.deriv (fun s ↦ layer.Vm s x.2) t +
    _root_.deriv (fun s ↦ layer.Vp s (x.1 - (∇ (layer.Vm t) x.2 - ∇ (layer.Vm 0) x.2))) t

@[simp, grind =]
theorem layerHamiltonian_apply (layer : SympFlowLayer V) (t : ℝ) (x : V × V) :
    layerHamiltonian layer t x =
      _root_.deriv (fun s ↦ layer.Vm s x.2) t +
        _root_.deriv
          (fun s ↦ layer.Vp s (x.1 - (∇ (layer.Vm t) x.2 - ∇ (layer.Vm 0) x.2))) t := by rfl

/-- Backward recursion pair $(\phi_{H_t^{L:(L-k)}, t}, H_t^{L:(L-k)})$ aggregating layers backward
from layer $L$ by $k$ steps down to layer $i = L - k$. -/
def sympFlowSuffixAux (layers : ℕ → SympFlowLayer V) (L : ℕ) :
    ℕ → (ℝ → V × V ≃ V × V) × (ℝ → V × V → ℝ)
  | 0 => (layerFlow (layers L), layerHamiltonian (layers L))
  | k + 1 =>
    let prev := sympFlowSuffixAux layers L k
    let i := L - (k + 1)
    (compFlow prev.1 (layerFlow (layers i)),
     composedHamiltonian prev.2 (layerHamiltonian (layers i)) prev.1)

/-- Suffix flow $\phi_{H_t^{L:i}, t}$ aggregating layers $L$ down to $i$. -/
def sympFlowSuffixFlow (layers : ℕ → SympFlowLayer V) (L i : ℕ) : ℝ → V × V ≃ V × V :=
  (sympFlowSuffixAux layers L (L - i)).1

/-- Iteratively aggregated suffix Hamiltonian $H_t^{L:i}$ from layer $L$ down to layer $i$. -/
def sympFlowSuffixHamiltonian (layers : ℕ → SympFlowLayer V) (L i : ℕ) : ℝ → V × V → ℝ :=
  (sympFlowSuffixAux layers L (L - i)).2

@[simp]
theorem sympFlowSuffixFlow_self (layers : ℕ → SympFlowLayer V) (L : ℕ) :
    sympFlowSuffixFlow layers L L = layerFlow (layers L) := by
  simp [sympFlowSuffixFlow, sympFlowSuffixAux]

@[simp]
theorem sympFlowSuffixHamiltonian_self (layers : ℕ → SympFlowLayer V) (L : ℕ) :
    sympFlowSuffixHamiltonian layers L L = layerHamiltonian (layers L) := by
  simp [sympFlowSuffixHamiltonian, sympFlowSuffixAux]

theorem sympFlowSuffixFlow_of_lt (layers : ℕ → SympFlowLayer V) {i L : ℕ} (hi : i < L) :
    sympFlowSuffixFlow layers L i =
      compFlow (sympFlowSuffixFlow layers L (i + 1)) (layerFlow (layers i)) := by
  have hsub : L - i = (L - (i + 1)) + 1 := by omega
  have hi' : L - ((L - (i + 1)) + 1) = i := by omega
  simp only [sympFlowSuffixFlow, hsub, sympFlowSuffixAux, hi']

theorem sympFlowSuffixFlow_symm_of_lt (layers : ℕ → SympFlowLayer V) {i L : ℕ} (hi : i < L)
    (t : ℝ) (x : V × V) :
    (sympFlowSuffixFlow layers L i t).symm x =
      (layerFlow (layers i) t).symm ((sympFlowSuffixFlow layers L (i + 1) t).symm x) := by
  rw [sympFlowSuffixFlow_of_lt layers hi, Dynamics.Hamiltonian.compFlow_symm_apply]

theorem sympFlowSuffixHamiltonian_of_lt (layers : ℕ → SympFlowLayer V) {i L : ℕ} (hi : i < L)
    (t : ℝ) (x : V × V) :
    sympFlowSuffixHamiltonian layers L i t x =
      sympFlowSuffixHamiltonian layers L (i + 1) t x +
        layerHamiltonian (layers i) t ((sympFlowSuffixFlow layers L (i + 1) t).symm x) := by
  have hsub : L - i = (L - (i + 1)) + 1 := by omega
  have hi' : L - ((L - (i + 1)) + 1) = i := by omega
  simp only [sympFlowSuffixHamiltonian, sympFlowSuffixFlow, hsub, sympFlowSuffixAux, hi',
    Dynamics.Hamiltonian.composedHamiltonian_apply]

/-- Overall $L$-layer SympFlow architecture $\bar{\psi}_t = \phi_{H_t^{L:1}, t}$ for $L \ge 1$,
with the empty $0$-layer network given by the identity flow. -/
def sympFlowNetworkFlow (layers : ℕ → SympFlowLayer V) (L : ℕ) : ℝ → V × V ≃ V × V :=
  if L = 0 then fun _ ↦ Equiv.refl (V × V) else sympFlowSuffixFlow layers L 1

@[simp]
theorem sympFlowNetworkFlow_zero_layers (layers : ℕ → SympFlowLayer V) :
    sympFlowNetworkFlow layers 0 = fun _ ↦ Equiv.refl (V × V) := by
  simp [sympFlowNetworkFlow]

theorem sympFlowNetworkFlow_eq_suffix (layers : ℕ → SympFlowLayer V) {L : ℕ} (hL : 1 ≤ L) :
    sympFlowNetworkFlow layers L = sympFlowSuffixFlow layers L 1 := by
  have hne : L ≠ 0 := by omega
  simp [sympFlowNetworkFlow, hne]

/-- Generating Hamiltonian operator $\mathcal{H}(\bar{\psi}) = H^{L:1}$ of the $L$-layer
SympFlow architecture for $L \ge 1$, with the empty $0$-layer Hamiltonian equal to $0$. -/
def sympFlowNetworkHamiltonian (layers : ℕ → SympFlowLayer V) (L : ℕ) : ℝ → V × V → ℝ :=
  if L = 0 then fun _ _ ↦ 0 else sympFlowSuffixHamiltonian layers L 1

@[simp]
theorem sympFlowNetworkHamiltonian_zero_layers (layers : ℕ → SympFlowLayer V) :
    sympFlowNetworkHamiltonian layers 0 = fun _ _ ↦ 0 := by
  simp [sympFlowNetworkHamiltonian]

theorem sympFlowNetworkHamiltonian_eq_suffix (layers : ℕ → SympFlowLayer V) {L : ℕ} (hL : 1 ≤ L) :
    sympFlowNetworkHamiltonian layers L = sympFlowSuffixHamiltonian layers L 1 := by
  have hne : L ≠ 0 := by omega
  simp [sympFlowNetworkHamiltonian, hne]

@[simp]
theorem sympFlowNetworkFlow_one (layers : ℕ → SympFlowLayer V) :
    sympFlowNetworkFlow layers 1 = layerFlow (layers 1) := by
  rw [sympFlowNetworkFlow_eq_suffix layers le_rfl, sympFlowSuffixFlow_self]

@[simp]
theorem sympFlowNetworkHamiltonian_one (layers : ℕ → SympFlowLayer V) :
    sympFlowNetworkHamiltonian layers 1 = layerHamiltonian (layers 1) := by
  rw [sympFlowNetworkHamiltonian_eq_suffix layers le_rfl, sympFlowSuffixHamiltonian_self]

end SympFlowArchitecture

section HamiltonianMatchingLoss

variable {V : Type*}

/-- Hamiltonian matching loss $\mathcal{L}_2(\bar{\psi})$ across $M$ collocation points. -/
def hamiltonianMatchingLoss (Hnet : ℝ → V × V → ℝ) (H : V × V → ℝ) {M : ℕ}
    (t : Fin M → ℝ) (x : Fin M → V × V) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, (Hnet (t i) (x i) - H (x i)) ^ 2

lemma hamiltonianMatchingLoss_def (Hnet : ℝ → V × V → ℝ) (H : V × V → ℝ) {M : ℕ}
    (t : Fin M → ℝ) (x : Fin M → V × V) :
    hamiltonianMatchingLoss Hnet H t x =
      (M : ℝ)⁻¹ * ∑ i : Fin M, (Hnet (t i) (x i) - H (x i)) ^ 2 := by rfl

end HamiltonianMatchingLoss

section Losses

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Physics-informed loss $\mathcal{L}_1(\bar{\psi})$ across $N$ collocation points. -/
def physicsInformedLoss (ψ : ℝ → V × V → V × V) (H : V × V → ℝ) {N : ℕ}
    (t : Fin N → ℝ) (x₀ : Fin N → V × V) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    phaseSqNorm (_root_.deriv (fun s ↦ ψ s (x₀ i)) (t i) -
      hamiltonianGradField H (ψ (t i) (x₀ i)))

lemma physicsInformedLoss_def (ψ : ℝ → V × V → V × V) (H : V × V → ℝ) {N : ℕ}
    (t : Fin N → ℝ) (x₀ : Fin N → V × V) :
    physicsInformedLoss ψ H t x₀ =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        phaseSqNorm (_root_.deriv (fun s ↦ ψ s (x₀ i)) (t i) -
          hamiltonianGradField H (ψ (t i) (x₀ i))) := by rfl

/-- Hamiltonian matching loss $\mathcal{L}_2(\bar{\psi})$ for an $L$-layer SympFlow network. -/
def sympFlowHamiltonianMatchingLoss (layers : ℕ → SympFlowLayer V) (L : ℕ) (H : V × V → ℝ)
    {M : ℕ} (t : Fin M → ℝ) (x : Fin M → V × V) : ℝ :=
  hamiltonianMatchingLoss (sympFlowNetworkHamiltonian layers L) H t x

lemma sympFlowHamiltonianMatchingLoss_def (layers : ℕ → SympFlowLayer V) (L : ℕ)
    (H : V × V → ℝ) {M : ℕ} (t : Fin M → ℝ) (x : Fin M → V × V) :
    sympFlowHamiltonianMatchingLoss layers L H t x =
      hamiltonianMatchingLoss (sympFlowNetworkHamiltonian layers L) H t x := by rfl

/-- Total SympFlow training objective $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$. -/
def totalSympFlowLoss (layers : ℕ → SympFlowLayer V) (L : ℕ) (H : V × V → ℝ)
    {N M : ℕ} (t₁ : Fin N → ℝ) (x₀ : Fin N → V × V)
    (t₂ : Fin M → ℝ) (x : Fin M → V × V) : ℝ :=
  physicsInformedLoss (fun s y ↦ sympFlowNetworkFlow layers L s y) H t₁ x₀ +
    sympFlowHamiltonianMatchingLoss layers L H t₂ x

lemma totalSympFlowLoss_def (layers : ℕ → SympFlowLayer V) (L : ℕ) (H : V × V → ℝ)
    {N M : ℕ} (t₁ : Fin N → ℝ) (x₀ : Fin N → V × V)
    (t₂ : Fin M → ℝ) (x : Fin M → V × V) :
    totalSympFlowLoss layers L H t₁ x₀ t₂ x =
      physicsInformedLoss (fun s y ↦ sympFlowNetworkFlow layers L s y) H t₁ x₀ +
        sympFlowHamiltonianMatchingLoss layers L H t₂ x := by rfl

end Losses

section LongTimeExtension

variable {V : Type*}

/-- Long-time extension $\psi_t(x_0)$. -/
def longTimeExtension (ψ : ℝ → V × V → V × V) (Δt : ℝ) (t : ℝ) (x₀ : V × V) : V × V :=
  ψ (t - Δt * (Nat.floor (t / Δt) : ℝ)) ((ψ Δt)^[Nat.floor (t / Δt)] x₀)

lemma longTimeExtension_def (ψ : ℝ → V × V → V × V) (Δt : ℝ) (t : ℝ) (x₀ : V × V) :
    longTimeExtension ψ Δt t x₀ =
      ψ (t - Δt * (Nat.floor (t / Δt) : ℝ)) ((ψ Δt)^[Nat.floor (t / Δt)] x₀) := by rfl

/-- Long-time extension $\psi_t$ bundled as an equivalence. -/
def longTimeExtensionEquiv (ψ : ℝ → V × V ≃ V × V) (Δt t : ℝ) : V × V ≃ V × V where
  toFun := longTimeExtension (fun s ↦ (ψ s : V × V → V × V)) Δt t
  invFun x := ((ψ Δt).symm)^[Nat.floor (t / Δt)]
    ((ψ (t - Δt * (Nat.floor (t / Δt) : ℝ))).symm x)
  left_inv x := by
    dsimp only [longTimeExtension]
    rw [Equiv.symm_apply_apply]
    exact (ψ Δt).left_inv.iterate (Nat.floor (t / Δt)) x
  right_inv x := by
    dsimp only [longTimeExtension]
    have h : ((ψ Δt)^[Nat.floor (t / Δt)]
        (((ψ Δt).symm)^[Nat.floor (t / Δt)]
          ((ψ (t - Δt * (Nat.floor (t / Δt) : ℝ))).symm x))) =
        (ψ (t - Δt * (Nat.floor (t / Δt) : ℝ))).symm x :=
      (ψ Δt).right_inv.iterate (Nat.floor (t / Δt)) _
    rw [h, Equiv.apply_symm_apply]

@[simp, grind =]
theorem longTimeExtensionEquiv_apply (ψ : ℝ → V × V ≃ V × V) (Δt t : ℝ) (x₀ : V × V) :
    longTimeExtensionEquiv ψ Δt t x₀ = longTimeExtension (fun s x ↦ ψ s x) Δt t x₀ := by rfl

@[simp, grind =]
theorem longTimeExtensionEquiv_symm_apply (ψ : ℝ → V × V ≃ V × V) (Δt t : ℝ) (x : V × V) :
    (longTimeExtensionEquiv ψ Δt t).symm x =
      ((ψ Δt).symm)^[Nat.floor (t / Δt)]
        ((ψ (t - Δt * (Nat.floor (t / Δt) : ℝ))).symm x) := by rfl

end LongTimeExtension

end

end Papers.arxiv_2410_18262
