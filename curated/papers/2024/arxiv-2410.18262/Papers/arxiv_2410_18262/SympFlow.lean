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

public import Papers.arxiv_2410_18262.PotentialFlows

/-!
# The SympFlow Architecture and Its Underlying Time-Dependent Hamiltonian

Formalization of Section 2.2 of Canizares,
Murari, Schönlieb, Sherry, and Shumaylov, *Hamiltonian Matching for Symplectic Neural Integrators*
(`arXiv:2410.18262v1`), proved under standard Lean axioms on top of
`Papers.arxiv_2410_18262.PotentialFlows`.

## Mathematical overview

1. **Single alternated SympFlow layer**:
   Grouping each alternated layer pair $\phi_t^i = \phi_{\mathrm{m}, t}^i \circ \phi_{\mathrm{p},
   t}^i$
   yields the explicit time-dependent layer Hamiltonian
   $$H_t^i(q, p) = \dot{V}_{\mathrm{m}}^i(t, p) +
     \dot{V}_{\mathrm{p}}^i\left(t, \, q - (\nabla_p V_{\mathrm{m}}^i(t, p) -
     \nabla_p V_{\mathrm{m}}^i(0, p))\right),$$
   which agrees with the composed Hamiltonian of the momentum and position potential flows and
   generates $\phi_t^i$ as an exact time-dependent Hamiltonian flow.

2. **$L$-layer SympFlow backward error analysis and Liouville volume preservation**:
   Backward aggregation from layer $L$ down to layer $1$ ($1 \le L$),
   $$H_t^{L:i}(x) = H_t^{L:(i+1)}(x) + H_t^i\left(\phi_{H_t^{L:(i+1)}, t}^{-1}(x)\right),
     \qquad H_t^{L:L} = H_t^L,$$
   produces the exact generating Hamiltonian $\mathcal{H}(\bar{\psi})_t = H_t^{L:1}$ of the
   $L$-layer SympFlow architecture
   $\bar{\psi}_t = \phi_{\mathrm{m}, t}^L \circ \phi_{\mathrm{p}, t}^L \circ \dots \circ
   \phi_{\mathrm{m}, t}^1 \circ \phi_{\mathrm{p}, t}^1$, establishing exact Hamiltonian flow
   generation, initial identity $\bar{\psi}_0 = \mathrm{id}$, and Liouville phase-space volume
   preservation (`measurePreserving_sympFlowNetworkFlow`).

## Main declarations

- `layerHamiltonian_eq_composedHamiltonian`, `differentiable_layerHamiltonian`,
  `isExactHamiltonianFlow_layerFlow`: single-layer SympFlow Hamiltonian identity, differentiability,
  and exact Hamiltonian flow theorem.
- `sympFlowNetworkFlow_two`, `sympFlowNetworkFlow_succ`, `sympFlowNetworkFlow_zero`: explicit
  two-layer expansion, inductive layer-addition decomposition, and initial-time identity.
- `isExactHamiltonianFlow_sympFlowSuffix`, `differentiable_sympFlowSuffixHamiltonian`,
  `isExactHamiltonianFlow_sympFlowNetwork`, `measurePreserving_sympFlowNetworkFlow`: backward
  suffix and $L$-layer SympFlow exact Hamiltonian flow theorems and Liouville volume preservation.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_18262

open ContinuousLinearMap InnerProductSpace MeasureTheory PaperLib TauCeti
open scoped InnerProductSpace Gradient ContDiff

noncomputable section

section SympFlowArchitecture

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma layerFlow_eq_compFlow (layer : SympFlowLayer V) :
    layerFlow layer = compFlow (momFlowEquiv layer.Vm) (posFlowEquiv layer.Vp) := by
  funext t
  exact Equiv.ext fun x ↦ by
    simp [layerFlow_apply, Dynamics.Hamiltonian.compFlow_apply]

/-- The explicit layer Hamiltonian $H_t^i(q, p)$ equals the composed Hamiltonian
$H_{\mathrm{m}, t}^i(x) + H_{\mathrm{p}, t}^i((\phi_{\mathrm{m}, t}^i)^{-1}(x))$. -/
theorem layerHamiltonian_eq_composedHamiltonian (layer : SympFlowLayer V) :
    layerHamiltonian layer =
      composedHamiltonian (momHamiltonian layer.Vm) (posHamiltonian layer.Vp)
        (momFlowEquiv layer.Vm) := by
  funext t x
  simp only [layerHamiltonian_apply, Dynamics.Hamiltonian.composedHamiltonian_apply,
    momHamiltonian_apply, posHamiltonian_apply, momFlowEquiv_symm_apply]

/-- For a $C^2$ SympFlow layer pair, the layer Hamiltonian $H_t^i$ is spatially differentiable at
every time $t$. -/
theorem differentiable_layerHamiltonian {layer : SympFlowLayer V} (h : layer.IsC2) (t : ℝ) :
    Differentiable ℝ (layerHamiltonian layer t) := by
  rw [layerHamiltonian_eq_composedHamiltonian]
  exact differentiable_composedHamiltonian
    (differentiable_momHamiltonian h.contDiff_Vm t)
    (differentiable_posHamiltonian h.contDiff_Vp t)
    (isExactHamiltonianFlow_momFlowEquiv h.contDiff_Vm)

/-- For any $C^2$ SympFlow layer pair $(V_{\mathrm{p}}^i, V_{\mathrm{m}}^i)$, the alternated
layer flow $\phi_{\mathrm{m}, t}^i \circ \phi_{\mathrm{p}, t}^i$ is the exact time-dependent
Hamiltonian flow of $H_t^i$. -/
theorem isExactHamiltonianFlow_layerFlow {layer : SympFlowLayer V} (h : layer.IsC2) :
    IsExactHamiltonianFlow (layerHamiltonian layer) (layerFlow layer) := by
  rw [layerHamiltonian_eq_composedHamiltonian, layerFlow_eq_compFlow]
  exact isExactHamiltonianFlow_compFlow
    (differentiable_posHamiltonian h.contDiff_Vp)
    (differentiable_momHamiltonian h.contDiff_Vm)
    (isExactHamiltonianFlow_posFlowEquiv h.contDiff_Vp)
    (isExactHamiltonianFlow_momFlowEquiv h.contDiff_Vm)

/-- Explicit expansion for a two-layer SympFlow network:
$\bar{\psi}_t = \phi_{\mathrm{m}, t}^2 \circ \phi_{\mathrm{p}, t}^2 \circ
\phi_{\mathrm{m}, t}^1 \circ \phi_{\mathrm{p}, t}^1$. -/
theorem sympFlowNetworkFlow_two (layers : ℕ → SympFlowLayer V) (t : ℝ) (x : V × V) :
    sympFlowNetworkFlow layers 2 t x =
      momFlow (layers 2).Vm t
        (posFlow (layers 2).Vp t
          (momFlow (layers 1).Vm t (posFlow (layers 1).Vp t x))) := by
  rw [sympFlowNetworkFlow_eq_suffix layers (by decide : 1 ≤ 2),
    sympFlowSuffixFlow_of_lt layers (by omega : 1 < 2),
    sympFlowSuffixFlow_self, Dynamics.Hamiltonian.compFlow_apply]
  simp [layerFlow_apply, posFlowEquiv_apply, momFlowEquiv_apply, posFlow_apply, momFlow_apply]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma compFlow_assoc (φ₃ φ₂ φ₁ : ℝ → V × V ≃ V × V) :
    compFlow (compFlow φ₃ φ₂) φ₁ = compFlow φ₃ (compFlow φ₂ φ₁) := by
  funext t
  exact Equiv.ext fun x ↦ by
    simp [Dynamics.Hamiltonian.compFlow_apply]

private lemma sympFlowSuffixFlow_succ_sub (layers : ℕ → SympFlowLayer V) (L : ℕ) :
    ∀ k ≤ L, sympFlowSuffixFlow layers (L + 1) (L - k) =
      compFlow (layerFlow (layers (L + 1))) (sympFlowSuffixFlow layers L (L - k)) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    rw [sympFlowSuffixFlow_of_lt layers (Nat.lt_succ_self L),
      sympFlowSuffixFlow_self, sympFlowSuffixFlow_self]
  | succ m ih =>
    have hltL : L - (m + 1) < L := by omega
    have hltS : L - (m + 1) < L + 1 := by omega
    have hsucc : L - (m + 1) + 1 = L - m := by omega
    rw [sympFlowSuffixFlow_of_lt layers hltS, hsucc, ih (Nat.le_of_succ_le hk),
      compFlow_assoc, ← hsucc, ← sympFlowSuffixFlow_of_lt layers hltL]

/-- Adding a layer on top of an $L$-layer SympFlow network ($1 \le L$) composes the new layer
flow on the left of the $L$-layer network flow. -/
theorem sympFlowNetworkFlow_succ {layers : ℕ → SympFlowLayer V} {L : ℕ} (hL : 1 ≤ L) :
    sympFlowNetworkFlow layers (L + 1) =
      compFlow (layerFlow (layers (L + 1))) (sympFlowNetworkFlow layers L) := by
  have h := sympFlowSuffixFlow_succ_sub layers L (L - 1) (Nat.sub_le L 1)
  have h1 : L - (L - 1) = 1 := by omega
  rw [h1] at h
  rw [sympFlowNetworkFlow_eq_suffix layers (by omega : 1 ≤ L + 1),
    sympFlowNetworkFlow_eq_suffix layers hL]
  exact h

private lemma sympFlowSuffixHamiltonian_eq_composed_of_lt (layers : ℕ → SympFlowLayer V)
    {i L : ℕ} (hi : i < L) :
    sympFlowSuffixHamiltonian layers L i =
      composedHamiltonian (sympFlowSuffixHamiltonian layers L (i + 1))
        (layerHamiltonian (layers i)) (sympFlowSuffixFlow layers L (i + 1)) := by
  funext t x
  exact (sympFlowSuffixHamiltonian_of_lt layers hi t x).trans
    (Dynamics.Hamiltonian.composedHamiltonian_apply _ _ _ t x).symm

private lemma isExactHamiltonianFlow_sympFlowSuffixAux {layers : ℕ → SympFlowLayer V} {L : ℕ}
    (k : ℕ) (hk : k ≤ L) (hlayers : ∀ j, L - k ≤ j → j ≤ L → (layers j).IsC2) :
    IsExactHamiltonianFlow (sympFlowSuffixHamiltonian layers L (L - k))
        (sympFlowSuffixFlow layers L (L - k)) ∧
      ∀ t, Differentiable ℝ (sympFlowSuffixHamiltonian layers L (L - k) t) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, sympFlowSuffixHamiltonian_self, sympFlowSuffixFlow_self]
    have hL : (layers L).IsC2 := hlayers L (by omega) le_rfl
    exact ⟨isExactHamiltonianFlow_layerFlow hL, differentiable_layerHamiltonian hL⟩
  | succ m ih =>
    have hm : m ≤ L := Nat.le_of_succ_le hk
    obtain ⟨hflow_m, hdiff_m⟩ := ih hm (fun j hj₁ hj₂ ↦ hlayers j (by omega) hj₂)
    have hlt : L - (m + 1) < L := by omega
    have hsucc : L - (m + 1) + 1 = L - m := by omega
    have hlayer_i : (layers (L - (m + 1))).IsC2 :=
      hlayers (L - (m + 1)) le_rfl (Nat.sub_le L (m + 1))
    rw [sympFlowSuffixFlow_of_lt layers hlt,
      sympFlowSuffixHamiltonian_eq_composed_of_lt layers hlt, hsucc]
    refine ⟨isExactHamiltonianFlow_compFlow
      (differentiable_layerHamiltonian hlayer_i) hdiff_m
      (isExactHamiltonianFlow_layerFlow hlayer_i) hflow_m, ?_⟩
    intro t
    exact differentiable_composedHamiltonian (hdiff_m t)
      (differentiable_layerHamiltonian hlayer_i t) hflow_m

/-- Every suffix flow $\phi_{H_t^{L:i}, t}$ ($i \le L$) of a $C^2$ SympFlow architecture is the
exact time-dependent Hamiltonian flow of $H_t^{L:i}$. -/
theorem isExactHamiltonianFlow_sympFlowSuffix {layers : ℕ → SympFlowLayer V} {L i : ℕ}
    (hi : i ≤ L) (hlayers : ∀ j, i ≤ j → j ≤ L → (layers j).IsC2) :
    IsExactHamiltonianFlow (sympFlowSuffixHamiltonian layers L i)
      (sympFlowSuffixFlow layers L i) := by
  have hi' : L - (L - i) = i := by omega
  rw [← hi']
  exact (isExactHamiltonianFlow_sympFlowSuffixAux (L - i) (Nat.sub_le L i)
    (fun j hj₁ hj₂ ↦ hlayers j (by omega) hj₂)).1

/-- Every suffix Hamiltonian $H_t^{L:i}$ ($i \le L$) of a $C^2$ SympFlow architecture is spatially
differentiable at each time $t$. -/
theorem differentiable_sympFlowSuffixHamiltonian {layers : ℕ → SympFlowLayer V} {L i : ℕ}
    (hi : i ≤ L) (hlayers : ∀ j, i ≤ j → j ≤ L → (layers j).IsC2) (t : ℝ) :
    Differentiable ℝ (sympFlowSuffixHamiltonian layers L i t) := by
  have hi' : L - (L - i) = i := by omega
  rw [← hi']
  exact (isExactHamiltonianFlow_sympFlowSuffixAux (L - i) (Nat.sub_le L i)
    (fun j hj₁ hj₂ ↦ hlayers j (by omega) hj₂)).2 t

/-- For any $L$-layer SympFlow architecture ($1 \le L$) with $C^2$ potentials
$(V_{\mathrm{p}}^j, V_{\mathrm{m}}^j)$ for $1 \le j \le L$, the network map $\bar{\psi}_t$ is the
exact time-dependent Hamiltonian flow of the iteratively assembled network Hamiltonian
$\mathcal{H}(\bar{\psi})_t = H_t^{L:1}$. -/
theorem isExactHamiltonianFlow_sympFlowNetwork {layers : ℕ → SympFlowLayer V} {L : ℕ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2) :
    IsExactHamiltonianFlow (sympFlowNetworkHamiltonian layers L)
      (sympFlowNetworkFlow layers L) := by
  rw [sympFlowNetworkHamiltonian_eq_suffix layers hL, sympFlowNetworkFlow_eq_suffix layers hL]
  exact isExactHamiltonianFlow_sympFlowSuffix hL hlayers

/-- At initial time $t = 0$, any $L$-layer $C^2$ SympFlow network ($1 \le L$) equals the identity
map on phase space $V \times V$. -/
theorem sympFlowNetworkFlow_zero {layers : ℕ → SympFlowLayer V} {L : ℕ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2) (x : V × V) :
    sympFlowNetworkFlow layers L 0 x = x :=
  (isExactHamiltonianFlow_sympFlowNetwork hL hlayers).apply_zero x

/-- Every fixed-time map $\bar{\psi}_t$ of an $L$-layer $C^2$ SympFlow network ($1 \le L$)
preserves every additive Haar measure $\mu$ on phase space $V \times V$. -/
theorem measurePreserving_sympFlowNetworkFlow {layers : ℕ → SympFlowLayer V} {L : ℕ}
    (hL : 1 ≤ L) (hlayers : ∀ j, 1 ≤ j → j ≤ L → (layers j).IsC2)
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure] (t : ℝ) :
    MeasurePreserving (sympFlowNetworkFlow layers L t) μ μ :=
  (isExactHamiltonianFlow_sympFlowNetwork hL hlayers).measurePreserving t

end SympFlowArchitecture

end

end Papers.arxiv_2410_18262
