module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Donati, Etienne Corman, Maks
   Ovsjanikov, "Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape
   Matching", arXiv:2204.13453 (v1), https://arxiv.org/abs/2204.13453. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13453.SymmetryAmbiguity
public import Papers.arxiv_2204_13453.TorusEigenbasis

/-!
# Concrete Spectral Symmetry and WKS Witnesses on the Flat 2-Torus

This module instantiates the correspondence, feature-assignment, generic-neural-network, and Wave
Kernel Signature (WKS) invariance theorems on the compact boundaryless flat Riemannian 2-torus
`UnitAddTorus (Fin 2)` using `torusSwap`, `torusGroundEigenbasis`, and `torusFiveEigenbasis` for
Donati, Corman, and Ovsjanikov (*Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues
in Shape Matching*, `arXiv:2204.13453v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.witness_symmetry_ambiguity_correspondence_torus`,
  `Papers.arxiv_2204_13453.witness_symmetry_ambiguity_features_torus`,
  `Papers.arxiv_2204_13453.witness_generic_network_two_global_optima_torus`,
  `Papers.arxiv_2204_13453.witness_identity_network_two_global_optima_torus`: concrete
  non-vacuity witnesses on two copies of `UnitAddTorus (Fin 2)` at the point correspondence, smooth
  feature assignment, and generic neural network parameter levels.
* `Papers.arxiv_2204_13453.wksDescriptor_torusGroundEigenbasis_eq_zero`,
  `Papers.arxiv_2204_13453.wksDescriptor_torusFiveEigenbasis_zero_pos`,
  `Papers.arxiv_2204_13453.witness_wksDescriptor_invariance_torus`: strict positivity
  `0 < wksDescriptor torusFiveEigenbasis σ t 0` for `0 < σ` together with exact invariance under
  `torusSwap`.

## Source correspondence

* `2backg.tex` (Section 3.1, Theorem `\ref{thm:main}`) and
  `7sup_theorems.tex` (Appendix A): concrete Riemannian manifold
  realization of all hypotheses of Theorem `\ref{thm:main}` on `UnitAddTorus (Fin 2)`.
* `8sup_ablation.tex` (Appendix B.1, WKS descriptors): concrete
  realization of `wksDescriptor` strict positivity and reflection invariance on
  `UnitAddTorus (Fin 2)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13453

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold UnitAddTorus
open scoped ContDiff FlatTorus InnerProductSpace Laplacian Manifold Matrix Real Topology

/-! ### Intended-Domain Symmetry Ambiguity and WKS Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness of point-correspondence symmetry ambiguity on two copies of
the flat 2-torus `UnitAddTorus (Fin 2)` with `torusSwap`. -/
theorem witness_symmetry_ambiguity_correspondence_torus :
    ∃ φ' : ∀ _ _ : Fin 2, TauCeti.RiemannianIsometry torusModel torusModel torusSpace torusSpace,
      (fun i j ↦ (φ' i j : torusSpace → torusSpace)) ≠
        (fun _ _ ↦
          (TauCeti.RiemannianIsometry.refl torusModel torusSpace : torusSpace → torusSpace)) ∧
      geodesicDistortionLoss (fun _ : Fin 2 ↦ torusModel) (fun _ : Fin 2 ↦ torusSpace)
        (fun _ _ ↦
          (TauCeti.RiemannianIsometry.refl torusModel torusSpace : torusSpace → torusSpace)) =
        0 ∧
      geodesicDistortionLoss (fun _ : Fin 2 ↦ torusModel) (fun _ : Fin 2 ↦ torusSpace)
        (fun i j ↦ (φ' i j : torusSpace → torusSpace)) = 0 ∧
      ∀ i j x,
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))).IsOrientationReversingAt
          (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) (φ' i j) x :=
  theorem_symmetry_ambiguity_correspondence
    (I := fun _ : Fin 2 ↦ torusModel) (M := fun _ : Fin 2 ↦ torusSpace)
    (fun _ ↦ TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)))
    (fun _ ↦ torusSwap) (fun _ ↦ isOrientationReversingSymmetry_torusSwap)
    (fun _ _ ↦ TauCeti.RiemannianIsometry.refl torusModel torusSpace)
    (fun _ _ x ↦ by
      have hrefl : (TauCeti.RiemannianIsometry.refl torusModel torusSpace :
          torusSpace → torusSpace) = id :=
        funext fun z ↦ RiemannianIsometry.refl_apply torusModel torusSpace z
      rw [hrefl]
      exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) x)

/-- Concrete intended-domain witness of feature-level symmetry ambiguity on two copies of the flat
2-torus `UnitAddTorus (Fin 2)` using `torusFiveEigenbasis` (`k = 5, d = 5`). -/
theorem witness_symmetry_ambiguity_features_torus :
    ∃ F₁ F₂ : ∀ _ : Fin 2, Fin 5 → C^∞⟮torusModel, torusSpace; ℝ⟯,
      F₁ ≠ F₂ ∧
      surfmnetLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) F₁ = 0 ∧
      surfmnetLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) F₂ = 0 ∧
      cyclicFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) F₁ = 0 ∧
      cyclicFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) F₂ = 0 ∧
      weaklySupervisedFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) F₁ = 0 ∧
      weaklySupervisedFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) F₂ = 0 ∧
      heatKernelFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) ![1] F₁ = 0 ∧
      heatKernelFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) ![1] F₂ = 0 :=
  theorem_symmetry_ambiguity_features
    (I := fun _ : Fin 2 ↦ torusModel) (M := fun _ : Fin 2 ↦ torusSpace)
    (fun _ ↦ TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)))
    (fun _ ↦ torusSwap) (fun _ ↦ isOrientationReversingSymmetry_torusSwap)
    (fun _ _ ↦ TauCeti.RiemannianIsometry.refl torusModel torusSpace) rfl
    (fun _ ↦ torusFiveEigenbasis) (fun _ _ ↦ ⟨rfl, fun _ ↦ by simp⟩) ![1]
    le_rfl (by omega)

/-- Concrete intended-domain witness of generic-neural-network global-optimum symmetry ambiguity
on two copies of `UnitAddTorus (Fin 2)` with `torusFiveEigenbasis` (`k = 5, d = 5`). -/
theorem witness_generic_network_two_global_optima_torus {Θ : Type*}
    (net : Θ → ∀ _ : Fin 2, Fin 5 → C^∞⟮torusModel, torusSpace; ℝ⟯)
    (hnet : Function.Surjective net) :
    ∃ θ₁ θ₂ : Θ,
      θ₁ ≠ θ₂ ∧ net θ₁ ≠ net θ₂ ∧
      IsMinOn (fun θ ↦ surfmnetLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) (net θ)) Set.univ θ₁ ∧
      IsMinOn (fun θ ↦ surfmnetLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) (net θ)) Set.univ θ₂ ∧
      IsMinOn (fun θ ↦ cyclicFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) (net θ)) Set.univ θ₁ ∧
      IsMinOn (fun θ ↦ cyclicFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) (net θ)) Set.univ θ₂ ∧
      IsMinOn
        (fun θ ↦ weaklySupervisedFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) (net θ))
        Set.univ θ₁ ∧
      IsMinOn
        (fun θ ↦ weaklySupervisedFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) (net θ))
        Set.univ θ₂ ∧
      IsMinOn
        (fun θ ↦ heatKernelFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) ![1] (net θ))
        Set.univ θ₁ ∧
      IsMinOn
        (fun θ ↦ heatKernelFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) ![1] (net θ))
        Set.univ θ₂ :=
  theorem_generic_network_two_global_optima
    (I := fun _ : Fin 2 ↦ torusModel) (M := fun _ : Fin 2 ↦ torusSpace)
    (fun _ ↦ TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)))
    (fun _ ↦ torusSwap) (fun _ ↦ isOrientationReversingSymmetry_torusSwap)
    (fun _ _ ↦ TauCeti.RiemannianIsometry.refl torusModel torusSpace) rfl
    (fun _ ↦ torusFiveEigenbasis) (fun _ _ ↦ ⟨rfl, fun _ ↦ by simp⟩) ![1]
    le_rfl (by omega) net hnet

/-- Unconditional closed witness instantiating `witness_generic_network_two_global_optima_torus`
with the identity universal parameterization `net = id`. -/
theorem witness_identity_network_two_global_optima_torus :
    ∃ θ₁ θ₂ : ∀ _ : Fin 2, Fin 5 → C^∞⟮torusModel, torusSpace; ℝ⟯,
      θ₁ ≠ θ₂ ∧
      IsMinOn (surfmnetLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis)) Set.univ θ₁ ∧
      IsMinOn (surfmnetLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis)) Set.univ θ₂ ∧
      IsMinOn (cyclicFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis)) Set.univ θ₁ ∧
      IsMinOn (cyclicFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis)) Set.univ θ₂ ∧
      IsMinOn (weaklySupervisedFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis)) Set.univ θ₁ ∧
      IsMinOn (weaklySupervisedFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis)) Set.univ θ₂ ∧
      IsMinOn (heatKernelFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) ![1]) Set.univ θ₁ ∧
      IsMinOn (heatKernelFMLoss (fun _ : Fin 2 ↦ torusFiveEigenbasis) ![1]) Set.univ θ₂ := by
  obtain ⟨θ₁, θ₂, hne, -, hs₁, hs₂, hc₁, hc₂, hw₁, hw₂, hh₁, hh₂⟩ :=
    witness_generic_network_two_global_optima_torus id Function.surjective_id
  exact ⟨θ₁, θ₂, hne, hs₁, hs₂, hc₁, hc₂, hw₁, hw₂, hh₁, hh₂⟩

/-- On the pure `λ₀ = 0` ground-state basis `torusGroundEigenbasis`, `wksDescriptor` vanishes
identically because only strictly positive Laplace–Beltrami eigenvalues contribute. -/
theorem wksDescriptor_torusGroundEigenbasis_eq_zero (σ t : ℝ) (x : torusSpace) :
    wksDescriptor torusGroundEigenbasis σ t x = 0 := by
  rw [wksDescriptor_def]
  split_ifs <;> simp

/-- Strict positivity of `wksDescriptor torusFiveEigenbasis σ t 0` for every positive band width
`0 < σ` and energy scale `t : ℝ`, witnessing that the `0 < λ_a` guard preserves active positive
eigenmodes (`λ₁ = 4π² > 0`, `φ₁(0) = √2 ≠ 0`). -/
theorem wksDescriptor_torusFiveEigenbasis_zero_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    0 < wksDescriptor torusFiveEigenbasis σ t 0 := by
  refine wksDescriptor_pos_of_exists_pos_eigval torusFiveEigenbasis hσ t 0 ⟨1, ?_, ?_⟩
  · simp only [Fin.isValue, torusFiveEigenbasis_eigval, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    positivity
  · rw [torusFiveEigenbasis_eigfun_one_zero]
    positivity

/-- Concrete intended-domain witness of Wave Kernel Signature strict positivity and reflection
invariance under `torusSwap` on `UnitAddTorus (Fin 2)` for `0 < σ`. -/
theorem witness_wksDescriptor_invariance_torus {σ : ℝ} (hσ : 0 < σ) (t : ℝ) (x : torusSpace) :
    0 < wksDescriptor torusFiveEigenbasis σ t 0 ∧
      0 ≤ wksDescriptor torusFiveEigenbasis σ t x ∧
      wksDescriptor torusFiveEigenbasis σ t (torusSwap x) =
        wksDescriptor torusFiveEigenbasis σ t x :=
  ⟨wksDescriptor_torusFiveEigenbasis_zero_pos hσ t,
   wksDescriptor_nonneg torusFiveEigenbasis hσ t x,
   wksDescriptor_comp_isometry torusFiveEigenbasis torusSwap hσ t x⟩

end Papers.arxiv_2204_13453

end

end
