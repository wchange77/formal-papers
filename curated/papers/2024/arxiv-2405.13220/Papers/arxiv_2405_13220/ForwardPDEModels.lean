module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Emma Hart, Julianne Chung,
   Bas Peters, Eldad Haber, "Paired Autoencoders for Likelihood-free Estimation in Inverse
   Problems", arXiv:2405.13220 (v1), https://arxiv.org/abs/2405.13220v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.RetardedLayerPotential.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2405_13220.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Forward PDE Models for Seismic Full-Waveform Inversion and Electromagnetic Inversion

This module formalizes the continuous and discretized forward PDE models from Section 5 and
Appendix 7.2 of Matthias Chung, Emma Hart, Julianne Chung, Bas Peters, and Eldad Haber, *Paired
Autoencoders for Likelihood-free Estimation in Inverse Problems* (`arXiv:2405.13220v1`), under
standard Lean axioms.

## Main declarations

- **Section 5 (`\label{wave}`, Eq. (16))**: `acousticWaveOperator`,
  `SatisfiesAcousticWaveSources`, `FwiVelocityGrid`, `FwiDataTensor`,
  `sampleWavefieldsAtReceivers`, `fwiDataToEuclidean`, `fwiForwardMap`,
  `acousticWaveOperator_const_eq_neg_tauCeti`, `satisfiesAcousticWaveSources_const_zero_iff`,
  `acousticWaveOperator_add`, `acousticWaveOperator_smul`, `travelingWaveField`, and
  `travelingWaveField_witness_nonvacuous`.
- **Appendix 7.2 (`\label{maxwell}`, Eq. (17))**: `SatisfiesMaxwellEddy`,
  `maxwell_electricField_eq`, `maxwell_time_deriv_eq_double_curl`,
  `maxwell_time_deriv_eq_const_double_curl`, `maxwellWitnessB`, `maxwellWitnessE`,
  `maxwellWitnessJ`, and `maxwellWitness_nonvacuous`.
- **Appendix 7.2 (`\label{discmax}`, Eq. (18))**: `maxwellSystemMatrix`,
  `discretizedMaxwellRhs`, `discretizedMaxwellRhs_eq_neg_curl_mass_transpose`,
  `maxwellSystemMatrix_posSemidef`, `inner_maxwellSystemMatrix_nonneg`,
  `inner_discretizedMaxwellRhs_nonpos`, `hasDerivAt_norm_sq_of_maxwellOde`,
  `norm_le_of_maxwellOde`, `backwardEulerMatrix`, `backwardEulerMatrix_posDef`,
  `backwardEulerTableau_isStageSolution_iff`, `maxwellBackwardEulerStep`,
  `existsUnique_backwardEuler_isStageSolution`, `maxwellBackwardEulerStep_energy_identity`,
  `norm_maxwellBackwardEulerStep_le`, `yeeCellCurl`, `yeeCellMassInv`, `yeeCellInitialB`, and
  `yeeCell_backwardEuler_strict_decay`.

## Source correspondence

- `\label{wave}` (Section 5, Eq. (16)): `acousticWaveOperator`, `SatisfiesAcousticWaveSources`,
  `FwiVelocityGrid`, `FwiDataTensor`, `sampleWavefieldsAtReceivers`, `fwiForwardMap`,
  `acousticWaveOperator_const_eq_neg_tauCeti`, `satisfiesAcousticWaveSources_const_zero_iff`,
  `travelingWaveField_witness_nonvacuous`.
- `\label{maxwell}` (Appendix 7.2, Eq. (17)): `SatisfiesMaxwellEddy`,
  `maxwell_electricField_eq`, `maxwell_time_deriv_eq_double_curl`, `maxwellWitness_nonvacuous`.
- `\label{discmax}` (Appendix 7.2, Eq. (18)): `maxwellSystemMatrix`, `discretizedMaxwellRhs`,
  `maxwellSystemMatrix_posSemidef`, `norm_le_of_maxwellOde`, `backwardEulerMatrix`,
  `backwardEulerTableau_isStageSolution_iff`, `maxwellBackwardEulerStep`,
  `maxwellBackwardEulerStep_energy_identity`, `norm_maxwellBackwardEulerStep_le`,
  `yeeCell_backwardEuler_strict_decay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_13220

open Filter InnerProductSpace Laplacian Matrix Metric Topology
open scoped ContDiff RealInnerProductSpace

/-! ## Section 5: Acoustic Wave Forward Model -/

section AcousticWaveModel

section OperatorAndPredicate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Multi-source acoustic wave operator
$\nabla^2 u(x, t) - q(x)^{-1} \partial_{tt} u(x, t)$ from Eq. (16). -/
noncomputable def acousticWaveOperator (q : E → ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  Δ (fun y ↦ u y t) x - (q x)⁻¹ * iteratedDeriv 2 (u x) t

theorem acousticWaveOperator_def (q : E → ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    acousticWaveOperator q u x t =
      Δ (fun y ↦ u y t) x - (q x)⁻¹ * iteratedDeriv 2 (u x) t := by
  rw [acousticWaveOperator]

@[simp, grind =]
theorem acousticWaveOperator_apply (q : E → ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    acousticWaveOperator q u x t =
      Δ (fun y ↦ u y t) x - (q x)⁻¹ * iteratedDeriv 2 (u x) t := by
  rw [acousticWaveOperator]

theorem acousticWaveOperator_zero (q : E → ℝ) (x : E) (t : ℝ) :
    acousticWaveOperator q (fun _ _ ↦ 0) x t = 0 := by
  simp [acousticWaveOperator_apply, InnerProductSpace.laplacian_const]

theorem acousticWaveOperator_const (q : E → ℝ) (a : ℝ) (x : E) (t : ℝ) :
    acousticWaveOperator q (fun _ _ ↦ a) x t = 0 := by
  simp [acousticWaveOperator_apply, InnerProductSpace.laplacian_const, iteratedDeriv_const]

/-- A multi-source wavefield family `u : Fin n_s → E → ℝ → ℝ` satisfies the acoustic wave system
Eq. (16) on `Ω` with velocity parameter `q` and sources `s` if `q > 0` on `Ω`, each `u j` is
jointly `C²` on `Ω × ℝ`, and `∇² u_j - q⁻¹ ∂_{tt} u_j = s_j` on `Ω × ℝ`. -/
def SatisfiesAcousticWaveSources (n_s : ℕ) (q : E → ℝ) (u s : Fin n_s → E → ℝ → ℝ)
    (Ω : Set E) : Prop :=
  (∀ x ∈ Ω, 0 < q x) ∧
  (∀ j : Fin n_s, ContDiffOn ℝ 2 (Function.uncurry (u j)) (Ω ×ˢ Set.univ)) ∧
  (∀ j : Fin n_s, ∀ x ∈ Ω, ∀ t : ℝ, acousticWaveOperator q (u j) x t = s j x t)

theorem satisfiesAcousticWaveSources_def (n_s : ℕ) (q : E → ℝ) (u s : Fin n_s → E → ℝ → ℝ)
    (Ω : Set E) :
    SatisfiesAcousticWaveSources n_s q u s Ω =
      ((∀ x ∈ Ω, 0 < q x) ∧
        (∀ j : Fin n_s, ContDiffOn ℝ 2 (Function.uncurry (u j)) (Ω ×ˢ Set.univ)) ∧
        (∀ j : Fin n_s, ∀ x ∈ Ω, ∀ t : ℝ, acousticWaveOperator q (u j) x t = s j x t)) := by
  rw [SatisfiesAcousticWaveSources]

@[simp, grind =]
theorem satisfiesAcousticWaveSources_iff (n_s : ℕ) (q : E → ℝ) (u s : Fin n_s → E → ℝ → ℝ)
    (Ω : Set E) :
    SatisfiesAcousticWaveSources n_s q u s Ω ↔
      (∀ x ∈ Ω, 0 < q x) ∧
      (∀ j : Fin n_s, ContDiffOn ℝ 2 (Function.uncurry (u j)) (Ω ×ˢ Set.univ)) ∧
      (∀ j : Fin n_s, ∀ x ∈ Ω, ∀ t : ℝ, acousticWaveOperator q (u j) x t = s j x t) := by
  rw [SatisfiesAcousticWaveSources]

/-- Domain restriction of `SatisfiesAcousticWaveSources`. -/
theorem SatisfiesAcousticWaveSources.mono {n_s : ℕ} {q : E → ℝ} {u s : Fin n_s → E → ℝ → ℝ}
    {Ω₁ Ω₂ : Set E} (h : SatisfiesAcousticWaveSources n_s q u s Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    SatisfiesAcousticWaveSources n_s q u s Ω₁ := by
  rw [satisfiesAcousticWaveSources_iff] at h ⊢
  exact ⟨fun x hx ↦ h.1 x (hsub hx), fun j ↦ (h.2.1 j).mono (Set.prod_mono_left hsub),
    fun j x hx t ↦ h.2.2 j x (hsub hx) t⟩

/-- For constant positive `q₀ > 0`, `acousticWaveOperator (fun _ ↦ q₀)` equals
`-TauCeti.acousticWaveOp (Real.sqrt q₀)`. -/
theorem acousticWaveOperator_const_eq_neg_tauCeti {q₀ : ℝ} (hq₀ : 0 < q₀) (u : E → ℝ → ℝ)
    (x : E) (t : ℝ) :
    acousticWaveOperator (fun _ ↦ q₀) u x t =
      -TauCeti.acousticWaveOp (Real.sqrt q₀) u x t := by
  rw [acousticWaveOperator_apply, TauCeti.acousticWaveOp_def, inv_pow,
    Real.sq_sqrt hq₀.le]
  ring

/-- For constant positive `q₀ > 0` and zero sources, `SatisfiesAcousticWaveSources` is equivalent
to every source wavefield satisfying `TauCeti.SatisfiesClassicalWaveEq (Real.sqrt q₀)`. -/
theorem satisfiesAcousticWaveSources_const_zero_iff (n_s : ℕ) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (u : Fin n_s → E → ℝ → ℝ) (Ω : Set E) :
    SatisfiesAcousticWaveSources n_s (fun _ ↦ q₀) u (fun _ _ _ ↦ 0) Ω ↔
      ∀ j : Fin n_s, TauCeti.SatisfiesClassicalWaveEq (Real.sqrt q₀) (u j) Ω := by
  rw [satisfiesAcousticWaveSources_iff]
  simp only [TauCeti.satisfiesClassicalWaveEq_iff]
  refine ⟨fun ⟨_, hreg, hpde⟩ j ↦ ⟨Real.sqrt_pos.mpr hq₀, hreg j, fun x hx t ↦ ?_⟩,
    fun h ↦ ⟨fun _ _ ↦ hq₀, fun j ↦ (h j).2.1, fun j x hx t ↦ ?_⟩⟩
  · have h0 := hpde j x hx t
    rwa [acousticWaveOperator_const_eq_neg_tauCeti hq₀, neg_eq_zero] at h0
  · rw [acousticWaveOperator_const_eq_neg_tauCeti hq₀, (h j).2.2 x hx t, neg_zero]

/-- Additivity of `acousticWaveOperator` at a point `(x, t)` where both fields are spatially and
temporally `C²`. -/
theorem acousticWaveOperator_add (q : E → ℝ) {u₁ u₂ : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hu₁_x : ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (hu₂_x : ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (hu₁_t : ContDiffAt ℝ 2 (u₁ x) t) (hu₂_t : ContDiffAt ℝ 2 (u₂ x) t) :
    acousticWaveOperator q (fun y s ↦ u₁ y s + u₂ y s) x t =
      acousticWaveOperator q u₁ x t + acousticWaveOperator q u₂ x t := by
  rw [acousticWaveOperator_apply, acousticWaveOperator_apply, acousticWaveOperator_apply]
  have hlap : Δ (fun y ↦ u₁ y t + u₂ y t) x =
      Δ (fun y ↦ u₁ y t) x + Δ (fun y ↦ u₂ y t) x :=
    hu₁_x.laplacian_add hu₂_x
  have hdt : iteratedDeriv 2 (fun s ↦ u₁ x s + u₂ x s) t =
      iteratedDeriv 2 (u₁ x) t + iteratedDeriv 2 (u₂ x) t :=
    iteratedDeriv_fun_add hu₁_t hu₂_t
  rw [hlap, hdt]
  ring

/-- Homogeneity of `acousticWaveOperator` under scalar multiplication at a spatially `C²`
point. -/
theorem acousticWaveOperator_smul (q : E → ℝ) (a : ℝ) {u : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hu_x : ContDiffAt ℝ 2 (fun y ↦ u y t) x) :
    acousticWaveOperator q (fun y s ↦ a * u y s) x t = a * acousticWaveOperator q u x t := by
  rw [acousticWaveOperator_apply, acousticWaveOperator_apply]
  have hsmul : (fun y ↦ a * u y t) = a • (fun y ↦ u y t) := rfl
  have hlap : Δ (fun y ↦ a * u y t) x = a * Δ (fun y ↦ u y t) x := by
    rw [hsmul, InnerProductSpace.laplacian_smul a hu_x, smul_eq_mul]
  have hdt : iteratedDeriv 2 (fun s ↦ a * u x s) t = a * iteratedDeriv 2 (u x) t :=
    iteratedDeriv_const_mul_field a (u x)
  rw [hlap, hdt]
  ring

/-- Superposition of solutions to the multi-source acoustic wave equation on an open spatial
domain `Ω`. -/
theorem satisfiesAcousticWaveSources_add {n_s : ℕ} {q : E → ℝ} {u₁ u₂ s₁ s₂ : Fin n_s → E → ℝ → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (h₁ : SatisfiesAcousticWaveSources n_s q u₁ s₁ Ω)
    (h₂ : SatisfiesAcousticWaveSources n_s q u₂ s₂ Ω) :
    SatisfiesAcousticWaveSources n_s q (fun j x t ↦ u₁ j x t + u₂ j x t)
      (fun j x t ↦ s₁ j x t + s₂ j x t) Ω := by
  rw [satisfiesAcousticWaveSources_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, fun j ↦ (h₁.2.1 j).add (h₂.2.1 j), fun j x hx t ↦ ?_⟩
  have hmem : (x, t) ∈ Ω ×ˢ (Set.univ : Set ℝ) := ⟨hx, trivial⟩
  have hopen : IsOpen (Ω ×ˢ (Set.univ : Set ℝ)) := hΩ.prod isOpen_univ
  have hcd₁ : ContDiffAt ℝ 2 (Function.uncurry (u₁ j)) (x, t) :=
    (h₁.2.1 j).contDiffAt (hopen.mem_nhds hmem)
  have hcd₂ : ContDiffAt ℝ 2 (Function.uncurry (u₂ j)) (x, t) :=
    (h₂.2.1 j).contDiffAt (hopen.mem_nhds hmem)
  have h₁x : ContDiffAt ℝ 2 (fun y ↦ u₁ j y t) x :=
    hcd₁.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have h₂x : ContDiffAt ℝ 2 (fun y ↦ u₂ j y t) x :=
    hcd₂.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have h₁t : ContDiffAt ℝ 2 (u₁ j x) t :=
    hcd₁.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have h₂t : ContDiffAt ℝ 2 (u₂ j x) t :=
    hcd₂.comp t (contDiffAt_const.prodMk contDiffAt_id)
  rw [acousticWaveOperator_add q h₁x h₂x h₁t h₂t, h₁.2.2 j x hx t, h₂.2.2 j x hx t]

/-- Scalar scaling of solutions to the multi-source acoustic wave equation on an open spatial
domain `Ω`. -/
theorem satisfiesAcousticWaveSources_smul {n_s : ℕ} {q : E → ℝ} (a : ℝ)
    {u s : Fin n_s → E → ℝ → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : SatisfiesAcousticWaveSources n_s q u s Ω) :
    SatisfiesAcousticWaveSources n_s q (fun j x t ↦ a * u j x t)
      (fun j x t ↦ a * s j x t) Ω := by
  rw [satisfiesAcousticWaveSources_iff] at h ⊢
  refine ⟨h.1, fun j ↦ contDiffOn_const.mul (h.2.1 j), fun j x hx t ↦ ?_⟩
  have hcd : ContDiffAt ℝ 2 (Function.uncurry (u j)) (x, t) :=
    (h.2.1 j).contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
  have hx' : ContDiffAt ℝ 2 (fun y ↦ u j y t) x :=
    hcd.comp x (contDiffAt_id.prodMk contDiffAt_const)
  rw [acousticWaveOperator_smul q a hx', h.2.2 j x hx t]

end OperatorAndPredicate

section DiscreteFWI

/-- Discretized 2D acoustic velocity model $\mathbf{q} \in \mathbb{R}^{n_z \times n_x}$. -/
abbrev FwiVelocityGrid (n_z n_x : ℕ) : Type := Fin n_z → Fin n_x → ℝ

/-- Discretized 3D FWI data tensor $\mathbf{b} \in \mathbb{R}^{n_s \times n_r \times n_t}$. -/
abbrev FwiDataTensor (n_s n_r n_t : ℕ) : Type := Fin n_s → Fin n_r → Fin n_t → ℝ

/-- Sample a multi-source wavefield family `u` at receiver positions `receivers : Fin n_r → E` and
time samples `times : Fin n_t → ℝ`, producing `FwiDataTensor n_s n_r n_t`. -/
def sampleWavefieldsAtReceivers {E : Type*} {n_s n_r n_t : ℕ}
    (receivers : Fin n_r → E) (times : Fin n_t → ℝ)
    (u : Fin n_s → E → ℝ → ℝ) : FwiDataTensor n_s n_r n_t :=
  fun j r k ↦ u j (receivers r) (times k)

theorem sampleWavefieldsAtReceivers_def {E : Type*} {n_s n_r n_t : ℕ}
    (receivers : Fin n_r → E) (times : Fin n_t → ℝ) (u : Fin n_s → E → ℝ → ℝ) :
    sampleWavefieldsAtReceivers receivers times u = fun j r k ↦ u j (receivers r) (times k) := by
  funext j r k; rw [sampleWavefieldsAtReceivers]

@[simp, grind =]
theorem sampleWavefieldsAtReceivers_apply {E : Type*} {n_s n_r n_t : ℕ}
    (receivers : Fin n_r → E) (times : Fin n_t → ℝ) (u : Fin n_s → E → ℝ → ℝ)
    (j : Fin n_s) (r : Fin n_r) (k : Fin n_t) :
    sampleWavefieldsAtReceivers receivers times u j r k = u j (receivers r) (times k) := by
  rw [sampleWavefieldsAtReceivers]

/-- Flatten an `FwiDataTensor n_s n_r n_t` into `EuclideanSpace ℝ (Fin n_s × Fin n_r × Fin n_t)`
equipped with the Euclidean norm of Eq. (2). -/
noncomputable def fwiDataToEuclidean {n_s n_r n_t : ℕ} (b : FwiDataTensor n_s n_r n_t) :
    EuclideanSpace ℝ (Fin n_s × Fin n_r × Fin n_t) :=
  WithLp.toLp 2 fun idx ↦ b idx.1 idx.2.1 idx.2.2

theorem fwiDataToEuclidean_def {n_s n_r n_t : ℕ} (b : FwiDataTensor n_s n_r n_t) :
    fwiDataToEuclidean b = WithLp.toLp 2 fun idx ↦ b idx.1 idx.2.1 idx.2.2 := by
  rw [fwiDataToEuclidean]

@[simp, grind =]
theorem fwiDataToEuclidean_apply {n_s n_r n_t : ℕ} (b : FwiDataTensor n_s n_r n_t)
    (idx : Fin n_s × Fin n_r × Fin n_t) :
    fwiDataToEuclidean b idx = b idx.1 idx.2.1 idx.2.2 := by
  rw [fwiDataToEuclidean]

/-- End-to-end FWI forward operator `F(q)` mapping a gridded velocity model `q` to the sampled
receiver data vector in `EuclideanSpace`. -/
noncomputable def fwiForwardMap {E : Type*} {n_z n_x n_s n_r n_t : ℕ}
    (receivers : Fin n_r → E) (times : Fin n_t → ℝ)
    (solveWave : FwiVelocityGrid n_z n_x → Fin n_s → E → ℝ → ℝ)
    (q : FwiVelocityGrid n_z n_x) : EuclideanSpace ℝ (Fin n_s × Fin n_r × Fin n_t) :=
  fwiDataToEuclidean (sampleWavefieldsAtReceivers receivers times (solveWave q))

@[simp, grind =]
theorem fwiForwardMap_apply {E : Type*} {n_z n_x n_s n_r n_t : ℕ}
    (receivers : Fin n_r → E) (times : Fin n_t → ℝ)
    (solveWave : FwiVelocityGrid n_z n_x → Fin n_s → E → ℝ → ℝ)
    (q : FwiVelocityGrid n_z n_x) :
    fwiForwardMap receivers times solveWave q =
      fwiDataToEuclidean (sampleWavefieldsAtReceivers receivers times (solveWave q)) := by
  rw [fwiForwardMap]

/-- Exact noiseless FWI forward data minimizes `regLeastSquaresObj` from Eq. (2) when the
regularization functional attains its minimum at `q_hat`. -/
theorem fwi_isRegLeastSquaresMinimizer_of_exact {E : Type*} {n_z n_x n_s n_r n_t : ℕ}
    (receivers : Fin n_r → E) (times : Fin n_t → ℝ)
    (solveWave : FwiVelocityGrid n_z n_x → Fin n_s → E → ℝ → ℝ)
    (R : FwiVelocityGrid n_z n_x → ℝ) (σ : ℝ)
    (b_obs : EuclideanSpace ℝ (Fin n_s × Fin n_r × Fin n_t))
    {q_hat : FwiVelocityGrid n_z n_x}
    (hfit : fwiForwardMap receivers times solveWave q_hat = b_obs)
    (hR : ∀ q, R q_hat ≤ R q) :
    IsRegLeastSquaresMinimizer (fwiForwardMap receivers times solveWave) R σ b_obs q_hat :=
  isRegLeastSquaresMinimizer_of_exact_fit σ hfit hR

end DiscreteFWI

section TravelingWaveWitness

/-- Polynomial traveling-wave field $u(x, t) = (\langle e_0, x \rangle + 2 t)^2$ on $\mathbb{R}^3$,
propagating at acoustic wave speed $c = 2$ (so $q_0 = c^2 = 4$). -/
noncomputable def travelingWaveField (e₀ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (⟪e₀, x⟫_ℝ + 2 * t) ^ 2

theorem travelingWaveField_def (e₀ x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    travelingWaveField e₀ x t = (⟪e₀, x⟫_ℝ + 2 * t) ^ 2 := by
  rw [travelingWaveField]

@[simp, grind =]
theorem travelingWaveField_apply (e₀ x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    travelingWaveField e₀ x t = (⟪e₀, x⟫_ℝ + 2 * t) ^ 2 := by
  rw [travelingWaveField]

private lemma contDiff_travelingWaveField (e₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 (Function.uncurry (travelingWaveField e₀)) := by
  have hfun : Function.uncurry (travelingWaveField e₀) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (innerSL ℝ e₀ p.1 + 2 * p.2) ^ 2 := by
    ext p; rw [Function.uncurry_apply_pair, travelingWaveField_apply, innerSL_apply_apply]
  rw [hfun]
  have hlin : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ innerSL ℝ e₀ p.1) :=
    (innerSL ℝ e₀).contDiff.comp contDiff_fst
  have ht : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ 2 * p.2) :=
    contDiff_const.mul contDiff_snd
  exact (hlin.add ht).pow 2

private lemma laplacian_travelingWaveField {e₀ : EuclideanSpace ℝ (Fin 3)} (he₀ : ‖e₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Δ (fun y ↦ travelingWaveField e₀ y t) x = 2 := by
  let F : ℝ → ℝ := fun r ↦ (r + 2 * t) ^ 2
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := innerSL ℝ e₀
  have hcomp : (fun y ↦ travelingWaveField e₀ y t) = F ∘ q := by
    ext y; simp [F, q]
  have hF : ContDiffAt ℝ 2 F (q x) := by
    change ContDiffAt ℝ 2 (fun r ↦ (r + 2 * t) ^ 2) (q x)
    exact ((contDiff_id.add contDiff_const).pow 2).contDiffAt
  have hq : ContDiffAt ℝ 2 q x := (innerSL ℝ e₀).contDiff.contDiffAt
  have hchain := hF.laplacian_comp hq
  have hd1 : fderiv ℝ q x = innerSL ℝ e₀ := (innerSL ℝ e₀).fderiv
  have hgrad : gradient q x = e₀ := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    rw [gradient, LinearIsometryEquiv.apply_symm_apply, hd1]
    ext y
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hlap_q : Δ q x = 0 := by
    have hconst : fderiv ℝ q = fun _ ↦ innerSL ℝ e₀ := funext fun _ ↦ (innerSL ℝ e₀).fderiv
    rw [TauCeti.laplacian_eq_traceL, hconst]
    simp
  have hderivF : deriv F = fun r : ℝ ↦ 2 * (r + 2 * t) := by
    ext r
    have hd : HasDerivAt (fun s : ℝ ↦ (s + 2 * t) ^ 2) (2 * (r + 2 * t) ^ (2 - 1) * 1) r :=
      ((hasDerivAt_id r).add_const (2 * t)).pow 2
    rw [hd.deriv]; ring
  have hd2F : deriv (deriv F) (q x) = 2 := by
    rw [hderivF]
    have hd : HasDerivAt (fun r : ℝ ↦ 2 * (r + 2 * t)) 2 (q x) := by
      simpa using (((hasDerivAt_id (q x)).add_const (2 * t)).const_mul 2)
    exact hd.deriv
  rw [hcomp, hchain, hd2F, hgrad, he₀, one_pow, mul_one, hlap_q, mul_zero, add_zero]

private lemma iteratedDeriv_travelingWaveField (e₀ x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    iteratedDeriv 2 (travelingWaveField e₀ x) t = 8 := by
  let a : ℝ := ⟪e₀, x⟫_ℝ
  have hfun : travelingWaveField e₀ x = fun s : ℝ ↦ a ^ 2 + 4 * a * s + 4 * s ^ 2 := by
    ext s; simp only [travelingWaveField_apply, a]; ring
  rw [hfun]
  have hc : ContDiffAt ℝ 2 (fun _ : ℝ ↦ a ^ 2) t := contDiffAt_const
  have hl : ContDiffAt ℝ 2 (fun s : ℝ ↦ 4 * a * s) t :=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hq : ContDiffAt ℝ 2 (fun s : ℝ ↦ 4 * s ^ 2) t :=
    (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  rw [iteratedDeriv_fun_add (hc.add hl) hq, iteratedDeriv_fun_add hc hl]
  have h0 : iteratedDeriv 2 (fun _ : ℝ ↦ a ^ 2) t = 0 := by simp [iteratedDeriv_const]
  have h1 : iteratedDeriv 2 (fun s : ℝ ↦ 4 * a * s) t = 0 := by
    rw [iteratedDeriv_const_mul_field (4 * a) (fun s : ℝ ↦ s)]
    simp [iteratedDeriv_fun_id]
  have h2 : iteratedDeriv 2 (fun s : ℝ ↦ 4 * s ^ 2) t = 8 := by
    rw [iteratedDeriv_const_mul_field 4 (fun s : ℝ ↦ s ^ 2), iteratedDeriv_pow]
    norm_num
  rw [h0, h1, h2]; ring

/-- Pointwise PDE verification for `travelingWaveField` at unit direction `e₀` with `q₀ = 4`. -/
theorem acousticWaveOperator_travelingWaveField {e₀ : EuclideanSpace ℝ (Fin 3)} (he₀ : ‖e₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    acousticWaveOperator (fun _ ↦ 4) (travelingWaveField e₀) x t = 0 := by
  rw [acousticWaveOperator_apply, laplacian_travelingWaveField he₀ x t,
    iteratedDeriv_travelingWaveField e₀ x t]
  norm_num

/-- For any number of sources `n_s` and unit vector `e₀`, `travelingWaveField e₀` satisfies
`SatisfiesAcousticWaveSources` on `Set.univ` with `q₀ = 4` and zero sources. -/
theorem travelingWaveField_satisfiesAcousticWaveSources (n_s : ℕ)
    {e₀ : EuclideanSpace ℝ (Fin 3)} (he₀ : ‖e₀‖ = 1) :
    SatisfiesAcousticWaveSources n_s (fun _ ↦ 4) (fun _ ↦ travelingWaveField e₀)
      (fun _ _ _ ↦ 0) Set.univ := by
  rw [satisfiesAcousticWaveSources_iff]
  exact ⟨fun _ _ ↦ by norm_num, fun _ ↦ (contDiff_travelingWaveField e₀).contDiffOn,
    fun _ x _ t ↦ acousticWaveOperator_travelingWaveField he₀ x t⟩

/-- Concrete non-vacuous witness for `SatisfiesAcousticWaveSources` with `e₀ = e₁` and `q₀ = 4`,
including non-vanishing wavefield and sampled receiver data. -/
theorem travelingWaveField_witness_nonvacuous :
    SatisfiesAcousticWaveSources 1 (fun _ ↦ 4)
      (fun _ ↦ travelingWaveField (EuclideanSpace.single 0 1)) (fun _ _ _ ↦ 0) Set.univ ∧
      travelingWaveField (EuclideanSpace.single 0 1) 0 1 ≠ 0 ∧
      sampleWavefieldsAtReceivers (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 3)))
        (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ travelingWaveField (EuclideanSpace.single 0 1)) 0 0 0 = 4 := by
  have he : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  refine ⟨travelingWaveField_satisfiesAcousticWaveSources 1 he, ?_, ?_⟩
  · norm_num [travelingWaveField_apply]
  · norm_num [sampleWavefieldsAtReceivers_apply, travelingWaveField_apply]

end TravelingWaveWitness

end AcousticWaveModel

/-! ## Appendix 7.2: Continuous Eddy-Current Maxwell Equations -/

section ContinuousMaxwell

open IncompressibleNavierStokes

/-- Continuous eddy-current Maxwell equations from Eq. (17) on `Ω ⊆ ℝ³`:
`∂_t B = -∇ × E` and `∇ × (μ⁻¹ B) - σ E = J`, with `μ(x) > 0` and `σ(x) > 0` on `Ω`. -/
def SatisfiesMaxwellEddy (B E J : Vec3 → ℝ → Vec3) (μ σ_cond : Vec3 → ℝ)
    (Ω : Set Vec3) : Prop :=
  (∀ x ∈ Ω, 0 < μ x ∧ 0 < σ_cond x) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, DifferentiableAt ℝ (B x) t) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, deriv (B x) t = -vecCurl (fun y ↦ E y t) x) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - (σ_cond x) • E x t = J x t)

theorem satisfiesMaxwellEddy_def (B E J : Vec3 → ℝ → Vec3) (μ σ_cond : Vec3 → ℝ)
    (Ω : Set Vec3) :
    SatisfiesMaxwellEddy B E J μ σ_cond Ω =
      ((∀ x ∈ Ω, 0 < μ x ∧ 0 < σ_cond x) ∧
        (∀ x ∈ Ω, ∀ t : ℝ, DifferentiableAt ℝ (B x) t) ∧
        (∀ x ∈ Ω, ∀ t : ℝ, deriv (B x) t = -vecCurl (fun y ↦ E y t) x) ∧
        (∀ x ∈ Ω, ∀ t : ℝ,
          vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - (σ_cond x) • E x t = J x t)) := by
  rw [SatisfiesMaxwellEddy]

@[simp, grind =]
theorem satisfiesMaxwellEddy_iff (B E J : Vec3 → ℝ → Vec3) (μ σ_cond : Vec3 → ℝ)
    (Ω : Set Vec3) :
    SatisfiesMaxwellEddy B E J μ σ_cond Ω ↔
      (∀ x ∈ Ω, 0 < μ x ∧ 0 < σ_cond x) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, DifferentiableAt ℝ (B x) t) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, deriv (B x) t = -vecCurl (fun y ↦ E y t) x) ∧
      (∀ x ∈ Ω, ∀ t : ℝ,
        vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - (σ_cond x) • E x t = J x t) := by
  rw [SatisfiesMaxwellEddy]

/-- Domain restriction of `SatisfiesMaxwellEddy`. -/
theorem SatisfiesMaxwellEddy.mono {B E J : Vec3 → ℝ → Vec3} {μ σ_cond : Vec3 → ℝ}
    {Ω₁ Ω₂ : Set Vec3} (h : SatisfiesMaxwellEddy B E J μ σ_cond Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    SatisfiesMaxwellEddy B E J μ σ_cond Ω₁ := by
  rw [satisfiesMaxwellEddy_iff] at h ⊢
  exact ⟨fun x hx ↦ h.1 x (hsub hx), fun x hx t ↦ h.2.1 x (hsub hx) t,
    fun x hx t ↦ h.2.2.1 x (hsub hx) t, fun x hx t ↦ h.2.2.2 x (hsub hx) t⟩

/-- Pointwise elimination of the electric field `E` from Eq. (17):
$E(x, t) = \sigma(x)^{-1} (\nabla \times (\mu^{-1} B)(x, t) - J(x, t))$. -/
theorem maxwell_electricField_eq {B E J : Vec3 → ℝ → Vec3} {μ σ_cond : Vec3 → ℝ}
    {Ω : Set Vec3} (h : SatisfiesMaxwellEddy B E J μ σ_cond Ω)
    {x : Vec3} (hx : x ∈ Ω) (t : ℝ) :
    E x t = (σ_cond x)⁻¹ • (vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - J x t) := by
  rw [satisfiesMaxwellEddy_iff] at h
  have hσ : σ_cond x ≠ 0 := (h.1 x hx).2.ne'
  have hamp := h.2.2.2 x hx t
  have hσE : (σ_cond x) • E x t = vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - J x t := by
    calc (σ_cond x) • E x t
        = vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x -
            (vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - (σ_cond x) • E x t) := by abel
      _ = vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - J x t := by rw [hamp]
  rw [← hσE, inv_smul_smul₀ hσ]

private lemma vecCurl_congr_nhds {w₁ w₂ : Vec3 → Vec3} {x : Vec3} (h : w₁ =ᶠ[𝓝 x] w₂) :
    vecCurl w₁ x = vecCurl w₂ x := by
  ext m
  have h1 : (fun y ↦ w₁ y (curlIndexPair m).2) =ᶠ[𝓝 x] (fun y ↦ w₂ y (curlIndexPair m).2) :=
    h.mono fun y hy ↦ congrArg (fun v : Vec3 ↦ v (curlIndexPair m).2) hy
  have h2 : (fun y ↦ w₁ y (curlIndexPair m).1) =ᶠ[𝓝 x] (fun y ↦ w₂ y (curlIndexPair m).1) :=
    h.mono fun y hy ↦ congrArg (fun v : Vec3 ↦ v (curlIndexPair m).1) hy
  rw [vecCurl_apply, vecCurl_apply, h1.fderiv_eq, h2.fderiv_eq]

private lemma vecCurl_const_smul {w : Vec3 → Vec3} (c : ℝ) {x : Vec3}
    (hw : DifferentiableAt ℝ w x) :
    vecCurl (fun y ↦ c • w y) x = c • vecCurl w x := by
  ext m
  have hcomp : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ w y k) x := fun k ↦
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hw
  have hfd : ∀ k : Fin 3,
      fderiv ℝ (fun y ↦ c * w y k) x = c • fderiv ℝ (fun y ↦ w y k) x := fun k ↦ by
    have hfun : (fun y ↦ c * w y k) = c • (fun y ↦ w y k) := rfl
    rw [hfun]
    exact ((hcomp k).hasFDerivAt.const_smul c).fderiv
  simp only [vecCurl_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hfd (curlIndexPair m).2, hfd (curlIndexPair m).1]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Elimination of `E` and the reduced parabolic eddy-current diffusion PDE for `B` on an open
domain `Ω`. -/
theorem maxwell_time_deriv_eq_double_curl {B E J : Vec3 → ℝ → Vec3} {μ σ_cond : Vec3 → ℝ}
    {Ω : Set Vec3} (h : SatisfiesMaxwellEddy B E J μ σ_cond Ω) (hΩ : IsOpen Ω)
    {x : Vec3} (hx : x ∈ Ω) (t : ℝ) :
    E x t = (σ_cond x)⁻¹ • (vecCurl (fun y ↦ (μ y)⁻¹ • B y t) x - J x t) ∧
      deriv (B x) t =
        -vecCurl (fun y ↦ (σ_cond y)⁻¹ •
          (vecCurl (fun z ↦ (μ z)⁻¹ • B z t) y - J y t)) x := by
  refine ⟨maxwell_electricField_eq h hx t, ?_⟩
  have hfar : deriv (B x) t = -vecCurl (fun y ↦ E y t) x :=
    ((satisfiesMaxwellEddy_iff _ _ _ _ _ _).mp h).2.2.1 x hx t
  have hev : (fun y ↦ E y t) =ᶠ[𝓝 x]
      fun y ↦ (σ_cond y)⁻¹ • (vecCurl (fun z ↦ (μ z)⁻¹ • B z t) y - J y t) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ maxwell_electricField_eq h hy t
  rw [hfar, vecCurl_congr_nhds hev]

/-- Constant-coefficient source-free eddy-current double-curl parabolic PDE:
$\partial_t B = -(\mu_0 \sigma_0)^{-1} \nabla \times (\nabla \times B)$. -/
theorem maxwell_time_deriv_eq_const_double_curl {B E : Vec3 → ℝ → Vec3} {μ₀ σ₀ : ℝ}
    {Ω : Set Vec3} (h : SatisfiesMaxwellEddy B E (fun _ _ ↦ 0) (fun _ ↦ μ₀) (fun _ ↦ σ₀) Ω)
    (hΩ : IsOpen Ω) {x : Vec3} (hx : x ∈ Ω) (t : ℝ)
    (hB_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ B z t) y)
    (hcurl_diff : DifferentiableAt ℝ (fun y ↦ vecCurl (fun z ↦ B z t) y) x) :
    deriv (B x) t = -(μ₀ * σ₀)⁻¹ • vecCurl (fun y ↦ vecCurl (fun z ↦ B z t) y) x := by
  have hred := (maxwell_time_deriv_eq_double_curl h hΩ hx t).2
  have hinner : (fun y ↦ vecCurl (fun z ↦ μ₀⁻¹ • B z t) y - 0) =ᶠ[𝓝 x]
      fun y ↦ μ₀⁻¹ • vecCurl (fun z ↦ B z t) y :=
    hB_diff.mono fun y hy ↦ by simp [vecCurl_const_smul μ₀⁻¹ hy]
  have houter : (fun y ↦ σ₀⁻¹ • (vecCurl (fun z ↦ μ₀⁻¹ • B z t) y - 0)) =ᶠ[𝓝 x]
      fun y ↦ (μ₀ * σ₀)⁻¹ • vecCurl (fun z ↦ B z t) y :=
    hinner.mono fun y hy ↦ by
      dsimp only at hy ⊢
      rw [hy, smul_smul, _root_.mul_inv_rev, mul_comm σ₀⁻¹ μ₀⁻¹]
  rw [hred, vecCurl_congr_nhds houter, vecCurl_const_smul (μ₀ * σ₀)⁻¹ hcurl_diff, ← neg_smul]

/-- Concrete magnetic field witness $B(x, t) = (0, 0, x_0^2 + t / 3)$ for Eq. (17). -/
noncomputable def maxwellWitnessB (x : Vec3) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![0, 0, x 0 ^ 2 + t / 3]

/-- Concrete electric field witness $E(x, t) = (0, 1 - x_0 / 3, 0)$ for Eq. (17). -/
noncomputable def maxwellWitnessE (x : Vec3) (_t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![0, 1 - x 0 / 3, 0]

/-- Concrete source current witness $J(x, t) = (0, -3, 0)$ for Eq. (17). -/
noncomputable def maxwellWitnessJ (_x : Vec3) (_t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![0, -3, 0]

private lemma deriv_maxwellWitnessB (x : Vec3) (t : ℝ) :
    DifferentiableAt ℝ (maxwellWitnessB x) t ∧
      deriv (maxwellWitnessB x) t = WithLp.toLp 2 ![0, 0, 1 / 3] := by
  let b₀ : Vec3 := WithLp.toLp 2 ![0, 0, x 0 ^ 2]
  let v₀ : Vec3 := WithLp.toLp 2 ![0, 0, 1 / 3]
  have hcomp : maxwellWitnessB x = fun s ↦ b₀ + s • v₀ := by
    ext s i
    fin_cases i <;> simp [maxwellWitnessB, b₀, v₀, div_eq_mul_inv]
  have hL : HasDerivAt (maxwellWitnessB x) v₀ t := by
    rw [hcomp]
    simpa using ((hasDerivAt_id t).smul_const v₀).const_add b₀
  exact ⟨hL.differentiableAt, hL.deriv⟩

private lemma vecCurl_maxwellWitnessE (x : Vec3) (t : ℝ) :
    vecCurl (fun y ↦ maxwellWitnessE y t) x = WithLp.toLp 2 ![0, 0, -(1 / 3)] := by
  have hd0 : fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hd1 : fderiv ℝ (fun y : Vec3 ↦ 1 - y 0 / 3) x =
      (-(1 / 3 : ℝ)) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) := by
    have hfun : (fun y : Vec3 ↦ 1 - y 0 / 3) =
        fun y ↦ 1 - (3⁻¹ : ℝ) * (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) y := by
      ext y; simp [PiLp.proj_apply, div_eq_mul_inv, mul_comm]
    rw [hfun]
    have h1 := ((ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ)
      (x := x)).const_mul (3⁻¹ : ℝ)).const_sub 1
    simpa [one_div] using h1.fderiv
  ext m; fin_cases m <;>
    simp [vecCurl_apply, maxwellWitnessE, hd0, hd1, PiLp.proj_apply]

private lemma vecCurl_inv_smul_maxwellWitnessB (x : Vec3) (t : ℝ) :
    vecCurl (fun y ↦ (2 : ℝ)⁻¹ • maxwellWitnessB y t) x = WithLp.toLp 2 ![0, -x 0, 0] := by
  have hd0 : fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hd2 : fderiv ℝ (fun y : Vec3 ↦ (2 : ℝ)⁻¹ * (y 0 ^ 2 + t / 3)) x =
      (x 0) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) := by
    have hp : HasFDerivAt (fun y : Vec3 ↦ y 0 ^ 2)
        ((2 * x 0) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ)) x := by
      simpa using (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2
    have hsum : HasFDerivAt (fun y : Vec3 ↦ (2 : ℝ)⁻¹ * (y 0 ^ 2 + t / 3))
        ((2 : ℝ)⁻¹ • ((2 * x 0) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ))) x :=
      (hp.add_const (t / 3)).const_mul (2 : ℝ)⁻¹
    rw [hsum.fderiv, smul_smul]; ring_nf
  ext m; fin_cases m <;>
    simp [vecCurl_apply, maxwellWitnessB, hd0, hd2, PiLp.proj_apply]

/-- `maxwellWitnessB`, `maxwellWitnessE`, and `maxwellWitnessJ` satisfy `SatisfiesMaxwellEddy` on
`Set.univ` with $\mu = 2$ and $\sigma = 3$. -/
theorem maxwellWitness_satisfiesMaxwellEddy :
    SatisfiesMaxwellEddy maxwellWitnessB maxwellWitnessE maxwellWitnessJ
      (fun _ ↦ 2) (fun _ ↦ 3) Set.univ := by
  rw [satisfiesMaxwellEddy_iff]
  refine ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun x _ t ↦ (deriv_maxwellWitnessB x t).1,
    fun x _ t ↦ ?_,
    fun x _ t ↦ ?_⟩
  · rw [(deriv_maxwellWitnessB x t).2, vecCurl_maxwellWitnessE x t]
    ext m; fin_cases m <;> norm_num
  · rw [vecCurl_inv_smul_maxwellWitnessB x t]
    ext m; fin_cases m <;> norm_num [maxwellWitnessE, maxwellWitnessJ]; ring

/-- Non-vacuity witness for `SatisfiesMaxwellEddy`: `B`, `E`, and `J` are all nonzero and `B`
varies nontrivially in both space and time. -/
theorem maxwellWitness_nonvacuous :
    SatisfiesMaxwellEddy maxwellWitnessB maxwellWitnessE maxwellWitnessJ
        (fun _ ↦ 2) (fun _ ↦ 3) Set.univ ∧
      maxwellWitnessB (EuclideanSpace.single 0 1) 1 ≠ 0 ∧
      maxwellWitnessE 0 0 ≠ 0 ∧
      maxwellWitnessJ 0 0 ≠ 0 := by
  refine ⟨maxwellWitness_satisfiesMaxwellEddy, ?_, ?_, ?_⟩
  · intro h; have h2 := congrArg (fun v : Vec3 ↦ v 2) h; norm_num [maxwellWitnessB] at h2
  · intro h; have h1 := congrArg (fun v : Vec3 ↦ v 1) h; norm_num [maxwellWitnessE] at h1
  · intro h; have h1 := congrArg (fun v : Vec3 ↦ v 1) h; norm_num [maxwellWitnessJ] at h1

end ContinuousMaxwell

/-! ## Appendix 7.2: Staggered-Grid Maxwell System and Backward Euler -/

section DiscretizedMaxwell

section SystemAndEnergy

variable {n_B n_E : ℕ}

/-- Symmetric congruence operator $\mathbf{C} \mathbf{M}((\mu\sigma)^{-1}) \mathbf{C}^\top$ of
the staggered-grid Maxwell ODE Eq. (18). -/
def maxwellSystemMatrix (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) : Matrix (Fin n_B) (Fin n_B) ℝ :=
  C * M_inv * Cᵀ

theorem maxwellSystemMatrix_def (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) :
    maxwellSystemMatrix C M_inv = C * M_inv * Cᵀ := by
  rw [maxwellSystemMatrix]

@[simp, grind =]
theorem maxwellSystemMatrix_apply (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (i j : Fin n_B) :
    maxwellSystemMatrix C M_inv i j = (C * M_inv * Cᵀ) i j := by
  rw [maxwellSystemMatrix]

/-- Right-hand side $-\mathbf{C} \mathbf{M}((\mu\sigma)^{-1}) \mathbf{C}^\top \mathbf{B}$ of the
semi-discrete Maxwell ODE $\mathbf{B}_t = -\mathbf{C} \mathbf{M}((\mu\sigma)^{-1}) \mathbf{C}^\top
\mathbf{B}$ in Eq. (18). -/
noncomputable def discretizedMaxwellRhs (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ)
    (B : EuclideanSpace ℝ (Fin n_B)) : EuclideanSpace ℝ (Fin n_B) :=
  -(maxwellSystemMatrix C M_inv).toEuclideanLin B

theorem discretizedMaxwellRhs_def (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) :
    discretizedMaxwellRhs C M_inv = fun B ↦ -(maxwellSystemMatrix C M_inv).toEuclideanLin B := by
  funext B; rw [discretizedMaxwellRhs]

@[simp, grind =]
theorem discretizedMaxwellRhs_apply (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (B : EuclideanSpace ℝ (Fin n_B)) :
    discretizedMaxwellRhs C M_inv B = -(maxwellSystemMatrix C M_inv).toEuclideanLin B := by
  rw [discretizedMaxwellRhs]

theorem discretizedMaxwellRhs_zero (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) :
    discretizedMaxwellRhs C M_inv 0 = 0 := by
  simp [discretizedMaxwellRhs_apply]

theorem discretizedMaxwellRhs_add (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (B₁ B₂ : EuclideanSpace ℝ (Fin n_B)) :
    discretizedMaxwellRhs C M_inv (B₁ + B₂) =
      discretizedMaxwellRhs C M_inv B₁ + discretizedMaxwellRhs C M_inv B₂ := by
  simp only [discretizedMaxwellRhs_apply, map_add]
  abel

theorem discretizedMaxwellRhs_smul (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (a : ℝ) (B : EuclideanSpace ℝ (Fin n_B)) :
    discretizedMaxwellRhs C M_inv (a • B) = a • discretizedMaxwellRhs C M_inv B := by
  simp [discretizedMaxwellRhs_apply, map_smul, smul_neg]

/-- Transpose expansion of `discretizedMaxwellRhs` in terms of `C`, `M_inv`, and `Cᵀ`. -/
theorem discretizedMaxwellRhs_eq_neg_curl_mass_transpose (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (B : EuclideanSpace ℝ (Fin n_B)) :
    discretizedMaxwellRhs C M_inv B =
      -C.toEuclideanLin (M_inv.toEuclideanLin (Cᵀ.toEuclideanLin B)) := by
  rw [discretizedMaxwellRhs_apply, maxwellSystemMatrix_def]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- Congruence preservation of positive semidefiniteness: if `M_inv` is positive semidefinite, then
`maxwellSystemMatrix C M_inv = C * M_inv * Cᵀ` is positive semidefinite. -/
theorem maxwellSystemMatrix_posSemidef (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef) :
    (maxwellSystemMatrix C M_inv).PosSemidef := by
  rw [maxwellSystemMatrix_def, ← conjTranspose_eq_transpose_of_trivial C]
  exact hM.mul_mul_conjTranspose_same C

/-- Quadratic-form pullback identity
$\langle \mathbf{B}, \mathbf{C} \mathbf{M} \mathbf{C}^\top \mathbf{B} \rangle =
\langle \mathbf{C}^\top \mathbf{B}, \mathbf{M} (\mathbf{C}^\top \mathbf{B}) \rangle$. -/
theorem inner_maxwellSystemMatrix_eq (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (B : EuclideanSpace ℝ (Fin n_B)) :
    ⟪B, (maxwellSystemMatrix C M_inv).toEuclideanLin B⟫_ℝ =
      ⟪Cᵀ.toEuclideanLin B, M_inv.toEuclideanLin (Cᵀ.toEuclideanLin B)⟫_ℝ := by
  rw [maxwellSystemMatrix_def, ← conjTranspose_eq_transpose_of_trivial C]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin Cᴴ M_inv B
  simpa [conjTranspose_conjTranspose] using h.symm

/-- Nonnegativity of the quadratic form $\langle \mathbf{B}, \mathbf{C} \mathbf{M}
\mathbf{C}^\top \mathbf{B} \rangle \ge 0$ whenever `M_inv.PosSemidef`. -/
theorem inner_maxwellSystemMatrix_nonneg (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    (B : EuclideanSpace ℝ (Fin n_B)) :
    0 ≤ ⟪B, (maxwellSystemMatrix C M_inv).toEuclideanLin B⟫_ℝ := by
  have hinner :
      ⟪B, (maxwellSystemMatrix C M_inv).toEuclideanLin B⟫_ℝ =
        star B.ofLp ⬝ᵥ (maxwellSystemMatrix C M_inv) *ᵥ B.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]
  exact (maxwellSystemMatrix_posSemidef C hM).dotProduct_mulVec_nonneg B.ofLp

/-- Dissipativity of the semi-discrete Maxwell operator:
$\langle \mathbf{B}, -\mathbf{C} \mathbf{M} \mathbf{C}^\top \mathbf{B} \rangle \le 0$ whenever
`M_inv.PosSemidef`. -/
theorem inner_discretizedMaxwellRhs_nonpos (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    (B : EuclideanSpace ℝ (Fin n_B)) :
    ⟪B, discretizedMaxwellRhs C M_inv B⟫_ℝ ≤ 0 := by
  rw [discretizedMaxwellRhs_apply, inner_neg_right, neg_nonpos]
  exact inner_maxwellSystemMatrix_nonneg C hM B

/-- Energy dissipation derivative formula along any solution of the semi-discrete Maxwell ODE
$\mathbf{B}_t = -\mathbf{C} \mathbf{M} \mathbf{C}^\top \mathbf{B}$. -/
theorem hasDerivAt_norm_sq_of_maxwellOde (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) {B : ℝ → EuclideanSpace ℝ (Fin n_B)} {t : ℝ}
    (hB : HasDerivAt B (discretizedMaxwellRhs C M_inv (B t)) t) :
    HasDerivAt (fun s ↦ ‖B s‖ ^ 2)
      (2 * ⟪B t, discretizedMaxwellRhs C M_inv (B t)⟫_ℝ) t := by
  have hinner : HasDerivAt (fun s ↦ ⟪B s, B s⟫_ℝ)
      (⟪B t, discretizedMaxwellRhs C M_inv (B t)⟫_ℝ +
        ⟪discretizedMaxwellRhs C M_inv (B t), B t⟫_ℝ) t :=
    hB.inner ℝ hB
  have hcongr : (fun s ↦ ‖B s‖ ^ 2) = fun s ↦ ⟪B s, B s⟫_ℝ := by
    ext s; exact (real_inner_self_eq_norm_sq (B s)).symm
  rw [← hcongr] at hinner
  convert hinner using 1
  linarith [real_inner_comm (B t) (discretizedMaxwellRhs C M_inv (B t))]

/-- Monotonic energy decay $\|\mathbf{B}(t_2)\| \le \|\mathbf{B}(t_1)\|$ ($t_1 \le t_2$) for
the continuous-time semi-discrete Maxwell ODE whenever `M_inv.PosSemidef`. -/
theorem norm_le_of_maxwellOde (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {B : ℝ → EuclideanSpace ℝ (Fin n_B)}
    (hB : ∀ t, HasDerivAt B (discretizedMaxwellRhs C M_inv (B t)) t)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) : ‖B t₂‖ ≤ ‖B t₁‖ := by
  have hanti : Antitone (fun t ↦ ‖B t‖ ^ 2) :=
    antitone_of_hasDerivAt_nonpos
      (fun t ↦ hasDerivAt_norm_sq_of_maxwellOde C M_inv (hB t))
      (fun t ↦ mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (inner_discretizedMaxwellRhs_nonpos C hM (B t)))
  have hsq : ‖B t₂‖ ^ 2 ≤ ‖B t₁‖ ^ 2 := hanti ht
  nlinarith [norm_nonneg (B t₁), norm_nonneg (B t₂)]

/-- Continuous-time magnetic energy bound $\|\mathbf{B}(t)\| \le \|\mathbf{B}_0\|$ for `0 ≤ t`. -/
theorem norm_le_initial_of_maxwellOde (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {B : ℝ → EuclideanSpace ℝ (Fin n_B)}
    (hB : ∀ t, HasDerivAt B (discretizedMaxwellRhs C M_inv (B t)) t)
    {t : ℝ} (ht : 0 ≤ t) : ‖B t‖ ≤ ‖B 0‖ :=
  norm_le_of_maxwellOde C hM hB ht

end SystemAndEnergy

section BackwardEuler

variable {n_B n_E : ℕ}

/-- Backward Euler system matrix
$\mathbf{I} + \Delta t \, \mathbf{C} \mathbf{M}((\mu\sigma)^{-1}) \mathbf{C}^\top$. -/
def backwardEulerMatrix (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ) : Matrix (Fin n_B) (Fin n_B) ℝ :=
  1 + Δt • maxwellSystemMatrix C M_inv

theorem backwardEulerMatrix_def (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ) :
    backwardEulerMatrix C M_inv Δt = 1 + Δt • maxwellSystemMatrix C M_inv := by
  rw [backwardEulerMatrix]

@[simp, grind =]
theorem backwardEulerMatrix_apply (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ) (i j : Fin n_B) :
    backwardEulerMatrix C M_inv Δt i j = (1 + Δt • maxwellSystemMatrix C M_inv) i j := by
  rw [backwardEulerMatrix]

/-- For positive semidefinite `M_inv` and any step size `0 ≤ Δt`, the backward Euler matrix
$\mathbf{I} + \Delta t \, \mathbf{C} \mathbf{M} \mathbf{C}^\top$ is positive definite. -/
theorem backwardEulerMatrix_posDef (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) : (backwardEulerMatrix C M_inv Δt).PosDef := by
  rw [backwardEulerMatrix_def]
  exact Matrix.PosDef.one.add_posSemidef ((maxwellSystemMatrix_posSemidef C hM).smul hΔt)

/-- Consequently, `backwardEulerMatrix C M_inv Δt` is invertible for all `0 ≤ Δt`. -/
theorem backwardEulerMatrix_isUnit (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) : IsUnit (backwardEulerMatrix C M_inv Δt) :=
  (backwardEulerMatrix_posDef C hM hΔt).isUnit

/-- Equivalence between `backwardEulerTableau.IsStageSolution` for the semi-discrete Maxwell RHS
and the linear system `(I + Δt C M_inv Cᵀ) Y₀ = B_k`. -/
theorem backwardEulerTableau_isStageSolution_iff (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ)
    (B_k : EuclideanSpace ℝ (Fin n_B)) (Y : Fin 1 → EuclideanSpace ℝ (Fin n_B)) :
    backwardEulerTableau.IsStageSolution (discretizedMaxwellRhs C M_inv) Δt B_k Y ↔
      (backwardEulerMatrix C M_inv Δt).toEuclideanLin (Y 0) = B_k := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  have hlin : (backwardEulerMatrix C M_inv Δt).toEuclideanLin (Y 0) =
      Y 0 + Δt • (maxwellSystemMatrix C M_inv).toEuclideanLin (Y 0) := by
    rw [backwardEulerMatrix_def, map_add, map_smul]
    simp [toEuclideanLin]
  rw [hlin]
  constructor
  · intro h
    have h0 := h 0
    simp only [Fin.sum_univ_one, backwardEulerTableau_matrix_apply, one_smul,
      discretizedMaxwellRhs_apply, smul_neg] at h0
    calc Y 0 + Δt • (maxwellSystemMatrix C M_inv).toEuclideanLin (Y 0)
        = (B_k + -(Δt • (maxwellSystemMatrix C M_inv).toEuclideanLin (Y 0))) +
            Δt • (maxwellSystemMatrix C M_inv).toEuclideanLin (Y 0) := by rw [h0]
      _ = B_k := by abel
  · intro h i
    rw [Subsingleton.elim i 0]
    simp only [Fin.sum_univ_one, backwardEulerTableau_matrix_apply, one_smul,
      discretizedMaxwellRhs_apply, smul_neg]
    calc B_k + -(Δt • (maxwellSystemMatrix C M_inv).toEuclideanLin (Y 0))
        = (Y 0 + Δt • (maxwellSystemMatrix C M_inv).toEuclideanLin (Y 0)) +
            -(Δt • (maxwellSystemMatrix C M_inv).toEuclideanLin (Y 0)) := by rw [h]
      _ = Y 0 := by abel

/-- The backward Euler stage readout `stageOut` coincides with the single stage `Y 0`. -/
theorem backwardEulerTableau_stageOut_eq (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ)
    (B_k : EuclideanSpace ℝ (Fin n_B)) {Y : Fin 1 → EuclideanSpace ℝ (Fin n_B)}
    (hY : backwardEulerTableau.IsStageSolution (discretizedMaxwellRhs C M_inv) Δt B_k Y) :
    backwardEulerTableau.stageOut (discretizedMaxwellRhs C M_inv) Δt B_k Y = Y 0 := by
  have hst := (ButcherTableau.isStageSolution_iff_forall.mp hY) 0
  simpa [ButcherTableau.stageOut_apply, Fin.sum_univ_one,
    backwardEulerTableau_weights_apply, backwardEulerTableau_matrix_apply] using hst

/-- Unique backward Euler step
$\mathbf{B}_{k+1} = (\mathbf{I} + \Delta t \, \mathbf{C} \mathbf{M} \mathbf{C}^\top)^{-1}
\mathbf{B}_k$. -/
noncomputable def maxwellBackwardEulerStep (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ)
    (B_k : EuclideanSpace ℝ (Fin n_B)) : EuclideanSpace ℝ (Fin n_B) :=
  (backwardEulerMatrix C M_inv Δt)⁻¹.toEuclideanLin B_k

theorem maxwellBackwardEulerStep_def (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ)
    (B_k : EuclideanSpace ℝ (Fin n_B)) :
    maxwellBackwardEulerStep C M_inv Δt B_k =
      (backwardEulerMatrix C M_inv Δt)⁻¹.toEuclideanLin B_k := by
  rw [maxwellBackwardEulerStep]

@[simp, grind =]
theorem maxwellBackwardEulerStep_apply (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    (M_inv : Matrix (Fin n_E) (Fin n_E) ℝ) (Δt : ℝ)
    (B_k : EuclideanSpace ℝ (Fin n_B)) :
    maxwellBackwardEulerStep C M_inv Δt B_k =
      (backwardEulerMatrix C M_inv Δt)⁻¹.toEuclideanLin B_k := by
  rw [maxwellBackwardEulerStep]

/-- `maxwellBackwardEulerStep` solves the backward Euler linear system. -/
theorem backwardEulerMatrix_toEuclideanLin_maxwellBackwardEulerStep
    (C : Matrix (Fin n_B) (Fin n_E) ℝ) {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ}
    (hM : M_inv.PosSemidef) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (B_k : EuclideanSpace ℝ (Fin n_B)) :
    (backwardEulerMatrix C M_inv Δt).toEuclideanLin
      (maxwellBackwardEulerStep C M_inv Δt B_k) = B_k := by
  have hu := backwardEulerMatrix_isUnit C hM hΔt
  let _ := hu.invertible
  rw [maxwellBackwardEulerStep_apply]
  have hmul : backwardEulerMatrix C M_inv Δt * (backwardEulerMatrix C M_inv Δt)⁻¹ = 1 :=
    Matrix.mul_inv_of_invertible _
  have hcomp :
      (backwardEulerMatrix C M_inv Δt).toEuclideanLin
        ((backwardEulerMatrix C M_inv Δt)⁻¹.toEuclideanLin B_k) =
      (backwardEulerMatrix C M_inv Δt * (backwardEulerMatrix C M_inv Δt)⁻¹).toEuclideanLin
        B_k := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp, hmul]
  simp [toEuclideanLin]

/-- The constant stage tuple `fun _ ↦ maxwellBackwardEulerStep ...` is a stage solution of
`backwardEulerTableau`. -/
theorem isStageSolution_maxwellBackwardEulerStep (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (B_k : EuclideanSpace ℝ (Fin n_B)) :
    backwardEulerTableau.IsStageSolution (discretizedMaxwellRhs C M_inv) Δt B_k
      (fun _ ↦ maxwellBackwardEulerStep C M_inv Δt B_k) :=
  (backwardEulerTableau_isStageSolution_iff C M_inv Δt B_k _).mpr
    (backwardEulerMatrix_toEuclideanLin_maxwellBackwardEulerStep C hM hΔt B_k)

/-- The backward Euler stage readout realizes `maxwellBackwardEulerStep`. -/
theorem stageOut_maxwellBackwardEulerStep (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (B_k : EuclideanSpace ℝ (Fin n_B)) :
    backwardEulerTableau.stageOut (discretizedMaxwellRhs C M_inv) Δt B_k
      (fun _ ↦ maxwellBackwardEulerStep C M_inv Δt B_k) =
      maxwellBackwardEulerStep C M_inv Δt B_k :=
  backwardEulerTableau_stageOut_eq C M_inv Δt B_k
    (isStageSolution_maxwellBackwardEulerStep C hM hΔt B_k)

/-- Existence and uniqueness of the backward Euler stage solution for any step size `0 ≤ Δt`. -/
theorem existsUnique_backwardEuler_isStageSolution (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (B_k : EuclideanSpace ℝ (Fin n_B)) :
    ∃! Y : Fin 1 → EuclideanSpace ℝ (Fin n_B),
      backwardEulerTableau.IsStageSolution (discretizedMaxwellRhs C M_inv) Δt B_k Y := by
  refine ⟨fun _ ↦ maxwellBackwardEulerStep C M_inv Δt B_k,
    isStageSolution_maxwellBackwardEulerStep C hM hΔt B_k, fun Y hY ↦ ?_⟩
  have hY0 := (backwardEulerTableau_isStageSolution_iff C M_inv Δt B_k Y).mp hY
  have heq := hY0.trans
    (backwardEulerMatrix_toEuclideanLin_maxwellBackwardEulerStep C hM hΔt B_k).symm
  have hinj : Function.Injective (backwardEulerMatrix C M_inv Δt).toEuclideanLin := by
    have hmul : Function.Injective (backwardEulerMatrix C M_inv Δt).mulVec :=
      (backwardEulerMatrix_posDef C hM hΔt).mulVec_injective
    intro u v huv
    ext i
    have hmv : (backwardEulerMatrix C M_inv Δt).mulVec u.ofLp =
        (backwardEulerMatrix C M_inv Δt).mulVec v.ofLp := by
      ext j
      simpa [toEuclideanLin, toLpLin_apply] using congrArg (fun w : EuclideanSpace ℝ _ ↦ w j) huv
    exact congrFun (hmul hmv) i
  funext i
  rw [Subsingleton.elim i 0]
  exact hinj heq

/-- Unconditional discrete energy identity for backward Euler time-stepping on Eq. (18). -/
theorem maxwellBackwardEulerStep_energy_identity (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (B_k : EuclideanSpace ℝ (Fin n_B)) :
    ‖maxwellBackwardEulerStep C M_inv Δt B_k‖ ^ 2 +
      2 * Δt * ⟪maxwellBackwardEulerStep C M_inv Δt B_k,
        (maxwellSystemMatrix C M_inv).toEuclideanLin
          (maxwellBackwardEulerStep C M_inv Δt B_k)⟫_ℝ +
      Δt ^ 2 * ‖(maxwellSystemMatrix C M_inv).toEuclideanLin
        (maxwellBackwardEulerStep C M_inv Δt B_k)‖ ^ 2 = ‖B_k‖ ^ 2 := by
  set B_next := maxwellBackwardEulerStep C M_inv Δt B_k
  set S_B := (maxwellSystemMatrix C M_inv).toEuclideanLin B_next
  have hsol : B_k = B_next + Δt • S_B := by
    have h := backwardEulerMatrix_toEuclideanLin_maxwellBackwardEulerStep C hM hΔt B_k
    rw [backwardEulerMatrix_def, map_add, map_smul] at h
    simpa [toEuclideanLin, B_next, S_B] using h.symm
  rw [hsol, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hΔt, real_inner_smul_right]
  ring

/-- Unconditional backward Euler stability for ALL `0 ≤ Δt`:
$\|\mathbf{B}_{k+1}\| \le \|\mathbf{B}_k\|$. -/
theorem norm_maxwellBackwardEulerStep_le (C : Matrix (Fin n_B) (Fin n_E) ℝ)
    {M_inv : Matrix (Fin n_E) (Fin n_E) ℝ} (hM : M_inv.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (B_k : EuclideanSpace ℝ (Fin n_B)) :
    ‖maxwellBackwardEulerStep C M_inv Δt B_k‖ ≤ ‖B_k‖ := by
  have hid := maxwellBackwardEulerStep_energy_identity C hM hΔt B_k
  have hinner : 0 ≤ ⟪maxwellBackwardEulerStep C M_inv Δt B_k,
      (maxwellSystemMatrix C M_inv).toEuclideanLin
        (maxwellBackwardEulerStep C M_inv Δt B_k)⟫_ℝ :=
    inner_maxwellSystemMatrix_nonneg C hM _
  have hterm1 : 0 ≤ 2 * Δt * ⟪maxwellBackwardEulerStep C M_inv Δt B_k,
      (maxwellSystemMatrix C M_inv).toEuclideanLin
        (maxwellBackwardEulerStep C M_inv Δt B_k)⟫_ℝ := by positivity
  have hterm2 : 0 ≤ Δt ^ 2 * ‖(maxwellSystemMatrix C M_inv).toEuclideanLin
      (maxwellBackwardEulerStep C M_inv Δt B_k)‖ ^ 2 := by positivity
  have hsq : ‖maxwellBackwardEulerStep C M_inv Δt B_k‖ ^ 2 ≤ ‖B_k‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (maxwellBackwardEulerStep C M_inv Δt B_k), norm_nonneg B_k]

end BackwardEuler

section YeeCellWitness

/-- Single-plaquette `1 × 4` staggered-grid discrete curl incidence matrix `C`. -/
def yeeCellCurl : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, -1, -1]]

/-- Positive diagonal weighted mass matrix `M((μσ)⁻¹)` on the four edges of a Yee cell. -/
def yeeCellMassInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 2, 1, 2]

/-- Non-zero initial magnetic flux vector $\mathbf{B}_0 = (4)$ on the Yee cell face. -/
noncomputable def yeeCellInitialB : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![4]

theorem yeeCellCurl_ne_zero : yeeCellCurl ≠ 0 := by
  intro h
  have h00 : yeeCellCurl 0 0 = 0 := congrFun (congrFun h 0) 0
  norm_num [yeeCellCurl] at h00

theorem yeeCellMassInv_posDef : yeeCellMassInv.PosDef := by
  rw [yeeCellMassInv, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

theorem yeeCellInitialB_ne_zero : yeeCellInitialB ≠ 0 := by
  intro h
  have h0 : yeeCellInitialB 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  norm_num [yeeCellInitialB] at h0

/-- Explicit step evaluation for the Yee-cell witness at `Δt = 1 / 2`: `B_next = (1)`. -/
theorem yeeCell_backwardEuler_step_eq :
    maxwellBackwardEulerStep yeeCellCurl yeeCellMassInv (1 / 2) yeeCellInitialB =
      WithLp.toLp 2 ![1] := by
  have hM : yeeCellMassInv.PosSemidef := yeeCellMassInv_posDef.posSemidef
  have hΔt : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsol := backwardEulerMatrix_toEuclideanLin_maxwellBackwardEulerStep
    yeeCellCurl hM hΔt yeeCellInitialB
  have htarget :
      (backwardEulerMatrix yeeCellCurl yeeCellMassInv (1 / 2)).toEuclideanLin (WithLp.toLp 2 ![1]) =
        yeeCellInitialB := by
    ext i
    rw [Subsingleton.elim i 0, toEuclideanLin, toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct,
      Fin.sum_univ_one, backwardEulerMatrix_def, maxwellSystemMatrix_def]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, yeeCellCurl, yeeCellMassInv,
      yeeCellInitialB, Matrix.diagonal_apply, Matrix.of_apply]
    norm_num
  have hpos := backwardEulerMatrix_posDef yeeCellCurl hM hΔt
  have hmv : (backwardEulerMatrix yeeCellCurl yeeCellMassInv (1 / 2)).mulVec
        (maxwellBackwardEulerStep yeeCellCurl yeeCellMassInv (1 / 2) yeeCellInitialB).ofLp =
      (backwardEulerMatrix yeeCellCurl yeeCellMassInv (1 / 2)).mulVec
        (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)).ofLp := by
    ext j
    have hline := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) (hsol.trans htarget.symm)
    simpa [toEuclideanLin, toLpLin_apply] using hline
  have hinj := hpos.mulVec_injective hmv
  ext i
  exact congrFun hinj i

/-- Strict energy decay $\|\mathbf{B}_{\mathrm{next}}\| < \|\mathbf{B}_0\|$ on the concrete
staggered-grid Yee cell with `Δt = 1 / 2`. -/
theorem yeeCell_backwardEuler_strict_decay :
    ‖maxwellBackwardEulerStep yeeCellCurl yeeCellMassInv (1 / 2) yeeCellInitialB‖ <
      ‖yeeCellInitialB‖ := by
  rw [yeeCell_backwardEuler_step_eq]
  have hn1 : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    norm_num
  have hn0 : ‖yeeCellInitialB‖ = 4 := by
    rw [yeeCellInitialB, EuclideanSpace.norm_eq]
    norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hn1, hn0]
  norm_num

end YeeCellWitness

end DiscretizedMaxwell

end Papers.arxiv_2405_13220
