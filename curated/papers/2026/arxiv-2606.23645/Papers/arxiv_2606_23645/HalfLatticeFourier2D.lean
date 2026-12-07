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

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Two-Dimensional Half-Lattice Geometry, Metric Graphs, and Torus Fourier Series

Formalizes the 2D half-lattice $\Omega$, the 2D periodic `MetricGraph` carriers, and the
two-dimensional trigonometric Fourier series expansion on $[-\pi/\ell, \pi/\ell]^2$ from Section VI
(*Extension to a $2D$ Filter*, equations (50) and (52)) of Tristan M. Lawrie, *Which Waveguide
Network Realizes a Prescribed Transmission Profile? An Exact Forward Construction*
(`arXiv:2606.23645v1`), together with the exact Fourier decomposition of the 2D tensor-product
Poisson kernel reactance.

## Main declarations

- `halfLattice2D`, `mem_halfLattice2D_iff`, `zero_mem_halfLattice2D`, `halfLattice2D_neg_iff`:
  canonical 2D half-lattice $\Omega = \{(0,0)\} \cup \{(p,q) : p > 0\} \cup \{(0,q) : q > 0\}$
  partitioning $\mathbb{Z}^2 \setminus \{(0,0)\}$ into opposite-direction pairs (equation (50)).
- `filterMetricGraph2D`, `supportFilterMetricGraph2D`: 2D periodic waveguide filter metric
  multigraphs embedded in the $YZ$ plane on $\Omega$ and on restricted active mode sets.
- `fourierCosZero2D`, `fourierCos2D`, `fourierSin2D`, `hasSum_fourier2D_of_summable`: 2D
  trigonometric Fourier coefficients on $[-\pi/\ell, \pi/\ell]^2$ and pointwise half-lattice
  convergence via `UnitAddTorus (Fin 2)` (equation (52)).
- `poissonReactance2D`, `continuous_poissonReactance2D`, `periodic_poissonReactance2D_y`,
  `periodic_poissonReactance2D_z`, `fourier_poissonReactance2D`,
  `summable_fourierCos2D_poissonReactance2D`: smooth positive 2D Poisson kernel reactance, closed
  form of all its Fourier coefficients on $\mathbb{Z}^2$, and half-lattice summability.

## Source correspondence

- Compiled LaTeX `main.tex`, Section VI (`sec: Extension to 2D`,
  lines 1269–1360), equations (50) and (52), and Figure 4 (`2D_Panel_plus_Results.pdf`).

## Formalization Notes

- Equation (52) (`main.tex`, line 1327) writes $(p, q) \in \mathcal{H} \setminus \{(0,0)\}$ for
  the half-lattice denoted $\Omega$ in equation (50).
-/

public section

namespace Papers.arxiv_2606_23645

open Complex MeasureTheory Set

section HalfLatticeAndMetricGraph2D

/-- The canonical 2D half-lattice $\Omega = \{(0,0)\} \cup \{(p,q) : p > 0\} \cup
\{(0,q) : q > 0\} \subset \mathbb{Z} \times \mathbb{Z}$. -/
def halfLattice2D : Set (ℤ × ℤ) :=
  {(0, 0)} ∪ {pq | 0 < pq.1} ∪ {pq | pq.1 = 0 ∧ 0 < pq.2}

lemma halfLattice2D_def :
    halfLattice2D = {(0, 0)} ∪ {pq | 0 < pq.1} ∪ {pq | pq.1 = 0 ∧ 0 < pq.2} := by rfl

/-- Membership characterization of `halfLattice2D`. -/
theorem mem_halfLattice2D_iff (pq : ℤ × ℤ) :
    pq ∈ halfLattice2D ↔ pq = (0, 0) ∨ 0 < pq.1 ∨ (pq.1 = 0 ∧ 0 < pq.2) := by
  rw [halfLattice2D_def]; simp [or_assoc]

/-- The origin $(0, 0)$ belongs to `halfLattice2D`. -/
theorem zero_mem_halfLattice2D : (0, 0) ∈ halfLattice2D :=
  (mem_halfLattice2D_iff _).mpr (Or.inl rfl)

/-- For every $(p, q) \neq (0, 0)$, exactly one of $(p, q)$ and $(-p, -q)$ belongs to $\Omega$. -/
theorem halfLattice2D_neg_iff {pq : ℤ × ℤ} (hpq : pq ≠ (0, 0)) :
    pq ∈ halfLattice2D ↔ (-pq.1, -pq.2) ∉ halfLattice2D := by
  rcases pq with ⟨p, q⟩
  have hpq' : ¬(p = 0 ∧ q = 0) := fun h ↦ hpq (Prod.ext h.1 h.2)
  simp only [mem_halfLattice2D_iff, Prod.mk.injEq]; omega

/-- Underlying 2D periodic metric multigraph (`MetricGraph`) of the waveguide filter embedded in
the $YZ$ plane: vertices $\mathbb{Z}^2$, internal bonds $\mathbb{Z}^2 \times \Omega$ of lengths
$\ell_{p,q} > 0$, and two external leads per vertex. -/
def filterMetricGraph2D (ℓ_mat : ℤ × ℤ → ℝ) (hℓ_mat : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1) :
    MetricGraph (ℤ × ℤ) ((ℤ × ℤ) × halfLattice2D) ((ℤ × ℤ) × Bool) :=
  MetricGraph.ofEdgeLen Prod.fst (fun e ↦ (e.1.1 + e.2.1.1, e.1.2 + e.2.1.2))
    (fun e ↦ ℓ_mat e.2.1) (fun e ↦ hℓ_mat e.2) Prod.fst

lemma filterMetricGraph2D_def (ℓ_mat : ℤ × ℤ → ℝ)
    (hℓ_mat : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1) :
    filterMetricGraph2D ℓ_mat hℓ_mat =
      MetricGraph.ofEdgeLen Prod.fst (fun e ↦ (e.1.1 + e.2.1.1, e.1.2 + e.2.1.2))
        (fun e ↦ ℓ_mat e.2.1) (fun e ↦ hℓ_mat e.2) Prod.fst := by rfl

@[simp] lemma filterMetricGraph2D_src (ℓ_mat : ℤ × ℤ → ℝ)
    (hℓ_mat : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1) (e : (ℤ × ℤ) × halfLattice2D) :
    (filterMetricGraph2D ℓ_mat hℓ_mat).src e = e.1 := by rfl

@[simp] lemma filterMetricGraph2D_tgt (ℓ_mat : ℤ × ℤ → ℝ)
    (hℓ_mat : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1) (e : (ℤ × ℤ) × halfLattice2D) :
    (filterMetricGraph2D ℓ_mat hℓ_mat).tgt e = (e.1.1 + e.2.1.1, e.1.2 + e.2.1.2) := by rfl

@[simp] lemma filterMetricGraph2D_edgeLen (ℓ_mat : ℤ × ℤ → ℝ)
    (hℓ_mat : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1) (e : (ℤ × ℤ) × halfLattice2D) :
    (filterMetricGraph2D ℓ_mat hℓ_mat).edgeLen e = ℓ_mat e.2.1 := by rfl

@[simp] lemma filterMetricGraph2D_rayOrigin (ℓ_mat : ℤ × ℤ → ℝ)
    (hℓ_mat : ∀ pq : halfLattice2D, 0 < ℓ_mat pq.1) (r : (ℤ × ℤ) × Bool) :
    (filterMetricGraph2D ℓ_mat hℓ_mat).rayOrigin r = r.1 := by rfl

/-- Periodic 2D waveguide filter metric multigraph restricted to an active subset
$S \subseteq \mathbb{Z}^2$ of lattice offsets
(`MetricGraph (ℤ × ℤ) ((ℤ × ℤ) × S) ((ℤ × ℤ) × Bool)`). -/
def supportFilterMetricGraph2D (S : Set (ℤ × ℤ)) (ℓ_mat : S → ℝ)
    (hℓ_mat : ∀ pq : S, 0 < ℓ_mat pq) :
    MetricGraph (ℤ × ℤ) ((ℤ × ℤ) × S) ((ℤ × ℤ) × Bool) :=
  MetricGraph.ofEdgeLen Prod.fst (fun e ↦ (e.1.1 + e.2.1.1, e.1.2 + e.2.1.2))
    (fun e ↦ ℓ_mat e.2) (fun e ↦ hℓ_mat e.2) Prod.fst

lemma supportFilterMetricGraph2D_def (S : Set (ℤ × ℤ)) (ℓ_mat : S → ℝ)
    (hℓ_mat : ∀ pq : S, 0 < ℓ_mat pq) :
    supportFilterMetricGraph2D S ℓ_mat hℓ_mat =
      MetricGraph.ofEdgeLen Prod.fst (fun e ↦ (e.1.1 + e.2.1.1, e.1.2 + e.2.1.2))
        (fun e ↦ ℓ_mat e.2) (fun e ↦ hℓ_mat e.2) Prod.fst := by rfl

@[simp] lemma supportFilterMetricGraph2D_src (S : Set (ℤ × ℤ)) (ℓ_mat : S → ℝ)
    (hℓ_mat : ∀ pq : S, 0 < ℓ_mat pq) (e : (ℤ × ℤ) × S) :
    (supportFilterMetricGraph2D S ℓ_mat hℓ_mat).src e = e.1 := by rfl

@[simp] lemma supportFilterMetricGraph2D_tgt (S : Set (ℤ × ℤ)) (ℓ_mat : S → ℝ)
    (hℓ_mat : ∀ pq : S, 0 < ℓ_mat pq) (e : (ℤ × ℤ) × S) :
    (supportFilterMetricGraph2D S ℓ_mat hℓ_mat).tgt e = (e.1.1 + e.2.1.1, e.1.2 + e.2.1.2) := by
  rfl

@[simp] lemma supportFilterMetricGraph2D_edgeLen (S : Set (ℤ × ℤ)) (ℓ_mat : S → ℝ)
    (hℓ_mat : ∀ pq : S, 0 < ℓ_mat pq) (e : (ℤ × ℤ) × S) :
    (supportFilterMetricGraph2D S ℓ_mat hℓ_mat).edgeLen e = ℓ_mat e.2 := by rfl

@[simp] lemma supportFilterMetricGraph2D_rayOrigin (S : Set (ℤ × ℤ)) (ℓ_mat : S → ℝ)
    (hℓ_mat : ∀ pq : S, 0 < ℓ_mat pq) (r : (ℤ × ℤ) × Bool) :
    (supportFilterMetricGraph2D S ℓ_mat hℓ_mat).rayOrigin r = r.1 := by rfl

end HalfLatticeAndMetricGraph2D

section FourierExpansion2D

/-- Zeroth 2D Fourier cosine coefficient $a_{0,0}$ on $[-\pi/\ell, \pi/\ell]^2$. -/
noncomputable def fourierCosZero2D (ℓ : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  (ℓ ^ 2 / (4 * Real.pi ^ 2)) *
    ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky kz

lemma fourierCosZero2D_def (ℓ : ℝ) (F : ℝ → ℝ → ℝ) :
    fourierCosZero2D ℓ F = (ℓ ^ 2 / (4 * Real.pi ^ 2)) *
      ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
        F ky kz := by rfl

/-- $(p, q)$-th 2D Fourier cosine coefficient $a_{p,q}$ on $[-\pi/\ell, \pi/\ell]^2$. -/
noncomputable def fourierCos2D (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (p q : ℤ) : ℝ :=
  (ℓ ^ 2 / (2 * Real.pi ^ 2)) *
    ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
      F ky kz * Real.cos (ky * p * ℓ + kz * q * ℓ)

lemma fourierCos2D_def (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (p q : ℤ) :
    fourierCos2D ℓ F p q = (ℓ ^ 2 / (2 * Real.pi ^ 2)) *
      ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
        F ky kz * Real.cos (ky * p * ℓ + kz * q * ℓ) := by rfl

/-- $(p, q)$-th 2D Fourier sine coefficient $b_{p,q}$ on $[-\pi/\ell, \pi/\ell]^2$. -/
noncomputable def fourierSin2D (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (p q : ℤ) : ℝ :=
  (ℓ ^ 2 / (2 * Real.pi ^ 2)) *
    ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
      F ky kz * Real.sin (ky * p * ℓ + kz * q * ℓ)

lemma fourierSin2D_def (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (p q : ℤ) :
    fourierSin2D ℓ F p q = (ℓ ^ 2 / (2 * Real.pi ^ 2)) *
      ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
        F ky kz * Real.sin (ky * p * ℓ + kz * q * ℓ) := by rfl

section FourierHelpers

variable {ℓ : ℝ} {F : ℝ → ℝ → ℝ}

private lemma torusLift2D_periodic_v
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) (u : ℝ) :
    Function.Periodic (fun v : ℝ ↦ (F ((2 * Real.pi / ℓ) * u) ((2 * Real.pi / ℓ) * v) : ℂ)) 1 :=
  fun v ↦ by
    dsimp only; congr 1
    rw [show (2 * Real.pi / ℓ) * (v + 1) = (2 * Real.pi / ℓ) * v + 2 * Real.pi / ℓ by ring, hper_z]

private lemma torusLift2D_periodic_u
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) (y : UnitAddCircle) :
    Function.Periodic (fun u : ℝ ↦ Function.Periodic.lift (torusLift2D_periodic_v hper_z u) y) 1 :=
  fun u ↦ by
    rcases QuotientAddGroup.mk_surjective y with ⟨v, rfl⟩
    simp only [Function.Periodic.lift_coe, Complex.ofReal_inj]
    rw [show (2 * Real.pi / ℓ) * (u + 1) = (2 * Real.pi / ℓ) * u + 2 * Real.pi / ℓ by ring, hper_y]

private noncomputable def torusLift2D (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) :
    C(UnitAddTorus (Fin 2), ℂ) where
  toFun t := Function.Periodic.lift (torusLift2D_periodic_u hper_y hper_z (t 1)) (t 0)
  continuous_toFun := by
    have hq : Topology.IsQuotientMap
        (fun p : ℝ × ℝ ↦ (p.1, p.2) : ℝ × ℝ → UnitAddCircle × UnitAddCircle) :=
      (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
        (by fun_prop) (QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective)
    have hg : Continuous (fun c : UnitAddCircle × UnitAddCircle ↦
        Function.Periodic.lift (torusLift2D_periodic_u hper_y hper_z c.2) c.1) :=
      hq.continuous_iff.mpr <| by
        convert Complex.continuous_ofReal.comp (hcont.comp (by fun_prop :
          Continuous fun p : ℝ × ℝ ↦ ((2 * Real.pi / ℓ) * p.1, (2 * Real.pi / ℓ) * p.2))) using 1
        ext p; simp [Function.Periodic.lift_coe]
    exact hg.comp (by fun_prop : Continuous fun t : UnitAddTorus (Fin 2) ↦ (t 0, t 1))

private lemma torusLift2D_apply_coe (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) (u v : ℝ) :
    torusLift2D hcont hper_y hper_z (fun i ↦ (![u, v] i : UnitAddCircle)) =
      (F ((2 * Real.pi / ℓ) * u) ((2 * Real.pi / ℓ) * v) : ℂ) := by
  simp [torusLift2D, Function.Periodic.lift_coe]

private instance instDecidableMemHalfLattice2D (pq : ℤ × ℤ) : Decidable (pq ∈ halfLattice2D) :=
  decidable_of_iff _ (mem_halfLattice2D_iff pq).symm

private def equivHalfLattice2D :
    Unit ⊕ {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ⊕
      {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ≃ ℤ × ℤ where
  toFun
    | Sum.inl () => (0, 0)
    | Sum.inr (Sum.inl pq) => pq.1
    | Sum.inr (Sum.inr pq) => (-pq.1.1, -pq.1.2)
  invFun pq :=
    if h0 : pq = (0, 0) then Sum.inl ()
    else if hmem : pq ∈ halfLattice2D then Sum.inr (Sum.inl ⟨pq, hmem, h0⟩)
    else Sum.inr (Sum.inr ⟨(-pq.1, -pq.2), (halfLattice2D_neg_iff h0).not_left.mp hmem,
      fun hneg ↦ h0 (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst hneg))
        (neg_eq_zero.mp (congrArg Prod.snd hneg)))⟩)
  left_inv
    | Sum.inl () => by simp
    | Sum.inr (Sum.inl ⟨⟨p, q⟩, hpq, h0⟩) => by dsimp only; split_ifs <;> simp_all
    | Sum.inr (Sum.inr ⟨⟨p, q⟩, hpq, h0⟩) => by
      have hneg0 : (-p, -q) ≠ (0, 0) := fun h ↦ h0 (Prod.ext
        (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h)))
      have hnot : (-p, -q) ∉ halfLattice2D := (halfLattice2D_neg_iff h0).mp hpq
      dsimp only; split_ifs with h0'; exacts [absurd h0' hneg0, by congr 2; ext <;> simp]
  right_inv pq := by dsimp only; split_ifs with h0 hmem; exacts [h0.symm, rfl, by ext <;> simp]

private def finTwoIntEquiv : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun pq := ![pq.1, pq.2]
  invFun n := (n 0, n 1)
  left_inv pq := by cases pq; rfl
  right_inv n := by ext i; fin_cases i <;> rfl

@[simp] private lemma finTwoIntEquiv_apply (pq : ℤ × ℤ) : finTwoIntEquiv pq = ![pq.1, pq.2] := rfl

private lemma mFourier_finTwo_coe (p q : ℤ) (u v : ℝ) :
    UnitAddTorus.mFourier (![p, q] : Fin 2 → ℤ) (fun i ↦ (![u, v] i : UnitAddCircle)) =
      Complex.exp (I * (2 * Real.pi * (p * u + q * v))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma mFourierCoeff_torusLift2D_eq (hℓ : 0 < ℓ) (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) (p q : ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift2D hcont hper_y hper_z) ![p, q] =
      ((ℓ ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
          (F ky kz : ℂ) * Complex.exp (-I * (ky * p * ℓ + kz * q * ℓ)) := by
  let f := torusLift2D hcont hper_y hper_z
  rw [UnitAddTorus.mFourierCoeff_eq_integral f ![p, q] (fun _ ↦ (-1 / 2 : ℝ))]
  have hbox : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
      MeasurableEquiv.finTwoArrow ⁻¹' (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp only [mem_ofPred_eq, Fin.forall_fin_two, mem_preimage,
      MeasurableEquiv.finTwoArrow_apply, mem_prod]; norm_num
  let g_uv : ℝ × ℝ → ℂ := fun uv ↦
    UnitAddTorus.mFourier (-![p, q]) (fun i ↦ (![uv.1, uv.2] i : UnitAddCircle)) •
      f (fun i ↦ (![uv.1, uv.2] i : UnitAddCircle))
  have hrew : (fun x : Fin 2 → ℝ ↦
      UnitAddTorus.mFourier (-![p, q]) (fun i ↦ (x i : UnitAddCircle)) •
        f (fun i ↦ (x i : UnitAddCircle))) = fun x ↦ g_uv (MeasurableEquiv.finTwoArrow x) := by
    ext x; have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    simp only [g_uv, MeasurableEquiv.finTwoArrow_apply, hx]
  rw [hbox, hrew, ← MeasurableEquiv.finTwoArrow.measurableEmbedding.setIntegral_map,
    (volume_preserving_finTwoArrow ℝ).map_eq]
  have hneg : -![p, q] = ![-p, -q] := by ext i; fin_cases i <;> rfl
  have hcont_uv : Continuous g_uv := by
    simp_rw [g_uv, hneg, mFourier_finTwo_coe, smul_eq_mul, f, torusLift2D_apply_coe]
    exact (by fun_prop : Continuous fun uv : ℝ × ℝ ↦
      Complex.exp (I * (2 * Real.pi * ((-p : ℤ) * uv.1 + (-q : ℤ) * uv.2)))).mul
      (Complex.continuous_ofReal.comp (hcont.comp
        (by fun_prop :
          Continuous fun uv : ℝ × ℝ ↦ ((2 * Real.pi / ℓ) * uv.1, (2 * Real.pi / ℓ) * uv.2))))
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _
    (hcont_uv.integrableOn_Icc.mono_set ((Set.prod_mono Ioc_subset_Icc_self
      Ioc_subset_Icc_self).trans (Set.Icc_prod_Icc _ _ _ _).subset))]
  simp_rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  let c : ℝ := 2 * Real.pi / ℓ
  have hc : c ≠ 0 := by positivity
  have ha : c * (-1 / 2 : ℝ) = -Real.pi / ℓ := by dsimp [c]; ring
  have hb : c * (1 / 2 : ℝ) = Real.pi / ℓ := by dsimp [c]; ring
  have hcinv : (c⁻¹ : ℝ) = ℓ / (2 * Real.pi) := by dsimp [c]; field_simp [hℓ.ne']
  have hinner (u : ℝ) : (∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g_uv (u, v)) =
      ((ℓ / (2 * Real.pi) : ℝ) : ℂ) * ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
        (F (c * u) kz : ℂ) * Complex.exp (-I * ((c * u) * p * ℓ + kz * q * ℓ)) := by
    have hsub (v : ℝ) : g_uv (u, v) =
        (F (c * u) (c * v) : ℂ) * Complex.exp (-I * ((c * u) * p * ℓ + (c * v) * q * ℓ)) := by
      simp only [g_uv, hneg, mFourier_finTwo_coe, smul_eq_mul, f, torusLift2D_apply_coe]
      rw [mul_comm]
      congr 2; dsimp only [c]; push_cast; field_simp [hℓ.ne']; ring
    simp_rw [hsub]
    have hmul_z := intervalIntegral.integral_comp_mul_left (a := -1 / 2) (b := 1 / 2)
      (fun kz : ℝ ↦ (F (c * u) kz : ℂ) * Complex.exp (-I * ((c * u) * p * ℓ + kz * q * ℓ))) hc
    simp only [Complex.ofReal_mul] at hmul_z; rw [hmul_z, ha, hb, hcinv, Complex.real_smul]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have hmul_y := intervalIntegral.integral_comp_mul_left (a := -1 / 2) (b := 1 / 2)
    (fun ky : ℝ ↦ ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ),
      (F ky kz : ℂ) * Complex.exp (-I * (ky * p * ℓ + kz * q * ℓ))) hc
  simp only [Complex.ofReal_mul] at hmul_y
  rw [hmul_y, ha, hb, hcinv, Complex.real_smul]; push_cast; ring

private lemma fourier_re_im_coeff (hℓ : 0 < ℓ) (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) (p q : ℤ) :
    (UnitAddTorus.mFourierCoeff (torusLift2D hcont hper_y hper_z) ![p, q]).re =
      (1 / 2) * fourierCos2D ℓ F p q ∧
    (UnitAddTorus.mFourierCoeff (torusLift2D hcont hper_y hper_z) ![p, q]).im =
      -(1 / 2) * fourierSin2D ℓ F p q := by
  rw [mFourierCoeff_torusLift2D_eq hℓ hcont hper_y hper_z p q]
  let g : ℝ → ℝ → ℂ := fun ky kz ↦ (F ky kz : ℂ) * Complex.exp (-I * (ky * p * ℓ + kz * q * ℓ))
  have hg_cont : Continuous (Function.uncurry g) := (Complex.continuous_ofReal.comp hcont).mul
    (by fun_prop : Continuous fun uv : ℝ × ℝ ↦ Complex.exp (-I * (uv.1 * p * ℓ + uv.2 * q * ℓ)))
  have hint_z (ky : ℝ) : IntervalIntegrable (g ky) volume (-Real.pi / ℓ) (Real.pi / ℓ) :=
    (hg_cont.comp (Continuous.prodMk_right ky)).intervalIntegrable _ _
  have hint_y : IntervalIntegrable (fun ky ↦ ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ), g ky kz)
      volume (-Real.pi / ℓ) (Real.pi / ℓ) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hg_cont _ _).intervalIntegrable _ _
  have hexp (x θ : ℝ) : ((x : ℂ) * Complex.exp (-I * (θ : ℂ))).re = x * Real.cos θ ∧
      ((x : ℂ) * Complex.exp (-I * (θ : ℂ))).im = -(x * Real.sin θ) := by
    rw [show -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      neg_zero, sub_zero, zero_add, add_zero, zero_mul, Real.cos_neg, Real.sin_neg, mul_neg,
      and_self]
  have hre_z (ky : ℝ) : (∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ), g ky kz).re =
      ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky kz * Real.cos (ky * p * ℓ + kz * q * ℓ) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hint_z ky)]
    exact intervalIntegral.integral_congr fun kz _ ↦ by
      simpa [g] using (hexp (F ky kz) (ky * p * ℓ + kz * q * ℓ)).1
  have him_z (ky : ℝ) : (∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ), g ky kz).im =
      ∫ kz in (-Real.pi / ℓ)..(Real.pi / ℓ), -(F ky kz * Real.sin (ky * p * ℓ + kz * q * ℓ)) := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (hint_z ky)]
    exact intervalIntegral.integral_congr fun kz _ ↦ by
      simpa [g] using (hexp (F ky kz) (ky * p * ℓ + kz * q * ℓ)).2
  refine ⟨?_, ?_⟩
  · rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hint_y]
    simp_rw [Complex.reCLM_apply, hre_z]; rw [fourierCos2D_def]; ring
  · rw [Complex.im_ofReal_mul, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hint_y]
    simp_rw [Complex.imCLM_apply, him_z, intervalIntegral.integral_neg]; rw [fourierSin2D_def]; ring

private lemma fourierCosZero2D_eq_mFourierCoeff (hℓ : 0 < ℓ)
    (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) :
    (UnitAddTorus.mFourierCoeff (torusLift2D hcont hper_y hper_z) ![0, 0]).re =
      fourierCosZero2D ℓ F := by
  rw [(fourier_re_im_coeff hℓ hcont hper_y hper_z 0 0).1, fourierCosZero2D_def, fourierCos2D_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, Real.cos_zero, mul_one]; ring

private lemma fourierCos2D_neg (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (p q : ℤ) :
    fourierCos2D ℓ F (-p) (-q) = fourierCos2D ℓ F p q := by
  rw [fourierCos2D_def, fourierCos2D_def]; congr 1
  refine intervalIntegral.integral_congr fun ky' _ ↦ intervalIntegral.integral_congr fun kz' _ ↦ ?_
  rw [show ky' * (-p : ℤ) * ℓ + kz' * (-q : ℤ) * ℓ = -(ky' * p * ℓ + kz' * q * ℓ) by
    push_cast; ring, Real.cos_neg]

private lemma fourierSin2D_neg (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (p q : ℤ) :
    fourierSin2D ℓ F (-p) (-q) = -fourierSin2D ℓ F p q := by
  rw [fourierSin2D_def, fourierSin2D_def, ← mul_neg]; congr 1; rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun ky' _ ↦ ?_
  rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun kz' _ ↦ ?_
  rw [show ky' * (-p : ℤ) * ℓ + kz' * (-q : ℤ) * ℓ = -(ky' * p * ℓ + kz' * q * ℓ) by
    push_cast; ring, Real.sin_neg, mul_neg]

private lemma summable_mFourierCoeff_of_halfLattice (hℓ : 0 < ℓ)
    (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz)
    (hsumm_cos : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierCos2D ℓ F pq.1.1 pq.1.2))
    (hsumm_sin : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierSin2D ℓ F pq.1.1 pq.1.2)) :
    Summable (UnitAddTorus.mFourierCoeff (torusLift2D hcont hper_y hper_z)) := by
  let f := torusLift2D hcont hper_y hper_z
  let E := equivHalfLattice2D.trans finTwoIntEquiv
  rw [← E.summable_iff]
  have hc_eq (p q : ℤ) : UnitAddTorus.mFourierCoeff f ![p, q] =
      (1 / 2 : ℂ) * (fourierCos2D ℓ F p q : ℂ) -
        ((1 / 2 : ℂ) * I) * (fourierSin2D ℓ F p q : ℂ) := by
    have hri := fourier_re_im_coeff hℓ hcont hper_y hper_z p q
    rw [← Complex.re_add_im (UnitAddTorus.mFourierCoeff f ![p, q]), hri.1, hri.2]; push_cast; ring
  have hcosC := (Complex.summable_ofReal.mpr hsumm_cos).mul_left (1 / 2 : ℂ)
  have hsinC := (Complex.summable_ofReal.mpr hsumm_sin).mul_left ((1 / 2 : ℂ) * I)
  have hpos : Summable (fun pq ↦ (UnitAddTorus.mFourierCoeff f ∘ E) (Sum.inr (Sum.inl pq))) :=
    (hcosC.sub hsinC).congr fun pq ↦ (hc_eq pq.1.1 pq.1.2).symm
  have hneg : Summable (fun pq ↦ (UnitAddTorus.mFourierCoeff f ∘ E) (Sum.inr (Sum.inr pq))) :=
    (hcosC.add hsinC).congr fun pq ↦ by
      change _ = UnitAddTorus.mFourierCoeff f ![-pq.1.1, -pq.1.2]
      rw [hc_eq (-pq.1.1) (-pq.1.2), fourierCos2D_neg, fourierSin2D_neg]; push_cast; ring
  exact ((hasSum_unique (f := fun u : Unit ↦
    (UnitAddTorus.mFourierCoeff f ∘ E) (Sum.inl u))).sum (hpos.hasSum.sum hneg.hasSum)).summable

private lemma paired_mode_re_eq (hℓ : 0 < ℓ) (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz) (ky kz : ℝ) (p q : ℤ) :
    (UnitAddTorus.mFourierCoeff (torusLift2D hcont hper_y hper_z) ![p, q] •
        UnitAddTorus.mFourier ![p, q]
          (fun i ↦ (![(ℓ / (2 * Real.pi)) * ky, (ℓ / (2 * Real.pi)) * kz] i : UnitAddCircle)) +
      UnitAddTorus.mFourierCoeff (torusLift2D hcont hper_y hper_z) ![-p, -q] •
        UnitAddTorus.mFourier ![-p, -q]
          (fun i ↦ (![(ℓ / (2 * Real.pi)) * ky, (ℓ / (2 * Real.pi)) * kz] i : UnitAddCircle))).re =
    fourierCos2D ℓ F p q * Real.cos (ky * p * ℓ + kz * q * ℓ) +
      fourierSin2D ℓ F p q * Real.sin (ky * p * ℓ + kz * q * ℓ) := by
  have h1 := fourier_re_im_coeff hℓ hcont hper_y hper_z p q
  have h2 := fourier_re_im_coeff hℓ hcont hper_y hper_z (-p) (-q)
  have hneg_vec : (![-p, -q] : Fin 2 → ℤ) = -![p, q] := by ext i; fin_cases i <;> rfl
  rw [hneg_vec, UnitAddTorus.mFourier_neg]
  set w := UnitAddTorus.mFourier (![p, q] : Fin 2 → ℤ)
    (fun i ↦ (![(ℓ / (2 * Real.pi)) * ky, (ℓ / (2 * Real.pi)) * kz] i : UnitAddCircle))
  have hw : w = (Real.cos (ky * p * ℓ + kz * q * ℓ) : ℂ) +
      (Real.sin (ky * p * ℓ + kz * q * ℓ) : ℂ) * I := by
    dsimp only [w]; rw [mFourier_finTwo_coe]
    have ha : 2 * Real.pi * ((p : ℝ) * ((ℓ / (2 * Real.pi)) * ky) +
        (q : ℝ) * ((ℓ / (2 * Real.pi)) * kz)) = ky * p * ℓ + kz * q * ℓ := by field_simp [hℓ.ne']
    rw [show (2 * ↑Real.pi * (↑p * ↑((ℓ / (2 * Real.pi)) * ky) +
      ↑q * ↑((ℓ / (2 * Real.pi)) * kz)) : ℂ) = ((ky * p * ℓ + kz * q * ℓ : ℝ) : ℂ) by
      rw [← ha]; push_cast; rfl, mul_comm I, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, ← hneg_vec, h1.1, h1.2, h2.1, h2.2,
    fourierCos2D_neg, fourierSin2D_neg, hw, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im]; ring

private lemma hasSum_pair_halfLattice {α : Type*} (e : Unit ⊕ α ⊕ α ≃ ℤ × ℤ)
    (he0 : e (Sum.inl ()) = (0, 0)) (term : ℤ × ℤ → ℂ) (S : ℂ) (hsum : HasSum term S) :
    HasSum (fun a : α ↦ term (e (Sum.inr (Sum.inl a))) + term (e (Sum.inr (Sum.inr a))))
      (S - term (0, 0)) := by
  have hsum_split : HasSum (term ∘ e) S := e.hasSum_iff.mpr hsum
  have hsumm_inr : Summable ((term ∘ e) ∘ Sum.inr) :=
    hsum_split.summable.comp_injective Sum.inr_injective
  have hpos : Summable (fun a : α ↦ term (e (Sum.inr (Sum.inl a)))) :=
    hsumm_inr.comp_injective Sum.inl_injective
  have hneg : Summable (fun a : α ↦ term (e (Sum.inr (Sum.inr a)))) :=
    hsumm_inr.comp_injective Sum.inr_injective
  have htsum_eq : S = term (0, 0) + ((∑' a : α, term (e (Sum.inr (Sum.inl a)))) +
      (∑' a : α, term (e (Sum.inr (Sum.inr a))))) := by
    rw [← hsum_split.tsum_eq,
      Summable.tsum_sum (hsum_split.summable.comp_injective Sum.inl_injective) hsumm_inr,
      Summable.tsum_sum hpos hneg,
      (hasSum_unique (f := fun x : Unit ↦ (term ∘ e) (Sum.inl x))).tsum_eq]
    simp only [Function.comp_apply, he0]
  simpa [eq_sub_of_add_eq' htsum_eq.symm] using hpos.hasSum.add hneg.hasSum

end FourierHelpers

/-- Pointwise 2D trigonometric Fourier expansion over the half-lattice $\Omega \setminus \{(0,0)\}$
for any continuous $2\pi/\ell$-periodic function $F : \mathbb{R}^2 \to \mathbb{R}$ whose
half-lattice cosine and sine coefficients are summable. -/
theorem hasSum_fourier2D_of_summable (ℓ : ℝ) (F : ℝ → ℝ → ℝ) (hℓ : 0 < ℓ)
    (hcont : Continuous (Function.uncurry F))
    (hper_y : ∀ ky kz, F (ky + 2 * Real.pi / ℓ) kz = F ky kz)
    (hper_z : ∀ ky kz, F ky (kz + 2 * Real.pi / ℓ) = F ky kz)
    (hsumm_cos : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierCos2D ℓ F pq.1.1 pq.1.2))
    (hsumm_sin : Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierSin2D ℓ F pq.1.1 pq.1.2))
    (ky kz : ℝ) :
    HasSum (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierCos2D ℓ F pq.1.1 pq.1.2 * Real.cos (ky * pq.1.1 * ℓ + kz * pq.1.2 * ℓ) +
        fourierSin2D ℓ F pq.1.1 pq.1.2 * Real.sin (ky * pq.1.1 * ℓ + kz * pq.1.2 * ℓ))
      (F ky kz - fourierCosZero2D ℓ F) := by
  have hsumm := summable_mFourierCoeff_of_halfLattice hℓ hcont hper_y hper_z hsumm_cos hsumm_sin
  let f := torusLift2D hcont hper_y hper_z
  let x : UnitAddTorus (Fin 2) :=
    fun i ↦ (![(ℓ / (2 * Real.pi)) * ky, (ℓ / (2 * Real.pi)) * kz] i : UnitAddCircle)
  have hsum_pair := finTwoIntEquiv.hasSum_iff.mpr
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumm x)
  have hsum_re := Complex.reCLM.hasSum (hasSum_pair_halfLattice equivHalfLattice2D rfl
    (fun pq : ℤ × ℤ ↦
      UnitAddTorus.mFourierCoeff f ![pq.1, pq.2] • UnitAddTorus.mFourier ![pq.1, pq.2] x)
    (f x) hsum_pair)
  have hfx : (f x).re = F ky kz := by
    dsimp only [f, x]; rw [torusLift2D_apply_coe, Complex.ofReal_re]
    congr 1 <;> field_simp [hℓ.ne']
  have h0 : UnitAddTorus.mFourier (![0, 0] : Fin 2 → ℤ) x = 1 := by simp [UnitAddTorus.mFourier]
  have h00 : (UnitAddTorus.mFourierCoeff f ![0, 0]).re = fourierCosZero2D ℓ F :=
    fourierCosZero2D_eq_mFourierCoeff hℓ hcont hper_y hper_z
  simp only [Complex.reCLM_apply, map_sub, smul_eq_mul, h0, mul_one, hfx, h00] at hsum_re
  exact hsum_re.congr_fun fun pq ↦
    (paired_mode_re_eq hℓ hcont hper_y hper_z ky kz pq.1.1 pq.1.2).symm

end FourierExpansion2D

section PoissonFourier2D

/-- Tensor-product 2D Poisson reactance $F(k_y, k_z) = \frac{3}{5 - 4\cos(k_y \ell)} \cdot
\frac{3}{5 - 4\cos(k_z \ell)}$ at radius $r = 1/2$. -/
noncomputable def poissonReactance2D (ℓ ky kz : ℝ) : ℝ :=
  (3 / (5 - 4 * Real.cos (ky * ℓ))) * (3 / (5 - 4 * Real.cos (kz * ℓ)))

lemma poissonReactance2D_def (ℓ ky kz : ℝ) :
    poissonReactance2D ℓ ky kz =
      (3 / (5 - 4 * Real.cos (ky * ℓ))) * (3 / (5 - 4 * Real.cos (kz * ℓ))) := by rfl

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun | Sum.inl m => Int.ofNat m | Sum.inr m => Int.negSucc m
  invFun | Int.ofNat m => Sum.inl m | Int.negSucc m => Sum.inr m
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv n := by rcases n with _ | _ <;> rfl

private lemma summable_inv_two_pow_natAbs : Summable (fun n : ℤ ↦ (2⁻¹ : ℝ) ^ n.natAbs) := by
  rw [← natSumNatEquivInt.summable_iff]
  have hg := hasSum_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  exact (hg.sum ((hg.mul_left (2⁻¹ : ℝ)).congr_fun fun m ↦ pow_succ' _ _)).summable

private lemma tsum_poisson1D (θ : ℝ) :
    (∑' n : ℤ, (((2⁻¹ : ℝ) ^ n.natAbs : ℝ) : ℂ) * Complex.exp (I * ((n : ℂ) * (θ : ℂ)))) =
      ((3 / (5 - 4 * Real.cos θ) : ℝ) : ℂ) := by
  let term : ℤ → ℂ := fun n ↦
    (((2⁻¹ : ℝ) ^ n.natAbs : ℝ) : ℂ) * Complex.exp (I * ((n : ℂ) * (θ : ℂ)))
  set w : ℂ := Complex.exp (I * (θ : ℂ))
  set winv : ℂ := Complex.exp (-I * (θ : ℂ))
  have hnorm (φ : ℝ) : ‖(2⁻¹ : ℂ) * Complex.exp (I * (φ : ℂ))‖ < 1 := by
    rw [norm_mul, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num), mul_comm I, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hw_norm : ‖(2⁻¹ : ℂ) * w‖ < 1 := hnorm θ
  have hwinv_norm : ‖(2⁻¹ : ℂ) * winv‖ < 1 := by
    simpa [winv, neg_mul] using hnorm (-θ)
  have hpos : HasSum (fun m : ℕ ↦ term (natSumNatEquivInt (Sum.inl m))) (1 - (2⁻¹ : ℂ) * w)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hw_norm).congr_fun fun m ↦ by
      change (((2⁻¹ : ℝ) ^ m : ℝ) : ℂ) * Complex.exp (I * ((m : ℂ) * (θ : ℂ))) =
        ((2⁻¹ : ℂ) * w) ^ m
      dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hneg : HasSum (fun m : ℕ ↦ term (natSumNatEquivInt (Sum.inr m)))
      (((2⁻¹ : ℂ) * winv) * (1 - (2⁻¹ : ℂ) * winv)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one hwinv_norm).mul_left ((2⁻¹ : ℂ) * winv)).congr_fun fun m ↦ by
      change (((2⁻¹ : ℝ) ^ (m + 1) : ℝ) : ℂ) *
        Complex.exp (I * ((Int.negSucc m : ℂ) * (θ : ℂ))) =
        ((2⁻¹ : ℂ) * winv) * ((2⁻¹ : ℂ) * winv) ^ m
      have hns : (Int.negSucc m : ℂ) = -((m : ℂ) + 1) := by push_cast; rfl
      dsimp only [winv]; rw [hns, ← pow_succ', mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  change (∑' n : ℤ, term n) = _
  rw [((natSumNatEquivInt.hasSum_iff (f := term)).mp (hpos.sum hneg)).tsum_eq]
  have hd1 : 1 - (2⁻¹ : ℂ) * w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hw_norm; exact lt_irrefl 1 hw_norm
  have hd2 : 1 - (2⁻¹ : ℂ) * winv ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hwinv_norm; exact lt_irrefl 1 hwinv_norm
  have hd1' : 2 - w ≠ 0 := fun h ↦ hd1 (by linear_combination (2⁻¹ : ℂ) * h)
  have hd2' : 2 - winv ≠ 0 := fun h ↦ hd2 (by linear_combination (2⁻¹ : ℂ) * h)
  have hww : w * winv = 1 := by
    dsimp [w, winv]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hwcos : w + winv = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; dsimp [w, winv]
    rw [show (θ : ℂ) * I = I * (θ : ℂ) by ring, show -(θ : ℂ) * I = -I * (θ : ℂ) by ring]; ring
  have hcomb : (1 - (2⁻¹ : ℂ) * w)⁻¹ + ((2⁻¹ : ℂ) * winv) * (1 - (2⁻¹ : ℂ) * winv)⁻¹ =
      (4 - w * winv) / ((2 - w) * (2 - winv)) := by
    field_simp [hd1, hd2, hd1', hd2']
    ring
  have hnum : (4 : ℂ) - w * winv = 3 := by rw [hww]; norm_num
  have hden_eq : (2 - w) * (2 - winv) = 5 - 4 * (Real.cos θ : ℂ) := by
    linear_combination -2 * hwcos + hww
  rw [hcomb, hnum, hden_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Joint continuity of `poissonReactance2D ℓ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_poissonReactance2D (ℓ : ℝ) :
    Continuous (Function.uncurry (poissonReactance2D ℓ)) := by
  have hsub (x : ℝ) : 5 - 4 * Real.cos (x * ℓ) ≠ 0 := by linarith [Real.cos_le_one (x * ℓ)]
  have hrew : Function.uncurry (poissonReactance2D ℓ) = fun p : ℝ × ℝ ↦
      (3 / (5 - 4 * Real.cos (p.1 * ℓ))) * (3 / (5 - 4 * Real.cos (p.2 * ℓ))) := by
    ext ⟨ky, kz⟩; exact poissonReactance2D_def ℓ ky kz
  rw [hrew]
  exact Continuous.mul (continuous_const.div (by fun_prop) fun p ↦ hsub p.1)
    (continuous_const.div (by fun_prop) fun p ↦ hsub p.2)

/-- Periodicity of `poissonReactance2D ℓ` in $k_y$ with period $2\pi/\ell$ when $\ell \neq 0$. -/
theorem periodic_poissonReactance2D_y {ℓ : ℝ} (hℓ : ℓ ≠ 0) (ky kz : ℝ) :
    poissonReactance2D ℓ (ky + 2 * Real.pi / ℓ) kz = poissonReactance2D ℓ ky kz := by
  rw [poissonReactance2D_def, poissonReactance2D_def,
    show (ky + 2 * Real.pi / ℓ) * ℓ = ky * ℓ + 2 * Real.pi by field_simp [hℓ], Real.cos_add_two_pi]

/-- Periodicity of `poissonReactance2D ℓ` in $k_z$ with period $2\pi/\ell$ when $\ell \neq 0$. -/
theorem periodic_poissonReactance2D_z {ℓ : ℝ} (hℓ : ℓ ≠ 0) (ky kz : ℝ) :
    poissonReactance2D ℓ ky (kz + 2 * Real.pi / ℓ) = poissonReactance2D ℓ ky kz := by
  rw [poissonReactance2D_def, poissonReactance2D_def,
    show (kz + 2 * Real.pi / ℓ) * ℓ = kz * ℓ + 2 * Real.pi by field_simp [hℓ], Real.cos_add_two_pi]

/-- Exact 2D Fourier coefficients of `poissonReactance2D ℓ` for $\ell > 0$:
$a_{0,0} = 1$, $a_{p,q} = 2 \cdot 2^{-(|p| + |q|)}$, and $b_{p,q} = 0$ on $\mathbb{Z}^2$. -/
theorem fourier_poissonReactance2D {ℓ : ℝ} (hℓ : 0 < ℓ) :
    fourierCosZero2D ℓ (poissonReactance2D ℓ) = 1 ∧
    (∀ p q : ℤ,
      fourierCos2D ℓ (poissonReactance2D ℓ) p q = 2 * (2⁻¹ : ℝ) ^ (p.natAbs + q.natAbs)) ∧
    (∀ p q : ℤ, fourierSin2D ℓ (poissonReactance2D ℓ) p q = 0) := by
  have hcont := continuous_poissonReactance2D ℓ
  have hpy := periodic_poissonReactance2D_y hℓ.ne'
  have hpz := periodic_poissonReactance2D_z hℓ.ne'
  let f := torusLift2D hcont hpy hpz
  let c : (Fin 2 → ℤ) → ℂ := fun n ↦ (((2⁻¹ : ℝ) ^ ((n 0).natAbs + (n 1).natAbs) : ℝ) : ℂ)
  have hsumm1 : Summable (fun n : ℤ ↦ ‖(2⁻¹ : ℝ) ^ n.natAbs‖) :=
    summable_inv_two_pow_natAbs.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hc : Summable (fun n : Fin 2 → ℤ ↦ ‖c n‖) :=
    finTwoIntEquiv.summable_iff.mp <|
      (summable_mul_of_summable_norm hsumm1 hsumm1).congr fun pq ↦ by
        dsimp only [c, Function.comp_apply]
        rw [finTwoIntEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          Complex.norm_of_nonneg (by positivity), pow_add]
  have hf_eq : (⇑f : UnitAddTorus (Fin 2) → ℂ) =
      fun z ↦ ∑' n : Fin 2 → ℤ, c n • UnitAddTorus.mFourier n z := funext fun z ↦ by
    rcases QuotientAddGroup.mk_surjective (z 0) with ⟨u, hu⟩
    rcases QuotientAddGroup.mk_surjective (z 1) with ⟨v, hv⟩
    have hz : z = fun i ↦ (![u, v] i : UnitAddCircle) := by
      ext i; fin_cases i <;> simp [← hu, ← hv]
    rw [hz, ← finTwoIntEquiv.tsum_eq]
    let t1 (θ : ℝ) (n : ℤ) : ℂ :=
      (((2⁻¹ : ℝ) ^ n.natAbs : ℝ) : ℂ) * Complex.exp (I * ((n : ℂ) * (θ : ℂ)))
    have ht1 (θ : ℝ) : Summable (fun n : ℤ ↦ ‖t1 θ n‖) :=
      summable_inv_two_pow_natAbs.congr fun n ↦ by
        simp only [t1, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ _),
          show I * ((n : ℂ) * (θ : ℂ)) = (((n : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hterm_eq : (fun pq : ℤ × ℤ ↦ c (finTwoIntEquiv pq) •
        UnitAddTorus.mFourier (finTwoIntEquiv pq) (fun i ↦ (![u, v] i : UnitAddCircle))) =
        fun pq : ℤ × ℤ ↦ t1 (2 * Real.pi * u) pq.1 * t1 (2 * Real.pi * v) pq.2 :=
      funext fun pq ↦ by
        dsimp only [c, t1]
        rw [finTwoIntEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          smul_eq_mul, mFourier_finTwo_coe, pow_add, Complex.ofReal_mul,
          show Complex.exp (I * (2 * ↑Real.pi * (↑pq.1 * ↑u + ↑pq.2 * ↑v))) =
            Complex.exp (I * (↑pq.1 * ↑(2 * Real.pi * u))) *
              Complex.exp (I * (↑pq.2 * ↑(2 * Real.pi * v))) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]
        ring
    rw [hterm_eq, ← tsum_mul_tsum_of_summable_norm (ht1 _) (ht1 _),
      tsum_poisson1D (2 * Real.pi * u), tsum_poisson1D (2 * Real.pi * v)]
    dsimp only [f]; rw [torusLift2D_apply_coe, poissonReactance2D_def,
      show (2 * Real.pi / ℓ) * u * ℓ = 2 * Real.pi * u by field_simp [hℓ.ne'],
      show (2 * Real.pi / ℓ) * v * ℓ = 2 * Real.pi * v by field_simp [hℓ.ne'], Complex.ofReal_mul]
  have hcoeff (p q : ℤ) : UnitAddTorus.mFourierCoeff f ![p, q] =
      (((2⁻¹ : ℝ) ^ (p.natAbs + q.natAbs) : ℝ) : ℂ) := by
    have hm := TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hc ![p, q]
    rw [← hf_eq] at hm; simpa [c] using hm
  refine ⟨?_, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · rw [← fourierCosZero2D_eq_mFourierCoeff hℓ hcont hpy hpz, hcoeff 0 0]; simp
  · have hre := (fourier_re_im_coeff hℓ hcont hpy hpz p q).1
    rw [hcoeff p q, Complex.ofReal_re] at hre; linarith
  · have him := (fourier_re_im_coeff hℓ hcont hpy hpz p q).2
    rw [hcoeff p q, Complex.ofReal_im] at him; linarith

/-- Summability of the half-lattice cosine Fourier coefficients of `poissonReactance2D ℓ`. -/
theorem summable_fourierCos2D_poissonReactance2D {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Summable (fun pq : {pq : ℤ × ℤ // pq ∈ halfLattice2D \ {(0, 0)}} ↦
      fourierCos2D ℓ (poissonReactance2D ℓ) pq.1.1 pq.1.2) := by
  have hcos := (fourier_poissonReactance2D hℓ).2.1
  have hsumm1 : Summable (fun n : ℤ ↦ ‖(2⁻¹ : ℝ) ^ n.natAbs‖) :=
    summable_inv_two_pow_natAbs.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hsumm2D : Summable (fun pq : ℤ × ℤ ↦ 2 * (2⁻¹ : ℝ) ^ (pq.1.natAbs + pq.2.natAbs)) :=
    ((summable_mul_of_summable_norm hsumm1 hsumm1).mul_left 2).congr fun _ ↦ by rw [pow_add]
  exact (hsumm2D.comp_injective Subtype.val_injective).congr fun pq ↦ by
    rw [Function.comp_apply, hcos]

end PoissonFourier2D

end Papers.arxiv_2606_23645
