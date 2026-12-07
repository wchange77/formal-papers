module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2106_16078.MomentDynamics

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Polynomial Zero Sets and Generic Full-Row-Rank Excitation of Controllable Systems

This module formalizes the polynomial zero-set dichotomy (Appendix A, Lemma `lem:polynomial`)
and the general controllable-LTI state-input excitation theorem underlying Propositions 3 and 4
(Section 3.2 and Appendices A–B) of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson,
and Tyler Summers, *Identification of Linear Systems with Multiplicative Noise from Multiple
Trajectory Data*, arXiv:2106.16078v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_16078.mvPolynomial_zeroSet_volume_eq_zero`,
  `Papers.arxiv_2106_16078.mvPolynomial_eval_ae_ne_zero`,
  `Papers.arxiv_2106_16078.mvPolynomial_zeroSet_volume_eq_zero_of_fintype`,
  `Papers.arxiv_2106_16078.mvPolynomial_eval_ae_ne_zero_of_fintype`,
  `Papers.arxiv_2106_16078.lemma_polynomial_dichotomy`:
  the Lebesgue measure of the zero set of a nonzero real multivariate polynomial is zero, and
  every real multivariate polynomial function is either identically zero or nonzero almost
  everywhere.
- `Papers.arxiv_2106_16078.volume_preserving_curry_symm`,
  `Papers.arxiv_2106_16078.volume_preserving_curry`,
  `Papers.arxiv_2106_16078.ae_isUnit_mul_transpose_of_mvPolynomial`:
  currying preserves product Lebesgue measure, and any matrix-valued polynomial map whose dual
  Gram matrix `M x * (M x)ᵀ` is invertible at one point has full row rank and invertible dual
  Gram matrix Lebesgue-almost everywhere.
- `Papers.arxiv_2106_16078.stateInputMatrix`,
  `Papers.arxiv_2106_16078.stateInputMatrix_def`,
  `Papers.arxiv_2106_16078.stateInputMatrix_apply_inl`,
  `Papers.arxiv_2106_16078.stateInputMatrix_apply_inr`,
  `Papers.arxiv_2106_16078.stateInputMatrix_apply_inl_firstMoment`,
  `Papers.arxiv_2106_16078.stateInputMatrix_eq_zero_control_add_smul`:
  stacked state-input trajectory design matrix `[x_{ℓ-1} ⋯ x_0; u_{ℓ-1} ⋯ u_0]` for arbitrary
  finite state/input index types and its superposition identity.
- `Papers.arxiv_2106_16078.exists_linearIndependent_controlTrajectory`,
  `Papers.arxiv_2106_16078.exists_isUnit_stateInputMatrix_mul_transpose_of_zero`,
  `Papers.arxiv_2106_16078.exists_isUnit_stateInputMatrix_mul_transpose`,
  `Papers.arxiv_2106_16078.exists_mvPolynomial_controlTrajectory`,
  `Papers.arxiv_2106_16078.ae_isUnit_stateInputMatrix_mul_transpose`:
  greedy Krylov basis construction for controllable `(A, B)`, existence of a full-row-rank
  exciting input sequence for zero and arbitrary initial states at horizon `ℓ ≥ |α| + |β|`,
  polynomiality of trajectory entries, and generic (Lebesgue-a.e.) invertibility of `Z * Zᵀ` and
  full row rank of `Z`.

## Source correspondence

- Appendix A, Lemma (`lem:polynomial`, lines 1210–1212): `mvPolynomial_zeroSet_volume_eq_zero`,
  `mvPolynomial_eval_ae_ne_zero`, `lemma_polynomial_dichotomy`,
  `mvPolynomial_eval_ae_ne_zero_of_fintype`.
- Appendix A (`appen:pf_thm:as_Z_fullrank`, lines 1217–1257) and Appendix B
  (`appen:pf_thm:as_D_fullrank`, lines 1265–1276): `stateInputMatrix`,
  `exists_linearIndependent_controlTrajectory`,
  `exists_isUnit_stateInputMatrix_mul_transpose_of_zero`,
  `exists_isUnit_stateInputMatrix_mul_transpose`, `ae_isUnit_mul_transpose_of_mvPolynomial`,
  `ae_isUnit_stateInputMatrix_mul_transpose`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16078

open Matrix MeasureTheory

/-! ### Section 1: Zero Sets of Real Multivariate Polynomials (Appendix A, `lem:polynomial`) -/

private theorem eval_map_finSuccEquiv {d : ℕ} (p : MvPolynomial (Fin (d + 1)) ℝ)
    (t : ℝ) (y : Fin d → ℝ) :
    Polynomial.eval t ((MvPolynomial.finSuccEquiv ℝ d p).map (MvPolynomial.eval y)) =
      MvPolynomial.eval (Fin.cases t y) p := by
  have h1 :
      Polynomial.eval t ((MvPolynomial.finSuccEquiv ℝ d p).map (MvPolynomial.eval y)) =
        (MvPolynomial.eval y)
          (Polynomial.eval (MvPolynomial.C t) (MvPolynomial.finSuccEquiv ℝ d p)) := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (MvPolynomial.eval y) t (MvPolynomial.finSuccEquiv ℝ d p) =
      (MvPolynomial.eval y)
        (Polynomial.eval₂ (RingHom.id _) (MvPolynomial.C t) (MvPolynomial.finSuccEquiv ℝ d p))
    rw [Polynomial.hom_eval₂]
    simp
  rw [h1, MvPolynomial.eval_polynomial_eval_finSuccEquiv, MvPolynomial.eval_C]

/-- The zero set of any nonzero multivariate real polynomial in `d` variables has `d`-dimensional
Lebesgue measure zero. -/
theorem mvPolynomial_zeroSet_volume_eq_zero {d : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) :
    volume {x : Fin d → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  induction d with
  | zero =>
    have heval0 : ∀ q : MvPolynomial (Fin 0) ℝ, MvPolynomial.eval Fin.elim0 q = q.coeff 0 := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.coeff_C]
      | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X q₁ i _ => exact i.elim0
    have hconst : MvPolynomial.eval Fin.elim0 p ≠ 0 := by
      intro h0
      apply hp
      have heq : MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0) p = 0 := by
        simpa [MvPolynomial.isEmptyAlgEquiv_apply, heval0 p] using h0
      exact (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).injective (by simpa using heq)
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      change MvPolynomial.eval x p ≠ 0
      rwa [Subsingleton.elim x Fin.elim0]
    rw [hempty, measure_empty]
  | succ d ih =>
    set q : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d p
    have hq : q ≠ 0 := fun h0 ↦
      hp ((MvPolynomial.finSuccEquiv ℝ d).injective (by simpa [q] using h0))
    have hnull : volume {y : Fin d → ℝ | MvPolynomial.eval y q.leadingCoeff = 0} = 0 :=
      ih (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hae_lead : ∀ᵐ y : Fin d → ℝ ∂volume, MvPolynomial.eval y q.leadingCoeff ≠ 0 := by
      rw [ae_iff]
      simpa using hnull
    set S : Set (Fin (d + 1) → ℝ) := {x | MvPolynomial.eval x p = 0}
    have hS_meas : MeasurableSet S :=
      (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).measurableSet
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]
      exact (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have hpre_meas : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS_meas
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hpre_meas]
    have hslice_zero :
        (fun y : Fin d → ℝ ↦ volume ((fun t : ℝ ↦ (t, y)) ⁻¹' (e.symm ⁻¹' S))) =ᵐ[volume]
          fun _ ↦ 0 := by
      filter_upwards [hae_lead] with y hy
      set r : Polynomial ℝ := q.map (MvPolynomial.eval y)
      have hr : r ≠ 0 := by
        intro h0
        have hc : r.coeff q.natDegree = 0 := by simp [h0]
        rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hc
        exact hy hc
      have hsub : (fun t : ℝ ↦ (t, y)) ⁻¹' (e.symm ⁻¹' S) ⊆ (r.roots.toFinset : Set ℝ) := by
        intro t ht
        change MvPolynomial.eval (e.symm (t, y)) p = 0 at ht
        have he_eq : e.symm (t, y) = Fin.cases t y := by
          funext i
          refine Fin.cases (by simp [e]) (fun j ↦ by simp [e]) i
        rw [he_eq, ← eval_map_finSuccEquiv p t y] at ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr).mpr ht))
      exact measure_mono_null hsub ((Finset.finite_toSet _).countable.measure_zero volume)
    rw [lintegral_congr_ae hslice_zero, lintegral_zero]

/-- Any nonzero multivariate real polynomial in `d` variables is nonzero Lebesgue-almost
everywhere. -/
theorem mvPolynomial_eval_ae_ne_zero {d : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) :
    ∀ᵐ x : Fin d → ℝ ∂volume, MvPolynomial.eval x p ≠ 0 := by
  rw [ae_iff]
  simpa using mvPolynomial_zeroSet_volume_eq_zero hp

/-- Appendix A, Lemma (`lem:polynomial`): every real polynomial function on `ℝ^d` is either
identically zero or nonzero Lebesgue-almost everywhere. -/
theorem lemma_polynomial_dichotomy {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    (∀ x : Fin d → ℝ, MvPolynomial.eval x p = 0) ∨
      (∀ᵐ x : Fin d → ℝ ∂volume, MvPolynomial.eval x p ≠ 0) := by
  by_cases hp : p = 0
  · exact Or.inl fun x ↦ by simp [hp]
  · exact Or.inr (mvPolynomial_eval_ae_ne_zero hp)

/-- The zero set of a nonzero multivariate real polynomial indexed by any finite type `ι` has
Lebesgue measure zero. -/
theorem mvPolynomial_zeroSet_volume_eq_zero_of_fintype {ι : Type*} [Fintype ι]
    {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    volume {x : ι → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set q : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename e p
  have hq : q ≠ 0 := fun h0 ↦
    hp ((MvPolynomial.renameEquiv ℝ e).injective (by simpa [q] using h0))
  let φ : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  have hmp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  have hS_meas : MeasurableSet {x : ι → ℝ | MvPolynomial.eval x p = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).measurableSet
  rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
  have hpre :
      φ ⁻¹' {x : ι → ℝ | MvPolynomial.eval x p = 0} =
        {y : Fin (Fintype.card ι) → ℝ | MvPolynomial.eval y q = 0} := by
    ext y
    change MvPolynomial.eval (φ y) p = 0 ↔ MvPolynomial.eval y (MvPolynomial.rename e p) = 0
    rw [MvPolynomial.eval_rename]
    have hcomp : φ y = y ∘ e := by
      funext i
      simp [φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rw [hcomp]
  rw [hpre]
  exact mvPolynomial_zeroSet_volume_eq_zero hq

/-- Any nonzero multivariate real polynomial indexed by a finite type `ι` is nonzero
Lebesgue-almost everywhere on `ι → ℝ`. -/
theorem mvPolynomial_eval_ae_ne_zero_of_fintype {ι : Type*} [Fintype ι]
    {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    ∀ᵐ x : ι → ℝ ∂volume, MvPolynomial.eval x p ≠ 0 := by
  rw [ae_iff]
  simpa using mvPolynomial_zeroSet_volume_eq_zero_of_fintype hp

/-! ### Section 2: Currying Volume Preservation and Polynomial-Entry Matrices -/

/-- Uncurrying `(ι → κ → ℝ) ≃ᵐ (ι × κ → ℝ)` preserves product Lebesgue measure. -/
theorem volume_preserving_curry_symm (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm volume volume := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hpre :
      (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : ι ↦ Set.univ.pi fun k : κ ↦ s (i, k) := by
    ext u
    simp [Set.mem_pi, MeasurableEquiv.curry, Equiv.curry]
  rw [hpre]
  change Measure.pi (fun _ : ι ↦ (volume : Measure (κ → ℝ))) _ = _
  rw [Measure.pi_pi]
  simp_rw [show (volume : Measure (κ → ℝ)) = Measure.pi (fun _ : κ ↦ (volume : Measure ℝ))
    from rfl, Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ ↦ volume (s p))).symm

/-- Currying `(ι × κ → ℝ) ≃ᵐ (ι → κ → ℝ)` preserves product Lebesgue measure. -/
theorem volume_preserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) volume volume :=
  (volume_preserving_curry_symm ι κ).symm

/-- If a matrix-valued map `M : (ι → ℝ) → Matrix r c ℝ` has multivariate polynomial entries and
its dual Gram matrix `M x₀ * (M x₀)ᵀ` is invertible at some point `x₀`, then `M x * (M x)ᵀ` is
invertible and `M x` has full row rank `Fintype.card r` for Lebesgue-almost all `x : ι → ℝ`. -/
theorem ae_isUnit_mul_transpose_of_mvPolynomial {ι r c : Type*}
    [Fintype ι] [Fintype r] [DecidableEq r] [Fintype c]
    (M : (ι → ℝ) → Matrix r c ℝ)
    (hpoly : ∀ i j, ∃ p : MvPolynomial ι ℝ, ∀ x, M x i j = MvPolynomial.eval x p)
    (hex : ∃ x₀ : ι → ℝ, IsUnit (M x₀ * (M x₀)ᵀ)) :
    ∀ᵐ x : ι → ℝ ∂volume,
      IsUnit (M x * (M x)ᵀ) ∧ (M x).rank = Fintype.card r := by
  choose P hP using hpoly
  let PM : Matrix r c (MvPolynomial ι ℝ) := Matrix.of P
  let Q : MvPolynomial ι ℝ := (PM * PMᵀ).det
  have heval : ∀ x : ι → ℝ, MvPolynomial.eval x Q = (M x * (M x)ᵀ).det := by
    intro x
    have hmul : (PM * PMᵀ).map (MvPolynomial.eval x) = M x * (M x)ᵀ := by
      ext i j
      rw [Matrix.map_apply, RingHom.map_matrix_mul]
      have hmap : PM.map (MvPolynomial.eval x) = M x := by
        ext a b; exact (hP a b x).symm
      have htr : PMᵀ.map (MvPolynomial.eval x) = (M x)ᵀ := by
        ext a b; exact (hP b a x).symm
      rw [hmap, htr]
    rw [show Q = (PM * PMᵀ).det from rfl, RingHom.map_det]
    change ((PM * PMᵀ).map (MvPolynomial.eval x)).det = (M x * (M x)ᵀ).det
    rw [hmul]
  obtain ⟨x₀, hx₀⟩ := hex
  have hQ : Q ≠ 0 := fun h0 ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp hx₀).ne_zero (by rw [← heval x₀, h0, map_zero])
  filter_upwards [mvPolynomial_eval_ae_ne_zero_of_fintype hQ] with x hx
  rw [heval x] at hx
  have hu : IsUnit (M x * (M x)ᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hx)
  refine ⟨hu, ?_⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (M x)] at hu
  exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card (M x)).mp hu

/-! ### Section 3: State-Input Design Matrix and Controllable-LTI Excitation -/

/-- Stacked state-input trajectory design matrix
`Z = [x_{ℓ-1} ⋯ x_0; u_{ℓ-1} ⋯ u_0] : Matrix (α ⊕ β) (Fin ℓ) ℝ` for a discrete-time linear
system `x_{t+1} = A x_t + B u_t` with initial state `x₀` and finite-horizon input sequence
`u : Fin ℓ → β → ℝ`. -/
def stateInputMatrix {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (x₀ : α → ℝ) (ℓ : ℕ)
    (u : Fin ℓ → β → ℝ) : Matrix (α ⊕ β) (Fin ℓ) ℝ :=
  Matrix.of fun r j ↦
    Sum.elim
      (fun i ↦ Matrix.controlTrajectory A B x₀
        (fun t ↦ if h : t < ℓ then u ⟨t, h⟩ else 0) j.rev.1 i)
      (fun k ↦ u j.rev k)
      r

/-- Definitional characterization of `stateInputMatrix`. -/
theorem stateInputMatrix_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (x₀ : α → ℝ) (ℓ : ℕ)
    (u : Fin ℓ → β → ℝ) :
    stateInputMatrix A B x₀ ℓ u =
      Matrix.of fun r j ↦
        Sum.elim
          (fun i ↦ Matrix.controlTrajectory A B x₀
            (fun t ↦ if h : t < ℓ then u ⟨t, h⟩ else 0) j.rev.1 i)
          (fun k ↦ u j.rev k)
          r :=
  rfl

/-- Top (state-block) entry of `stateInputMatrix`. -/
@[simp]
theorem stateInputMatrix_apply_inl {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (x₀ : α → ℝ) (ℓ : ℕ)
    (u : Fin ℓ → β → ℝ) (i : α) (j : Fin ℓ) :
    stateInputMatrix A B x₀ ℓ u (Sum.inl i) j =
      Matrix.controlTrajectory A B x₀
        (fun t ↦ if h : t < ℓ then u ⟨t, h⟩ else 0) j.rev.1 i :=
  rfl

/-- Bottom (input-block) entry of `stateInputMatrix`. -/
@[simp]
theorem stateInputMatrix_apply_inr {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (x₀ : α → ℝ) (ℓ : ℕ)
    (u : Fin ℓ → β → ℝ) (k : β) (j : Fin ℓ) :
    stateInputMatrix A B x₀ ℓ u (Sum.inr k) j = u j.rev k :=
  rfl

/-- Connection between the state block of `stateInputMatrix` and `firstMomentTrajectory`. -/
theorem stateInputMatrix_apply_inl_firstMoment {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ℓ : ℕ) (ν : Fin ℓ → Fin m → ℝ) (i : Fin n) (j : Fin ℓ) :
    stateInputMatrix A B μ₀ ℓ ν (Sum.inl i) j =
      firstMomentTrajectory A B μ₀
        (fun t ↦ if h : t < ℓ then ν ⟨t, h⟩ else 0) j.rev.1 i := by
  rw [stateInputMatrix_apply_inl, firstMomentTrajectory_eq_controlTrajectory]

/-- Affine superposition decomposition of `stateInputMatrix` under scaling the input sequence:
`Z(x₀, t • u) = Z(x₀, 0) + t • Z(0, u)`. -/
theorem stateInputMatrix_eq_zero_control_add_smul {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (x₀ : α → ℝ) (ℓ : ℕ)
    (t : ℝ) (u : Fin ℓ → β → ℝ) :
    stateInputMatrix A B x₀ ℓ (t • u) =
      stateInputMatrix A B x₀ ℓ 0 + t • stateInputMatrix A B 0 ℓ u := by
  ext r j
  rcases r with i | k
  · simp only [stateInputMatrix_apply_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hzero : (fun s ↦ if h : s < ℓ then (0 : Fin ℓ → β → ℝ) ⟨s, h⟩ else 0) = 0 := by
      funext s; by_cases h : s < ℓ <;> simp [h]
    have hsmul :
        (fun s ↦ if h : s < ℓ then (t • u) ⟨s, h⟩ else 0) =
          t • (fun s ↦ if h : s < ℓ then u ⟨s, h⟩ else 0) := by
      funext s; by_cases h : s < ℓ <;> simp [h]
    rw [hzero, hsmul, Matrix.controlTrajectory_eq_zero_control_add_zero_init,
      show Matrix.controlTrajectory A B 0
          (t • fun s ↦ if h : s < ℓ then u ⟨s, h⟩ else 0) j.rev.1 =
        t • Matrix.controlTrajectory A B 0
          (fun s ↦ if h : s < ℓ then u ⟨s, h⟩ else 0) j.rev.1 by
        simpa using Matrix.controlTrajectory_smul A B t 0
          (fun s ↦ if h : s < ℓ then u ⟨s, h⟩ else 0) j.rev.1]
    simp
  · simp

private theorem linearIndependent_fin_snoc {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} {v : Fin k → V} (hv : LinearIndependent ℝ v) {w : V}
    (hw : w ∉ Submodule.span ℝ (Set.range v)) :
    LinearIndependent ℝ (Fin.snoc v w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last k) = 0 := by
    by_contra hne
    have h1 : c (Fin.last k) • w = -∑ i : Fin k, c i.castSucc • v i :=
      eq_neg_of_add_eq_zero_right hc
    have hw_eq : w = (-(c (Fin.last k))⁻¹) • ∑ i : Fin k, c i.castSucc • v i := by
      calc w = (c (Fin.last k))⁻¹ • (c (Fin.last k) • w) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (-(c (Fin.last k))⁻¹) • ∑ i : Fin k, c i.castSucc • v i := by
              rw [h1, smul_neg, neg_smul]
    exact hw (hw_eq ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  rw [hlast, zero_smul, add_zero] at hc
  exact Fin.lastCases hlast ((Fintype.linearIndependent_iff.mp hv) _ hc)

private theorem exists_col_B_not_mem_of_invariant {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} (hAB : Matrix.IsControllable A B)
    {V : Submodule ℝ (α → ℝ)} (hV_ne : V ≠ ⊤) (hV_inv : ∀ v ∈ V, A *ᵥ v ∈ V) :
    ∃ b : β, B *ᵥ Pi.single b (1 : ℝ) ∉ V := by
  by_contra hall
  push Not at hall
  have hB : ∀ v : β → ℝ, B *ᵥ v ∈ V := fun v ↦ by
    have hv : v = ∑ b : β, v b • Pi.single b (1 : ℝ) := by ext k; simp [Pi.single_apply]
    rw [hv, Matrix.mulVec_sum]
    exact Submodule.sum_mem V fun b _ ↦ by
      rw [Matrix.mulVec_smul]; exact Submodule.smul_mem V (v b) (hall b)
  have hpow : ∀ r : ℕ, ∀ v : β → ℝ, (A ^ r * B) *ᵥ v ∈ V := by
    intro r
    induction r with
    | zero => intro v; simpa using hB v
    | succ r ihr =>
      intro v
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact hV_inv _ (ihr v)
  have hle : Matrix.reachableSubmodule A B ≤ V := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun r ↦ ?_
    rintro y ⟨v, rfl⟩
    exact hpow r v
  rw [Matrix.isControllable_iff.mp hAB] at hle
  exact hV_ne (top_unique hle)

/-- Greedy Krylov basis construction (Appendix A, lines 1219–1228): if `(A, B)` is controllable on
a nonempty finite state space `α`, there exist a control sequence `u : ℕ → β → ℝ` and an input
coordinate `b₀ : β` with `u 0 = Pi.single b₀ 1` such that the states `x_1, …, x_{|α|}` from
`x₀ = 0` are linearly independent over `ℝ`. -/
theorem exists_linearIndependent_controlTrajectory {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} (hAB : Matrix.IsControllable A B)
    (hα : Nonempty α) :
    ∃ (u : ℕ → β → ℝ) (b₀ : β),
      u 0 = Pi.single b₀ (1 : ℝ) ∧
        LinearIndependent ℝ
          (fun i : Fin (Fintype.card α) ↦ Matrix.controlTrajectory A B 0 u (i.1 + 1)) := by
  have hstep :
      ∀ k : ℕ, k ≤ Fintype.card α →
        ∃ u : ℕ → β → ℝ,
          LinearIndependent ℝ (fun i : Fin k ↦ Matrix.controlTrajectory A B 0 u (i.1 + 1)) ∧
          (∀ i : Fin k, i.1 + 1 < k →
            A *ᵥ Matrix.controlTrajectory A B 0 u (i.1 + 1) ∈
              Submodule.span ℝ
                (Set.range fun j : Fin k ↦ Matrix.controlTrajectory A B 0 u (j.1 + 1))) ∧
          (0 < k → ∃ b₀ : β, u 0 = Pi.single b₀ (1 : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, linearIndependent_empty_type, fun i ↦ i.elim0, fun h0 ↦ by omega⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨u, hli, hinv_prev, hu0⟩ := ih (Nat.le_of_succ_le hk_le)
      set f : Fin k → α → ℝ := fun j ↦ Matrix.controlTrajectory A B 0 u (j.1 + 1)
      set V : Submodule ℝ (α → ℝ) := Submodule.span ℝ (Set.range f)
      have hV_ne : V ≠ ⊤ := fun htop ↦ by
        have hdim : Module.finrank ℝ V = k := by simpa [V] using finrank_span_eq_card hli
        have htop_dim : Module.finrank ℝ V = Fintype.card α := by
          rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
        omega
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · obtain ⟨b₀, hb₀⟩ :=
          exists_col_B_not_mem_of_invariant hAB hV_ne fun v hv ↦ by
            have hVbot : V = ⊥ := by simp [V, Set.range_eq_empty]
            rw [hVbot, Submodule.mem_bot] at hv ⊢; simp [hv]
        let u' : ℕ → β → ℝ := fun t ↦ if t = 0 then Pi.single b₀ (1 : ℝ) else 0
        have hx1_ne : Matrix.controlTrajectory A B 0 u' 1 ≠ 0 := by
          intro h0
          apply hb₀
          have : B *ᵥ Pi.single b₀ (1 : ℝ) = 0 := by simpa [u'] using h0
          rw [this]; exact Submodule.zero_mem V
        refine ⟨u', ?_, fun _ hi ↦ by omega, fun _ ↦ ⟨b₀, by simp [u']⟩⟩
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        rw [Fin.sum_univ_one] at hc
        rw [Fin.eq_zero i]
        exact (smul_eq_zero.mp hc).resolve_right hx1_ne
      · have hext :
            ∀ uk : β → ℝ,
              A *ᵥ Matrix.controlTrajectory A B 0 u k + B *ᵥ uk ∉ V →
              (∀ i : Fin (k + 1), i.1 + 1 < k + 1 →
                A *ᵥ Matrix.controlTrajectory A B 0 u (i.1 + 1) ∈ V ∨
                  A *ᵥ Matrix.controlTrajectory A B 0 u (i.1 + 1) =
                    A *ᵥ Matrix.controlTrajectory A B 0 u k + B *ᵥ uk) →
              ∃ u' : ℕ → β → ℝ,
                LinearIndependent ℝ
                  (fun i : Fin (k + 1) ↦ Matrix.controlTrajectory A B 0 u' (i.1 + 1)) ∧
                (∀ i : Fin (k + 1), i.1 + 1 < k + 1 →
                  A *ᵥ Matrix.controlTrajectory A B 0 u' (i.1 + 1) ∈
                    Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦
                      Matrix.controlTrajectory A B 0 u' (j.1 + 1))) ∧
                (0 < k + 1 → ∃ b₀ : β, u' 0 = Pi.single b₀ (1 : ℝ)) := by
          intro uk hnotmem hinv_uk
          let u' : ℕ → β → ℝ := fun t ↦ if t < k then u t else if t = k then uk else 0
          have hcongr : ∀ t ≤ k,
              Matrix.controlTrajectory A B 0 u' t = Matrix.controlTrajectory A B 0 u t :=
            fun t ht ↦ Matrix.controlTrajectory_congr fun s hs ↦ by
              simp [u', lt_of_lt_of_le hs ht]
          have hsucc :
              Matrix.controlTrajectory A B 0 u' (k + 1) =
                A *ᵥ Matrix.controlTrajectory A B 0 u k + B *ᵥ uk := by
            rw [Matrix.controlTrajectory_succ, hcongr k le_rfl]; simp [u']
          have hf' :
              (fun i : Fin (k + 1) ↦ Matrix.controlTrajectory A B 0 u' (i.1 + 1)) =
                Fin.snoc f (Matrix.controlTrajectory A B 0 u' (k + 1)) := by
            funext i
            refine Fin.lastCases (by simp) (fun j ↦ ?_) i
            simp only [Fin.snoc_castSucc, f, Fin.val_castSucc]
            exact hcongr (j.1 + 1) j.2
          have hV_le :
              V ≤ Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦
                Matrix.controlTrajectory A B 0 u' (j.1 + 1)) := by
            rw [hf']
            refine Submodule.span_mono ?_
            rintro _ ⟨j, rfl⟩
            exact ⟨j.castSucc, by simp⟩
          refine ⟨u', hf' ▸ linearIndependent_fin_snoc hli (hsucc ▸ hnotmem), ?_, fun _ ↦ ?_⟩
          · intro i hi
            rw [hcongr (i.1 + 1) (Nat.le_of_lt_succ hi)]
            rcases hinv_uk i hi with hmem | heq
            · exact hV_le hmem
            · rw [heq, ← hsucc]
              exact Submodule.subset_span ⟨Fin.last k, rfl⟩
          · obtain ⟨b₀, hb₀⟩ := hu0 hk_pos
            exact ⟨b₀, by simp [u', hk_pos, hb₀]⟩
        by_cases hAxk : A *ᵥ Matrix.controlTrajectory A B 0 u k ∈ V
        · have hV_inv : ∀ v ∈ V, A *ᵥ v ∈ V := fun v hv ↦ by
            refine Submodule.span_induction (p := fun w _ ↦ A *ᵥ w ∈ V) ?_ (by simp)
              (fun _ _ _ _ h1 h2 ↦ by rw [Matrix.mulVec_add]; exact add_mem h1 h2)
              (fun c _ _ h1 ↦ by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem V c h1) hv
            rintro _ ⟨j, rfl⟩
            by_cases hj : j.1 + 1 < k
            · exact hinv_prev j hj
            · have hjk : j.1 + 1 = k := by omega
              change A *ᵥ Matrix.controlTrajectory A B 0 u (j.1 + 1) ∈ V
              rw [hjk]; exact hAxk
          obtain ⟨b, hb⟩ := exists_col_B_not_mem_of_invariant hAB hV_ne hV_inv
          refine hext (Pi.single b (1 : ℝ)) (fun hmem ↦ ?_) (fun i hi ↦ Or.inl ?_)
          · have hsub := sub_mem hmem hAxk
            rw [add_sub_cancel_left] at hsub
            exact hb hsub
          · exact hV_inv _ (Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩)
        · refine hext 0 (by simpa using hAxk) (fun i hi ↦ ?_)
          by_cases hik : i.1 + 1 < k
          · exact Or.inl (hinv_prev ⟨i.1, by omega⟩ hik)
          · have heq : i.1 + 1 = k := by omega
            exact Or.inr (by rw [heq, Matrix.mulVec_zero, add_zero])
  obtain ⟨u, hli, _, hu0⟩ := hstep (Fintype.card α) le_rfl
  obtain ⟨b₀, hb₀⟩ := hu0 (Fintype.card_pos_iff.mpr hα)
  exact ⟨u, b₀, hb₀, hli⟩

private theorem isUnit_mul_transpose_of_linearIndependent_cols {r c : Type*}
    [Fintype r] [DecidableEq r] [Fintype c]
    (Z : Matrix r c ℝ) (hcard : Fintype.card c = Fintype.card r)
    (hli : LinearIndependent ℝ fun j : c ↦ fun i : r ↦ Z i j) :
    IsUnit (Z * Zᵀ) := by
  classical
  have hinj : Function.Injective Z.mulVec := by
    intro v w hvw
    have hsub : Z *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hsum : ∑ j : c, (v - w) j • (fun i : r ↦ Z i j) = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsub i
    have hzero := (Fintype.linearIndependent_iff.mp hli) (v - w) hsum
    ext j; exact sub_eq_zero.mp (hzero j)
  have huL : IsUnit (Zᴴ * Z) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Z).mpr hinj
  have hrank : Z.rank = Fintype.card r :=
    hcard ▸ (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card Z).mp huL
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial Z]
  exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card Z).mpr hrank

/-- Existence of a full-rank exciting input sequence from zero initial state `x₀ = 0` at the
minimal horizon `ℓ = |α| + |β|` (Appendix A, lines 1219–1255). -/
theorem exists_isUnit_stateInputMatrix_mul_transpose_of_zero {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} (hAB : Matrix.IsControllable A B) :
    ∃ u : Fin (Fintype.card α + Fintype.card β) → β → ℝ,
      IsUnit
        (stateInputMatrix A B 0 (Fintype.card α + Fintype.card β) u *
          (stateInputMatrix A B 0 (Fintype.card α + Fintype.card β) u)ᵀ) := by
  set n : ℕ := Fintype.card α
  set m : ℕ := Fintype.card β
  by_cases hα : IsEmpty α
  · have hn0 : n = 0 := Fintype.card_eq_zero
    let eβ : Fin m ≃ β := (Fintype.equivFin β).symm
    let u : Fin (n + m) → β → ℝ := fun t ↦ Pi.single (eβ ⟨t.1, by omega⟩) (1 : ℝ)
    refine ⟨u, isUnit_mul_transpose_of_linearIndependent_cols _ (by simp [n, m]) ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hrow := congrFun hc (Sum.inr (eβ ⟨j.rev.1, by omega⟩))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      stateInputMatrix_apply_inr, u] at hrow
    rw [Finset.sum_eq_single j] at hrow
    · simpa using hrow
    · intro t _ htj
      have hne : eβ ⟨t.rev.1, by omega⟩ ≠ eβ ⟨j.rev.1, by omega⟩ := fun heq ↦
        htj (Fin.rev_injective (Fin.ext (congrArg (Fin.val (n := m)) (eβ.injective heq))))
      rw [Pi.single_eq_of_ne hne.symm, mul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_univ j)).elim
  · obtain ⟨u_base, b₀, hu₀, hli_base⟩ :=
      exists_linearIndependent_controlTrajectory hAB (not_isEmpty_iff.mp hα)
    have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨b₀⟩
    let e₀ : Fin m ≃ β := (Fintype.equivFin β).symm
    let eβ : Fin m ≃ β := (Equiv.swap ⟨0, hm_pos⟩ (e₀.symm b₀)).trans e₀
    have heβ0 : eβ ⟨0, hm_pos⟩ = b₀ := by simp [eβ]
    let col : ∀ (r : ℕ), r ≤ m → (ℕ → β → ℝ) → ℕ → (α ⊕ Fin r) → ℝ :=
      fun r hr u t ↦
        Sum.elim (Matrix.controlTrajectory A B 0 u t)
          (fun k : Fin r ↦ u t (eβ ⟨k.1, lt_of_lt_of_le k.2 hr⟩))
    have hind :
        ∀ r : ℕ, 1 ≤ r → (hr : r ≤ m) →
          ∃ u : ℕ → β → ℝ, LinearIndependent ℝ (fun t : Fin (n + r) ↦ col r hr u t.1) := by
      intro r hr1
      induction r with
      | zero => omega
      | succ r ih =>
        intro hr_le
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · refine ⟨u_base, ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have htop :
              ∑ j : Fin n, c j.succ • Matrix.controlTrajectory A B 0 u_base (j.1 + 1) = 0 := by
            ext i
            have hi := congrFun hc (Sum.inl i)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col,
              Sum.elim_inl] at hi
            rw [Fin.sum_univ_succ] at hi
            simp only [Fin.val_zero, Matrix.controlTrajectory_zero, Pi.zero_apply, mul_zero,
              zero_add, Fin.val_succ] at hi
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            exact hi
          have hsucc_zero : ∀ j : Fin n, c j.succ = 0 :=
            (Fintype.linearIndependent_iff.mp hli_base) _ htop
          have hbot := congrFun hc (Sum.inr ⟨0, Nat.zero_lt_one⟩)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col,
            Sum.elim_inr] at hbot
          rw [Fin.sum_univ_succ] at hbot
          have hrest : ∑ j : Fin n, c j.succ * u_base j.succ.1 (eβ ⟨0, hm_pos⟩) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hsucc_zero j, zero_mul]
          rw [hrest, add_zero, Fin.val_zero, heβ0, hu₀, Pi.single_eq_same, mul_one] at hbot
          exact Fin.cases hbot hsucc_zero
        · have hr_lt : r < m := Nat.lt_of_succ_le hr_le
          obtain ⟨u, hli_u⟩ := ih hr_pos (Nat.le_of_lt hr_lt)
          set v : Fin (n + r) → (α ⊕ Fin r) → ℝ := fun t ↦ col r (Nat.le_of_lt hr_lt) u t.1
          have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by
              rw [finrank_span_eq_card hli_u, Module.finrank_fintype_fun_eq_card,
                Fintype.card_fin, Fintype.card_sum, Fintype.card_fin])
          let w : (α ⊕ Fin r) → ℝ :=
            Sum.elim (Matrix.controlTrajectory A B 0 u (n + r)) (fun _ : Fin r ↦ 0)
          obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp
            (hspan_top ▸ Submodule.mem_top : w ∈ Submodule.span ℝ (Set.range v))
          let coeff : Fin (n + r) → ℝ := fun t ↦ a t
          have hw_eq : ∑ t : Fin (n + r), coeff t • v t = w := by
            simpa [coeff, Finsupp.sum_fintype] using ha
          let cval : ℝ := 1 + ∑ t : Fin (n + r), coeff t * u t.1 (eβ ⟨r, hr_lt⟩)
          let u' : ℕ → β → ℝ :=
            fun t ↦ if t = n + r then cval • Pi.single (eβ ⟨r, hr_lt⟩) (1 : ℝ) else u t
          have hcongr : ∀ t ≤ n + r,
              Matrix.controlTrajectory A B 0 u' t = Matrix.controlTrajectory A B 0 u t :=
            fun t ht ↦ Matrix.controlTrajectory_congr fun s hs ↦ by
              have hne : s ≠ n + r := by omega
              simp [u', hne]
          refine ⟨u', ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro d hd
          have hfirst :
              ∑ t : Fin (n + r),
                (d t.castSucc + d (Fin.last (n + r)) * coeff t) • v t = 0 := by
            ext x
            have hsum_x :
                (∑ t : Fin (n + r), d t.castSucc • v t) x +
                  (d (Fin.last (n + r)) • w) x = 0 := by
              rcases x with i | k
              · have hi := congrFun hd (Sum.inl i)
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col,
                  Sum.elim_inl] at hi
                change ∑ c : Fin (n + r + 1),
                  d c * Matrix.controlTrajectory A B 0 u' c.1 i = 0 at hi
                rw [Fin.sum_univ_castSucc] at hi
                have h1 :
                    ∑ t : Fin (n + r),
                        d t.castSucc * Matrix.controlTrajectory A B 0 u' t.castSucc.1 i =
                      ∑ t : Fin (n + r),
                        d t.castSucc * Matrix.controlTrajectory A B 0 u t.1 i :=
                  Finset.sum_congr rfl fun t _ ↦ by
                    rw [Fin.val_castSucc, hcongr t.1 (Nat.le_of_lt t.2)]
                rw [h1, Fin.val_last, hcongr (n + r) le_rfl] at hi
                simpa [v, w, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
              · have hk := congrFun hd (Sum.inr k.castSucc)
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col,
                  Sum.elim_inr] at hk
                change ∑ c : Fin (n + r + 1),
                  d c * u' c.1 (eβ ⟨k.castSucc.1, lt_of_lt_of_le k.castSucc.2 hr_le⟩) = 0 at hk
                rw [Fin.sum_univ_castSucc] at hk
                have h1 :
                    ∑ t : Fin (n + r),
                        d t.castSucc *
                          u' t.castSucc.1 (eβ ⟨k.castSucc.1, lt_of_lt_of_le k.castSucc.2 hr_le⟩) =
                      ∑ t : Fin (n + r),
                        d t.castSucc * u t.1 (eβ ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt hr_lt)⟩) :=
                  Finset.sum_congr rfl fun t _ ↦ by
                    have hne : t.1 ≠ n + r := by omega
                    simp [u', hne]
                have hne_idx :
                    eβ ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt hr_lt)⟩ ≠ eβ ⟨r, hr_lt⟩ :=
                  fun heq ↦ by have hval : k.1 = r := congrArg Fin.val (eβ.injective heq); omega
                have hlast_k :
                    u' (Fin.last (n + r)).1
                      (eβ ⟨k.castSucc.1, lt_of_lt_of_le k.castSucc.2 hr_le⟩) = 0 := by
                  simp [u', Pi.single_eq_of_ne hne_idx]
                rw [h1, hlast_k, mul_zero, add_zero] at hk
                simpa [v, w, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
            rw [← hw_eq, Finset.smul_sum] at hsum_x
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum_x ⊢
            rw [← Finset.sum_add_distrib] at hsum_x
            convert hsum_x using 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            ring
          have hcoeff_rel : ∀ t : Fin (n + r), d t.castSucc = -(d (Fin.last (n + r)) * coeff t) :=
            fun t ↦ eq_neg_of_add_eq_zero_left ((Fintype.linearIndependent_iff.mp hli_u) _ hfirst t)
          have hlast_row := congrFun hd (Sum.inr (Fin.last r))
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col,
            Sum.elim_inr] at hlast_row
          change ∑ c : Fin (n + r + 1),
            d c * u' c.1 (eβ ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr_le⟩) = 0 at hlast_row
          rw [Fin.sum_univ_castSucc] at hlast_row
          have hlast_sum :
              ∑ t : Fin (n + r),
                  d t.castSucc *
                    u' t.castSucc.1 (eβ ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr_le⟩) =
                -(d (Fin.last (n + r)) *
                  ∑ t : Fin (n + r), coeff t * u t.1 (eβ ⟨r, hr_lt⟩)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hne : t.1 ≠ n + r := by omega
            simp only [Fin.val_castSucc, Fin.val_last, u', hne, ↓reduceIte, hcoeff_rel t]
            ring
          have hlast_term :
              u' (Fin.last (n + r)).1
                (eβ ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr_le⟩) = cval := by
            simp [u']
          rw [hlast_sum, hlast_term] at hlast_row
          have hd_last : d (Fin.last (n + r)) = 0 := by
            have hsimp :
                -(d (Fin.last (n + r)) * ∑ t : Fin (n + r), coeff t * u t.1 (eβ ⟨r, hr_lt⟩)) +
                  d (Fin.last (n + r)) * cval = d (Fin.last (n + r)) := by
              simp only [cval]; ring
            rwa [hsimp] at hlast_row
          exact Fin.lastCases hd_last fun j ↦ by rw [hcoeff_rel j, hd_last, zero_mul, neg_zero]
    obtain ⟨u, hli_m⟩ := hind m hm_pos le_rfl
    let uFin : Fin (n + m) → β → ℝ := fun t ↦ u t.1
    refine ⟨uFin, isUnit_mul_transpose_of_linearIndependent_cols _ (by simp [n, m]) ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcol_sum : ∑ t : Fin (n + m), c t.rev • col m le_rfl u t.1 = 0 := by
      ext x
      rcases x with i | k
      · have hi := congrFun hc (Sum.inl i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          stateInputMatrix_apply_inl] at hi
        rw [Fintype.sum_equiv Fin.revPerm _
          (fun t : Fin (n + m) ↦ c t.rev * Matrix.controlTrajectory A B 0 u t.1 i)
          (fun j ↦ by
            simp only [Fin.revPerm_apply, Fin.rev_rev]
            congr 1
            exact congrFun (Matrix.controlTrajectory_congr fun s hs ↦ by
              have hlt : s < n + m := lt_trans hs j.rev.2
              simp [uFin, hlt]) i)] at hi
        simpa [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      · have hk := congrFun hc (Sum.inr (eβ k))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          stateInputMatrix_apply_inr] at hk
        rw [Fintype.sum_equiv Fin.revPerm _
          (fun t : Fin (n + m) ↦ c t.rev * u t.1 (eβ k))
          (fun j ↦ by simp [uFin])] at hk
        simpa [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
    have hzero := (Fintype.linearIndependent_iff.mp hli_m) _ hcol_sum
    intro j
    simpa using hzero j.rev

/-- Existence of a full-row-rank exciting input sequence for any controllable pair `(A, B)`,
any fixed initial state `x₀ : α → ℝ`, and any horizon `ℓ ≥ |α| + |β|`. -/
theorem exists_isUnit_stateInputMatrix_mul_transpose {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} (hAB : Matrix.IsControllable A B)
    (x₀ : α → ℝ) {ℓ : ℕ} (hℓ : Fintype.card α + Fintype.card β ≤ ℓ) :
    ∃ u : Fin ℓ → β → ℝ,
      IsUnit (stateInputMatrix A B x₀ ℓ u * (stateInputMatrix A B x₀ ℓ u)ᵀ) := by
  set d : ℕ := Fintype.card α + Fintype.card β
  obtain ⟨u₁, hu₁⟩ := exists_isUnit_stateInputMatrix_mul_transpose_of_zero hAB
  set Z₀ : Matrix (α ⊕ β) (Fin d) ℝ := stateInputMatrix A B x₀ d 0
  set Z₁ : Matrix (α ⊕ β) (Fin d) ℝ := stateInputMatrix A B 0 d u₁
  let f : ℝ → ℝ := fun s ↦ ((s • Z₀ + Z₁) * (s • Z₀ + Z₁)ᵀ).det
  have hf_cont : Continuous f := by
    have hlin : Continuous fun s : ℝ ↦ s • Z₀ + Z₁ :=
      (continuous_id.smul continuous_const).add continuous_const
    exact (hlin.matrix_mul hlin.matrix_transpose).matrix_det
  have hf0 : f 0 ≠ 0 := by
    rw [show f 0 = (Z₁ * Z₁ᵀ).det by simp [f]]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu₁).ne_zero
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt |f 0| (abs_pos.mpr hf0)
  have hs_ne : f (δ / 2) ≠ 0 := by
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith
    have hlt := hδ hdist
    intro hzero
    rw [hzero, Real.dist_eq, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  set t : ℝ := (δ / 2)⁻¹
  have ht_ne : t ≠ 0 := inv_ne_zero (ne_of_gt (half_pos hδ_pos))
  have hscaled :
      IsUnit (stateInputMatrix A B x₀ d (t • u₁) * (stateInputMatrix A B x₀ d (t • u₁))ᵀ) := by
    rw [stateInputMatrix_eq_zero_control_add_smul]
    have hfac :
        (Z₀ + t • Z₁) * (Z₀ + t • Z₁)ᵀ =
          (t ^ 2) • (((δ / 2) • Z₀ + Z₁) * ((δ / 2) • Z₀ + Z₁)ᵀ) := by
      have h1 : Z₀ + t • Z₁ = t • ((δ / 2) • Z₀ + Z₁) := by
        rw [smul_add, smul_smul,
          show t * (δ / 2) = 1 from inv_mul_cancel₀ (ne_of_gt (half_pos hδ_pos)), one_smul]
      rw [h1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    rw [Matrix.isUnit_iff_isUnit_det, hfac, Matrix.det_smul]
    exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 ht_ne)) hs_ne).isUnit
  let uExt : Fin ℓ → β → ℝ := fun k ↦ if h : k.1 < d then (t • u₁) ⟨k.1, h⟩ else 0
  refine ⟨uExt, ?_⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hscaled ⊢
  rw [Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective] at hscaled ⊢
  intro v w hvw
  apply hscaled
  ext j
  let j' : Fin ℓ := (⟨j.rev.1, lt_of_lt_of_le j.rev.2 hℓ⟩ : Fin ℓ).rev
  have hj'_rev : j'.rev.1 = j.rev.1 := by simp [j']
  have hcol_eq : ∀ r : α ⊕ β,
      stateInputMatrix A B x₀ d (t • u₁) r j = stateInputMatrix A B x₀ ℓ uExt r j' := by
    intro r
    rcases r with i | k
    · simp only [stateInputMatrix_apply_inl, hj'_rev]
      exact congrFun (Matrix.controlTrajectory_congr fun s hs ↦ by
        have hsd : s < d := lt_trans hs j.rev.2
        have hsℓ : s < ℓ := lt_of_lt_of_le hsd hℓ
        simp [uExt, hsd, hsℓ]) i
    · simp only [stateInputMatrix_apply_inr, uExt, j', Fin.rev_rev, Fin.eta, j.rev.2, ↓reduceDIte]
  have hdot : ∀ z : α ⊕ β → ℝ,
      (z ᵥ* stateInputMatrix A B x₀ d (t • u₁)) j =
        (z ᵥ* stateInputMatrix A B x₀ ℓ uExt) j' := fun z ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hcol_eq r]
  dsimp only
  rw [hdot v, hdot w]
  exact congrFun hvw j'

/-- Every state entry `x_t(i)` along a finite-horizon discrete-time linear trajectory is a
multivariate polynomial in the flattened input vector `v : Fin ℓ × β → ℝ`. -/
theorem exists_mvPolynomial_controlTrajectory {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (x₀ : α → ℝ) (ℓ t : ℕ) (i : α) :
    ∃ p : MvPolynomial (Fin ℓ × β) ℝ,
      ∀ v : Fin ℓ × β → ℝ,
        Matrix.controlTrajectory A B x₀
          (fun s ↦ if h : s < ℓ then MeasurableEquiv.curry (Fin ℓ) β ℝ v ⟨s, h⟩ else 0) t i =
          MvPolynomial.eval v p := by
  induction t generalizing i with
  | zero => exact ⟨MvPolynomial.C (x₀ i), fun v ↦ by simp⟩
  | succ t ih =>
    choose p hp using ih
    refine ⟨(∑ j : α, MvPolynomial.C (A i j) * p j) +
      (∑ k : β, MvPolynomial.C (B i k) *
        if h : t < ℓ then MvPolynomial.X (⟨t, h⟩, k) else 0), fun v ↦ ?_⟩
    rw [Matrix.controlTrajectory_succ, Pi.add_apply, map_add, map_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct, map_mul, MvPolynomial.eval_C]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hp j v]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · simp [MeasurableEquiv.curry, Equiv.curry]
      · simp

/-- General controllable-LTI excitation theorem (core of Propositions 3 and 4): if `(A, B)` is
controllable, then for any fixed initial state `x₀ : α → ℝ` and any horizon
`ℓ ≥ Fintype.card α + Fintype.card β`, the stacked state-input matrix `stateInputMatrix A B x₀ ℓ u`
has invertible dual Gram matrix `Z * Zᵀ` and full row rank `Fintype.card (α ⊕ β)` for
Lebesgue-almost every input sequence `u : Fin ℓ → β → ℝ`. -/
theorem ae_isUnit_stateInputMatrix_mul_transpose {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} (hAB : Matrix.IsControllable A B)
    (x₀ : α → ℝ) {ℓ : ℕ} (hℓ : Fintype.card α + Fintype.card β ≤ ℓ) :
    ∀ᵐ u : Fin ℓ → β → ℝ ∂volume,
      IsUnit (stateInputMatrix A B x₀ ℓ u * (stateInputMatrix A B x₀ ℓ u)ᵀ) ∧
        (stateInputMatrix A B x₀ ℓ u).rank = Fintype.card (α ⊕ β) := by
  let e : (Fin ℓ × β → ℝ) ≃ᵐ (Fin ℓ → β → ℝ) := MeasurableEquiv.curry (Fin ℓ) β ℝ
  let M : (Fin ℓ × β → ℝ) → Matrix (α ⊕ β) (Fin ℓ) ℝ :=
    fun v ↦ stateInputMatrix A B x₀ ℓ (e v)
  have hpoly : ∀ r j, ∃ p : MvPolynomial (Fin ℓ × β) ℝ, ∀ v, M v r j = MvPolynomial.eval v p := by
    intro r j
    rcases r with i | k
    · simpa [M, e] using exists_mvPolynomial_controlTrajectory A B x₀ ℓ j.rev.1 i
    · refine ⟨MvPolynomial.X (j.rev, k), fun v ↦ ?_⟩
      simp [M, e, MeasurableEquiv.curry, Equiv.curry]
  obtain ⟨u₀, hu₀⟩ := exists_isUnit_stateInputMatrix_mul_transpose hAB x₀ hℓ
  have hex : ∃ v₀ : Fin ℓ × β → ℝ, IsUnit (M v₀ * (M v₀)ᵀ) :=
    ⟨e.symm u₀, by simpa [M] using hu₀⟩
  have hae_flat := ae_isUnit_mul_transpose_of_mvPolynomial M hpoly hex
  have hmp : MeasurePreserving e.symm volume volume := volume_preserving_curry_symm (Fin ℓ) β
  simpa [M] using hmp.quasiMeasurePreserving.ae hae_flat

end Papers.arxiv_2106_16078
