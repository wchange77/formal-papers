module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid
public import Papers.arxiv_2401_02300.DiscreteCalculus
public import Papers.arxiv_2401_02300.AdvectionDiffusion
public import Papers.arxiv_2401_02300.ModelExamples
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic

/-!
# Gram Matrix Loss, LU Triangular Solve Order, Residual Formulas, and Varying Diffusion

This module formalizes the Gram matrix formulation of the CRVPINN robust loss function
(`main.tex:518–544`), the LU triangular solve order erratum and repair (`main.tex:608–621,
1642–1646`), discrete residual definitions (`eq:RES1, eq:RES2, eq:RES4, eq:RES5`), and the
Section 3.4 varying-diffusion Gram matrix (`main.tex:836–853`, `eq:varygram`).
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators InnerProductSpace Matrix

public section

/-! ### 1. Robust Loss, Residual Vector, and Gradient Gram Matrix -/

/-- CRVPINN robust loss `LOSS(u) = ‖r(u)‖_{∇,h}^2` (`main.tex:520–521`). -/
noncomputable def robustLoss (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) : ℝ :=
  gradInner N (resRep N βx βy ε f u).toDh (resRep N βx βy ε f u).toDh

theorem robustLoss_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    robustLoss N βx βy ε f u =
      gradInner N (resRep N βx βy ε f u).toDh (resRep N βx βy ε f u).toDh := by rfl

lemma robustLoss_nonneg (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    0 ≤ robustLoss N βx βy ε f u := by
  rw [robustLoss_def N βx βy ε f u]
  exact gradInner_self_nonneg N _

theorem robustLoss_eq_gradNorm_sq (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    robustLoss N βx βy ε f u = gradNorm N (resRep N βx βy ε f u).toDh ^ 2 := by
  rw [robustLoss_def N βx βy ε f u, gradNorm_sq]

/-- Variational form of the robust loss: `LOSS(u) = b(u, r(u)) - l(r(u))` (`main.tex:521`). -/
theorem robustLoss_eq_bilin_sub_rhs (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    robustLoss N βx βy ε f u =
      advDiffBilin N βx βy ε u (resRep N βx βy ε f u) -
        advDiffRhs N f (resRep N βx βy ε f u) := by
  rw [robustLoss_def N βx βy ε f u, gradInner_resRep_eq]

/-- Coefficient vector `r(u)` of the residual representative in the interior Kronecker delta
basis `D0h.deltaInteriorBasis N`. -/
noncomputable def resRepCoords (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) : InteriorPt N → ℝ :=
  fun q ↦ (D0h.deltaInteriorBasis N).repr (resRep N βx βy ε f u) q

theorem resRepCoords_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    resRepCoords N βx βy ε f u =
      fun q ↦ (D0h.deltaInteriorBasis N).repr (resRep N βx βy ε f u) q := by rfl

@[simp]
theorem resRepCoords_apply (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N)
    (q : InteriorPt N) :
    resRepCoords N βx βy ε f u q =
      (D0h.deltaInteriorBasis N).repr (resRep N βx βy ε f u) q := by rfl

private lemma resRep_eq_sum_resRepCoords (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    resRep N βx βy ε f u =
      ∑ q : InteriorPt N, resRepCoords N βx βy ε f u q • D0h.deltaInterior N q := by
  have h := (D0h.deltaInteriorBasis N).sum_repr (resRep N βx βy ε f u)
  rw [← h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [resRepCoords_apply, D0h.deltaInteriorBasis_apply]

/-- Discrete residual vector `RES(u)_{i,j} = b(u, δ_{i,j}) - l(δ_{i,j})` on interior test deltas
(`main.tex:522`). -/
noncomputable def resVec (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    InteriorPt N → ℝ :=
  fun q ↦ advDiffBilin N βx βy ε u (D0h.deltaInterior N q) -
    advDiffRhs N f (D0h.deltaInterior N q)

theorem resVec_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    resVec N βx βy ε f u =
      fun q ↦ advDiffBilin N βx βy ε u (D0h.deltaInterior N q) -
        advDiffRhs N f (D0h.deltaInterior N q) := by rfl

@[simp]
theorem resVec_apply (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N)
    (q : InteriorPt N) :
    resVec N βx βy ε f u q =
      advDiffBilin N βx βy ε u (D0h.deltaInterior N q) -
        advDiffRhs N f (D0h.deltaInterior N q) := by rfl

/-- Gram matrix `G` of the discrete gradient inner product `(·, ·)_{∇,h}` with respect to the
unnormalized interior Kronecker delta basis `deltaInterior N`, reusing
`NumericalAnalysis.dirichletLaplacian2DMatrix (N - 1) (N - 1) 1 1`. -/
noncomputable def gramGrad (N : ℕ) : Matrix (InteriorPt N) (InteriorPt N) ℝ :=
  NumericalAnalysis.dirichletLaplacian2DMatrix (N - 1) (N - 1) 1 1

theorem gramGrad_def (N : ℕ) :
    gramGrad N = NumericalAnalysis.dirichletLaplacian2DMatrix (N - 1) (N - 1) 1 1 := by
  rw [gramGrad]

/-- Five-point stencil entry formula for `gramGrad N`. -/
theorem gramGrad_apply (N : ℕ) (p q : InteriorPt N) :
    gramGrad N p q =
      if p = q then 4
      else if (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
          (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) then -1
      else 0 := by
  rw [gramGrad_def, NumericalAnalysis.dirichletLaplacian2DMatrix_apply]
  simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, one_pow, div_one,
    one_mul]
  by_cases hpq : p = q
  · subst hpq; simp; norm_num
  · have hne12 : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    split_ifs with h1 h2 h3 h4 h5 <;>
      first
      | exact False.elim (hne12 ⟨Fin.ext ‹_›, ‹_›⟩)
      | exact False.elim (hne12 ⟨‹_›, Fin.ext ‹_›⟩)
      | (exfalso; omega)
      | norm_num

private lemma interiorPt_two_le {N : ℕ} (p : InteriorPt N) : 2 ≤ N := by
  have hp1 : p.1.1 < N - 1 := p.1.2
  omega

private lemma interiorGridBounds {N : ℕ} (p : InteriorPt N) :
    0 < (interiorToGrid N p).1.1 ∧ (interiorToGrid N p).1.1 < N ∧
      0 < (interiorToGrid N p).2.1 ∧ (interiorToGrid N p).2.1 < N := by
  have hp := isInteriorIdx_interiorToGrid N p
  rw [isInteriorIdx_iff] at hp
  exact hp

private lemma nablaXPos_delta_interior_pt {N : ℕ} (p : InteriorPt N) (r : GridPt N) :
    nablaXPos N (delta N (interiorToGrid N p)) r =
      if r = (⟨p.1.1, by have := p.1.2; omega⟩, (interiorToGrid N p).2) then 1 / stepSize N
      else if r = interiorToGrid N p then -(1 / stepSize N)
      else 0 := by
  have hb := interiorGridBounds p
  rw [nablaXPos_delta_interior N _ r hb.1 hb.2.1]
  have heq : (⟨(interiorToGrid N p).1.1 - 1, by omega⟩, (interiorToGrid N p).2) =
      ((⟨p.1.1, by have := p.1.2; omega⟩, (interiorToGrid N p).2) : GridPt N) := by
    ext <;> simp [interiorToGrid_fst]
  rw [heq]

private lemma nablaYPos_delta_interior_pt {N : ℕ} (p : InteriorPt N) (r : GridPt N) :
    nablaYPos N (delta N (interiorToGrid N p)) r =
      if r = ((interiorToGrid N p).1, ⟨p.2.1, by have := p.2.2; omega⟩) then 1 / stepSize N
      else if r = interiorToGrid N p then -(1 / stepSize N)
      else 0 := by
  have hb := interiorGridBounds p
  rw [nablaYPos_delta_interior N _ r hb.2.2.1 hb.2.2.2]
  have heq : ((interiorToGrid N p).1, ⟨(interiorToGrid N p).2.1 - 1, by omega⟩) =
      (((interiorToGrid N p).1, ⟨p.2.1, by have := p.2.2; omega⟩) : GridPt N) := by
    ext <;> simp [interiorToGrid_snd]
  rw [heq]

private lemma sum_ite_two_mul {N : ℕ} {a b : GridPt N} (hab : a ≠ b) (c : ℝ)
    (ε : Dh N) (g : GridPt N → ℝ) :
    ∑ r : GridPt N, ε r * (if r = a then c else if r = b then -c else 0) * g r =
      c * ε a * g a + (-c) * ε b * g b := by
  have hsum : ∑ r : GridPt N,
      ε r * (if r = a then c else if r = b then -c else 0) * g r =
      ∑ r : GridPt N, ((if r = a then c * ε r * g r else 0) +
        (if r = b then (-c) * ε r * g r else 0)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (hab (h1.symm.trans h2))
    all_goals ring
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma l2Inner_mulDh_nablaXPos_deltaInterior (N : ℕ) (ε : Dh N) (p q : InteriorPt N) :
    l2Inner N (mulDh N ε (nablaXPos N (D0h.deltaInterior N p).toDh))
        (nablaXPos N (D0h.deltaInterior N q).toDh) =
      let gp := interiorToGrid N p
      let gpXPrev : GridPt N := (⟨p.1.1, by have := p.1.2; omega⟩, gp.2)
      if q = p then ε gp + ε gpXPrev
      else if q.1.1 + 1 = p.1.1 ∧ q.2 = p.2 then -ε gpXPrev
      else if q.1.1 = p.1.1 + 1 ∧ q.2 = p.2 then -ε gp
      else 0 := by
  have hN2 : 2 ≤ N := interiorPt_two_le p
  have : NeZero N := ⟨by omega⟩
  have hh : stepSize N ≠ 0 := stepSize_ne_zero N
  let gp : GridPt N := interiorToGrid N p
  let gpXPrev : GridPt N := (⟨p.1.1, by have := p.1.2; omega⟩, gp.2)
  let gq : GridPt N := interiorToGrid N q
  let gqXPrev : GridPt N := (⟨q.1.1, by have := q.1.2; omega⟩, gq.2)
  have hne : gpXPrev ≠ gp := fun h ↦ by
    have := congrArg (fun r : GridPt N ↦ r.1.1) h
    dsimp [gpXPrev, gp] at this
    rw [interiorToGrid_fst] at this
    omega
  rw [D0h.toDh_deltaInterior, D0h.toDh_deltaInterior, l2Inner_def]
  have hterm : ∑ r : GridPt N,
      mulDh N ε (nablaXPos N (delta N gp)) r * nablaXPos N (delta N gq) r =
      (1 / stepSize N) * ε gpXPrev * nablaXPos N (delta N gq) gpXPrev +
        (-(1 / stepSize N)) * ε gp * nablaXPos N (delta N gq) gp := by
    have hrew : ∀ r : GridPt N,
        mulDh N ε (nablaXPos N (delta N gp)) r * nablaXPos N (delta N gq) r =
          ε r * (if r = gpXPrev then 1 / stepSize N
            else if r = gp then -(1 / stepSize N) else 0) *
            nablaXPos N (delta N gq) r := fun r ↦ by
      rw [mulDh_apply, nablaXPos_delta_interior_pt p r]
    simp_rw [hrew]
    exact sum_ite_two_mul hne (1 / stepSize N) ε _
  rw [hterm, nablaXPos_delta_interior_pt q gpXPrev, nablaXPos_delta_interior_pt q gp]
  have h1 : gpXPrev = gqXPrev ↔ q = p := by
    simp only [gpXPrev, gqXPrev, gp, gq, Prod.ext_iff, Fin.ext_iff, interiorToGrid_snd]
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by omega, by omega⟩
  have h2 : gp = gq ↔ q = p :=
    ⟨fun h ↦ (interiorToGrid_injective N h).symm, fun h ↦ by subst h; rfl⟩
  have h3 : gpXPrev = gq ↔ q.1.1 + 1 = p.1.1 ∧ q.2 = p.2 := by
    simp only [gpXPrev, gp, gq, Prod.ext_iff, Fin.ext_iff, interiorToGrid_fst,
      interiorToGrid_snd]
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by omega, by omega⟩
  have h4 : gp = gqXPrev ↔ q.1.1 = p.1.1 + 1 ∧ q.2 = p.2 := by
    simp only [gqXPrev, gp, gq, Prod.ext_iff, Fin.ext_iff, interiorToGrid_fst,
      interiorToGrid_snd]
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by omega, by omega⟩
  change stepSize N ^ 2 * ((1 / stepSize N) * ε gpXPrev *
      (if gpXPrev = gqXPrev then 1 / stepSize N
        else if gpXPrev = gq then -(1 / stepSize N) else 0) +
      -(1 / stepSize N) * ε gp *
      (if gp = gqXPrev then 1 / stepSize N
        else if gp = gq then -(1 / stepSize N) else 0)) = _
  simp only [h1, h2, h3, h4]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    dsimp only [gp, gpXPrev]
    split_ifs <;> first | (exfalso; omega) | (field_simp [hh]; ring)
  · have hqp : q ≠ p := fun h ↦ hpq h.symm
    simp only [hqp, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | (field_simp [hh]; ring)

private lemma l2Inner_mulDh_nablaYPos_deltaInterior (N : ℕ) (ε : Dh N) (p q : InteriorPt N) :
    l2Inner N (mulDh N ε (nablaYPos N (D0h.deltaInterior N p).toDh))
        (nablaYPos N (D0h.deltaInterior N q).toDh) =
      let gp := interiorToGrid N p
      let gpYPrev : GridPt N := (gp.1, ⟨p.2.1, by have := p.2.2; omega⟩)
      if q = p then ε gp + ε gpYPrev
      else if q.1 = p.1 ∧ q.2.1 + 1 = p.2.1 then -ε gpYPrev
      else if q.1 = p.1 ∧ q.2.1 = p.2.1 + 1 then -ε gp
      else 0 := by
  have hN2 : 2 ≤ N := interiorPt_two_le p
  have : NeZero N := ⟨by omega⟩
  have hh : stepSize N ≠ 0 := stepSize_ne_zero N
  let gp : GridPt N := interiorToGrid N p
  let gpYPrev : GridPt N := (gp.1, ⟨p.2.1, by have := p.2.2; omega⟩)
  let gq : GridPt N := interiorToGrid N q
  let gqYPrev : GridPt N := (gq.1, ⟨q.2.1, by have := q.2.2; omega⟩)
  have hne : gpYPrev ≠ gp := fun h ↦ by
    have := congrArg (fun r : GridPt N ↦ r.2.1) h
    dsimp [gpYPrev, gp] at this
    rw [interiorToGrid_snd] at this
    omega
  rw [D0h.toDh_deltaInterior, D0h.toDh_deltaInterior, l2Inner_def]
  have hterm : ∑ r : GridPt N,
      mulDh N ε (nablaYPos N (delta N gp)) r * nablaYPos N (delta N gq) r =
      (1 / stepSize N) * ε gpYPrev * nablaYPos N (delta N gq) gpYPrev +
        (-(1 / stepSize N)) * ε gp * nablaYPos N (delta N gq) gp := by
    have hrew : ∀ r : GridPt N,
        mulDh N ε (nablaYPos N (delta N gp)) r * nablaYPos N (delta N gq) r =
          ε r * (if r = gpYPrev then 1 / stepSize N
            else if r = gp then -(1 / stepSize N) else 0) *
            nablaYPos N (delta N gq) r := fun r ↦ by
      rw [mulDh_apply, nablaYPos_delta_interior_pt p r]
    simp_rw [hrew]
    exact sum_ite_two_mul hne (1 / stepSize N) ε _
  rw [hterm, nablaYPos_delta_interior_pt q gpYPrev, nablaYPos_delta_interior_pt q gp]
  have h1 : gpYPrev = gqYPrev ↔ q = p := by
    simp only [gpYPrev, gqYPrev, gp, gq, Prod.ext_iff, Fin.ext_iff, interiorToGrid_fst]
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by omega, by omega⟩
  have h2 : gp = gq ↔ q = p :=
    ⟨fun h ↦ (interiorToGrid_injective N h).symm, fun h ↦ by subst h; rfl⟩
  have h3 : gpYPrev = gq ↔ q.1 = p.1 ∧ q.2.1 + 1 = p.2.1 := by
    simp only [gpYPrev, gp, gq, Prod.ext_iff, Fin.ext_iff, interiorToGrid_fst,
      interiorToGrid_snd]
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by omega, by omega⟩
  have h4 : gp = gqYPrev ↔ q.1 = p.1 ∧ q.2.1 = p.2.1 + 1 := by
    simp only [gqYPrev, gp, gq, Prod.ext_iff, Fin.ext_iff, interiorToGrid_fst,
      interiorToGrid_snd]
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by omega, by omega⟩
  change stepSize N ^ 2 * ((1 / stepSize N) * ε gpYPrev *
      (if gpYPrev = gqYPrev then 1 / stepSize N
        else if gpYPrev = gq then -(1 / stepSize N) else 0) +
      -(1 / stepSize N) * ε gp *
      (if gp = gqYPrev then 1 / stepSize N
        else if gp = gq then -(1 / stepSize N) else 0)) = _
  simp only [h1, h2, h3, h4]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    dsimp only [gp, gpYPrev]
    split_ifs <;> first | (exfalso; omega) | (field_simp [hh]; ring)
  · have hqp : q ≠ p := fun h ↦ hpq h.symm
    simp only [hqp, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | (field_simp [hh]; ring)

private lemma l2Inner_nablaXPos_deltaInterior (N : ℕ) (p q : InteriorPt N) :
    l2Inner N (nablaXPos N (D0h.deltaInterior N p).toDh)
        (nablaXPos N (D0h.deltaInterior N q).toDh) =
      if p.2 = q.2 then Matrix.dirichletLaplacian1D (N - 1) 1 p.1 q.1 else 0 := by
  have hmul : mulDh N ⟨fun _ ↦ 1⟩ (nablaXPos N (D0h.deltaInterior N p).toDh) =
      nablaXPos N (D0h.deltaInterior N p).toDh := by
    ext r
    simp [mulDh_apply, NumericalAnalysis.DiscreteL2Space.mk_apply]
  rw [← hmul, l2Inner_mulDh_nablaXPos_deltaInterior]
  simp only [NumericalAnalysis.DiscreteL2Space.mk_apply, Matrix.dirichletLaplacian1D_apply,
    Matrix.poissonTridiag_apply, one_pow, div_one, one_mul]
  by_cases hpq : p = q
  · subst hpq; simp; norm_num
  · have hqp : q ≠ p := fun h ↦ hpq h.symm
    simp only [hqp, ↓reduceIte]
    split_ifs <;>
      first
      | exact False.elim (hpq (Prod.ext (Fin.ext ‹p.1.1 = q.1.1›) ‹p.2 = q.2›))
      | (exfalso; omega)
      | norm_num

private lemma l2Inner_nablaYPos_deltaInterior (N : ℕ) (p q : InteriorPt N) :
    l2Inner N (nablaYPos N (D0h.deltaInterior N p).toDh)
        (nablaYPos N (D0h.deltaInterior N q).toDh) =
      if p.1 = q.1 then Matrix.dirichletLaplacian1D (N - 1) 1 p.2 q.2 else 0 := by
  have hmul : mulDh N ⟨fun _ ↦ 1⟩ (nablaYPos N (D0h.deltaInterior N p).toDh) =
      nablaYPos N (D0h.deltaInterior N p).toDh := by
    ext r
    simp [mulDh_apply, NumericalAnalysis.DiscreteL2Space.mk_apply]
  rw [← hmul, l2Inner_mulDh_nablaYPos_deltaInterior]
  simp only [NumericalAnalysis.DiscreteL2Space.mk_apply, Matrix.dirichletLaplacian1D_apply,
    Matrix.poissonTridiag_apply, one_pow, div_one, one_mul]
  by_cases hpq : p = q
  · subst hpq; simp; norm_num
  · have hqp : q ≠ p := fun h ↦ hpq h.symm
    simp only [hqp, ↓reduceIte]
    split_ifs <;>
      first
      | exact False.elim (hpq (Prod.ext ‹p.1 = q.1› (Fin.ext ‹p.2.1 = q.2.1›)))
      | (exfalso; omega)
      | norm_num

/-- Exact identity `(δ_{i,j}, δ_{k,l})_{∇,h} = gramGrad N (i, j) (k, l)` matching the 5-point
Dirichlet Laplacian stencil (`main.tex:535–542`). -/
theorem gradInner_deltaInterior_eq_gramGrad (N : ℕ) (p q : InteriorPt N) :
    gradInner N (D0h.deltaInterior N p).toDh (D0h.deltaInterior N q).toDh = gramGrad N p q := by
  rw [gradInner_def, l2Inner_nablaXPos_deltaInterior, l2Inner_nablaYPos_deltaInterior,
    gramGrad_def, NumericalAnalysis.dirichletLaplacian2DMatrix_apply]

/-- Identification of `gramGrad N` with the Mathlib Gram matrix
`Matrix.gram ℝ (D0h.deltaInterior N)`. -/
theorem gramGrad_eq_matrix_gram (N : ℕ) [NeZero N] :
    gramGrad N = Matrix.gram ℝ (D0h.deltaInterior N) := by
  ext p q
  rw [Matrix.gram_apply, D0h.inner_eq_gradInner, gradInner_deltaInterior_eq_gramGrad]

theorem gramGrad_isSymm (N : ℕ) : (gramGrad N).IsSymm := by
  rw [gramGrad_def]
  exact NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix (N - 1) (N - 1) 1 1

theorem gramGrad_posDef (N : ℕ) : (gramGrad N).PosDef := by
  rw [gramGrad_def]
  exact NumericalAnalysis.posDef_dirichletLaplacian2DMatrix (N - 1) (N - 1) one_ne_zero one_ne_zero

/-- Linear system `RES(u) = G r(u)` (`main.tex:524`). -/
theorem resVec_eq_gramGrad_mulVec (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    resVec N βx βy ε f u = gramGrad N *ᵥ resRepCoords N βx βy ε f u := by
  ext q
  rw [resVec_apply N βx βy ε f u q, ← gradInner_resRep_eq, resRep_eq_sum_resRepCoords,
    ← D0h.inner_eq_gradInner]
  rw [sum_inner]
  simp only [inner_smul_left, conj_trivial, D0h.inner_eq_gradInner,
    gradInner_deltaInterior_eq_gramGrad]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsym : gramGrad N q p = gramGrad N p q := (gramGrad_isSymm N).apply p q
  rw [hsym, mul_comm]

/-- Quadratic form representation `LOSS(u) = r(u)^T G r(u)` (`main.tex:528`). -/
theorem robustLoss_eq_dotProduct_gramGrad (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    robustLoss N βx βy ε f u =
      dotProduct (resRepCoords N βx βy ε f u)
        (gramGrad N *ᵥ resRepCoords N βx βy ε f u) := by
  rw [robustLoss_def, ← D0h.inner_eq_gradInner]
  conv_lhs => rw [resRep_eq_sum_resRepCoords]
  have hgram := Matrix.star_dotProduct_gram_mulVec (D0h.deltaInterior N)
    (resRepCoords N βx βy ε f u) (resRepCoords N βx βy ε f u)
  rw [star_trivial, ← gramGrad_eq_matrix_gram] at hgram
  exact hgram.symm

theorem resRepCoords_eq_inv_gramGrad_mulVec (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    resRepCoords N βx βy ε f u = (gramGrad N)⁻¹ *ᵥ resVec N βx βy ε f u := by
  have hinv : (gramGrad N)⁻¹ * gramGrad N = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (gramGrad_posDef N).isUnit)
  rw [resVec_eq_gramGrad_mulVec N βx βy ε f u, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Inverse-Gram loss formula `LOSS(u) = RES(u)^T G⁻¹ RES(u)` (`main.tex:528`). -/
theorem robustLoss_eq_dotProduct_inv_gramGrad (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ)
    (f : Dh N) (u : D0h N) :
    robustLoss N βx βy ε f u =
      dotProduct (resVec N βx βy ε f u) ((gramGrad N)⁻¹ *ᵥ resVec N βx βy ε f u) := by
  rw [robustLoss_eq_dotProduct_gramGrad N βx βy ε f u, ← resVec_eq_gramGrad_mulVec,
    ← resRepCoords_eq_inv_gramGrad_mulVec, dotProduct_comm]

/-- Normalized gradient Gram matrix using `L^2_h`-orthonormal deltas `deltaNormInterior`, reusing
`NumericalAnalysis.dirichletLaplacian2DMatrix (N - 1) (N - 1) (stepSize N) (stepSize N)`. -/
noncomputable def gramGradNorm (N : ℕ) : Matrix (InteriorPt N) (InteriorPt N) ℝ :=
  NumericalAnalysis.dirichletLaplacian2DMatrix (N - 1) (N - 1) (stepSize N) (stepSize N)

theorem gramGradNorm_def (N : ℕ) :
    gramGradNorm N =
      NumericalAnalysis.dirichletLaplacian2DMatrix (N - 1) (N - 1) (stepSize N) (stepSize N) := by
  rw [gramGradNorm]

theorem gramGradNorm_eq_smul (N : ℕ) :
    gramGradNorm N = (stepSize N ^ 2)⁻¹ • gramGrad N := by
  ext p q
  rw [gramGradNorm_def, gramGrad_def, Matrix.smul_apply, smul_eq_mul,
    NumericalAnalysis.dirichletLaplacian2DMatrix_apply,
    NumericalAnalysis.dirichletLaplacian2DMatrix_apply]
  simp only [Matrix.dirichletLaplacian1D_apply, one_pow, div_one, one_mul, one_div]
  split_ifs <;> ring

private lemma deltaNormInterior_eq_smul (N : ℕ) (q : InteriorPt N) :
    D0h.deltaNormInterior N q = (N : ℝ) • D0h.deltaInterior N q := by
  ext p
  rw [← D0h.coe_toDh, D0h.toDh_deltaNormInterior, deltaNorm_apply, D0h.smul_apply,
    D0h.deltaInterior_apply]
  split_ifs <;> ring

theorem gradInner_deltaNormInterior_eq_gramGradNorm (N : ℕ) (p q : InteriorPt N) :
    gradInner N (D0h.deltaNormInterior N p).toDh (D0h.deltaNormInterior N q).toDh =
      gramGradNorm N p q := by
  have hN2 : 2 ≤ N := interiorPt_two_le p
  have : NeZero N := ⟨by omega⟩
  have hh : stepSize N ≠ 0 := stepSize_ne_zero N
  rw [deltaNormInterior_eq_smul, deltaNormInterior_eq_smul, D0h.toDh_smul, D0h.toDh_smul,
    gradInner_smul_left, gradInner_comm, gradInner_smul_left, gradInner_comm,
    gradInner_deltaInterior_eq_gramGrad, gramGradNorm_eq_smul, Matrix.smul_apply, smul_eq_mul]
  have hNinv : (stepSize N)⁻¹ = (N : ℝ) := by
    rw [stepSize_def, one_div, inv_inv]
  rw [← inv_pow, hNinv]
  ring

theorem gramGradNorm_eq_matrix_gram (N : ℕ) [NeZero N] :
    gramGradNorm N = Matrix.gram ℝ (D0h.deltaNormInterior N) := by
  ext p q
  rw [Matrix.gram_apply, D0h.inner_eq_gradInner, gradInner_deltaNormInterior_eq_gramGradNorm]

theorem gramGradNorm_isSymm (N : ℕ) : (gramGradNorm N).IsSymm := by
  rw [gramGradNorm_def]
  exact NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix (N - 1) (N - 1)
    (stepSize N) (stepSize N)

theorem gramGradNorm_posDef (N : ℕ) [NeZero N] : (gramGradNorm N).PosDef := by
  rw [gramGradNorm_def]
  exact NumericalAnalysis.posDef_dirichletLaplacian2DMatrix (N - 1) (N - 1)
    (stepSize_ne_zero N) (stepSize_ne_zero N)

/-- Coordinate vector of `resRep` in the normalized basis `D0h.deltaNormInteriorBasis N`. -/
noncomputable def resRepCoordsNorm (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) : InteriorPt N → ℝ :=
  fun q ↦ (D0h.deltaNormInteriorBasis N).repr (resRep N βx βy ε f u) q

theorem resRepCoordsNorm_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    resRepCoordsNorm N βx βy ε f u =
      fun q ↦ (D0h.deltaNormInteriorBasis N).repr (resRep N βx βy ε f u) q := by rfl

@[simp]
theorem resRepCoordsNorm_apply (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) (q : InteriorPt N) :
    resRepCoordsNorm N βx βy ε f u q =
      (D0h.deltaNormInteriorBasis N).repr (resRep N βx βy ε f u) q := by rfl

private lemma resRep_eq_sum_resRepCoordsNorm (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ)
    (f : Dh N) (u : D0h N) :
    resRep N βx βy ε f u =
      ∑ q : InteriorPt N, resRepCoordsNorm N βx βy ε f u q • D0h.deltaNormInterior N q := by
  have h := (D0h.deltaNormInteriorBasis N).sum_repr (resRep N βx βy ε f u)
  rw [← h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [resRepCoordsNorm_apply, D0h.deltaNormInteriorBasis_apply]

/-- Normalized residual vector `RES_norm(u)_{i,j} = b(u, δ̃_{i,j}) - l(δ̃_{i,j})`. -/
noncomputable def resVecNorm (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) : InteriorPt N → ℝ :=
  fun q ↦ advDiffBilin N βx βy ε u (D0h.deltaNormInterior N q) -
    advDiffRhs N f (D0h.deltaNormInterior N q)

theorem resVecNorm_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    resVecNorm N βx βy ε f u =
      fun q ↦ advDiffBilin N βx βy ε u (D0h.deltaNormInterior N q) -
        advDiffRhs N f (D0h.deltaNormInterior N q) := by rfl

@[simp]
theorem resVecNorm_apply (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N)
    (q : InteriorPt N) :
    resVecNorm N βx βy ε f u q =
      advDiffBilin N βx βy ε u (D0h.deltaNormInterior N q) -
        advDiffRhs N f (D0h.deltaNormInterior N q) := by rfl

theorem resVecNorm_eq_gramGradNorm_mulVec (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    resVecNorm N βx βy ε f u = gramGradNorm N *ᵥ resRepCoordsNorm N βx βy ε f u := by
  ext q
  rw [resVecNorm_apply N βx βy ε f u q, ← gradInner_resRep_eq, resRep_eq_sum_resRepCoordsNorm,
    ← D0h.inner_eq_gradInner, sum_inner]
  simp only [inner_smul_left, conj_trivial, D0h.inner_eq_gradInner,
    gradInner_deltaNormInterior_eq_gramGradNorm]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsym : gramGradNorm N q p = gramGradNorm N p q := (gramGradNorm_isSymm N).apply p q
  rw [hsym, mul_comm]

theorem robustLoss_eq_dotProduct_inv_gramGradNorm (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ)
    (f : Dh N) (u : D0h N) :
    robustLoss N βx βy ε f u =
      dotProduct (resVecNorm N βx βy ε f u)
        ((gramGradNorm N)⁻¹ *ᵥ resVecNorm N βx βy ε f u) := by
  have hquad : robustLoss N βx βy ε f u =
      dotProduct (resRepCoordsNorm N βx βy ε f u)
        (gramGradNorm N *ᵥ resRepCoordsNorm N βx βy ε f u) := by
    rw [robustLoss_def, ← D0h.inner_eq_gradInner]
    conv_lhs => rw [resRep_eq_sum_resRepCoordsNorm]
    have hgram := Matrix.star_dotProduct_gram_mulVec (D0h.deltaNormInterior N)
      (resRepCoordsNorm N βx βy ε f u) (resRepCoordsNorm N βx βy ε f u)
    rw [star_trivial, ← gramGradNorm_eq_matrix_gram] at hgram
    exact hgram.symm
  have hinv : (gramGradNorm N)⁻¹ * gramGradNorm N = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (gramGradNorm_posDef N).isUnit)
  have hcoord : resRepCoordsNorm N βx βy ε f u =
      (gramGradNorm N)⁻¹ *ᵥ resVecNorm N βx βy ε f u := by
    rw [resVecNorm_eq_gramGradNorm_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [hquad, ← resVecNorm_eq_gramGradNorm_mulVec, ← hcoord, dotProduct_comm]

/-- **Scaling discrepancy (`main.tex:535–542`)**: for every `N ≥ 2` and interior node `p`, the
unnormalized Kronecker delta has diagonal inner product `4`, whereas eq. (`eq:gram`) writes
`4 h⁻²` (which corresponds to the `L^2_h`-orthonormalized delta `deltaNormInterior`). -/
theorem gramGrad_delta_ne_hInvSq (N : ℕ) (hN : 2 ≤ N) (p : InteriorPt N) :
    gradInner N (D0h.deltaInterior N p).toDh (D0h.deltaInterior N p).toDh = 4 ∧
      gradInner N (D0h.deltaInterior N p).toDh (D0h.deltaInterior N p).toDh ≠
        4 * (stepSize N ^ 2)⁻¹ := by
  have hdiag : gradInner N (D0h.deltaInterior N p).toDh (D0h.deltaInterior N p).toDh = 4 := by
    rw [gradInner_deltaInterior_eq_gramGrad, gramGrad_apply]
    simp
  refine ⟨hdiag, ?_⟩
  rw [hdiag, stepSize_def, one_div, inv_pow, inv_inv]
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  intro heq
  nlinarith

/-! ### 2. LU Factorization and Triangular Solve Order (`main.tex:608–621, 1642–1646`) -/

/-- **Sharp repair of the LU solve order**: if `G = L * U` with invertible `L` and `U`, then
forward-solving `L *ᵥ z = res` followed by backward-solving `U *ᵥ q = z` yields `G *ᵥ q = res`
and `res ⬝ᵥ q = res ⬝ᵥ (G⁻¹ *ᵥ res)`. -/
theorem loss_of_lu_solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L U : Matrix ι ι ℝ) (res z q : ι → ℝ)
    (hLU : G = L * U) (hL : IsUnit L) (hU : IsUnit U)
    (hz : L *ᵥ z = res) (hq : U *ᵥ q = z) :
    G *ᵥ q = res ∧ dotProduct res q = dotProduct res (G⁻¹ *ᵥ res) := by
  have hGq : G *ᵥ q = res := by
    rw [hLU, ← Matrix.mulVec_mulVec, hq, hz]
  have hG : IsUnit G := hLU ▸ hL.mul hU
  have hGinv : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hq_inv : q = G⁻¹ *ᵥ res := by
    calc q = (1 : Matrix ι ι ℝ) *ᵥ q := (Matrix.one_mulVec q).symm
      _ = (G⁻¹ * G) *ᵥ q := by rw [hGinv]
      _ = G⁻¹ *ᵥ (G *ᵥ q) := (Matrix.mulVec_mulVec q G⁻¹ G).symm
      _ = G⁻¹ *ᵥ res := by rw [hGq]
  exact ⟨hGq, by rw [hq_inv]⟩

/-- Explicit unit lower-triangular factor `L3` of `gramGrad 3` in lexicographic order over
`InteriorPt 3 = Fin 2 × Fin 2`. -/
noncomputable def L3 : Matrix (InteriorPt 3) (InteriorPt 3) ℝ :=
  Matrix.of fun p q ↦
    match p.1.1, p.2.1, q.1.1, q.2.1 with
    | 0, 0, 0, 0 => 1
    | 0, 1, 0, 0 => -(1 / 4)
    | 0, 1, 0, 1 => 1
    | 1, 0, 0, 0 => -(1 / 4)
    | 1, 0, 0, 1 => -(1 / 15)
    | 1, 0, 1, 0 => 1
    | 1, 1, 0, 1 => -(4 / 15)
    | 1, 1, 1, 0 => -(2 / 7)
    | 1, 1, 1, 1 => 1
    | _, _, _, _ => 0

/-- Explicit upper-triangular factor `U3` of `gramGrad 3` in lexicographic order over
`InteriorPt 3 = Fin 2 × Fin 2`. -/
noncomputable def U3 : Matrix (InteriorPt 3) (InteriorPt 3) ℝ :=
  Matrix.of fun p q ↦
    match p.1.1, p.2.1, q.1.1, q.2.1 with
    | 0, 0, 0, 0 => 4
    | 0, 0, 0, 1 => -1
    | 0, 0, 1, 0 => -1
    | 0, 1, 0, 1 => 15 / 4
    | 0, 1, 1, 0 => -(1 / 4)
    | 0, 1, 1, 1 => -1
    | 1, 0, 1, 0 => 56 / 15
    | 1, 0, 1, 1 => -(16 / 15)
    | 1, 1, 1, 1 => 24 / 7
    | _, _, _, _ => 0

theorem L3_def :
    L3 = Matrix.of fun p q ↦
      match p.1.1, p.2.1, q.1.1, q.2.1 with
      | 0, 0, 0, 0 => 1
      | 0, 1, 0, 0 => -(1 / 4)
      | 0, 1, 0, 1 => 1
      | 1, 0, 0, 0 => -(1 / 4)
      | 1, 0, 0, 1 => -(1 / 15)
      | 1, 0, 1, 0 => 1
      | 1, 1, 0, 1 => -(4 / 15)
      | 1, 1, 1, 0 => -(2 / 7)
      | 1, 1, 1, 1 => 1
      | _, _, _, _ => 0 := by
  ext p q
  rw [L3]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> rfl

theorem U3_def :
    U3 = Matrix.of fun p q ↦
      match p.1.1, p.2.1, q.1.1, q.2.1 with
      | 0, 0, 0, 0 => 4
      | 0, 0, 0, 1 => -1
      | 0, 0, 1, 0 => -1
      | 0, 1, 0, 1 => 15 / 4
      | 0, 1, 1, 0 => -(1 / 4)
      | 0, 1, 1, 1 => -1
      | 1, 0, 1, 0 => 56 / 15
      | 1, 0, 1, 1 => -(16 / 15)
      | 1, 1, 1, 1 => 24 / 7
      | _, _, _, _ => 0 := by
  ext p q
  rw [U3]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> rfl

/-- Test residual vector `res3` supported at `(0, 0) : InteriorPt 3`. -/
def res3 : InteriorPt 3 → ℝ := fun q ↦ if q = (0, 0) then 1 else 0

theorem res3_def : res3 = fun q ↦ if q = (0, 0) then 1 else 0 := by
  ext q
  rw [res3]

private noncomputable def z3Rev : InteriorPt 3 → ℝ :=
  fun q ↦ if q = (0, 0) then 1 / 4 else 0

private noncomputable def q3Rev : InteriorPt 3 → ℝ :=
  fun q ↦
    match q.1.1, q.2.1 with
    | 0, 0 => 1 / 4
    | 0, 1 => 1 / 16
    | 1, 0 => 1 / 15
    | _, _ => 1 / 28

private noncomputable def x3True : InteriorPt 3 → ℝ :=
  fun q ↦
    match q.1.1, q.2.1 with
    | 0, 0 => 7 / 24
    | 0, 1 => 1 / 12
    | 1, 0 => 1 / 12
    | _, _ => 1 / 24

private lemma sum_interiorPt3 (f : InteriorPt 3 → ℝ) :
    (∑ r : InteriorPt 3, f r) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  change (∑ r : Fin 2 × Fin 2, f r) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

theorem L3_unitLower :
    (∀ p q : InteriorPt 3, (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) → L3 p q = 0) ∧
      (∀ p : InteriorPt 3, L3 p p = 1) := by
  constructor
  · intro p q hpq
    rw [L3_def]
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp_all
  · intro p
    rw [L3_def]
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp

theorem U3_upper :
    ∀ p q : InteriorPt 3, (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) → U3 p q = 0 := by
  intro p q hqp
  rw [U3_def]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    simp_all

theorem L3_mul_U3 : L3 * U3 = gramGrad 3 := by
  ext p q
  rw [Matrix.mul_apply, sum_interiorPt3, L3_def, U3_def, gramGrad_apply]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    simp <;> norm_num

theorem isUnit_L3 : IsUnit L3 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (L3 *ᵥ x) (0, 0) = (L3 *ᵥ y) (0, 0) := congrFun hxy (0, 0)
  have h1 : (L3 *ᵥ x) (0, 1) = (L3 *ᵥ y) (0, 1) := congrFun hxy (0, 1)
  have h2 : (L3 *ᵥ x) (1, 0) = (L3 *ᵥ y) (1, 0) := congrFun hxy (1, 0)
  have h3 : (L3 *ᵥ x) (1, 1) = (L3 *ᵥ y) (1, 1) := congrFun hxy (1, 1)
  simp only [Matrix.mulVec, dotProduct, sum_interiorPt3, L3_def, Matrix.of_apply]
    at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  ext p
  rcases p with ⟨p1, p2⟩
  fin_cases p1 <;> fin_cases p2 <;> dsimp <;> linarith

theorem isUnit_U3 : IsUnit U3 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (U3 *ᵥ x) (0, 0) = (U3 *ᵥ y) (0, 0) := congrFun hxy (0, 0)
  have h1 : (U3 *ᵥ x) (0, 1) = (U3 *ᵥ y) (0, 1) := congrFun hxy (0, 1)
  have h2 : (U3 *ᵥ x) (1, 0) = (U3 *ᵥ y) (1, 0) := congrFun hxy (1, 0)
  have h3 : (U3 *ᵥ x) (1, 1) = (U3 *ᵥ y) (1, 1) := congrFun hxy (1, 1)
  simp only [Matrix.mulVec, dotProduct, sum_interiorPt3, U3_def, Matrix.of_apply]
    at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  ext p
  rcases p with ⟨p1, p2⟩
  fin_cases p1 <;> fin_cases p2 <;> dsimp <;> linarith

/-- **Discrepancy (`main.tex:617–619, 1645–1646`)**: solving the reversed triangular
systems `U3 *ᵥ z = res3`, `L3 *ᵥ q = z` for `gramGrad 3 = L3 * U3` produces a vector `q` with
`gramGrad 3 *ᵥ q ≠ res3` and gives the wrong scalar loss `1 / 4 ≠ 7 / 24`. -/
theorem lu_reversed_solve_fails_at_N3 :
    ∃ z q : InteriorPt 3 → ℝ,
      U3 *ᵥ z = res3 ∧
      L3 *ᵥ q = z ∧
      gramGrad 3 *ᵥ q ≠ res3 ∧
      dotProduct res3 q = 1 / 4 ∧
      dotProduct res3 ((gramGrad 3)⁻¹ *ᵥ res3) = 7 / 24 ∧
      dotProduct res3 q ≠ dotProduct res3 ((gramGrad 3)⁻¹ *ᵥ res3) := by
  have hGinv : (gramGrad 3)⁻¹ * gramGrad 3 = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (gramGrad_posDef 3).isUnit)
  have hx : gramGrad 3 *ᵥ x3True = res3 := by
    ext p
    rw [Matrix.mulVec, dotProduct, sum_interiorPt3, res3_def]
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp [gramGrad_apply, x3True] <;> norm_num
  have hinv : (gramGrad 3)⁻¹ *ᵥ res3 = x3True := by
    rw [← hx, Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
  refine ⟨z3Rev, q3Rev, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [Matrix.mulVec, dotProduct, sum_interiorPt3, U3_def, res3_def]
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp [z3Rev]
  · ext p
    rw [Matrix.mulVec, dotProduct, sum_interiorPt3, L3_def]
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp [z3Rev, q3Rev] <;> norm_num
  · intro heq
    have h0 : (gramGrad 3 *ᵥ q3Rev) (0, 0) = res3 (0, 0) := congrFun heq (0, 0)
    rw [Matrix.mulVec, dotProduct, sum_interiorPt3, res3_def] at h0
    simp only [gramGrad_apply, q3Rev] at h0
    norm_num at h0
  · rw [dotProduct, sum_interiorPt3, res3_def]
    simp [q3Rev]
  · rw [hinv, dotProduct, sum_interiorPt3, res3_def]
    simp [x3True]
  · rw [hinv, dotProduct, dotProduct, sum_interiorPt3, sum_interiorPt3, res3_def]
    simp [q3Rev, x3True]
    norm_num

/-! ### 3. Residual Definitions (`eq:RES1, eq:RES2, eq:RES4, eq:RES5`) -/

/-- Printed residual `RES₁(u) = Δu + f₁` for Section 3.1 (`eq:RES1`, `main.tex:596`). -/
noncomputable def res1Printed (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  laplacian2D u x + fEx1 x

theorem res1Printed_def (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    res1Printed u x = laplacian2D u x + fEx1 x := by
  rw [res1Printed]

theorem res1Printed_uEx1_eq_zero (x : ℝ × ℝ) : res1Printed uEx1 x = 0 := by
  rw [res1Printed_def, ← neg_laplacian2D_uEx1 x]
  ring

/-- Printed residual `RES₂(u) = Δu + f₂` for Section 3.2 (`eq:RES2`, `main.tex:680`). -/
noncomputable def res2Printed (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  laplacian2D u x + fEx2 x

theorem res2Printed_def (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    res2Printed u x = laplacian2D u x + fEx2 x := by
  rw [res2Printed]

theorem res2Printed_uEx2_eq_zero (x : ℝ × ℝ) : res2Printed uEx2 x = 0 := by
  rw [res2Printed_def, ← neg_laplacian2D_uEx2 x]
  ring

/-- Literal printed residual `RES₄(u) = Δu + f₄` from Section 3.4 (`eq:RES4`, `main.tex:831`). -/
noncomputable def res4Printed (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  laplacian2D u x + fEx4 x

theorem res4Printed_def (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    res4Printed u x = laplacian2D u x + fEx4 x := by
  rw [res4Printed]

/-- Sharp residual `RES_{4,sharp}(u) = ∇ · (ε(x₂) ∇u) - f₄` matching `main.tex:815`. -/
noncomputable def res4Sharp (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialX (fun z ↦ diffCoeff4 z.2 * partialX u z) x +
    partialY (fun z ↦ diffCoeff4 z.2 * partialY u z) x - fEx4 x

theorem res4Sharp_def (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    res4Sharp u x =
      partialX (fun z ↦ diffCoeff4 z.2 * partialX u z) x +
        partialY (fun z ↦ diffCoeff4 z.2 * partialY u z) x - fEx4 x := by
  rw [res4Sharp]

theorem res4Sharp_uEx4Sharp_eq_zero (x : ℝ × ℝ) : res4Sharp uEx4Sharp x = 0 := by
  rw [res4Sharp_def, div_diffCoeff4_grad_uEx4Sharp x, sub_self]

/-- **Discrepancy (`eq:RES4`, `main.tex:831`)**: at `(1/2, 1/2) ∈ (0, 1)^2`, the
literally printed residual `RES₄(u₄) = Δu₄ + f₄` evaluates to `-8 π²`. -/
theorem res4Printed_uEx4Sharp_at_half :
    res4Printed uEx4Sharp (1 / 2, 1 / 2) = -8 * Real.pi ^ 2 := by
  have hlin (x : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hx1 (z : ℝ × ℝ) : partialX uEx4Sharp z =
      Real.pi * Real.cos (Real.pi * z.1) * Real.sin (Real.pi * z.2) := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ uEx4Sharp (t, z.2)) =
        fun t ↦ Real.sin (Real.pi * t) * Real.sin (Real.pi * z.2) :=
      funext fun t ↦ uEx4Sharp_def (t, z.2)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
        (Real.pi * Real.cos (Real.pi * z.1)) z.1 :=
      ((Real.hasDerivAt_sin (Real.pi * z.1)).comp z.1 (hlin z.1)).congr_deriv (by ring)
    rw [hfun]
    exact (hsin.mul_const (Real.sin (Real.pi * z.2))).deriv
  have hy1 (z : ℝ × ℝ) : partialY uEx4Sharp z =
      Real.pi * Real.sin (Real.pi * z.1) * Real.cos (Real.pi * z.2) := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ uEx4Sharp (z.1, s)) =
        fun s ↦ Real.sin (Real.pi * z.1) * Real.sin (Real.pi * s) :=
      funext fun s ↦ uEx4Sharp_def (z.1, s)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
        (Real.pi * Real.cos (Real.pi * z.2)) z.2 :=
      ((Real.hasDerivAt_sin (Real.pi * z.2)).comp z.2 (hlin z.2)).congr_deriv (by ring)
    rw [hfun, (hsin.const_mul (Real.sin (Real.pi * z.1))).deriv]
    ring
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
      (-Real.pi * Real.sin (Real.pi * (1 / 2))) (1 / 2) :=
    ((Real.hasDerivAt_cos (Real.pi * (1 / 2))).comp (1 / 2 : ℝ) (hlin (1 / 2))).congr_deriv
      (by ring)
  have hxx : partialX (partialX uEx4Sharp) (1 / 2, 1 / 2) = -Real.pi ^ 2 := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ partialX uEx4Sharp (t, (1 / 2 : ℝ))) =
        fun t ↦ Real.pi * Real.sin (Real.pi * (1 / 2)) * Real.cos (Real.pi * t) := by
      ext t; rw [hx1 (t, (1 / 2 : ℝ))]; ring
    rw [hfun, (hcos.const_mul (Real.pi * Real.sin (Real.pi * (1 / 2)))).deriv,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  have hyy : partialY (partialY uEx4Sharp) (1 / 2, 1 / 2) = -Real.pi ^ 2 := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ partialY uEx4Sharp ((1 / 2 : ℝ), s)) =
        fun s ↦ Real.pi * Real.sin (Real.pi * (1 / 2)) * Real.cos (Real.pi * s) := by
      ext s; rw [hy1 ((1 / 2 : ℝ), s)]
    rw [hfun, (hcos.const_mul (Real.pi * Real.sin (Real.pi * (1 / 2)))).deriv,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  rw [res4Printed_def, laplacian2D_def, hxx, hyy, fEx4_def, diffCoeff4_def,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- **Discrepancy (`eq:RES4`, `main.tex:831`)**: `RES₄(u₄) = Δu₄ + f₄ ≠ 0` at
`(1/2, 1/2) ∈ (0, 1)^2` on the sharp exact solution `uEx4Sharp`. -/
theorem res4Printed_uEx4Sharp_ne_zero :
    res4Printed uEx4Sharp (1 / 2, 1 / 2) ≠ 0 := by
  rw [res4Printed_uEx4Sharp_at_half]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)

/-- Printed residual `RES₅(u) = Δu + f₅` from Section 3.5 (`main.tex:898`) with exact
`fEx5Exact`. -/
noncomputable def res5Printed (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  laplacian2D u x + fEx5Exact x

theorem res5Printed_def (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    res5Printed u x = laplacian2D u x + fEx5Exact x := by
  rw [res5Printed]

/-- Sharp residual `RES_{5,sharp}(u) = Δu - f₅` matching `Δu = f₅` in `main.tex:883`. -/
noncomputable def res5Sharp (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  laplacian2D u x - fEx5Exact x

theorem res5Sharp_def (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    res5Sharp u x = laplacian2D u x - fEx5Exact x := by
  rw [res5Sharp]

theorem res5Sharp_uEx5_eq_zero (x : ℝ × ℝ) : res5Sharp uEx5 x = 0 := by
  rw [res5Sharp_def, laplacian2D_uEx5 x, sub_self]

/-- **Discrepancy (`eq:RES5`, `main.tex:898`)**: at `(1/2, 1/2) ∈ (0, 1)^2`, the printed
residual `RES₅(u₅) = Δu₅ + f₅` evaluates to `-(11/5) π²`. -/
theorem res5Printed_uEx5_at_half :
    res5Printed uEx5 (1 / 2, 1 / 2) = -(11 / 5 : ℝ) * Real.pi ^ 2 := by
  rw [res5Printed_def, laplacian2D_uEx5, fEx5Exact_def,
    show (100 : ℝ) * (1 / 2 - 1 / 2) = 0 by ring, Real.tanh_zero,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- **Discrepancy (`eq:RES5`, `main.tex:898`)**: `RES₅(u₅) = Δu₅ + f₅ ≠ 0` at
`(1/2, 1/2) ∈ (0, 1)^2`. -/
theorem res5Printed_uEx5_ne_zero :
    res5Printed uEx5 (1 / 2, 1 / 2) ≠ 0 := by
  rw [res5Printed_uEx5_at_half]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)

/-! ### 4. Varying-Diffusion Gram Matrix (`main.tex:836–853`, `eq:varygram`) -/

/-- Weighted discrete gradient inner product
`(ε ∇_{x+} u, ∇_{x+} v)_h + (ε ∇_{y+} u, ∇_{y+} v)_h`. -/
noncomputable def weightedGradInner (N : ℕ) (ε u v : Dh N) : ℝ :=
  l2Inner N (mulDh N ε (nablaXPos N u)) (nablaXPos N v) +
    l2Inner N (mulDh N ε (nablaYPos N u)) (nablaYPos N v)

theorem weightedGradInner_def (N : ℕ) (ε u v : Dh N) :
    weightedGradInner N ε u v =
      l2Inner N (mulDh N ε (nablaXPos N u)) (nablaXPos N v) +
        l2Inner N (mulDh N ε (nablaYPos N u)) (nablaYPos N v) := by
  rw [weightedGradInner]

private lemma weightedGradInner_comm (N : ℕ) (ε u v : Dh N) :
    weightedGradInner N ε u v = weightedGradInner N ε v u := by
  simp only [weightedGradInner_def, l2Inner_def, mulDh_apply]
  congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma weightedGradInner_add_left (N : ℕ) (ε u₁ u₂ v : Dh N) :
    weightedGradInner N ε (u₁ + u₂) v =
      weightedGradInner N ε u₁ v + weightedGradInner N ε u₂ v := by
  simp only [weightedGradInner_def, map_add]
  have hx : mulDh N ε (nablaXPos N u₁ + nablaXPos N u₂) =
      mulDh N ε (nablaXPos N u₁) + mulDh N ε (nablaXPos N u₂) := by
    ext p; simp only [mulDh_apply, NumericalAnalysis.DiscreteL2Space.add_apply]; ring
  have hy : mulDh N ε (nablaYPos N u₁ + nablaYPos N u₂) =
      mulDh N ε (nablaYPos N u₁) + mulDh N ε (nablaYPos N u₂) := by
    ext p; simp only [mulDh_apply, NumericalAnalysis.DiscreteL2Space.add_apply]; ring
  rw [hx, hy, l2Inner_add_left, l2Inner_add_left]
  ring

private lemma weightedGradInner_add_right (N : ℕ) (ε u v₁ v₂ : Dh N) :
    weightedGradInner N ε u (v₁ + v₂) =
      weightedGradInner N ε u v₁ + weightedGradInner N ε u v₂ := by
  rw [weightedGradInner_comm, weightedGradInner_add_left, weightedGradInner_comm N ε v₁ u,
    weightedGradInner_comm N ε v₂ u]

private lemma weightedGradInner_smul_left (N : ℕ) (c : ℝ) (ε u v : Dh N) :
    weightedGradInner N ε (c • u) v = c * weightedGradInner N ε u v := by
  simp only [weightedGradInner_def, map_smul]
  have hx : mulDh N ε (c • nablaXPos N u) = c • mulDh N ε (nablaXPos N u) := by
    ext p; simp only [mulDh_apply, NumericalAnalysis.DiscreteL2Space.smul_apply]; ring
  have hy : mulDh N ε (c • nablaYPos N u) = c • mulDh N ε (nablaYPos N u) := by
    ext p; simp only [mulDh_apply, NumericalAnalysis.DiscreteL2Space.smul_apply]; ring
  rw [hx, hy, l2Inner_smul_left, l2Inner_smul_left]
  ring

private lemma weightedGradInner_smul_right (N : ℕ) (c : ℝ) (ε u v : Dh N) :
    weightedGradInner N ε u (c • v) = c * weightedGradInner N ε u v := by
  rw [weightedGradInner_comm, weightedGradInner_smul_left, weightedGradInner_comm]

private lemma weightedGradInner_sum_left {ι : Type*} (s : Finset ι) (N : ℕ) (ε : Dh N)
    (u : ι → Dh N) (v : Dh N) :
    weightedGradInner N ε (∑ i ∈ s, u i) v = ∑ i ∈ s, weightedGradInner N ε (u i) v := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [weightedGradInner_def, l2Inner_def, mulDh_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weightedGradInner_add_left, ih]

private lemma weightedGradInner_sum_right {ι : Type*} (s : Finset ι) (N : ℕ) (ε : Dh N)
    (u : Dh N) (v : ι → Dh N) :
    weightedGradInner N ε u (∑ j ∈ s, v j) = ∑ j ∈ s, weightedGradInner N ε u (v j) := by
  rw [weightedGradInner_comm, weightedGradInner_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ weightedGradInner_comm N ε (v j) u

/-- Varying-diffusion Gram matrix `Ĝ` from `main.tex:840–845` (`eq:varygram`). -/
noncomputable def weightedGradMatrix (N : ℕ) (ε : Dh N) :
    Matrix (InteriorPt N) (InteriorPt N) ℝ :=
  Matrix.of fun p q ↦
    let gp := interiorToGrid N p
    let gpXPrev : GridPt N := (⟨p.1.1, by have := p.1.2; omega⟩, gp.2)
    let gpYPrev : GridPt N := (gp.1, ⟨p.2.1, by have := p.2.2; omega⟩)
    if q = p then 2 * ε gp + ε gpXPrev + ε gpYPrev
    else if q.1.1 + 1 = p.1.1 ∧ q.2 = p.2 then -ε gpXPrev
    else if q.1.1 = p.1.1 + 1 ∧ q.2 = p.2 then -ε gp
    else if q.1 = p.1 ∧ q.2.1 = p.2.1 + 1 then -ε gp
    else if q.1 = p.1 ∧ q.2.1 + 1 = p.2.1 then -ε gpYPrev
    else 0

theorem weightedGradMatrix_def (N : ℕ) (ε : Dh N) :
    weightedGradMatrix N ε = Matrix.of fun p q ↦
      let gp := interiorToGrid N p
      let gpXPrev : GridPt N := (⟨p.1.1, by have := p.1.2; omega⟩, gp.2)
      let gpYPrev : GridPt N := (gp.1, ⟨p.2.1, by have := p.2.2; omega⟩)
      if q = p then 2 * ε gp + ε gpXPrev + ε gpYPrev
      else if q.1.1 + 1 = p.1.1 ∧ q.2 = p.2 then -ε gpXPrev
      else if q.1.1 = p.1.1 + 1 ∧ q.2 = p.2 then -ε gp
      else if q.1 = p.1 ∧ q.2.1 = p.2.1 + 1 then -ε gp
      else if q.1 = p.1 ∧ q.2.1 + 1 = p.2.1 then -ε gpYPrev
      else 0 := by
  rw [weightedGradMatrix]

/-- Exact 5-point formula for `weightedGradInner` on interior Kronecker deltas, matching
`main.tex:840–845`. -/
theorem weightedGradInner_deltaInterior (N : ℕ) (ε : Dh N) (p q : InteriorPt N) :
    weightedGradInner N ε (D0h.deltaInterior N p).toDh (D0h.deltaInterior N q).toDh =
      weightedGradMatrix N ε p q := by
  rw [weightedGradInner_def, l2Inner_mulDh_nablaXPos_deltaInterior,
    l2Inner_mulDh_nablaYPos_deltaInterior, weightedGradMatrix_def, Matrix.of_apply]
  dsimp only
  have hxy : ∀ {a b : InteriorPt N},
      (a.1.1 + 1 = b.1.1 ∨ a.1.1 = b.1.1 + 1) → a.1 = b.1 → False := by
    intro a b h hx
    have := congrArg Fin.val hx
    omega
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact False.elim (hxy (Or.inl ‹q.1.1 + 1 = p.1.1 ∧ q.2 = p.2›.1)
        ‹q.1 = p.1 ∧ q.2.1 + 1 = p.2.1›.1)
    | exact False.elim (hxy (Or.inl ‹q.1.1 + 1 = p.1.1 ∧ q.2 = p.2›.1)
        ‹q.1 = p.1 ∧ q.2.1 = p.2.1 + 1›.1)
    | exact False.elim (hxy (Or.inr ‹q.1.1 = p.1.1 + 1 ∧ q.2 = p.2›.1)
        ‹q.1 = p.1 ∧ q.2.1 + 1 = p.2.1›.1)
    | exact False.elim (hxy (Or.inr ‹q.1.1 = p.1.1 + 1 ∧ q.2 = p.2›.1)
        ‹q.1 = p.1 ∧ q.2.1 = p.2.1 + 1›.1)
    | (exfalso; omega)
    | ring

theorem weightedGradMatrix_isSymm (N : ℕ) (ε : Dh N) : (weightedGradMatrix N ε).IsSymm := by
  refine Matrix.IsSymm.ext fun p q ↦ ?_
  rw [← weightedGradInner_deltaInterior, ← weightedGradInner_deltaInterior, weightedGradInner_comm]

theorem weightedGradMatrix_posDef (N : ℕ) {ε : Dh N} (hε : ∀ p : GridPt N, 0 < ε p) :
    (weightedGradMatrix N ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (weightedGradMatrix_isSymm N ε)) fun x hx ↦ ?_
  by_cases hN : N < 2
  · exact False.elim (hx (funext fun a ↦ by have := a.1.2; omega))
  · have : NeZero N := ⟨by omega⟩
    rw [star_trivial]
    let u : D0h N := ∑ p : InteriorPt N, x p • D0h.deltaInterior N p
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hx
      exact funext
        ((Fintype.linearIndependent_iff.mp (D0h.deltaInterior_linearIndependent N)) x hu0)
    have hquad : dotProduct x (weightedGradMatrix N ε *ᵥ x) =
        weightedGradInner N ε u.toDh u.toDh := by
      have hlin : u.toDh = ∑ p : InteriorPt N, x p • (D0h.deltaInterior N p).toDh := by
        rw [← D0h.toDhLinear_apply u, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, D0h.toDhLinear_apply]
      rw [hlin, weightedGradInner_sum_left]
      simp_rw [weightedGradInner_sum_right, weightedGradInner_smul_left,
        weightedGradInner_smul_right, weightedGradInner_deltaInterior]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hsym : weightedGradMatrix N ε p q = weightedGradMatrix N ε q p :=
        (weightedGradMatrix_isSymm N ε).apply q p
      rw [hsym]
      ring
    rw [hquad, weightedGradInner_def, l2Inner_def, l2Inner_def]
    let εMin : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
    have hεMin_pos : 0 < εMin := by
      obtain ⟨p0, _, hp0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ε
      dsimp [εMin]
      rw [hp0]
      exact hε p0
    have hεMin_le : ∀ r : GridPt N, εMin ≤ ε r := fun r ↦
      Finset.inf'_le (f := ε) (Finset.mem_univ r)
    have hgrad_pos : 0 < gradInner N u.toDh u.toDh := by
      have hnn := gradInner_self_nonneg N u.toDh
      have hne0 : gradInner N u.toDh u.toDh ≠ 0 := by
        rw [ne_eq, D0h.gradInner_self_eq_zero_iff]
        exact hu_ne
      exact lt_of_le_of_ne hnn (Ne.symm hne0)
    have hbound : εMin * gradInner N u.toDh u.toDh ≤
        stepSize N ^ 2 *
            ∑ r : GridPt N, mulDh N ε (nablaXPos N u.toDh) r * nablaXPos N u.toDh r +
          stepSize N ^ 2 *
            ∑ r : GridPt N, mulDh N ε (nablaYPos N u.toDh) r * nablaYPos N u.toDh r := by
      rw [gradInner_def, l2Inner_def, l2Inner_def, mul_add]
      refine add_le_add ?_ ?_
      · rw [← mul_assoc, mul_comm εMin (stepSize N ^ 2), mul_assoc, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (sq_nonneg _)
        rw [mulDh_apply, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hεMin_le r) (mul_self_nonneg _)
      · rw [← mul_assoc, mul_comm εMin (stepSize N ^ 2), mul_assoc, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (sq_nonneg _)
        rw [mulDh_apply, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hεMin_le r) (mul_self_nonneg _)
    exact lt_of_lt_of_le (mul_pos hεMin_pos hgrad_pos) hbound

/-- Section 3.4 variable diffusion coefficient `ε(x₂) = 2(x₂ + 1)` sampled on the grid `Dh N`. -/
noncomputable def diffCoeff4Dh (N : ℕ) : Dh N :=
  ⟨fun p ↦ diffCoeff4 (gridCoord N p).2⟩

theorem diffCoeff4Dh_def (N : ℕ) :
    diffCoeff4Dh N = ⟨fun p ↦ diffCoeff4 (gridCoord N p).2⟩ := by
  rw [diffCoeff4Dh]

@[simp]
theorem diffCoeff4Dh_apply (N : ℕ) (p : GridPt N) :
    diffCoeff4Dh N p = diffCoeff4 (gridCoord N p).2 := by
  rw [diffCoeff4Dh_def, NumericalAnalysis.DiscreteL2Space.mk_apply]

theorem diffCoeff4Dh_pos (N : ℕ) (p : GridPt N) : 0 < diffCoeff4Dh N p := by
  rw [diffCoeff4Dh_apply, diffCoeff4_def, gridCoord_def, stepSize_def]
  have hy : 0 ≤ (p.2.1 : ℝ) * ((1 : ℝ) / (N : ℝ)) := by positivity
  linarith

theorem weightedGradMatrix_diffCoeff4Dh_isSymm (N : ℕ) :
    (weightedGradMatrix N (diffCoeff4Dh N)).IsSymm :=
  weightedGradMatrix_isSymm N (diffCoeff4Dh N)

theorem weightedGradMatrix_diffCoeff4Dh_posDef (N : ℕ) :
    (weightedGradMatrix N (diffCoeff4Dh N)).PosDef :=
  weightedGradMatrix_posDef N (diffCoeff4Dh_pos N)

/-- **Discrepancy (`main.tex:839`)**: multiplying `(ε ∇ δ, ∇ δ)_h` by `h` disagrees with
the 5-point stencil `weightedGradMatrix N ε p p` for every `N ≥ 2` and positive `ε`. -/
theorem weightedGradMatrix_h_mul_ne_stencil_of_pos (N : ℕ) (hN : 2 ≤ N) {ε : Dh N}
    (hε : ∀ r : GridPt N, 0 < ε r) (p : InteriorPt N) :
    stepSize N * weightedGradInner N ε (D0h.deltaInterior N p).toDh
        (D0h.deltaInterior N p).toDh ≠
      weightedGradMatrix N ε p p := by
  rw [weightedGradInner_deltaInterior]
  have hdiag_pos : 0 < weightedGradMatrix N ε p p :=
    (weightedGradMatrix_posDef N hε).diag_pos
  have hh_lt : stepSize N < 1 := by
    rw [stepSize_def, one_div]
    have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact inv_lt_one_of_one_lt₀ (by linarith)
  intro heq
  nlinarith

theorem weightedGradMatrix_h_mul_ne_stencil_one (N : ℕ) (hN : 2 ≤ N) (p : InteriorPt N) :
    stepSize N * weightedGradInner N ⟨fun _ ↦ 1⟩ (D0h.deltaInterior N p).toDh
        (D0h.deltaInterior N p).toDh ≠
      weightedGradMatrix N ⟨fun _ ↦ 1⟩ p p :=
  weightedGradMatrix_h_mul_ne_stencil_of_pos N hN
    (fun r ↦ by rw [NumericalAnalysis.DiscreteL2Space.mk_apply]; exact zero_lt_one) p

theorem weightedGradMatrix_h_mul_ne_stencil_diffCoeff4Dh (N : ℕ) (hN : 2 ≤ N)
    (p : InteriorPt N) :
    stepSize N * weightedGradInner N (diffCoeff4Dh N) (D0h.deltaInterior N p).toDh
        (D0h.deltaInterior N p).toDh ≠
      weightedGradMatrix N (diffCoeff4Dh N) p p :=
  weightedGradMatrix_h_mul_ne_stencil_of_pos N hN (diffCoeff4Dh_pos N) p

end

end Papers.arxiv_2401_02300
