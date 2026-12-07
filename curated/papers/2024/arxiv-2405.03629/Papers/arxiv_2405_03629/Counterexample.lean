module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar
   Mulagaleti, Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva,
   "Configuration-Constrained Tube MPC for Tracking", arXiv:2405.03629,
   https://arxiv.org/abs/2405.03629, DOI: https://doi.org/10.1109/LCSYS.2024.3408750. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva, "Configuration-Constrained Tube MPC for
Tracking", arXiv:2405.03629 (v1), https://arxiv.org/abs/2405.03629, DOI:
10.1109/LCSYS.2024.3408750. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Papers.arxiv_2405_03629.ClosedLoop

import Mathlib.Analysis.Matrix.Order

/-!
# Counterexample to Unguarded Convergence in Corollary 1(ii)

This module formalizes a concrete controllable 1D LTI counterexample demonstrating that the
unguarded convergence claim of Corollary 1(ii) (`\label{thm::stability}`, Section 3.3, lines
351–365 of `cctmpc_t.tex`, `arXiv:2405.03629v1`) fails without an
additional boundary-escape / strict facet-slack assumption (as in `corollary1_part_ii_repaired`).

## Construction

Consider the controllable 1D LTI system $x^+ = 2 x + u$, $z = x$ ($n_x = n_u = n_z = 1$, $p = 1$)
with:
- Configuration-constrained interval polytopes $X(y) = [-y_1, y_0]$ ($m = v = 2$, $e = 1$),
  $F = [1, -1]^\top$ (`errata1DFacetMatrix`), $E = [-1, -1]$ (`errata1DConfigMatrix`),
  $V_0 = [1, 0]$, $V_1 = [0, -1]$ (`errata1DVertexMatrix`), and $U = \mathrm{vertexControlMatrix}$;
- Compact convex constraint sets $\mathcal{X} = [-2, 2]$, $\mathcal{U} = [-1, 1]$,
  $\mathcal{W} = \{0\}$ ($d = 0$);
- Steady-state basis $M = [1, -1]^\top$ satisfying `IsSteadyStateBasis`;
- Exact Section 2.4 RCI stage cost $\ell = \mathrm{rciStageCost}$ with
  $Q_{\mathrm{v}} = \mathbb{I}_2$, $Q_{\mathrm{c}} = \mathbb{I}_2$, $Q_{\mathrm{r}} = 1$,
  $r = 0$, which evaluates in closed form to the positive definite quadratic form
  $\ell(y, u, 0) = \frac{1}{2}(y_0 + y_1)^2 + \frac{1}{2}(u_0 - u_1)^2 +
  \frac{2}{3}(a^2 + ab + b^2)$
  where $a = (y_0 - y_1)/2$ and $b = (u_0 + u_1)/2$. This form is strictly convex
  (`IsStrictlyConvexRCIStageCost`), with unique optimal RCI pair
  $(y_{\mathrm{o}}, u_{\mathrm{o}}) = (0, 0)$ and $\mathcal{C}_{\mathrm{o}}(0) = 0$;
- Contraction factor $\gamma = 1/2 \in [0, 1)$, weights $Q = \mathbb{I}_4$, $P = 2 \mathbb{I}_4$
  satisfying $Q + \gamma^2 P \preceq P$, horizon $N = 1$, and initial state $x_0 = 1$.

At $x_0 = 1$, every feasible closed-loop trajectory satisfies $x_t \ge 1$ for all $t \in \mathbb{N}$
and forces $y_{\mathrm{s}, t}^*(0) = 1$ and $u_{\mathrm{s}, t}^*(0, ()) = -1$, whence
$\mathcal{C}^*(x_t, 0) \ge 4/7 > 0 = \mathcal{C}_{\mathrm{o}}(0)$ for all $t \in \mathbb{N}$.
Moreover, the stationary trajectory $x_t \equiv 1$,
$y_{t, k}^* = y_{\mathrm{s}, t}^* = (1, -5/7)$,
$u_{t, k}^* = u_{\mathrm{s}, t}^* = (-1, -5/7)$, $\lambda_t = (1, 0)$ is an explicit closed-loop
optimal trajectory achieving $\mathcal{C}^*(x_t, 0) = 4/7$ for every $t \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2405_03629.errata1DFacetMatrix`,
  `Papers.arxiv_2405_03629.errata1DConfigMatrix`,
  `Papers.arxiv_2405_03629.errata1DVertexMatrix`,
  `Papers.arxiv_2405_03629.hasVertexParameterization_errata1D`.
- `Papers.arxiv_2405_03629.corollary1_part_ii_counterexample`.

## Source correspondence

- `\label{thm::stability}` (`cctmpc_t.tex:351-365`, `arXiv:2405.03629v1`):
  `corollary1_part_ii_counterexample`. See `README.md#formalization-notes`.
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2405_03629

/-! ## Configuration-Constrained 1D Interval Polytope Matrices -/

/-- Facet normal matrix $F = [1, -1]^\top \in \mathbb{R}^{2 \times 1}$ defining 1D intervals
$X(y) = [-y_1, y_0]$. -/
def errata1DFacetMatrix : Matrix (Fin 2) Unit ℝ :=
  Matrix.of fun k _ ↦ if k = 0 then 1 else -1

/-- Definitional expansion of `errata1DFacetMatrix`. -/
theorem errata1DFacetMatrix_def :
    errata1DFacetMatrix = Matrix.of (fun k _ ↦ if k = 0 then (1 : ℝ) else -1) := by
  unfold errata1DFacetMatrix; rfl

/-- Configuration cone matrix $E = [-1, -1] \in \mathbb{R}^{1 \times 2}$ encoding nonemptiness
$y_0 + y_1 \ge 0$ of the 1D interval $[-y_1, y_0]$. -/
def errata1DConfigMatrix : Matrix Unit (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ -1

/-- Definitional expansion of `errata1DConfigMatrix`. -/
theorem errata1DConfigMatrix_def :
    errata1DConfigMatrix = Matrix.of (fun (_ : Unit) (_ : Fin 2) ↦ (-1 : ℝ)) := by
  unfold errata1DConfigMatrix; rfl

/-- Vertex modifier matrices $V_0 = [1, 0]$ and $V_1 = [0, -1]$ mapping $y = (y_0, y_1)$ to the
interval endpoints $y_0$ and $-y_1$. -/
def errata1DVertexMatrix : Fin 2 → Matrix Unit (Fin 2) ℝ
  | 0 => Matrix.of fun _ k ↦ if k = 0 then 1 else 0
  | 1 => Matrix.of fun _ k ↦ if k = 0 then 0 else -1

/-- Definitional expansion of `errata1DVertexMatrix` at index `0`. -/
theorem errata1DVertexMatrix_zero :
    errata1DVertexMatrix 0 = Matrix.of (fun _ k ↦ if k = 0 then (1 : ℝ) else 0) := by
  unfold errata1DVertexMatrix; rfl

/-- Definitional expansion of `errata1DVertexMatrix` at index `1`. -/
theorem errata1DVertexMatrix_one :
    errata1DVertexMatrix 1 = Matrix.of (fun _ k ↦ if k = 0 then (0 : ℝ) else -1) := by
  unfold errata1DVertexMatrix; rfl

/-- `errata1DVertexMatrix` is an exact vertex parameterization of the 1D interval polytope
$X(y) = [-y_1, y_0]$ on the configuration cone $y_0 + y_1 \ge 0$. -/
theorem hasVertexParameterization_errata1D :
    HasVertexParameterization errata1DFacetMatrix errata1DConfigMatrix errata1DVertexMatrix := by
  rw [hasVertexParameterization_def]
  intro y hy
  rw [mem_configCone_iff] at hy
  have hy_sum : 0 ≤ y 0 + y 1 := by
    have h0 := hy ()
    simp only [errata1DConfigMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Pi.zero_apply] at h0
    linarith
  have hv0 : (errata1DVertexMatrix 0 *ᵥ y) () = y 0 := by
    simp [errata1DVertexMatrix, Matrix.mulVec, dotProduct]
  have hv1 : (errata1DVertexMatrix 1 *ᵥ y) () = -y 1 := by
    simp [errata1DVertexMatrix, Matrix.mulVec, dotProduct]
  ext x
  constructor
  · intro hx
    rw [mem_configPolytope_iff] at hx
    have hx0 : x () ≤ y 0 := by
      have h := hx 0
      simpa [errata1DFacetMatrix, Matrix.mulVec, dotProduct] using h
    have hx1 : -y 1 ≤ x () := by
      have h := hx 1
      have h' : -x () ≤ y 1 := by
        simpa [errata1DFacetMatrix, Matrix.mulVec, dotProduct] using h
      linarith
    by_cases hlen : y 0 + y 1 = 0
    · have hx_eq : x = errata1DVertexMatrix 0 *ᵥ y := by
        ext ⟨⟩; rw [hv0]; linarith
      rw [hx_eq]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · have hlen_pos : 0 < y 0 + y 1 := lt_of_le_of_ne hy_sum (Ne.symm hlen)
      let α : ℝ := (x () + y 1) / (y 0 + y 1)
      let β : ℝ := (y 0 - x ()) / (y 0 + y 1)
      have hα : 0 ≤ α := div_nonneg (by linarith) hlen_pos.le
      have hβ : 0 ≤ β := div_nonneg (by linarith) hlen_pos.le
      have hαβ : α + β = 1 := by
        dsimp only [α, β]
        rw [← add_div]
        have hnum : (x () + y 1) + (y 0 - x ()) = y 0 + y 1 := by ring
        rw [hnum, div_self hlen_pos.ne']
      have hx_comb :
          α • (errata1DVertexMatrix 0 *ᵥ y) + β • (errata1DVertexMatrix 1 *ᵥ y) = x := by
        ext ⟨⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1]
        dsimp only [α, β]
        field_simp [hlen_pos.ne']
        ring
      have hmem0 : errata1DVertexMatrix 0 *ᵥ y ∈
          convexHull ℝ (Set.range fun j : Fin 2 ↦ errata1DVertexMatrix j *ᵥ y) :=
        subset_convexHull ℝ _ ⟨0, rfl⟩
      have hmem1 : errata1DVertexMatrix 1 *ᵥ y ∈
          convexHull ℝ (Set.range fun j : Fin 2 ↦ errata1DVertexMatrix j *ᵥ y) :=
        subset_convexHull ℝ _ ⟨1, rfl⟩
      rw [← hx_comb]
      exact convex_convexHull ℝ _ hmem0 hmem1 hα hβ hαβ
  · intro hx
    have hsub :
        convexHull ℝ (Set.range fun j : Fin 2 ↦ errata1DVertexMatrix j *ᵥ y) ⊆
          configPolytope errata1DFacetMatrix y := by
      refine convexHull_min ?_ (convex_configPolytope errata1DFacetMatrix y)
      rintro _ ⟨j, rfl⟩
      rw [mem_configPolytope_iff]
      intro k
      fin_cases j <;> fin_cases k
      · simp [errata1DFacetMatrix, errata1DVertexMatrix, Matrix.mulVec, dotProduct]
      · have hval : (errata1DFacetMatrix *ᵥ (errata1DVertexMatrix 0 *ᵥ y)) 1 = -y 0 := by
          simp [errata1DFacetMatrix, errata1DVertexMatrix, Matrix.mulVec, dotProduct]
        change (errata1DFacetMatrix *ᵥ (errata1DVertexMatrix 0 *ᵥ y)) 1 ≤ y 1
        linarith
      · have hval : (errata1DFacetMatrix *ᵥ (errata1DVertexMatrix 1 *ᵥ y)) 0 = -y 1 := by
          simp [errata1DFacetMatrix, errata1DVertexMatrix, Matrix.mulVec, dotProduct]
        change (errata1DFacetMatrix *ᵥ (errata1DVertexMatrix 1 *ᵥ y)) 0 ≤ y 0
        linarith
      · simp [errata1DFacetMatrix, errata1DVertexMatrix, Matrix.mulVec, dotProduct]
    exact hsub hx

/-! ## Closed-Form Exact Section 2.4 RCI Stage Cost for the 1D Counterexample -/

private def errata1DA : Unit → Matrix Unit Unit ℝ :=
  fun _ ↦ Matrix.of fun _ _ ↦ 2

private def errata1DB : Unit → Matrix Unit Unit ℝ :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

private def errata1DC : Matrix Unit Unit ℝ := 1

private def errata1DD : Matrix Unit Unit ℝ := 0

private def errata1DM : Matrix (Unit ⊕ Unit) Unit ℝ :=
  Matrix.of fun idx _ ↦
    match idx with
    | Sum.inl () => 1
    | Sum.inr () => -1

private lemma isSteadyStateBasis_errata1DM :
    IsSteadyStateBasis (meanSystemA errata1DA) (meanSystemB errata1DB) errata1DM := by
  rw [isSteadyStateBasis_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [isSteadyStateMatrix_def]
    ext ⟨⟩ ⟨⟩
    simp [blockRow2_def, meanSystemA_def, meanSystemB_def, errata1DA, errata1DB, errata1DM,
      Matrix.mul_apply, Fintype.sum_sum_type]
    norm_num
  · intro θ₁ θ₂ hθ
    have h := congrFun hθ (Sum.inl ())
    ext ⟨⟩
    simpa [errata1DM, Matrix.mulVec, dotProduct] using h
  · intro x u hxu
    have h0 : x () + u () = 0 := by
      have h := congrFun hxu ()
      simp only [meanSystemA_def, meanSystemB_def, errata1DA, errata1DB, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Pi.add_apply, Fintype.card_unique,
        Nat.cast_one, inv_one, one_smul, Finset.univ_unique, Finset.sum_singleton] at h
      linarith
    refine ⟨x, ?_⟩
    ext idx
    cases idx with
    | inl i =>
      cases i
      simp [errata1DM, Matrix.mulVec, dotProduct]
    | inr j =>
      cases j
      simp only [errata1DM, Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.of_apply,
        pairVec_inr, neg_mul, one_mul]
      linarith

private noncomputable def errata1DQuadForm (y : Fin 2 → ℝ) (u : Fin 2 × Unit → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y 0 + y 1) ^ 2 +
    (1 / 2 : ℝ) * (u (0, ()) - u (1, ())) ^ 2 +
    (2 / 3 : ℝ) *
      (((y 0 - y 1) / 2) ^ 2 +
        ((y 0 - y 1) / 2) * ((u (0, ()) + u (1, ())) / 2) +
        ((u (0, ()) + u (1, ())) / 2) ^ 2)

private lemma errata1D_rciStageCost_eq
    (y : Fin 2 → ℝ) (u : Fin 2 × Unit → ℝ) :
    rciStageCost errata1DVertexMatrix (vertexControlMatrix (v := Fin 2) (n_u := Unit))
      errata1DC errata1DD errata1DM
      (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
      (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
      (1 : Matrix Unit Unit ℝ) y u 0 = errata1DQuadForm y u := by
  have hv0 : (errata1DVertexMatrix 0 *ᵥ y) () = y 0 := by
    simp [errata1DVertexMatrix, Matrix.mulVec, dotProduct]
  have hv1 : (errata1DVertexMatrix 1 *ᵥ y) () = -y 1 := by
    simp [errata1DVertexMatrix, Matrix.mulVec, dotProduct]
  have hu0 : (vertexControlMatrix (v := Fin 2) (n_u := Unit) 0 *ᵥ u) () = u (0, ()) := by
    simp [vertexControlMatrix_def, Matrix.mulVec, dotProduct]
  have hu1 : (vertexControlMatrix (v := Fin 2) (n_u := Unit) 1 *ᵥ u) () = u (1, ()) := by
    simp [vertexControlMatrix_def, Matrix.mulVec, dotProduct]
  have hmv : (meanVertexMatrix errata1DVertexMatrix *ᵥ y) () = (y 0 - y 1) / 2 := by
    rw [meanVertexMatrix_def, Matrix.smul_mulVec, Fin.sum_univ_two, Matrix.add_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, hv0, hv1, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]
    ring
  have hmu :
      (meanControlMatrix (vertexControlMatrix (v := Fin 2) (n_u := Unit)) *ᵥ u) () =
        (u (0, ()) + u (1, ())) / 2 := by
    rw [meanControlMatrix_def, Matrix.smul_mulVec, Fin.sum_univ_two, Matrix.add_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, hu0, hu1, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]
    ring
  have hdisp :
      vertexDispersionCost errata1DVertexMatrix (vertexControlMatrix (v := Fin 2) (n_u := Unit))
        (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) y u =
        (1 / 2 : ℝ) * (y 0 + y 1) ^ 2 + (1 / 2 : ℝ) * (u (0, ()) - u (1, ())) ^ 2 := by
    rw [vertexDispersionCost_def, Fin.sum_univ_two]
    simp only [quadNormSq_def, Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, pairVec_inl, pairVec_inr, Matrix.sub_mulVec, Pi.sub_apply,
      hmv, hmu, hv0, hv1, hu0, hu1]
    ring
  have hss :
      ∀ θ : Unit → ℝ,
        steadyStateTrackingCost errata1DVertexMatrix
          (vertexControlMatrix (v := Fin 2) (n_u := Unit))
          errata1DC errata1DD errata1DM
          (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
          (1 : Matrix Unit Unit ℝ) y u 0 θ =
          3 * (θ () - (((y 0 - y 1) / 2) - ((u (0, ()) + u (1, ())) / 2)) / 3) ^ 2 +
            (2 / 3 : ℝ) *
              (((y 0 - y 1) / 2) ^ 2 +
                ((y 0 - y 1) / 2) * ((u (0, ()) + u (1, ())) / 2) +
                ((u (0, ()) + u (1, ())) / 2) ^ 2) := by
    intro θ
    have hM_inl : (errata1DM *ᵥ θ) (Sum.inl ()) = θ () := by
      simp [errata1DM, Matrix.mulVec, dotProduct]
    have hM_inr : (errata1DM *ᵥ θ) (Sum.inr ()) = -θ () := by
      simp [errata1DM, Matrix.mulVec, dotProduct]
    have hCD : (blockRow2 errata1DC errata1DD *ᵥ (errata1DM *ᵥ θ)) () = θ () := by
      simp [blockRow2_def, errata1DC, errata1DD, errata1DM, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    rw [steadyStateTrackingCost_def]
    simp only [quadNormSq_def, Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Pi.sub_apply, Pi.zero_apply, pairVec_inl, pairVec_inr,
      hmv, hmu, hM_inl, hM_inr, hCD]
    ring
  rw [rciStageCost_def]
  apply le_antisymm
  · let θ₀ : Unit → ℝ := fun _ ↦ (((y 0 - y 1) / 2) - ((u (0, ()) + u (1, ())) / 2)) / 3
    have hle :
        sInf (Set.range fun θ : Unit → ℝ ↦
            vertexDispersionCost errata1DVertexMatrix
              (vertexControlMatrix (v := Fin 2) (n_u := Unit))
              (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) y u +
            steadyStateTrackingCost errata1DVertexMatrix
              (vertexControlMatrix (v := Fin 2) (n_u := Unit))
              errata1DC errata1DD errata1DM
              (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
              (1 : Matrix Unit Unit ℝ) y u 0 θ) ≤
          vertexDispersionCost errata1DVertexMatrix
            (vertexControlMatrix (v := Fin 2) (n_u := Unit))
            (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) y u +
          steadyStateTrackingCost errata1DVertexMatrix
            (vertexControlMatrix (v := Fin 2) (n_u := Unit))
            errata1DC errata1DD errata1DM
            (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
            (1 : Matrix Unit Unit ℝ) y u 0 θ₀ := by
      refine csInf_le ?_ ⟨θ₀, rfl⟩
      refine ⟨errata1DQuadForm y u, ?_⟩
      rintro _ ⟨θ, rfl⟩
      dsimp only
      rw [hdisp, hss θ, errata1DQuadForm]
      nlinarith [sq_nonneg (θ () - (((y 0 - y 1) / 2) - ((u (0, ()) + u (1, ())) / 2)) / 3)]
    have heq :
        vertexDispersionCost errata1DVertexMatrix
          (vertexControlMatrix (v := Fin 2) (n_u := Unit))
          (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) y u +
        steadyStateTrackingCost errata1DVertexMatrix
          (vertexControlMatrix (v := Fin 2) (n_u := Unit))
          errata1DC errata1DD errata1DM
          (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
          (1 : Matrix Unit Unit ℝ) y u 0 θ₀ = errata1DQuadForm y u := by
      rw [hdisp, hss θ₀, errata1DQuadForm]
      dsimp only [θ₀]
      ring
    linarith
  · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨θ, rfl⟩
    dsimp only
    rw [hdisp, hss θ, errata1DQuadForm]
    nlinarith [sq_nonneg (θ () - (((y 0 - y 1) / 2) - ((u (0, ()) + u (1, ())) / 2)) / 3)]

private lemma errata1DQuadForm_pos_of_ne_zero
    {y : Fin 2 → ℝ} {u : Fin 2 × Unit → ℝ} (hne : (y, u) ≠ (0, 0)) :
    0 < errata1DQuadForm y u := by
  have hge :
      (1 / 6 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + u (0, ()) ^ 2 + u (1, ()) ^ 2) ≤
        errata1DQuadForm y u := by
    unfold errata1DQuadForm
    nlinarith [sq_nonneg ((y 0 - y 1) / 2 + (u (0, ()) + u (1, ())) / 2),
      sq_nonneg (y 0 + y 1), sq_nonneg (u (0, ()) - u (1, ()))]
  have hsq_pos : 0 < y 0 ^ 2 + y 1 ^ 2 + u (0, ()) ^ 2 + u (1, ()) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 := sq_nonneg (y 0)
    have h1 := sq_nonneg (y 1)
    have h2 := sq_nonneg (u (0, ()))
    have h3 := sq_nonneg (u (1, ()))
    have hy0 : y 0 = 0 := by nlinarith
    have hy1 : y 1 = 0 := by nlinarith
    have hu0 : u (0, ()) = 0 := by nlinarith
    have hu1 : u (1, ()) = 0 := by nlinarith
    apply hne
    refine Prod.ext ?_ ?_
    · ext k; fin_cases k <;> simp [hy0, hy1]
    · ext ⟨j, ⟨⟩⟩; fin_cases j <;> simp [hu0, hu1]
  linarith

private lemma errata1DQuadForm_strictConvexOn :
    StrictConvexOn ℝ (Set.univ : Set ((Fin 2 → ℝ) × (Fin 2 × Unit → ℝ)))
      (fun yu ↦ errata1DQuadForm yu.1 yu.2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ hne a b ha hb hab ↦ ?_⟩
  have hdiff_ne : (z₁.1 - z₂.1, z₁.2 - z₂.2) ≠ (0, 0) := by
    intro h0
    apply hne
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  have hpos := errata1DQuadForm_pos_of_ne_zero hdiff_ne
  have hident :
      errata1DQuadForm (a • z₁.1 + b • z₂.1) (a • z₁.2 + b • z₂.2) =
        a * errata1DQuadForm z₁.1 z₁.2 + b * errata1DQuadForm z₂.1 z₂.2 -
          a * b * errata1DQuadForm (z₁.1 - z₂.1) (z₁.2 - z₂.2) := by
    unfold errata1DQuadForm
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    ring
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hdrop : 0 < a * b * errata1DQuadForm (z₁.1 - z₂.1) (z₁.2 - z₂.2) :=
    mul_pos hab_pos hpos
  change errata1DQuadForm (a • z₁.1 + b • z₂.1) (a • z₁.2 + b • z₂.2) <
    a * errata1DQuadForm z₁.1 z₁.2 + b * errata1DQuadForm z₂.1 z₂.2
  linarith

private lemma errata1DQuadForm_at_one_neg_one
    {y : Fin 2 → ℝ} {u : Fin 2 × Unit → ℝ}
    (hy0 : y 0 = 1) (hu0 : u (0, ()) = -1) :
    errata1DQuadForm y u =
      (4 / 7 : ℝ) +
        (7 / 24 : ℝ) * (y 1 + u (1, ()) + 10 / 7) ^ 2 +
        (3 / 8 : ℝ) * (y 1 - u (1, ())) ^ 2 := by
  unfold errata1DQuadForm
  rw [hy0, hu0]
  ring

/-! ## Counterexample Theorem for Unguarded Corollary 1(ii) -/

/-- Counterexample to the unguarded convergence claim in Corollary 1(ii)
(`\label{thm::stability}`, `cctmpc_t.tex:351-365`, `arXiv:2405.03629v1`).

On the controllable 1D LTI system $x^+ = 2 x + u$, $z = x$ with configuration-constrained interval
polytopes $X(y) = [-y_1, y_0]$, compact convex constraint sets $\mathcal{X} = [-2, 2]$,
$\mathcal{U} = [-1, 1]$, $\mathcal{W} = \{0\}$, steady-state basis $M = [1, -1]^\top$, the **exact**
Section 2.4 RCI stage cost `rciStageCost` with $Q_{\mathrm{v}} = \mathbb{I}_2$,
$Q_{\mathrm{c}} = \mathbb{I}_2$, $Q_{\mathrm{r}} = 1$, $r = 0$, contraction rate $\gamma = 1/2$,
weights $Q = \mathbb{I}_4$, $P = 2 \mathbb{I}_4$, horizon $N = 1$, and initial state $x_0 = 1$:
- All standing hypotheses of Proposition 1, Theorem 1, Assumption 1, and Assumption 2 hold, with
  unique optimal RCI pair $(y_{\mathrm{o}}, u_{\mathrm{o}}) = (0, 0)$ and
  $\mathcal{C}_{\mathrm{o}}(0) = 0$.
- An explicit stationary closed-loop optimal trajectory exists starting from $x_0 = 1$ with
  constant optimal cost $\mathcal{C}^*(x_t, 0) = 4/7 > 0$.
- For **every** closed-loop optimal trajectory starting from $x_0 = 1$, $x_t \ge 1$ and
  $\mathcal{C}^*(x_t, 0) \ge 4/7 > 0 = \mathcal{C}_{\mathrm{o}}(0)$ for all $t \in \mathbb{N}$, so
  neither $\mathcal{C}^*(x_t, 0) \to \mathcal{C}_{\mathrm{o}}(0)$, nor
  $y_{\mathrm{s}, t}^* \to y_{\mathrm{o}}$, nor $y_{t, k}^* \to y_{\mathrm{o}}$ ($k \le 1$). -/
theorem corollary1_part_ii_counterexample :
    let A : Unit → Matrix Unit Unit ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 2
    let B : Unit → Matrix Unit Unit ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let C : Matrix Unit Unit ℝ := 1
    let D : Matrix Unit Unit ℝ := 0
    let M : Matrix (Unit ⊕ Unit) Unit ℝ :=
      Matrix.of fun idx _ ↦
        match idx with
        | Sum.inl () => 1
        | Sum.inr () => -1
    let F : Matrix (Fin 2) Unit ℝ := errata1DFacetMatrix
    let E : Matrix Unit (Fin 2) ℝ := errata1DConfigMatrix
    let V : Fin 2 → Matrix Unit (Fin 2) ℝ := errata1DVertexMatrix
    let U : Fin 2 → Matrix Unit (Fin 2 × Unit) ℝ := vertexControlMatrix
    let d : Fin 2 → ℝ := 0
    let 𝒳 : Set (Unit → ℝ) := {x | -2 ≤ x () ∧ x () ≤ 2}
    let 𝒰 : Set (Unit → ℝ) := {u | -1 ≤ u () ∧ u () ≤ 1}
    let 𝒲 : Set (Unit → ℝ) := {0}
    let Q_v : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := 1
    let Q_c : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := 1
    let Q_r : Matrix Unit Unit ℝ := 1
    let ℓ : (Fin 2 → ℝ) → (Fin 2 × Unit → ℝ) → (Unit → ℝ) → ℝ :=
      rciStageCost V U C D M Q_v Q_c Q_r
    let Q : Matrix (Fin 2 ⊕ Fin 2 × Unit) (Fin 2 ⊕ Fin 2 × Unit) ℝ := 1
    let P : Matrix (Fin 2 ⊕ Fin 2 × Unit) (Fin 2 ⊕ Fin 2 × Unit) ℝ := (2 : ℝ) • 1
    let γ : ℝ := 1 / 2
    let N : ℕ := 1
    let r : Unit → ℝ := 0
    let x₀ : Unit → ℝ := fun _ ↦ 1
    HasVertexParameterization F E V ∧
      IsDisturbanceSupport F 𝒲 d ∧
      Convex ℝ 𝒳 ∧
      Convex ℝ 𝒰 ∧
      IsClosed 𝒳 ∧
      IsClosed 𝒰 ∧
      IsCompact 𝒲 ∧
      IsSteadyStateBasis (meanSystemA A) (meanSystemB B) M ∧
      Q_v.PosDef ∧
      Q_c.PosDef ∧
      Q_r.PosDef ∧
      Q.PosDef ∧
      P.PosDef ∧
      0 ≤ γ ∧ γ < 1 ∧
      (P - (Q + γ ^ 2 • P)).PosSemidef ∧
      HasFeasibleRCI A B F E V U d 𝒳 𝒰 ∧
      IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r ∧
      IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r 0 0 ∧
      optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r = 0 ∧
      (∃ (x_seq : ℕ → Unit → ℝ) (lam_seq : ℕ → Fin 2 → ℝ)
        (y_seq : ℕ → ℕ → Fin 2 → ℝ) (u_seq : ℕ → ℕ → Fin 2 × Unit → ℝ)
        (y_s_seq : ℕ → Fin 2 → ℝ) (u_s_seq : ℕ → Fin 2 × Unit → ℝ),
        x_seq 0 = x₀ ∧
          (∀ t, x_seq (t + 1) =
            closedLoopNextState (A ()) (B ()) U (x_seq t) (lam_seq t) (u_seq t 0) 0) ∧
          (∀ t, IsOptimalVertexWeight V (y_seq t 0) (x_seq t) (lam_seq t)) ∧
          (∀ t, IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
            (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t)) ∧
          (∀ t, implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r = 4 / 7)) ∧
      (∀ (x_seq : ℕ → Unit → ℝ) (lam_seq : ℕ → Fin 2 → ℝ)
        (y_seq : ℕ → ℕ → Fin 2 → ℝ) (u_seq : ℕ → ℕ → Fin 2 × Unit → ℝ)
        (y_s_seq : ℕ → Fin 2 → ℝ) (u_s_seq : ℕ → Fin 2 × Unit → ℝ),
        x_seq 0 = x₀ →
        (∀ t, x_seq (t + 1) =
          closedLoopNextState (A ()) (B ()) U (x_seq t) (lam_seq t) (u_seq t 0) 0) →
        (∀ t, IsVertexConvexComb V (y_seq t 0) (x_seq t) (lam_seq t)) →
        (∀ t, IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
          (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t)) →
        (∀ t, 1 ≤ x_seq t ()) ∧
          (∀ t, (4 / 7 : ℝ) ≤ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r) ∧
          ¬ Tendsto (fun t ↦ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
              atTop (𝓝 (optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r)) ∧
          ¬ Tendsto y_s_seq atTop (𝓝 (0 : Fin 2 → ℝ)) ∧
          (∀ k ≤ N, ¬ Tendsto (fun t ↦ y_seq t k) atTop (𝓝 (0 : Fin 2 → ℝ)))) := by
  intro A B C D M F E V U d 𝒳 𝒰 𝒲 Q_v Q_c Q_r ℓ Q P γ N r x₀
  have hV : HasVertexParameterization F E V := hasVertexParameterization_errata1D
  have hd : IsDisturbanceSupport F 𝒲 d := by
    rw [isDisturbanceSupport_def]
    rintro w rfl k
    fin_cases k <;> simp [F, d]
  have h𝒳_conv : Convex ℝ 𝒳 := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [𝒳, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have h𝒰_conv : Convex ℝ 𝒰 := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [𝒰, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu₁ hu₂ ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have h𝒳_closed : IsClosed 𝒳 := by
    have h1 : IsClosed {x : Unit → ℝ | (-2 : ℝ) ≤ x ()} :=
      isClosed_le continuous_const (continuous_apply ())
    have h2 : IsClosed {x : Unit → ℝ | x () ≤ (2 : ℝ)} :=
      isClosed_le (continuous_apply ()) continuous_const
    exact h1.inter h2
  have h𝒰_closed : IsClosed 𝒰 := by
    have h1 : IsClosed {u : Unit → ℝ | (-1 : ℝ) ≤ u ()} :=
      isClosed_le continuous_const (continuous_apply ())
    have h2 : IsClosed {u : Unit → ℝ | u () ≤ (1 : ℝ)} :=
      isClosed_le (continuous_apply ()) continuous_const
    exact h1.inter h2
  have h𝒲_compact : IsCompact 𝒲 := isCompact_singleton
  have hM : IsSteadyStateBasis (meanSystemA A) (meanSystemB B) M := isSteadyStateBasis_errata1DM
  have hQv : Q_v.PosDef := Matrix.PosDef.one
  have hQc : Q_c.PosDef := Matrix.PosDef.one
  have hQr : Q_r.PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hγ₀ : (0 : ℝ) ≤ γ := by norm_num [γ]
  have hγ₁ : γ < 1 := by norm_num [γ]
  have hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef := by
    have hEq :
        P - (Q + γ ^ 2 • P) =
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2 × Unit) (Fin 2 ⊕ Fin 2 × Unit) ℝ)) := by
      ext i j
      simp only [P, Q, γ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hEq]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hℓ_eq : ∀ y u, ℓ y u r = errata1DQuadForm y u := fun y u ↦
    errata1D_rciStageCost_eq y u
  have hℓ_nonneg : ∀ y u, 0 ≤ ℓ y u r := by
    intro y u
    rw [hℓ_eq]
    by_cases h0 : (y, u) = (0, 0)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp [errata1DQuadForm]
    · exact (errata1DQuadForm_pos_of_ne_zero h0).le
  have hℓ_zero : ℓ 0 0 r = 0 := by
    rw [hℓ_eq]
    simp [errata1DQuadForm]
  have h0_mem : ((0 : Fin 2 → ℝ), (0 : Fin 2 × Unit → ℝ)) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 := by
    rw [mem_rciParameterSet_iff, mem_transitionSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨⟩; simp [E]
    · intro ⟨⟩ j k; fin_cases j <;> fin_cases k <;> simp [F, V, U, d]
    · intro j; fin_cases j <;> simp [𝒳, V]
    · intro j; fin_cases j <;> simp [𝒰, U]
  have hfeasRCI : HasFeasibleRCI A B F E V U d 𝒳 𝒰 := by
    rw [hasFeasibleRCI_def]
    exact ⟨(0, 0), h0_mem⟩
  have hstrict : IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r := by
    rw [isStrictlyConvexRCIStageCost_def]
    have hfun : (fun yu : (Fin 2 → ℝ) × (Fin 2 × Unit → ℝ) ↦ ℓ yu.1 yu.2 r) =
        (fun yu ↦ errata1DQuadForm yu.1 yu.2) := by
      funext yu; exact hℓ_eq yu.1 yu.2
    rw [hfun]
    exact errata1DQuadForm_strictConvexOn.subset (Set.subset_univ _)
      (convex_rciParameterSet A B F E V U d h𝒳_conv h𝒰_conv)
  have hoptRCI : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r 0 0 := by
    rw [isOptimalRCI_def]
    refine ⟨h0_mem, fun y u _ ↦ ?_⟩
    rw [hℓ_zero]
    exact hℓ_nonneg y u
  have hCo_zero : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r = 0 := by
    rw [optimalRCIValue_eq_of_isOptimalRCI hoptRCI, hℓ_zero]
  -- Helper: any feasible tuple at a state `x` with `1 ≤ x ()` forces `y_0 0 = 1`, `y_1 0 = 1`,
  -- `y_s 0 = 1`, `u_s (0, ()) = -1`, and objective `≥ 4 / 7`.
  have hfeas_lower :
      ∀ {x : Unit → ℝ} {y : ℕ → Fin 2 → ℝ} {u : ℕ → Fin 2 × Unit → ℝ}
        {y_s : Fin 2 → ℝ} {u_s : Fin 2 × Unit → ℝ},
        1 ≤ x () →
        IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s →
        y 0 0 = 1 ∧ y 1 0 = 1 ∧ y_s 0 = 1 ∧ u_s (0, ()) = -1 ∧
          (4 / 7 : ℝ) ≤ implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
    intro x y u y_s u_s hx hfeas
    rw [isFeasibleImplementedCCTMPC_iff] at hfeas
    rcases hfeas with ⟨hx0, hrci, hstep, hterm⟩
    have hy0_ge : 1 ≤ y 0 0 := by
      have h0 := hx0 0
      simp only [F, errata1DFacetMatrix, Matrix.mulVec, dotProduct, Fintype.sum_unique,
        Matrix.of_apply, ↓reduceIte, one_mul] at h0
      linarith
    have htr0 := mem_transitionSet_iff.mp (hstep 0 (by omega))
    have hu0_ge : (-1 : ℝ) ≤ u 0 (0, ()) := by
      have h := (htr0.2.2.2 0).1
      simpa [U, vertexControlMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using h
    have hy1_ge : 2 * y 0 0 + u 0 (0, ()) ≤ y 1 0 := by
      have h := htr0.2.1 () 0 0
      simpa [A, B, F, errata1DFacetMatrix, V, errata1DVertexMatrix, U, vertexControlMatrix_def, d,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using h
    have htr1 := mem_transitionSet_iff.mp hterm
    have hu1_ge : (-1 : ℝ) ≤ u 1 (0, ()) := by
      have h := (htr1.2.2.2 0).1
      simpa [U, vertexControlMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using h
    have hys_ge : 2 * y 1 0 + u 1 (0, ()) ≤ (1 / 2 : ℝ) * y 1 0 + (1 / 2 : ℝ) * y_s 0 := by
      have h := htr1.2.1 () 0 0
      have h' : 2 * y 1 0 + u 1 (0, ()) ≤ (1 / 2 : ℝ) * y 1 0 + (1 - 1 / 2 : ℝ) * y_s 0 := by
        simpa [A, B, F, errata1DFacetMatrix, V, errata1DVertexMatrix, U, vertexControlMatrix_def, d,
          contractTarget_def, γ, N, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type] using h
      linarith
    have hrci' := mem_transitionSet_iff.mp hrci
    have hus_ge : (-1 : ℝ) ≤ u_s (0, ()) := by
      have h := (hrci'.2.2.2 0).1
      simpa [U, vertexControlMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using h
    have hus_le : 2 * y_s 0 + u_s (0, ()) ≤ y_s 0 := by
      have h := hrci'.2.1 () 0 0
      simpa [A, B, F, errata1DFacetMatrix, V, errata1DVertexMatrix, U, vertexControlMatrix_def, d,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using h
    have hy0_eq : y 0 0 = 1 := by linarith
    have hy1_eq : y 1 0 = 1 := by linarith
    have hys_eq : y_s 0 = 1 := by linarith
    have hus_eq : u_s (0, ()) = -1 := by linarith
    have hℓ_ge : (4 / 7 : ℝ) ≤ ℓ y_s u_s r := by
      rw [hℓ_eq, errata1DQuadForm_at_one_neg_one hys_eq hus_eq]
      nlinarith [sq_nonneg (y_s 1 + u_s (1, ()) + 10 / 7), sq_nonneg (y_s 1 - u_s (1, ()))]
    have hobj_ge : ℓ y_s u_s r ≤ implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
      rw [implementedCCTMPCObj_def]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s :=
        Finset.sum_nonneg fun k _ ↦ trackingStageCost_nonneg hQ.posSemidef _ _ _ _
      have hterm_nn : 0 ≤ trackingStageCost P (y N) (u N) y_s u_s :=
        trackingStageCost_nonneg hP.posSemidef _ _ _ _
      linarith
    exact ⟨hy0_eq, hy1_eq, hys_eq, hus_eq, hℓ_ge.trans hobj_ge⟩
  -- Explicit stationary optimal solution at `x₀ = 1`.
  let y_star : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else -5 / 7
  let u_star : Fin 2 × Unit → ℝ := fun ju ↦ if ju.1 = 0 then -1 else -5 / 7
  let lam_star : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hstar_tr : (y_star, u_star, y_star) ∈ transitionSet A B F E V U d 𝒳 𝒰 := by
    rw [mem_transitionSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨⟩
      simp [E, errata1DConfigMatrix, y_star, Matrix.mulVec, dotProduct]
      norm_num
    · intro ⟨⟩ j k
      fin_cases j <;> fin_cases k <;>
        (simp [A, B, F, errata1DFacetMatrix, V, errata1DVertexMatrix, U, vertexControlMatrix_def,
          d, y_star, u_star, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
         norm_num)
    · intro j
      fin_cases j <;>
        (simp [𝒳, V, errata1DVertexMatrix, y_star, Matrix.mulVec, dotProduct]
         norm_num)
    · intro j
      fin_cases j
      · simp [𝒰, U, vertexControlMatrix_def, u_star, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type]
      · simp [𝒰, U, vertexControlMatrix_def, u_star, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type]
        norm_num
  have hstar_feas :
      IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x₀
        (fun _ ↦ y_star) (fun _ ↦ u_star) y_star u_star := by
    rw [isFeasibleImplementedCCTMPC_iff]
    refine ⟨?_, hstar_tr, fun _ _ ↦ hstar_tr, ?_⟩
    · intro k
      fin_cases k
      · simp [F, errata1DFacetMatrix, x₀, y_star, Matrix.mulVec, dotProduct]
      · simp [F, errata1DFacetMatrix, x₀, y_star, Matrix.mulVec, dotProduct]
        norm_num
    · rw [contractTarget_self]
      exact hstar_tr
  have hstar_obj :
      implementedCCTMPCObj ℓ P Q N r (fun _ ↦ y_star) (fun _ ↦ u_star) y_star u_star = 4 / 7 := by
    rw [implementedCCTMPCObj_def]
    have hℓ_star : ℓ y_star u_star r = 4 / 7 := by
      rw [hℓ_eq, errata1DQuadForm_at_one_neg_one (by simp [y_star]) (by simp [u_star])]
      simp [y_star, u_star]
      norm_num
    simp [hℓ_star]
  have hstar_opt :
      IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N x₀ r
        (fun _ ↦ y_star) (fun _ ↦ u_star) y_star u_star := by
    rw [isOptimalImplementedCCTMPC_def]
    refine ⟨hstar_feas, fun y' u' y_s' u_s' hfeas' ↦ ?_⟩
    rw [hstar_obj]
    exact (hfeas_lower (by simp [x₀]) hfeas').2.2.2.2
  have hstar_val :
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x₀ r = 4 / 7 := by
    rw [implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC hstar_opt, hstar_obj]
  have hstar_lam : IsOptimalVertexWeight V y_star x₀ lam_star := by
    rw [isOptimalVertexWeight_def]
    refine ⟨?_, ?_⟩
    · rw [isVertexConvexComb_iff, isSimplexWeight_iff]
      refine ⟨⟨fun j ↦ by fin_cases j <;> simp [lam_star], ?_⟩, ?_⟩
      · simp [lam_star]
      · ext ⟨⟩
        simp [lam_star, V, errata1DVertexMatrix, y_star, x₀, Matrix.mulVec, dotProduct]
    · intro lam' hlam'
      rw [isVertexConvexComb_iff, isSimplexWeight_iff] at hlam'
      have hsum1 : lam' 0 + lam' 1 = 1 := by simpa [Fin.sum_univ_two] using hlam'.1.2
      have hx_eq : lam' 0 * 1 + lam' 1 * (5 / 7 : ℝ) = 1 := by
        have h := congrFun hlam'.2 ()
        simp only [V, errata1DVertexMatrix, y_star, x₀, Fin.sum_univ_two, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply] at h
        norm_num at h
        linarith
      have hlam1 : lam' 1 = 0 := by linarith
      have hlam0 : lam' 0 = 1 := by linarith
      have hEq : lam' = lam_star := by
        ext j; fin_cases j <;> simp [lam_star, hlam0, hlam1]
      rw [hEq]
  have hstar_next :
      closedLoopNextState (A ()) (B ()) U x₀ lam_star u_star 0 = x₀ := by
    ext ⟨⟩
    simp [closedLoopNextState_def, mpcControlLaw_def, A, B,
      U, vertexControlMatrix_def, lam_star, u_star, x₀, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    norm_num
  -- Existence of the concrete stationary closed-loop optimal trajectory.
  have hexists_traj :
      ∃ (x_seq : ℕ → Unit → ℝ) (lam_seq : ℕ → Fin 2 → ℝ)
        (y_seq : ℕ → ℕ → Fin 2 → ℝ) (u_seq : ℕ → ℕ → Fin 2 × Unit → ℝ)
        (y_s_seq : ℕ → Fin 2 → ℝ) (u_s_seq : ℕ → Fin 2 × Unit → ℝ),
        x_seq 0 = x₀ ∧
          (∀ t, x_seq (t + 1) =
            closedLoopNextState (A ()) (B ()) U (x_seq t) (lam_seq t) (u_seq t 0) 0) ∧
          (∀ t, IsOptimalVertexWeight V (y_seq t 0) (x_seq t) (lam_seq t)) ∧
          (∀ t, IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
            (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t)) ∧
          (∀ t, implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r = 4 / 7) :=
    ⟨fun _ ↦ x₀, fun _ ↦ lam_star, fun _ _ ↦ y_star, fun _ _ ↦ u_star,
      fun _ ↦ y_star, fun _ ↦ u_star,
      rfl, fun _ ↦ hstar_next.symm, fun _ ↦ hstar_lam, fun _ ↦ hstar_opt, fun _ ↦ hstar_val⟩
  -- Universal non-convergence for ANY closed-loop optimal trajectory starting from `x₀ = 1`.
  have hforall_traj :
      ∀ (x_seq : ℕ → Unit → ℝ) (lam_seq : ℕ → Fin 2 → ℝ)
        (y_seq : ℕ → ℕ → Fin 2 → ℝ) (u_seq : ℕ → ℕ → Fin 2 × Unit → ℝ)
        (y_s_seq : ℕ → Fin 2 → ℝ) (u_s_seq : ℕ → Fin 2 × Unit → ℝ),
        x_seq 0 = x₀ →
        (∀ t, x_seq (t + 1) =
          closedLoopNextState (A ()) (B ()) U (x_seq t) (lam_seq t) (u_seq t 0) 0) →
        (∀ t, IsVertexConvexComb V (y_seq t 0) (x_seq t) (lam_seq t)) →
        (∀ t, IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
          (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t)) →
        (∀ t, 1 ≤ x_seq t ()) ∧
          (∀ t, (4 / 7 : ℝ) ≤ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r) ∧
          ¬ Tendsto (fun t ↦ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
              atTop (𝓝 (optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r)) ∧
          ¬ Tendsto y_s_seq atTop (𝓝 (0 : Fin 2 → ℝ)) ∧
          (∀ k ≤ N, ¬ Tendsto (fun t ↦ y_seq t k) atTop (𝓝 (0 : Fin 2 → ℝ))) := by
    intro x_seq lam_seq y_seq u_seq y_s_seq u_s_seq hx0_eq hdyn hlam_seq hopt_seq
    have hx_ge : ∀ t : ℕ, 1 ≤ x_seq t () := by
      intro t
      induction t with
      | zero => simp [hx0_eq, x₀]
      | succ t ih =>
        have hopt_t := hopt_seq t
        rw [isOptimalImplementedCCTMPC_def] at hopt_t
        have hfeas_t := hopt_t.1
        have htr0 := mem_transitionSet_iff.mp
          ((isFeasibleImplementedCCTMPC_iff.mp hfeas_t).2.2.1 0 (by omega))
        have hlam_t := isVertexConvexComb_iff.mp (hlam_seq t)
        have hmu_mem : mpcControlLaw U (lam_seq t) (u_seq t 0) ∈ 𝒰 := by
          rw [mpcControlLaw_def]
          exact h𝒰_conv.sum_mem (fun j _ ↦ (isSimplexWeight_iff.mp hlam_t.1).1 j)
            (isSimplexWeight_iff.mp hlam_t.1).2 (fun j _ ↦ htr0.2.2.2 j)
        have hmu_ge : (-1 : ℝ) ≤ mpcControlLaw U (lam_seq t) (u_seq t 0) () := hmu_mem.1
        have hnext :
            x_seq (t + 1) () = 2 * x_seq t () + mpcControlLaw U (lam_seq t) (u_seq t 0) () := by
          rw [hdyn t, closedLoopNextState_def, nextState_def]
          simp [A, B, Matrix.mulVec, dotProduct]
        linarith
    have hprops :
        ∀ t : ℕ,
          y_seq t 0 0 = 1 ∧ y_seq t 1 0 = 1 ∧ y_s_seq t 0 = 1 ∧
            (4 / 7 : ℝ) ≤ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r := by
      intro t
      have hopt_t := hopt_seq t
      rw [isOptimalImplementedCCTMPC_def] at hopt_t
      have hfeas_t := hopt_t.1
      have hlow := hfeas_lower (hx_ge t) hfeas_t
      have hval_eq := implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC (hopt_seq t)
      exact ⟨hlow.1, hlow.2.1, hlow.2.2.1, by linarith⟩
    refine ⟨hx_ge, fun t ↦ (hprops t).2.2.2, ?_, ?_, ?_⟩
    · intro hlim
      rw [hCo_zero] at hlim
      have hge : (4 / 7 : ℝ) ≤ 0 :=
        ge_of_tendsto hlim (Filter.Eventually.of_forall fun t ↦ (hprops t).2.2.2)
      linarith
    · intro hlim
      have hlim0 : Tendsto (fun t ↦ y_s_seq t 0) atTop (𝓝 (0 : ℝ)) :=
        (continuous_apply 0).continuousAt.tendsto.comp hlim
      have hge : (1 : ℝ) ≤ 0 :=
        ge_of_tendsto hlim0 (Filter.Eventually.of_forall fun t ↦ le_of_eq (hprops t).2.2.1.symm)
      linarith
    · intro k hk hlim
      have hlim0 : Tendsto (fun t ↦ y_seq t k 0) atTop (𝓝 (0 : ℝ)) :=
        (continuous_apply 0).continuousAt.tendsto.comp hlim
      have hk01 : k = 0 ∨ k = 1 := by omega
      have hge : (1 : ℝ) ≤ 0 := by
        rcases hk01 with rfl | rfl
        · exact ge_of_tendsto hlim0 (Filter.Eventually.of_forall fun t ↦ le_of_eq (hprops t).1.symm)
        · exact ge_of_tendsto hlim0
            (Filter.Eventually.of_forall fun t ↦ le_of_eq (hprops t).2.1.symm)
      linarith
  exact ⟨hV, hd, h𝒳_conv, h𝒰_conv, h𝒳_closed, h𝒰_closed, h𝒲_compact, hM,
    hQv, hQc, hQr, hQ, hP, hγ₀, hγ₁, hPQ, hfeasRCI, hstrict, hoptRCI, hCo_zero,
    hexists_traj, hforall_traj⟩

end Papers.arxiv_2405_03629
