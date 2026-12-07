module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Unyi, "Gradient Calculations for
   Nonrigid Surface Registration", arXiv:2401.02449, https://arxiv.org/abs/2401.02449. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2401_02449.Basic

/-!
# ARAP Nonrigid Surface Registration Gradients and Matrix Blocks

Formalization (under standard Lean axioms) of the graph-Laplacian neighbor-sum bridges,
nonlinear and small-angle linearized as-rigid-as-possible (ARAP) registration objectives, exact
partial gradients and stationarity equations with respect to global rotation $\tilde{\mathbf{r}}$,
global translation $\tilde{\mathbf{t}}$, per-vertex local rotations $\tilde{\mathbf{r}}_j$, and
deformed vertex positions $\mathbf{z}_j^{t+1}$, and the named `(6 + 6 * N)` block components of
the ARAP linear system.

## Main declarations

- **Graph Laplacian and neighbor-sum bridges**: `sum_neighborFinset_comm`,
  `sum_lapMatrix_smul_eq`, `sum_lapMatrix_smul_sub_eq`, `sum_lapMatrix_smul_sq_hatMatrix`.
- **ARAP objectives**: `arapNonlinearObjective`, `arapNonlinearObjective_def`,
  `arapLinearizedObjective`, `arapLinearizedObjective_def`,
  `arapPaperObjectiveWithUpdatedClosest`, `arapPaperObjectiveWithUpdatedClosest_def`,
  `arapNonlinearObjective_one_add_hatMatrix`,
  `arapPaperObjectiveWithUpdatedClosest_gradient_counterexample`.
- **ARAP partial gradients and stationarity**: `hasGradientAt_arapLinearizedObjective_r`,
  `arap_r_stationarity_iff`, `hasGradientAt_arapLinearizedObjective_t`,
  `arap_t_stationarity_iff`, `hasGradientAt_arapLinearizedObjective_rloc`,
  `arap_rloc_stationarity_iff`, `hasGradientAt_arapLinearizedObjective_z`,
  `arap_z_stationarity_eq`, `arap_z_stationarity_iff`.
- **Index equivalence and matrix blocks**: `ArapIdx`, `arapIdxEquiv`, `arapIdxEquiv_symm_apply`,
  `symm_arapIdxEquiv_apply`, `arapIdxEquiv_inl_val`, `arapIdxEquiv_inr_inl_val`,
  `arapIdxEquiv_inr_inr_inl_val`, `arapIdxEquiv_inr_inr_inr_val`, `arapArr`, `arapAtr`,
  `arapAzr`, `arapArt`, `arapAtt`, `arapAzt`, `arapArlocPaper`, `arapArlocRepaired`,
  `arapArlocPaper_eq_neg_arapArlocRepaired`, `arapAzrloc`, `arapArz`, `arapAtz`, `arapArlocz`,
  `arapAzz` (with `_def` and `_apply` API lemmas).

## Source correspondence

From Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations*
(`arXiv:2401.02449v1`), Section 2 (as-rigid-as-possible registration):
- Nonlinear and small-angle linearized ARAP registration objectives (`arapNonlinearObjective`,
  `arapLinearizedObjective`, `arapNonlinearObjective_one_add_hatMatrix`).
- Partial gradients and normal equations with respect to $\tilde{\mathbf{r}}$,
  $\tilde{\mathbf{t}}$, $\tilde{\mathbf{r}}_j$, and $\mathbf{z}_j^{t+1}$.
- Named matrix blocks `arapArr` through `arapAzz` of the `(6 + 6 * N) × (6 + 6 * N)` system.

## Formalization notes

2. In Section 2.1 (`main.tex:154` vs `main.tex:171-173`), the ARAP minimization problem prints
   the dynamically updated closest-point term $\Pi_{\mathcal{Y}}(\mathbf{z}_i^{t+1})$ inside
   the objective (`arapPaperObjectiveWithUpdatedClosest`), whereas the $\mathbf{z}_j^{t+1}$
   gradient calculation differentiates the frozen previous-iterate closest-point term
   $\Pi_{\mathcal{Y}}(\mathbf{z}_i^t)$ (`arapLinearizedObjective`). On a smooth 2D target plane
   `xyPlane` with positive weights and a 4-vertex tetrahedron mesh, the true gradient of
   `arapPaperObjectiveWithUpdatedClosest` differs from the frozen-iterate gradient
   (`arapPaperObjectiveWithUpdatedClosest_gradient_counterexample`).
-/

public section

namespace Papers.arxiv_2401_02449

open InnerProductGeometry Matrix
open scoped Matrix

/-! ### 1. Graph Laplacian and neighbor-sum bridges -/

section LaplacianBridges

/-- Reversing the order of summation over undirected graph edges `k ∈ G.neighborFinset i`. -/
theorem sum_neighborFinset_comm {N : ℕ} {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (f : Fin N → Fin N → M) :
    ∑ i : Fin N, ∑ k ∈ G.neighborFinset i, f i k =
      ∑ i : Fin N, ∑ k ∈ G.neighborFinset i, f k i := by
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp only [G.adj_comm]

private lemma lapMatrix_entry_eq_sum_neighborFinset {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (j m : Fin N) :
    G.lapMatrix ℝ j m =
      ∑ k ∈ G.neighborFinset j, ((if j = m then (1 : ℝ) else 0) - (if k = m then 1 else 0)) := by
  let e : Fin N → ℝ := fun k ↦ if k = m then 1 else 0
  have hmul : (G.lapMatrix ℝ *ᵥ e) j = G.lapMatrix ℝ j m := by simp [Matrix.mulVec, dotProduct, e]
  rw [← hmul, G.lapMatrix_mulVec_apply']

/-- Bridge between a graph-Laplacian row sum `∑ k, L_{j k} • v k` and
`- ∑ k ∈ N(j), (v k - v j)`. -/
theorem sum_lapMatrix_smul_eq {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (j : Fin N) (v : Fin N → M) :
    ∑ k : Fin N, G.lapMatrix ℝ j k • v k = - ∑ k ∈ G.neighborFinset j, (v k - v j) := by
  have h1 : ∑ m : Fin N, G.lapMatrix ℝ j m • v m = ∑ k ∈ G.neighborFinset j, (v j - v k) := by
    simp_rw [lapMatrix_entry_eq_sum_neighborFinset, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (neg_sub _ _).symm

/-- Bridge between `∑ k, L_{j k} • (v j - v k)` and `- ∑ k ∈ N(j), (v j - v k)`. -/
theorem sum_lapMatrix_smul_sub_eq {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (j : Fin N) (v : Fin N → M) :
    ∑ k : Fin N, G.lapMatrix ℝ j k • (v j - v k) = - ∑ k ∈ G.neighborFinset j, (v j - v k) := by
  simpa only [sub_self, sub_zero] using sum_lapMatrix_smul_eq G j (fun k ↦ v j - v k)

/-- Bridge between `∑ k, L_{j k} • (X_j - X_k)^2` and `- ∑ k ∈ N(j), (X_k - X_j)^2`. -/
theorem sum_lapMatrix_smul_sq_hatMatrix {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    ∑ k : Fin N, G.lapMatrix ℝ j k •
        ((hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k))) =
      - ∑ k ∈ G.neighborFinset j,
        ((hatMatrix (x k) - hatMatrix (x j)) * (hatMatrix (x k) - hatMatrix (x j))) := by
  have h := sum_lapMatrix_smul_eq G j
    (fun k ↦ (hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k)))
  simp only [sub_self, zero_mul, sub_zero] at h
  rw [h]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← neg_sub (hatMatrix (x k)) (hatMatrix (x j)), neg_mul_neg]

end LaplacianBridges

/-! ### 2. As-rigid-as-possible registration objectives -/

section ArapObjectives

/-- Nonlinear ARAP objective on target surface `Y ⊆ ℝ³` prior to small-angle rotation
linearization and previous-iterate closest-point substitution. -/
noncomputable def arapNonlinearObjective {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3))
    (Rloc : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w₁ * ∑ i : Fin N, ‖Metric.nearestPointProj Y (z i) - z i‖ ^ 2 +
    w₂ * ∑ i : Fin N, ‖R.toEuclideanLin (x i) + t - z i‖ ^ 2 +
    w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
      ‖(Rloc i).toEuclideanLin (x k - x i) - (z k - z i)‖ ^ 2

/-- Definitional expansion of `arapNonlinearObjective`. -/
theorem arapNonlinearObjective_def {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3))
    (Rloc : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapNonlinearObjective w₁ w₂ w₃ G Y x R t Rloc z =
      w₁ * ∑ i : Fin N, ‖Metric.nearestPointProj Y (z i) - z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖R.toEuclideanLin (x i) + t - z i‖ ^ 2 +
        w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
          ‖(Rloc i).toEuclideanLin (x k - x i) - (z k - z i)‖ ^ 2 := by rfl

/-- Linearized ARAP registration objective with fixed previous closest points `p i`,
small-angle global rotation `r`, translation `t`, local rotations `rloc`, and positions `z`. -/
noncomputable def arapLinearizedObjective {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w₁ * ∑ i : Fin N, ‖p i - z i‖ ^ 2 +
    w₂ * ∑ i : Fin N, ‖x i + cross3 r (x i) + t - z i‖ ^ 2 +
    w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
      ‖(x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2

/-- Definitional expansion of `arapLinearizedObjective`. -/
theorem arapLinearizedObjective_def {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z =
      w₁ * ∑ i : Fin N, ‖p i - z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖x i + cross3 r (x i) + t - z i‖ ^ 2 +
        w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
          ‖(x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2 := by rfl

/-- Small-angle linearized ARAP objective on target surface `Y ⊆ ℝ³` with dynamically updated
closest points `Metric.nearestPointProj Y (z i)` (`main.tex:154-155`). -/
noncomputable def arapPaperObjectiveWithUpdatedClosest {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w₁ * ∑ i : Fin N, ‖Metric.nearestPointProj Y (z i) - z i‖ ^ 2 +
    w₂ * ∑ i : Fin N, ‖x i + cross3 r (x i) + t - z i‖ ^ 2 +
    w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
      ‖(x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2

/-- Definitional expansion of `arapPaperObjectiveWithUpdatedClosest` in terms of
`arapLinearizedObjective` with closest points evaluated at `z`. -/
theorem arapPaperObjectiveWithUpdatedClosest_def {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPaperObjectiveWithUpdatedClosest w₁ w₂ w₃ G Y x r t rloc z =
      arapLinearizedObjective w₁ w₂ w₃ G
        (fun i ↦ Metric.nearestPointProj Y (z i)) x r t rloc z := by rfl

private lemma one_add_hatMatrix_toEuclideanLin (u v : EuclideanSpace ℝ (Fin 3)) :
    (1 + hatMatrix u).toEuclideanLin v = v + cross3 u v := by
  rw [map_add, LinearMap.add_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    hatMatrix_toEuclideanLin]

/-- Evaluating `arapNonlinearObjective` at `1 + hatMatrix r` and `fun i ↦ 1 + hatMatrix (rloc i)`
recovers `arapPaperObjectiveWithUpdatedClosest`. -/
theorem arapNonlinearObjective_one_add_hatMatrix {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapNonlinearObjective w₁ w₂ w₃ G Y x (1 + hatMatrix r) t
        (fun i ↦ 1 + hatMatrix (rloc i)) z =
      arapPaperObjectiveWithUpdatedClosest w₁ w₂ w₃ G Y x r t rloc z := by
  simp only [arapNonlinearObjective_def, arapPaperObjectiveWithUpdatedClosest_def,
    arapLinearizedObjective_def, one_add_hatMatrix_toEuclideanLin]

end ArapObjectives

/-! ### 3. Partial gradients and stationarity equations for ARAP -/

section ArapGradients

private lemma cross3_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v u) = - (hatMatrix u * hatMatrix u).toEuclideanLin v := by
  rw [cross3_anticomm v u, cross3_neg_right, ← hatMatrix_toEuclideanLin u v,
    ← hatMatrix_toEuclideanLin u ((hatMatrix u).toEuclideanLin v),
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma cross3_sub_left (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = - (hatMatrix u).toEuclideanLin v := by
  rw [cross3_neg_right, hatMatrix_toEuclideanLin]

private lemma sum_toEuclideanLin {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ i ∈ s, M i).toEuclideanLin v = ∑ i ∈ s, (M i).toEuclideanLin v := by
  rw [map_sum, LinearMap.sum_apply]

private lemma toEuclideanLin_ofLp (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- Partial gradient of `arapLinearizedObjective` with respect to global rotation `r`. -/
theorem hasGradientAt_arapLinearizedObjective_r {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun r' ↦ arapLinearizedObjective w₁ w₂ w₃ G p x r' t rloc z)
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i)) r := by
  have hsum : HasGradientAt (fun r' ↦ ∑ i : Fin N, ‖x i + cross3 r' (x i) + t - z i‖ ^ 2)
      ((2 : ℝ) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i)) r := by
    rw [Finset.smul_sum]
    exact hasGradientAt_finset_sum Finset.univ fun i _ ↦
      hasGradientAt_norm_sq_cross_add (x i) t (z i) r
  exact ((hasGradientAt_congr_grad (hasGradientAt_const_mul w₂ hsum)
    (by rw [smul_smul, mul_comm w₂ 2])).const_add _).add_const _

/-- Equivalence between vanishing of the global rotation gradient (`w₂ ≠ 0`) and the first
block equation of the ARAP linear system. -/
theorem arap_r_stationarity_iff {N : ℕ} {w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) = 0) ↔
      - (∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)).toEuclideanLin r +
        (∑ i : Fin N, hatMatrix (x i)).toEuclideanLin t -
        ∑ i : Fin N, (hatMatrix (x i)).toEuclideanLin (z i) = 0 := by
  rw [smul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hw₂)]
  have hterm : ∀ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) =
      - (hatMatrix (x i) * hatMatrix (x i)).toEuclideanLin r +
        (hatMatrix (x i)).toEuclideanLin t - (hatMatrix (x i)).toEuclideanLin (z i) := fun i ↦ by
    rw [sub_eq_add_neg, cross3_add_right, cross3_add_right, cross3_add_right, cross3_self,
      zero_add, cross3_cross3_right, ← hatMatrix_toEuclideanLin (x i) t, cross3_sub_left,
      ← sub_eq_add_neg]
  simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_toEuclideanLin]

/-- Partial gradient of `arapLinearizedObjective` with respect to global translation `t`. -/
theorem hasGradientAt_arapLinearizedObjective_t {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun t' ↦ arapLinearizedObjective w₁ w₂ w₃ G p x r t' rloc z)
      ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i)) t := by
  have hsum : HasGradientAt (fun t' ↦ ∑ i : Fin N, ‖x i + cross3 r (x i) + t' - z i‖ ^ 2)
      ((2 : ℝ) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i)) t := by
    rw [Finset.smul_sum]
    refine hasGradientAt_finset_sum Finset.univ fun i _ ↦ ?_
    have h1 := hasGradientAt_norm_sq_add_const (x i + cross3 r (x i) - z i) t
    have hfun : (fun t' ↦ ‖(x i + cross3 r (x i) - z i) + t'‖ ^ 2) =
        (fun t' ↦ ‖x i + cross3 r (x i) + t' - z i‖ ^ 2) := by ext t'; congr 1; abel_nf
    exact hasGradientAt_congr_grad (hfun ▸ h1) (by abel_nf)
  exact ((hasGradientAt_congr_grad (hasGradientAt_const_mul w₂ hsum)
    (by rw [smul_smul, mul_comm w₂ 2])).const_add _).add_const _

/-- Equivalence between vanishing of the global translation gradient (`w₂ ≠ 0`) and the second
block equation of the ARAP linear system. -/
theorem arap_t_stationarity_iff {N : ℕ} {w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ↔
      - (∑ i : Fin N, hatMatrix (x i)).toEuclideanLin r + (N : ℝ) • t - ∑ i : Fin N, z i =
        - ∑ i : Fin N, x i := by
  rw [smul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hw₂)]
  have hsum : ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) =
      ∑ i : Fin N, x i + (- (∑ i : Fin N, hatMatrix (x i)).toEuclideanLin r + (N : ℝ) • t -
        ∑ i : Fin N, z i) := by
    simp_rw [cross3_eq_neg_hatMatrix, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, sum_toEuclideanLin]
    abel
  rw [hsum, add_eq_zero_iff_eq_neg']

/-- Partial gradient of `arapLinearizedObjective` with respect to the local rotation `rloc j`. -/
theorem hasGradientAt_arapLinearizedObjective_rloc {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    HasGradientAt
      (fun rj ↦ arapLinearizedObjective w₁ w₂ w₃ G p x r t (Function.update rloc j rj) z)
      ((2 * w₃) • ∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)))
      (rloc j) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun rj ↦ ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
    ‖(x k - x i) + cross3 (Function.update rloc j rj i) (x k - x i) - (z k - z i)‖ ^ 2
  have hdouble : HasGradientAt f
      ((2 : ℝ) • ∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)))
      (rloc j) := by
    have houter : HasGradientAt f
        (∑ i : Fin N, if i = j then (2 : ℝ) • ∑ k ∈ G.neighborFinset j,
          cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) else 0)
        (rloc j) := by
      refine hasGradientAt_finset_sum Finset.univ fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Function.update_self, Finset.smul_sum]
        exact hasGradientAt_finset_sum (G.neighborFinset i) fun k _ ↦ by
          simpa only [add_zero] using
            hasGradientAt_norm_sq_cross_add (x k - x i) 0 (z k - z i) (rloc i)
      · simp only [hij, ↓reduceIte, Function.update_of_ne hij]
        exact hasGradientAt_const_val _ (rloc j)
    refine hasGradientAt_congr_grad houter ?_
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  exact (hasGradientAt_congr_grad (hasGradientAt_const_mul w₃ hdouble)
    (by rw [smul_smul, mul_comm w₃ 2])).const_add _

/-- Equivalence between vanishing of the local rotation gradient (`w₃ ≠ 0`) and the local
rotation block equation of the ARAP linear system. -/
theorem arap_rloc_stationarity_iff {N : ℕ} {w₃ : ℝ} (hw₃ : w₃ ≠ 0)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    ((2 * w₃) • ∑ k ∈ G.neighborFinset j,
      cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) = 0) ↔
      - (∑ k ∈ G.neighborFinset j,
          (hatMatrix (x k) - hatMatrix (x j)) * (hatMatrix (x k) - hatMatrix (x j))) *ᵥ
          (rloc j).ofLp +
        ∑ k ∈ G.neighborFinset j,
          (hatMatrix (x k) - hatMatrix (x j)) *ᵥ (z j - z k).ofLp = 0 := by
  rw [smul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hw₃),
    ← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_zero]
  have hterm : ∀ k, cross3 (x k - x j)
      ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) =
      - ((hatMatrix (x k) - hatMatrix (x j)) *
          (hatMatrix (x k) - hatMatrix (x j))).toEuclideanLin (rloc j) +
        (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (z j - z k) := fun k ↦ by
    rw [sub_eq_add_neg ((x k - x j) + cross3 (rloc j) (x k - x j)) (z k - z j),
      cross3_add_right, cross3_add_right, cross3_self, zero_add, cross3_cross3_right,
      cross3_sub_left, hatMatrix_sub, ← neg_sub (z k) (z j), LinearMap.map_neg]
  have hvec : ∑ k ∈ G.neighborFinset j,
      cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) =
      - (∑ k ∈ G.neighborFinset j,
          (hatMatrix (x k) - hatMatrix (x j)) *
            (hatMatrix (x k) - hatMatrix (x j))).toEuclideanLin (rloc j) +
        ∑ k ∈ G.neighborFinset j,
          (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (z j - z k) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_toEuclideanLin]
  rw [hvec, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_sum, toEuclideanLin_ofLp,
    Matrix.neg_mulVec]
  simp only [toEuclideanLin_ofLp]

private lemma hasGradientAt_sum_norm_sq_sub_update {N : ℕ}
    (c z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    HasGradientAt (fun zj ↦ ∑ i : Fin N, ‖c i - Function.update z j zj i‖ ^ 2)
      ((2 : ℝ) • (z j - c j)) (z j) := by
  have h : HasGradientAt (fun zj ↦ ∑ i : Fin N, ‖c i - Function.update z j zj i‖ ^ 2)
      (∑ i : Fin N, if i = j then (2 : ℝ) • (z j - c j) else 0) (z j) := by
    refine hasGradientAt_finset_sum Finset.univ fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Function.update_self]
      exact hasGradientAt_norm_sq_sub_left (c i) (z i)
    · simp only [hij, ↓reduceIte, Function.update_of_ne hij]
      exact hasGradientAt_const_val _ (z j)
  refine hasGradientAt_congr_grad h ?_
  rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]

private lemma hasGradientAt_arap_edge_sum {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    HasGradientAt
      (fun zj ↦ ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
        ‖(x k - x i) + cross3 (rloc i) (x k - x i) -
          (Function.update z j zj k - Function.update z j zj i)‖ ^ 2)
      ((2 : ℝ) • ∑ k ∈ G.neighborFinset j,
        ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
          (2 : ℝ) • (z k - z j)))
      (z j) := by
  have hdouble : HasGradientAt
      (fun zj ↦ ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
        ‖(x k - x i) + cross3 (rloc i) (x k - x i) -
          (Function.update z j zj k - Function.update z j zj i)‖ ^ 2)
      (∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
        ((if i = j then (2 : ℝ) • ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j))
          else 0) +
         (if k = j then (2 : ℝ) • ((x i - x j) + cross3 (rloc i) (x i - x j) - (z i - z j))
          else 0)))
      (z j) := by
    refine hasGradientAt_finset_sum Finset.univ fun i _ ↦
      hasGradientAt_finset_sum (G.neighborFinset i) fun k hk ↦ ?_
    have hik : i ≠ k := ((G.mem_neighborFinset i k).mp hk).ne
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hik.symm, add_zero]
      have h1 := hasGradientAt_norm_sq_add_const
        ((x k - x i) + cross3 (rloc i) (x k - x i) - z k) (z i)
      have hfun : (fun zj ↦ ‖((x k - x i) + cross3 (rloc i) (x k - x i) - z k) + zj‖ ^ 2) =
          (fun zj ↦ ‖(x k - x i) + cross3 (rloc i) (x k - x i) -
            (Function.update z i zj k - Function.update z i zj i)‖ ^ 2) := by
        ext zj; rw [Function.update_of_ne hik.symm, Function.update_self]; congr 1; abel_nf
      exact hasGradientAt_congr_grad (hfun ▸ h1) (by abel_nf)
    · by_cases hkj : k = j
      · subst hkj; simp only [hij, ↓reduceIte, zero_add]
        have h1 := hasGradientAt_norm_sq_sub_left
          ((x k - x i) + cross3 (rloc i) (x k - x i) + z i) (z k)
        have hfun : (fun zj ↦ ‖((x k - x i) + cross3 (rloc i) (x k - x i) + z i) - zj‖ ^ 2) =
            (fun zj ↦ ‖(x k - x i) + cross3 (rloc i) (x k - x i) -
              (Function.update z k zj k - Function.update z k zj i)‖ ^ 2) := by
          ext zj; rw [Function.update_self, Function.update_of_ne hij]; congr 1; abel_nf
        exact hasGradientAt_congr_grad (hfun ▸ h1)
          (by rw [← neg_sub (x i) (x k), cross3_neg_right]; abel_nf)
      · simp only [hij, ↓reduceIte, hkj, add_zero]
        have hfun : (fun zj ↦ ‖(x k - x i) + cross3 (rloc i) (x k - x i) -
            (Function.update z j zj k - Function.update z j zj i)‖ ^ 2) =
            (fun _ ↦ ‖(x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2) := by
          ext zj; rw [Function.update_of_ne hkj, Function.update_of_ne hij]
        exact hfun ▸ hasGradientAt_const_val _ (z j)
  refine hasGradientAt_congr_grad hdouble ?_
  simp_rw [Finset.sum_add_distrib]
  have hite_sum : ∀ (f : Fin N → EuclideanSpace ℝ (Fin 3)),
      (∑ i : Fin N, ∑ k ∈ G.neighborFinset i, if i = j then f k else 0) =
        ∑ k ∈ G.neighborFinset j, f k := fun f ↦ by
    have hite : ∀ i : Fin N, (∑ k ∈ G.neighborFinset i, if i = j then f k else 0) =
        if i = j then ∑ k ∈ G.neighborFinset j, f k else 0 := fun i ↦ by
      split_ifs with h <;> first | (subst h; rfl) | simp
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have s1 := hite_sum fun k ↦ (2 : ℝ) • ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j))
  have s2 : (∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
      if k = j then (2 : ℝ) • ((x i - x j) + cross3 (rloc i) (x i - x j) - (z i - z j))
      else 0) =
      ∑ k ∈ G.neighborFinset j,
        (2 : ℝ) • ((x k - x j) + cross3 (rloc k) (x k - x j) - (z k - z j)) := by
    rw [sum_neighborFinset_comm G (fun i k ↦
      if k = j then (2 : ℝ) • ((x i - x j) + cross3 (rloc i) (x i - x j) - (z i - z j)) else 0)]
    exact hite_sum _
  rw [s1, s2, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_add, cross3_add_left]; congr 1; rw [two_smul, two_smul]; abel

/-- Partial gradient of `arapLinearizedObjective` with respect to deformed vertex position
`z j`. -/
theorem hasGradientAt_arapLinearizedObjective_z {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    HasGradientAt
      (fun zj ↦ arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc (Function.update z j zj))
      ((2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
        w₃ • ∑ k ∈ G.neighborFinset j,
          ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
            (2 : ℝ) • (z k - z j))))
      (z j) := by
  have hz1 := hasGradientAt_sum_norm_sq_sub_update p z j
  have hz2 : HasGradientAt
      (fun zj ↦ ∑ i : Fin N,
        ‖x i + cross3 r (x i) + t - Function.update z j zj i‖ ^ 2)
      ((2 : ℝ) • (z j - x j - cross3 r (x j) - t)) (z j) :=
    hasGradientAt_congr_grad
      (hasGradientAt_sum_norm_sq_sub_update (fun i ↦ x i + cross3 r (x i) + t) z j)
      (by congr 1; abel)
  have hz3 := hasGradientAt_arap_edge_sum G x rloc z j
  have hsum := hasGradientAt_add
    (hasGradientAt_add (hasGradientAt_const_mul w₁ hz1) (hasGradientAt_const_mul w₂ hz2))
    (hasGradientAt_const_mul w₃ hz3)
  refine hasGradientAt_congr_grad hsum ?_
  rw [smul_comm w₁ 2, smul_comm w₂ 2, smul_comm w₃ 2, ← smul_add, ← smul_add]

/-- Algebraic rearrangement of the `z j`-gradient expression into the `(w₁ + w₂) • z j`,
graph-Laplacian, global/local-rotation, and right-hand-side terms. -/
theorem arap_z_stationarity_eq {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
      w₃ • ∑ k ∈ G.neighborFinset j,
        ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
          (2 : ℝ) • (z k - z j)) =
      ((w₁ + w₂) • z j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (z k - z j) +
        w₂ • (hatMatrix (x j)).toEuclideanLin r - w₂ • t -
        w₃ • ∑ k ∈ G.neighborFinset j,
          (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (rloc j + rloc k)) -
      (w₁ • p j + w₂ • x j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (x k - x j)) := by
  simp_rw [cross3_eq_neg_hatMatrix, hatMatrix_sub, map_sub, LinearMap.sub_apply]
  simp only [add_comm _ (rloc j), sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, smul_add, smul_neg, neg_neg, ← Finset.smul_sum, smul_smul,
    mul_comm w₃ 2, add_smul w₁ w₂]
  abel

/-- Equivalence between vanishing of the deformed-vertex gradient and the `z_j` block equation
of the ARAP linear system. -/
theorem arap_z_stationarity_iff {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    ((2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
      w₃ • ∑ k ∈ G.neighborFinset j,
        ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
          (2 : ℝ) • (z k - z j))) = 0) ↔
      (w₁ + w₂) • z j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (z k - z j) +
        w₂ • (hatMatrix (x j)).toEuclideanLin r - w₂ • t -
        w₃ • ∑ k ∈ G.neighborFinset j,
          (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (rloc j + rloc k) =
        w₁ • p j + w₂ • x j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (x k - x j) := by
  rw [smul_eq_zero, or_iff_right two_ne_zero, arap_z_stationarity_eq, sub_eq_zero]

/-- Genuine-carrier counterexample to the updated-closest-point vs. frozen-closest-point gradient
in Section 2.1 (`main.tex:154` vs `main.tex:171-173`): on the smooth closed convex target plane
`Y = xyPlane ⊆ ℝ³` with positive weights `w₁ = w₂ = w₃ = 1`, a non-collinear 4-vertex tetrahedron
mesh `x` on `⊤ : SimpleGraph (Fin 4)`, previous iterate `z_prev = 0` with frozen closest points
`p i = Metric.nearestPointProj Y (z_prev i)`, and `z 0 = (1, 0, 1)`, the exact gradient of
`arapPaperObjectiveWithUpdatedClosest` at `z 0` differs from the exact gradient of
`arapLinearizedObjective` at `z 0`. -/
theorem arapPaperObjectiveWithUpdatedClosest_gradient_counterexample :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 3)))
      (x z_prev p z : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (g_updated g_frozen : EuclideanSpace ℝ (Fin 3)),
      Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧
      (∀ i : Fin 4, ∃ k₁ k₂ : Fin 4,
        (⊤ : SimpleGraph (Fin 4)).Adj i k₁ ∧ (⊤ : SimpleGraph (Fin 4)).Adj i k₂ ∧
          cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0) ∧
      (∀ i : Fin 4, p i = Metric.nearestPointProj Y (z_prev i)) ∧
      HasGradientAt
        (fun zj ↦ arapPaperObjectiveWithUpdatedClosest 1 1 1 (⊤ : SimpleGraph (Fin 4))
          Y x 0 0 0 (Function.update z 0 zj))
        g_updated (z 0) ∧
      HasGradientAt
        (fun zj ↦ arapLinearizedObjective 1 1 1 (⊤ : SimpleGraph (Fin 4))
          p x 0 0 0 (Function.update z 0 zj))
        g_frozen (z 0) ∧
      g_updated ≠ g_frozen := by
  let Y : Set (EuclideanSpace ℝ (Fin 3)) := xyPlane
  let G : SimpleGraph (Fin 4) := ⊤
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![0, WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
  let z_prev : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let p : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ Metric.nearestPointProj Y (z_prev i)
  let z : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![1, 0, 1], 0, 0, 0]
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let rloc0 : Fin 4 → EuclideanSpace ℝ (Fin 3) := 0
  let rest : EuclideanSpace ℝ (Fin 3) :=
    (z 0 - x 0 - cross3 0 (x 0) - 0) +
      ∑ k ∈ G.neighborFinset 0,
        ((2 : ℝ) • (x k - x 0) + cross3 (rloc0 k + rloc0 0) (x k - x 0) -
          (2 : ℝ) • (z k - z 0))
  let g_updated : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • (e₂ + rest)
  let g_frozen : EuclideanSpace ℝ (Fin 3) :=
    (2 : ℝ) • ((1 : ℝ) • (z 0 - p 0) + (1 : ℝ) • (z 0 - x 0 - cross3 0 (x 0) - 0) +
      (1 : ℝ) • ∑ k ∈ G.neighborFinset 0,
        ((2 : ℝ) • (x k - x 0) + cross3 (rloc0 k + rloc0 0) (x k - x 0) -
          (2 : ℝ) • (z k - z 0)))
  have hne : ∀ (a : Fin 3) (u v : EuclideanSpace ℝ (Fin 3)),
      cross3 u v a ≠ 0 → cross3 u v ≠ 0 :=
    fun a u v ha h0 ↦ ha (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp a) h0)
  have hx : ∀ i : Fin 4, ∃ k₁ k₂ : Fin 4,
      G.Adj i k₁ ∧ G.Adj i k₂ ∧ cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0 := by
    intro i; fin_cases i
    · exact ⟨1, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 1, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 1, by decide, by decide, hne 1 _ _ (by simp [x, cross3_apply_one])⟩
  have hp0 : p 0 = 0 :=
    nearestPointProj_eq_self_of_mem ((mem_xyPlane_iff 0).mpr rfl)
  have hw1_fun : (fun zj : EuclideanSpace ℝ (Fin 3) ↦
      ∑ i : Fin 4, ‖Metric.nearestPointProj Y (Function.update z 0 zj i) -
        Function.update z 0 zj i‖ ^ 2) =
      (fun zj : EuclideanSpace ℝ (Fin 3) ↦ (inner ℝ e₂ (0 - zj)) ^ 2) := by
    ext zj
    have hzero : Metric.nearestPointProj Y 0 = 0 :=
      nearestPointProj_eq_self_of_mem ((mem_xyPlane_iff 0).mpr rfl)
    rw [Fin.sum_univ_four]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, hzero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [show Y = xyPlane from rfl, nearestPointProj_xyPlane, EuclideanSpace.norm_sq_eq,
      inner_euclidean3_eq_dot, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e₂]
    ring
  have hw1_grad : HasGradientAt
      (fun zj : EuclideanSpace ℝ (Fin 3) ↦
        ∑ i : Fin 4, ‖Metric.nearestPointProj Y (Function.update z 0 zj i) -
          Function.update z 0 zj i‖ ^ 2)
      ((2 : ℝ) • e₂) (z 0) := by
    rw [hw1_fun]
    refine hasGradientAt_congr_grad (hasGradientAt_sq_inner_sub' e₂ 0 (z 0)) ?_
    have hin : inner ℝ e₂ (z 0 - 0) = 1 := by
      rw [sub_zero, inner_euclidean3_eq_dot, dotProduct, Fin.sum_univ_three]
      simp [e₂, z]
    rw [hin, mul_one]
  have hz2 : HasGradientAt
      (fun zj ↦ ∑ i : Fin 4, ‖x i + cross3 0 (x i) + 0 - Function.update z 0 zj i‖ ^ 2)
      ((2 : ℝ) • (z 0 - x 0 - cross3 0 (x 0) - 0)) (z 0) :=
    hasGradientAt_congr_grad
      (hasGradientAt_sum_norm_sq_sub_update (fun i ↦ x i + cross3 0 (x i) + 0) z 0)
      (by congr 1; abel)
  have hz3 := hasGradientAt_arap_edge_sum G x rloc0 z 0
  have hupd : HasGradientAt
      (fun zj ↦ arapPaperObjectiveWithUpdatedClosest 1 1 1 G Y x 0 0 rloc0
        (Function.update z 0 zj))
      g_updated (z 0) := by
    have hsum := hasGradientAt_add
      (hasGradientAt_add (hasGradientAt_const_mul 1 hw1_grad) (hasGradientAt_const_mul 1 hz2))
      (hasGradientAt_const_mul 1 hz3)
    refine hasGradientAt_congr_grad hsum ?_
    simp only [one_smul, g_updated, rest, smul_add, add_assoc]
  refine ⟨Y, x, z_prev, p, z, g_updated, g_frozen, xyPlane_nonempty, isClosed_xyPlane,
    convex_xyPlane, hx, fun _ ↦ rfl, hupd,
    hasGradientAt_arapLinearizedObjective_z 1 1 1 G p x 0 0 rloc0 z 0, fun heq ↦ ?_⟩
  have hdiff : g_frozen - g_updated = (2 : ℝ) • (z 0 - p 0 - e₂) := by
    simp only [g_frozen, g_updated, rest, one_smul, smul_add, smul_sub]
    abel
  rw [heq, sub_self] at hdiff
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hdiff
  simp [hp0, z, e₂] at hcoord

end ArapGradients

/-! ### 4. Block index equivalence and named ARAP matrix blocks -/

section ArapMatrixBlocks

/-- Sum index type for `(r, t, rloc_0, ..., rloc_{N-1}, z_0, ..., z_{N-1})`. -/
abbrev ArapIdx (N : ℕ) : Type := Fin 3 ⊕ Fin 3 ⊕ (Fin N × Fin 3) ⊕ (Fin N × Fin 3)

/-- Equivalence between `ArapIdx N` and `Fin (6 + 6 * N)`. -/
def arapIdxEquiv (N : ℕ) : ArapIdx N ≃ Fin (6 + 6 * N) where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr (Sum.inl a) => ⟨3 + a.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl (i, a))) => ⟨6 + (a.1 + 3 * i.1), by omega⟩
    | Sum.inr (Sum.inr (Sum.inr (i, a))) => ⟨6 + N * 3 + (a.1 + 3 * i.1), by omega⟩
  invFun k :=
    if h1 : k.1 < 3 then Sum.inl ⟨k.1, h1⟩
    else if h2 : k.1 < 6 then Sum.inr (Sum.inl ⟨k.1 - 3, by omega⟩)
    else if h3 : k.1 < 6 + N * 3 then
      Sum.inr (Sum.inr (Sum.inl (⟨(k.1 - 6) / 3, by omega⟩, ⟨(k.1 - 6) % 3, by omega⟩)))
    else Sum.inr (Sum.inr (Sum.inr
      (⟨(k.1 - (6 + N * 3)) / 3, by omega⟩, ⟨(k.1 - (6 + N * 3)) % 3, by omega⟩)))
  left_inv q := by
    rcases q with a | a | ⟨i, a⟩ | ⟨i, a⟩ <;> dsimp only <;> split_ifs <;>
      first
        | omega
        | (simp; done)
        | (simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]; omega)
  right_inv k := by
    dsimp only; split_ifs <;> apply Fin.ext <;> dsimp <;> omega

/-- Right-inverse cancellation for `arapIdxEquiv N`. -/
theorem arapIdxEquiv_symm_apply (N : ℕ) (k : Fin (6 + 6 * N)) :
    arapIdxEquiv N ((arapIdxEquiv N).symm k) = k := (arapIdxEquiv N).apply_symm_apply k
/-- Left-inverse cancellation for `arapIdxEquiv N`. -/
theorem symm_arapIdxEquiv_apply (N : ℕ) (idx : ArapIdx N) :
    (arapIdxEquiv N).symm (arapIdxEquiv N idx) = idx := (arapIdxEquiv N).symm_apply_apply idx
/-- Natural-number index of the global rotation block under `arapIdxEquiv N`. -/
@[simp] theorem arapIdxEquiv_inl_val (N : ℕ) (a : Fin 3) :
    (arapIdxEquiv N (Sum.inl a) : ℕ) = a := by rfl
/-- Natural-number index of the global translation block under `arapIdxEquiv N`. -/
@[simp] theorem arapIdxEquiv_inr_inl_val (N : ℕ) (a : Fin 3) :
    (arapIdxEquiv N (Sum.inr (Sum.inl a)) : ℕ) = 3 + a := by rfl
/-- Natural-number index of the local rotation block under `arapIdxEquiv N`. -/
@[simp] theorem arapIdxEquiv_inr_inr_inl_val (N : ℕ) (i : Fin N) (a : Fin 3) :
    (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inl (i, a)))) : ℕ) = 6 + (a + 3 * i) := by rfl
/-- Natural-number index of the deformed vertex block under `arapIdxEquiv N`. -/
@[simp] theorem arapIdxEquiv_inr_inr_inr_val (N : ℕ) (i : Fin N) (a : Fin 3) :
    (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (i, a)))) : ℕ) =
      6 + N * 3 + (a + 3 * i) := by rfl

/-- Diagonal global-rotation block `A_{r r} = - ∑ i, X_i^2`. -/
def arapArr {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  - ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)
/-- Definitional expansion of `arapArr`. -/
theorem arapArr_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapArr x = - ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i) := by rfl
/-- Entry `(a, b)` of `arapArr x`. -/
@[simp, grind =] theorem arapArr_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3) : arapArr x a b = (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)) a b := by
  rfl

/-- Upper-middle global-rotation/translation block `A_{t r} = ∑ i, X_i`. -/
def arapAtr {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin N, hatMatrix (x i)
/-- Definitional expansion of `arapAtr`. -/
theorem arapAtr_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapAtr x = ∑ i : Fin N, hatMatrix (x i) := by rfl
/-- Entry `(a, b)` of `arapAtr x`. -/
@[simp, grind =] theorem arapAtr_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3) : arapAtr x a b = (∑ i : Fin N, hatMatrix (x i)) a b := by rfl

/-- Upper-right global-rotation/vertex block `A_{z_i r} = - X_i`. -/
def arapAzr {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    Matrix (Fin 3) (Fin 3) ℝ := - hatMatrix (x i)
/-- Definitional expansion of `arapAzr`. -/
theorem arapAzr_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    arapAzr x i = - hatMatrix (x i) := by rfl
/-- Entry `(a, b)` of `arapAzr x i`. -/
@[simp, grind =] theorem arapAzr_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (a b : Fin 3) : arapAzr x i a b = (- hatMatrix (x i)) a b := by rfl

/-- Middle-left translation/global-rotation block `A_{r t} = - ∑ i, X_i`. -/
def arapArt {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  - ∑ i : Fin N, hatMatrix (x i)
/-- Definitional expansion of `arapArt`. -/
theorem arapArt_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapArt x = - ∑ i : Fin N, hatMatrix (x i) := by rfl
/-- Entry `(a, b)` of `arapArt x`. -/
@[simp, grind =] theorem arapArt_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3) : arapArt x a b = (- ∑ i : Fin N, hatMatrix (x i)) a b := by rfl

/-- Diagonal global-translation block `A_{t t} = N * I`. -/
def arapAtt (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := (N : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Definitional expansion of `arapAtt`. -/
theorem arapAtt_def (N : ℕ) : arapAtt N = (N : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entry `(a, b)` of `arapAtt N`. -/
@[simp, grind =] theorem arapAtt_apply (N : ℕ) (a b : Fin 3) :
    arapAtt N a b = ((N : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b := by rfl

/-- Middle-right translation/vertex block `A_{z_i t} = - I`. -/
def arapAzt : Matrix (Fin 3) (Fin 3) ℝ := - (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Definitional expansion of `arapAzt`. -/
theorem arapAzt_def : arapAzt = - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entry `(a, b)` of `arapAzt`. -/
@[simp, grind =] theorem arapAzt_apply (a b : Fin 3) :
    arapAzt a b = (- (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b := by rfl

/-- Literal paper diagonal local-rotation block `- ∑ k, L_{j k} • (X_j - X_k)^2`. -/
def arapArlocPaper {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) : Matrix (Fin 3) (Fin 3) ℝ :=
  - ∑ k : Fin N, G.lapMatrix ℝ j k •
    ((hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k)))
/-- Definitional expansion of `arapArlocPaper`. -/
theorem arapArlocPaper_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    arapArlocPaper G x j = - ∑ k : Fin N, G.lapMatrix ℝ j k •
      ((hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k))) := by rfl
/-- Entry `(a, b)` of `arapArlocPaper G x j`. -/
@[simp, grind =] theorem arapArlocPaper_apply {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (a b : Fin 3) :
    arapArlocPaper G x j a b = (- ∑ k : Fin N, G.lapMatrix ℝ j k •
      ((hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k)))) a b := by rfl

/-- Repaired diagonal local-rotation block `+ ∑ k, L_{j k} • (X_j - X_k)^2`. -/
def arapArlocRepaired {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ k : Fin N, G.lapMatrix ℝ j k •
    ((hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k)))
/-- Definitional expansion of `arapArlocRepaired`. -/
theorem arapArlocRepaired_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    arapArlocRepaired G x j = ∑ k : Fin N, G.lapMatrix ℝ j k •
      ((hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k))) := by rfl
/-- Entry `(a, b)` of `arapArlocRepaired G x j`. -/
@[simp, grind =] theorem arapArlocRepaired_apply {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (a b : Fin 3) :
    arapArlocRepaired G x j a b = (∑ k : Fin N, G.lapMatrix ℝ j k •
      ((hatMatrix (x j) - hatMatrix (x k)) * (hatMatrix (x j) - hatMatrix (x k)))) a b := by rfl

/-- Sign relation between the literal paper and repaired local-rotation diagonal blocks. -/
theorem arapArlocPaper_eq_neg_arapArlocRepaired {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    arapArlocPaper G x j = - arapArlocRepaired G x j := by rfl

/-- Local-rotation/vertex coupling block `A_{z_i r_j}` in row `r_j` and column `z_i`. -/
def arapAzrloc {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j i : Fin N) : Matrix (Fin 3) (Fin 3) ℝ :=
  (if j = i then ∑ k : Fin N, G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k)) else 0) -
    G.lapMatrix ℝ j i • (hatMatrix (x j) - hatMatrix (x i))
/-- Definitional expansion of `arapAzrloc`. -/
theorem arapAzrloc_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j i : Fin N) :
    arapAzrloc G x j i =
      (if j = i then ∑ k : Fin N, G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k))
        else 0) - G.lapMatrix ℝ j i • (hatMatrix (x j) - hatMatrix (x i)) := by rfl
/-- Entry `(a, b)` of `arapAzrloc G x j i`. -/
@[simp, grind =] theorem arapAzrloc_apply {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j i : Fin N) (a b : Fin 3) :
    arapAzrloc G x j i a b =
      ((if j = i then ∑ k : Fin N, G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k))
        else 0) - G.lapMatrix ℝ j i • (hatMatrix (x j) - hatMatrix (x i))) a b := by rfl

/-- Vertex/global-rotation coupling block `A_{r z_j} = w₂ • X_j`. -/
def arapArz {N : ℕ} (w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) : Matrix (Fin 3) (Fin 3) ℝ := w₂ • hatMatrix (x j)
/-- Definitional expansion of `arapArz`. -/
theorem arapArz_def {N : ℕ} (w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    arapArz w₂ x j = w₂ • hatMatrix (x j) := by rfl
/-- Entry `(a, b)` of `arapArz w₂ x j`. -/
@[simp, grind =] theorem arapArz_apply {N : ℕ} (w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (a b : Fin 3) : arapArz w₂ x j a b = (w₂ • hatMatrix (x j)) a b := by rfl

/-- Vertex/translation coupling block `A_{t z_j} = -w₂ • I`. -/
def arapAtz (w₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -w₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Definitional expansion of `arapAtz`. -/
theorem arapAtz_def (w₂ : ℝ) : arapAtz w₂ = -w₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entry `(a, b)` of `arapAtz w₂`. -/
@[simp, grind =] theorem arapAtz_apply (w₂ : ℝ) (a b : Fin 3) :
    arapAtz w₂ a b = (-w₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b := by rfl

/-- Vertex/local-rotation coupling block `A_{r_i z_j}` in row `z_j` and column `r_i`. -/
def arapArlocz {N : ℕ} (w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j i : Fin N) : Matrix (Fin 3) (Fin 3) ℝ :=
  -w₃ • ((if j = i then ∑ k : Fin N, G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k))
      else 0) + G.lapMatrix ℝ j i • (hatMatrix (x j) - hatMatrix (x i)))
/-- Definitional expansion of `arapArlocz`. -/
theorem arapArlocz_def {N : ℕ} (w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j i : Fin N) :
    arapArlocz w₃ G x j i =
      -w₃ • ((if j = i then ∑ k : Fin N, G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k))
          else 0) + G.lapMatrix ℝ j i • (hatMatrix (x j) - hatMatrix (x i))) := by rfl
/-- Entry `(a, b)` of `arapArlocz w₃ G x j i`. -/
@[simp, grind =] theorem arapArlocz_apply {N : ℕ} (w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j i : Fin N) (a b : Fin 3) :
    arapArlocz w₃ G x j i a b =
      (-w₃ • ((if j = i then ∑ k : Fin N, G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k))
          else 0) + G.lapMatrix ℝ j i • (hatMatrix (x j) - hatMatrix (x i)))) a b := by rfl

/-- Vertex/vertex block `A_{z_i z_j} = ((w₁ + w₂) δ_{j i} + 2 w₃ L_{j i}) I`. -/
def arapAzz {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (j i : Fin N) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((if j = i then w₁ + w₂ else 0) + 2 * w₃ * G.lapMatrix ℝ j i) •
    (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Definitional expansion of `arapAzz`. -/
theorem arapAzz_def {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (j i : Fin N) :
    arapAzz w₁ w₂ w₃ G j i =
      ((if j = i then w₁ + w₂ else 0) + 2 * w₃ * G.lapMatrix ℝ j i) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entry `(a, b)` of `arapAzz w₁ w₂ w₃ G j i`. -/
@[simp, grind =] theorem arapAzz_apply {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (j i : Fin N) (a b : Fin 3) :
    arapAzz w₁ w₂ w₃ G j i a b =
      (((if j = i then w₁ + w₂ else 0) + 2 * w₃ * G.lapMatrix ℝ j i) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b := by rfl

end ArapMatrixBlocks

end Papers.arxiv_2401_02449
