module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessalam Ed-dib, Zhanibek Datbayev, Amine
   Mohamed Aboussalah, "GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning",
   arXiv:2412.09250 (v1), https://arxiv.org/abs/2412.09250v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09250.AdaptiveRanks
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Geometric Rank and Parameter Bounds on Concrete GeLoRA Transformer Blocks

This module connects the differential-geometric Jacobian rank and parameter bounds of Section 3.2
(Theorem 3.2 and Corollary 3.2.1 in `Papers.arxiv_2412_09250.TransformerRankBound`) directly to
the concrete `NeuralNetwork.MultiHeadAttention`, `NeuralNetwork.TransformerEncoderLayer`, and GeLoRA
low-rank adapted modules of Section 3.3 and Appendix A.2
(`Papers.arxiv_2412_09250.AdaptiveRanks`) for *GeLoRA: Geometric Adaptive Ranks For Efficient
LoRA Fine-tuning* by Abdessalam Ed-dib, Zhanibek Datbayev, and Amine Mohamed Aboussalah
(`arXiv:2412.09250v1`).

Token sequence representations `Fin m → Fin d → ℝ` are identified with
`EuclideanSpace ℝ (Fin (m * d))` via a canonical continuous linear equivalence `seqEuclideanEquiv`,
and the GeLoRA low-rank factor matrices `(B_Q, A_Q, B_K, A_K, B_V, A_V, B_O, A_O)` of rank
`geloraLayerRank d_curr d_next` are packed bijectively into a Euclidean parameter vector space of
dimension `geloraAttentionParamDim`. We prove joint $C^\infty$ smoothness (`ContDiff ℝ ∞`) of the
resulting Euclidean block maps `geloraAttentionBlockMap` and `geloraEncoderBlockMap` in `(x, θ)`,
instantiate Theorem 3.2 and Corollary 3.2.1 on both concrete block maps, and construct explicit
non-degenerate embedded-submanifold witnesses verifying joint hypothesis satisfiability and exact
sharpness on both `geloraAdaptedMultiHeadAttention` and `NeuralNetwork.TransformerEncoderLayer`.

## Main declarations

* `Papers.arxiv_2412_09250.seqEuclideanEquiv`: canonical `ContinuousLinearEquiv` between
  `Fin m → Fin d → ℝ` and `EuclideanSpace ℝ (Fin (m * d))`.
* `Papers.arxiv_2412_09250.geloraAttentionParamDim`,
  `Papers.arxiv_2412_09250.geloraAttentionParamIndexEquiv`,
  `Papers.arxiv_2412_09250.geloraPackAttentionParams`: Euclidean GeLoRA parameter dimension,
  coordinate index equivalence, and factor-packing map.
* `Papers.arxiv_2412_09250.geloraAttentionBlockMap`,
  `Papers.arxiv_2412_09250.geloraAttentionBlockMap_pack`,
  `Papers.arxiv_2412_09250.contDiff_geloraAttentionBlockMap`: Euclidean GeLoRA multi-head
  self-attention block map, exact evaluation on packed factors, and joint $C^\infty$ smoothness.
* `Papers.arxiv_2412_09250.geloraEncoderBlockMap`,
  `Papers.arxiv_2412_09250.geloraEncoderBlockMap_pack`,
  `Papers.arxiv_2412_09250.contDiff_geloraEncoderBlockMap`: Euclidean GeLoRA
  `TransformerEncoderLayer` block map, exact evaluation on packed factors, and joint $C^\infty$
  smoothness.
* `Papers.arxiv_2412_09250.rank_bound_geloraAttentionBlock_submanifold`,
  `Papers.arxiv_2412_09250.param_bound_geloraAttentionBlock_submanifold`,
  `Papers.arxiv_2412_09250.rank_bound_geloraEncoderBlock_submanifold`,
  `Papers.arxiv_2412_09250.param_bound_geloraEncoderBlock_submanifold`: instantiations of
  Theorem 3.2 (`transformerBlockRank`) and Corollary 3.2.1 (`geloraMinRank`, `geloraLayerRank`,
  `geloraLayerRankOffset`) on concrete GeLoRA attention and encoder blocks.
* `Papers.arxiv_2412_09250.exists_sharp_geloraAttentionBlock_bounds`,
  `Papers.arxiv_2412_09250.exists_nondegenerate_geloraEncoderBlock_bounds`: non-degenerate
  embedded-submanifold witnesses verifying joint hypothesis satisfiability and exact sharpness on
  concrete `MultiHeadAttention` and `TransformerEncoderLayer` blocks.

## Source correspondence

* Formalized version: `arXiv:2412.09250v1` (`template.tex`).
* Section 3.2 (`Project/Approach/theoretical_formulation.tex`, lines 137–156) and Section 3.3
  (`Project/Approach/methodology.tex`, lines 1–14; `Figures/gelora.tex`, line 68):
  `seqEuclideanEquiv`, `geloraAttentionParamDim`, `geloraAttentionBlockMap`,
  `geloraEncoderBlockMap`, `rank_bound_geloraAttentionBlock_submanifold`,
  `param_bound_geloraAttentionBlock_submanifold`, `rank_bound_geloraEncoderBlock_submanifold`,
  `param_bound_geloraEncoderBlock_submanifold`, `exists_sharp_geloraAttentionBlock_bounds`,
  `exists_nondegenerate_geloraEncoderBlock_bounds`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Manifold Topology
open Function Matrix Set

namespace Papers.arxiv_2412_09250

section SequenceEuclidean

/-- Canonical continuous linear equivalence identifying token sequences `Fin m → Fin d → ℝ` with
`EuclideanSpace ℝ (Fin (m * d))` via `finProdFinEquiv`. -/
noncomputable def seqEuclideanEquiv (m d : ℕ) :
    (Fin m → Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * d)) :=
  ({ toLinearEquiv :=
       { toFun := fun X u ↦ X (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
         invFun := fun v i a ↦ v (finProdFinEquiv (i, a))
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         left_inv := fun X ↦ by
           ext i a
           dsimp only
           rw [Equiv.symm_apply_apply]
         right_inv := fun v ↦ by
           ext u
           dsimp only
           rw [Prod.mk.eta, Equiv.apply_symm_apply] }
     continuous_toFun := continuous_pi fun u ↦
       (continuous_apply (finProdFinEquiv.symm u).2).comp
         (continuous_apply (finProdFinEquiv.symm u).1)
     continuous_invFun := continuous_pi fun i ↦
       continuous_pi fun a ↦ continuous_apply (finProdFinEquiv (i, a)) } :
    (Fin m → Fin d → ℝ) ≃L[ℝ] (Fin (m * d) → ℝ)).trans
    (EuclideanSpace.equiv (Fin (m * d)) ℝ).symm

/-- Coordinate evaluation of `seqEuclideanEquiv m d X` at `finProdFinEquiv (i, a)` equals
`X i a`. -/
@[simp]
theorem seqEuclideanEquiv_apply (m d : ℕ) (X : Fin m → Fin d → ℝ) (i : Fin m) (a : Fin d) :
    seqEuclideanEquiv m d X (finProdFinEquiv (i, a)) = X i a := by
  change X (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2 = X i a
  rw [Equiv.symm_apply_apply]

/-- Coordinate evaluation of `(seqEuclideanEquiv m d).symm x` at token `i` and feature `a` equals
`x (finProdFinEquiv (i, a))`. -/
@[simp]
theorem seqEuclideanEquiv_symm_apply (m d : ℕ)
    (x : EuclideanSpace ℝ (Fin (m * d))) (i : Fin m) (a : Fin d) :
    (seqEuclideanEquiv m d).symm x i a = x (finProdFinEquiv (i, a)) := by
  rfl

end SequenceEuclidean

section GeLoRAParameterSpace

/-- Total scalar parameter count across the eight GeLoRA low-rank factor families
`(B_Q, A_Q, B_K, A_K, B_V, A_V, B_O, A_O)` of rank `r` for an `H`-head attention module with model
width `d`, query/key width `k`, and value width `d_v`. -/
def geloraAttentionParamDim (H d k d_v r : ℕ) : ℕ :=
  ((H * (k * r) + H * (r * d)) + (H * (k * r) + H * (r * d))) +
  ((H * (d_v * r) + H * (r * d)) + (d * r + r * (H * d_v)))

/-- Definitional expansion of `geloraAttentionParamDim`. -/
lemma geloraAttentionParamDim_def (H d k d_v r : ℕ) :
    geloraAttentionParamDim H d k d_v r =
      ((H * (k * r) + H * (r * d)) + (H * (k * r) + H * (r * d))) +
      ((H * (d_v * r) + H * (r * d)) + (d * r + r * (H * d_v))) := by
  rfl

/-- Canonical index equivalence between the disjoint union of matrix entry indices of
`(B_Q, A_Q, B_K, A_K, B_V, A_V, B_O, A_O)` and `Fin (geloraAttentionParamDim H d k d_v r)`. -/
def geloraAttentionParamIndexEquiv (H d k d_v r : ℕ) :
    (((Fin H × (Fin k × Fin r)) ⊕ (Fin H × (Fin r × Fin d))) ⊕
      ((Fin H × (Fin k × Fin r)) ⊕ (Fin H × (Fin r × Fin d)))) ⊕
    (((Fin H × (Fin d_v × Fin r)) ⊕ (Fin H × (Fin r × Fin d))) ⊕
      ((Fin d × Fin r) ⊕ (Fin r × Fin (H * d_v)))) ≃
      Fin (geloraAttentionParamDim H d k d_v r) :=
  let eHead (a b : ℕ) : (Fin H × (Fin a × Fin b)) ≃ Fin (H * (a * b)) :=
    (Equiv.prodCongr (Equiv.refl (Fin H)) finProdFinEquiv).trans finProdFinEquiv
  (Equiv.sumCongr
    ((Equiv.sumCongr
      ((Equiv.sumCongr (eHead k r) (eHead r d)).trans finSumFinEquiv)
      ((Equiv.sumCongr (eHead k r) (eHead r d)).trans finSumFinEquiv)
    ).trans finSumFinEquiv)
    ((Equiv.sumCongr
      ((Equiv.sumCongr (eHead d_v r) (eHead r d)).trans finSumFinEquiv)
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    ).trans finSumFinEquiv)
  ).trans finSumFinEquiv

/-- Pack GeLoRA attention factor matrices `(B_Q, A_Q, B_K, A_K, B_V, A_V, B_O, A_O)` into a single
Euclidean parameter vector in `EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v r))`. -/
noncomputable def geloraPackAttentionParams {H d k d_v r : ℕ}
    (B_Q : Fin H → Matrix (Fin k) (Fin r) ℝ)
    (A_Q : Fin H → Matrix (Fin r) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin r) ℝ)
    (A_K : Fin H → Matrix (Fin r) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin r) ℝ)
    (A_V : Fin H → Matrix (Fin r) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin r) ℝ)
    (A_O : Matrix (Fin r) (Fin (H * d_v)) ℝ) :
    EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v r)) :=
  (EuclideanSpace.equiv (Fin (geloraAttentionParamDim H d k d_v r)) ℝ).symm fun idx ↦
    match (geloraAttentionParamIndexEquiv H d k d_v r).symm idx with
    | Sum.inl (Sum.inl (Sum.inl (h, (a, j)))) => B_Q h a j
    | Sum.inl (Sum.inl (Sum.inr (h, (j, b)))) => A_Q h j b
    | Sum.inl (Sum.inr (Sum.inl (h, (a, j)))) => B_K h a j
    | Sum.inl (Sum.inr (Sum.inr (h, (j, b)))) => A_K h j b
    | Sum.inr (Sum.inl (Sum.inl (h, (a, j)))) => B_V h a j
    | Sum.inr (Sum.inl (Sum.inr (h, (j, b)))) => A_V h j b
    | Sum.inr (Sum.inr (Sum.inl (a, j))) => B_O a j
    | Sum.inr (Sum.inr (Sum.inr (j, u))) => A_O j u

/-- Packing all-zero factor matrices yields the zero Euclidean parameter vector. -/
@[simp]
theorem geloraPackAttentionParams_zero (H d k d_v r : ℕ) :
    geloraPackAttentionParams
      (0 : Fin H → Matrix (Fin k) (Fin r) ℝ)
      (0 : Fin H → Matrix (Fin r) (Fin d) ℝ)
      (0 : Fin H → Matrix (Fin k) (Fin r) ℝ)
      (0 : Fin H → Matrix (Fin r) (Fin d) ℝ)
      (0 : Fin H → Matrix (Fin d_v) (Fin r) ℝ)
      (0 : Fin H → Matrix (Fin r) (Fin d) ℝ)
      (0 : Matrix (Fin d) (Fin r) ℝ)
      (0 : Matrix (Fin r) (Fin (H * d_v)) ℝ) = 0 := by
  ext idx
  change (match (geloraAttentionParamIndexEquiv H d k d_v r).symm idx with
    | Sum.inl (Sum.inl (Sum.inl (h, (a, j)))) => (0 : ℝ)
    | Sum.inl (Sum.inl (Sum.inr (h, (j, b)))) => 0
    | Sum.inl (Sum.inr (Sum.inl (h, (a, j)))) => 0
    | Sum.inl (Sum.inr (Sum.inr (h, (j, b)))) => 0
    | Sum.inr (Sum.inl (Sum.inl (h, (a, j)))) => 0
    | Sum.inr (Sum.inl (Sum.inr (h, (j, b)))) => 0
    | Sum.inr (Sum.inr (Sum.inl (a, j))) => 0
    | Sum.inr (Sum.inr (Sum.inr (j, u))) => 0) = 0
  rcases (geloraAttentionParamIndexEquiv H d k d_v r).symm idx with
    ((⟨h, a, j⟩ | ⟨h, j, b⟩) | (⟨h, a, j⟩ | ⟨h, j, b⟩)) |
    ((⟨h, a, j⟩ | ⟨h, j, b⟩) | (⟨a, j⟩ | ⟨j, u⟩)) <;> rfl

/-- Euclidean block map of a GeLoRA-adapted `NeuralNetwork.MultiHeadAttention` module transported
via `seqEuclideanEquiv m d` on hidden states and `geloraAttentionParamIndexEquiv` on GeLoRA
low-rank factors of rank `geloraLayerRank d_curr d_next`. -/
noncomputable def geloraAttentionBlockMap {H d k d_v m : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ)
    (z : EuclideanSpace ℝ (Fin (m * d)) ×
      EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v
        (geloraLayerRank d_curr d_next)))) :
    EuclideanSpace ℝ (Fin (m * d)) :=
  let r := geloraLayerRank d_curr d_next
  let e := geloraAttentionParamIndexEquiv H d k d_v r
  let B_Q : Fin H → Matrix (Fin k) (Fin r) ℝ :=
    fun h ↦ Matrix.of fun a j ↦ z.2 (e (Sum.inl (Sum.inl (Sum.inl (h, (a, j))))))
  let A_Q : Fin H → Matrix (Fin r) (Fin d) ℝ :=
    fun h ↦ Matrix.of fun j b ↦ z.2 (e (Sum.inl (Sum.inl (Sum.inr (h, (j, b))))))
  let B_K : Fin H → Matrix (Fin k) (Fin r) ℝ :=
    fun h ↦ Matrix.of fun a j ↦ z.2 (e (Sum.inl (Sum.inr (Sum.inl (h, (a, j))))))
  let A_K : Fin H → Matrix (Fin r) (Fin d) ℝ :=
    fun h ↦ Matrix.of fun j b ↦ z.2 (e (Sum.inl (Sum.inr (Sum.inr (h, (j, b))))))
  let B_V : Fin H → Matrix (Fin d_v) (Fin r) ℝ :=
    fun h ↦ Matrix.of fun a j ↦ z.2 (e (Sum.inr (Sum.inl (Sum.inl (h, (a, j))))))
  let A_V : Fin H → Matrix (Fin r) (Fin d) ℝ :=
    fun h ↦ Matrix.of fun j b ↦ z.2 (e (Sum.inr (Sum.inl (Sum.inr (h, (j, b))))))
  let B_O : Matrix (Fin d) (Fin r) ℝ :=
    Matrix.of fun a j ↦ z.2 (e (Sum.inr (Sum.inr (Sum.inl (a, j)))))
  let A_O : Matrix (Fin r) (Fin (H * d_v)) ℝ :=
    Matrix.of fun j u ↦ z.2 (e (Sum.inr (Sum.inr (Sum.inr (j, u)))))
  seqEuclideanEquiv m d
    ((geloraAdaptedMultiHeadAttention M c d_curr d_next
      B_Q A_Q B_K A_K B_V A_V B_O A_O).eval
      (NeuralNetwork.fullMask m m)
      ((seqEuclideanEquiv m d).symm z.1)
      ((seqEuclideanEquiv m d).symm z.1))

/-- Evaluating `geloraAttentionBlockMap` on `seqEuclideanEquiv m d X` and
`geloraPackAttentionParams` coincides with evaluating `geloraAdaptedMultiHeadAttention` on `X`. -/
theorem geloraAttentionBlockMap_pack {H d k d_v m : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ)
    (X : Fin m → Fin d → ℝ) :
    geloraAttentionBlockMap M c d_curr d_next
      (seqEuclideanEquiv m d X,
        geloraPackAttentionParams B_Q A_Q B_K A_K B_V A_V B_O A_O) =
      seqEuclideanEquiv m d
        ((geloraAdaptedMultiHeadAttention M c d_curr d_next
          B_Q A_Q B_K A_K B_V A_V B_O A_O).eval
          (NeuralNetwork.fullMask m m) X X) := by
  dsimp only [geloraAttentionBlockMap]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  let e := geloraAttentionParamIndexEquiv H d k d_v (geloraLayerRank d_curr d_next)
  let θ := geloraPackAttentionParams B_Q A_Q B_K A_K B_V A_V B_O A_O
  have hBQ : (fun h ↦ Matrix.of fun a j ↦ θ (e (Sum.inl (Sum.inl (Sum.inl (h, (a, j))))))) =
      B_Q := by ext h a j; simp [θ, e, geloraPackAttentionParams]
  have hAQ : (fun h ↦ Matrix.of fun j b ↦ θ (e (Sum.inl (Sum.inl (Sum.inr (h, (j, b))))))) =
      A_Q := by ext h j b; simp [θ, e, geloraPackAttentionParams]
  have hBK : (fun h ↦ Matrix.of fun a j ↦ θ (e (Sum.inl (Sum.inr (Sum.inl (h, (a, j))))))) =
      B_K := by ext h a j; simp [θ, e, geloraPackAttentionParams]
  have hAK : (fun h ↦ Matrix.of fun j b ↦ θ (e (Sum.inl (Sum.inr (Sum.inr (h, (j, b))))))) =
      A_K := by ext h j b; simp [θ, e, geloraPackAttentionParams]
  have hBV : (fun h ↦ Matrix.of fun a j ↦ θ (e (Sum.inr (Sum.inl (Sum.inl (h, (a, j))))))) =
      B_V := by ext h a j; simp [θ, e, geloraPackAttentionParams]
  have hAV : (fun h ↦ Matrix.of fun j b ↦ θ (e (Sum.inr (Sum.inl (Sum.inr (h, (j, b))))))) =
      A_V := by ext h j b; simp [θ, e, geloraPackAttentionParams]
  have hBO : (Matrix.of fun a j ↦ θ (e (Sum.inr (Sum.inr (Sum.inl (a, j)))))) =
      B_O := by ext a j; simp [θ, e, geloraPackAttentionParams]
  have hAO : (Matrix.of fun j u ↦ θ (e (Sum.inr (Sum.inr (Sum.inr (j, u)))))) =
      A_O := by ext j u; simp [θ, e, geloraPackAttentionParams]
  rw [hBQ, hAQ, hBK, hAK, hBV, hAV, hBO, hAO]

/-- At parameter vector `0`, `geloraAttentionBlockMap` evaluates the frozen pretrained
`NeuralNetwork.MultiHeadAttention` module `M` transported via `seqEuclideanEquiv m d`. -/
@[simp]
theorem geloraAttentionBlockMap_zero_param {H d k d_v m : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ)
    (x : EuclideanSpace ℝ (Fin (m * d))) :
    geloraAttentionBlockMap M c d_curr d_next (x, 0) =
      seqEuclideanEquiv m d
        (M.eval (NeuralNetwork.fullMask m m)
          ((seqEuclideanEquiv m d).symm x) ((seqEuclideanEquiv m d).symm x)) := by
  have hx : x = seqEuclideanEquiv m d ((seqEuclideanEquiv m d).symm x) :=
    (ContinuousLinearEquiv.apply_symm_apply _ x).symm
  conv_lhs => rw [hx, ← geloraPackAttentionParams_zero H d k d_v (geloraLayerRank d_curr d_next)]
  rw [geloraAttentionBlockMap_pack]
  have hM : geloraAdaptedMultiHeadAttention M c d_curr d_next 0 0 0 0 0 0 0 0 = M := by
    ext h <;> simp [geloraAdaptedMultiHeadAttention_def, loraAdaptedWeight_def, loraUpdate_def]
  rw [hM]

/-- Euclidean block map of a GeLoRA-adapted `NeuralNetwork.TransformerEncoderLayer` transported via
`seqEuclideanEquiv m d` on hidden states and `geloraAttentionParamIndexEquiv` on GeLoRA low-rank
factors of rank `geloraLayerRank d_curr d_next`. -/
noncomputable def geloraEncoderBlockMap {H d k d_v d_ff m : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    (act : ℝ → ℝ) (eps c : ℝ) (d_curr d_next : ℕ)
    (z : EuclideanSpace ℝ (Fin (m * d)) ×
      EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v
        (geloraLayerRank d_curr d_next)))) :
    EuclideanSpace ℝ (Fin (m * d)) :=
  let r := geloraLayerRank d_curr d_next
  let e := geloraAttentionParamIndexEquiv H d k d_v r
  let B_Q : Fin H → Matrix (Fin k) (Fin r) ℝ :=
    fun h ↦ Matrix.of fun a j ↦ z.2 (e (Sum.inl (Sum.inl (Sum.inl (h, (a, j))))))
  let A_Q : Fin H → Matrix (Fin r) (Fin d) ℝ :=
    fun h ↦ Matrix.of fun j b ↦ z.2 (e (Sum.inl (Sum.inl (Sum.inr (h, (j, b))))))
  let B_K : Fin H → Matrix (Fin k) (Fin r) ℝ :=
    fun h ↦ Matrix.of fun a j ↦ z.2 (e (Sum.inl (Sum.inr (Sum.inl (h, (a, j))))))
  let A_K : Fin H → Matrix (Fin r) (Fin d) ℝ :=
    fun h ↦ Matrix.of fun j b ↦ z.2 (e (Sum.inl (Sum.inr (Sum.inr (h, (j, b))))))
  let B_V : Fin H → Matrix (Fin d_v) (Fin r) ℝ :=
    fun h ↦ Matrix.of fun a j ↦ z.2 (e (Sum.inr (Sum.inl (Sum.inl (h, (a, j))))))
  let A_V : Fin H → Matrix (Fin r) (Fin d) ℝ :=
    fun h ↦ Matrix.of fun j b ↦ z.2 (e (Sum.inr (Sum.inl (Sum.inr (h, (j, b))))))
  let B_O : Matrix (Fin d) (Fin r) ℝ :=
    Matrix.of fun a j ↦ z.2 (e (Sum.inr (Sum.inr (Sum.inl (a, j)))))
  let A_O : Matrix (Fin r) (Fin (H * d_v)) ℝ :=
    Matrix.of fun j u ↦ z.2 (e (Sum.inr (Sum.inr (Sum.inr (j, u)))))
  seqEuclideanEquiv m d
    ((geloraAdaptedEncoderLayer L c d_curr d_next
      B_Q A_Q B_K A_K B_V A_V B_O A_O).eval act eps
      ((seqEuclideanEquiv m d).symm z.1))

/-- Evaluating `geloraEncoderBlockMap` on `seqEuclideanEquiv m d X` and
`geloraPackAttentionParams` coincides with evaluating `geloraAdaptedEncoderLayer` on `X`. -/
theorem geloraEncoderBlockMap_pack {H d k d_v d_ff m : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    (act : ℝ → ℝ) (eps c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ)
    (X : Fin m → Fin d → ℝ) :
    geloraEncoderBlockMap L act eps c d_curr d_next
      (seqEuclideanEquiv m d X,
        geloraPackAttentionParams B_Q A_Q B_K A_K B_V A_V B_O A_O) =
      seqEuclideanEquiv m d
        ((geloraAdaptedEncoderLayer L c d_curr d_next
          B_Q A_Q B_K A_K B_V A_V B_O A_O).eval act eps X) := by
  dsimp only [geloraEncoderBlockMap]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  let e := geloraAttentionParamIndexEquiv H d k d_v (geloraLayerRank d_curr d_next)
  let θ := geloraPackAttentionParams B_Q A_Q B_K A_K B_V A_V B_O A_O
  have hBQ : (fun h ↦ Matrix.of fun a j ↦ θ (e (Sum.inl (Sum.inl (Sum.inl (h, (a, j))))))) =
      B_Q := by ext h a j; simp [θ, e, geloraPackAttentionParams]
  have hAQ : (fun h ↦ Matrix.of fun j b ↦ θ (e (Sum.inl (Sum.inl (Sum.inr (h, (j, b))))))) =
      A_Q := by ext h j b; simp [θ, e, geloraPackAttentionParams]
  have hBK : (fun h ↦ Matrix.of fun a j ↦ θ (e (Sum.inl (Sum.inr (Sum.inl (h, (a, j))))))) =
      B_K := by ext h a j; simp [θ, e, geloraPackAttentionParams]
  have hAK : (fun h ↦ Matrix.of fun j b ↦ θ (e (Sum.inl (Sum.inr (Sum.inr (h, (j, b))))))) =
      A_K := by ext h j b; simp [θ, e, geloraPackAttentionParams]
  have hBV : (fun h ↦ Matrix.of fun a j ↦ θ (e (Sum.inr (Sum.inl (Sum.inl (h, (a, j))))))) =
      B_V := by ext h a j; simp [θ, e, geloraPackAttentionParams]
  have hAV : (fun h ↦ Matrix.of fun j b ↦ θ (e (Sum.inr (Sum.inl (Sum.inr (h, (j, b))))))) =
      A_V := by ext h j b; simp [θ, e, geloraPackAttentionParams]
  have hBO : (Matrix.of fun a j ↦ θ (e (Sum.inr (Sum.inr (Sum.inl (a, j)))))) =
      B_O := by ext a j; simp [θ, e, geloraPackAttentionParams]
  have hAO : (Matrix.of fun j u ↦ θ (e (Sum.inr (Sum.inr (Sum.inr (j, u)))))) =
      A_O := by ext j u; simp [θ, e, geloraPackAttentionParams]
  rw [hBQ, hAQ, hBK, hAK, hBV, hAV, hBO, hAO]

/-- At parameter vector `0`, `geloraEncoderBlockMap` evaluates the frozen pretrained
`NeuralNetwork.TransformerEncoderLayer` `L` transported via `seqEuclideanEquiv m d`. -/
@[simp]
theorem geloraEncoderBlockMap_zero_param {H d k d_v d_ff m : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    (act : ℝ → ℝ) (eps c : ℝ) (d_curr d_next : ℕ)
    (x : EuclideanSpace ℝ (Fin (m * d))) :
    geloraEncoderBlockMap L act eps c d_curr d_next (x, 0) =
      seqEuclideanEquiv m d (L.eval act eps ((seqEuclideanEquiv m d).symm x)) := by
  have hx : x = seqEuclideanEquiv m d ((seqEuclideanEquiv m d).symm x) :=
    (ContinuousLinearEquiv.apply_symm_apply _ x).symm
  conv_lhs => rw [hx, ← geloraPackAttentionParams_zero H d k d_v (geloraLayerRank d_curr d_next)]
  rw [geloraEncoderBlockMap_pack]
  have hL : geloraAdaptedEncoderLayer L c d_curr d_next 0 0 0 0 0 0 0 0 = L := by
    ext <;> simp [geloraAdaptedEncoderLayer_def, geloraAdaptedMultiHeadAttention_def,
      loraAdaptedWeight_def, loraUpdate_def]
  rw [hL]

private lemma contDiff_paramCoord {n p : ℕ} (idx : Fin p) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦ z.2 idx) :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) idx).comp
    (EuclideanSpace.equiv (Fin p) ℝ).toContinuousLinearMap).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin p)))).contDiff

private lemma contDiff_loraAdaptedAffine_eval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {in_d out_d r : ℕ}
    (W₀ : Matrix (Fin out_d) (Fin in_d) ℝ) (b₀ : Fin out_d → ℝ) (α : ℝ)
    {B : E → Matrix (Fin out_d) (Fin r) ℝ}
    {A : E → Matrix (Fin r) (Fin in_d) ℝ}
    {v : E → Fin in_d → ℝ}
    (hB : ∀ a j, ContDiff ℝ ∞ (fun z ↦ B z a j))
    (hA : ∀ j b, ContDiff ℝ ∞ (fun z ↦ A z j b))
    (hv : ∀ b, ContDiff ℝ ∞ (fun z ↦ v z b)) :
    ContDiff ℝ ∞ (fun z ↦
      (NeuralNetwork.AffineLayer.mk (loraAdaptedWeight W₀ (B z) (A z) α) b₀).eval (v z)) := by
  have hfn : (fun z ↦
      (NeuralNetwork.AffineLayer.mk (loraAdaptedWeight W₀ (B z) (A z) α) b₀).eval (v z)) =
      fun z a ↦
        (∑ b : Fin in_d,
          (W₀ a b + (α / (r : ℝ)) * ∑ j : Fin r, B z a j * A z j b) * v z b) + b₀ a := by
    ext z a
    simp [NeuralNetwork.AffineLayer.eval_apply, loraAdaptedWeight_def, loraUpdate_def,
      Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  rw [hfn]
  refine contDiff_pi.mpr fun a ↦ ?_
  refine (ContDiff.sum fun b _ ↦ ?_).add contDiff_const
  refine (contDiff_const.add (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))).mul (hv b)
  exact (hB a j).mul (hA j b)

private lemma contDiff_scaledDotProductAttention_of_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k d_v : ℕ} (hm : 0 < m)
    {Q K : E → Fin m → Fin k → ℝ}
    {V : E → Fin m → Fin d_v → ℝ}
    (hQ : ∀ j a, ContDiff ℝ ∞ (fun z ↦ Q z j a))
    (hK : ∀ j a, ContDiff ℝ ∞ (fun z ↦ K z j a))
    (hV : ∀ j b, ContDiff ℝ ∞ (fun z ↦ V z j b)) (i : Fin m) :
    ContDiff ℝ ∞ (fun z ↦
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask m m)
        (Q z) (K z) (V z) i) := by
  have hi : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hscore : ∀ j : Fin m,
      ContDiff ℝ ∞ (fun z ↦ NeuralNetwork.attentionScore k (Q z i) (K z j)) := fun j ↦ by
    change ContDiff ℝ ∞ (fun z ↦ (∑ a : Fin k, Q z i a * K z j a) / Real.sqrt (k : ℝ))
    exact (ContDiff.sum fun a _ ↦ (hQ i a).mul (hK j a)).div_const _
  have hfn : (fun z ↦
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask m m)
        (Q z) (K z) (V z) i) =
      fun z b ↦ ∑ j : Fin m,
        (Real.exp (NeuralNetwork.attentionScore k (Q z i) (K z j)) /
          ∑ l : Fin m, Real.exp (NeuralNetwork.attentionScore k (Q z i) (K z l))) *
          V z j b := by
    ext z b
    rw [NeuralNetwork.scaledDotProductAttention_apply, NeuralNetwork.fullMask_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [NeuralNetwork.attentionWeights_of_mem _ _ _ i (NeuralNetwork.mem_fullMask i j),
      NeuralNetwork.fullMask_def, Finset.softmax_apply]
  rw [hfn]
  refine contDiff_pi.mpr fun b ↦ ContDiff.sum fun j _ ↦ ?_
  refine (ContDiff.div (Real.contDiff_exp.comp (hscore j))
    (ContDiff.sum fun l _ ↦ Real.contDiff_exp.comp (hscore l)) ?_).mul (hV j b)
  intro z
  exact (Finset.sum_exp_pos hi _).ne'

private lemma contDiff_multiHeadEval_of_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H d k d_v m : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ) (hm : 0 < m)
    {B_Q : E → Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ}
    {A_Q : E → Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ}
    {B_K : E → Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ}
    {A_K : E → Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ}
    {B_V : E → Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ}
    {A_V : E → Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ}
    {B_O : E → Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ}
    {A_O : E → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ}
    {X : E → Fin m → Fin d → ℝ}
    (hBQ : ∀ h a j, ContDiff ℝ ∞ (fun z ↦ B_Q z h a j))
    (hAQ : ∀ h j b, ContDiff ℝ ∞ (fun z ↦ A_Q z h j b))
    (hBK : ∀ h a j, ContDiff ℝ ∞ (fun z ↦ B_K z h a j))
    (hAK : ∀ h j b, ContDiff ℝ ∞ (fun z ↦ A_K z h j b))
    (hBV : ∀ h a j, ContDiff ℝ ∞ (fun z ↦ B_V z h a j))
    (hAV : ∀ h j b, ContDiff ℝ ∞ (fun z ↦ A_V z h j b))
    (hBO : ∀ a j, ContDiff ℝ ∞ (fun z ↦ B_O z a j))
    (hAO : ∀ j u, ContDiff ℝ ∞ (fun z ↦ A_O z j u))
    (hX : ∀ i b, ContDiff ℝ ∞ (fun z ↦ X z i b)) :
    ContDiff ℝ ∞ (fun z ↦
      (geloraAdaptedMultiHeadAttention M c d_curr d_next
        (B_Q z) (A_Q z) (B_K z) (A_K z) (B_V z) (A_V z) (B_O z) (A_O z)).eval
        (NeuralNetwork.fullMask m m) (X z) (X z)) := by
  have hHead : ∀ (h : Fin H) (i : Fin m),
      ContDiff ℝ ∞ (fun z ↦
        (NeuralNetwork.AttentionHead.mk
          ⟨loraAdaptedWeight (M.heads h).wq.weight (B_Q z h) (A_Q z h)
            (geloraScaling c d_curr d_next), (M.heads h).wq.bias⟩
          ⟨loraAdaptedWeight (M.heads h).wk.weight (B_K z h) (A_K z h)
            (geloraScaling c d_curr d_next), (M.heads h).wk.bias⟩
          ⟨loraAdaptedWeight (M.heads h).wv.weight (B_V z h) (A_V z h)
            (geloraScaling c d_curr d_next), (M.heads h).wv.bias⟩).eval
          (NeuralNetwork.fullMask m m) (X z) (X z) i) := by
    intro h i
    exact contDiff_scaledDotProductAttention_of_smooth hm
      (fun j a ↦ (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) a).comp
        (contDiff_loraAdaptedAffine_eval _ _ _ (hBQ h) (hAQ h) (hX j)))
      (fun j a ↦ (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) a).comp
        (contDiff_loraAdaptedAffine_eval _ _ _ (hBK h) (hAK h) (hX j)))
      (fun j b ↦ (contDiff_apply ℝ (fun _ : Fin d_v ↦ ℝ) b).comp
        (contDiff_loraAdaptedAffine_eval _ _ _ (hBV h) (hAV h) (hX j))) i
  have hfn : (fun z ↦
      (geloraAdaptedMultiHeadAttention M c d_curr d_next
        (B_Q z) (A_Q z) (B_K z) (A_K z) (B_V z) (A_V z) (B_O z) (A_O z)).eval
        (NeuralNetwork.fullMask m m) (X z) (X z)) =
      fun z i ↦
        (NeuralNetwork.AffineLayer.mk
          (loraAdaptedWeight M.wo.weight (B_O z) (A_O z) (geloraScaling c d_curr d_next))
          M.wo.bias).eval
          (fun u : Fin (H * d_v) ↦
            (NeuralNetwork.AttentionHead.mk
              ⟨loraAdaptedWeight (M.heads (finProdFinEquiv.symm u).1).wq.weight
                (B_Q z (finProdFinEquiv.symm u).1) (A_Q z (finProdFinEquiv.symm u).1)
                (geloraScaling c d_curr d_next),
                (M.heads (finProdFinEquiv.symm u).1).wq.bias⟩
              ⟨loraAdaptedWeight (M.heads (finProdFinEquiv.symm u).1).wk.weight
                (B_K z (finProdFinEquiv.symm u).1) (A_K z (finProdFinEquiv.symm u).1)
                (geloraScaling c d_curr d_next),
                (M.heads (finProdFinEquiv.symm u).1).wk.bias⟩
              ⟨loraAdaptedWeight (M.heads (finProdFinEquiv.symm u).1).wv.weight
                (B_V z (finProdFinEquiv.symm u).1) (A_V z (finProdFinEquiv.symm u).1)
                (geloraScaling c d_curr d_next),
                (M.heads (finProdFinEquiv.symm u).1).wv.bias⟩).eval
              (NeuralNetwork.fullMask m m) (X z) (X z) i (finProdFinEquiv.symm u).2) := by
    ext z i a
    rw [geloraAdaptedMultiHeadAttention_def]
    rfl
  rw [hfn]
  refine contDiff_pi.mpr fun i ↦ ?_
  refine contDiff_loraAdaptedAffine_eval M.wo.weight M.wo.bias (geloraScaling c d_curr d_next)
    hBO hAO fun u ↦ ?_
  exact (contDiff_apply ℝ (fun _ : Fin d_v ↦ ℝ) (finProdFinEquiv.symm u).2).comp
    (hHead (finProdFinEquiv.symm u).1 i)

private lemma contDiff_geloraAdaptedAttnSeq {H d k d_v m : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ) (hm : 0 < m) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m * d)) ×
        EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v
          (geloraLayerRank d_curr d_next))) ↦
      (geloraAdaptedMultiHeadAttention M c d_curr d_next
        (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inl (Sum.inl (h, (a, j)))))))
        (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inl (Sum.inr (h, (j, b)))))))
        (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inr (Sum.inl (h, (a, j)))))))
        (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inr (Sum.inr (h, (j, b)))))))
        (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inl (Sum.inl (h, (a, j)))))))
        (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inl (Sum.inr (h, (j, b)))))))
        (Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inr (Sum.inl (a, j))))))
        (Matrix.of fun j u ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
          (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inr (Sum.inr (j, u))))))).eval
        (NeuralNetwork.fullMask m m)
        ((seqEuclideanEquiv m d).symm z.1)
        ((seqEuclideanEquiv m d).symm z.1)) := by
  have hX : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m * d)) ×
      EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v
        (geloraLayerRank d_curr d_next))) ↦
      (seqEuclideanEquiv m d).symm z.1) :=
    (seqEuclideanEquiv m d).symm.contDiff.comp contDiff_fst
  exact contDiff_multiHeadEval_of_smooth M c d_curr d_next hm
    (fun _ _ _ ↦ contDiff_paramCoord _)
    (fun _ _ _ ↦ contDiff_paramCoord _)
    (fun _ _ _ ↦ contDiff_paramCoord _)
    (fun _ _ _ ↦ contDiff_paramCoord _)
    (fun _ _ _ ↦ contDiff_paramCoord _)
    (fun _ _ _ ↦ contDiff_paramCoord _)
    (fun _ _ ↦ contDiff_paramCoord _)
    (fun _ _ ↦ contDiff_paramCoord _)
    (fun i b ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) b).comp
      ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d → ℝ) i).comp hX))

/-- For any nonempty sequence length `0 < m`, `geloraAttentionBlockMap M c d_curr d_next` is
jointly $C^\infty$ smooth (`ContDiff ℝ ∞`) in the hidden state `x` and GeLoRA parameter vector
`θ`. -/
theorem contDiff_geloraAttentionBlockMap {H d k d_v m : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ) (hm : 0 < m) :
    ContDiff ℝ ∞ (geloraAttentionBlockMap M c d_curr d_next (m := m)) :=
  (seqEuclideanEquiv m d).contDiff.comp (contDiff_geloraAdaptedAttnSeq M c d_curr d_next hm)

private lemma contDiff_encoderEval_of_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H d k d_v d_ff m : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    {act : ℝ → ℝ} {eps : ℝ}
    (heps : 0 < eps) (hact : ContDiff ℝ ∞ act)
    {X attn : E → Fin m → Fin d → ℝ}
    (hX : ContDiff ℝ ∞ X) (hattn : ContDiff ℝ ∞ attn) :
    ContDiff ℝ ∞ (fun z ↦
      NeuralNetwork.residualSublayerSeq L.norm2 eps
        (NeuralNetwork.residualSublayerSeq L.norm1 eps (X z) (attn z))
        (L.ffn.evalSeq act
          (NeuralNetwork.residualSublayerSeq L.norm1 eps (X z) (attn z)))) := by
  have hh1 := (NeuralNetwork.contDiff_residualSublayerSeq L.norm1 heps).comp (hX.prodMk hattn)
  have hffn := (L.ffn.contDiff_evalSeq hact).comp hh1
  exact (NeuralNetwork.contDiff_residualSublayerSeq L.norm2 heps).comp (hh1.prodMk hffn)

/-- For any LayerNorm stabilizer `0 < eps`, nonempty sequence length `0 < m`, and $C^\infty$
activation `ContDiff ℝ ∞ act`, `geloraEncoderBlockMap L act eps c d_curr d_next` is jointly
$C^\infty$ smooth (`ContDiff ℝ ∞`) in the hidden state `x` and GeLoRA parameter vector `θ`. -/
theorem contDiff_geloraEncoderBlockMap {H d k d_v d_ff m : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    {act : ℝ → ℝ} {eps : ℝ} (c : ℝ) (d_curr d_next : ℕ)
    (heps : 0 < eps) (hm : 0 < m) (hact : ContDiff ℝ ∞ act) :
    ContDiff ℝ ∞ (geloraEncoderBlockMap L act eps c d_curr d_next (m := m)) := by
  have hX : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m * d)) ×
      EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v
        (geloraLayerRank d_curr d_next))) ↦
      (seqEuclideanEquiv m d).symm z.1) :=
    (seqEuclideanEquiv m d).symm.contDiff.comp contDiff_fst
  have hAttn := contDiff_geloraAdaptedAttnSeq L.selfAttn c d_curr d_next hm
  have hcore := contDiff_encoderEval_of_smooth L heps hact hX hAttn
  have hfn : (geloraEncoderBlockMap L act eps c d_curr d_next (m := m)) =
      (seqEuclideanEquiv m d) ∘ fun z ↦
        NeuralNetwork.residualSublayerSeq L.norm2 eps
          (NeuralNetwork.residualSublayerSeq L.norm1 eps ((seqEuclideanEquiv m d).symm z.1)
            ((geloraAdaptedMultiHeadAttention L.selfAttn c d_curr d_next
              (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inl (Sum.inl (h, (a, j)))))))
              (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inl (Sum.inr (h, (j, b)))))))
              (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inr (Sum.inl (h, (a, j)))))))
              (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inr (Sum.inr (h, (j, b)))))))
              (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inl (Sum.inl (h, (a, j)))))))
              (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inl (Sum.inr (h, (j, b)))))))
              (Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inr (Sum.inl (a, j))))))
              (Matrix.of fun j u ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inr (Sum.inr (j, u))))))).eval
              (NeuralNetwork.fullMask m m)
              ((seqEuclideanEquiv m d).symm z.1) ((seqEuclideanEquiv m d).symm z.1)))
          (L.ffn.evalSeq act
            (NeuralNetwork.residualSublayerSeq L.norm1 eps ((seqEuclideanEquiv m d).symm z.1)
              ((geloraAdaptedMultiHeadAttention L.selfAttn c d_curr d_next
                (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inl (Sum.inl (h, (a, j)))))))
                (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inl (Sum.inr (h, (j, b)))))))
                (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inr (Sum.inl (h, (a, j)))))))
                (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inl (Sum.inr (Sum.inr (h, (j, b)))))))
                (fun h ↦ Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inl (Sum.inl (h, (a, j)))))))
                (fun h ↦ Matrix.of fun j b ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inl (Sum.inr (h, (j, b)))))))
                (Matrix.of fun a j ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inr (Sum.inl (a, j))))))
                (Matrix.of fun j u ↦ z.2 (geloraAttentionParamIndexEquiv H d k d_v
                  (geloraLayerRank d_curr d_next) (Sum.inr (Sum.inr (Sum.inr (j, u))))))).eval
                (NeuralNetwork.fullMask m m)
                ((seqEuclideanEquiv m d).symm z.1) ((seqEuclideanEquiv m d).symm z.1)))) := by
    ext z b
    dsimp only [geloraEncoderBlockMap, Function.comp_apply]
    rw [geloraAdaptedEncoderLayer_def]
    rfl
  rw [hfn]
  exact (seqEuclideanEquiv m d).contDiff.comp hcore

end GeLoRAParameterSpace

section ConcreteBlockBounds

/-- Jacobian rank lower bound for a GeLoRA-adapted `NeuralNetwork.MultiHeadAttention` block: for
`0 < m`, if `H_prev` (`d_prev`-dimensional) and nonempty `H_curr` (`d_curr`-dimensional) are
$C^\infty$ embedded submanifolds of `EuclideanSpace ℝ (Fin (m * d))` with
`H_curr ⊆ (fun x ↦ geloraAttentionBlockMap M c d₀ d₁ (x, θ)) '' H_prev`, then both `d_curr` and
`intrinsicDim H_curr` are bounded above by
`transformerBlockRank (geloraAttentionBlockMap M c d₀ d₁) H_prev θ`. -/
theorem rank_bound_geloraAttentionBlock_submanifold {H d k d_v m d₀ d₁ d_prev d_curr : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (hm : 0 < m)
    {H_prev : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_prev H_prev)
    (θ : EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v (geloraLayerRank d₀ d₁))))
    {H_curr : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ (fun x ↦ geloraAttentionBlockMap M c d₀ d₁ (x, θ)) '' H_prev) :
    d_curr ≤ transformerBlockRank (geloraAttentionBlockMap M c d₀ d₁) H_prev θ ∧
    intrinsicDim H_curr ≤ transformerBlockRank (geloraAttentionBlockMap M c d₀ d₁) H_prev θ :=
  rank_bound_transformer_block_submanifold (contDiff_geloraAttentionBlockMap M c d₀ d₁ hm)
    hH_prev θ hH_curr hH_ne hsub

/-- Active parameter dimension lower bound for a GeLoRA-adapted
`NeuralNetwork.MultiHeadAttention` block: for `0 < m`, if `H_prev`, `Θ_prev`, and nonempty
`H_curr` are $C^\infty$ embedded submanifolds of dimensions `d_prev`, `N_prev`, and `d_curr` with
`H_curr ⊆ geloraAttentionBlockMap M c d₀ d₁ '' (H_prev ×ˢ Θ_prev)`, then
`geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev`,
`geloraLayerRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev + 1`, and
`geloraLayerRankOffset (intrinsicDim H_prev) (intrinsicDim H_curr) o ≤ N_prev + o`. -/
theorem param_bound_geloraAttentionBlock_submanifold
    {H d k d_v m d₀ d₁ d_prev d_curr N_prev : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (hm : 0 < m)
    {H_prev : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_prev H_prev)
    {Θ_prev : Set (EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v
      (geloraLayerRank d₀ d₁))))}
    (hΘ_prev : Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v (geloraLayerRank d₀ d₁))))
      ∞ N_prev Θ_prev)
    {H_curr : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ geloraAttentionBlockMap M c d₀ d₁ '' (H_prev ×ˢ Θ_prev)) :
    geloraMinRank d_prev d_curr ≤ N_prev ∧
    geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev ∧
    geloraLayerRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev + 1 ∧
    ∀ o : ℕ, geloraLayerRankOffset (intrinsicDim H_prev) (intrinsicDim H_curr) o ≤
      N_prev + o :=
  geloraMinRank_le_param_dim_of_submanifold (contDiff_geloraAttentionBlockMap M c d₀ d₁ hm)
    hH_prev hΘ_prev hH_curr hH_ne hsub

/-- Jacobian rank lower bound for a GeLoRA-adapted `NeuralNetwork.TransformerEncoderLayer` block
(including unadapted `L` at `θ = 0`): for `0 < eps`, `0 < m`, and `ContDiff ℝ ∞ act`, if `H_prev`
and nonempty `H_curr` are $C^\infty$ embedded submanifolds of dimensions `d_prev` and `d_curr` with
`H_curr ⊆ (fun x ↦ geloraEncoderBlockMap L act eps c d₀ d₁ (x, θ)) '' H_prev`, then both `d_curr`
and `intrinsicDim H_curr` are bounded above by `transformerBlockRank`. -/
theorem rank_bound_geloraEncoderBlock_submanifold
    {H d k d_v d_ff m d₀ d₁ d_prev d_curr : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    {act : ℝ → ℝ} {eps : ℝ} (c : ℝ)
    (heps : 0 < eps) (hm : 0 < m) (hact : ContDiff ℝ ∞ act)
    {H_prev : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_prev H_prev)
    (θ : EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v (geloraLayerRank d₀ d₁))))
    {H_curr : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ (fun x ↦ geloraEncoderBlockMap L act eps c d₀ d₁ (x, θ)) '' H_prev) :
    d_curr ≤ transformerBlockRank (geloraEncoderBlockMap L act eps c d₀ d₁) H_prev θ ∧
    intrinsicDim H_curr ≤ transformerBlockRank (geloraEncoderBlockMap L act eps c d₀ d₁) H_prev θ :=
  rank_bound_transformer_block_submanifold
    (contDiff_geloraEncoderBlockMap L c d₀ d₁ heps hm hact) hH_prev θ hH_curr hH_ne hsub

/-- Active parameter dimension lower bound for a GeLoRA-adapted
`NeuralNetwork.TransformerEncoderLayer` block: for `0 < eps`, `0 < m`, and `ContDiff ℝ ∞ act`, if
`H_prev`, `Θ_prev`, and nonempty `H_curr` are $C^\infty$ embedded submanifolds of dimensions
`d_prev`, `N_prev`, and `d_curr` with
`H_curr ⊆ geloraEncoderBlockMap L act eps c d₀ d₁ '' (H_prev ×ˢ Θ_prev)`, then
`geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev`,
`geloraLayerRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev + 1`, and
`geloraLayerRankOffset (intrinsicDim H_prev) (intrinsicDim H_curr) o ≤ N_prev + o`. -/
theorem param_bound_geloraEncoderBlock_submanifold
    {H d k d_v d_ff m d₀ d₁ d_prev d_curr N_prev : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    {act : ℝ → ℝ} {eps : ℝ} (c : ℝ)
    (heps : 0 < eps) (hm : 0 < m) (hact : ContDiff ℝ ∞ act)
    {H_prev : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_prev H_prev)
    {Θ_prev : Set (EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v
      (geloraLayerRank d₀ d₁))))}
    (hΘ_prev : Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (geloraAttentionParamDim H d k d_v (geloraLayerRank d₀ d₁))))
      ∞ N_prev Θ_prev)
    {H_curr : Set (EuclideanSpace ℝ (Fin (m * d)))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * d))) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ geloraEncoderBlockMap L act eps c d₀ d₁ '' (H_prev ×ˢ Θ_prev)) :
    geloraMinRank d_prev d_curr ≤ N_prev ∧
    geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev ∧
    geloraLayerRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev + 1 ∧
    ∀ o : ℕ, geloraLayerRankOffset (intrinsicDim H_prev) (intrinsicDim H_curr) o ≤
      N_prev + o :=
  geloraMinRank_le_param_dim_of_submanifold
    (contDiff_geloraEncoderBlockMap L c d₀ d₁ heps hm hact) hH_prev hΘ_prev hH_curr hH_ne hsub

end ConcreteBlockBounds

section NonDegenerateWitnesses

private lemma isEmbeddedSubmanifold_coordLine {P : ℕ}
    (k₀ : Fin P) (θ₀ : EuclideanSpace ℝ (Fin P)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin P)) ∞ 1
      {θ : EuclideanSpace ℝ (Fin P) | ∀ k : Fin P, k ≠ k₀ → θ k = θ₀ k} := by
  classical
  have hP : 1 ≤ P := Nat.succ_le_of_lt k₀.pos
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin P)) = P := finrank_euclideanSpace_fin
  have hcard : Fintype.card {k : Fin P // k ≠ k₀} = P - 1 := by
    simp [Fintype.card_subtype_compl]
  let eS : {k : Fin P // k ≠ k₀} ≃ Fin (P - 1) := Fintype.equivFinOfCardEq hcard
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin (P - 1) → ℝ)
    (by simp) (by simp [hfin]; omega) fun y _ ↦ ?_
  let fwd : EuclideanSpace ℝ (Fin P) → (Fin 1 → ℝ) × (Fin (P - 1) → ℝ) :=
    fun θ ↦ (fun _ ↦ θ k₀, fun i ↦ θ (eS.symm i).1 - θ₀ (eS.symm i).1)
  let bwd : (Fin 1 → ℝ) × (Fin (P - 1) → ℝ) → EuclideanSpace ℝ (Fin P) :=
    fun q ↦ (EuclideanSpace.equiv (Fin P) ℝ).symm fun k ↦
      if hk : k = k₀ then q.1 0 else q.2 (eS ⟨k, hk⟩) + θ₀ k
  have hleft : Function.LeftInverse bwd fwd := by
    intro θ
    ext k
    by_cases hk : k = k₀
    · subst hk
      simp [fwd, bwd]
    · simp [fwd, bwd, hk]
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨u, w⟩
    refine Prod.ext (funext fun l ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases l
      simp [fwd, bwd]
    · simp [fwd, bwd, (eS.symm i).2]
  have hcoord : ∀ k : Fin P, ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin P) ↦ θ k) :=
    fun k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) k).comp
      (EuclideanSpace.equiv (Fin P) ℝ).toContinuousLinearMap).contDiff
  have hfwd_smooth : ContDiff ℝ ∞ fwd :=
    (contDiff_pi.mpr fun _ ↦ hcoord k₀).prodMk
      (contDiff_pi.mpr fun i ↦ (hcoord (eS.symm i).1).sub contDiff_const)
  have hbwd_smooth : ContDiff ℝ ∞ bwd := by
    refine (EuclideanSpace.equiv (Fin P) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
    by_cases hk : k = k₀
    · simpa [hk, Function.comp_def] using
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
          (contDiff_fst : ContDiff ℝ ∞
            (Prod.fst : (Fin 1 → ℝ) × (Fin (P - 1) → ℝ) → (Fin 1 → ℝ)))
    · simpa [hk, Function.comp_def] using
        (((contDiff_apply ℝ (fun _ : Fin (P - 1) ↦ ℝ) (eS ⟨k, hk⟩)).comp
          (contDiff_snd : ContDiff ℝ ∞
            (Prod.snd : (Fin 1 → ℝ) × (Fin (P - 1) → ℝ) → (Fin (P - 1) → ℝ)))).add
          contDiff_const)
  let eHomeo : EuclideanSpace ℝ (Fin P) ≃ₜ ((Fin 1 → ℝ) × (Fin (P - 1) → ℝ)) :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfwd_smooth.continuous
      continuous_invFun := hbwd_smooth.continuous }
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin P)) ((Fin 1 → ℝ) × (Fin (P - 1) → ℝ)) :=
    eHomeo.toOpenPartialHomeomorph
  refine ⟨e, Set.mem_univ y, ?_, contMDiffOn_iff_contDiffOn.mpr hfwd_smooth.contDiffOn,
    contMDiffOn_iff_contDiffOn.mpr hbwd_smooth.contDiffOn⟩
  rw [TauCeti.isSliceChart_iff]
  intro z _
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_ofPred_eq,
    e, eHomeo, fwd]
  change (∀ k : Fin P, k ≠ k₀ → z k = θ₀ k) ↔
    (fun i : Fin (P - 1) ↦ z (eS.symm i).1 - θ₀ (eS.symm i).1) = 0
  constructor
  · intro hz
    ext i
    exact sub_eq_zero.mpr (hz (eS.symm i).1 (eS.symm i).2)
  · intro h0 k hk
    have hi := congrFun h0 (eS ⟨k, hk⟩)
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi

/-- Joint satisfiability and exact sharpness of `rank_bound_geloraAttentionBlock_submanifold` and
`param_bound_geloraAttentionBlock_submanifold` on a concrete `NeuralNetwork.MultiHeadAttention`
module (`m = 1, H = 1, d = 3, k = 1, d_v = 2`, `d₀ = 1, d₁ = 2`): `H_prev` (`intrinsicDim = 1`),
`Θ_prev` (`intrinsicDim = 1`), and `H_curr` (`intrinsicDim = 2`) are nonempty $C^\infty$ embedded
submanifolds satisfying all inclusion hypotheses and achieving exact equality
`geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) = 1 = intrinsicDim Θ_prev` as well as
`2 ≤ transformerBlockRank (geloraAttentionBlockMap M 1 1 2 (m := 1)) Set.univ 0`. -/
theorem exists_sharp_geloraAttentionBlock_bounds :
    ∃ (M : NeuralNetwork.MultiHeadAttention 1 3 1 2)
      (H_prev : Set (EuclideanSpace ℝ (Fin (1 * 3))))
      (Θ_prev : Set (EuclideanSpace ℝ (Fin (geloraAttentionParamDim 1 3 1 2
        (geloraLayerRank 1 2)))))
      (H_curr : Set (EuclideanSpace ℝ (Fin (1 * 3)))),
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 3))) ∞ 1 H_prev ∧
      Manifold.IsEmbeddedSubmanifold
        𝓘(ℝ, EuclideanSpace ℝ (Fin (geloraAttentionParamDim 1 3 1 2 (geloraLayerRank 1 2))))
        ∞ 1 Θ_prev ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 3))) ∞ 2 H_curr ∧
      H_curr.Nonempty ∧
      H_curr ⊆ geloraAttentionBlockMap M 1 1 2 '' (H_prev ×ˢ Θ_prev) ∧
      H_curr ⊆ (fun x ↦ geloraAttentionBlockMap M 1 1 2 (x, 0)) '' Set.univ ∧
      intrinsicDim H_prev = 1 ∧
      intrinsicDim Θ_prev = 1 ∧
      intrinsicDim H_curr = 2 ∧
      geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) = 1 ∧
      2 ≤ transformerBlockRank (geloraAttentionBlockMap M 1 1 2 (m := 1)) Set.univ 0 := by
  let j₀ : Fin (geloraLayerRank 1 2) := ⟨0, geloraLayerRank_pos 1 2⟩
  let u₁ : Fin (1 * 2) := 1
  let k₀ : Fin (geloraAttentionParamDim 1 3 1 2 (geloraLayerRank 1 2)) :=
    geloraAttentionParamIndexEquiv 1 3 1 2 (geloraLayerRank 1 2)
      (Sum.inr (Sum.inr (Sum.inr (j₀, u₁))))
  let wvW : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun a b ↦ if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) then 1 else 0
  let woW : Matrix (Fin 3) (Fin (1 * 2)) ℝ :=
    Matrix.of fun a u ↦ if (a = 0 ∧ u = 0) ∨ (a = 1 ∧ u = 1) then 1 else 0
  let M : NeuralNetwork.MultiHeadAttention 1 3 1 2 :=
    { heads := fun _ ↦
        { wq := ⟨0, 0⟩
          wk := ⟨0, 0⟩
          wv := ⟨wvW, ![0, 1]⟩ }
      wo := ⟨woW, ![0, -1, 0]⟩ }
  let B_O₀ : Matrix (Fin 3) (Fin (geloraLayerRank 1 2)) ℝ :=
    Matrix.of fun a j ↦ if a = 1 ∧ j = j₀ then 1 else 0
  let A_O_t : ℝ → Matrix (Fin (geloraLayerRank 1 2)) (Fin (1 * 2)) ℝ :=
    fun t ↦ Matrix.of fun j u ↦ if j = j₀ ∧ u = u₁ then t else 0
  let θ_line : ℝ → EuclideanSpace ℝ (Fin (geloraAttentionParamDim 1 3 1 2
      (geloraLayerRank 1 2))) :=
    fun t ↦ geloraPackAttentionParams 0 0 0 0 0 0 B_O₀ (A_O_t t)
  let H_prev : Set (EuclideanSpace ℝ (Fin (1 * 3))) := helixSet 0 1
  let Θ_prev : Set (EuclideanSpace ℝ (Fin (geloraAttentionParamDim 1 3 1 2
      (geloraLayerRank 1 2)))) :=
    {θ | ∀ k, k ≠ k₀ → θ k = θ_line 0 k}
  let H_curr : Set (EuclideanSpace ℝ (Fin (1 * 3))) := {y | y (Fin.last 2) = 0}
  have hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 3))) ∞ 1 H_prev :=
    isEmbeddedSubmanifold_helixSet one_ne_zero
  have hΘ_prev : Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (geloraAttentionParamDim 1 3 1 2 (geloraLayerRank 1 2))))
      ∞ 1 Θ_prev :=
    isEmbeddedSubmanifold_coordLine k₀ (θ_line 0)
  have hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 3))) ∞ 2 H_curr :=
    isEmbeddedSubmanifold_lastCoordZero 2
  have hH_curr_ne : H_curr.Nonempty := ⟨0, by simp [H_curr]⟩
  have hΘ_prev_ne : Θ_prev.Nonempty := ⟨θ_line 0, fun _ _ ↦ rfl⟩
  have hθ_mem : ∀ t : ℝ, θ_line t ∈ Θ_prev := by
    intro t k hk
    change (geloraPackAttentionParams 0 0 0 0 0 0 B_O₀ (A_O_t t)) k =
      (geloraPackAttentionParams 0 0 0 0 0 0 B_O₀ (A_O_t 0)) k
    simp only [geloraPackAttentionParams, EuclideanSpace.equiv,
      PiLp.continuousLinearEquiv_symm_apply]
    rcases hsym : (geloraAttentionParamIndexEquiv 1 3 1 2 (geloraLayerRank 1 2)).symm k with
      ((⟨h, a, j⟩ | ⟨h, j, b⟩) | (⟨h, a, j⟩ | ⟨h, j, b⟩)) |
      ((⟨h, a, j⟩ | ⟨h, j, b⟩) | (⟨a, j⟩ | ⟨j, u⟩))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [A_O_t, Matrix.of_apply]
      have hju : ¬ (j = j₀ ∧ u = u₁) := by
        rintro ⟨hj, hu⟩
        apply hk
        rw [hj, hu] at hsym
        exact ((geloraAttentionParamIndexEquiv 1 3 1 2
          (geloraLayerRank 1 2)).eq_symm_apply.mp hsym.symm).symm
      simp [hju]
  have hwt1 : ∀ (Q K : Fin 1 → Fin 1 → ℝ),
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 1 1) Q K 0 0 = 1 := by
    intro Q K
    have hsum := NeuralNetwork.sum_univ_attentionWeights_eq_one Q K
      (NeuralNetwork.fullMask_nonempty Nat.one_pos (0 : Fin 1))
    simpa [Fin.sum_univ_one] using hsum
  have heval_line : ∀ (x : EuclideanSpace ℝ (Fin (1 * 3))) (t : ℝ),
      geloraAttentionBlockMap M 1 1 2 (x, θ_line t) =
        !₂[x 2, (1 + t) * (x 1 + 1) - 1, 0] := by
    intro x t
    let X : Fin 1 → Fin 3 → ℝ := (seqEuclideanEquiv 1 3).symm x
    have hx_eq : x = seqEuclideanEquiv 1 3 X :=
      (ContinuousLinearEquiv.apply_symm_apply _ x).symm
    have hX1 : X 0 1 = x 1 := rfl
    have hX2 : X 0 2 = x 2 := rfl
    conv_lhs => rw [hx_eq]
    rw [geloraAttentionBlockMap_pack]
    let M_t := geloraAdaptedMultiHeadAttention M 1 1 2 0 0 0 0 0 0 B_O₀ (A_O_t t)
    have hhead : (M_t.heads 0).eval (NeuralNetwork.fullMask 1 1) X X 0 =
        ![x 2, x 1 + 1] := by
      ext a
      rw [NeuralNetwork.AttentionHead.eval_apply,
        NeuralNetwork.scaledDotProductAttention_eq_sum_univ, Fin.sum_univ_one, hwt1, one_mul]
      fin_cases a <;>
        simp [M_t, M, geloraAdaptedMultiHeadAttention_def, loraAdaptedWeight_def, loraUpdate_def,
          NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, wvW, hX1, hX2]
    have hconcat0 :
        (geloraAdaptedMultiHeadAttention M 1 1 2 0 0 0 0 0 0 B_O₀ (A_O_t t)).concatHeads
          (NeuralNetwork.fullMask 1 1) X X 0 0 = x 2 := by
      have h00 : (0 : Fin (1 * 2)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)) := rfl
      rw [h00, NeuralNetwork.MultiHeadAttention.concatHeads_finProdFinEquiv]
      exact congrFun hhead 0
    have hconcat1 :
        (geloraAdaptedMultiHeadAttention M 1 1 2 0 0 0 0 0 0 B_O₀ (A_O_t t)).concatHeads
          (NeuralNetwork.fullMask 1 1) X X 0 1 = x 1 + 1 := by
      have h01 : (1 : Fin (1 * 2)) = finProdFinEquiv ((0 : Fin 1), (1 : Fin 2)) := rfl
      rw [h01, NeuralNetwork.MultiHeadAttention.concatHeads_finProdFinEquiv]
      exact congrFun hhead 1
    have hBOAO : ∀ (a : Fin 3) (u : Fin (1 * 2)),
        (B_O₀ * A_O_t t) a u = if a = 1 ∧ u = 1 then t else 0 := by
      intro a u
      rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
      · fin_cases a <;> fin_cases u <;> simp [B_O₀, A_O_t, u₁]
      · intro j _ hj
        simp [B_O₀, hj]
      · intro hj₀
        exact absurd (Finset.mem_univ j₀) hj₀
    ext b
    have hb : b = finProdFinEquiv ((0 : Fin 1), b) := by
      fin_cases b <;> rfl
    conv_lhs => rw [hb, seqEuclideanEquiv_apply]
    rw [NeuralNetwork.MultiHeadAttention.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
    have hwo_w :
        (geloraAdaptedMultiHeadAttention M 1 1 2 0 0 0 0 0 0 B_O₀ (A_O_t t)).wo.weight =
          loraAdaptedWeight woW B_O₀ (A_O_t t) (geloraScaling 1 1 2) := by
      simp [M, geloraAdaptedMultiHeadAttention_def]
    have hwo_b :
        (geloraAdaptedMultiHeadAttention M 1 1 2 0 0 0 0 0 0 B_O₀ (A_O_t t)).wo.bias =
          ![0, -1, 0] := by
      simp [M, geloraAdaptedMultiHeadAttention_def]
    rw [hwo_w, hwo_b, loraAdaptedWeight_geloraScaling, one_smul]
    fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, hBOAO, woW,
        hconcat0, hconcat1]
    ring
  have hsub_joint : H_curr ⊆ geloraAttentionBlockMap M 1 1 2 '' (H_prev ×ˢ Θ_prev) := by
    intro y hy
    have hmem_prev : helixMap 0 1 (y 0) ∈ H_prev := by
      rw [show H_prev = helixSet 0 1 from rfl, helixSet_def]
      exact ⟨y 0, rfl⟩
    refine ⟨(helixMap 0 1 (y 0), θ_line (y 1)),
      ⟨hmem_prev, hθ_mem (y 1)⟩, ?_⟩
    rw [heval_line]
    ext b
    fin_cases b
    · simp
    · simp
    · simpa [H_curr] using hy.symm
  have hsub_univ : H_curr ⊆ (fun x ↦ geloraAttentionBlockMap M 1 1 2 (x, 0)) '' Set.univ := by
    intro y hy
    let x_y : EuclideanSpace ℝ (Fin (1 * 3)) := !₂[0, y 1, y 0]
    refine ⟨x_y, Set.mem_univ _, ?_⟩
    have h0_eq : geloraAttentionBlockMap M 1 1 2 (x_y, 0) =
        geloraAttentionBlockMap M 1 1 2 (x_y, θ_line 0) := by
      rw [geloraAttentionBlockMap_zero_param]
      let X : Fin 1 → Fin 3 → ℝ := (seqEuclideanEquiv 1 3).symm x_y
      have hx_eq : x_y = seqEuclideanEquiv 1 3 X :=
        (ContinuousLinearEquiv.apply_symm_apply _ _).symm
      conv_rhs => rw [hx_eq]
      rw [geloraAttentionBlockMap_pack]
      congr 2
      have hAO0 : A_O_t 0 = 0 := by
        ext j u
        simp [A_O_t]
      ext h <;> simp [geloraAdaptedMultiHeadAttention_def, loraAdaptedWeight_def, loraUpdate_def,
        hAO0]
    dsimp only
    rw [h0_eq, heval_line]
    ext b
    fin_cases b
    · simp [x_y]
    · simp [x_y]
    · simpa [H_curr] using hy.symm
  have hdim_prev : intrinsicDim H_prev = 1 :=
    intrinsicDim_helixSet_eq_one one_ne_zero
  have hdim_Θ : intrinsicDim Θ_prev = 1 :=
    intrinsicDim_eq_of_isEmbeddedSubmanifold hΘ_prev hΘ_prev_ne
  have hdim_curr : intrinsicDim H_curr = 2 :=
    intrinsicDim_eq_of_isEmbeddedSubmanifold hH_curr hH_curr_ne
  have hUniv_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 3))) ∞ 3
      (Set.univ : Set (EuclideanSpace ℝ (Fin (1 * 3)))) := by
    have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 * 3))) = 3 := finrank_euclideanSpace_fin
    simpa [hfin3] using
      (Manifold.isEmbeddedSubmanifold_univ 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 3))) ∞)
  have hrank2 : 2 ≤ transformerBlockRank (geloraAttentionBlockMap M 1 1 2) Set.univ 0 :=
    (rank_bound_geloraAttentionBlock_submanifold M 1 Nat.one_pos hUniv_sub 0 hH_curr
      hH_curr_ne hsub_univ).1
  refine ⟨M, H_prev, Θ_prev, H_curr, hH_prev, hΘ_prev, hH_curr, hH_curr_ne,
    hsub_joint, hsub_univ, hdim_prev, hdim_Θ, hdim_curr, ?_, hrank2⟩
  rw [hdim_prev, hdim_curr, geloraMinRank_def]

private def unitZeroSumArc : Set (EuclideanSpace ℝ (Fin (1 * 4))) :=
  {x | x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
    x 1 = -x 0 ∧
    x 2 = Real.sqrt (1 - x 0 ^ 2) ∧
    x 3 = -Real.sqrt (1 - x 0 ^ 2)}

private lemma isEmbeddedSubmanifold_unitZeroSumArc :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 4))) ∞ 1 unitZeroSumArc := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 * 4))) = 4 := finrank_euclideanSpace_fin
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin 3 → ℝ)
    (by simp) (by simp [hfin]) fun y hy ↦ ?_
  let fwd : EuclideanSpace ℝ (Fin 4) → (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
    fun x ↦ (fun _ ↦ x 0,
      ![x 1 + x 0, x 2 - Real.sqrt (1 - x 0 ^ 2), x 3 + Real.sqrt (1 - x 0 ^ 2)])
  let bwd : (Fin 1 → ℝ) × (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 4) :=
    fun p ↦ !₂[p.1 0, p.2 0 - p.1 0, p.2 1 + Real.sqrt (1 - (p.1 0) ^ 2),
      p.2 2 - Real.sqrt (1 - (p.1 0) ^ 2)]
  have hcoord : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).comp
      (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap).contDiff
  let src : Set (EuclideanSpace ℝ (Fin 4)) := {x | x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}
  let tgt : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ)) := {p | p.1 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}
  have hsrc_open : IsOpen src := isOpen_Ioo.preimage (hcoord 0).continuous
  have htgt_open : IsOpen tgt :=
    isOpen_Ioo.preimage (((continuous_apply (0 : Fin 1)).comp continuous_fst))
  have hpos_of_Ioo : ∀ {u : ℝ}, u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → 0 < 1 - u ^ 2 := by
    intro u hu
    nlinarith [hu.1, hu.2]
  have hfwd_on : ContDiffOn ℝ ∞ fwd src := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hsqrt : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.sqrt (1 - z 0 ^ 2)) x :=
      (contDiffAt_const.sub ((hcoord 0).contDiffAt.pow 2)).sqrt (hpos_of_Ioo hx).ne'
    refine (contDiffAt_pi.mpr fun _ ↦ (hcoord 0).contDiffAt).prodMk
      (contDiffAt_pi.mpr fun j ↦ ?_)
    fin_cases j
    · exact (hcoord 1).contDiffAt.add (hcoord 0).contDiffAt
    · exact (hcoord 2).contDiffAt.sub hsqrt
    · exact (hcoord 3).contDiffAt.add hsqrt
  have hbwd_on : ContDiffOn ℝ ∞ bwd tgt := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    have hu0 : ContDiff ℝ ∞ (fun q : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ q.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst
    have hw : ∀ j : Fin 3, ContDiff ℝ ∞ (fun q : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ q.2 j) :=
      fun j ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_snd
    have hsqrt : ContDiffAt ℝ ∞
        (fun q : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ Real.sqrt (1 - (q.1 0) ^ 2)) p :=
      (contDiffAt_const.sub (hu0.contDiffAt.pow 2)).sqrt (hpos_of_Ioo hp).ne'
    have hfn : bwd = (EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
        fun q : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦
          ![q.1 0, q.2 0 - q.1 0, q.2 1 + Real.sqrt (1 - (q.1 0) ^ 2),
            q.2 2 - Real.sqrt (1 - (q.1 0) ^ 2)] := by
      ext q i
      fin_cases i <;> rfl
    rw [hfn]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp p
      (contDiffAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hu0.contDiffAt
    · exact (hw 0).contDiffAt.sub hu0.contDiffAt
    · exact (hw 1).contDiffAt.add hsqrt
    · exact (hw 2).contDiffAt.sub hsqrt
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) ((Fin 1 → ℝ) × (Fin 3 → ℝ)) :=
    { toFun := fwd
      invFun := bwd
      source := src
      target := tgt
      map_source' := fun _ hx ↦ hx
      map_target' := fun _ hp ↦ hp
      left_inv' := fun x _ ↦ by
        ext i
        fin_cases i <;> simp [fwd, bwd]
      right_inv' := fun p _ ↦ by
        rcases p with ⟨u, w⟩
        refine Prod.ext (funext fun k ↦ ?_) (funext fun j ↦ ?_)
        · fin_cases k
          simp [fwd, bwd]
        · fin_cases j <;> simp [fwd, bwd]
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := hfwd_on.continuousOn
      continuousOn_invFun := hbwd_on.continuousOn }
  refine ⟨e, hy.1, ?_, contMDiffOn_iff_contDiffOn.mpr hfwd_on,
    contMDiffOn_iff_contDiffOn.mpr hbwd_on⟩
  rw [TauCeti.isSliceChart_iff]
  intro z hz
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, unitZeroSumArc,
    Set.mem_ofPred_eq, e, fwd]
  change (z 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ z 1 = -z 0 ∧
      z 2 = Real.sqrt (1 - z 0 ^ 2) ∧ z 3 = -Real.sqrt (1 - z 0 ^ 2)) ↔
    ![z 1 + z 0, z 2 - Real.sqrt (1 - z 0 ^ 2), z 3 + Real.sqrt (1 - z 0 ^ 2)] = 0
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    ext j
    fin_cases j <;> simp [h1, h2, h3]
  · intro h0
    have h1 : z 1 + z 0 = 0 := congrFun h0 0
    have h2 : z 2 - Real.sqrt (1 - z 0 ^ 2) = 0 := congrFun h0 1
    have h3 : z 3 + Real.sqrt (1 - z 0 ^ 2) = 0 := congrFun h0 2
    exact ⟨hz, by linarith, by linarith, by linarith⟩

/-- Non-degenerate inhabitation of `rank_bound_geloraEncoderBlock_submanifold` and
`param_bound_geloraEncoderBlock_submanifold` on a concrete `NeuralNetwork.TransformerEncoderLayer`
(`m = 1, H = 1, d = 4, k = 1, d_v = 1, d_ff = 1`) with smooth nonlinear activation `Real.sin` and
LayerNorm stabilizer `eps = 1 / 2`: there exists a nonempty `1`-dimensional $C^\infty$ embedded
submanifold `H_arc ⊆ ℝ⁴` (`intrinsicDim H_arc = 1`) preserved pointwise by
`geloraEncoderBlockMap L Real.sin (1 / 2) 1 1 1 (·, 0)`, yielding
`1 ≤ transformerBlockRank (geloraEncoderBlockMap L Real.sin (1 / 2) 1 1 1) H_arc 0`. -/
theorem exists_nondegenerate_geloraEncoderBlock_bounds :
    ∃ (L : NeuralNetwork.TransformerEncoderLayer 1 4 1 1 1)
      (H_arc : Set (EuclideanSpace ℝ (Fin (1 * 4)))),
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 * 4))) ∞ 1 H_arc ∧
      H_arc.Nonempty ∧
      H_arc ⊆ (fun x ↦ geloraEncoderBlockMap L Real.sin (1 / 2) 1 1 1 (x, 0)) '' H_arc ∧
      intrinsicDim H_arc = 1 ∧
      1 ≤ transformerBlockRank (geloraEncoderBlockMap L Real.sin (1 / 2) 1 1 1) H_arc 0 := by
  let L : NeuralNetwork.TransformerEncoderLayer 1 4 1 1 1 :=
    { selfAttn := ⟨fun _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0⟩⟩
      ffn := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
      norm1 := ⟨1, 0⟩
      norm2 := ⟨1, 0⟩ }
  have hne : unitZeroSumArc.Nonempty := by
    refine ⟨!₂[0, 0, 1, -1], ?_⟩
    simp [unitZeroSumArc]
    norm_num
  have hsub_man := isEmbeddedSubmanifold_unitZeroSumArc
  have hln_fix : ∀ v : Fin 4 → ℝ,
      v 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
      v 1 = -v 0 →
      v 2 = Real.sqrt (1 - v 0 ^ 2) →
      v 3 = -Real.sqrt (1 - v 0 ^ 2) →
      NeuralNetwork.layerNorm (1 / 2) 1 0 v = v := by
    intro v hv0 hv1 hv2 hv3
    have hnonneg : 0 ≤ 1 - v 0 ^ 2 := by nlinarith [hv0.1, hv0.2]
    have hmean : NeuralNetwork.coordMean v = 0 := by
      rw [NeuralNetwork.coordMean_def, Fin.sum_univ_four, hv1, hv2, hv3]
      ring
    have hvar : NeuralNetwork.coordVar v = 1 / 2 := by
      rw [NeuralNetwork.coordVar_def, hmean, Fin.sum_univ_four, hv1, hv2, hv3]
      simp only [sub_zero, neg_sq, Real.sq_sqrt hnonneg]
      ring
    ext a
    rw [NeuralNetwork.layerNorm_apply, hmean, hvar]
    norm_num
  have hfix : ∀ x ∈ unitZeroSumArc,
      geloraEncoderBlockMap L Real.sin (1 / 2) 1 1 1 (x, 0) = x := by
    intro x hx
    rw [geloraEncoderBlockMap_zero_param]
    let X : Fin 1 → Fin 4 → ℝ := (seqEuclideanEquiv 1 4).symm x
    have hX0 : NeuralNetwork.layerNorm (1 / 2) 1 0 (X 0) = X 0 :=
      hln_fix (X 0) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    have hattn0 : L.selfAttn.eval (NeuralNetwork.fullMask 1 1) X X = 0 := by
      ext i a
      simp [L, NeuralNetwork.MultiHeadAttention.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
    have hh1 : L.attnSublayer (1 / 2) X = X := by
      funext i
      rw [Subsingleton.elim i 0, NeuralNetwork.TransformerEncoderLayer.attnSublayer_apply,
        hattn0, Pi.zero_apply, NeuralNetwork.residualSublayer_def, add_zero,
        NeuralNetwork.LayerNormAffine.eval_def]
      exact hX0
    have hffn0 : L.ffn.evalSeq Real.sin X = 0 := by
      ext i a
      simp [L, NeuralNetwork.FeedForwardSublayer.evalSeq_apply,
        NeuralNetwork.FeedForwardSublayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
    have heval : L.eval Real.sin (1 / 2) X = X := by
      rw [NeuralNetwork.TransformerEncoderLayer.eval_def, hh1, hffn0]
      funext i
      rw [Subsingleton.elim i 0, NeuralNetwork.residualSublayerSeq_apply, Pi.zero_apply,
        NeuralNetwork.residualSublayer_def, add_zero, NeuralNetwork.LayerNormAffine.eval_def]
      exact hX0
    rw [heval]
    exact ContinuousLinearEquiv.apply_symm_apply _ x
  have hsub : unitZeroSumArc ⊆
      (fun x ↦ geloraEncoderBlockMap L Real.sin (1 / 2) 1 1 1 (x, 0)) '' unitZeroSumArc :=
    fun x hx ↦ ⟨x, hx, hfix x hx⟩
  have hdim : intrinsicDim unitZeroSumArc = 1 :=
    intrinsicDim_eq_of_isEmbeddedSubmanifold hsub_man hne
  have hrank : 1 ≤ transformerBlockRank (geloraEncoderBlockMap L Real.sin (1 / 2) 1 1 1)
      unitZeroSumArc 0 :=
    (rank_bound_geloraEncoderBlock_submanifold L 1 (by norm_num : (0 : ℝ) < 1 / 2) Nat.one_pos
      Real.contDiff_sin hsub_man 0 hsub_man hne hsub).1
  exact ⟨L, unitZeroSumArc, hsub_man, hne, hsub, hdim, hrank⟩

end NonDegenerateWitnesses

end Papers.arxiv_2412_09250
