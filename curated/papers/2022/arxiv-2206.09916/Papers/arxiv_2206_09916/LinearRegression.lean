module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2206_09916.GraphLaplacianBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Distributed Linear Regression over the Five-Agent Communication Graph

Formalization of Figure 1 and Section VI of Esteki, Moradian, and Kia, *The fastest linearly
converging discrete-time average consensus using buffered information* (`arXiv:2206.09916v1`):

1. **Five-agent communication topology & Laplacian spectrum**:
   `Papers.arxiv_2206_09916.figOneGraph` models Figure 1 (`0..4` indexing vertices `1..5`),
   proves `Papers.arxiv_2206_09916.figOneGraph_connected` and
   `Papers.arxiv_2206_09916.isUndirectedConnectedGraph_figOneGraph`, builds an explicit
   orthonormal eigenbasis, and computes charpoly $X (X - 3) (X - 5) (X^2 - 6 X + 7)$ and
   ascending spectrum $(0, 3 - \sqrt{2}, 3, 3 + \sqrt{2}, 5)$
   ($\lambda_2 = 3 - \sqrt{2}$, $\lambda_5 = 5$).
2. **Fixed-intercept linear regression**: `Papers.arxiv_2206_09916.linRegLoss`,
   `Papers.arxiv_2206_09916.linRegOptSlope`, quadratic and completion-of-the-square identities,
   `Papers.arxiv_2206_09916.hasDerivAt_linRegLoss`,
   `Papers.arxiv_2206_09916.deriv_linRegLoss_eq_zero_iff` ($x \ne 0$),
   `Papers.arxiv_2206_09916.isMinOn_linRegOptSlope`, and
   `Papers.arxiv_2206_09916.linRegLoss_optSlope_lt_of_ne`.
3. **Distributed consensus reformulation & log-error**: `Papers.arxiv_2206_09916.regNumRef`,
   `Papers.arxiv_2206_09916.regDenRef`, `Papers.arxiv_2206_09916.sum_regNumRef`,
   `Papers.arxiv_2206_09916.sum_regDenRef`,
   `Papers.arxiv_2206_09916.div_avg_regNumRef_regDenRef`,
   `Papers.arxiv_2206_09916.tendsto_regSlopeEst_of_consensus`, and
   `Papers.arxiv_2206_09916.regLogError` with
   `Papers.arxiv_2206_09916.tendsto_exp_regLogError_zero` and
   `Papers.arxiv_2206_09916.tendsto_regLogError_atBot`.
4. **50-point 5-agent witness over `figOneGraph`**:
   `Papers.arxiv_2206_09916.figOneDataPartition` (10 points per agent), block sum identities,
   Laplacian consensus slope recovery for $\delta \in (0, 2/5)$, and an explicit non-degenerate
   50-point witness with intercept $b = 4.267$.

## Main declarations

- **Figure 1 graph & Laplacian spectrum**: `Papers.arxiv_2206_09916.figOneGraph`,
  `Papers.arxiv_2206_09916.instDecidableRelFigOneGraphAdj`,
  `Papers.arxiv_2206_09916.figOneGraph_adj`,
  `Papers.arxiv_2206_09916.card_edgeFinset_figOneGraph`,
  `Papers.arxiv_2206_09916.figOneGraph_connected`,
  `Papers.arxiv_2206_09916.isUndirectedConnectedGraph_figOneGraph`,
  `Papers.arxiv_2206_09916.charpoly_lapMatrix_figOneGraph`,
  `Papers.arxiv_2206_09916.ascOutLapEigenvalues_figOneGraph`,
  `Papers.arxiv_2206_09916.lapLambdaTwo_figOneGraph`,
  `Papers.arxiv_2206_09916.lapLambdaMax_figOneGraph`,
  `Papers.arxiv_2206_09916.algebraicConnectivity_figOneGraph`,
  `Papers.arxiv_2206_09916.maxLapEigenvalue_figOneGraph`.
- **Fixed-intercept linear regression**: `Papers.arxiv_2206_09916.linRegLoss`,
  `Papers.arxiv_2206_09916.linRegLoss_def`, `Papers.arxiv_2206_09916.linRegLoss_nonneg`,
  `Papers.arxiv_2206_09916.linRegOptSlope`, `Papers.arxiv_2206_09916.linRegOptSlope_def`,
  `Papers.arxiv_2206_09916.linRegLoss_eq_quadratic`,
  `Papers.arxiv_2206_09916.linRegLoss_eq_add_sq`,
  `Papers.arxiv_2206_09916.hasDerivAt_linRegLoss`,
  `Papers.arxiv_2206_09916.deriv_linRegLoss`,
  `Papers.arxiv_2206_09916.deriv_linRegLoss_eq_zero_iff`,
  `Papers.arxiv_2206_09916.isMinOn_linRegOptSlope`,
  `Papers.arxiv_2206_09916.linRegLoss_optSlope_lt_of_ne`,
  `Papers.arxiv_2206_09916.isMinOn_univ_linRegLoss_iff`.
- **Distributed consensus reformulation & log-error**: `Papers.arxiv_2206_09916.regNumRef`,
  `Papers.arxiv_2206_09916.regNumRef_def`, `Papers.arxiv_2206_09916.regNumRef_apply`,
  `Papers.arxiv_2206_09916.regDenRef`, `Papers.arxiv_2206_09916.regDenRef_def`,
  `Papers.arxiv_2206_09916.regDenRef_apply`, `Papers.arxiv_2206_09916.sum_regNumRef`,
  `Papers.arxiv_2206_09916.sum_regDenRef`, `Papers.arxiv_2206_09916.avg_regDenRef_pos`,
  `Papers.arxiv_2206_09916.div_avg_regNumRef_regDenRef`,
  `Papers.arxiv_2206_09916.tendsto_regSlopeEst_of_consensus`,
  `Papers.arxiv_2206_09916.regLogError`, `Papers.arxiv_2206_09916.regLogError_def`,
  `Papers.arxiv_2206_09916.tendsto_exp_regLogError_zero`,
  `Papers.arxiv_2206_09916.tendsto_regLogError_atBot`.
- **50-point 5-agent witness over `figOneGraph`**:
  `Papers.arxiv_2206_09916.figOneDataPartition`,
  `Papers.arxiv_2206_09916.figOneDataPartition_def`,
  `Papers.arxiv_2206_09916.val_figOneDataPartition`,
  `Papers.arxiv_2206_09916.card_filter_figOneDataPartition`,
  `Papers.arxiv_2206_09916.regNumRef_figOneDataPartition`,
  `Papers.arxiv_2206_09916.regDenRef_figOneDataPartition`,
  `Papers.arxiv_2206_09916.div_avg_figOneDataPartition`,
  `Papers.arxiv_2206_09916.tendsto_regSlopeEst_figOneDataPartition`,
  `Papers.arxiv_2206_09916.tendsto_laplacianConsensus_regSlopeEst_figOneGraph`,
  `Papers.arxiv_2206_09916.exists_figOneGraph_linReg_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`):
  - Figure 1: `Papers.arxiv_2206_09916.figOneGraph`,
    `Papers.arxiv_2206_09916.figOneGraph_connected`,
    `Papers.arxiv_2206_09916.isUndirectedConnectedGraph_figOneGraph`,
    `Papers.arxiv_2206_09916.charpoly_lapMatrix_figOneGraph`,
    `Papers.arxiv_2206_09916.ascOutLapEigenvalues_figOneGraph`,
    `Papers.arxiv_2206_09916.lapLambdaTwo_figOneGraph`,
    `Papers.arxiv_2206_09916.lapLambdaMax_figOneGraph`.
  - Section VI, Eqs. (21) and (22) (`main.tex:636-647`): `linRegLoss`,
    `Papers.arxiv_2206_09916.linRegOptSlope`,
    `Papers.arxiv_2206_09916.hasDerivAt_linRegLoss`,
    `Papers.arxiv_2206_09916.deriv_linRegLoss_eq_zero_iff`,
    `Papers.arxiv_2206_09916.isMinOn_linRegOptSlope`,
    `Papers.arxiv_2206_09916.linRegLoss_optSlope_lt_of_ne`,
    `Papers.arxiv_2206_09916.regNumRef`, `Papers.arxiv_2206_09916.regDenRef`,
    `Papers.arxiv_2206_09916.sum_regNumRef`, `Papers.arxiv_2206_09916.sum_regDenRef`,
    `Papers.arxiv_2206_09916.div_avg_regNumRef_regDenRef`,
    `Papers.arxiv_2206_09916.tendsto_regSlopeEst_of_consensus`,
    `Papers.arxiv_2206_09916.regLogError`,
    `Papers.arxiv_2206_09916.tendsto_exp_regLogError_zero`,
    `Papers.arxiv_2206_09916.tendsto_regLogError_atBot`,
    `Papers.arxiv_2206_09916.figOneDataPartition`,
    `Papers.arxiv_2206_09916.card_filter_figOneDataPartition`,
    `Papers.arxiv_2206_09916.tendsto_laplacianConsensus_regSlopeEst_figOneGraph`,
    `Papers.arxiv_2206_09916.exists_figOneGraph_linReg_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Matrix SimpleGraph
open scoped Matrix InnerProductSpace Polynomial Topology

/-! ### 1. Five-Agent Communication Graph of Figure 1 and Exact Laplacian Spectrum -/

/-- The 5-agent undirected communication graph $\mathcal{G}(\mathcal{V}, \mathcal{E}, \mathsf{A})$
with 7 edges `(0, 1), (0, 4), (1, 2), (2, 4), (3, 4), (0, 3), (1, 4)` (1-indexed vertices `1..5`
shifted to `0..4` in `Fin 5`). -/
@[expose] def figOneGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    s(u, v) ∈ ({s(0, 1), s(0, 4), s(1, 2), s(2, 4), s(3, 4), s(0, 3), s(1, 4)} :
      Finset (Sym2 (Fin 5)))
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Decidable adjacency relation on `figOneGraph`. -/
scoped instance instDecidableRelFigOneGraphAdj :
    DecidableRel figOneGraph.Adj := fun u v ↦ by
  dsimp only [figOneGraph]
  infer_instance

open scoped Papers.arxiv_2206_09916

/-- Unordered-pair characterization of adjacency in `figOneGraph`. -/
@[grind =]
theorem figOneGraph_adj (u v : Fin 5) :
    figOneGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 4) ∨
        s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) := by
  dsimp only [figOneGraph]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- `figOneGraph` has exactly `7` undirected edges. -/
theorem card_edgeFinset_figOneGraph : figOneGraph.edgeFinset.card = 7 := by decide

/-- `figOneGraph` is connected (every vertex other than `4` is adjacent to hub `4`). -/
theorem figOneGraph_connected : figOneGraph.Connected := by
  have hhub : ∀ u : Fin 5, figOneGraph.Reachable u 4 := fun u ↦ by
    fin_cases u
    · exact (by decide : figOneGraph.Adj 0 4).reachable
    · exact (by decide : figOneGraph.Adj 1 4).reachable
    · exact (by decide : figOneGraph.Adj 2 4).reachable
    · exact (by decide : figOneGraph.Adj 3 4).reachable
    · exact Reachable.refl 4
  exact ⟨fun u v ↦ (hhub u).trans (hhub v).symm⟩

/-- The real adjacency matrix of `figOneGraph` satisfies `IsUndirectedConnectedGraph`. -/
theorem isUndirectedConnectedGraph_figOneGraph :
    IsUndirectedConnectedGraph (figOneGraph.adjMatrix ℝ) :=
  isUndirectedConnectedGraph_adjMatrix figOneGraph_connected

section FigOneSpectrum

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma forall_fin_five {P : Fin 5 → Prop} :
    (∀ k : Fin 5, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  simp [Fin.forall_fin_succ, Fin.isValue]

private def figOneLapInt (i j : Fin 5) : ℤ :=
  if i = j then
    if i = 4 then 4 else if i = 0 ∨ i = 1 then 3 else 2
  else if figOneGraph.Adj i j then -1 else 0

private lemma lapMatrix_int_figOneGraph (i j : Fin 5) :
    figOneGraph.lapMatrix ℤ i j = figOneLapInt i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma lapMatrix_real_figOneGraph (i j : Fin 5) :
    figOneGraph.lapMatrix ℝ i j = (figOneLapInt i j : ℝ) := by
  rw [← figOneGraph.map_lapMatrix (Int.castRingHom ℝ), Matrix.map_apply,
    lapMatrix_int_figOneGraph i j, Int.coe_castRingHom]

private noncomputable def figOneDescEig (k : Fin 5) : ℝ :=
  if k = 0 then 5
  else if k = 1 then 3 + Real.sqrt 2
  else if k = 2 then 3
  else if k = 3 then 3 - Real.sqrt 2
  else 0

private noncomputable def figOneNormSq (k : Fin 5) : ℝ :=
  if k = 0 then 20
  else if k = 1 then 8 - 4 * Real.sqrt 2
  else if k = 2 then 4
  else if k = 3 then 8 + 4 * Real.sqrt 2
  else 5

private noncomputable def figOneRawVec (k x : Fin 5) : ℝ :=
  if k = 0 then (if x = 4 then -4 else 1)
  else if k = 1 then
    if x = 0 then 1 else if x = 1 then -1 else if x = 2 then Real.sqrt 2 - 1
    else if x = 3 then 1 - Real.sqrt 2 else 0
  else if k = 2 then
    if x = 0 ∨ x = 1 then 1 else if x = 2 ∨ x = 3 then -1 else 0
  else if k = 3 then
    if x = 0 then 1 else if x = 1 then -1 else if x = 2 then -(1 + Real.sqrt 2)
    else if x = 3 then 1 + Real.sqrt 2 else 0
  else 1

private lemma figOneNormSq_pos : ∀ k : Fin 5, 0 < figOneNormSq k := by
  have ⟨h1, h2⟩ := sqrt_two_bounds
  rw [forall_fin_five]
  simp only [figOneNormSq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma dotProduct_figOneRawVec :
    ∀ i j : Fin 5, figOneRawVec i ⬝ᵥ figOneRawVec j = if i = j then figOneNormSq i else 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [forall_fin_five]
  simp only [forall_fin_five, dotProduct, Fin.sum_univ_five, figOneRawVec, figOneNormSq,
    Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> nlinarith

private lemma lapMatrix_mulVec_figOneRawVec (k : Fin 5) :
    figOneGraph.lapMatrix ℝ *ᵥ figOneRawVec k = figOneDescEig k • figOneRawVec k := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hall : ∀ i x : Fin 5,
      (figOneGraph.lapMatrix ℝ *ᵥ figOneRawVec i) x = (figOneDescEig i • figOneRawVec i) x := by
    have hadj :
        figOneGraph.Adj 0 1 ∧ ¬ figOneGraph.Adj 0 2 ∧ figOneGraph.Adj 0 3 ∧ figOneGraph.Adj 0 4 ∧
        figOneGraph.Adj 1 0 ∧ figOneGraph.Adj 1 2 ∧ ¬ figOneGraph.Adj 1 3 ∧ figOneGraph.Adj 1 4 ∧
        ¬ figOneGraph.Adj 2 0 ∧ figOneGraph.Adj 2 1 ∧ ¬ figOneGraph.Adj 2 3 ∧ figOneGraph.Adj 2 4 ∧
        figOneGraph.Adj 3 0 ∧ ¬ figOneGraph.Adj 3 1 ∧ ¬ figOneGraph.Adj 3 2 ∧ figOneGraph.Adj 3 4 ∧
        figOneGraph.Adj 4 0 ∧ figOneGraph.Adj 4 1 ∧ figOneGraph.Adj 4 2 ∧ figOneGraph.Adj 4 3 := by
      decide
    rcases hadj with ⟨h01, h02, h03, h04, h10, h12, h13, h14, h20, h21, h23, h24,
      h30, h31, h32, h34, h40, h41, h42, h43⟩
    rw [forall_fin_five]
    simp only [forall_fin_five, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply,
      smul_eq_mul, lapMatrix_real_figOneGraph, figOneLapInt, figOneRawVec, figOneDescEig,
      Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
      h01, h02, h03, h04, h10, h12, h13, h14, h20, h21, h23, h24,
      h30, h31, h32, h34, h40, h41, h42, h43,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> nlinarith
  exact funext (hall k)

private noncomputable def figOneUnitVec (k : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ((Real.sqrt (figOneNormSq k))⁻¹ • figOneRawVec k)

private lemma orthonormal_figOneUnitVec : Orthonormal ℝ figOneUnitVec := by
  rw [orthonormal_iff_ite]; intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (((Real.sqrt (figOneNormSq j))⁻¹ • figOneRawVec j) ⬝ᵥ
    ((Real.sqrt (figOneNormSq i))⁻¹ • figOneRawVec i)) = if i = j then 1 else 0
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm,
    dotProduct_figOneRawVec]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hpos := figOneNormSq_pos i
    calc (Real.sqrt (figOneNormSq i))⁻¹ * ((Real.sqrt (figOneNormSq i))⁻¹ * figOneNormSq i)
        = (Real.sqrt (figOneNormSq i) * Real.sqrt (figOneNormSq i))⁻¹ * figOneNormSq i := by ring
      _ = (figOneNormSq i)⁻¹ * figOneNormSq i := by rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · simp [hij]

private lemma antitone_figOneDescEig : Antitone figOneDescEig := by
  have ⟨h1, h2⟩ := sqrt_two_bounds
  change ∀ i j : Fin 5, i ≤ j → figOneDescEig j ≤ figOneDescEig i
  rw [forall_fin_five]
  simp only [forall_fin_five, figOneDescEig, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    intro hij <;> (try exact absurd hij (by decide)) <;> linarith

private lemma charpoly_and_eigenvalues₀_figOneGraph :
    (figOneGraph.lapMatrix ℝ).charpoly =
      (∏ k : Fin 5, (Polynomial.X - Polynomial.C (figOneDescEig k))) ∧
    (figOneGraph.isHermitian_lapMatrix ℝ).eigenvalues₀ = figOneDescEig := by
  let B : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
    OrthonormalBasis.mk orthonormal_figOneUnitVec
      (orthonormal_figOneUnitVec.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ k : Fin 5, B k = figOneUnitVec k := fun k ↦ by
    dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin 5,
      figOneGraph.lapMatrix ℝ *ᵥ ⇑(B k) = figOneDescEig k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    change figOneGraph.lapMatrix ℝ *ᵥ ((Real.sqrt (figOneNormSq k))⁻¹ • figOneRawVec k) =
      figOneDescEig k • ((Real.sqrt (figOneNormSq k))⁻¹ • figOneRawVec k)
    rw [Matrix.mulVec_smul, lapMatrix_mulVec_figOneRawVec, smul_comm]
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin 5)) := Matrix.toEuclideanLin (figOneGraph.lapMatrix ℝ)
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis T = figOneGraph.lapMatrix ℝ := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal figOneDescEig := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hTj : T (B j) = figOneDescEig j • B j := PiLp.ext fun x ↦ by
      simp only [T, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig j) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : (figOneGraph.lapMatrix ℝ).charpoly =
      ∏ k : Fin 5, (Polynomial.X - Polynomial.C (figOneDescEig k)) := by
    have h1 : (figOneGraph.lapMatrix ℝ).charpoly = T.charpoly := by
      rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal figOneDescEig).charpoly = T.charpoly := by
      rw [← hT_B, LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
  have hroots : (figOneGraph.lapMatrix ℝ).charpoly.roots =
      Multiset.map figOneDescEig Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : ((figOneGraph.lapMatrix ℝ).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn figOneDescEig := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact antitone_figOneDescEig.sortedGE_ofFn
  exact ⟨hchar, List.ofFn_inj.mp
    ((figOneGraph.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)⟩

/-- Exact factored characteristic polynomial of the Laplacian matrix of `figOneGraph`:
$X (X - 3) (X - 5) (X^2 - 6 X + 7)$. -/
theorem charpoly_lapMatrix_figOneGraph :
    (figOneGraph.lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 3) * (Polynomial.X - 5) *
        (Polynomial.X ^ 2 - 6 * Polynomial.X + 7) := by
  rw [charpoly_and_eigenvalues₀_figOneGraph.1, Fin.prod_univ_five]
  simp only [figOneDescEig, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, sub_zero, map_ofNat]
  have hquad :
      (Polynomial.X - Polynomial.C (3 + Real.sqrt 2)) *
          (Polynomial.X - Polynomial.C (3 - Real.sqrt 2)) =
        Polynomial.X ^ 2 - 6 * Polynomial.X + 7 := by
    have hprod : (3 + Real.sqrt 2) * (3 - Real.sqrt 2) = 7 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    calc (Polynomial.X - Polynomial.C (3 + Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (3 - Real.sqrt 2))
        = Polynomial.X ^ 2 -
            Polynomial.C ((3 + Real.sqrt 2) + (3 - Real.sqrt 2)) * Polynomial.X +
            Polynomial.C ((3 + Real.sqrt 2) * (3 - Real.sqrt 2)) := by
          simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X + Polynomial.C 7 := by
          rw [show (3 + Real.sqrt 2) + (3 - Real.sqrt 2) = 6 by ring, hprod]
      _ = Polynomial.X ^ 2 - 6 * Polynomial.X + 7 := by simp only [map_ofNat]
  calc (Polynomial.X - 5) * (Polynomial.X - Polynomial.C (3 + Real.sqrt 2)) *
          (Polynomial.X - 3) * (Polynomial.X - Polynomial.C (3 - Real.sqrt 2)) * Polynomial.X
      = Polynomial.X * (Polynomial.X - 3) * (Polynomial.X - 5) *
          ((Polynomial.X - Polynomial.C (3 + Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (3 - Real.sqrt 2))) := by ring
    _ = Polynomial.X * (Polynomial.X - 3) * (Polynomial.X - 5) *
          (Polynomial.X ^ 2 - 6 * Polynomial.X + 7) := by rw [hquad]

/-- Exact ascending Laplacian spectrum `(0, 3 - √2, 3, 3 + √2, 5)` of `figOneGraph`. -/
theorem ascOutLapEigenvalues_figOneGraph (i : Fin (Fintype.card (Fin 5))) :
    ascOutLapEigenvalues (figOneGraph.adjMatrix ℝ) i =
      ![0, 3 - Real.sqrt 2, 3, 3 + Real.sqrt 2, 5] (i.cast (Fintype.card_fin 5)) := by
  rw [ascOutLapEigenvalues_adjMatrix_eq, SimpleGraph.ascLapEigenvalue_apply]
  have heig : ∀ k : Fin (Fintype.card (Fin 5)),
      (figOneGraph.isHermitian_lapMatrix ℝ).eigenvalues₀ k =
        figOneDescEig (k.cast (Fintype.card_fin 5)) := fun k ↦ by
    have hk : k.cast (Fintype.card_fin 5) = k := Fin.ext rfl
    rw [hk]
    exact congr_fun charpoly_and_eigenvalues₀_figOneGraph.2 k
  rw [heig i.rev]
  have hall : ∀ j : Fin 5,
      figOneDescEig (Fin.rev (j.cast (Fintype.card_fin 5).symm) |>.cast (Fintype.card_fin 5)) =
        ![0, 3 - Real.sqrt 2, 3, 3 + Real.sqrt 2, 5] j := by
    have hrev : ∀ j : Fin 5,
        (Fin.rev (j.cast (Fintype.card_fin 5).symm) |>.cast (Fintype.card_fin 5)) = j.rev :=
      fun j ↦ Fin.ext (by simp [Fin.val_rev, Fintype.card_fin])
    simp_rw [hrev]; rw [forall_fin_five]
    have hr : (0 : Fin 5).rev = 4 ∧ (1 : Fin 5).rev = 3 ∧ (2 : Fin 5).rev = 2 ∧
        (3 : Fin 5).rev = 1 ∧ (4 : Fin 5).rev = 0 := by decide
    rcases hr with ⟨hr0, hr1, hr2, hr3, hr4⟩
    rw [hr0, hr1, hr2, hr3, hr4]; simp [figOneDescEig]
  simpa using hall (i.cast (Fintype.card_fin 5))

/-- The second smallest Laplacian eigenvalue $\lambda_2$ of `figOneGraph` equals
`3 - Real.sqrt 2`. -/
theorem lapLambdaTwo_figOneGraph :
    lapLambdaTwo (figOneGraph.adjMatrix ℝ) = 3 - Real.sqrt 2 := by
  rw [lapLambdaTwo_def, ascOutLapEigenvalues_figOneGraph]
  have hc : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card (Fin 5))).cast (Fintype.card_fin 5) = 1 :=
    Fin.ext rfl
  rw [hc]; rfl

/-- The largest Laplacian eigenvalue $\lambda_5$ of `figOneGraph` equals `5`. -/
theorem lapLambdaMax_figOneGraph :
    lapLambdaMax (figOneGraph.adjMatrix ℝ) = 5 := by
  rw [lapLambdaMax_def, ascOutLapEigenvalues_figOneGraph]
  have hc : (⟨Fintype.card (Fin 5) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 5))).cast (Fintype.card_fin 5) = 4 := by ext; simp
  rw [hc]; rfl

/-- Algebraic connectivity of `figOneGraph` equals `3 - Real.sqrt 2`. -/
theorem algebraicConnectivity_figOneGraph :
    figOneGraph.algebraicConnectivity = 3 - Real.sqrt 2 := by
  rw [← lapLambdaTwo_adjMatrix_eq, lapLambdaTwo_figOneGraph]

/-- Maximum Laplacian eigenvalue of `figOneGraph` equals `5`. -/
theorem maxLapEigenvalue_figOneGraph :
    figOneGraph.maxLapEigenvalue = 5 := by
  rw [← lapLambdaMax_adjMatrix_eq, lapLambdaMax_figOneGraph]

end FigOneSpectrum

/-! ### 2. Univariate Least-Squares Linear Regression with Fixed Intercept -/

section LinearRegression

variable {ι : Type*} [Fintype ι]

/-- Sum-of-squared-residuals objective
$\sum_{i} (y_i - (a x_i + b))^2$ for univariate linear regression with intercept `b` and slope
`a`. -/
def linRegLoss (x y : ι → ℝ) (b a : ℝ) : ℝ :=
  ∑ i : ι, (y i - (a * x i + b)) ^ 2

/-- Definitional unfolding of `linRegLoss`. -/
lemma linRegLoss_def (x y : ι → ℝ) (b a : ℝ) :
    linRegLoss x y b a = ∑ i : ι, (y i - (a * x i + b)) ^ 2 := by rw [linRegLoss]

/-- The least-squares objective `linRegLoss` is nonnegative everywhere. -/
theorem linRegLoss_nonneg (x y : ι → ℝ) (b a : ℝ) : 0 ≤ linRegLoss x y b a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Closed-form optimal slope
$a^\star = \frac{\sum_i x_i (y_i - b)}{\sum_i x_i^2}$ for univariate least-squares linear
regression with fixed intercept `b`. -/
noncomputable def linRegOptSlope (x y : ι → ℝ) (b : ℝ) : ℝ :=
  (∑ i : ι, x i * (y i - b)) / ∑ i : ι, x i ^ 2

/-- Definitional unfolding of `linRegOptSlope`. -/
lemma linRegOptSlope_def (x y : ι → ℝ) (b : ℝ) :
    linRegOptSlope x y b = (∑ i : ι, x i * (y i - b)) / ∑ i : ι, x i ^ 2 := by
  rw [linRegOptSlope]

private lemma sum_sq_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : ι, x i ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- Quadratic polynomial expansion of `linRegLoss x y b a` in the slope `a`. -/
theorem linRegLoss_eq_quadratic (x y : ι → ℝ) (b a : ℝ) :
    linRegLoss x y b a =
      (∑ i : ι, (y i - b) ^ 2) - 2 * a * (∑ i : ι, x i * (y i - b)) +
        a ^ 2 * ∑ i : ι, x i ^ 2 := by
  rw [linRegLoss_def]
  have hterm : ∀ i : ι, (y i - (a * x i + b)) ^ 2 =
      (y i - b) ^ 2 - 2 * a * (x i * (y i - b)) + a ^ 2 * x i ^ 2 := fun _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Completion-of-the-square identity decomposing `linRegLoss x y b a` around
`linRegOptSlope x y b` whenever `x ≠ 0`. -/
theorem linRegLoss_eq_add_sq {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) (b a : ℝ) :
    linRegLoss x y b a =
      linRegLoss x y b (linRegOptSlope x y b) +
        (a - linRegOptSlope x y b) ^ 2 * ∑ i : ι, x i ^ 2 := by
  have hS : (∑ i : ι, x i ^ 2) ≠ 0 := (sum_sq_pos_of_ne_zero hx).ne'
  have hmul : linRegOptSlope x y b * (∑ i : ι, x i ^ 2) = ∑ i : ι, x i * (y i - b) := by
    rw [linRegOptSlope_def, div_mul_cancel₀ _ hS]
  rw [linRegLoss_eq_quadratic x y b a, linRegLoss_eq_quadratic x y b (linRegOptSlope x y b),
    ← hmul]
  ring

/-- Exact derivative of `a ↦ linRegLoss x y b a` at any slope `a : ℝ`. -/
theorem hasDerivAt_linRegLoss (x y : ι → ℝ) (b a : ℝ) :
    HasDerivAt (linRegLoss x y b)
      (2 * (a * (∑ i : ι, x i ^ 2) - ∑ i : ι, x i * (y i - b))) a := by
  have hfun : linRegLoss x y b = fun t ↦
      (∑ i : ι, (y i - b) ^ 2) - 2 * t * (∑ i : ι, x i * (y i - b)) +
        t ^ 2 * ∑ i : ι, x i ^ 2 :=
    funext (linRegLoss_eq_quadratic x y b)
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ ∑ i : ι, (y i - b) ^ 2) 0 a := hasDerivAt_const a _
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * ∑ i : ι, x i * (y i - b))
      (2 * 1 * ∑ i : ι, x i * (y i - b)) a :=
    ((hasDerivAt_id a).const_mul 2).mul_const _
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ∑ i : ι, x i ^ 2)
      ((2 * a ^ (2 - 1)) * ∑ i : ι, x i ^ 2) a :=
    (hasDerivAt_pow 2 a).mul_const _
  convert (h1.sub h2).add h3 using 1
  ring

/-- Closed-form derivative `deriv (linRegLoss x y b) a`. -/
theorem deriv_linRegLoss (x y : ι → ℝ) (b a : ℝ) :
    deriv (linRegLoss x y b) a =
      2 * (a * (∑ i : ι, x i ^ 2) - ∑ i : ι, x i * (y i - b)) :=
  (hasDerivAt_linRegLoss x y b a).deriv

/-- When `x ≠ 0`, `a` is a critical point of `linRegLoss x y b` if and only if
`a = linRegOptSlope x y b`. -/
theorem deriv_linRegLoss_eq_zero_iff {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) (b a : ℝ) :
    deriv (linRegLoss x y b) a = 0 ↔ a = linRegOptSlope x y b := by
  have hS : (∑ i : ι, x i ^ 2) ≠ 0 := (sum_sq_pos_of_ne_zero hx).ne'
  rw [deriv_linRegLoss, linRegOptSlope_def, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    sub_eq_zero, eq_div_iff hS]

/-- `linRegOptSlope x y b` is a global minimizer of `linRegLoss x y b` on any subset
`s : Set ℝ` (in particular on `Set.univ`). -/
theorem isMinOn_linRegOptSlope (x y : ι → ℝ) (b : ℝ) (s : Set ℝ) :
    IsMinOn (linRegLoss x y b) s (linRegOptSlope x y b) := by
  rw [isMinOn_iff]
  intro a _
  by_cases hx : x = 0
  · subst hx
    simp [linRegLoss_def]
  · rw [linRegLoss_eq_add_sq hx y b a]
    have hnn : 0 ≤ (a - linRegOptSlope x y b) ^ 2 * ∑ i : ι, x i ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- Strict global optimality when `x ≠ 0`: any slope `a ≠ linRegOptSlope x y b` incurs
strictly larger squared-residual loss than `linRegOptSlope x y b`. -/
theorem linRegLoss_optSlope_lt_of_ne {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) (b : ℝ) {a : ℝ}
    (ha : a ≠ linRegOptSlope x y b) :
    linRegLoss x y b (linRegOptSlope x y b) < linRegLoss x y b a := by
  rw [linRegLoss_eq_add_sq hx y b a]
  have hpos : 0 < (a - linRegOptSlope x y b) ^ 2 * ∑ i : ι, x i ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)) (sum_sq_pos_of_ne_zero hx)
  linarith

/-- Unique global minimizer characterization over `ℝ` when `x ≠ 0`: `a` minimizes
`linRegLoss x y b` on `Set.univ` if and only if `a = linRegOptSlope x y b`. -/
theorem isMinOn_univ_linRegLoss_iff {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) (b a : ℝ) :
    IsMinOn (linRegLoss x y b) Set.univ a ↔ a = linRegOptSlope x y b := by
  refine ⟨fun hmin ↦ ?_, fun ha ↦ ha ▸ isMinOn_linRegOptSlope x y b Set.univ⟩
  by_contra hne
  have hle : linRegLoss x y b a ≤ linRegLoss x y b (linRegOptSlope x y b) :=
    isMinOn_iff.mp hmin _ (Set.mem_univ _)
  exact not_lt_of_ge hle (linRegLoss_optSlope_lt_of_ne hx y b hne)

end LinearRegression

/-! ### 3. Distributed Partitioned Consensus Reformulation and Log-Squared Error -/

section DistributedConsensusRegression

variable {ι V : Type*}

/-- Agent `v`'s local numerator reference value
$\mathsf{r}_1^v = \sum_{i : \mathrm{part}(i) = v} x_i (y_i - b)$ for the distributed linear
regression problem under dataset partition `part : ι → V`. -/
noncomputable def regNumRef [Fintype ι] (part : ι → V) (x y : ι → ℝ) (b : ℝ) (v : V) : ℝ :=
  let _ := Classical.decEq V
  ∑ i with part i = v, x i * (y i - b)

/-- Definitional unfolding of `regNumRef` when `[DecidableEq V]` is available. -/
lemma regNumRef_def [Fintype ι] [DecidableEq V] (part : ι → V) (x y : ι → ℝ) (b : ℝ) (v : V) :
    regNumRef part x y b v = ∑ i with part i = v, x i * (y i - b) := by
  dsimp only [regNumRef]; congr 1; exact Finset.filter_congr_decidable _ _ _

@[simp, grind =]
lemma regNumRef_apply [Fintype ι] [DecidableEq V] (part : ι → V) (x y : ι → ℝ) (b : ℝ) (v : V) :
    regNumRef part x y b v = ∑ i with part i = v, x i * (y i - b) :=
  regNumRef_def part x y b v

/-- Agent `v`'s local denominator reference value
$\mathsf{r}_2^v = \sum_{i : \mathrm{part}(i) = v} x_i^2$ for the distributed linear regression
problem under dataset partition `part : ι → V`. -/
noncomputable def regDenRef [Fintype ι] (part : ι → V) (x : ι → ℝ) (v : V) : ℝ :=
  let _ := Classical.decEq V
  ∑ i with part i = v, x i ^ 2

/-- Definitional unfolding of `regDenRef` when `[DecidableEq V]` is available. -/
lemma regDenRef_def [Fintype ι] [DecidableEq V] (part : ι → V) (x : ι → ℝ) (v : V) :
    regDenRef part x v = ∑ i with part i = v, x i ^ 2 := by
  dsimp only [regDenRef]; congr 1; exact Finset.filter_congr_decidable _ _ _

@[simp, grind =]
lemma regDenRef_apply [Fintype ι] [DecidableEq V] (part : ι → V) (x : ι → ℝ) (v : V) :
    regDenRef part x v = ∑ i with part i = v, x i ^ 2 :=
  regDenRef_def part x v

/-- Summing the local numerator references `regNumRef` across all agents recovers the global
regression numerator $\sum_i x_i (y_i - b)$. -/
@[simp]
theorem sum_regNumRef [Fintype ι] [Fintype V] (part : ι → V) (x y : ι → ℝ) (b : ℝ) :
    ∑ v : V, regNumRef part x y b v = ∑ i : ι, x i * (y i - b) := by
  classical
  simp_rw [regNumRef_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Summing the local denominator references `regDenRef` across all agents recovers the global
regression denominator $\sum_i x_i^2$. -/
@[simp]
theorem sum_regDenRef [Fintype ι] [Fintype V] (part : ι → V) (x : ι → ℝ) :
    ∑ v : V, regDenRef part x v = ∑ i : ι, x i ^ 2 := by
  classical
  simp_rw [regDenRef_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- When `x ≠ 0`, the consensus average of the local denominator references `regDenRef` is
strictly positive. -/
theorem avg_regDenRef_pos [Fintype ι] [Fintype V] (part : ι → V) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < (∑ v : V, regDenRef part x v) / (Fintype.card V : ℝ) := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx
  have : Nonempty V := ⟨part i₀⟩
  rw [sum_regDenRef]
  exact div_pos (sum_sq_pos_of_ne_zero hx) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Dividing the consensus average of `regNumRef` by the consensus average of `regDenRef`
on a nonempty agent network recovers `linRegOptSlope x y b`. -/
theorem div_avg_regNumRef_regDenRef [Fintype ι] [Fintype V] [Nonempty V] (part : ι → V)
    (x y : ι → ℝ) (b : ℝ) :
    ((∑ v : V, regNumRef part x y b v) / (Fintype.card V : ℝ)) /
        ((∑ v : V, regDenRef part x v) / (Fintype.card V : ℝ)) =
      linRegOptSlope x y b := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_div_div_cancel_right₀ hcard, sum_regNumRef, sum_regDenRef, linRegOptSlope_def]

/-- Distributed consensus slope recovery: for any sequences `η₁, η₂ : ℕ → V → ℝ` converging
agentwise to the averages of `regNumRef` and `regDenRef` (with `x ≠ 0`), every agent's local ratio
estimate `η₁ k v / η₂ k v` converges to `linRegOptSlope x y b`. -/
theorem tendsto_regSlopeEst_of_consensus [Fintype ι] [Fintype V] (part : ι → V) {x : ι → ℝ}
    (hx : x ≠ 0) (y : ι → ℝ) (b : ℝ) {η₁ η₂ : ℕ → V → ℝ}
    (hη₁ : ∀ u : V, Tendsto (fun k ↦ η₁ k u) atTop
      (𝓝 ((∑ w : V, regNumRef part x y b w) / (Fintype.card V : ℝ))))
    (hη₂ : ∀ u : V, Tendsto (fun k ↦ η₂ k u) atTop
      (𝓝 ((∑ w : V, regDenRef part x w) / (Fintype.card V : ℝ))))
    (v : V) :
    Tendsto (fun k ↦ η₁ k v / η₂ k v) atTop (𝓝 (linRegOptSlope x y b)) := by
  have : Nonempty V := ⟨v⟩
  rw [← div_avg_regNumRef_regDenRef part x y b]
  exact (hη₁ v).div (hη₂ v) (avg_regDenRef_pos part hx).ne'

/-- Logarithmic sum-of-squared slope estimation error
$e(k) = \log \sum_{v \in \mathcal{V}} (\hat{a}_v - a)^2$. -/
noncomputable def regLogError [Fintype V] (a : ℝ) (aHat : V → ℝ) : ℝ :=
  Real.log (∑ v : V, (aHat v - a) ^ 2)

/-- Definitional unfolding of `regLogError`. -/
lemma regLogError_def [Fintype V] (a : ℝ) (aHat : V → ℝ) :
    regLogError a aHat = Real.log (∑ v : V, (aHat v - a) ^ 2) := by rw [regLogError]

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      simpa using (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_sq_sub_zero [Fintype V] {a : ℝ} {aHat : ℕ → V → ℝ}
    (ha : ∀ v : V, Tendsto (fun k ↦ aHat k v) atTop (𝓝 a)) :
    Tendsto (fun k ↦ ∑ v : V, (aHat k v - a) ^ 2) atTop (𝓝 0) :=
  tendsto_finset_sum_zero Finset.univ fun v _ ↦ by simpa using ((ha v).sub_const a).pow 2

private lemma eventually_sum_sq_sub_pos [Fintype V] {a : ℝ} {aHat : ℕ → V → ℝ}
    (hne : ∀ᶠ k in atTop, ∃ v : V, aHat k v ≠ a) :
    ∀ᶠ k in atTop, 0 < ∑ v : V, (aHat k v - a) ^ 2 :=
  hne.mono fun _ ⟨v₀, hv₀⟩ ↦
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hv₀)⟩

/-- When every agent's estimate `aHat k v` converges to `a` and at least one agent's estimate
remains distinct from `a` eventually, `Real.exp (regLogError a (aHat k))` converges to `0`. -/
theorem tendsto_exp_regLogError_zero [Fintype V] {a : ℝ} {aHat : ℕ → V → ℝ}
    (ha : ∀ v : V, Tendsto (fun k ↦ aHat k v) atTop (𝓝 a))
    (hne : ∀ᶠ k in atTop, ∃ v : V, aHat k v ≠ a) :
    Tendsto (fun k ↦ Real.exp (regLogError a (aHat k))) atTop (𝓝 0) := by
  have heq : (fun k ↦ ∑ v : V, (aHat k v - a) ^ 2) =ᶠ[atTop]
      fun k ↦ Real.exp (regLogError a (aHat k)) :=
    (eventually_sum_sq_sub_pos hne).mono fun k hk ↦ by
      dsimp only
      rw [regLogError_def, Real.exp_log hk]
  exact (tendsto_sum_sq_sub_zero ha).congr' heq

/-- Under the same assumptions (`aHat k v → a` for all `v` and eventually `∃ v, aHat k v ≠ a`),
the logarithmic error trajectory `regLogError a (aHat k)` diverges to `-∞` (`atBot`). -/
theorem tendsto_regLogError_atBot [Fintype V] {a : ℝ} {aHat : ℕ → V → ℝ}
    (ha : ∀ v : V, Tendsto (fun k ↦ aHat k v) atTop (𝓝 a))
    (hne : ∀ᶠ k in atTop, ∃ v : V, aHat k v ≠ a) :
    Tendsto (fun k ↦ regLogError a (aHat k)) atTop atBot := by
  have hnhds : Tendsto (fun k ↦ ∑ v : V, (aHat k v - a) ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_sum_sq_sub_zero ha, eventually_sum_sq_sub_pos hne⟩
  exact Real.tendsto_log_nhdsGT_zero.comp hnhds

end DistributedConsensusRegression

/-! ### 4. Concrete 50-Point 5-Agent Witness over `figOneGraph` -/

/-- Contiguous 10-point-per-agent partition of a 50-point dataset across the 5 agents of
`figOneGraph`, mapping `i : Fin 50` to agent `⟨i.1 / 10, _⟩ : Fin 5`. -/
def figOneDataPartition (i : Fin 50) : Fin 5 :=
  ⟨i.1 / 10, by omega⟩

/-- Definitional unfolding of `figOneDataPartition`. -/
lemma figOneDataPartition_def (i : Fin 50) :
    figOneDataPartition i = ⟨i.1 / 10, by omega⟩ := by rw [figOneDataPartition]

@[simp, grind =]
lemma val_figOneDataPartition (i : Fin 50) :
    (figOneDataPartition i).1 = i.1 / 10 := by rw [figOneDataPartition]

/-- Every agent `v : Fin 5` in `figOneGraph` is assigned exactly `10` data points by
`figOneDataPartition`. -/
theorem card_filter_figOneDataPartition (v : Fin 5) :
    ({i : Fin 50 | figOneDataPartition i = v} : Finset (Fin 50)).card = 10 := by
  fin_cases v <;> decide

private lemma sum_filter_figOneDataPartition (f : Fin 50 → ℝ) (v : Fin 5) :
    (∑ i with figOneDataPartition i = v, f i) =
      ∑ j : Fin 10, f ⟨10 * v.1 + j.1, by omega⟩ := by
  symm
  refine Finset.sum_nbij (fun j : Fin 10 ↦ (⟨10 * v.1 + j.1, by omega⟩ : Fin 50))
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, val_figOneDataPartition]
    omega
  · simp only [Fin.ext_iff] at h ⊢
    omega
  · have hiv : i.1 / 10 = v.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1 % 10, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- Explicit 10-point contiguous block evaluation of agent `v`'s numerator reference `regNumRef`
under `figOneDataPartition`. -/
theorem regNumRef_figOneDataPartition (x y : Fin 50 → ℝ) (b : ℝ) (v : Fin 5) :
    regNumRef figOneDataPartition x y b v =
      ∑ j : Fin 10,
        x ⟨10 * v.1 + j.1, by omega⟩ * (y ⟨10 * v.1 + j.1, by omega⟩ - b) := by
  rw [regNumRef_def, sum_filter_figOneDataPartition]

/-- Explicit 10-point contiguous block evaluation of agent `v`'s denominator reference `regDenRef`
under `figOneDataPartition`. -/
theorem regDenRef_figOneDataPartition (x : Fin 50 → ℝ) (v : Fin 5) :
    regDenRef figOneDataPartition x v =
      ∑ j : Fin 10, x ⟨10 * v.1 + j.1, by omega⟩ ^ 2 := by
  rw [regDenRef_def, sum_filter_figOneDataPartition]

/-- Ratio of the 5-agent averages under `figOneDataPartition` equals `linRegOptSlope x y b`. -/
theorem div_avg_figOneDataPartition (x y : Fin 50 → ℝ) (b : ℝ) :
    ((∑ v : Fin 5, regNumRef figOneDataPartition x y b v) / 5) /
        ((∑ v : Fin 5, regDenRef figOneDataPartition x v) / 5) =
      linRegOptSlope x y b := by
  simpa using div_avg_regNumRef_regDenRef figOneDataPartition x y b

/-- Consensus slope recovery for the 50-point 5-agent partition `figOneDataPartition`. -/
theorem tendsto_regSlopeEst_figOneDataPartition {x : Fin 50 → ℝ} (hx : x ≠ 0) (y : Fin 50 → ℝ)
    (b : ℝ) {η₁ η₂ : ℕ → Fin 5 → ℝ}
    (hη₁ : ∀ u : Fin 5, Tendsto (fun k ↦ η₁ k u) atTop
      (𝓝 ((∑ w : Fin 5, regNumRef figOneDataPartition x y b w) / 5)))
    (hη₂ : ∀ u : Fin 5, Tendsto (fun k ↦ η₂ k u) atTop
      (𝓝 ((∑ w : Fin 5, regDenRef figOneDataPartition x w) / 5)))
    (v : Fin 5) :
    Tendsto (fun k ↦ η₁ k v / η₂ k v) atTop (𝓝 (linRegOptSlope x y b)) := by
  have h1 : ∀ u : Fin 5, Tendsto (fun k ↦ η₁ k u) atTop
      (𝓝 ((∑ w : Fin 5, regNumRef figOneDataPartition x y b w) / (Fintype.card (Fin 5) : ℝ))) := by
    simpa using hη₁
  have h2 : ∀ u : Fin 5, Tendsto (fun k ↦ η₂ k u) atTop
      (𝓝 ((∑ w : Fin 5, regDenRef figOneDataPartition x w) / (Fintype.card (Fin 5) : ℝ))) := by
    simpa using hη₂
  exact tendsto_regSlopeEst_of_consensus figOneDataPartition hx y b h1 h2 v

private lemma pow_one_sub_smul_outLaplacian_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {u : V → ℝ} {μ : ℝ} (heig : A.outLaplacian *ᵥ u = μ • u) (δ : ℝ) :
    ∀ k : ℕ, ((1 - δ • A.outLaplacian) ^ k) *ᵥ u = ((1 - δ * μ) ^ k) • u
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', ← Matrix.mulVec_mulVec,
        pow_one_sub_smul_outLaplacian_mulVec heig δ k, Matrix.mulVec_smul,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig, smul_smul]
      ext v
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring

private lemma tendsto_outLaplacian_consensus_avg {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ0 : 0 < δ)
    (hδmax : δ < 2 / lapLambdaMax A) (r : V → ℝ) (v : V) :
    Tendsto (fun k : ℕ ↦ (((1 - δ • A.outLaplacian) ^ k) *ᵥ r) v) atTop
      (𝓝 ((∑ w : V, r w) / (Fintype.card V : ℝ))) := by
  let b := consensusEigenbasis A hA
  have hexp := consensusEigenbasis_expansion A hA r
  have hstep : ∀ k : ℕ,
      (((1 - δ • A.outLaplacian) ^ k) *ᵥ r) v =
        (∑ w : V, r w) / (Fintype.card V : ℝ) +
          ∑ i : Fin (Fintype.card V - 1),
            (r ⬝ᵥ ⇑(b ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) *
              b ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ v *
                (1 - δ * ascOutLapEigenvalues A ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ k := by
    intro k
    let W := (1 - δ • A.outLaplacian) ^ k
    conv_lhs => rw [hexp]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have h0eig := outLaplacian_mulVec_consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩
    rw [ascOutLapEigenvalues_zero hA] at h0eig
    have hW0 := pow_one_sub_smul_outLaplacian_mulVec h0eig δ k
    simp only [mul_zero, sub_zero, one_pow, one_smul] at hW0
    have hmode0 :
        ((r ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩)) •
            (W *ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩))) v =
          (∑ w : V, r w) / (Fintype.card V : ℝ) := by
      rw [hW0, Pi.smul_apply, smul_eq_mul, consensusEigenbasis_zero_apply A hA v,
        ← div_eq_mul_inv, dotProduct_consensusEigenbasis_zero A hA r]
    rw [Pi.add_apply, hmode0]
    congr 1
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let idx : Fin (Fintype.card V) := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    rw [Matrix.mulVec_smul,
      pow_one_sub_smul_outLaplacian_mulVec (outLaplacian_mulVec_consensusEigenbasis A hA idx) δ k,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hstep]
  have hsum0 : Tendsto (fun k : ℕ ↦
      ∑ i : Fin (Fintype.card V - 1),
        (r ⬝ᵥ ⇑(b ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) *
          b ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ v *
            (1 - δ * ascOutLapEigenvalues A ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ k)
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
      let idx : Fin (Fintype.card V) := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      have ⟨hlo, hhi⟩ := ascOutLapEigenvalues_mem_Icc A (i := idx) (by simp [idx])
      have hlam2 : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
      have hlam_pos : 0 < ascOutLapEigenvalues A idx := lt_of_lt_of_le hlam2 hlo
      have hmax_pos : 0 < lapLambdaMax A := lt_of_lt_of_le hlam2 (lapLambdaTwo_le_lapLambdaMax A)
      have hδlam_lt_two : δ * ascOutLapEigenvalues A idx < 2 := by
        have h1 : δ * lapLambdaMax A < 2 := (lt_div_iff₀ hmax_pos).mp hδmax
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi hδ0.le) h1
      have habs : |1 - δ * ascOutLapEigenvalues A idx| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith, by nlinarith⟩
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul
        ((r ⬝ᵥ ⇑(b idx)) * b idx v)
  simpa using tendsto_const_nhds.add hsum0

/-- End-to-end distributed linear regression over `figOneGraph`: for any 50-point dataset
`x, y : Fin 50 → ℝ` with `x ≠ 0`, fixed intercept `b : ℝ`, and admissible consensus step size
`0 < δ < 2 / 5` (matching `2 / lapLambdaMax (figOneGraph.adjMatrix ℝ)`), running two parallel
Laplacian consensus iterations `η(k) = (1 - δ • figOneGraph.lapMatrix ℝ)^k *ᵥ r` initialized at
`regNumRef` and `regDenRef` under `figOneDataPartition` drives every agent's local slope estimate
`η₁ k v / η₂ k v` to `linRegOptSlope x y b`. -/
theorem tendsto_laplacianConsensus_regSlopeEst_figOneGraph {x : Fin 50 → ℝ} (hx : x ≠ 0)
    (y : Fin 50 → ℝ) (b : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ5 : δ < 2 / 5) (v : Fin 5) :
    Tendsto
      (fun k : ℕ ↦
        ((((1 - δ • figOneGraph.lapMatrix ℝ) ^ k) *ᵥ
            regNumRef figOneDataPartition x y b) v) /
          ((((1 - δ • figOneGraph.lapMatrix ℝ) ^ k) *ᵥ
            regDenRef figOneDataPartition x) v))
      atTop (𝓝 (linRegOptSlope x y b)) := by
  have hδmax : δ < 2 / lapLambdaMax (figOneGraph.adjMatrix ℝ) := by
    rwa [lapLambdaMax_figOneGraph]
  have hlap : figOneGraph.lapMatrix ℝ = (figOneGraph.adjMatrix ℝ).outLaplacian :=
    (figOneGraph.outLaplacian_adjMatrix (R := ℝ)).symm
  rw [hlap]
  refine tendsto_regSlopeEst_figOneDataPartition hx y b (fun u ↦ ?_) (fun u ↦ ?_) v
  · simpa using tendsto_outLaplacian_consensus_avg isUndirectedConnectedGraph_figOneGraph hδ0 hδmax
      (regNumRef figOneDataPartition x y b) u
  · simpa using tendsto_outLaplacian_consensus_avg isUndirectedConnectedGraph_figOneGraph hδ0 hδmax
      (regDenRef figOneDataPartition x) u

/-- Concrete non-degenerate 50-point, 5-agent regression witness over `figOneGraph` with fixed
intercept `b = 4267 / 1000` (`4.267`) and consensus step size `δ = 1 / 5`: exhibits a 50-state
feature vector `x ≠ 0` and response vector `y` whose unique optimal slope is `3 / 2`, with 10 points
per agent and convergent Laplacian consensus slope estimates at every agent. -/
theorem exists_figOneGraph_linReg_witness :
    ∃ (x y : Fin 50 → ℝ),
      x ≠ 0 ∧
      (∀ v : Fin 5, ({i : Fin 50 | figOneDataPartition i = v} : Finset (Fin 50)).card = 10) ∧
      linRegOptSlope x y (4267 / 1000) = 3 / 2 ∧
      IsMinOn (linRegLoss x y (4267 / 1000)) Set.univ (3 / 2) ∧
      (∀ v : Fin 5,
        Tendsto
          (fun k : ℕ ↦
            ((((1 - (1 / 5 : ℝ) • figOneGraph.lapMatrix ℝ) ^ k) *ᵥ
                regNumRef figOneDataPartition x y (4267 / 1000)) v) /
              ((((1 - (1 / 5 : ℝ) • figOneGraph.lapMatrix ℝ) ^ k) *ᵥ
                regDenRef figOneDataPartition x) v))
          atTop (𝓝 (3 / 2 : ℝ))) := by
  let b₀ : ℝ := 4267 / 1000
  let x : Fin 50 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let y : Fin 50 → ℝ := fun i ↦ (3 / 2 : ℝ) * x i + b₀
  have hx : x ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [x] at h
  have hS : (∑ i : Fin 50, x i ^ 2) ≠ 0 :=
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0, by simp [x]⟩).ne'
  have hslope : linRegOptSlope x y b₀ = 3 / 2 := by
    rw [linRegOptSlope_def]
    have hnum : ∑ i : Fin 50, x i * (y i - b₀) = (3 / 2 : ℝ) * ∑ i : Fin 50, x i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [y]; ring
    rw [hnum, mul_div_cancel_right₀ _ hS]
  refine ⟨x, y, hx, card_filter_figOneDataPartition, hslope,
    hslope ▸ isMinOn_linRegOptSlope x y b₀ Set.univ, fun v ↦ ?_⟩
  rw [← hslope]
  exact tendsto_laplacianConsensus_regSlopeEst_figOneGraph hx y b₀ (by norm_num) (by norm_num) v

end Papers.arxiv_2206_09916
