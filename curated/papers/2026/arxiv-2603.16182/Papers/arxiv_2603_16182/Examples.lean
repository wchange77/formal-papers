module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangzhou Chen, Lanhao Zhao, "Decentralized
   design of consensus protocols with minimal communication links based on directed spanning
   tree", arXiv:2603.16182, https://arxiv.org/abs/2603.16182. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16182.Defs
public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Analysis.Matrix.BlockTriangularHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Numerical Examples of Decentralized DST-Based Consensus Protocol Design

This module formalizes Section 4 (`ccdc.tex:292-435`: Numerical Examples 1 and 2) of Chen and Zhao
(`arXiv:2603.16182`), verifying the directed spanning tree structures, diagonal block Hurwitz
stability conditions, and closed-loop asymptotic state consensus for both benchmark multi-agent
oscillator networks:

1. **Example 1 (`ccdc.tex:295-350`)**: A 4-agent harmonic oscillator network with directed spanning
   tree arcs `3 → 2`, `2 → 1`, `2 → 0` (0-indexed `Fin 4`, corresponding to `(4,3), (3,2), (3,1)`
   in 1-indexed notation) rooted at agent `3` (`w_{3,j} = 0`), stabilized via decentralized
   diagonal gains `K_0 = [1.5, 0.5]`, `K_1 = [4, 0]`, `K_2 = [2.625, 0.375]`, `K_3 = [0, 0]`.
2. **Example 2 (`ccdc.tex:354-434`)**: A 6-agent harmonic oscillator network with directed spanning
   tree arcs `5 → 4`, `5 → 3`, `3 → 2`, `4 → 1`, `4 → 0` (0-indexed `Fin 6`, corresponding to
   `(6,5), (6,4), (4,3), (5,2), (5,1)`) rooted at agent `5`, both with the return link `(0, 5)`
   (`w_{5,0} = 1`, `K_5 = [1, 0]`) and without the return link (`w_{5,0} = 0`, `K_5 = [0, 0]`).

## Main declarations

- `Papers.arxiv_2603_16182.oscillatorA`, `Papers.arxiv_2603_16182.oscillatorB`,
  `Papers.arxiv_2603_16182.rowGain2`,
  `Papers.arxiv_2603_16182.isHurwitzStable_oscillatorA_sub_B_mul_rowGain2`: shared 2-state
  harmonic oscillator dynamics `(A, B)` and Routh–Hurwitz criterion for `A - B [k₁, k₂]`.
- `Papers.arxiv_2603_16182.example1W`, `Papers.arxiv_2603_16182.example1DstWeights`,
  `Papers.arxiv_2603_16182.example1Tree`,
  `Papers.arxiv_2603_16182.example1_isDirectedSpanningTree`,
  `Papers.arxiv_2603_16182.example1Gain`,
  `Papers.arxiv_2603_16182.example1_diagonalBlocks_isHurwitzStable`,
  `Papers.arxiv_2603_16182.example1_isAsymptoticConsensus`: Example 1 topology, gains, diagonal
  Hurwitz stability, and closed-loop asymptotic consensus.
- `Papers.arxiv_2603_16182.example2MinimalW`, `Papers.arxiv_2603_16182.example2DstOnlyW`,
  `Papers.arxiv_2603_16182.example2Tree`,
  `Papers.arxiv_2603_16182.example2_isDirectedSpanningTree`,
  `Papers.arxiv_2603_16182.example2Gain`, `Papers.arxiv_2603_16182.example2GainZeroRoot`,
  `Papers.arxiv_2603_16182.example2_diagonalBlocks_isHurwitzStable`,
  `Papers.arxiv_2603_16182.example2_isAsymptoticConsensus`,
  `Papers.arxiv_2603_16182.example2_zeroRoot_isAsymptoticConsensus`: Example 2 minimal-link and
  root-decoupled topologies, gains, diagonal block Hurwitz stability, and closed-loop asymptotic
  consensus.

## Source correspondence

- `ccdc.tex`, Section 4 (`ccdc.tex:292-435`):
  - Shared oscillator plant (`ccdc.tex:297-304`, `356-363`): `oscillatorA`, `oscillatorB`,
    `rowGain2`, `isHurwitzStable_oscillatorA_sub_B_mul_rowGain2`.
  - Numerical Example 1 (`ccdc.tex:295-350`): `example1W`, `example1DstWeights`, `example1Tree`,
    `example1_isDirectedSpanningTree`, `example1W_isDirectedSpanningTree`, `example1Gain`,
    `example1_diagonalBlocks_isHurwitzStable`, `example1_isAsymptoticConsensus`.
  - Numerical Example 2 (`ccdc.tex:354-434`): `example2MinimalW`, `example2DstOnlyW`,
    `example2Tree`, `example2_isDirectedSpanningTree`, `example2DstOnly_isDirectedSpanningTree`,
    `example2Gain`, `example2GainZeroRoot`, `example2_diagonalBlocks_isHurwitzStable`,
    `example2_isAsymptoticConsensus`, `example2_zeroRoot_isAsymptoticConsensus`.

## Formalization Notes

None in Section 4 (Numerical Examples 1 and 2); all proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_16182

open Filter Matrix Polynomial
open scoped Topology

section SharedOscillator

/-- Shared agent state matrix `A = [[0, 1], [-1, 0]]` in Examples 1 and 2 (`ccdc.tex:297-300`,
`356-359`). -/
@[expose] def oscillatorA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

theorem oscillatorA_def :
    oscillatorA = !![(0 : ℝ), 1; -1, 0] :=
  rfl

@[simp]
theorem oscillatorA_apply (i j : Fin 2) :
    oscillatorA i j = (!![(0 : ℝ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  rfl

/-- Shared agent input matrix `B = [[1], [1]]` in Examples 1 and 2 (`ccdc.tex:300-303`,
`359-362`). -/
@[expose] def oscillatorB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![1; 1]

theorem oscillatorB_def :
    oscillatorB = !![(1 : ℝ); 1] :=
  rfl

@[simp]
theorem oscillatorB_apply (i : Fin 2) (j : Fin 1) :
    oscillatorB i j = (!![(1 : ℝ); 1] : Matrix (Fin 2) (Fin 1) ℝ) i j :=
  rfl

/-- Row feedback gain matrix `K = [k₁, k₂] ∈ ℝ^{1 × 2}` for a 2-state single-input agent. -/
@[expose] def rowGain2 (k₁ k₂ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![k₁, k₂]

theorem rowGain2_def (k₁ k₂ : ℝ) :
    rowGain2 k₁ k₂ = !![k₁, k₂] :=
  rfl

@[simp]
theorem rowGain2_apply (k₁ k₂ : ℝ) (i : Fin 1) (j : Fin 2) :
    rowGain2 k₁ k₂ i j = (!![k₁, k₂] : Matrix (Fin 1) (Fin 2) ℝ) i j :=
  rfl

private theorem oscillatorA_sub_B_mul_rowGain2_eq (k₁ k₂ : ℝ) :
    oscillatorA - oscillatorB * rowGain2 k₁ k₂ = !![-k₁, 1 - k₂; -1 - k₁, -k₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oscillatorA, oscillatorB, rowGain2]

private theorem oscillatorA_sub_B_mul_rowGain2_trace (k₁ k₂ : ℝ) :
    (oscillatorA - oscillatorB * rowGain2 k₁ k₂).trace = -(k₁ + k₂) := by
  rw [oscillatorA_sub_B_mul_rowGain2_eq]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

private theorem oscillatorA_sub_B_mul_rowGain2_det (k₁ k₂ : ℝ) :
    (oscillatorA - oscillatorB * rowGain2 k₁ k₂).det = 1 + k₁ - k₂ := by
  rw [oscillatorA_sub_B_mul_rowGain2_eq, Matrix.det_fin_two]
  simp
  ring

/-- Routh–Hurwitz stability criterion for the closed-loop single-agent oscillator matrix
`A - B [k₁, k₂] = [[-k₁, 1 - k₂], [-1 - k₁, -k₂]]`: it is Hurwitz stable whenever
`0 < k₁ + k₂` (negative trace) and `0 < 1 + k₁ - k₂` (positive determinant). -/
theorem isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (k₁ k₂ : ℝ)
    (hsum : 0 < k₁ + k₂) (hdet : 0 < 1 + k₁ - k₂) :
    (oscillatorA - oscillatorB * rowGain2 k₁ k₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, oscillatorA_sub_B_mul_rowGain2_trace,
    oscillatorA_sub_B_mul_rowGain2_det]
  exact ⟨by linarith, hdet⟩

private theorem oscillatorA_sub_B_mul_rowGain2_sub_B_mul_rowGain2
    (k₁ k₂ l₁ l₂ : ℝ) :
    oscillatorA - oscillatorB * rowGain2 k₁ k₂ - oscillatorB * rowGain2 l₁ l₂ =
      oscillatorA - oscillatorB * rowGain2 (k₁ + l₁) (k₂ + l₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oscillatorA, oscillatorB, rowGain2] <;> ring

private theorem isAsymptoticConsensus_of_edgeMatrix
    {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r)
    {K : V → Matrix (Fin 1) (Fin 2) ℝ}
    (M : Matrix (NonRoot r × Fin 2) (NonRoot r × Fin 2) ℝ)
    (hM : M.IsHurwitzStable)
    (hderiv : ∀ (x : ℝ → V → (Fin 2 → ℝ)),
      IsClosedLoopTrajectory oscillatorA oscillatorB W K x →
      ∀ (e : NonRoot r) (a : Fin 2) (t : ℝ),
        HasDerivAt (fun s ↦ x s (hT.parent e) a - x s e.1 a)
          ((M *ᵥ flattenEdgeState (fundamentalEdgeState hT (x t))) (e, a)) t) :
    IsAsymptoticConsensus oscillatorA oscillatorB W K := by
  rw [isAsymptoticConsensus_iff]
  intro x hx i j
  have hy_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ flattenEdgeState (fundamentalEdgeState hT (x s)))
        (M *ᵥ flattenEdgeState (fundamentalEdgeState hT (x t))) t := by
    intro t
    rw [hasDerivAt_pi]
    rintro ⟨e, a⟩
    exact hderiv x hx e a t
  have hy_tendsto :
      Tendsto (fun t ↦ flattenEdgeState (fundamentalEdgeState hT (x t))) atTop (𝓝 0) :=
    hM.tendsto_atTop_zero hy_deriv
  have hsum : (fun t ↦ x t i - x t j) =
      fun t ↦ ∑ e : NonRoot r, edgeRepCoeff hT i j e • fundamentalEdgeState hT (x t) e :=
    funext fun t ↦ edgeState_eq_sum_fundamentalEdgeState hT (x t) i j
  rw [hsum, tendsto_pi_nhds]
  intro a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfin : ∀ s : Finset (NonRoot r),
      Tendsto (fun t ↦ ∑ e ∈ s, edgeRepCoeff hT i j e * fundamentalEdgeState hT (x t) e a)
        atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      simp_rw [Finset.sum_insert he]
      have he_tendsto : Tendsto (fun t ↦ fundamentalEdgeState hT (x t) e a) atTop (𝓝 0) :=
        (tendsto_pi_nhds.mp hy_tendsto) (e, a)
      simpa using (he_tendsto.const_mul (edgeRepCoeff hT i j e)).add ih
  exact hfin Finset.univ

end SharedOscillator

section Example1

/-- Original 4-agent weighted adjacency matrix `W` in Numerical Example 1 (`ccdc.tex:307-312`). -/
@[expose] def example1W : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, 0;
     1, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

theorem example1W_def :
    example1W = !![(0 : ℝ), 1, 1, 0; 1, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] :=
  rfl

@[simp]
theorem example1W_apply (i j : Fin 4) :
    example1W i j =
      (!![(0 : ℝ), 1, 1, 0; 1, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j :=
  rfl

/-- Minimal DST-restricted communication weight matrix `W_T` in Example 1 (`ccdc.tex:314`),
retaining only the directed spanning tree edges `(3, 2)`, `(2, 1)`, and `(2, 0)`. -/
@[expose] def example1DstWeights : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

theorem example1DstWeights_def :
    example1DstWeights = !![(0 : ℝ), 0, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] :=
  rfl

@[simp]
theorem example1DstWeights_apply (i j : Fin 4) :
    example1DstWeights i j =
      (!![(0 : ℝ), 0, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j :=
  rfl

/-- Directed spanning tree `T` for Example 1 (`ccdc.tex:314`) with root `3` and directed arcs
`3 → 2`, `2 → 1`, `2 → 0` (0-indexed `Fin 4` corresponding to `(4,3), (3,2), (3,1)`). -/
@[expose] def example1Tree : Digraph (Fin 4) where
  Adj u v := (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 0)

@[simp]
theorem example1Tree_adj (u v : Fin 4) :
    example1Tree.Adj u v ↔ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 0) :=
  Iff.rfl

private def example1Parent : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 2
  | 2 => 3
  | 3 => 3

private theorem example1Tree_isStrictRootedInTree_reverse :
    example1Tree.reverse.IsStrictRootedInTree 3 := by
  refine Digraph.isStrictRootedInTree_of_parentMap example1Tree.reverse 3 example1Parent
    (fun v : Fin 4 ↦ 3 - v.1) ?_ ?_
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [Digraph.reverse_adj, example1Tree, example1Parent]
  · intro u hu
    rcases u with ⟨_ | _ | _ | _ | u, hu4⟩
    · simp [example1Parent]
    · simp [example1Parent]
    · simp [example1Parent]
    · exact absurd rfl hu
    · omega

/-- `example1Tree` rooted at `3` is a directed spanning tree of `example1DstWeights`. -/
theorem example1_isDirectedSpanningTree :
    IsDirectedSpanningTree example1DstWeights example1Tree 3 := by
  rw [isDirectedSpanningTree_iff]
  refine ⟨?_, example1Tree_isStrictRootedInTree_reverse⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [example1Tree, example1DstWeights]

/-- `example1Tree` rooted at `3` is also a directed spanning tree of the full graph `example1W`. -/
theorem example1W_isDirectedSpanningTree :
    IsDirectedSpanningTree example1W example1Tree 3 := by
  rw [isDirectedSpanningTree_iff]
  refine ⟨?_, example1Tree_isStrictRootedInTree_reverse⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [example1Tree, example1W]

/-- Decentralized feedback gain matrices `K_0, K_1, K_2, K_3` selected in Example 1
(`ccdc.tex:322-328`): `K_0 = [1.5, 0.5]`, `K_1 = [4, 0]`, `K_2 = [2.625, 0.375]`, `K_3 = [0, 0]`. -/
@[expose] noncomputable def example1Gain : Fin 4 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => rowGain2 (3 / 2) (1 / 2)
  | 1 => rowGain2 4 0
  | 2 => rowGain2 (21 / 8) (3 / 8)
  | 3 => rowGain2 0 0

@[simp]
theorem example1Gain_zero : example1Gain 0 = rowGain2 (3 / 2) (1 / 2) := rfl

@[simp]
theorem example1Gain_one : example1Gain 1 = rowGain2 4 0 := rfl

@[simp]
theorem example1Gain_two : example1Gain 2 = rowGain2 (21 / 8) (3 / 8) := rfl

@[simp]
theorem example1Gain_three : example1Gain 3 = rowGain2 0 0 := rfl

/-- All three diagonal blocks `A - B K_0`, `A - B K_1`, `A - B K_2` in Example 1
(`ccdc.tex:332-334`) are Hurwitz stable. -/
theorem example1_diagonalBlocks_isHurwitzStable :
    (oscillatorA - oscillatorB * example1Gain 0).IsHurwitzStable ∧
      (oscillatorA - oscillatorB * example1Gain 1).IsHurwitzStable ∧
      (oscillatorA - oscillatorB * example1Gain 2).IsHurwitzStable := by
  refine ⟨?_, ?_, ?_⟩
  · exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (3 / 2) (1 / 2)
      (by norm_num) (by norm_num)
  · exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 4 0
      (by norm_num) (by norm_num)
  · exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (21 / 8) (3 / 8)
      (by norm_num) (by norm_num)

private lemma example1_parent_eq (e : NonRoot (3 : Fin 4)) :
    example1_isDirectedSpanningTree.parent e = example1Parent e.1 := by
  symm
  apply example1_isDirectedSpanningTree.eq_parent_of_adj
  rcases e with ⟨⟨_ | _ | _ | _ | v, hv4⟩, hv⟩
  · simp [example1Tree, example1Parent]
  · simp [example1Tree, example1Parent]
  · simp [example1Tree, example1Parent]
  · exact absurd rfl hv
  · omega

private noncomputable def example1EdgeMatrix :
    Matrix (NonRoot (3 : Fin 4) × Fin 2) (NonRoot (3 : Fin 4) × Fin 2) ℝ :=
  Matrix.of fun (ea₁ ea₂ : NonRoot (3 : Fin 4) × Fin 2) ↦
    (if ea₁.1 = ea₂.1 then
      (oscillatorA - oscillatorB * example1Gain ea₁.1.1) ea₁.2 ea₂.2
    else 0) +
      (if ea₂.1.1 = example1Parent ea₁.1.1 then
        (oscillatorB * example1Gain (example1Parent ea₁.1.1)) ea₁.2 ea₂.2
      else 0)

private lemma sum_nonRoot_finFour (f : NonRoot (3 : Fin 4) → ℝ) :
    (∑ e : NonRoot (3 : Fin 4), f e) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  have huniv : (Finset.univ : Finset (NonRoot (3 : Fin 4))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨⟨_ | _ | _ | _ | v, hv4⟩, hv⟩
    all_goals first | omega | exact absurd rfl hv | simp_all
  rw [huniv]
  simp [add_assoc]

private lemma example1_closedLoop_hasDerivAt
    (x : ℝ → Fin 4 → (Fin 2 → ℝ))
    (hx : IsClosedLoopTrajectory oscillatorA oscillatorB example1DstWeights example1Gain x)
    (e : NonRoot (3 : Fin 4)) (a : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ x s (example1_isDirectedSpanningTree.parent e) a - x s e.1 a)
      ((example1EdgeMatrix *ᵥ flattenEdgeState
        (fundamentalEdgeState example1_isDirectedSpanningTree (x t))) (e, a)) t := by
  have hcl := isClosedLoopTrajectory_iff.mp hx
  have hp := (hasDerivAt_pi.mp (hcl t (example1_isDirectedSpanningTree.parent e))) a
  have hc := (hasDerivAt_pi.mp (hcl t e.1)) a
  convert hp.sub hc using 1
  simp only [example1EdgeMatrix, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
    flattenEdgeState_apply, fundamentalEdgeState_apply, example1_parent_eq,
    distributedControl_apply, neighborInfo_apply, sum_nonRoot_finFour, Fin.sum_univ_four,
    Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Subtype.ext_iff]
  rcases e with ⟨⟨_ | _ | _ | _ | v, hv4⟩, hv⟩
  · fin_cases a <;>
      simp [example1Parent, example1DstWeights, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example1Parent, example1DstWeights, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example1Parent, example1DstWeights, oscillatorA, oscillatorB, rowGain2] <;> ring
  · exact absurd rfl hv
  · omega

private def example1FiberEquiv (k : NonRoot (3 : Fin 4)) :
    Fin 2 ≃ { ea : NonRoot (3 : Fin 4) × Fin 2 // ea.1.1 = k.1 } where
  toFun j := ⟨(k, j), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨⟨v, hv⟩, j⟩, he⟩
    dsimp at he
    subst he
    rfl

/-- **Numerical Example 1 Consensus (`ccdc.tex:295-350`)**: Under the DST communication weights
`example1DstWeights` and decentralized gain protocol `example1Gain`, the 4-agent oscillator MAS
achieves asymptotic state consensus. -/
theorem example1_isAsymptoticConsensus :
    IsAsymptoticConsensus oscillatorA oscillatorB example1DstWeights example1Gain := by
  refine isAsymptoticConsensus_of_edgeMatrix example1_isDirectedSpanningTree
    example1EdgeMatrix ?_ example1_closedLoop_hasDerivAt
  let b : NonRoot (3 : Fin 4) × Fin 2 → Fin 4 := fun ea ↦ ea.1.1
  have htri : example1EdgeMatrix.IsUpperBlockTriangularBy b b := by
    rintro ⟨⟨⟨_ | _ | _ | _ | v₁, hv₁4⟩, hv₁⟩, a₁⟩
      ⟨⟨⟨_ | _ | _ | _ | v₂, hv₂4⟩, hv₂⟩, a₂⟩ hlt
    all_goals first
      | omega
      | exact absurd rfl hv₁
      | exact absurd rfl hv₂
      | simp [b, example1EdgeMatrix, example1Parent] at hlt ⊢
  rw [htri.isHurwitzStable_iff]
  intro k
  rcases k with ⟨_ | _ | _ | _ | k, hk4⟩
  · change (example1EdgeMatrix.diagFiberBlock b b 0).IsHurwitzStable
    let e := example1FiberEquiv ⟨0, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example1EdgeMatrix.diagFiberBlock b b 0).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example1Gain 0 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example1FiberEquiv, example1EdgeMatrix, example1Parent]
    rw [hblock]
    exact example1_diagonalBlocks_isHurwitzStable.1
  · change (example1EdgeMatrix.diagFiberBlock b b 1).IsHurwitzStable
    let e := example1FiberEquiv ⟨1, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example1EdgeMatrix.diagFiberBlock b b 1).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example1Gain 1 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example1FiberEquiv, example1EdgeMatrix, example1Parent]
    rw [hblock]
    exact example1_diagonalBlocks_isHurwitzStable.2.1
  · change (example1EdgeMatrix.diagFiberBlock b b 2).IsHurwitzStable
    let e := example1FiberEquiv ⟨2, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example1EdgeMatrix.diagFiberBlock b b 2).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example1Gain 2 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example1FiberEquiv, example1EdgeMatrix, example1Parent]
    rw [hblock]
    exact example1_diagonalBlocks_isHurwitzStable.2.2
  · change (example1EdgeMatrix.diagFiberBlock b b 3).IsHurwitzStable
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have hempty : IsEmpty { ea : NonRoot (3 : Fin 4) × Fin 2 // b ea = 3 } :=
      ⟨fun x ↦ x.1.1.2 x.2⟩
    have hchar : (example1EdgeMatrix.diagFiberBlock b b 3).charpoly = 1 := by
      rw [Matrix.charpoly, Matrix.det_eq_one_of_card_eq_zero Fintype.card_eq_zero]
    rw [hchar, map_one] at hz
    exact absurd hz one_ne_zero
  · omega

end Example1

section Example2

/-- Minimal 6-agent communication weight matrix `W` in Numerical Example 2 (`ccdc.tex:370-371`),
combining the DST arcs `(5, 4), (5, 3), (3, 2), (4, 1), (4, 0)` with the single return edge
`(0, 5)` (`w_{5,0} = 1`, corresponding to `w_{61} = 1`). -/
@[expose] def example2MinimalW : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0]

theorem example2MinimalW_def :
    example2MinimalW =
      !![(0 : ℝ), 0, 0, 0, 1, 0;
         0, 0, 0, 0, 1, 0;
         0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 1;
         0, 0, 0, 0, 0, 1;
         1, 0, 0, 0, 0, 0] :=
  rfl

@[simp]
theorem example2MinimalW_apply (i j : Fin 6) :
    example2MinimalW i j =
      (!![(0 : ℝ), 0, 0, 0, 1, 0;
          0, 0, 0, 0, 1, 0;
          0, 0, 0, 1, 0, 0;
          0, 0, 0, 0, 0, 1;
          0, 0, 0, 0, 0, 1;
          1, 0, 0, 0, 0, 0] : Matrix (Fin 6) (Fin 6) ℝ) i j :=
  rfl

/-- Root-decoupled 6-agent communication weight matrix in Example 2 (`ccdc.tex:417-434`), retaining
only the five DST arcs `(5, 4), (5, 3), (3, 2), (4, 1), (4, 0)` without the return link `(0, 5)`.
-/
@[expose] def example2DstOnlyW : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0]

theorem example2DstOnlyW_def :
    example2DstOnlyW =
      !![(0 : ℝ), 0, 0, 0, 1, 0;
         0, 0, 0, 0, 1, 0;
         0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 1;
         0, 0, 0, 0, 0, 1;
         0, 0, 0, 0, 0, 0] :=
  rfl

@[simp]
theorem example2DstOnlyW_apply (i j : Fin 6) :
    example2DstOnlyW i j =
      (!![(0 : ℝ), 0, 0, 0, 1, 0;
          0, 0, 0, 0, 1, 0;
          0, 0, 0, 1, 0, 0;
          0, 0, 0, 0, 0, 1;
          0, 0, 0, 0, 0, 1;
          0, 0, 0, 0, 0, 0] : Matrix (Fin 6) (Fin 6) ℝ) i j :=
  rfl

/-- Directed spanning tree `T` for Example 2 (`ccdc.tex:370`) with root `5` and directed arcs
`5 → 4`, `5 → 3`, `3 → 2`, `4 → 1`, `4 → 0` (0-indexed `Fin 6` corresponding to
`(6,5), (6,4), (4,3), (5,2), (5,1)`). -/
@[expose] def example2Tree : Digraph (Fin 6) where
  Adj u v :=
    (u = 5 ∧ v = 4) ∨ (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 0)

@[simp]
theorem example2Tree_adj (u v : Fin 6) :
    example2Tree.Adj u v ↔
      (u = 5 ∧ v = 4) ∨ (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 0) :=
  Iff.rfl

private def example2Parent : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 4
  | 2 => 3
  | 3 => 5
  | 4 => 5
  | 5 => 5

private theorem example2Tree_isStrictRootedInTree_reverse :
    example2Tree.reverse.IsStrictRootedInTree 5 := by
  refine Digraph.isStrictRootedInTree_of_parentMap example2Tree.reverse 5 example2Parent
    (fun v : Fin 6 ↦ 5 - v.1) ?_ ?_
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [Digraph.reverse_adj, example2Tree, example2Parent]
  · intro u hu
    rcases u with ⟨_ | _ | _ | _ | _ | _ | u, hu6⟩
    · simp [example2Parent]
    · simp [example2Parent]
    · simp [example2Parent]
    · simp [example2Parent]
    · simp [example2Parent]
    · exact absurd rfl hu
    · omega

/-- `example2Tree` rooted at `5` is a directed spanning tree of `example2MinimalW`. -/
theorem example2_isDirectedSpanningTree :
    IsDirectedSpanningTree example2MinimalW example2Tree 5 := by
  rw [isDirectedSpanningTree_iff]
  refine ⟨?_, example2Tree_isStrictRootedInTree_reverse⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [example2Tree, example2MinimalW]

/-- `example2Tree` rooted at `5` is also a directed spanning tree of `example2DstOnlyW`. -/
theorem example2DstOnly_isDirectedSpanningTree :
    IsDirectedSpanningTree example2DstOnlyW example2Tree 5 := by
  rw [isDirectedSpanningTree_iff]
  refine ⟨?_, example2Tree_isStrictRootedInTree_reverse⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [example2Tree, example2DstOnlyW]

/-- Decentralized feedback gain matrices `K_0, ..., K_5` selected in Example 2
(`ccdc.tex:385-387`, `397-398`): `K_0 = [4, 0]`, `K_1 = [2.625, 0.375]`, `K_2 = [2.5, 0.5]`,
`K_3 = [2.5, 0.5]`, `K_4 = [1.5, 0.5]`, `K_5 = [1, 0]`. -/
@[expose] noncomputable def example2Gain : Fin 6 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => rowGain2 4 0
  | 1 => rowGain2 (21 / 8) (3 / 8)
  | 2 => rowGain2 (5 / 2) (1 / 2)
  | 3 => rowGain2 (5 / 2) (1 / 2)
  | 4 => rowGain2 (3 / 2) (1 / 2)
  | 5 => rowGain2 1 0

@[simp]
theorem example2Gain_zero : example2Gain 0 = rowGain2 4 0 := rfl

@[simp]
theorem example2Gain_one : example2Gain 1 = rowGain2 (21 / 8) (3 / 8) := rfl

@[simp]
theorem example2Gain_two : example2Gain 2 = rowGain2 (5 / 2) (1 / 2) := rfl

@[simp]
theorem example2Gain_three : example2Gain 3 = rowGain2 (5 / 2) (1 / 2) := rfl

@[simp]
theorem example2Gain_four : example2Gain 4 = rowGain2 (3 / 2) (1 / 2) := rfl

@[simp]
theorem example2Gain_five : example2Gain 5 = rowGain2 1 0 := rfl

/-- Decentralized feedback gain matrices in Example 2 with `K_5 = [0, 0]` (`K_6 = 0` in 1-indexed
notation, `ccdc.tex:417-434`). -/
@[expose] noncomputable def example2GainZeroRoot : Fin 6 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => rowGain2 4 0
  | 1 => rowGain2 (21 / 8) (3 / 8)
  | 2 => rowGain2 (5 / 2) (1 / 2)
  | 3 => rowGain2 (5 / 2) (1 / 2)
  | 4 => rowGain2 (3 / 2) (1 / 2)
  | 5 => rowGain2 0 0

@[simp]
theorem example2GainZeroRoot_zero : example2GainZeroRoot 0 = rowGain2 4 0 := rfl

@[simp]
theorem example2GainZeroRoot_one : example2GainZeroRoot 1 = rowGain2 (21 / 8) (3 / 8) := rfl

@[simp]
theorem example2GainZeroRoot_two : example2GainZeroRoot 2 = rowGain2 (5 / 2) (1 / 2) := rfl

@[simp]
theorem example2GainZeroRoot_three : example2GainZeroRoot 3 = rowGain2 (5 / 2) (1 / 2) := rfl

@[simp]
theorem example2GainZeroRoot_four : example2GainZeroRoot 4 = rowGain2 (3 / 2) (1 / 2) := rfl

@[simp]
theorem example2GainZeroRoot_five : example2GainZeroRoot 5 = rowGain2 0 0 := rfl

/-- All diagonal blocks `A - B K_0`, `A - B K_1`, `A - B K_2`, `A - B K_3`, and
`A - B K_4 - B K_5` (`A - B K_5 - B K_6` in `ccdc.tex:373, 391`) in Example 2 are Hurwitz stable. -/
theorem example2_diagonalBlocks_isHurwitzStable :
    (oscillatorA - oscillatorB * example2Gain 0).IsHurwitzStable ∧
      (oscillatorA - oscillatorB * example2Gain 1).IsHurwitzStable ∧
      (oscillatorA - oscillatorB * example2Gain 2).IsHurwitzStable ∧
      (oscillatorA - oscillatorB * example2Gain 3).IsHurwitzStable ∧
      (oscillatorA - oscillatorB * example2Gain 4 -
        oscillatorB * example2Gain 5).IsHurwitzStable := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 4 0
      (by norm_num) (by norm_num)
  · exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (21 / 8) (3 / 8)
      (by norm_num) (by norm_num)
  · exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (5 / 2) (1 / 2)
      (by norm_num) (by norm_num)
  · exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (5 / 2) (1 / 2)
      (by norm_num) (by norm_num)
  · rw [example2Gain_four, example2Gain_five, oscillatorA_sub_B_mul_rowGain2_sub_B_mul_rowGain2]
    exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (3 / 2 + 1) (1 / 2 + 0)
      (by norm_num) (by norm_num)

private lemma example2_parent_eq (e : NonRoot (5 : Fin 6)) :
    example2_isDirectedSpanningTree.parent e = example2Parent e.1 := by
  symm
  apply example2_isDirectedSpanningTree.eq_parent_of_adj
  rcases e with ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · exact absurd rfl hv
  · omega

private lemma example2DstOnly_parent_eq (e : NonRoot (5 : Fin 6)) :
    example2DstOnly_isDirectedSpanningTree.parent e = example2Parent e.1 := by
  symm
  apply example2DstOnly_isDirectedSpanningTree.eq_parent_of_adj
  rcases e with ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · simp [example2Tree, example2Parent]
  · exact absurd rfl hv
  · omega

private noncomputable def example2MinimalEdgeMatrix :
    Matrix (NonRoot (5 : Fin 6) × Fin 2) (NonRoot (5 : Fin 6) × Fin 2) ℝ :=
  Matrix.of fun (ea₁ ea₂ : NonRoot (5 : Fin 6) × Fin 2) ↦
    (if ea₁.1 = ea₂.1 then
      (oscillatorA - oscillatorB * example2Gain ea₁.1.1) ea₁.2 ea₂.2
    else 0) +
      (if ea₁.1.1 = 3 ∨ ea₁.1.1 = 4 then
        (if ea₂.1.1 = 0 ∨ ea₂.1.1 = 4 then
          -(oscillatorB * example2Gain 5) ea₁.2 ea₂.2
        else 0)
      else
        (if ea₂.1.1 = example2Parent ea₁.1.1 then
          (oscillatorB * example2Gain (example2Parent ea₁.1.1)) ea₁.2 ea₂.2
        else 0))

private lemma sum_nonRoot_finSix (f : NonRoot (5 : Fin 6) → ℝ) :
    (∑ e : NonRoot (5 : Fin 6), f e) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
        f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := by
  have huniv : (Finset.univ : Finset (NonRoot (5 : Fin 6))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by
    ext ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
    all_goals first | omega | exact absurd rfl hv | simp_all
  rw [huniv]
  simp [add_assoc]

private lemma example2Minimal_closedLoop_hasDerivAt
    (x : ℝ → Fin 6 → (Fin 2 → ℝ))
    (hx : IsClosedLoopTrajectory oscillatorA oscillatorB example2MinimalW example2Gain x)
    (e : NonRoot (5 : Fin 6)) (a : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ x s (example2_isDirectedSpanningTree.parent e) a - x s e.1 a)
      ((example2MinimalEdgeMatrix *ᵥ flattenEdgeState
        (fundamentalEdgeState example2_isDirectedSpanningTree (x t))) (e, a)) t := by
  have hcl := isClosedLoopTrajectory_iff.mp hx
  have hp := (hasDerivAt_pi.mp (hcl t (example2_isDirectedSpanningTree.parent e))) a
  have hc := (hasDerivAt_pi.mp (hcl t e.1)) a
  convert hp.sub hc using 1
  simp only [example2MinimalEdgeMatrix, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
    flattenEdgeState_apply, fundamentalEdgeState_apply, example2_parent_eq,
    distributedControl_apply, neighborInfo_apply, sum_nonRoot_finSix, Fin.sum_univ_six,
    Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Subtype.ext_iff]
  rcases e with ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
  · fin_cases a <;>
      simp [example2Parent, example2MinimalW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2MinimalW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2MinimalW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2MinimalW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2MinimalW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · exact absurd rfl hv
  · omega

private def example2BlockGroup (ea : NonRoot (5 : Fin 6) × Fin 2) : Fin 4 :=
  match ea.1.1 with
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 0 => 3
  | 4 => 3
  | 5 => 3

private def example2SingleFiberEquiv (k : NonRoot (5 : Fin 6)) (c : Fin 4)
    (hfib : ∀ e : NonRoot (5 : Fin 6), example2BlockGroup (e, 0) = c ↔ e = k) :
    Fin 2 ≃ { ea : NonRoot (5 : Fin 6) × Fin 2 // example2BlockGroup ea = c } where
  toFun j := ⟨(k, j), (hfib k).mpr rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨e, j⟩, he⟩
    have heg : example2BlockGroup (e, 0) = c := he
    have hek : e = k := (hfib e).mp heg
    subst hek
    rfl

private def example2CoupledFiberEquiv :
    Fin 4 ≃ { ea : NonRoot (5 : Fin 6) × Fin 2 // example2BlockGroup ea = 3 } where
  toFun
    | 0 => ⟨(⟨0, by decide⟩, 0), rfl⟩
    | 1 => ⟨(⟨0, by decide⟩, 1), rfl⟩
    | 2 => ⟨(⟨4, by decide⟩, 0), rfl⟩
    | 3 => ⟨(⟨4, by decide⟩, 1), rfl⟩
  invFun x :=
    match x.1.1.1, x.1.2 with
    | 0, 0 => 0
    | 0, 1 => 1
    | _, 0 => 2
    | _, 1 => 3
  left_inv i := by
    rcases i with ⟨_ | _ | _ | _ | i, hi4⟩ <;> first | rfl | omega
  right_inv x := by
    rcases x with ⟨⟨⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩, j⟩, hx⟩
    · fin_cases j <;> rfl
    · change example2BlockGroup (⟨1, by decide⟩, j) = 3 at hx; simp [example2BlockGroup] at hx
    · change example2BlockGroup (⟨2, by decide⟩, j) = 3 at hx; simp [example2BlockGroup] at hx
    · change example2BlockGroup (⟨3, by decide⟩, j) = 3 at hx; simp [example2BlockGroup] at hx
    · fin_cases j <;> rfl
    · exact absurd rfl hv
    · omega

private noncomputable def example2CoupledBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-4, 1, 3 / 2, 1 / 2;
     -5, 0, 3 / 2, 1 / 2;
     -1, 0, -5 / 2, 1 / 2;
     -1, 0, -7 / 2, -1 / 2]

private lemma example2CoupledBlock_charpoly :
    example2CoupledBlock.charpoly =
      X ^ 4 + C 7 * X ^ 3 + C 22 * X ^ 2 + C 30 * X + C 16 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  norm_num [example2CoupledBlock]
  ext n
  rcases n with _ | _ | _ | _ | _ | n <;>
    simp [coeff_X, coeff_X_pow, coeff_C, coeff_X_mul, coeff_mul_X, coeff_C_mul,
      add_mul, mul_add] <;>
    norm_num

private lemma example2CoupledBlock_isHurwitzStable :
    example2CoupledBlock.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, example2CoupledBlock_charpoly]
  intro z hz
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
  have hre_eq :
      z.re ^ 4 + 7 * z.re ^ 3 + 22 * z.re ^ 2 + 30 * z.re + 16 -
        (6 * z.re ^ 2 + 21 * z.re + 22) * z.im ^ 2 + z.im ^ 4 = 0 := by
    have h := congrArg Complex.re hz
    simp [pow_succ] at h
    linarith
  have him_eq :
      z.im * (4 * z.re ^ 3 + 21 * z.re ^ 2 + 44 * z.re + 30 - (4 * z.re + 7) * z.im ^ 2) = 0 := by
    have h := congrArg Complex.im hz
    simp [pow_succ] at h
    linarith
  by_contra hnot
  have hx : 0 ≤ z.re := not_lt.mp hnot
  rcases mul_eq_zero.mp him_eq with hy0 | hlin
  · rw [hy0] at hre_eq
    nlinarith [sq_nonneg z.re]
  · have hid :
        ((4 * z.re + 7) * z.im ^ 2 - (4 * z.re ^ 3 + 21 * z.re ^ 2 + 44 * z.re + 30)) *
          ((4 * z.re + 7) * z.im ^ 2 + (4 * z.re ^ 3 + 21 * z.re ^ 2 + 44 * z.re + 30) -
            (4 * z.re + 7) * (6 * z.re ^ 2 + 21 * z.re + 22)) -
          (4 * z.re + 7) ^ 2 *
            (z.re ^ 4 + 7 * z.re ^ 3 + 22 * z.re ^ 2 + 30 * z.re + 16 -
              (6 * z.re ^ 2 + 21 * z.re + 22) * z.im ^ 2 + z.im ^ 4) =
          64 * z.re ^ 6 + 672 * z.re ^ 5 + 3056 * z.re ^ 4 + 7672 * z.re ^ 3 +
            11144 * z.re ^ 2 + 8820 * z.re + 2936 := by
      ring
    have hlin0 : (4 * z.re + 7) * z.im ^ 2 -
        (4 * z.re ^ 3 + 21 * z.re ^ 2 + 44 * z.re + 30) = 0 := by
      linarith
    rw [hlin0, hre_eq] at hid
    nlinarith [sq_nonneg z.re, sq_nonneg (z.re ^ 2), sq_nonneg (z.re ^ 3)]

/-- **Numerical Example 2 Consensus with Return Edge (`ccdc.tex:354-416`)**: Under the minimal
6-link communication topology `example2MinimalW` (the 5 DST edges plus the single return link
`(0, 5)` with `w_{5,0} = 1`) and the decentralized gain protocol `example2Gain`, the 6-agent
oscillator MAS achieves asymptotic state consensus. -/
theorem example2_isAsymptoticConsensus :
    IsAsymptoticConsensus oscillatorA oscillatorB example2MinimalW example2Gain := by
  refine isAsymptoticConsensus_of_edgeMatrix example2_isDirectedSpanningTree
    example2MinimalEdgeMatrix ?_ example2Minimal_closedLoop_hasDerivAt
  have htri : example2MinimalEdgeMatrix.IsUpperBlockTriangularBy
      example2BlockGroup example2BlockGroup := by
    rintro ⟨⟨⟨_ | _ | _ | _ | _ | _ | v₁, hv₁6⟩, hv₁⟩, a₁⟩
      ⟨⟨⟨_ | _ | _ | _ | _ | _ | v₂, hv₂6⟩, hv₂⟩, a₂⟩ hlt
    all_goals first
      | omega
      | exact absurd rfl hv₁
      | exact absurd rfl hv₂
      | simp [example2BlockGroup, example2MinimalEdgeMatrix, example2Parent] at hlt ⊢
  rw [htri.isHurwitzStable_iff]
  obtain ⟨-, h1, h2, h3, -⟩ := example2_diagonalBlocks_isHurwitzStable
  intro c
  rcases c with ⟨_ | _ | _ | _ | c, hc4⟩
  · change (example2MinimalEdgeMatrix.diagFiberBlock
      example2BlockGroup example2BlockGroup 0).IsHurwitzStable
    let e := example2SingleFiberEquiv ⟨1, by decide⟩ 0 (by
      rintro ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
      all_goals first
        | omega
        | exact absurd rfl hv
        | simp [example2BlockGroup])
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2MinimalEdgeMatrix.diagFiberBlock
        example2BlockGroup example2BlockGroup 0).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2Gain 1 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2SingleFiberEquiv, example2MinimalEdgeMatrix, example2Parent]
    rw [hblock]
    exact h1
  · change (example2MinimalEdgeMatrix.diagFiberBlock
      example2BlockGroup example2BlockGroup 1).IsHurwitzStable
    let e := example2SingleFiberEquiv ⟨2, by decide⟩ 1 (by
      rintro ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
      all_goals first
        | omega
        | exact absurd rfl hv
        | simp [example2BlockGroup])
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2MinimalEdgeMatrix.diagFiberBlock
        example2BlockGroup example2BlockGroup 1).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2Gain 2 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2SingleFiberEquiv, example2MinimalEdgeMatrix, example2Parent]
    rw [hblock]
    exact h2
  · change (example2MinimalEdgeMatrix.diagFiberBlock
      example2BlockGroup example2BlockGroup 2).IsHurwitzStable
    let e := example2SingleFiberEquiv ⟨3, by decide⟩ 2 (by
      rintro ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
      all_goals first
        | omega
        | exact absurd rfl hv
        | simp [example2BlockGroup])
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2MinimalEdgeMatrix.diagFiberBlock
        example2BlockGroup example2BlockGroup 2).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2Gain 3 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2SingleFiberEquiv, example2MinimalEdgeMatrix, example2Parent]
    rw [hblock]
    exact h3
  · change (example2MinimalEdgeMatrix.diagFiberBlock
      example2BlockGroup example2BlockGroup 3).IsHurwitzStable
    rw [← Matrix.isHurwitzStable_reindex_iff example2CoupledFiberEquiv.symm]
    have hblock : (example2MinimalEdgeMatrix.diagFiberBlock
        example2BlockGroup example2BlockGroup 3).reindex
        example2CoupledFiberEquiv.symm example2CoupledFiberEquiv.symm =
        example2CoupledBlock := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [example2CoupledFiberEquiv, example2MinimalEdgeMatrix, example2CoupledBlock,
          example2Parent, oscillatorA, oscillatorB, rowGain2] <;>
        norm_num
    rw [hblock]
    exact example2CoupledBlock_isHurwitzStable
  · omega

private noncomputable def example2DstOnlyEdgeMatrix :
    Matrix (NonRoot (5 : Fin 6) × Fin 2) (NonRoot (5 : Fin 6) × Fin 2) ℝ :=
  Matrix.of fun (ea₁ ea₂ : NonRoot (5 : Fin 6) × Fin 2) ↦
    (if ea₁.1 = ea₂.1 then
      (oscillatorA - oscillatorB * example2GainZeroRoot ea₁.1.1) ea₁.2 ea₂.2
    else 0) +
      (if ea₂.1.1 = example2Parent ea₁.1.1 then
        (oscillatorB * example2GainZeroRoot (example2Parent ea₁.1.1)) ea₁.2 ea₂.2
      else 0)

private lemma example2DstOnly_closedLoop_hasDerivAt
    (x : ℝ → Fin 6 → (Fin 2 → ℝ))
    (hx : IsClosedLoopTrajectory oscillatorA oscillatorB example2DstOnlyW example2GainZeroRoot x)
    (e : NonRoot (5 : Fin 6)) (a : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ x s (example2DstOnly_isDirectedSpanningTree.parent e) a - x s e.1 a)
      ((example2DstOnlyEdgeMatrix *ᵥ flattenEdgeState
        (fundamentalEdgeState example2DstOnly_isDirectedSpanningTree (x t))) (e, a)) t := by
  have hcl := isClosedLoopTrajectory_iff.mp hx
  have hp := (hasDerivAt_pi.mp (hcl t (example2DstOnly_isDirectedSpanningTree.parent e))) a
  have hc := (hasDerivAt_pi.mp (hcl t e.1)) a
  convert hp.sub hc using 1
  simp only [example2DstOnlyEdgeMatrix, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
    flattenEdgeState_apply, fundamentalEdgeState_apply, example2DstOnly_parent_eq,
    distributedControl_apply, neighborInfo_apply, sum_nonRoot_finSix, Fin.sum_univ_six,
    Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Subtype.ext_iff]
  rcases e with ⟨⟨_ | _ | _ | _ | _ | _ | v, hv6⟩, hv⟩
  · fin_cases a <;>
      simp [example2Parent, example2DstOnlyW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2DstOnlyW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2DstOnlyW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2DstOnlyW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · fin_cases a <;>
      simp [example2Parent, example2DstOnlyW, oscillatorA, oscillatorB, rowGain2] <;> ring
  · exact absurd rfl hv
  · omega

private def example2DstOnlyFiberEquiv (k : NonRoot (5 : Fin 6)) :
    Fin 2 ≃ { ea : NonRoot (5 : Fin 6) × Fin 2 // ea.1.1 = k.1 } where
  toFun j := ⟨(k, j), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨⟨v, hv⟩, j⟩, he⟩
    dsimp at he
    subst he
    rfl

/-- **Numerical Example 2 Consensus without Return Edge (`ccdc.tex:417-434`)**: When the return edge
`(0, 5)` is removed (`example2DstOnlyW`) and `K_5 = [0, 0]` (`example2GainZeroRoot`), the 6-agent
oscillator MAS still achieves asymptotic state consensus, tracking the leader/root agent `5`. -/
theorem example2_zeroRoot_isAsymptoticConsensus :
    IsAsymptoticConsensus oscillatorA oscillatorB example2DstOnlyW example2GainZeroRoot := by
  refine isAsymptoticConsensus_of_edgeMatrix example2DstOnly_isDirectedSpanningTree
    example2DstOnlyEdgeMatrix ?_ example2DstOnly_closedLoop_hasDerivAt
  let b : NonRoot (5 : Fin 6) × Fin 2 → Fin 6 := fun ea ↦ ea.1.1
  have htri : example2DstOnlyEdgeMatrix.IsUpperBlockTriangularBy b b := by
    rintro ⟨⟨⟨_ | _ | _ | _ | _ | _ | v₁, hv₁6⟩, hv₁⟩, a₁⟩
      ⟨⟨⟨_ | _ | _ | _ | _ | _ | v₂, hv₂6⟩, hv₂⟩, a₂⟩ hlt
    all_goals first
      | omega
      | exact absurd rfl hv₁
      | exact absurd rfl hv₂
      | simp [b, example2DstOnlyEdgeMatrix, example2Parent] at hlt ⊢
  rw [htri.isHurwitzStable_iff]
  obtain ⟨h0, h1, h2, h3, -⟩ := example2_diagonalBlocks_isHurwitzStable
  intro k
  rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk6⟩
  · change (example2DstOnlyEdgeMatrix.diagFiberBlock b b 0).IsHurwitzStable
    let e := example2DstOnlyFiberEquiv ⟨0, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2DstOnlyEdgeMatrix.diagFiberBlock b b 0).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2GainZeroRoot 0 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2DstOnlyFiberEquiv, example2DstOnlyEdgeMatrix, example2Parent]
    rw [hblock]
    exact h0
  · change (example2DstOnlyEdgeMatrix.diagFiberBlock b b 1).IsHurwitzStable
    let e := example2DstOnlyFiberEquiv ⟨1, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2DstOnlyEdgeMatrix.diagFiberBlock b b 1).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2GainZeroRoot 1 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2DstOnlyFiberEquiv, example2DstOnlyEdgeMatrix, example2Parent]
    rw [hblock]
    exact h1
  · change (example2DstOnlyEdgeMatrix.diagFiberBlock b b 2).IsHurwitzStable
    let e := example2DstOnlyFiberEquiv ⟨2, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2DstOnlyEdgeMatrix.diagFiberBlock b b 2).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2GainZeroRoot 2 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2DstOnlyFiberEquiv, example2DstOnlyEdgeMatrix, example2Parent]
    rw [hblock]
    exact h2
  · change (example2DstOnlyEdgeMatrix.diagFiberBlock b b 3).IsHurwitzStable
    let e := example2DstOnlyFiberEquiv ⟨3, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2DstOnlyEdgeMatrix.diagFiberBlock b b 3).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2GainZeroRoot 3 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2DstOnlyFiberEquiv, example2DstOnlyEdgeMatrix, example2Parent]
    rw [hblock]
    exact h3
  · change (example2DstOnlyEdgeMatrix.diagFiberBlock b b 4).IsHurwitzStable
    let e := example2DstOnlyFiberEquiv ⟨4, by decide⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e.symm]
    have hblock : (example2DstOnlyEdgeMatrix.diagFiberBlock b b 4).reindex e.symm e.symm =
        oscillatorA - oscillatorB * example2GainZeroRoot 4 := by
      ext a₁ a₂
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [e, example2DstOnlyFiberEquiv, example2DstOnlyEdgeMatrix, example2Parent]
    rw [hblock]
    exact isHurwitzStable_oscillatorA_sub_B_mul_rowGain2 (3 / 2) (1 / 2)
      (by norm_num) (by norm_num)
  · change (example2DstOnlyEdgeMatrix.diagFiberBlock b b 5).IsHurwitzStable
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have hempty : IsEmpty { ea : NonRoot (5 : Fin 6) × Fin 2 // b ea = 5 } :=
      ⟨fun x ↦ x.1.1.2 x.2⟩
    have hchar : (example2DstOnlyEdgeMatrix.diagFiberBlock b b 5).charpoly = 1 := by
      rw [Matrix.charpoly, Matrix.det_eq_one_of_card_eq_zero Fintype.card_eq_zero]
    rw [hchar, map_one] at hz
    exact absurd hz one_ne_zero
  · omega

end Example2

end Papers.arxiv_2603_16182
