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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_16182.Defs

import PaperLib.Analysis.Matrix.BlockTriangularHurwitz
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Decentralized Fixed Modes and Anderson–Clements Bipartite Rank Condition

This module formalizes Section 2 (Definition 1, Lemma 2, and Theorem 1) of Chen and Zhao
(`arXiv:2603.16182`, `ccdc.tex:176-207`), characterizing decentralized fixed modes (DFMs) of the
reduced fundamental edge system `(C^*, A^*, B^*)` under block-diagonal feedback `K_D`, proving the
full necessary and sufficient condition for asymptotic state consensus in terms of closed
right-half-plane DFMs (Lemma 2), establishing the Anderson–Clements bipartite rank equivalence
across vertex bipartitions `(s, sᶜ)` (Theorem 1), and exhibiting a two-agent counterexample to the
literal union formula printed in Definition 1 (`ccdc.tex:179`).

## Main declarations

- `Papers.arxiv_2603_16182.isDecentralizedFixedMode`: standard Wang–Davison intersection
  predicate
  `∀ K, Polynomial.IsRoot ((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal).charpoly lam`.
- `Papers.arxiv_2603_16182.literalUnionSpectrum`: literal set-union spectrum
  `∃ K, Polynomial.IsRoot ((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal).charpoly lam`
  printed in Definition 1 (`ccdc.tex:179`).
- `Papers.arxiv_2603_16182.isDecentralizedFixedMode_isRoot_charpoly_A`: specializing `K = 0` shows
  that every decentralized fixed mode is an eigenvalue of `A`.
- `Papers.arxiv_2603_16182.not_isAsymptoticConsensus_of_exists_unstable_isDecentralizedFixedMode`:
  necessity direction of Lemma 2 (`ccdc.tex:184-187`) — existence of a DFM with `0 ≤ lam.re` rules
  out asymptotic consensus for every block-diagonal gain `K`.
- `Papers.arxiv_2603_16182.bipartiteSystemMatrix`: the block system pencil associated with a
  vertex bipartition `(s, sᶜ)` and `lam : ℂ` in Theorem 1 (`ccdc.tex:190-206`).
- `Papers.arxiv_2603_16182.rank_bipartiteSystemMatrix_ge_of_not_isDecentralizedFixedMode` and
  `Papers.arxiv_2603_16182.theorem1_bipartiteRank_of_isAsymptoticConsensus`: Anderson–Clements
  bipartite rank lower bound `(N - 1) n` for all `0 ≤ lam.re` and all subsets `s : Finset V`.
- `Papers.arxiv_2603_16182.lemma2_exists_isAsymptoticConsensus_iff` and
  `Papers.arxiv_2603_16182.lemma2_exists_isAsymptoticConsensus_iff_not_in_unstable_A_spectrum`:
  full necessary and sufficient DFM characterization of asymptotic consensus (Lemma 2,
  `ccdc.tex:184-187`).
- `Papers.arxiv_2603_16182.theorem1_exists_isAsymptoticConsensus_iff_bipartiteRank`: full
  necessary and sufficient Anderson–Clements bipartite rank characterization of asymptotic
  consensus (Theorem 1, `ccdc.tex:190-206`).
- `Papers.arxiv_2603_16182.lemma2_theorem1_nonvacuous_witness`: concrete 2-agent, 2-state,
  1-input harmonic oscillator witness (`A = !![0, 1; -1, 0]`, `B = !![1; 1]`, `W = !![0, 0; 1, 0]`,
  `r = 0`) showing joint non-vacuity of Lemma 2 and Theorem 1 with nonempty closed
  right-half-plane plant spectrum (`Complex.I`).
- `Papers.arxiv_2603_16182.erratum_literalUnionDef1_counterexample`: two-agent counterexample
  (`V = Fin 2`, `A = 1`, `B = 1`, `W = !![0, 0; 1, 0]`, `r = 0`) showing that `1 : ℂ` is a closed
  right-half-plane eigenvalue of `A^*` in `literalUnionSpectrum` (`K_bad = 0`) yet not a DFM, while
  `K_good 1 = 2` achieves `IsAsymptoticConsensus`.

## Source correspondence

- `ccdc.tex`, Section 2 (`ccdc.tex:176-207`):
  - Definition 1 (`ccdc.tex:177-181`): `isDecentralizedFixedMode`, `literalUnionSpectrum`,
    `isDecentralizedFixedMode_isRoot_charpoly_A`.
  - Lemma 2 (`ccdc.tex:184-187`):
    `not_isAsymptoticConsensus_of_exists_unstable_isDecentralizedFixedMode`,
    `lemma2_exists_isAsymptoticConsensus_iff`,
    `lemma2_exists_isAsymptoticConsensus_iff_not_in_unstable_A_spectrum`.
  - Theorem 1 (`ccdc.tex:190-206`): `bipartiteSystemMatrix`,
    `rank_bipartiteSystemMatrix_ge_of_not_isDecentralizedFixedMode`,
    `theorem1_bipartiteRank_of_isAsymptoticConsensus`,
    `theorem1_exists_isAsymptoticConsensus_iff_bipartiteRank`.

## Formalization Notes

- Definition 1 (`ccdc.tex:179`) prints `\bigcup_{K \in \mathbf{K}_D} \sigma(A^* + B^* K C^*)`
  instead of the Wang–Davison intersection `\bigcap_{K \in \mathbf{K}_D} \sigma(A^* + B^* K C^*)`.
  `erratum_literalUnionDef1_counterexample` constructs an explicit two-agent consensus system
  where `1 ∈ σ(A^*)` has `0 ≤ (1 : ℂ).re` and belongs to the union spectrum yet is not a DFM,
  refuting the literal combination of Definition 1 and Lemma 2.
-/

public section

namespace Papers.arxiv_2603_16182

open Filter Matrix Polynomial
open scoped Topology Kronecker

section DecentralizedFixedModes

variable {V n m : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Definition 1 (`ccdc.tex:177-181`, Wang–Davison intersection definition)**: `lam : ℂ` is a
decentralized fixed mode (DFM) of `(C^*, A^*, B^*)` with respect to block-diagonal static feedback
gains `K_D` if `lam` is an eigenvalue of `A^* + B^* K_D C^*` for every gain family
`K : V → Matrix m n ℝ`. -/
def isDecentralizedFixedMode (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (lam : ℂ) : Prop :=
  ∀ K : V → Matrix m n ℝ,
    Polynomial.IsRoot ((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal).charpoly lam

theorem isDecentralizedFixedMode_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) {lam : ℂ} :
    isDecentralizedFixedMode A B W hT lam ↔
      ∀ K : V → Matrix m n ℝ,
        Polynomial.IsRoot ((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal).charpoly lam :=
  Iff.rfl

/-- **Literal union spectrum (`ccdc.tex:179`)**: the set union
`⋃_{K ∈ K_D} σ(A^* + B^* K_D C^*)` as printed in Definition 1 of `ccdc.tex`. -/
def literalUnionSpectrum (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (lam : ℂ) : Prop :=
  ∃ K : V → Matrix m n ℝ,
    Polynomial.IsRoot ((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal).charpoly lam

theorem literalUnionSpectrum_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) {lam : ℂ} :
    literalUnionSpectrum A B W hT lam ↔
      ∃ K : V → Matrix m n ℝ,
        Polynomial.IsRoot ((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal).charpoly lam :=
  Iff.rfl

theorem literalUnionSpectrum_of_isDecentralizedFixedMode
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) {lam : ℂ}
    (hlam : isDecentralizedFixedMode A B W hT lam) :
    literalUnionSpectrum A B W hT lam :=
  ⟨fun _ ↦ 0, hlam (fun _ ↦ 0)⟩

private lemma closedLoopEdgeMatrix_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    closedLoopEdgeMatrix A B W (fun _ ↦ 0) hT = centralizedA A r := by
  rw [closedLoopEdgeMatrix_eq_sum]
  have hsum : (∑ i : V,
      (Matrix.of fun (e₁ e₂ : NonRoot r) ↦
        dstIncidenceMatrix hT i e₁ * weightedFlowRow W hT i e₂) ⊗ₖ
        (B * (0 : Matrix m n ℝ))) = 0 := by
    simp [Matrix.mul_zero]
  rw [hsum, add_zero]

omit [Fintype V] [Fintype n] [DecidableEq n] in
private lemma centralizedA_map_ofReal (A : Matrix n n ℝ) (r : V) :
    (centralizedA A r).map Complex.ofReal =
      (1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ (A.map Complex.ofReal) := by
  rw [centralizedA_def]
  ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
  simp only [Matrix.map_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma scalar_sub_one_kronecker (r : V) (lam : ℂ) (M : Matrix n n ℂ) :
    Matrix.scalar (NonRoot r × n) lam - ((1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ M) =
      (1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ (Matrix.scalar n lam - M) := by
  ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
  simp only [Matrix.sub_apply, Matrix.scalar_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases he : e₁ = e₂ <;> by_cases ha : a₁ = a₂ <;> simp [he, ha]

/-- Specializing `K = 0` shows that every decentralized fixed mode `lam` is a root of the
characteristic polynomial of `A` (`lam ∈ σ(A^*) = σ(A)`). -/
theorem isDecentralizedFixedMode_isRoot_charpoly_A
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) {lam : ℂ}
    (hlam : isDecentralizedFixedMode A B W hT lam) :
    Polynomial.IsRoot (A.map Complex.ofReal).charpoly lam := by
  have h0 := hlam (fun _ ↦ 0)
  rw [closedLoopEdgeMatrix_zero, centralizedA_map_ofReal, Polynomial.IsRoot.def,
    Matrix.eval_charpoly, scalar_sub_one_kronecker, Matrix.det_kronecker, Matrix.det_one,
    one_pow, one_mul] at h0
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  by_contra hne
  exact pow_ne_zero _ hne h0

/-- **Lemma 2 (`ccdc.tex:184-187`, necessity direction)**: under nonnegative communication weights
`0 ≤ W i j`, if `(C^*, A^*, B^*)` possesses a decentralized fixed mode `lam` in the closed right
half-plane (`0 ≤ lam.re`), then no block-diagonal static feedback protocol `K : V → Matrix m n ℝ`
achieves asymptotic state consensus. -/
theorem not_isAsymptoticConsensus_of_exists_unstable_isDecentralizedFixedMode
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (hex : ∃ lam : ℂ, 0 ≤ lam.re ∧ isDecentralizedFixedMode A B W hT lam) :
    ∀ K : V → Matrix m n ℝ, ¬ IsAsymptoticConsensus A B W K := by
  obtain ⟨lam, hre, hdfm⟩ := hex
  intro K hcons
  have hhurw : (closedLoopEdgeMatrix A B W K hT).IsHurwitzStable :=
    (isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW hT).mp hcons
  have hroot : Polynomial.IsRoot
      ((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal).charpoly lam := hdfm K
  have haeval : Polynomial.aeval lam (closedLoopEdgeMatrix A B W K hT).charpoly = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
    exact hroot
  have hlt : lam.re < 0 := Matrix.isHurwitzStable_iff.mp hhurw lam haeval
  exact not_lt.mpr hre hlt

end DecentralizedFixedModes

section AndersonClementsTheorem1

variable {V n m : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype m]

/-- The bipartite block system matrix `[[I_{N-1} ⊗ (λ I - A), P_α ⊗ B], [Φ_β ⊗ I_n, 0]]`
associated with a vertex subset `s : Finset V` (bipartition `(α, β) = (s, sᶜ)`) and `lam : ℂ`
in Theorem 1 (`ccdc.tex:190-206`). -/
@[expose] noncomputable def bipartiteSystemMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (W : Matrix V V ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (s : Finset V) (lam : ℂ) :
    Matrix ((NonRoot r × n) ⊕ ({i : V // i ∉ s} × n))
      ((NonRoot r × n) ⊕ ({i : V // i ∈ s} × m)) ℂ :=
  Matrix.fromBlocks
    ((1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ (lam • 1 - A.map Complex.ofReal))
    (((dstIncidenceMatrix hT).submatrix (fun i : {i : V // i ∈ s} ↦ i.1) id)ᵀ.map Complex.ofReal ⊗ₖ
      (B.map Complex.ofReal))
    ((Matrix.of fun (i : {i : V // i ∉ s}) (e : NonRoot r) ↦
      (weightedFlowRow W hT i.1 e : ℂ)) ⊗ₖ (1 : Matrix n n ℂ))
    0

omit [Fintype n] [Fintype m] in
theorem bipartiteSystemMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (s : Finset V) (lam : ℂ) :
    bipartiteSystemMatrix A B W hT s lam =
      Matrix.fromBlocks
        ((1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ (lam • 1 - A.map Complex.ofReal))
        (((dstIncidenceMatrix hT).submatrix
          (fun i : {i : V // i ∈ s} ↦ i.1) id)ᵀ.map Complex.ofReal ⊗ₖ (B.map Complex.ofReal))
        ((Matrix.of fun (i : {i : V // i ∉ s}) (e : NonRoot r) ↦
          (weightedFlowRow W hT i.1 e : ℂ)) ⊗ₖ (1 : Matrix n n ℂ))
        0 :=
  rfl

private noncomputable def subsetInputBlock (B : Matrix n m ℝ) {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (p : V → Prop) :
    Matrix (NonRoot r × n) ({i : V // p i} × m) ℂ :=
  ((dstIncidenceMatrix hT).submatrix (fun i : {i : V // p i} ↦ i.1) id)ᵀ.map Complex.ofReal ⊗ₖ
    (B.map Complex.ofReal)

omit [Fintype n] [DecidableEq n] in
private noncomputable def subsetOutputBlock (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (p : V → Prop) (n : Type*) [DecidableEq n] :
    Matrix ({i : V // p i} × n) (NonRoot r × n) ℂ :=
  (Matrix.of fun (i : {i : V // p i}) (e : NonRoot r) ↦ (weightedFlowRow W hT i.1 e : ℂ)) ⊗ₖ
    (1 : Matrix n n ℂ)

private def subsetGainBlock (K : V → Matrix m n ℝ) (p : V → Prop) :
    Matrix ({i : V // p i} × m) ({i : V // p i} × n) ℂ :=
  Matrix.of fun (ia : {i : V // p i} × m) (jb : {i : V // p i} × n) ↦
    if ia.1 = jb.1 then (K ia.1.1 ia.2 jb.2 : ℂ) else 0

private lemma subsetBlock_mul_entry (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (p : V → Prop) [Fintype {i : V // p i}]
    (e₁ e₂ : NonRoot r) (a₁ a₂ : n) :
    (subsetInputBlock B hT p * subsetGainBlock K p * subsetOutputBlock W hT p n)
        (e₁, a₁) (e₂, a₂) =
      ∑ i : {i : V // p i},
        (dstIncidenceMatrix hT i.1 e₁ : ℂ) * (weightedFlowRow W hT i.1 e₂ : ℂ) *
          ((B * K i.1).map Complex.ofReal a₁ a₂) := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, subsetInputBlock, subsetGainBlock,
    subsetOutputBlock, kroneckerMap_apply, Matrix.map_apply, transpose_apply, submatrix_apply,
    id_eq, Matrix.of_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

private lemma closedLoop_split_bipartition (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (W : Matrix V V ℝ) (K : V → Matrix m n ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (s : Finset V) (lam : ℂ) :
    ((1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ (lam • 1 - A.map Complex.ofReal)) -
      subsetInputBlock B hT (fun i ↦ i ∈ s) * subsetGainBlock K (fun i ↦ i ∈ s) *
        subsetOutputBlock W hT (fun i ↦ i ∈ s) n -
      subsetInputBlock B hT (fun i ↦ i ∉ s) * subsetGainBlock K (fun i ↦ i ∉ s) *
        subsetOutputBlock W hT (fun i ↦ i ∉ s) n =
      lam • (1 : Matrix (NonRoot r × n) (NonRoot r × n) ℂ) -
        (closedLoopEdgeMatrix A B W K hT).map Complex.ofReal := by
  ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [subsetBlock_mul_entry, subsetBlock_mul_entry, closedLoopEdgeMatrix_eq_sum, centralizedA_def]
  have htermA :
      (((1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ (lam • 1 - A.map Complex.ofReal))
        (e₁, a₁) (e₂, a₂)) =
      lam * (1 : Matrix (NonRoot r × n) (NonRoot r × n) ℂ) (e₁, a₁) (e₂, a₂) -
        (((1 : Matrix (NonRoot r) (NonRoot r) ℝ) ⊗ₖ A).map Complex.ofReal (e₁, a₁) (e₂, a₂)) := by
    simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply]
    by_cases he : e₁ = e₂ <;> by_cases ha : a₁ = a₂ <;> simp [he, ha]
  have hsumV :
      ((∑ i : V, (Matrix.of fun (r₁ r₂ : NonRoot r) ↦
          dstIncidenceMatrix hT i r₁ * weightedFlowRow W hT i r₂) ⊗ₖ (B * K i)).map
        Complex.ofReal (e₁, a₁) (e₂, a₂)) =
      (∑ i : {i : V // i ∈ s},
        (dstIncidenceMatrix hT i.1 e₁ : ℂ) * (weightedFlowRow W hT i.1 e₂ : ℂ) *
          ((B * K i.1).map Complex.ofReal a₁ a₂)) +
      (∑ i : {i : V // i ∉ s},
        (dstIncidenceMatrix hT i.1 e₁ : ℂ) * (weightedFlowRow W hT i.1 e₂ : ℂ) *
          ((B * K i.1).map Complex.ofReal a₁ a₂)) := by
    let f : V → ℂ := fun i ↦
      (dstIncidenceMatrix hT i e₁ : ℂ) * (weightedFlowRow W hT i e₂ : ℂ) *
        ((B * K i).map Complex.ofReal a₁ a₂)
    have h1 :
        ((∑ i : V, (Matrix.of fun (r₁ r₂ : NonRoot r) ↦
            dstIncidenceMatrix hT i r₁ * weightedFlowRow W hT i r₂) ⊗ₖ (B * K i)).map
          Complex.ofReal (e₁, a₁) (e₂, a₂)) = ∑ i : V, f i := by
      simp only [Matrix.map_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.of_apply]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f, Matrix.map_apply]
      simp only [Complex.ofReal_mul]
    have hs1 : (∑ i : {i : V // i ∈ s}, f i.1) = ∑ i ∈ s, f i :=
      Finset.sum_coe_sort s f
    have hs2 : (∑ i : {i : V // i ∉ s}, f i.1) = ∑ i ∈ sᶜ, f i := by
      have heq : (∑ i : {i : V // i ∉ s}, f i.1) = ∑ i : {i : V // i ∈ sᶜ}, f i.1 :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm) _ _
          fun _ ↦ rfl
      rw [heq, Finset.sum_coe_sort sᶜ f]
    rw [h1, hs1, hs2, Finset.sum_add_sum_compl s f]
  simp only [Matrix.map_apply, Matrix.add_apply, Complex.ofReal_add] at htermA hsumV ⊢
  rw [htermA, hsumV]
  ring

/-- **Rank lower bound for non-DFMs (`ccdc.tex:190-206`)**: if `lam : ℂ` is not a decentralized
fixed mode of `(C^*, A^*, B^*)`, then for every vertex subset `s : Finset V`, the bipartite system
matrix has rank at least `(N - 1) * n`. -/
theorem rank_bipartiteSystemMatrix_ge_of_not_isDecentralizedFixedMode
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    {lam : ℂ} (hnot : ¬ isDecentralizedFixedMode A B W hT lam) (s : Finset V) :
    Fintype.card (NonRoot r) * Fintype.card n ≤
      (bipartiteSystemMatrix A B W hT s lam).rank := by
  classical
  rw [isDecentralizedFixedMode] at hnot
  push Not at hnot
  obtain ⟨K, hnot_root⟩ := hnot
  let M_K : Matrix (NonRoot r × n) (NonRoot r × n) ℂ :=
    (closedLoopEdgeMatrix A B W K hT).map Complex.ofReal
  let S : Matrix (NonRoot r × n) (NonRoot r × n) ℂ :=
    lam • (1 : Matrix (NonRoot r × n) (NonRoot r × n) ℂ) - M_K
  have hS_det : S.det ≠ 0 := by
    have heval : M_K.charpoly.eval lam ≠ 0 := by
      simpa [Polynomial.IsRoot.def] using hnot_root
    rw [Matrix.eval_charpoly] at heval
    have hscalar : Matrix.scalar (NonRoot r × n) lam - M_K = S := by
      ext i j
      simp [S, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rwa [hscalar] at heval
  have hS_unit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS_det)
  let B_β := subsetInputBlock B hT (fun i ↦ i ∉ s)
  let K_β := subsetGainBlock K (fun i ↦ i ∉ s)
  let K_α := subsetGainBlock K (fun i ↦ i ∈ s)
  let C_α := subsetOutputBlock W hT (fun i ↦ i ∈ s) n
  let L : Matrix ((NonRoot r × n) ⊕ ({i : V // i ∉ s} × n))
      ((NonRoot r × n) ⊕ ({i : V // i ∉ s} × n)) ℂ :=
    Matrix.fromBlocks 1 (-(B_β * K_β)) 0 1
  let R : Matrix ((NonRoot r × n) ⊕ ({i : V // i ∈ s} × m))
      ((NonRoot r × n) ⊕ ({i : V // i ∈ s} × m)) ℂ :=
    Matrix.fromBlocks 1 0 (-(K_α * C_α)) 1
  let M := bipartiteSystemMatrix A B W hT s lam
  have hLMR : (L * M * R).submatrix Sum.inl Sum.inl = S := by
    dsimp only [L, R, M, bipartiteSystemMatrix]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
    have hsplit := congrFun (congrFun (closedLoop_split_bipartition A B W K hT s lam) (e₁, a₁))
      (e₂, a₂)
    dsimp only [S, M_K, B_β, K_β, K_α, C_α, subsetInputBlock, subsetOutputBlock] at hsplit ⊢
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul] at hsplit ⊢
    rw [← hsplit]
    ring
  calc
    Fintype.card (NonRoot r) * Fintype.card n
      = Fintype.card (NonRoot r × n) := (Fintype.card_prod _ _).symm
    _ = S.rank := (Matrix.rank_of_isUnit S hS_unit).symm
    _ = ((L * M * R).submatrix Sum.inl Sum.inl).rank := by rw [hLMR]
    _ ≤ (L * M * R).rank := Matrix.rank_submatrix_le (L * M * R) Sum.inl Sum.inl
    _ ≤ (L * M).rank := Matrix.rank_mul_le_left (L * M) R
    _ ≤ M.rank := Matrix.rank_mul_le_right L M

/-- **Theorem 1 (`ccdc.tex:190-206`, Anderson–Clements bipartite rank condition)**: under
nonnegative communication weights `0 ≤ W i j`, if there exists a decentralized static feedback
protocol `K` achieving asymptotic state consensus, then for every `lam : ℂ` with `0 ≤ lam.re` and
every bipartite segmentation `(s, sᶜ)` of `V`,
`Fintype.card (NonRoot r) * Fintype.card n ≤ (bipartiteSystemMatrix A B W hT s lam).rank`. -/
theorem theorem1_bipartiteRank_of_isAsymptoticConsensus
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (hex : ∃ K : V → Matrix m n ℝ, IsAsymptoticConsensus A B W K)
    {lam : ℂ} (hre : 0 ≤ lam.re) (s : Finset V) :
    Fintype.card (NonRoot r) * Fintype.card n ≤
      (bipartiteSystemMatrix A B W hT s lam).rank := by
  obtain ⟨K, hcons⟩ := hex
  refine rank_bipartiteSystemMatrix_ge_of_not_isDecentralizedFixedMode A B W hT ?_ s
  intro hdfm
  exact not_isAsymptoticConsensus_of_exists_unstable_isDecentralizedFixedMode
    hW hT ⟨lam, hre, hdfm⟩ K hcons

end AndersonClementsTheorem1

section SufficiencyAndEquivalences

variable {V n m : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype m]

private lemma scalar_sub_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℂ) (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    (Matrix.scalar ι lam - M) *ᵥ v = lam • v - M *ᵥ v := by
  have h : Matrix.scalar ι lam - M = lam • 1 - M := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma isRoot_charpoly_of_transpose_eigenvector
    {A : Matrix n n ℝ} {lam : ℂ} {w : n → ℂ} (hw : w ≠ 0)
    (hAw : (A.map Complex.ofReal)ᵀ *ᵥ w = lam • w) :
    Polynomial.IsRoot (A.map Complex.ofReal).charpoly lam := by
  rw [Polynomial.IsRoot.def, ← Matrix.charpoly_transpose, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨w, hw, by rw [scalar_sub_mulVec, sub_eq_zero, hAw]⟩

private lemma hautus_stabilizable_of_bipartiteRank_univ
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (e₀ : NonRoot r)
    (hrank : ∀ {lam : ℂ}, Polynomial.IsRoot (A.map Complex.ofReal).charpoly lam → 0 ≤ lam.re →
      Fintype.card (NonRoot r) * Fintype.card n ≤
        (bipartiteSystemMatrix A B W hT Finset.univ lam).rank)
    {lam : ℂ} (hre : 0 ≤ lam.re) {w : n → ℂ} (hw : w ≠ 0)
    (hAw : (A.map Complex.ofReal)ᵀ *ᵥ w = lam • w) :
    (B.map Complex.ofReal)ᵀ *ᵥ w ≠ 0 := by
  intro hBw
  let M := bipartiteSystemMatrix A B W hT Finset.univ lam
  let u : ((NonRoot r × n) ⊕ ({i : V // i ∉ (Finset.univ : Finset V)} × n)) → ℂ :=
    Sum.elim (fun ea ↦ if ea.1 = e₀ then w ea.2 else 0) 0
  have hu_ne : u ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw
    intro hu0
    exact ha₀ (by simpa [u] using congrFun hu0 (Sum.inl (e₀, a₀)))
  have hu_ker : Mᵀ *ᵥ u = 0 := by
    ext idx
    rcases idx with ⟨e, a⟩ | ⟨i, c⟩
    · simp only [M, bipartiteSystemMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        u, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply]
      have hinner : ∀ e' : NonRoot r,
          (∑ b : n,
            (if e' = e then (1 : ℂ) else 0) *
              ((lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal) b a) *
              (if e' = e₀ then w b else 0)) =
            if e' = e ∧ e = e₀ then
              ∑ b : n, (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal) b a * w b
            else 0 := by
        intro e'
        by_cases hee : e' = e <;> by_cases he0 : e = e₀ <;> simp_all
      simp_rw [hinner]
      by_cases he0 : e = e₀
      · simp only [he0, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib]
        have h1 : (∑ b : n, lam * (if b = a then (1 : ℂ) else 0) * w b) = lam * w a := by simp
        have hAw_a : (∑ b : n, (A.map Complex.ofReal) b a * w b) = lam * w a := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hAw a
        rw [h1, hAw_a, sub_self]
      · simp [he0]
    · simp only [M, bipartiteSystemMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        u, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.map_apply, Matrix.submatrix_apply, id_eq]
      have hinner : ∀ e' : NonRoot r,
          (∑ b : n,
            (dstIncidenceMatrix hT i.1 e' : ℂ) * (B b c : ℂ) *
              (if e' = e₀ then w b else 0)) =
            if e' = e₀ then
              (dstIncidenceMatrix hT i.1 e₀ : ℂ) * ∑ b : n, (B b c : ℂ) * w b
            else 0 := by
        intro e'
        by_cases he0 : e' = e₀
        · subst he0; simp [Finset.mul_sum, mul_assoc]
        · simp [he0]
      rw [Finset.sum_congr rfl fun e' _ ↦ hinner e']
      have hBw_c : (∑ b : n, (B b c : ℂ) * w b) = 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply] using
          congrFun hBw c
      rw [hBw_c, mul_zero]; simp
  have hmem_ker : u ∈ LinearMap.ker Mᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hu_ker
  have : Nontrivial (LinearMap.ker Mᵀ.mulVecLin) :=
    ⟨⟨⟨u, hmem_ker⟩, 0, fun h ↦ hu_ne (congrArg Subtype.val h)⟩⟩
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Mᵀ.mulVecLin) := Module.finrank_pos
  have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  dsimp only [M] at hrn hker_pos
  rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod] at hrn
  have hemp : IsEmpty {i : V // i ∉ (Finset.univ : Finset V)} :=
    ⟨fun i ↦ i.2 (Finset.mem_univ i.1)⟩
  have hcard0 : Fintype.card {i : V // i ∉ (Finset.univ : Finset V)} = 0 :=
    Fintype.card_eq_zero
  rw [hcard0, zero_mul, add_zero] at hrn
  have hle := hrank (isRoot_charpoly_of_transpose_eigenvector hw hAw) hre
  omega

private lemma exists_eigenvector_of_isRoot_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {mu : ℂ}
    (hroot : Polynomial.IsRoot (M.map Complex.ofReal).charpoly mu) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map Complex.ofReal) *ᵥ v = mu • v := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  rw [scalar_sub_mulVec, sub_eq_zero] at hv_eig
  exact ⟨v, hv_ne, hv_eig.symm⟩

private lemma isContinuousStabilizable_of_hautus_fin {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ}
    (hhautus : ∀ {lam : ℂ}, 0 ≤ lam.re → ∀ {w : Fin d → ℂ}, w ≠ 0 →
      (A.map Complex.ofReal)ᵀ *ᵥ w = lam • w → (B.map Complex.ofReal)ᵀ *ᵥ w ≠ 0) :
    Matrix.IsContinuousStabilizable A B := by
  let rK := Matrix.observabilityRank Aᵀ Bᵀ
  have hrK : rK ≤ d := by simpa using Matrix.observabilityRank_le Aᵀ Bᵀ
  let eK : Fin (d - rK) ⊕ Fin rK ≃ Fin d := Matrix.kalmanBlockEquiv hrK
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hM, hG⟩ := Matrix.exists_kalman_observable_decomposition Aᵀ Bᵀ
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPA_act : ∀ (y : Fin (d - rK) → ℝ) (z : Fin rK → ℝ),
      (P * Aᵀ * P⁻¹) *ᵥ ((Sum.elim y z) ∘ eK.symm) =
        (Sum.elim (M₁ *ᵥ y + M₂ *ᵥ z) (M₃ *ᵥ z)) ∘ eK.symm := by
    intro y z; ext idx
    obtain ⟨x_sum, rfl⟩ := eK.surjective idx
    have hsum : ((P * Aᵀ * P⁻¹) *ᵥ ((Sum.elim y z) ∘ eK.symm)) (eK x_sum) =
        ((P * Aᵀ * P⁻¹).submatrix eK eK *ᵥ Sum.elim y z) x_sum := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      rw [← Equiv.sum_comp eK]; refine Finset.sum_congr rfl fun _ _ ↦ by simp
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hsum, hM]
    rcases x_sum with i | j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;> rfl
  have hBP_act : ∀ (y : Fin (d - rK) → ℝ) (z : Fin rK → ℝ),
      (Bᵀ * P⁻¹) *ᵥ ((Sum.elim y z) ∘ eK.symm) = G₁ *ᵥ z := by
    intro y z; ext c
    have hsum : ((Bᵀ * P⁻¹) *ᵥ ((Sum.elim y z) ∘ eK.symm)) c =
        ((Bᵀ * P⁻¹).submatrix id eK *ᵥ Sum.elim y z) c := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp eK]; refine Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hsum, hG]; simp
  have hpow_blk : ∀ (y : Fin (d - rK) → ℝ) (z : Fin rK → ℝ) (s : ℕ),
      ∃ yk : Fin (d - rK) → ℝ,
        P *ᵥ ((Aᵀ ^ s) *ᵥ (P⁻¹ *ᵥ ((Sum.elim y z) ∘ eK.symm))) =
          (Sum.elim yk (M₃ ^ s *ᵥ z)) ∘ eK.symm := by
    intro y z s
    induction s with
    | zero => exact ⟨y, by simp [Matrix.mulVec_mulVec, hPPinv]⟩
    | succ s ih =>
      obtain ⟨yk, hyk⟩ := ih
      refine ⟨M₁ *ᵥ yk + M₂ *ᵥ (M₃ ^ s *ᵥ z), ?_⟩
      have hstep : ∀ v : Fin d → ℝ,
          (Aᵀ ^ (s + 1)) *ᵥ v = Aᵀ *ᵥ (P⁻¹ *ᵥ (P *ᵥ ((Aᵀ ^ s) *ᵥ v))) := fun v ↦ by
        rw [pow_succ', ← Matrix.mulVec_mulVec]; congr 1
        rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
      rw [hstep, hyk, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPA_act, pow_succ',
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hmem_unobs : ∀ (y : Fin (d - rK) → ℝ) (z : Fin rK → ℝ),
      z ∈ Matrix.unobservableSubmodule M₃ G₁ →
      P⁻¹ *ᵥ ((Sum.elim y z) ∘ eK.symm) ∈ Matrix.unobservableSubmodule Aᵀ Bᵀ := by
    intro y z hz
    rw [Matrix.mem_unobservableSubmodule_iff]
    intro s
    obtain ⟨yk, hyk⟩ := hpow_blk y z s
    have h1 : (Bᵀ * Aᵀ ^ s) *ᵥ (P⁻¹ *ᵥ ((Sum.elim y z) ∘ eK.symm)) =
        (Bᵀ * P⁻¹) *ᵥ (P *ᵥ ((Aᵀ ^ s) *ᵥ (P⁻¹ *ᵥ ((Sum.elim y z) ∘ eK.symm)))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc Bᵀ P⁻¹ P, hPinvP, Matrix.mul_one]
    rw [h1, hyk, hBP_act, Matrix.mulVec_mulVec]
    exact (Matrix.mem_unobservableSubmodule_iff.mp hz) s
  have hobs3 : Matrix.IsObservable M₃ G₁ := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    let ψ : (Fin (d - rK) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun y ↦ (Sum.elim y 0) ∘ eK.symm
        map_add' := fun _ _ ↦ by ext idx; rcases h : eK.symm idx with i | j <;> simp [h]
        map_smul' := fun _ _ ↦ by ext idx; rcases h : eK.symm idx with i | j <;> simp [h] }
    let φ : (Fin (d - rK) → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (P⁻¹).mulVecLin.comp ψ
    have hφ_inj : Function.Injective φ := by
      intro y₁ y₂ heq
      have hP_eq := congrArg (P *ᵥ ·) heq
      simp only [φ, ψ, LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec] at hP_eq
      ext i; simpa using congrFun hP_eq (eK (Sum.inl i))
    have hU_eq : LinearMap.range φ = Matrix.unobservableSubmodule Aᵀ Bᵀ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨y, rfl⟩; exact hmem_unobs y 0 (Submodule.zero_mem _)) ?_
      rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Matrix.finrank_unobservableSubmodule_eq_sub, Fintype.card_fin]
    obtain ⟨y, hy⟩ := (hU_eq ▸ hmem_unobs 0 z hz :
      P⁻¹ *ᵥ ((Sum.elim 0 z) ∘ eK.symm) ∈ LinearMap.range φ)
    have hP_eq := congrArg (P *ᵥ ·) hy
    simp only [φ, ψ, LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec] at hP_eq
    ext j; simpa using (congrFun hP_eq (eK (Sum.inr j))).symm
  obtain ⟨K₃, hK₃_hurw⟩ := Matrix.isContinuousStabilizable_iff.mp
    (Matrix.isContinuousDetectable_iff_isContinuousStabilizable_transpose.mp
      hobs3.isContinuousDetectable)
  have hM₁_hurw : M₁ᵀ.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro mu v hv hMv
    have hMT : (M₁.map Complex.ofReal)ᵀ = M₁ᵀ.map Complex.ofReal := rfl
    obtain ⟨u, hu_ne, hM₁u⟩ := exists_eigenvector_of_isRoot_charpoly
      (isRoot_charpoly_of_transpose_eigenvector hv (by rwa [hMT]))
    have hmap_mul : ∀ {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ),
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal :=
      fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
    have hmap_one : (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal = 1 := by
      ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    let PC := P.map Complex.ofReal; let PinvC := P⁻¹.map Complex.ofReal
    have hPCPinv : PC * PinvC = 1 := by dsimp only [PC, PinvC]; rw [hmap_mul, hPPinv, hmap_one]
    have hPinvPC : PinvC * PC = 1 := by dsimp only [PC, PinvC]; rw [hmap_mul, hPinvP, hmap_one]
    let wC : Fin d → ℂ := PinvC *ᵥ ((Sum.elim u 0) ∘ eK.symm)
    have hwC_ne : wC ≠ 0 := by
      intro hw0
      have h1 : PC *ᵥ wC = 0 := by rw [hw0, Matrix.mulVec_zero]
      simp only [wC, Matrix.mulVec_mulVec, hPCPinv, Matrix.one_mulVec] at h1
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
      exact hi₀ (by simpa using congrFun h1 (eK (Sum.inl i₀)))
    have hAwC : (A.map Complex.ofReal)ᵀ *ᵥ wC = mu • wC := by
      have hPA_c : ((P * Aᵀ * P⁻¹).map Complex.ofReal) *ᵥ ((Sum.elim u 0) ∘ eK.symm) =
          mu • ((Sum.elim u 0) ∘ eK.symm) := by
        ext idx; obtain ⟨x_sum, rfl⟩ := eK.surjective idx
        have hsum : (((P * Aᵀ * P⁻¹).map Complex.ofReal) *ᵥ ((Sum.elim u 0) ∘ eK.symm))
            (eK x_sum) =
            ((((P * Aᵀ * P⁻¹).submatrix eK eK).map Complex.ofReal) *ᵥ Sum.elim u 0) x_sum := by
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply,
            Function.comp_apply]
          rw [← Equiv.sum_comp eK]; refine Finset.sum_congr rfl fun _ _ ↦ by simp
        rw [hsum, hM]; rcases x_sum with i | j
        · simpa [Matrix.mulVec, dotProduct] using congrFun hM₁u i
        · simp [Matrix.mulVec, dotProduct]
      have h1 : PC *ᵥ ((A.map Complex.ofReal)ᵀ *ᵥ wC) =
          ((P * Aᵀ * P⁻¹).map Complex.ofReal) *ᵥ ((Sum.elim u 0) ∘ eK.symm) := by
        have hAT : (A.map Complex.ofReal)ᵀ = Aᵀ.map Complex.ofReal := rfl
        dsimp only [wC, PC, PinvC]
        rw [hAT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmap_mul, hmap_mul]
      have h2 := congrArg (PinvC *ᵥ ·) (h1.trans hPA_c)
      rwa [Matrix.mulVec_mulVec, hPinvPC, Matrix.one_mulVec, Matrix.mulVec_smul] at h2
    have hBwC : (B.map Complex.ofReal)ᵀ *ᵥ wC = 0 := by
      have h1 : (B.map Complex.ofReal)ᵀ *ᵥ wC =
          ((Bᵀ * P⁻¹).map Complex.ofReal) *ᵥ ((Sum.elim u 0) ∘ eK.symm) := by
        have hBT : (B.map Complex.ofReal)ᵀ = Bᵀ.map Complex.ofReal := rfl
        dsimp only [wC, PinvC]; rw [hBT, Matrix.mulVec_mulVec, hmap_mul]
      rw [h1]; ext c
      have hsum : (((Bᵀ * P⁻¹).map Complex.ofReal) *ᵥ ((Sum.elim u 0) ∘ eK.symm)) c =
          ((((Bᵀ * P⁻¹).submatrix id eK).map Complex.ofReal) *ᵥ Sum.elim u 0) c := by
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply, id_eq,
          Function.comp_apply]
        rw [← Equiv.sum_comp eK]; refine Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hsum, hG]; simp [Matrix.mulVec, dotProduct]
    by_contra hnot; exact hhautus (not_lt.mp hnot) hwC_ne hAwC hBwC
  let K : Matrix (Fin k) (Fin d) ℝ := (Matrix.fromCols 0 K₃).submatrix id eK.symm * (P⁻¹)ᵀ
  refine ⟨K, ?_⟩
  let M_cl : Matrix (Fin d) (Fin d) ℝ := (P⁻¹)ᵀ * (A + B * K) * Pᵀ
  have hM_cl_blocks : M_cl.submatrix eK eK = Matrix.fromBlocks M₁ᵀ 0 M₂ᵀ (M₃ᵀ + G₁ᵀ * K₃) := by
    have hPinvTP : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPPinv, Matrix.transpose_one]
    have h1 : (P * Aᵀ * P⁻¹)ᵀ = (P⁻¹)ᵀ * A * Pᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : (Bᵀ * P⁻¹)ᵀ = (P⁻¹)ᵀ * B := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hM_cl_eq : M_cl =
        (P * Aᵀ * P⁻¹)ᵀ + (Bᵀ * P⁻¹)ᵀ * (Matrix.fromCols 0 K₃).submatrix id eK.symm := by
      dsimp only [M_cl, K]; rw [h1, h2, Matrix.mul_add, Matrix.add_mul]; congr 1
      rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc ((P⁻¹)ᵀ),
        Matrix.mul_assoc ((P⁻¹)ᵀ * (B * (Matrix.fromCols 0 K₃).submatrix id eK.symm)),
        hPinvTP, Matrix.mul_one, ← Matrix.mul_assoc ((P⁻¹)ᵀ)]
    rw [hM_cl_eq]; ext r_idx c_idx
    have hM_entry : (P * Aᵀ * P⁻¹) (eK c_idx) (eK r_idx) =
        (Matrix.fromBlocks M₁ M₂ 0 M₃) c_idx r_idx := by
      simpa [Matrix.submatrix_apply] using congrFun (congrFun hM c_idx) r_idx
    have hG_entry : ∀ c : Fin k, (Bᵀ * P⁻¹) c (eK r_idx) = (Matrix.fromCols 0 G₁) c r_idx :=
      fun c ↦ by simpa [Matrix.submatrix_apply] using congrFun (congrFun hG c) r_idx
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply,
      id_eq, Equiv.symm_apply_apply, hM_entry, hG_entry]
    rcases r_idx with i | j <;> rcases c_idx with i' | j' <;>
      simp [Matrix.mul_apply]
  let b : Fin (d - rK) ⊕ Fin rK → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let L_blk := Matrix.fromBlocks M₁ᵀ 0 M₂ᵀ (M₃ᵀ + G₁ᵀ * K₃)
  have hb_tri : L_blk.IsLowerBlockTriangularBy b b := by
    rw [Matrix.isLowerBlockTriangularBy_iff]
    rintro (i | j) (i' | j') hlt <;> simp [b, L_blk] at hlt ⊢
  have hL_hurw : L_blk.IsHurwitzStable := by
    rw [hb_tri.isHurwitzStable_iff]; intro a; fin_cases a
    · let e₀ : Fin (d - rK) ≃ {x : Fin (d - rK) ⊕ Fin rK // b x = 0} :=
        { toFun := fun i ↦ ⟨Sum.inl i, rfl⟩
          invFun := fun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, h⟩ => False.elim (by simp [b] at h)
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp [b] at hx ⊢ }
      change (diagFiberBlock b b L_blk 0).IsHurwitzStable
      rw [← Matrix.isHurwitzStable_reindex_iff e₀.symm]
      convert hM₁_hurw using 1; ext i i'; simp [Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.diagFiberBlock_apply, e₀, L_blk]
    · let e₁ : Fin rK ≃ {x : Fin (d - rK) ⊕ Fin rK // b x = 1} :=
        { toFun := fun j ↦ ⟨Sum.inr j, rfl⟩
          invFun := fun | ⟨Sum.inr j, _⟩ => j | ⟨Sum.inl _, h⟩ => False.elim (by simp [b] at h)
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp [b] at hx ⊢ }
      change (diagFiberBlock b b L_blk 1).IsHurwitzStable
      rw [← Matrix.isHurwitzStable_reindex_iff e₁.symm]
      convert hK₃_hurw using 1; ext j j'; simp [Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.diagFiberBlock_apply, e₁, L_blk]
  have hM_cl_hurw : M_cl.IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_reindex_iff eK.symm]; simpa [hM_cl_blocks] using hL_hurw
  have hchar_eq : M_cl.charpoly = (A + B * K).charpoly := by
    have hPT : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hPinvP, Matrix.transpose_one]
    calc M_cl.charpoly = (((P⁻¹)ᵀ * (A + B * K)) * Pᵀ).charpoly := rfl
      _ = (Pᵀ * ((P⁻¹)ᵀ * (A + B * K))).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((Pᵀ * (P⁻¹)ᵀ) * (A + B * K)).charpoly := by rw [Matrix.mul_assoc]
      _ = (A + B * K).charpoly := by rw [hPT, Matrix.one_mul]
  rw [Matrix.isHurwitzStable_iff] at hM_cl_hurw ⊢; rwa [← hchar_eq]

private lemma isContinuousStabilizable_of_hautus
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hhautus : ∀ {lam : ℂ}, 0 ≤ lam.re → ∀ {w : n → ℂ}, w ≠ 0 →
      (A.map Complex.ofReal)ᵀ *ᵥ w = lam • w → (B.map Complex.ofReal)ᵀ *ᵥ w ≠ 0) :
    Matrix.IsContinuousStabilizable A B := by
  let d := Fintype.card n; let k := Fintype.card m
  let eN : n ≃ Fin d := Fintype.equivFin n; let eM : m ≃ Fin k := Fintype.equivFin m
  let A' : Matrix (Fin d) (Fin d) ℝ := A.reindex eN eN
  let B' : Matrix (Fin d) (Fin k) ℝ := B.reindex eN eM
  obtain ⟨K', hK'⟩ := isContinuousStabilizable_of_hautus_fin (A := A') (B := B') (by
    intro lam hre w hw hAw
    have hw_ne : w ∘ eN ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by simpa using congrFun h0 (eN.symm i))
    have hAw' : (A.map Complex.ofReal)ᵀ *ᵥ (w ∘ eN) = lam • (w ∘ eN) := by
      ext a; have ha := congrFun hAw (eN a)
      simp only [A', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.map_apply, Equiv.symm_apply_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul] at ha ⊢
      rw [← Equiv.sum_comp eN] at ha; simpa only [Equiv.symm_apply_apply] using ha
    have hBw' := hhautus hre hw_ne hAw'
    intro hBw; apply hBw'; ext c; have hc := congrFun hBw (eM c)
    simp only [B', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.map_apply,
      Function.comp_apply] at hc ⊢
    rw [← Equiv.sum_comp eN] at hc
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using hc)
  refine ⟨K'.reindex eM.symm eN.symm, ?_⟩
  rw [← Matrix.isHurwitzStable_reindex_iff eN]
  convert hK' using 1; ext i j
  simp only [A', B', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.mul_apply, Equiv.symm_symm]
  rw [← Equiv.sum_comp eM]; simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private noncomputable def edgeLaplacian (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) : Matrix (NonRoot r) (NonRoot r) ℝ :=
  Matrix.of fun e₁ e₂ ↦ weightedFlowRow W hT e₁.1 e₂ - weightedFlowRow W hT (hT.parent e₁) e₂

private lemma sum_weightedFlowRow_mul_diff
    {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (z : V → ℂ) (i : V) :
    ∑ j : V, (W i j : ℂ) * (z j - z i) =
      ∑ e : NonRoot r, (weightedFlowRow W hT i e : ℂ) * (z (hT.parent e) - z e.1) := by
  have hre := congrFun
    (neighborInfo_eq_weightedFlowRow hW hT (fun u (_ : Unit) ↦ (z u).re) i) ()
  have him := congrFun
    (neighborInfo_eq_weightedFlowRow hW hT (fun u (_ : Unit) ↦ (z u).im) i) ()
  apply Complex.ext
  · simpa [neighborInfo_apply, fundamentalEdgeState_apply, Complex.re_sum, smul_eq_mul] using hre
  · simpa [neighborInfo_apply, fundamentalEdgeState_apply, Complex.im_sum, smul_eq_mul] using him

private lemma edgeLaplacian_eigenvalue_re_pos
    {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    {mu : ℂ} {v : NonRoot r → ℂ} (hv : v ≠ 0)
    (heig : ((edgeLaplacian W hT).map Complex.ofReal) *ᵥ v = mu • v) :
    0 < mu.re := by
  let x : V → ℂ := fun i ↦ -∑ e ∈ pathAncestors hT i, v e
  have hxr : x r = 0 := by simp [x, pathAncestors_root]
  have hx_edge : ∀ e : NonRoot r, x (hT.parent e) - x e.1 = v e := fun e ↦ by
    dsimp only [x]
    rw [pathAncestors_ne_root hT e.2,
      Finset.sum_insert (self_not_mem_pathAncestors_parent hT e)]; ring
  let g : V → ℂ := fun i ↦ (∑ j : V, (W i j : ℂ) * (x j - x i)) + mu * x i
  have hg_parent : ∀ e : NonRoot r, g e.1 = g (hT.parent e) := by
    intro e; apply sub_eq_zero.mp; dsimp only [g]
    rw [sum_weightedFlowRow_mul_diff hW hT x e.1,
      sum_weightedFlowRow_mul_diff hW hT x (hT.parent e)]
    simp_rw [hx_edge]
    have heig_e : ∑ e' : NonRoot r,
        ((weightedFlowRow W hT e.1 e' - weightedFlowRow W hT (hT.parent e) e' : ℝ) : ℂ) * v e' =
        mu * v e := by
      simpa [edgeLaplacian, Matrix.mulVec, dotProduct] using congrFun heig e
    have hdiff_sum :
        (∑ e' : NonRoot r, (weightedFlowRow W hT e.1 e' : ℂ) * v e') -
          (∑ e' : NonRoot r, (weightedFlowRow W hT (hT.parent e) e' : ℂ) * v e') =
        mu * v e := by
      rw [← Finset.sum_sub_distrib]; convert heig_e using 2 with e'; simp [sub_mul]
    have hx_sub := hx_edge e
    linear_combination hdiff_sum - mu * hx_sub
  have hg_const : ∀ i : V, g i = g r := by
    intro i
    induction hd : T.reverse.inTreeDepth r i using Nat.strong_induction_on generalizing i with
    | ind d ih =>
      by_cases hi : i = r
      · subst hi; rfl
      · have hlt : T.reverse.inTreeDepth r (hT.parent ⟨i, hi⟩) < d :=
          hd ▸ hT.inTreeDepth_parent_lt ⟨i, hi⟩
        rw [hg_parent ⟨i, hi⟩, ih _ hlt (hT.parent ⟨i, hi⟩) rfl]
  by_cases hmu0 : mu = 0
  · exfalso
    by_cases hgr0 : g r = 0
    · have hx_lap : ∀ i : V, ∑ j : V, (W i j : ℂ) * (x j - x i) = 0 := fun i ↦ by
        have hi := hg_const i; rw [hgr0] at hi; simpa [g, hmu0] using hi
      have hx_ne : x ≠ 0 := fun hx0 ↦ hv (funext fun e ↦ by
        have := hx_edge e; simp [hx0] at this; exact this.symm)
      obtain ⟨i_max, -, hi_max⟩ :=
        Finset.univ.exists_max_image (fun i : V ↦ ‖x i‖) ⟨r, Finset.mem_univ r⟩
      let M := ‖x i_max‖
      have hM_pos : 0 < M := by
        obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hx_ne
        exact lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi_max i₁ (Finset.mem_univ i₁))
      let S_max : Finset V := Finset.univ.filter (fun i : V ↦ ‖x i‖ = M)
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
        S_max.exists_min_image (fun i : V ↦ T.reverse.inTreeDepth r i)
          ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hi₀_norm : ‖x i₀‖ = M := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_ne_r : i₀ ≠ r := fun hir ↦ by
        subst hir; rw [hxr, norm_zero] at hi₀_norm; linarith
      let e₀ : NonRoot r := ⟨i₀, hi₀_ne_r⟩; let p₀ : V := hT.parent e₀
      have hp₀_lt : ‖x p₀‖ < M := by
        refine lt_of_le_of_ne (hi_max p₀ (Finset.mem_univ p₀)) fun heq ↦ ?_
        have hdepth_le := hi₀_min p₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        have hdepth_lt : T.reverse.inTreeDepth r p₀ < T.reverse.inTreeDepth r i₀ :=
          hT.inTreeDepth_parent_lt e₀
        omega
      let S_w : ℝ := ∑ j : V, W i₀ j
      have hWp_pos : 0 < W i₀ p₀ := hT.parent_weight_pos e₀
      have hSw_pos : 0 < S_w :=
        Finset.sum_pos' (fun j _ ↦ hW i₀ j) ⟨p₀, Finset.mem_univ p₀, hWp_pos⟩
      have hbal : (S_w : ℂ) * x i₀ = ∑ j : V, (W i₀ j : ℂ) * x j := by
        have h0 := hx_lap i₀
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum] at h0
        exact (sub_eq_zero.mp h0).symm
      have hnorm_le : S_w * M ≤ ∑ j : V, W i₀ j * ‖x j‖ := by
        calc S_w * M = ‖(S_w : ℂ) * x i₀‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hSw_pos.le, hi₀_norm]
          _ = ‖∑ j : V, (W i₀ j : ℂ) * x j‖ := by rw [hbal]
          _ ≤ ∑ j : V, ‖(W i₀ j : ℂ) * x j‖ := norm_sum_le _ _
          _ = ∑ j : V, W i₀ j * ‖x j‖ := Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW i₀ j)]
      have hnorm_lt : ∑ j : V, W i₀ j * ‖x j‖ < S_w * M := by
        calc ∑ j : V, W i₀ j * ‖x j‖ < ∑ j : V, W i₀ j * M :=
              Finset.sum_lt_sum
                (fun j _ ↦ mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (hW i₀ j))
                ⟨p₀, Finset.mem_univ p₀, mul_lt_mul_of_pos_left hp₀_lt hWp_pos⟩
          _ = S_w * M := by rw [← Finset.sum_mul]
      linarith
    · let u : V → ℝ := fun i ↦ ((g r)⁻¹ * x i).re
      have hu_lap : ∀ i : V, ∑ j : V, W i j * (u j - u i) = 1 := by
        intro i
        have hi : ∑ j : V, (W i j : ℂ) * (x j - x i) = g r := by
          simpa [g, hmu0] using hg_const i
        have h1 : ((g r)⁻¹ * ∑ j : V, (W i j : ℂ) * (x j - x i)).re = 1 := by
          rw [hi, inv_mul_cancel₀ hgr0, Complex.one_re]
        rw [Finset.mul_sum, Complex.re_sum] at h1
        convert h1 using 2 with j
        have hmul : (g r)⁻¹ * ((W i j : ℂ) * (x j - x i)) =
            (W i j : ℂ) * ((g r)⁻¹ * x j - (g r)⁻¹ * x i) := by ring
        rw [hmul, Complex.re_ofReal_mul, Complex.sub_re]
      obtain ⟨i_max, -, hi_max⟩ := Finset.univ.exists_max_image u ⟨r, Finset.mem_univ r⟩
      have hle0 : ∑ j : V, W i_max j * (u j - u i_max) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
          (hW i_max j) (sub_nonpos.mpr (hi_max j (Finset.mem_univ j)))
      linarith [hu_lap i_max]
  · let z : V → ℂ := fun i ↦ x i - g r / mu
    have hz_edge : ∀ e : NonRoot r, z (hT.parent e) - z e.1 = v e := fun e ↦ by
      dsimp only [z]; rw [sub_sub_sub_cancel_right]; exact hx_edge e
    have hz_ne : z ≠ 0 := fun hz0 ↦ hv (funext fun e ↦ by
      have := hz_edge e; rw [hz0] at this; simpa using this.symm)
    have hz_eig : ∀ i : V, (∑ j : V, (W i j : ℂ) * (z j - z i)) + mu * z i = 0 := by
      intro i; have hi := hg_const i; dsimp only [z, g] at hi ⊢
      simp only [sub_sub_sub_cancel_right]
      rw [mul_sub, mul_div_cancel₀ _ hmu0, ← add_sub_assoc, hi, sub_self]
    obtain ⟨i_max, -, hi_max⟩ :=
      Finset.univ.exists_max_image (fun i : V ↦ ‖z i‖) ⟨r, Finset.mem_univ r⟩
    have hz_max_pos : 0 < ‖z i_max‖ := by
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hz_ne
      exact lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi_max i₁ (Finset.mem_univ i₁))
    let S : ℝ := ∑ j : V, W i_max j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hW i_max j
    have hbal : ((S : ℂ) - mu) * z i_max = ∑ j : V, (W i_max j : ℂ) * z j := by
      have h0 := hz_eig i_max
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum] at h0
      linear_combination -h0
    have hnorm_mul : ‖(S : ℂ) - mu‖ * ‖z i_max‖ ≤ S * ‖z i_max‖ := by
      calc ‖(S : ℂ) - mu‖ * ‖z i_max‖ = ‖((S : ℂ) - mu) * z i_max‖ := (norm_mul _ _).symm
        _ = ‖∑ j : V, (W i_max j : ℂ) * z j‖ := by rw [hbal]
        _ ≤ ∑ j : V, ‖(W i_max j : ℂ) * z j‖ := norm_sum_le _ _
        _ = ∑ j : V, W i_max j * ‖z j‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW i_max j)]
        _ ≤ ∑ j : V, W i_max j * ‖z i_max‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (hW i_max j)
        _ = S * ‖z i_max‖ := by rw [← Finset.sum_mul]
    have hsq_le : Complex.normSq ((S : ℂ) - mu) ≤ S ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg ((S : ℂ) - mu)])
        (le_of_mul_le_mul_right hnorm_mul hz_max_pos)
    have hnsq_expand : Complex.normSq ((S : ℂ) - mu) = (S - mu.re) ^ 2 + mu.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    have hmu_nsq_pos : 0 < mu.re ^ 2 + mu.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hmu0
    rw [hnsq_expand] at hsq_le; nlinarith

private lemma closedLoopEdgeMatrix_const_gain
    {W : Matrix V V ℝ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K₀ : Matrix m n ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    closedLoopEdgeMatrix A B W (fun _ ↦ K₀) hT =
      (1 : Matrix (NonRoot r) (NonRoot r) ℝ) ⊗ₖ A - (edgeLaplacian W hT) ⊗ₖ (B * K₀) := by
  rw [closedLoopEdgeMatrix_eq_sum, centralizedA_def]
  ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, kroneckerMap_apply,
    Matrix.of_apply, dstIncidenceMatrix_def, edgeLaplacian]
  have hsum : (∑ i : V,
      ((if i = hT.parent e₁ then (1 : ℝ) else 0) - (if i = e₁.1 then 1 else 0)) *
        weightedFlowRow W hT i e₂ * (B * K₀) a₁ a₂) =
      (weightedFlowRow W hT (hT.parent e₁) e₂ - weightedFlowRow W hT e₁.1 e₂) *
        (B * K₀) a₁ a₂ := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]
  ring

private lemma isHurwitzStable_closedLoopEdgeMatrix_care
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (hstab : Matrix.IsContinuousStabilizable A B) :
    ∃ K : V → Matrix m n ℝ, (closedLoopEdgeMatrix A B W K hT).IsHurwitzStable := by
  have : DecidableEq m := Classical.decEq m
  have hobs : Matrix.IsObservable A (1 : Matrix n n ℝ) := by
    rw [Matrix.isObservable_iff_forall_fin]; intro v hv
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Subsingleton.elim v 0
    · simpa using hv ⟨0, Fintype.card_pos⟩
  obtain ⟨⟨P, ⟨hP_pos, hP_care⟩, -⟩, -⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable
      (C := (1 : Matrix n n ℝ)) (R := (1 : Matrix m m ℝ)) Matrix.PosDef.one hstab hobs
  have hP_symm : P.IsSymm := hP_care.1
  have hP_are : Aᵀ * P + P * A + 1 = P * B * Bᵀ * P := by
    have hres := hP_care.2
    rw [Matrix.careResidual_def, Matrix.transpose_one, Matrix.mul_one, inv_one,
      Matrix.mul_one] at hres
    exact eq_of_sub_eq_zero ((by abel :
      Aᵀ * P + P * A + 1 - P * B * Bᵀ * P = Aᵀ * P + P * A - P * B * Bᵀ * P + 1).trans hres)
  let L_edge := edgeLaplacian W hT
  let pL : ℂ[X] := (L_edge.map Complex.ofReal).charpoly
  let c : ℝ := 1 + (pL.roots.map fun mu : ℂ ↦ (2 * mu.re)⁻¹).sum
  have hc_bound : ∀ mu : ℂ, Polynomial.IsRoot pL mu → 1 ≤ 2 * c * mu.re := by
    intro mu hroot
    have hmem : mu ∈ pL.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot
    have hpos_of_root : ∀ z : ℂ, Polynomial.IsRoot pL z → 0 < z.re := fun z hz ↦ by
      obtain ⟨y, hy_ne, hy_eig⟩ := exists_eigenvector_of_isRoot_charpoly hz
      exact edgeLaplacian_eigenvalue_re_pos hW hT hy_ne hy_eig
    have hre_pos := hpos_of_root mu hroot
    have hinv_le : (2 * mu.re)⁻¹ ≤ (pL.roots.map fun z : ℂ ↦ (2 * z.re)⁻¹).sum := by
      refine Multiset.single_le_sum (fun x hx ↦ ?_) _ (Multiset.mem_map.mpr ⟨mu, hmem, rfl⟩)
      obtain ⟨z, hz_mem, rfl⟩ := Multiset.mem_map.mp hx
      have hz_pos := hpos_of_root z
        ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz_mem)
      positivity
    have hc_ge : (2 * mu.re)⁻¹ ≤ c := by dsimp only [c]; linarith
    have h1 := mul_le_mul_of_nonneg_left hc_ge (by linarith : 0 ≤ 2 * mu.re)
    rw [mul_inv_cancel₀ (by linarith)] at h1; linarith
  let K : V → Matrix m n ℝ := fun _ ↦ c • (Bᵀ * P)
  refine ⟨K, ?_⟩
  let M_cl := closedLoopEdgeMatrix A B W K hT
  have hM_cl_eq : M_cl =
      (1 : Matrix (NonRoot r) (NonRoot r) ℝ) ⊗ₖ A - L_edge ⊗ₖ (c • (B * Bᵀ * P)) := by
    dsimp only [M_cl, K, L_edge]
    rw [closedLoopEdgeMatrix_const_gain, Matrix.mul_smul, Matrix.mul_assoc]
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro lam v hv_ne hv_eig
  let Aℂ := A.map Complex.ofReal; let Bℂ := B.map Complex.ofReal; let Pℂ := P.map Complex.ofReal
  let Lℂ := L_edge.map Complex.ofReal; let Mℂ := M_cl.map Complex.ofReal
  have hMℂ_eq : Mℂ =
      (1 : Matrix (NonRoot r) (NonRoot r) ℂ) ⊗ₖ Aℂ - Lℂ ⊗ₖ ((c : ℂ) • (Bℂ * Bℂᴴ * Pℂ)) := by
    dsimp only [Mℂ]; rw [hM_cl_eq]; ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
    simp only [Matrix.map_apply, Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Aℂ, Bℂ, Pℂ, Lℂ]
    split_ifs <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let T_L : ((NonRoot r × n) → ℂ) →ₗ[ℂ] ((NonRoot r × n) → ℂ) :=
    (Lℂ ⊗ₖ (1 : Matrix n n ℂ)).mulVecLin
  have hcomm_M : (Lℂ ⊗ₖ (1 : Matrix n n ℂ)) * Mℂ = Mℂ * (Lℂ ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [hMℂ_eq, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  let V_lam : Submodule ℂ ((NonRoot r × n) → ℂ) :=
    LinearMap.ker (lam • LinearMap.id - Mℂ.mulVecLin)
  have hv_mem : v ∈ V_lam := by
    change Mℂ *ᵥ v = lam • v at hv_eig
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply, hv_eig, sub_self]
  have : Nontrivial V_lam := ⟨⟨⟨v, hv_mem⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
  have hT_maps : ∀ u ∈ V_lam, T_L u ∈ V_lam := by
    intro u hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply] at hu
    have hMu : Mℂ *ᵥ u = lam • u := (sub_eq_zero.mp hu).symm
    have h1 : Mℂ.mulVecLin (T_L u) = lam • (T_L u) := by
      dsimp only [T_L]
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hcomm_M,
        ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_smul]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      h1, sub_self]
  obtain ⟨mu, hmu_eig⟩ := Module.End.exists_eigenvalue (T_L.restrict hT_maps)
  obtain ⟨v₀, hv₀_has⟩ := hmu_eig.exists_hasEigenvector
  have hv₀_val_ne : (v₀ : (NonRoot r × n) → ℂ) ≠ 0 := fun h0 ↦ hv₀_has.2 (Subtype.ext h0)
  have hv₀_TL : (Lℂ ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (v₀ : (NonRoot r × n) → ℂ) =
      mu • (v₀ : (NonRoot r × n) → ℂ) := by
    simpa [T_L] using congrArg Subtype.val hv₀_has.apply_eq_smul
  have hv₀_M : Mℂ *ᵥ (v₀ : (NonRoot r × n) → ℂ) = lam • (v₀ : (NonRoot r × n) → ℂ) := by
    have hmem := v₀.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply] at hmem
    exact (sub_eq_zero.mp hmem).symm
  obtain ⟨⟨e₁, a₁⟩, he₁a₁⟩ := Function.ne_iff.mp hv₀_val_ne
  let y : NonRoot r → ℂ := fun e ↦ (v₀ : (NonRoot r × n) → ℂ) (e, a₁)
  have hy_ne : y ≠ 0 := fun h0 ↦ he₁a₁ (congrFun h0 e₁)
  have hy_eig : Lℂ *ᵥ y = mu • y := by
    ext e; simpa [y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply] using congrFun hv₀_TL (e, a₁)
  have hmu_root : Polynomial.IsRoot pL mu := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨y, hy_ne, by rw [scalar_sub_mulVec, sub_eq_zero, hy_eig]⟩
  have hmu_bound : 1 ≤ 2 * c * mu.re := hc_bound mu hmu_root
  let w : n → ℂ := fun a ↦ (v₀ : (NonRoot r × n) → ℂ) (e₁, a)
  have hw_ne : w ≠ 0 := fun h0 ↦ he₁a₁ (congrFun h0 a₁)
  have hL_row : ∀ b : n, ∑ e' : NonRoot r, Lℂ e₁ e' * (v₀ : (NonRoot r × n) → ℂ) (e', b) =
      mu * w b := fun b ↦ by
    simpa [w, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply] using congrFun hv₀_TL (e₁, b)
  have hw_eig : Aℂ *ᵥ w - ((c : ℂ) * mu) • ((Bℂ * Bℂᴴ * Pℂ) *ᵥ w) = lam • w := by
    ext a; have ha := congrFun hv₀_M (e₁, a)
    rw [hMℂ_eq, Matrix.sub_mulVec, Pi.sub_apply] at ha
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply] at ha ⊢
    have h1 : (∑ e' : NonRoot r, ∑ b : n,
        (if e₁ = e' then (1 : ℂ) else 0) * Aℂ a b * (v₀ : (NonRoot r × n) → ℂ) (e', b)) =
        ∑ b : n, Aℂ a b * w b := by
      have hinner : ∀ e' : NonRoot r,
          (∑ b : n,
            (if e₁ = e' then (1 : ℂ) else 0) * Aℂ a b * (v₀ : (NonRoot r × n) → ℂ) (e', b)) =
            if e₁ = e' then ∑ b : n, Aℂ a b * w b else 0 := fun e' ↦ by
        by_cases hee : e₁ = e' <;> simp_all [w]
      simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 : (∑ e' : NonRoot r, ∑ b : n,
        Lℂ e₁ e' * ((c : ℂ) * (Bℂ * Bℂᴴ * Pℂ) a b) * (v₀ : (NonRoot r × n) → ℂ) (e', b)) =
        (c : ℂ) * mu * ∑ b : n, (Bℂ * Bℂᴴ * Pℂ) a b * w b := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hfactor : (∑ e' : NonRoot r,
          Lℂ e₁ e' * ((c : ℂ) * (Bℂ * Bℂᴴ * Pℂ) a b) * (v₀ : (NonRoot r × n) → ℂ) (e', b)) =
          ((c : ℂ) * (Bℂ * Bℂᴴ * Pℂ) a b) *
            ∑ e' : NonRoot r, Lℂ e₁ e' * (v₀ : (NonRoot r × n) → ℂ) (e', b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e' _ ↦ by ring
      rw [hfactor, hL_row b]; ring
    rwa [h1, h2] at ha
  have hP_pos_re : 0 < (star w ⬝ᵥ (Pℂ *ᵥ w)).re := by
    have hre_split : (star w ⬝ᵥ (Pℂ *ᵥ w)).re =
        (fun a ↦ (w a).re) ⬝ᵥ (P *ᵥ fun a ↦ (w a).re) +
          (fun a ↦ (w a).im) ⬝ᵥ (P *ᵥ fun a ↦ (w a).im) := by
      simp only [dotProduct, Matrix.mulVec, Pℂ, Matrix.map_apply, Complex.re_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre_split]
    have hre_nn := hP_pos.posSemidef.dotProduct_mulVec_nonneg (fun a ↦ (w a).re)
    have him_nn := hP_pos.posSemidef.dotProduct_mulVec_nonneg (fun a ↦ (w a).im)
    by_cases hre0 : (fun a ↦ (w a).re) = 0
    · exact add_pos_of_nonneg_of_pos hre_nn (hP_pos.dotProduct_mulVec_pos fun him0 ↦
        hw_ne (funext fun a ↦ Complex.ext (congrFun hre0 a) (congrFun him0 a)))
    · exact add_pos_of_pos_of_nonneg (hP_pos.dotProduct_mulVec_pos hre0) him_nn
  let qB : ℝ := ∑ j : m, Complex.normSq (((Bℂᴴ * Pℂ) *ᵥ w) j)
  have hqB_nn : 0 ≤ qB := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hPℂH : Pℂᴴ = Pℂ := by ext a b; simp [Pℂ, Matrix.conjTranspose_apply, hP_symm.apply a b]
  have hqB_eq : star w ⬝ᵥ ((Pℂ * Bℂ * Bℂᴴ * Pℂ) *ᵥ w) = (qB : ℂ) := by
    have hassoc : Pℂ * Bℂ * Bℂᴴ * Pℂ = (Bℂᴴ * Pℂ)ᴴ * (Bℂᴴ * Pℂ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPℂH, Matrix.mul_assoc,
        Matrix.mul_assoc]
    rw [hassoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star]
    simp only [qB, dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj]
  have hPA_dot : star w ⬝ᵥ ((Pℂ * Aℂ) *ᵥ w) =
      lam * (star w ⬝ᵥ (Pℂ *ᵥ w)) + (c : ℂ) * mu * (qB : ℂ) := by
    rw [← Matrix.mulVec_mulVec, eq_add_of_sub_eq hw_eig, Matrix.mulVec_add, dotProduct_add,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Pℂ,
      ← Matrix.mul_assoc Pℂ, hqB_eq]
  have hAP_dot : star w ⬝ᵥ ((Aℂᴴ * Pℂ) *ᵥ w) =
      starRingEnd ℂ lam * (star w ⬝ᵥ (Pℂ *ᵥ w)) + (c : ℂ) * starRingEnd ℂ mu * (qB : ℂ) := by
    have hP_im : (star w ⬝ᵥ (Pℂ *ᵥ w)).im = 0 := by
      have hsub : (star w ⬝ᵥ (Pℂ *ᵥ w)).im =
          (∑ a : n, ∑ b : n, (w a).re * P a b * (w b).im) -
            (∑ a : n, ∑ b : n, (w a).im * P a b * (w b).re) := by
        simp only [dotProduct, Matrix.mulVec, Pℂ, Matrix.map_apply, Complex.im_sum,
          Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.star_apply, RCLike.star_def,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsub, Finset.sum_comm, sub_eq_zero]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [hP_symm.apply a b]; ring
    have hconj : star w ⬝ᵥ ((Aℂᴴ * Pℂ) *ᵥ w) = starRingEnd ℂ (star w ⬝ᵥ ((Pℂ * Aℂ) *ᵥ w)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Pℂ,
        Matrix.map_apply, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun c _ ↦ by rw [hP_symm.apply c b]; ring
    simp only [hconj, hPA_dot, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_eq_iff_im.mpr hP_im]
  have hcare_map : Aℂᴴ * Pℂ + Pℂ * Aℂ + 1 = Pℂ * Bℂ * Bℂᴴ * Pℂ := by
    ext a b
    simpa [Aℂ, Bℂ, Pℂ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      apply_ite Complex.ofReal] using congrArg Complex.ofReal (congrFun (congrFun hP_are a) b)
  have hlyap_dot : star w ⬝ᵥ ((Aℂᴴ * Pℂ + Pℂ * Aℂ) *ᵥ w) = (qB : ℂ) - star w ⬝ᵥ w := by
    rw [eq_sub_of_add_eq hcare_map, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hqB_eq]
  have hcomb : (qB : ℂ) - star w ⬝ᵥ w =
      (lam + starRingEnd ℂ lam) * (star w ⬝ᵥ (Pℂ *ᵥ w)) +
        (c : ℂ) * (mu + starRingEnd ℂ mu) * (qB : ℂ) := by
    rw [← hlyap_dot, Matrix.add_mulVec, dotProduct_add, hAP_dot, hPA_dot]; ring
  have hcomb_re := congrArg Complex.re hcomb
  have hlam_add : lam + starRingEnd ℂ lam = ((2 * lam.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hmu_add : mu + starRingEnd ℂ mu = ((2 * mu.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hw_normSq : (star w ⬝ᵥ w).re = ∑ a : n, Complex.normSq (w a) := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hlam_add, hmu_add, Complex.sub_re, Complex.ofReal_re, hw_normSq, Complex.add_re,
    Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    at hcomb_re
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw_ne
  have hw_pos : 0 < ∑ a : n, Complex.normSq (w a) :=
    Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
  nlinarith

private theorem exists_isAsymptoticConsensus_of_bipartiteRank
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (hrank : ∀ {lam : ℂ}, Polynomial.IsRoot (A.map Complex.ofReal).charpoly lam → 0 ≤ lam.re →
      ∀ s : Finset V,
        Fintype.card (NonRoot r) * Fintype.card n ≤
          (bipartiteSystemMatrix A B W hT s lam).rank) :
    ∃ K : V → Matrix m n ℝ, IsAsymptoticConsensus A B W K := by
  rcases isEmpty_or_nonempty (NonRoot r) with hemp | hne
  · refine ⟨fun _ ↦ 0, ?_⟩
    rw [isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW hT,
      Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro lam v hv _
    exact absurd (Subsingleton.elim v 0) hv
  · obtain ⟨e₀⟩ := hne
    have hhautus : ∀ {lam : ℂ}, 0 ≤ lam.re → ∀ {w : n → ℂ}, w ≠ 0 →
        (A.map Complex.ofReal)ᵀ *ᵥ w = lam • w → (B.map Complex.ofReal)ᵀ *ᵥ w ≠ 0 :=
      fun {lam} hre {w} hw hAw ↦
        hautus_stabilizable_of_bipartiteRank_univ hT e₀
          (fun hroot hre' ↦ hrank hroot hre' Finset.univ) hre hw hAw
    have hstab : Matrix.IsContinuousStabilizable A B :=
      isContinuousStabilizable_of_hautus hhautus
    obtain ⟨K, hK_hurw⟩ := isHurwitzStable_closedLoopEdgeMatrix_care hW hT hstab
    exact ⟨K, (isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW hT).mpr hK_hurw⟩

/-- **Lemma 2 (`ccdc.tex:184-187`)**: under nonnegative communication weights `0 ≤ W i j` and a
directed spanning tree `T` rooted at `r`, there exists a decentralized static feedback protocol
`K : V → Matrix m n ℝ` achieving asymptotic state consensus if and only if `(C^*, A^*, B^*)` has no
decentralized fixed mode in the closed right half-plane (`0 ≤ lam.re`). -/
theorem lemma2_exists_isAsymptoticConsensus_iff
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    (∃ K : V → Matrix m n ℝ, IsAsymptoticConsensus A B W K) ↔
      ∀ lam : ℂ, 0 ≤ lam.re → ¬ isDecentralizedFixedMode A B W hT lam := by
  constructor
  · intro hex lam hre hdfm
    obtain ⟨K, hcons⟩ := hex
    exact not_isAsymptoticConsensus_of_exists_unstable_isDecentralizedFixedMode
      hW hT ⟨lam, hre, hdfm⟩ K hcons
  · intro hno
    exact exists_isAsymptoticConsensus_of_bipartiteRank hW hT fun _ hre s ↦
      rank_bipartiteSystemMatrix_ge_of_not_isDecentralizedFixedMode A B W hT (hno _ hre) s

/-- **Lemma 2 (`ccdc.tex:184-187`, spectral form)**: asymptotic state consensus is achievable by
decentralized static feedback if and only if no eigenvalue `lam` of `A` with `0 ≤ lam.re` is a
decentralized fixed mode of `(C^*, A^*, B^*)`. -/
theorem lemma2_exists_isAsymptoticConsensus_iff_not_in_unstable_A_spectrum
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    (∃ K : V → Matrix m n ℝ, IsAsymptoticConsensus A B W K) ↔
      ∀ lam : ℂ, Polynomial.IsRoot (A.map Complex.ofReal).charpoly lam → 0 ≤ lam.re →
        ¬ isDecentralizedFixedMode A B W hT lam := by
  rw [lemma2_exists_isAsymptoticConsensus_iff hW hT]
  exact ⟨fun h lam _ hre hdfm ↦ h lam hre hdfm,
    fun h lam hre hdfm ↦ h lam (isDecentralizedFixedMode_isRoot_charpoly_A hT hdfm) hre hdfm⟩

/-- **Theorem 1 (`ccdc.tex:190-206`, Anderson–Clements bipartite rank condition)**: under
nonnegative communication weights `0 ≤ W i j` and a directed spanning tree `T` rooted at `r`, there
exists a decentralized static feedback protocol `K : V → Matrix m n ℝ` achieving asymptotic state
consensus if and only if for every eigenvalue `lam` of `A` in the closed right half-plane
(`0 ≤ lam.re`) and every vertex bipartition `(s, sᶜ)` of `V`,
`Fintype.card (NonRoot r) * Fintype.card n ≤ (bipartiteSystemMatrix A B W hT s lam).rank`. -/
theorem theorem1_exists_isAsymptoticConsensus_iff_bipartiteRank
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    (∃ K : V → Matrix m n ℝ, IsAsymptoticConsensus A B W K) ↔
      ∀ {lam : ℂ}, Polynomial.IsRoot (A.map Complex.ofReal).charpoly lam → 0 ≤ lam.re →
        ∀ s : Finset V,
          Fintype.card (NonRoot r) * Fintype.card n ≤
            (bipartiteSystemMatrix A B W hT s lam).rank :=
  ⟨fun hex {_} _ hre s ↦ theorem1_bipartiteRank_of_isAsymptoticConsensus hW hT hex hre s,
    exists_isAsymptoticConsensus_of_bipartiteRank hW hT⟩

end SufficiencyAndEquivalences

section TwoAgentWitnesses

private def twoAgentDst : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩

private theorem isDirectedSpanningTree_twoAgentDst :
    IsDirectedSpanningTree !![(0 : ℝ), 0; 1, 0] twoAgentDst 0 :=
  isDirectedSpanningTree_iff.mpr ⟨by rintro u v ⟨rfl, rfl⟩; norm_num,
    Digraph.isStrictRootedInTree_of_parentMap twoAgentDst.reverse 0
      (fun _ ↦ 0) (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
      (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [twoAgentDst, Digraph.reverse_adj])
      (fun u hu ↦ by fin_cases u <;> simp at hu ⊢)⟩

private lemma nonRoot_fin2_eq (e : NonRoot (0 : Fin 2)) : e = ⟨1, by decide⟩ := by
  rcases e with ⟨v, hv⟩
  fin_cases v
  · exact absurd rfl hv
  · rfl

private def nonRootFin2ProdEquiv (n : Type*) : NonRoot (0 : Fin 2) × n ≃ n where
  toFun p := p.2
  invFun a := (⟨1, by decide⟩, a)
  left_inv p := by rcases p with ⟨e, a⟩; exact Prod.ext (nonRoot_fin2_eq e).symm rfl
  right_inv _ := rfl

private lemma isHurwitzStable_one_kronecker_twoAgentDst {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ((1 : Matrix (NonRoot (0 : Fin 2)) (NonRoot (0 : Fin 2)) ℝ) ⊗ₖ M).IsHurwitzStable ↔
      M.IsHurwitzStable := by
  rw [← Matrix.isHurwitzStable_reindex_iff (nonRootFin2ProdEquiv n)]
  have hre : Matrix.reindex (nonRootFin2ProdEquiv n) (nonRootFin2ProdEquiv n)
      ((1 : Matrix (NonRoot (0 : Fin 2)) (NonRoot (0 : Fin 2)) ℝ) ⊗ₖ M) = M := by
    ext a b
    simp [nonRootFin2ProdEquiv, kroneckerMap_apply]
  rw [hre]

private lemma weightedFlowRow_twoAgentDst (i : Fin 2) (e : NonRoot (0 : Fin 2)) :
    weightedFlowRow !![(0 : ℝ), 0; 1, 0] isDirectedSpanningTree_twoAgentDst i e =
      if i = 1 then 1 else 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 1, 0]
  let hT := isDirectedSpanningTree_twoAgentDst
  have hW : ∀ a b : Fin 2, 0 ≤ W a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [W]
  have hparent : hT.parent ⟨1, by decide⟩ = 0 :=
    (hT.eq_parent_of_adj (u := 0) (v := ⟨1, by decide⟩) ⟨rfl, rfl⟩).symm
  let x : Fin 2 → (Fin 1 → ℝ) := fun v _ ↦ if v = 0 then 1 else 0
  have hni := congrFun (neighborInfo_eq_weightedFlowRow hW hT x i) 0
  have hsum : (∑ e' : NonRoot (0 : Fin 2),
      weightedFlowRow W hT i e' • fundamentalEdgeState hT x e') 0 =
      weightedFlowRow W hT i ⟨1, by decide⟩ := by
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem ⟨1, by decide⟩ (Finset.mem_univ _)]
    · simp [x, hparent]
    · intro e' _ he'
      exact absurd (nonRoot_fin2_eq e') he'
  rw [hsum] at hni
  rw [nonRoot_fin2_eq e, ← hni]
  fin_cases i <;> simp [W, x, Fin.sum_univ_two]

private lemma closedLoopEdgeMatrix_twoAgentDst {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Fin 2 → Matrix m n ℝ) :
    closedLoopEdgeMatrix A B !![(0 : ℝ), 0; 1, 0] K isDirectedSpanningTree_twoAgentDst =
      (1 : Matrix (NonRoot (0 : Fin 2)) (NonRoot (0 : Fin 2)) ℝ) ⊗ₖ (A - B * K 1) := by
  let hT := isDirectedSpanningTree_twoAgentDst
  have hparent : hT.parent ⟨1, by decide⟩ = 0 :=
    (hT.eq_parent_of_adj (u := 0) (v := ⟨1, by decide⟩) ⟨rfl, rfl⟩).symm
  rw [closedLoopEdgeMatrix_eq_sum, centralizedA_def]
  ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
  rw [nonRoot_fin2_eq e₁, nonRoot_fin2_eq e₂]
  simp only [Matrix.add_apply, Fin.sum_univ_two, kroneckerMap_apply,
    Matrix.one_apply, ite_true, one_mul, Matrix.of_apply, weightedFlowRow_twoAgentDst,
    dstIncidenceMatrix_def, hparent, Matrix.sub_apply]
  norm_num
  ring

/-- Non-degenerate non-vacuity witness for Lemma 2 and Theorem 1 on a 2-agent, 2-state, 1-input
harmonic oscillator (`A = !![0, 1; -1, 0]`, `B = !![1; 1]`, `W = !![0, 0; 1, 0]`, `r = 0`): the
plant has closed right-half-plane eigenvalue `Complex.I`, yet distributed static feedback
`K 1 = !![4, 0]` achieves asymptotic state consensus, no closed right-half-plane DFM exists, and
the Anderson–Clements bipartite rank condition holds for every vertex bipartition
`s : Finset (Fin 2)`. -/
theorem lemma2_theorem1_nonvacuous_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    (∀ i j : Fin 2, 0 ≤ W i j) ∧
    ∃ (T : Digraph (Fin 2)) (hT : IsDirectedSpanningTree W T 0),
      (Polynomial.IsRoot (A.map Complex.ofReal).charpoly Complex.I ∧ 0 ≤ Complex.I.re) ∧
      (∃ K : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ, IsAsymptoticConsensus A B W K) ∧
      (∀ lam : ℂ, 0 ≤ lam.re → ¬ isDecentralizedFixedMode A B W hT lam) ∧
      (∀ lam : ℂ, Polynomial.IsRoot (A.map Complex.ofReal).charpoly lam → 0 ≤ lam.re →
        ∀ s : Finset (Fin 2),
          Fintype.card (NonRoot (0 : Fin 2)) * Fintype.card (Fin 2) ≤
            (bipartiteSystemMatrix A B W hT s lam).rank) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let hT := isDirectedSpanningTree_twoAgentDst
  have hW : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W]
  have hI_root : Polynomial.IsRoot (A.map Complex.ofReal).charpoly Complex.I := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [A, Matrix.scalar_apply]
  let K : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun i ↦ if i = 1 then !![(4 : ℝ), 0] else 0
  have hM : A - B * K 1 = !![(-4 : ℝ), 1; -5, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, K]
    norm_num
  have hM_hurw : (A - B * K 1).IsHurwitzStable := by
    rw [hM, Matrix.isHurwitzStable_fin_two_iff]
    constructor <;> simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hcons : ∃ K : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ, IsAsymptoticConsensus A B W K := by
    refine ⟨K, (isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW hT).mpr ?_⟩
    rw [closedLoopEdgeMatrix_twoAgentDst, isHurwitzStable_one_kronecker_twoAgentDst]
    exact hM_hurw
  refine ⟨hW, twoAgentDst, hT, ⟨hI_root, by simp⟩, hcons,
    (lemma2_exists_isAsymptoticConsensus_iff hW hT).mp hcons,
    fun _ hroot hre s ↦
      (theorem1_exists_isAsymptoticConsensus_iff_bipartiteRank hW hT).mp hcons hroot hre s⟩

/-- **Erratum 1 counterexample (`ccdc.tex:179`)**: on `V = Fin 2`, `n = Fin 1`, `m = Fin 1`,
`A = 1`, `B = 1`, `W = !![0, 0; 1, 0]`, and root `r = 0`, the gain `K_good 1 = 2` yields closed-loop
edge matrix `-1` and achieves `IsAsymptoticConsensus`, while `lam = 1 : ℂ` is a closed
right-half-plane eigenvalue of `A^*` (`0 ≤ (1 : ℂ).re`) belonging to `literalUnionSpectrum A B W hT`
(via `K_bad = 0`), yet `¬ isDecentralizedFixedMode A B W hT 1`, refuting the literal combination of
Definition 1 (`ccdc.tex:179`) and Lemma 2 (`ccdc.tex:184-187`). -/
theorem erratum_literalUnionDef1_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    (∀ i j : Fin 2, 0 ≤ W i j) ∧
    ∃ (T : Digraph (Fin 2)) (hT : IsDirectedSpanningTree W T 0),
      (∃ K_good : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ, IsAsymptoticConsensus A B W K_good) ∧
      Polynomial.IsRoot ((centralizedA A (0 : Fin 2)).map Complex.ofReal).charpoly 1 ∧
      0 ≤ (1 : ℂ).re ∧
      literalUnionSpectrum A B W hT 1 ∧
      ¬ isDecentralizedFixedMode A B W hT 1 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let hT := isDirectedSpanningTree_twoAgentDst
  have hW : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W]
  let K_good : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 1 then 2 else 0
  have hcons_good : IsAsymptoticConsensus A B W K_good := by
    rw [isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW hT,
      closedLoopEdgeMatrix_twoAgentDst, isHurwitzStable_one_kronecker_twoAgentDst]
    have hsub : A - B * K_good 1 = -1 := by
      simp only [A, B, K_good, ite_true, one_mul]
      norm_num
    rw [hsub]
    exact Matrix.isHurwitzStable_neg_one
  have hrootA : Polynomial.IsRoot ((centralizedA A (0 : Fin 2)).map Complex.ofReal).charpoly 1 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, centralizedA_map_ofReal]
    have hzero : Matrix.scalar (NonRoot (0 : Fin 2) × Fin 1) (1 : ℂ) -
        (1 : Matrix (NonRoot (0 : Fin 2)) (NonRoot (0 : Fin 2)) ℂ) ⊗ₖ
          (A.map Complex.ofReal) = 0 := by
      ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
      rw [nonRoot_fin2_eq e₁, nonRoot_fin2_eq e₂]
      fin_cases a₁; fin_cases a₂
      simp [A, Matrix.scalar_apply]
    rw [hzero]
    have : Nonempty (NonRoot (0 : Fin 2) × Fin 1) := ⟨(⟨1, by decide⟩, 0)⟩
    exact Matrix.det_zero
  refine ⟨hW, twoAgentDst, hT, ⟨K_good, hcons_good⟩, hrootA, by norm_num,
    ⟨fun _ ↦ 0, by rw [closedLoopEdgeMatrix_zero]; exact hrootA⟩,
    fun hdfm ↦ not_isAsymptoticConsensus_of_exists_unstable_isDecentralizedFixedMode
      hW hT ⟨1, by norm_num, hdfm⟩ K_good hcons_good⟩

end TwoAgentWitnesses

end Papers.arxiv_2603_16182
