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
public import PaperLib.Analysis.Matrix.BlockTriangularHurwitz
public import PaperLib.LinearAlgebra.Matrix.BlockGershgorin

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Decentralized Minimal-Link Consensus Protocol Design via Directed Spanning Trees

This module formalizes Section 3 (`ccdc.tex:208-291`, Equations (17)–(23), Theorems 2 and 3) of
Chen and Zhao (`arXiv:2603.16182`), together with counterexamples documenting Errata 2 and 3 in
Section 3:

1. **DST-only minimal-link communication and Theorem 2 (`ccdc.tex:211-232`, Eq. (17))**:
   pruning the communication topology to the `N - 1` directed spanning tree (DST) arcs
   (`dstOnlyWeights`, `dstOnlyGain`) preserves the DST (`isDirectedSpanningTree_dstOnlyWeights`),
   reduces the distributed protocol to `u_r = 0` and `u_i = w_{i, k_i} K_i y_i`
   (`distributedControl_dstOnly`), and yields a block-triangular closed-loop fundamental edge
   system ordered by DST depth, proving asymptotic consensus whenever each local matrix
   `A - w_{i, k_i} B K_i` is Hurwitz (`theorem2_isAsymptoticConsensus_dstOnly`).
2. **Single-return-link minimal protocol and Theorem 3 (`ccdc.tex:234-286`, Eqs. (19)–(23))**:
   retaining a single incoming link `(n_l, r)` into the DST root (`singleReturnWeights`) yields
   the distributed control law `distributedControl_singleReturn` (Eqs. (19)–(20)) and the
   closed-loop block structure `singleReturnBlockMatrix`
   (`closedLoopEdgeMatrix_singleReturn_reindex`, Eq. (21)). Strict exclusion of every complex
   Feingold–Varga block Gershgorin region from the closed right half-plane `{ λ ∈ ℂ | 0 ≤ Re λ }`
   implies asymptotic consensus (`theorem3_isAsymptoticConsensus_singleReturn`), which in turn
   yields the corrected two-case Eq. (22)–(23) criterion
   (`theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23`, witnessed by
   `theorem3_singleReturn_witness`).
3. **Errata 2 and 3 counterexamples**:
   - `erratum2_invNorm_formula_counterexample`: refutes the Section 3 identity
     `(\|A⁻¹\|)⁻¹ = \min_i \sum_j |a_{ij}|` (`ccdc.tex:269`) on `[[1, 1], [1, -1]]`.
   - `erratum3_literalTheorem3_counterexample`: refutes the literal Theorem 3 criterion
     (`ccdc.tex:272-283`, Eqs. (22)–(23)) on a 3-agent path DST with a return link where the
     literal disc radii satisfy `3 < 5` and `5 < 6` yet the closed-loop edge matrix
     `[-6, 5; 3, -2]` has determinant `-3 < 0`.

## Main declarations

- `Papers.arxiv_2603_16182.dstOnlyWeights`, `Papers.arxiv_2603_16182.dstOnlyGain`,
  `Papers.arxiv_2603_16182.dstOnlyWeights_nonneg`,
  `Papers.arxiv_2603_16182.isDirectedSpanningTree_dstOnlyWeights`,
  `Papers.arxiv_2603_16182.distributedControl_dstOnly`.
- `Papers.arxiv_2603_16182.theorem2_isAsymptoticConsensus_dstOnly`.
- `Papers.arxiv_2603_16182.singleReturnWeights`,
  `Papers.arxiv_2603_16182.distributedControl_singleReturn`,
  `Papers.arxiv_2603_16182.singleReturnBlockMatrix`,
  `Papers.arxiv_2603_16182.closedLoopEdgeMatrix_singleReturn_reindex`,
  `Papers.arxiv_2603_16182.theorem3_isAsymptoticConsensus_singleReturn`,
  `Papers.arxiv_2603_16182.theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23`,
  `Papers.arxiv_2603_16182.theorem3_singleReturn_witness`.
- `Papers.arxiv_2603_16182.erratum2_invNorm_formula_counterexample`,
  `Papers.arxiv_2603_16182.erratum3_literalTheorem3_counterexample`.

## Source correspondence

- `ccdc.tex`, Section 3 (`ccdc.tex:208-291`):
  - Equation (17) (`ccdc.tex:211-218`): `dstOnlyWeights`, `dstOnlyGain`, `dstOnlyWeights_nonneg`,
    `isDirectedSpanningTree_dstOnlyWeights`, `distributedControl_dstOnly`.
  - Theorem 2 and Equation (18) (`ccdc.tex:219-232`): `theorem2_isAsymptoticConsensus_dstOnly`.
  - Equations (19)–(21) (`ccdc.tex:234-265`): `singleReturnWeights`,
    `distributedControl_singleReturn`, `singleReturnBlockMatrix`,
    `closedLoopEdgeMatrix_singleReturn_reindex`.
  - Theorem 3 and Equations (22)–(23) (`ccdc.tex:267-286`):
    `theorem3_isAsymptoticConsensus_singleReturn`,
    `theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23`, `theorem3_singleReturn_witness`.

## Formalization Notes

See `README.md#formalization-notes` (Errata 2 and 3):
- Erratum 2 (`ccdc.tex:269`): `(\|A⁻¹\|)⁻¹ = \min_i \sum_j |a_{ij}|` fails for non-diagonal
  matrices (`erratum2_invNorm_formula_counterexample`).
- Erratum 3 (`ccdc.tex:272-283`, Eqs. (22)–(23)): writing `w_{N, n_m}` instead of `w_{N, n_l}` in
  the sum of Eq. (22) while omitting the `-w_{N, n_l} B K_N` diagonal term for
  `i ∈ {n_1, ..., n_l}` with `k_i = N` invalidates the literal statement
  (`erratum3_literalTheorem3_counterexample`); `theorem3_isAsymptoticConsensus_singleReturn`
  formalizes the exact Feingold–Varga condition on Eq. (21), and
  `theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23` formalizes the corrected two-case
  Eq. (22)–(23) criterion using `w_{N, n_l}`.
-/

public section

namespace Papers.arxiv_2603_16182

open Filter Matrix
open scoped Topology

section DstHelpers

private lemma parent_eq_of_isDirectedSpanningTree {V : Type*} {W₁ W₂ : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT₁ : IsDirectedSpanningTree W₁ T r)
    (hT₂ : IsDirectedSpanningTree W₂ T r) (e : NonRoot r) :
    hT₁.parent e = hT₂.parent e :=
  (hT₁.eq_parent_of_adj (hT₂.parent_adj e)).symm

private lemma pathAncestors_eq_of_isDirectedSpanningTree {V : Type*} [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT₁ : IsDirectedSpanningTree W₁ T r) (hT₂ : IsDirectedSpanningTree W₂ T r) (v : V) :
    pathAncestors hT₁ v = pathAncestors hT₂ v := by
  induction hd : T.reverse.inTreeDepth r v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases hv : v = r
    · subst hv
      rw [pathAncestors_root, pathAncestors_root]
    · rw [pathAncestors_ne_root hT₁ hv, pathAncestors_ne_root hT₂ hv,
        parent_eq_of_isDirectedSpanningTree hT₁ hT₂ ⟨v, hv⟩]
      have hlt : T.reverse.inTreeDepth r (hT₂.parent ⟨v, hv⟩) < d :=
        hd ▸ hT₂.inTreeDepth_parent_lt ⟨v, hv⟩
      rw [ih _ hlt (hT₂.parent ⟨v, hv⟩) rfl]

private noncomputable def closedLoopLinearOp {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) : (V → (n → ℝ)) →ₗ[ℝ] (V → (n → ℝ)) where
  toFun x i := A *ᵥ x i + B *ᵥ distributedControl W K x i
  map_add' x y := by
    ext i a
    have h1 : distributedControl W K (x + y) i =
        distributedControl W K x i + distributedControl W K y i := by
      ext c
      simp only [distributedControl_apply, neighborInfo_apply, Pi.add_apply, mulVec, dotProduct]
      have hsum : ∀ j : V,
          W i j • (x j + y j - (x i + y i)) =
            W i j • (x j - x i) + W i j • (y j - y i) := by
        intro j; ext b; simp; ring
      simp_rw [hsum, Finset.sum_add_distrib]
      simp only [Finset.sum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [h1, mulVec_add, Pi.add_apply]
    ring
  map_smul' c x := by
    ext i a
    have h1 : distributedControl W K (c • x) i = c • distributedControl W K x i := by
      ext d
      simp only [distributedControl_apply, neighborInfo_apply, Pi.smul_apply, smul_eq_mul,
        mulVec, dotProduct]
      have hsum : ∀ j : V,
          W i j • (c • x j - c • x i) = c • (W i j • (x j - x i)) := by
        intro j; ext b; simp; ring
      simp_rw [hsum, ← Finset.smul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h1, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private noncomputable def potentialFromEdgeState {V n : Type*} [DecidableEq V]
    {W : Matrix V V ℝ} {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (y : NonRoot r × n → ℝ) (v : V) (a : n) : ℝ :=
  - ∑ e ∈ pathAncestors hT v, y (e, a)

private lemma fundamentalEdgeState_potentialFromEdgeState {V n : Type*} [DecidableEq V]
    {W : Matrix V V ℝ} {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (y : NonRoot r × n → ℝ) (e : NonRoot r) :
    fundamentalEdgeState hT (potentialFromEdgeState hT y) e = fun a ↦ y (e, a) := by
  ext a
  rw [fundamentalEdgeState_apply]
  change (- ∑ e' ∈ pathAncestors hT (hT.parent e), y (e', a)) -
    (- ∑ e' ∈ pathAncestors hT e.1, y (e', a)) = y (e, a)
  rw [pathAncestors_ne_root hT e.2,
    Finset.sum_insert (self_not_mem_pathAncestors_parent hT e)]
  ring

private lemma closedLoopEdgeMatrix_mulVec_eq {V n m : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    (hW : ∀ i j : V, 0 ≤ W i j) {K : V → Matrix m n ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (y : NonRoot r × n → ℝ) (e : NonRoot r) (a : n) :
    (closedLoopEdgeMatrix A B W K hT *ᵥ y) (e, a) =
      (A *ᵥ (fun b ↦ y (e, b)) +
        B *ᵥ distributedControl W K (potentialFromEdgeState hT y) (hT.parent e) -
        B *ᵥ distributedControl W K (potentialFromEdgeState hT y) e.1) a := by
  let _ : NormedAlgebra ℚ ((V → (n → ℝ)) →L[ℝ] (V → (n → ℝ))) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let L : (V → (n → ℝ)) →L[ℝ] (V → (n → ℝ)) :=
    LinearMap.toContinuousLinearMap (closedLoopLinearOp A B W K)
  let x₀ := potentialFromEdgeState hT y
  let x : ℝ → V → (n → ℝ) := fun t ↦ NormedSpace.exp (t • L) x₀
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (L (x t)) t := by
    intro t
    have hexp := HasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.apply ℝ (V → (n → ℝ)) x₀).hasFDerivAt)
      (hasDerivAt_exp_smul_const' L t)
    exact hexp
  have hx_traj : IsClosedLoopTrajectory A B W K x := by
    rw [isClosedLoopTrajectory_iff]
    intro t i
    exact (hasDerivAt_pi.mp (hx_deriv t)) i
  have hy_eq : flattenEdgeState (fundamentalEdgeState hT (x 0)) = y := by
    ext ⟨e', a'⟩
    have hx0 : x 0 = x₀ := by simp [x, NormedSpace.exp_zero]
    rw [flattenEdgeState_apply, hx0, fundamentalEdgeState_potentialFromEdgeState]
  have hd1 := hasDerivAt_fundamentalEdgeState_of_isClosedLoopTrajectory hW hT hx_traj 0
  rw [hy_eq] at hd1
  have hp_deriv : HasDerivAt (fun s ↦ x s (hT.parent e) a) (L x₀ (hT.parent e) a) 0 := by
    have hx0 : x 0 = x₀ := by simp [x, NormedSpace.exp_zero]
    simpa [hx0] using (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hx_deriv 0)) (hT.parent e))) a
  have hc_deriv : HasDerivAt (fun s ↦ x s e.1 a) (L x₀ e.1 a) 0 := by
    have hx0 : x 0 = x₀ := by simp [x, NormedSpace.exp_zero]
    simpa [hx0] using (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hx_deriv 0)) e.1)) a
  have hd2 : HasDerivAt (fun s ↦ flattenEdgeState (fundamentalEdgeState hT (x s)) (e, a))
      ((L x₀ (hT.parent e) - L x₀ e.1) a) 0 := by
    have heq : (fun s ↦ flattenEdgeState (fundamentalEdgeState hT (x s)) (e, a)) =
        (fun s ↦ x s (hT.parent e) a) - (fun s ↦ x s e.1 a) := by
      ext s
      rfl
    rw [heq]
    exact hp_deriv.sub hc_deriv
  have hd1_coord := (hasDerivAt_pi.mp hd1) (e, a)
  have huniq := hd1_coord.unique hd2
  rw [huniq]
  have hA : (A *ᵥ x₀ (hT.parent e)) a - (A *ᵥ x₀ e.1) a =
      (A *ᵥ fun b ↦ y (e, b)) a := by
    have hdiff : x₀ (hT.parent e) - x₀ e.1 = fun b ↦ y (e, b) :=
      fundamentalEdgeState_potentialFromEdgeState hT y e
    rw [← hdiff]
    simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  change (A *ᵥ x₀ (hT.parent e) + B *ᵥ distributedControl W K x₀ (hT.parent e)) a -
      (A *ᵥ x₀ e.1 + B *ᵥ distributedControl W K x₀ e.1) a = _
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

end DstHelpers

section DstOnlyProtocol

variable {V n m : Type*}

/-- DST-only communication weight matrix (`ccdc.tex:211-218`, Eq. (17)): retains only the single
incoming parent weight `W i (hT.parent ⟨i, hi⟩)` for each non-root agent `i ≠ r`, and sets all
other entries (including all incoming weights at the root `r`) to `0`. -/
noncomputable def dstOnlyWeights [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if hi : i ≠ r then
      if j = hT.parent ⟨i, hi⟩ then W i (hT.parent ⟨i, hi⟩) else 0
    else 0

@[simp]
theorem dstOnlyWeights_root [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (j : V) :
    dstOnlyWeights W hT r j = 0 := by
  simp [dstOnlyWeights]

theorem dstOnlyWeights_of_ne [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) {i : V} (hi : i ≠ r) (j : V) :
    dstOnlyWeights W hT i j =
      if j = hT.parent ⟨i, hi⟩ then W i (hT.parent ⟨i, hi⟩) else 0 := by
  simp [dstOnlyWeights, hi]

@[simp]
theorem dstOnlyWeights_parent [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (e : NonRoot r) :
    dstOnlyWeights W hT e.1 (hT.parent e) = W e.1 (hT.parent e) := by
  simp [dstOnlyWeights, e.2]

theorem dstOnlyWeights_of_ne_parent [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (e : NonRoot r) {j : V}
    (hj : j ≠ hT.parent e) :
    dstOnlyWeights W hT e.1 j = 0 := by
  simp [dstOnlyWeights, e.2, hj]

/-- DST-only feedback gain family (`ccdc.tex:215`): sets the root gain `K r = 0` and retains `K i`
for every non-root agent `i ≠ r`. -/
def dstOnlyGain [DecidableEq V] (K : V → Matrix m n ℝ) (r : V) : V → Matrix m n ℝ :=
  fun i ↦ if i = r then 0 else K i

@[simp]
theorem dstOnlyGain_root [DecidableEq V] (K : V → Matrix m n ℝ) (r : V) :
    dstOnlyGain K r r = 0 := by
  simp [dstOnlyGain]

@[simp]
theorem dstOnlyGain_of_ne [DecidableEq V] (K : V → Matrix m n ℝ) {r i : V} (hi : i ≠ r) :
    dstOnlyGain K r i = K i := by
  simp [dstOnlyGain, hi]

/-- Nonnegativity of `W` is inherited by `dstOnlyWeights W hT`. -/
theorem dstOnlyWeights_nonneg [DecidableEq V] (W : Matrix V V ℝ)
    (hW : ∀ i j : V, 0 ≤ W i j) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (i j : V) :
    0 ≤ dstOnlyWeights W hT i j := by
  dsimp only [dstOnlyWeights, Matrix.of_apply]
  split_ifs <;> first | exact hW _ _ | exact le_rfl

/-- Pruning `W` to `dstOnlyWeights W hT` preserves the directed spanning tree `T` rooted at `r`. -/
theorem isDirectedSpanningTree_dstOnlyWeights [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    IsDirectedSpanningTree (dstOnlyWeights W hT) T r := by
  refine isDirectedSpanningTree_iff.mpr ⟨fun u v huv ↦ ?_, hT.isStrictRootedInTree_reverse⟩
  have hv : v ≠ r := by
    intro hvr
    subst hvr
    exact hT.isStrictRootedInTree_reverse.isSink u (show T.reverse.Adj v u from huv)
  have hu : u = hT.parent ⟨v, hv⟩ := hT.eq_parent_of_adj (v := ⟨v, hv⟩) huv
  rw [hu]
  change 0 < dstOnlyWeights W hT (⟨v, hv⟩ : NonRoot r).1 (hT.parent ⟨v, hv⟩)
  rw [dstOnlyWeights_parent]
  exact hT.parent_weight_pos ⟨v, hv⟩

/-- **Equation (17) (`ccdc.tex:213-218`)**: under DST-only communication `dstOnlyWeights W hT` and
`dstOnlyGain K r`, the root control vanishes (`u_r = 0`) and each non-root agent applies
`u_i = w_{i, k_i} K_i y_i`. -/
theorem distributedControl_dstOnly [Fintype V] [DecidableEq V] [Fintype n]
    (W : Matrix V V ℝ) (K : V → Matrix m n ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (x : V → (n → ℝ)) :
    distributedControl (dstOnlyWeights W hT) (dstOnlyGain K r) x r = 0 ∧
      ∀ (i : V) (hi : i ≠ r),
        distributedControl (dstOnlyWeights W hT) (dstOnlyGain K r) x i =
          W i (hT.parent ⟨i, hi⟩) • (K i *ᵥ fundamentalEdgeState hT x ⟨i, hi⟩) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simp [distributedControl_apply]
  · rw [distributedControl_apply, dstOnlyGain_of_ne K hi, neighborInfo_apply]
    have hsum : ∑ j : V, dstOnlyWeights W hT i j • (x j - x i) =
        W i (hT.parent ⟨i, hi⟩) • fundamentalEdgeState hT x ⟨i, hi⟩ := by
      rw [Finset.sum_eq_single (hT.parent ⟨i, hi⟩)]
      · rw [dstOnlyWeights_parent W hT ⟨i, hi⟩, fundamentalEdgeState_apply]
      · intro j _ hj
        rw [dstOnlyWeights_of_ne_parent W hT ⟨i, hi⟩ hj, zero_smul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, Matrix.mulVec_smul]

/-- **Theorem 2 (`ccdc.tex:219-232`)**: if each local closed-loop block
`A - w_{i, k_i} B K_i` (`i ≠ r`) is Hurwitz stable, then the MAS achieves asymptotic state
consensus under the DST-only minimal-link protocol (17). -/
theorem theorem2_isAsymptoticConsensus_dstOnly [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    (hW : ∀ i j : V, 0 ≤ W i j) {K : V → Matrix m n ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r)
    (hHurwitz : ∀ e : NonRoot r, (A - W e.1 (hT.parent e) • (B * K e.1)).IsHurwitzStable) :
    IsAsymptoticConsensus A B (dstOnlyWeights W hT) (dstOnlyGain K r) := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let W_dst := dstOnlyWeights W hT
  let K_dst := dstOnlyGain K r
  have hW_dst : ∀ i j : V, 0 ≤ W_dst i j := dstOnlyWeights_nonneg W hW hT
  have hT_dst : IsDirectedSpanningTree W_dst T r := isDirectedSpanningTree_dstOnlyWeights W hT
  rw [isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW_dst hT_dst]
  let M := closedLoopEdgeMatrix A B W_dst K_dst hT_dst
  have hpar : ∀ e : NonRoot r, hT_dst.parent e = hT.parent e :=
    parent_eq_of_isDirectedSpanningTree hT_dst hT
  have hM_entry : ∀ (e₁ e₂ : NonRoot r) (a₁ a₂ : n),
      M (e₁, a₁) (e₂, a₂) =
        if e₁ = e₂ then (A - W e₁.1 (hT.parent e₁) • (B * K e₁.1)) a₁ a₂
        else if e₂.1 = hT.parent e₁ then W e₂.1 (hT.parent e₂) * (B * K e₂.1) a₁ a₂
        else 0 := by
    intro e₁ e₂ a₁ a₂
    let y : NonRoot r × n → ℝ := Pi.single (M := fun _ : NonRoot r × n ↦ ℝ) (e₂, a₂) 1
    have hmul := closedLoopEdgeMatrix_mulVec_eq (A := A) (B := B) (K := K_dst) hW_dst hT_dst y e₁ a₁
    have hlhs : (M *ᵥ y) (e₁, a₁) = M (e₁, a₁) (e₂, a₂) := by
      simp [M, y, mulVec, dotProduct, Pi.single_apply]
    rw [← hlhs, hmul]
    set x₀ := potentialFromEdgeState hT_dst y
    have hctrl_e₁ : distributedControl W_dst K_dst x₀ e₁.1 =
        W e₁.1 (hT.parent e₁) • (K e₁.1 *ᵥ fun b ↦ y (e₁, b)) := by
      have hc := (distributedControl_dstOnly W K hT x₀).2 e₁.1 e₁.2
      have hfund : fundamentalEdgeState hT x₀ e₁ = fun b ↦ y (e₁, b) := by
        ext b
        rw [fundamentalEdgeState_apply, ← hpar e₁, ← fundamentalEdgeState_apply,
          fundamentalEdgeState_potentialFromEdgeState]
      rw [hfund] at hc
      exact hc
    have hctrl_par : distributedControl W_dst K_dst x₀ (hT_dst.parent e₁) =
        if hp : hT.parent e₁ ≠ r then
          W (hT.parent e₁) (hT.parent ⟨hT.parent e₁, hp⟩) •
            (K (hT.parent e₁) *ᵥ fun b ↦ y (⟨hT.parent e₁, hp⟩, b))
        else 0 := by
      rw [hpar e₁]
      by_cases hp : hT.parent e₁ = r
      · simp [W_dst, K_dst, hp]
      · simp only [hp, ne_eq, not_false_eq_true, ↓reduceDIte]
        have hc := (distributedControl_dstOnly W K hT x₀).2 (hT.parent e₁) hp
        have hfund : fundamentalEdgeState hT x₀ ⟨hT.parent e₁, hp⟩ =
            fun b ↦ y (⟨hT.parent e₁, hp⟩, b) := by
          ext b
          rw [fundamentalEdgeState_apply, ← hpar ⟨hT.parent e₁, hp⟩,
            ← fundamentalEdgeState_apply, fundamentalEdgeState_potentialFromEdgeState]
        rw [hfund] at hc
        exact hc
    rw [hctrl_e₁, hctrl_par]
    by_cases hee : e₁ = e₂
    · subst hee
      have hne_par : hT.parent e₁ ≠ e₁.1 := by
        intro heq
        have hadj : T.Adj e₁.1 e₁.1 := heq ▸ hT.parent_adj e₁
        exact hT.isStrictRootedInTree_reverse.isLoopless.not_adj_self e₁.1
          (show T.reverse.Adj e₁.1 e₁.1 from hadj)
      have hpar_term : (if hp : hT.parent e₁ ≠ r then
          W (hT.parent e₁) (hT.parent ⟨hT.parent e₁, hp⟩) •
            (K (hT.parent e₁) *ᵥ fun b ↦ y (⟨hT.parent e₁, hp⟩, b))
        else 0) = 0 := by
        split_ifs with hp
        · have hne_sub : (⟨hT.parent e₁, hp⟩ : NonRoot r) ≠ e₁ :=
            fun h ↦ hne_par (congrArg Subtype.val h)
          have hvec : (fun b ↦ y (⟨hT.parent e₁, hp⟩, b)) = 0 := by
            ext b
            simp [y, hne_sub]
          simp [hvec]
        · rfl
      rw [hpar_term, mulVec_zero, add_zero]
      simp [y, Matrix.smul_apply, Matrix.mul_apply, mulVec, dotProduct,
        Pi.single_apply, Finset.mul_sum, mul_left_comm]
    · have hA_zero : (A *ᵥ fun b ↦ y (e₁, b)) a₁ = 0 := by
        have hvec : (fun b ↦ y (e₁, b)) = 0 := by
          ext b
          simp [y, hee]
        simp [hvec]
      have he₁_zero : (B *ᵥ (W e₁.1 (hT.parent e₁) •
          (K e₁.1 *ᵥ fun b ↦ y (e₁, b)))) a₁ = 0 := by
        have hvec : (fun b ↦ y (e₁, b)) = 0 := by
          ext b
          simp [y, hee]
        simp [hvec]
      simp only [hee, ↓reduceIte, Pi.sub_apply, Pi.add_apply, hA_zero, zero_add, he₁_zero,
        sub_zero]
      by_cases hpe : e₂.1 = hT.parent e₁
      · have hp : hT.parent e₁ ≠ r := hpe ▸ e₂.2
        have hsub : (⟨hT.parent e₁, hp⟩ : NonRoot r) = e₂ := Subtype.ext hpe.symm
        simp only [hp, ne_eq, not_false_eq_true, ↓reduceDIte, hsub, hpe, ↓reduceIte]
        simp [y, Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, Finset.mul_sum,
          mul_left_comm]
      · simp only [hpe, ↓reduceIte]
        split_ifs with hp
        · have hne_sub : e₂ ≠ ⟨hT.parent e₁, hp⟩ := fun h ↦ hpe (congrArg Subtype.val h)
          have hvec : (fun b ↦ y (⟨hT.parent e₁, hp⟩, b)) = 0 := by
            ext b
            simp [y, hne_sub]
          simp [hvec]
        · simp
  let key : NonRoot r → Lex (ℕ × V) :=
    fun e ↦ toLex (T.reverse.inTreeDepth r e.1, e.1)
  have hkey_inj : Function.Injective key := by
    intro a b h
    exact Subtype.ext (Prod.mk.inj (toLex.injective h)).2
  let treeOrd : LinearOrder (NonRoot r) := LinearOrder.lift' key hkey_inj
  let B_blk : NonRoot r → NonRoot r → Matrix n n ℝ :=
    fun e₁ e₂ ↦ Matrix.of fun a₁ a₂ ↦ M (e₁, a₁) (e₂, a₂)
  rw [← Matrix.isHurwitzStable_reindex_iff (Equiv.sigmaEquivProd (NonRoot r) n).symm]
  have hre : M.reindex (Equiv.sigmaEquivProd (NonRoot r) n).symm
      (Equiv.sigmaEquivProd (NonRoot r) n).symm = Matrix.ofSigmaBlocks B_blk := by
    ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
    rfl
  rw [hre]
  have hiff := @Matrix.isHurwitzStable_ofSigmaBlocks_iff_of_lower
    (NonRoot r) treeOrd _ (fun _ ↦ n) _ _ B_blk
  have hlower : ∀ e₁ e₂ : NonRoot r, @LT.lt _ treeOrd.toLT e₁ e₂ → B_blk e₁ e₂ = 0 := by
    intro e₁ e₂ hlt
    ext a₁ a₂
    simp only [B_blk, Matrix.of_apply, Matrix.zero_apply, hM_entry]
    have hne : e₁ ≠ e₂ := by
      intro heq
      subst heq
      exact lt_irrefl (key e₁) hlt
    have hne_par : e₂.1 ≠ hT.parent e₁ := by
      intro hpe
      have hdepth : T.reverse.inTreeDepth r e₂.1 < T.reverse.inTreeDepth r e₁.1 := by
        rw [hpe]
        exact hT.inTreeDepth_parent_lt e₁
      exact lt_asymm (α := Lex (ℕ × V)) hlt (Prod.Lex.lt_iff.mpr (.inl hdepth))
    simp [hne, hne_par]
  convert (hiff hlower).mpr fun e₀ ↦ ?_
  have hdiag : B_blk e₀ e₀ = A - W e₀.1 (hT.parent e₀) • (B * K e₀.1) := by
    ext a₁ a₂
    simp [B_blk, hM_entry]
  rw [hdiag]
  exact hHurwitz e₀

end DstOnlyProtocol

section SingleReturnProtocol

variable {V n m : Type*}

/-- Single-return-link communication weight matrix (`ccdc.tex:234-244`, Eqs. (19)–(20)):
retains the DST parent link `(k_i, i)` for every non-root agent `i ≠ r` together with a single
incoming return link `(nl, r)` into the root `r`, and sets all other weights to `0`. -/
noncomputable def singleReturnWeights [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (nl : NonRoot r) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if hi : i ≠ r then
      if j = hT.parent ⟨i, hi⟩ then W i (hT.parent ⟨i, hi⟩) else 0
    else if j = nl.1 then W r nl.1 else 0

@[simp]
theorem singleReturnWeights_root [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (nl : NonRoot r) (j : V) :
    singleReturnWeights W hT nl r j = if j = nl.1 then W r nl.1 else 0 := by
  simp [singleReturnWeights]

theorem singleReturnWeights_of_ne [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (nl : NonRoot r) {i : V} (hi : i ≠ r) (j : V) :
    singleReturnWeights W hT nl i j =
      if j = hT.parent ⟨i, hi⟩ then W i (hT.parent ⟨i, hi⟩) else 0 := by
  simp [singleReturnWeights, hi]

@[simp]
theorem singleReturnWeights_parent [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (nl : NonRoot r) (e : NonRoot r) :
    singleReturnWeights W hT nl e.1 (hT.parent e) = W e.1 (hT.parent e) := by
  simp [singleReturnWeights, e.2]

theorem singleReturnWeights_of_ne_parent [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (nl : NonRoot r) (e : NonRoot r) {j : V} (hj : j ≠ hT.parent e) :
    singleReturnWeights W hT nl e.1 j = 0 := by
  simp [singleReturnWeights, e.2, hj]

/-- Nonnegativity of `W` is inherited by `singleReturnWeights W hT nl`. -/
theorem singleReturnWeights_nonneg [DecidableEq V] (W : Matrix V V ℝ)
    (hW : ∀ i j : V, 0 ≤ W i j) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (nl : NonRoot r) (i j : V) :
    0 ≤ singleReturnWeights W hT nl i j := by
  dsimp only [singleReturnWeights, Matrix.of_apply]
  split_ifs
  · exact hW _ _
  · exact le_rfl
  · exact hW _ _
  · exact le_rfl

/-- Adding a single return link `(nl, r)` preserves the directed spanning tree `T` rooted at `r`.
-/
theorem isDirectedSpanningTree_singleReturnWeights [DecidableEq V] (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (nl : NonRoot r) :
    IsDirectedSpanningTree (singleReturnWeights W hT nl) T r := by
  refine isDirectedSpanningTree_iff.mpr ⟨fun u v huv ↦ ?_, hT.isStrictRootedInTree_reverse⟩
  have hv : v ≠ r := by
    intro hvr
    subst hvr
    exact hT.isStrictRootedInTree_reverse.isSink u (show T.reverse.Adj v u from huv)
  have hu : u = hT.parent ⟨v, hv⟩ := hT.eq_parent_of_adj (v := ⟨v, hv⟩) huv
  rw [hu]
  change 0 < singleReturnWeights W hT nl (⟨v, hv⟩ : NonRoot r).1 (hT.parent ⟨v, hv⟩)
  rw [singleReturnWeights_parent]
  exact hT.parent_weight_pos ⟨v, hv⟩

/-- **Equations (19)–(20) (`ccdc.tex:234-244`)**: under the single-return-link communication
topology `singleReturnWeights W hT nl`, the root control is
`u_r = -w_{r, n_l} K_r ∑_{e ∈ pathAncestors hT n_l} y_e` and each non-root agent applies
`u_i = w_{i, k_i} K_i y_i`. Note that Equation (4) (`u_i = K_i ∑_j w_{ij} (x_j - x_i)`) produces
the minus sign `-w_{r, n_l} K_r ∑ y_e` used consistently in Equation (21) and Example 2, whereas
Equation (20) in the source omits the minus sign. -/
theorem distributedControl_singleReturn [Fintype V] [DecidableEq V] [Fintype n]
    (W : Matrix V V ℝ) (K : V → Matrix m n ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (nl : NonRoot r) (x : V → (n → ℝ)) :
    distributedControl (singleReturnWeights W hT nl) K x r =
      -(W r nl.1 • (K r *ᵥ ∑ e ∈ pathAncestors hT nl.1, fundamentalEdgeState hT x e)) ∧
    ∀ (i : V) (hi : i ≠ r),
      distributedControl (singleReturnWeights W hT nl) K x i =
        W i (hT.parent ⟨i, hi⟩) • (K i *ᵥ fundamentalEdgeState hT x ⟨i, hi⟩) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [distributedControl_apply, neighborInfo_apply]
    have hsum : ∑ j : V, singleReturnWeights W hT nl r j • (x j - x r) =
        W r nl.1 • (x nl.1 - x r) := by
      rw [Finset.sum_eq_single nl.1]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, ← neg_sub (x r) (x nl.1), root_sub_eq_sum_pathAncestors hT x nl.1,
      smul_neg, Matrix.mulVec_neg, Matrix.mulVec_smul]
  · rw [distributedControl_apply, neighborInfo_apply]
    have hsum : ∑ j : V, singleReturnWeights W hT nl i j • (x j - x i) =
        W i (hT.parent ⟨i, hi⟩) • fundamentalEdgeState hT x ⟨i, hi⟩ := by
      rw [Finset.sum_eq_single (hT.parent ⟨i, hi⟩)]
      · rw [singleReturnWeights_parent W hT nl ⟨i, hi⟩, fundamentalEdgeState_apply]
      · intro j _ hj
        rw [singleReturnWeights_of_ne_parent W hT nl ⟨i, hi⟩ hj, zero_smul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, Matrix.mulVec_smul]

/-- Closed-loop `n × n` block matrix indexed by fundamental DST edges
`(e₁, e₂) : NonRoot r × NonRoot r` under the single-return-link protocol (`ccdc.tex:245-264`,
Eq. (21)). -/
noncomputable def singleReturnBlockMatrix [DecidableEq V] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (nl : NonRoot r) (K : V → Matrix m n ℝ) (e₁ e₂ : NonRoot r) : Matrix n n ℝ :=
  if e₁ = e₂ then
    A - W e₁.1 (hT.parent e₁) • (B * K e₁.1) -
      if hT.parent e₁ = r ∧ e₁ ∈ pathAncestors hT nl.1 then W r nl.1 • (B * K r) else 0
  else if hT.parent e₁ ≠ r then
    if e₂.1 = hT.parent e₁ then W e₂.1 (hT.parent e₂) • (B * K e₂.1) else 0
  else if e₂ ∈ pathAncestors hT nl.1 then -(W r nl.1 • (B * K r)) else 0

/-- **Equation (21) (`ccdc.tex:246-264`)**: reindexing the closed-loop fundamental edge system
matrix `closedLoopEdgeMatrix A B (singleReturnWeights W hT nl) K hT_ret` along
`(Equiv.sigmaEquivProd (NonRoot r) n).symm` produces `Matrix.ofSigmaBlocks` of
`singleReturnBlockMatrix A B W hT nl K`. -/
theorem closedLoopEdgeMatrix_singleReturn_reindex [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (hW : ∀ i j : V, 0 ≤ W i j) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (nl : NonRoot r) (K : V → Matrix m n ℝ)
    (hT_ret : IsDirectedSpanningTree (singleReturnWeights W hT nl) T r) :
    (closedLoopEdgeMatrix A B (singleReturnWeights W hT nl) K hT_ret).reindex
        (Equiv.sigmaEquivProd (NonRoot r) n).symm
        (Equiv.sigmaEquivProd (NonRoot r) n).symm =
      Matrix.ofSigmaBlocks (singleReturnBlockMatrix A B W hT nl K) := by
  let W_ret := singleReturnWeights W hT nl
  have hW_ret : ∀ i j : V, 0 ≤ W_ret i j := singleReturnWeights_nonneg W hW hT nl
  have hpar : ∀ e : NonRoot r, hT_ret.parent e = hT.parent e :=
    parent_eq_of_isDirectedSpanningTree hT_ret hT
  have hanc : ∀ v : V, pathAncestors hT_ret v = pathAncestors hT v :=
    pathAncestors_eq_of_isDirectedSpanningTree hT_ret hT
  ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
  change closedLoopEdgeMatrix A B W_ret K hT_ret (e₁, a₁) (e₂, a₂) =
    singleReturnBlockMatrix A B W hT nl K e₁ e₂ a₁ a₂
  let y : NonRoot r × n → ℝ := Pi.single (M := fun _ : NonRoot r × n ↦ ℝ) (e₂, a₂) 1
  have hmul := closedLoopEdgeMatrix_mulVec_eq (A := A) (B := B) (K := K) hW_ret hT_ret y e₁ a₁
  have hlhs : (closedLoopEdgeMatrix A B W_ret K hT_ret *ᵥ y) (e₁, a₁) =
      closedLoopEdgeMatrix A B W_ret K hT_ret (e₁, a₁) (e₂, a₂) := by
    simp [y, mulVec, dotProduct, Pi.single_apply]
  rw [← hlhs, hmul]
  set x₀ := potentialFromEdgeState hT_ret y
  have hctrl_ne : ∀ (v : V) (hv : v ≠ r),
      distributedControl W_ret K x₀ v =
        W v (hT.parent ⟨v, hv⟩) • (K v *ᵥ fun b ↦ y (⟨v, hv⟩, b)) := by
    intro v hv
    rw [distributedControl_apply, neighborInfo_apply]
    have hsum : ∑ j : V, W_ret v j • (x₀ j - x₀ v) =
        W v (hT.parent ⟨v, hv⟩) • (fun b ↦ y (⟨v, hv⟩, b)) := by
      rw [Finset.sum_eq_single (hT.parent ⟨v, hv⟩)]
      · have hw_eq : W_ret v (hT.parent ⟨v, hv⟩) = W v (hT.parent ⟨v, hv⟩) :=
          singleReturnWeights_parent W hT nl ⟨v, hv⟩
        have hdiff : x₀ (hT.parent ⟨v, hv⟩) - x₀ v = fun b ↦ y (⟨v, hv⟩, b) := by
          rw [← hpar ⟨v, hv⟩, ← fundamentalEdgeState_apply,
            fundamentalEdgeState_potentialFromEdgeState]
        rw [hw_eq, hdiff]
      · intro j _ hj
        dsimp only [W_ret]
        rw [singleReturnWeights_of_ne_parent W hT nl ⟨v, hv⟩ hj, zero_smul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, Matrix.mulVec_smul]
  have hctrl_root : distributedControl W_ret K x₀ r =
      if e₂ ∈ pathAncestors hT nl.1 then
        -(W r nl.1 • (K r *ᵥ fun b ↦ y (e₂, b)))
      else 0 := by
    rw [distributedControl_apply, neighborInfo_apply]
    have hsum : ∑ j : V, W_ret r j • (x₀ j - x₀ r) =
        W r nl.1 • (x₀ nl.1 - x₀ r) := by
      rw [Finset.sum_eq_single nl.1]
      · simp [W_ret]
      · intro j _ hj
        simp [W_ret, hj]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    have hdiff : x₀ nl.1 - x₀ r =
        if e₂ ∈ pathAncestors hT nl.1 then
          -(fun b ↦ y (e₂, b))
        else 0 := by
      ext b
      rw [Pi.sub_apply]
      dsimp only [x₀, potentialFromEdgeState]
      rw [pathAncestors_root hT_ret, Finset.sum_empty, neg_zero, sub_zero, hanc nl.1]
      by_cases hmem : e₂ ∈ pathAncestors hT nl.1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, ← Finset.add_sum_erase _ _ hmem]
        have hrest : ∑ e ∈ (pathAncestors hT nl.1).erase e₂, y (e, b) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hne : e ≠ e₂ := (Finset.mem_erase.mp he).1
          simp [y, hne]
        rw [hrest, add_zero]
        rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
        have hall : ∑ e ∈ pathAncestors hT nl.1, y (e, b) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hne : e ≠ e₂ := fun h ↦ hmem (h ▸ he)
          simp [y, hne]
        rw [hall, neg_zero]
        rfl
    rw [hsum, hdiff]
    split_ifs with hmem
    · rw [Matrix.mulVec_smul, Matrix.mulVec_neg, smul_neg]
    · simp
  rw [hctrl_ne e₁.1 e₁.2]
  by_cases hee : e₁ = e₂
  · subst hee
    have hne_par : hT.parent e₁ ≠ e₁.1 := by
      intro heq
      have hadj : T.Adj e₁.1 e₁.1 := heq ▸ hT.parent_adj e₁
      exact hT.isStrictRootedInTree_reverse.isLoopless.not_adj_self e₁.1
        (show T.reverse.Adj e₁.1 e₁.1 from hadj)
    simp only [singleReturnBlockMatrix, ↓reduceIte]
    rw [hpar e₁]
    by_cases hp : hT.parent e₁ = r
    · rw [hp, hctrl_root]
      by_cases hmem : e₁ ∈ pathAncestors hT nl.1
      · simp [y, hmem, Matrix.smul_apply, Matrix.mul_apply, mulVec, dotProduct,
          Pi.single_apply, Finset.mul_sum, mul_left_comm]
        ring
      · simp [y, hmem, Matrix.smul_apply, Matrix.mul_apply, mulVec, dotProduct,
          Pi.single_apply, Finset.mul_sum, mul_left_comm]
    · rw [hctrl_ne (hT.parent e₁) hp]
      have hne_sub : (⟨hT.parent e₁, hp⟩ : NonRoot r) ≠ e₁ :=
        fun h ↦ hne_par (congrArg Subtype.val h)
      have hvec : (fun b ↦ y (⟨hT.parent e₁, hp⟩, b)) = 0 := by
        ext b
        simp [y, hne_sub]
      rw [hvec, mulVec_zero, smul_zero, mulVec_zero, add_zero]
      simp [hp, y, Matrix.smul_apply, Matrix.mul_apply, mulVec, dotProduct,
        Pi.single_apply, Finset.mul_sum, mul_left_comm]
  · simp only [singleReturnBlockMatrix, hee, ↓reduceIte]
    have hA_zero : (A *ᵥ fun b ↦ y (e₁, b)) a₁ = 0 := by
      have hvec : (fun b ↦ y (e₁, b)) = 0 := by
        ext b
        simp [y, hee]
      simp [hvec]
    have he₁_zero : (B *ᵥ (W e₁.1 (hT.parent e₁) •
        (K e₁.1 *ᵥ fun b ↦ y (e₁, b)))) a₁ = 0 := by
      have hvec : (fun b ↦ y (e₁, b)) = 0 := by
        ext b
        simp [y, hee]
      simp [hvec]
    simp only [Pi.sub_apply, Pi.add_apply, hA_zero, zero_add, he₁_zero, sub_zero]
    rw [hpar e₁]
    by_cases hp : hT.parent e₁ = r
    · rw [ite_eq_right_iff.mpr fun h ↦ (h hp).elim, hp, hctrl_root]
      by_cases hmem : e₂ ∈ pathAncestors hT nl.1
      · simp [y, hmem, Matrix.smul_apply, Matrix.mul_apply, mulVec, dotProduct,
          Pi.single_apply, Finset.mul_sum, mul_left_comm]
      · simp [hmem]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, hctrl_ne (hT.parent e₁) hp]
      by_cases hpe : e₂.1 = hT.parent e₁
      · have hsub : (⟨hT.parent e₁, hp⟩ : NonRoot r) = e₂ := Subtype.ext hpe.symm
        simp [y, hpe, hsub, Matrix.smul_apply, Matrix.mul_apply, mulVec, dotProduct,
          Pi.single_apply, Finset.mul_sum, mul_left_comm]
      · have hne_sub : e₂ ≠ ⟨hT.parent e₁, hp⟩ := fun h ↦ hpe (congrArg Subtype.val h)
        have hvec : (fun b ↦ y (⟨hT.parent e₁, hp⟩, b)) = 0 := by
          ext b
          simp [y, hne_sub]
        rw [hvec, mulVec_zero, smul_zero, mulVec_zero]
        simp [hpe]

/-- **Theorem 3 (`ccdc.tex:272-286`, corrected Feingold–Varga criterion)**: under nonnegative
communication weights `W`, if every complex Feingold–Varga block Gershgorin region of
`singleReturnBlockMatrix A B W hT nl K` is disjoint from the closed right half-plane
`{ λ ∈ ℂ | 0 ≤ Re λ }`, then the MAS achieves asymptotic state consensus under the
single-return-link protocol. -/
theorem theorem3_isAsymptoticConsensus_singleReturn [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    (hW : ∀ i j : V, 0 ≤ W i j) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (nl : NonRoot r)
    {K : V → Matrix m n ℝ}
    (hGersh : ∀ (e : NonRoot r) (lam : ℂ), 0 ≤ lam.re →
      ∑ e' ∈ Finset.univ.erase e,
          ((singleReturnBlockMatrix A B W hT nl K e e').map Complex.ofReal).blockLinftyNorm <
        ((singleReturnBlockMatrix A B W hT nl K e e).map Complex.ofReal -
          lam • 1).blockLowerBound) :
    IsAsymptoticConsensus A B (singleReturnWeights W hT nl) K := by
  let W_ret := singleReturnWeights W hT nl
  have hW_ret : ∀ i j : V, 0 ≤ W_ret i j := singleReturnWeights_nonneg W hW hT nl
  have hT_ret : IsDirectedSpanningTree W_ret T r :=
    isDirectedSpanningTree_singleReturnWeights W hT nl
  rw [isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW_ret hT_ret]
  let σEquiv : (Σ _ : NonRoot r, n) ≃ NonRoot r × n := Equiv.sigmaEquivProd (NonRoot r) n
  rw [← Matrix.isHurwitzStable_reindex_iff σEquiv.symm,
    closedLoopEdgeMatrix_singleReturn_reindex A B W hW hT nl K hT_ret]
  apply Matrix.isHurwitzStable_ofSigmaBlocks_of_blockGershgorinSet_subset_leftHalfPlane
  intro e lam hmem
  rw [Matrix.mem_blockGershgorinSet_iff] at hmem
  by_contra hnot
  have hlt := hGersh e lam (not_lt.mp hnot)
  linarith

private lemma blockLowerBound_sub_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    (D E : Matrix κ κ ℂ) :
    D.blockLowerBound - E.blockLinftyNorm ≤ (D - E).blockLowerBound := by
  rw [Matrix.blockLowerBound_def (D - E)]
  have hne : { r : ℝ | ∃ x : κ → ℂ, Matrix.vecLinftyNorm x = 1 ∧
      r = Matrix.vecLinftyNorm ((D - E) *ᵥ x) }.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    let x : κ → ℂ := fun _ ↦ 1
    have hx : Matrix.vecLinftyNorm x = 1 := by
      apply le_antisymm
      · rw [Matrix.vecLinftyNorm_le_iff zero_le_one]
        intro i
        simp [x]
      · have h1 : (1 : ℝ) = ‖x i₀‖ := by simp [x]
        exact h1 ▸ Matrix.norm_apply_le_vecLinftyNorm x i₀
    exact ⟨Matrix.vecLinftyNorm ((D - E) *ᵥ x), x, hx, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨x, hx, rfl⟩
  have h1 : D.blockLowerBound ≤ Matrix.vecLinftyNorm (D *ᵥ x) :=
    Matrix.blockLowerBound_le_vecLinftyNorm_mulVec D hx
  have h2 : D *ᵥ x = (D - E) *ᵥ x + E *ᵥ x := by
    rw [Matrix.sub_mulVec, sub_add_cancel]
  have h3 : Matrix.vecLinftyNorm ((D - E) *ᵥ x + E *ᵥ x) ≤
      Matrix.vecLinftyNorm ((D - E) *ᵥ x) + Matrix.vecLinftyNorm (E *ᵥ x) :=
    Matrix.vecLinftyNorm_add_le _ _
  have h4 : Matrix.vecLinftyNorm (E *ᵥ x) ≤ E.blockLinftyNorm := by
    simpa [hx] using Matrix.vecLinftyNorm_mulVec_le E x
  rw [h2] at h1
  linarith

/-- **Theorem 3 (`ccdc.tex:272-286`, corrected two-case Eq. (22)–(23) criterion)**:
replacing `w_{N, n_m}` by `w_{N, n_l}` in Equation (22) yields a sufficient local condition for
asymptotic consensus under the single-return-link protocol: for every root child (`k_i = r`),
`l · ‖-w_{r, n_l} B K_r‖ < blockLowerBound (A - w_{i, r} B K_i - λ I)` on `{ 0 ≤ Re λ }`, and for
every non-root-child (`k_i ≠ r`),
`‖w_{k_i, κ(k_i)} B K_{k_i}‖ < blockLowerBound (A - w_{i, k_i} B K_i - λ I)` on `{ 0 ≤ Re λ }`.
Note that when `e ∈ pathAncestors hT nl.1` with `k_e = r`, the perturbation bound
`blockLowerBound (D - E) ≥ blockLowerBound D - ‖E‖` absorbs the extra diagonal `-w_{r, n_l} B K_r`
block using the one fewer off-diagonal `-w_{r, n_l} B K_r` term. -/
theorem theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23
    [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    (hW : ∀ i j : V, 0 ≤ W i j) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (nl : NonRoot r) {K : V → Matrix m n ℝ}
    (hRootChild : ∀ (e : NonRoot r), hT.parent e = r → ∀ lam : ℂ, 0 ≤ lam.re →
      ((pathAncestors hT nl.1).card : ℝ) *
        ((-(W r nl.1 • (B * K r))).map Complex.ofReal).blockLinftyNorm <
      ((A - W e.1 r • (B * K e.1)).map Complex.ofReal - lam • 1).blockLowerBound)
    (hNonRootChild : ∀ (e : NonRoot r) (hp : hT.parent e ≠ r) (lam : ℂ), 0 ≤ lam.re →
      ((W (hT.parent e) (hT.parent ⟨hT.parent e, hp⟩) •
        (B * K (hT.parent e))).map Complex.ofReal).blockLinftyNorm <
      ((A - W e.1 (hT.parent e) • (B * K e.1)).map Complex.ofReal -
        lam • 1).blockLowerBound) :
    IsAsymptoticConsensus A B (singleReturnWeights W hT nl) K := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [isAsymptoticConsensus_iff]
    intro x _ i j
    have hzero : (fun t : ℝ ↦ x t i - x t j) = fun _ ↦ 0 := by
      ext t a
      exact IsEmpty.elim hn a
    rw [hzero]
    exact tendsto_const_nhds
  · refine theorem3_isAsymptoticConsensus_singleReturn hW hT nl fun e lam hlam ↦ ?_
    by_cases hp : hT.parent e = r
    · let E : Matrix n n ℂ := (W r nl.1 • (B * K r)).map Complex.ofReal
      have hnegE : (-(W r nl.1 • (B * K r))).map Complex.ofReal = -E := by
        ext a b
        simp [E]
      have hnorm_neg : (-E).blockLinftyNorm = E.blockLinftyNorm := Matrix.blockLinftyNorm_neg E
      have hoff : ∑ e' ∈ Finset.univ.erase e,
          ((singleReturnBlockMatrix A B W hT nl K e e').map Complex.ofReal).blockLinftyNorm =
          (((pathAncestors hT nl.1).erase e).card : ℝ) * (-E).blockLinftyNorm := by
        have hterm : ∀ e' ∈ Finset.univ.erase e,
            ((singleReturnBlockMatrix A B W hT nl K e e').map Complex.ofReal).blockLinftyNorm =
              if e' ∈ pathAncestors hT nl.1 then (-E).blockLinftyNorm else 0 := by
          intro e' he'
          have hne : e ≠ e' := (Finset.mem_erase.mp he').1.symm
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h hp).elim]
          by_cases hmem : e' ∈ pathAncestors hT nl.1
          · simp [hmem, hnegE]
          · simp [hmem, Matrix.map_zero, Matrix.blockLinftyNorm_zero]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        have hfilt : (Finset.univ.erase e).filter (fun e' ↦ e' ∈ pathAncestors hT nl.1) =
            (pathAncestors hT nl.1).erase e := by
          ext e'
          simp [and_comm]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      rw [hoff]
      have hrc := hRootChild e hp lam hlam
      rw [hnegE] at hrc
      by_cases hmem : e ∈ pathAncestors hT nl.1
      · have hdiag : (singleReturnBlockMatrix A B W hT nl K e e).map Complex.ofReal - lam • 1 =
            ((A - W e.1 r • (B * K e.1)).map Complex.ofReal - lam • 1) - E := by
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hp,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, hmem⟩).elim]
          ext a b
          simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, E,
            Complex.ofReal_sub]
          ring
        have hcard : (((pathAncestors hT nl.1).erase e).card : ℝ) =
            ((pathAncestors hT nl.1).card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hmem,
            Nat.cast_sub (Finset.one_le_card.mpr ⟨e, hmem⟩), Nat.cast_one]
        have hsub := blockLowerBound_sub_ge
          ((A - W e.1 r • (B * K e.1)).map Complex.ofReal - lam • 1) E
        rw [hdiag, hcard]
        nlinarith [hnorm_neg]
      · have hdiag : singleReturnBlockMatrix A B W hT nl K e e =
            A - W e.1 r • (B * K e.1) := by
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hp,
            ite_eq_right_iff.mpr fun h ↦ (hmem h.2).elim, sub_zero]
        rw [hdiag, Finset.erase_eq_of_notMem hmem]
        exact hrc
    · let ep : NonRoot r := ⟨hT.parent e, hp⟩
      have hne_par : hT.parent e ≠ e.1 := by
        intro heq
        have hadj : T.Adj e.1 e.1 := heq ▸ hT.parent_adj e
        exact hT.isStrictRootedInTree_reverse.isLoopless.not_adj_self e.1
          (show T.reverse.Adj e.1 e.1 from hadj)
      have hep_ne : ep ≠ e := fun h ↦ hne_par (congrArg Subtype.val h)
      have hep_mem : ep ∈ Finset.univ.erase e :=
        Finset.mem_erase.mpr ⟨hep_ne, Finset.mem_univ ep⟩
      have hdiag : singleReturnBlockMatrix A B W hT nl K e e =
          A - W e.1 (hT.parent e) • (B * K e.1) := by
        dsimp only [singleReturnBlockMatrix]
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          ite_eq_right_iff.mpr fun h ↦ (hp h.1).elim, sub_zero]
      have hoff : ∑ e' ∈ Finset.univ.erase e,
          ((singleReturnBlockMatrix A B W hT nl K e e').map Complex.ofReal).blockLinftyNorm =
          ((W (hT.parent e) (hT.parent ep) • (B * K (hT.parent e))).map
            Complex.ofReal).blockLinftyNorm := by
        rw [Finset.sum_eq_single ep]
        · dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_right_iff.mpr fun h ↦ (hep_ne.symm h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        · intro e' he' he'p
          have hne : e ≠ e' := (Finset.mem_erase.mp he').1.symm
          have hval : e'.1 ≠ hT.parent e := fun h ↦ he'p (Subtype.ext h)
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
            ite_eq_right_iff.mpr fun h ↦ (hval h).elim]
          simp [Matrix.map_zero, Matrix.blockLinftyNorm_zero]
        · intro hmem
          exact (hmem hep_mem).elim
      rw [hdiag, hoff]
      exact hNonRootChild e hp lam hlam

private def erratum3Digraph : Digraph (Fin 3) where
  Adj u v := (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

private def erratum3Weights : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

private lemma erratum3_isDirectedSpanningTree :
    IsDirectedSpanningTree erratum3Weights erratum3Digraph 2 := by
  refine isDirectedSpanningTree_iff.mpr ⟨?_, ?_⟩
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [erratum3Digraph, erratum3Weights]
  · let par : Fin 3 → Fin 3
      | 0 => 1
      | 1 => 2
      | 2 => 2
    let rk : Fin 3 → ℕ
      | 2 => 0
      | 1 => 1
      | 0 => 2
    refine Digraph.isStrictRootedInTree_of_parentMap erratum3Digraph.reverse 2 par rk ?_ ?_
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [erratum3Digraph, par]
    · intro u hu
      fin_cases u <;> simp_all [rk, par]

private lemma blockLinftyNorm_finOne_complex_local (w : ℂ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ w).blockLinftyNorm = ‖w‖ := by
  apply le_antisymm
  · rw [Matrix.blockLinftyNorm_le_iff (A := Matrix.of fun (_ _ : Fin 1) ↦ w) (norm_nonneg _)]
    intro i; fin_cases i; simp
  · exact (by simp : ‖w‖ ≤ ∑ j : Fin 1, ‖(Matrix.of fun (_ _ : Fin 1) ↦ w) 0 j‖).trans
      (Matrix.rowSum_norm_le_blockLinftyNorm (Matrix.of fun (_ _ : Fin 1) ↦ w) 0)

private lemma blockLowerBound_finOne_complex_local (w : ℂ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ w).blockLowerBound = ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    rw [norm_zero]
    apply Matrix.blockLowerBound_eq_zero_of_mulVec_eq_zero (x := fun _ : Fin 1 ↦ (1 : ℂ))
    · exact fun h ↦ one_ne_zero (congrFun h 0)
    · ext i; fin_cases i; simp [mulVec, dotProduct]
  · have hunit : IsUnit (Matrix.of fun (_ _ : Fin 1) ↦ w) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa using Ne.isUnit hw
    rw [Matrix.blockLowerBound_eq_inv_blockLinftyNorm_of_isUnit hunit]
    have hinv : (Matrix.of fun (_ _ : Fin 1) ↦ w)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ w⁻¹ := by
      apply inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, hw]
    rw [hinv, blockLinftyNorm_finOne_complex_local, norm_inv, inv_inv]

private lemma blockLinftyNorm_finOne_real_local (c : ℝ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ c).blockLinftyNorm = |c| := by
  apply le_antisymm
  · rw [Matrix.blockLinftyNorm_le_iff (A := Matrix.of fun (_ _ : Fin 1) ↦ c) (abs_nonneg _)]
    intro i; fin_cases i; simp [Real.norm_eq_abs]
  · exact (by simp [Real.norm_eq_abs] :
        |c| ≤ ∑ j : Fin 1, ‖(Matrix.of fun (_ _ : Fin 1) ↦ c) 0 j‖).trans
      (Matrix.rowSum_norm_le_blockLinftyNorm (Matrix.of fun (_ _ : Fin 1) ↦ c) 0)

private def witness3Gain2 : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => !![8, 0]
  | 1 => !![5, 0]
  | 2 => !![0, 1]

private lemma blockLinftyNorm_finTwo_complex_local (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).blockLinftyNorm =
      max (‖a‖ + ‖b‖) (‖c‖ + ‖d‖) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, d]
  change M.blockLinftyNorm = max (‖a‖ + ‖b‖) (‖c‖ + ‖d‖)
  apply le_antisymm
  · rw [Matrix.blockLinftyNorm_le_iff (A := M) (le_max_of_le_left (by positivity))]
    intro i
    fin_cases i
    · simp [M, Fin.sum_univ_two]
    · simp [M, Fin.sum_univ_two]
  · have h0 : ‖a‖ + ‖b‖ ≤ M.blockLinftyNorm := by
      simpa [M, Fin.sum_univ_two] using Matrix.rowSum_norm_le_blockLinftyNorm M 0
    have h1 : ‖c‖ + ‖d‖ ≤ M.blockLinftyNorm := by
      simpa [M, Fin.sum_univ_two] using Matrix.rowSum_norm_le_blockLinftyNorm M 1
    exact max_le h0 h1

private lemma blockLowerBound_finTwo_upperDiag_ge (d₀ b d₁ : ℂ) :
    min (‖d₀‖ - ‖b‖) ‖d₁‖ ≤
      (!![d₀, b; 0, d₁] : Matrix (Fin 2) (Fin 2) ℂ).blockLowerBound := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![d₀, b; 0, d₁]
  change min (‖d₀‖ - ‖b‖) ‖d₁‖ ≤ M.blockLowerBound
  rw [Matrix.blockLowerBound_def M]
  have hne : { r : ℝ | ∃ x : Fin 2 → ℂ, Matrix.vecLinftyNorm x = 1 ∧
      r = Matrix.vecLinftyNorm (M *ᵥ x) }.Nonempty := by
    let x : Fin 2 → ℂ := fun _ ↦ 1
    have hx : Matrix.vecLinftyNorm x = 1 := by
      apply le_antisymm
      · rw [Matrix.vecLinftyNorm_le_iff zero_le_one]
        intro i; fin_cases i <;> simp [x]
      · exact (by simp [x] : (1 : ℝ) = ‖x 0‖) ▸ Matrix.norm_apply_le_vecLinftyNorm x 0
    exact ⟨Matrix.vecLinftyNorm (M *ᵥ x), x, hx, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨x, hx, rfl⟩
  have hx0_le : ‖x 0‖ ≤ 1 := hx ▸ Matrix.norm_apply_le_vecLinftyNorm x 0
  have hx1_le : ‖x 1‖ ≤ 1 := hx ▸ Matrix.norm_apply_le_vecLinftyNorm x 1
  have hmax : max ‖x 0‖ ‖x 1‖ = 1 := by
    obtain ⟨i, hi⟩ := Matrix.exists_apply_norm_eq_vecLinftyNorm x
    fin_cases i
    · have h0 : ‖x 0‖ = 1 := hi.trans hx
      rw [h0]
      exact max_eq_left (h0 ▸ hx1_le)
    · have h1 : ‖x 1‖ = 1 := hi.trans hx
      rw [h1]
      exact max_eq_right (h1 ▸ hx0_le)
  rcases le_total ‖x 0‖ ‖x 1‖ with h01 | h10
  · have hx1 : ‖x 1‖ = 1 := by simpa [max_eq_right h01] using hmax
    have hrow1 : ‖(M *ᵥ x) 1‖ = ‖d₁‖ := by
      simp [M, mulVec, dotProduct, Fin.sum_univ_two, hx1]
    exact (min_le_right _ _).trans
      (hrow1 ▸ Matrix.norm_apply_le_vecLinftyNorm (M *ᵥ x) 1)
  · have hx0 : ‖x 0‖ = 1 := by simpa [max_eq_left h10] using hmax
    have hrow0_eq : (M *ᵥ x) 0 = d₀ * x 0 + b * x 1 := by
      simp [M, mulVec, dotProduct, Fin.sum_univ_two]
    have htri : ‖d₀ * x 0‖ ≤ ‖d₀ * x 0 + b * x 1‖ + ‖-(b * x 1)‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (d₀ * x 0 + b * x 1) (-(b * x 1))
    rw [norm_neg, norm_mul, norm_mul, hx0, mul_one, ← hrow0_eq] at htri
    have hbx1 : ‖b‖ * ‖x 1‖ ≤ ‖b‖ := by
      simpa using mul_le_mul_of_nonneg_left hx1_le (norm_nonneg b)
    have hle : ‖d₀‖ - ‖b‖ ≤ ‖(M *ᵥ x) 0‖ := by linarith
    exact (min_le_left _ _).trans
      (hle.trans (Matrix.norm_apply_le_vecLinftyNorm (M *ᵥ x) 0))

/-- Non-degenerate non-vacuity witness instantiating
`theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23` on an open-loop unstable 3-agent,
2-state, 1-input system (`A = !![1, 1; 0, -10]` with unstable eigenvalue `1`, `B = !![1; 0]`)
over the path DST `2 → 1 → 0` with return link `(0, 2)`, `K 0 = !![8, 0]`, `K 1 = !![5, 0]`, and
`K 2 = !![0, 1]`. -/
theorem theorem3_singleReturn_witness :
    let T : Digraph (Fin 3) := { Adj := fun u v ↦ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) }
    let W : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    let K : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ := fun i ↦
      match i with | 0 => !![8, 0] | 1 => !![5, 0] | 2 => !![0, 1]
    let nl : NonRoot (2 : Fin 3) := ⟨0, by decide⟩
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -10]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    ∃ hT : IsDirectedSpanningTree W T (2 : Fin 3),
      (∀ i j : Fin 3, 0 ≤ W i j) ∧ 0 < W 2 0 ∧ K 2 ≠ 0 ∧
        (Polynomial.IsRoot (A.map Complex.ofReal).charpoly 1 ∧ 0 ≤ (1 : ℂ).re) ∧
        IsAsymptoticConsensus A B (singleReturnWeights W hT nl) K := by
  intro T W K nl A B
  have hT_eq : T = erratum3Digraph := rfl
  have hW_eq : W = erratum3Weights := rfl
  have hK_eq : K = witness3Gain2 := by
    ext i a b
    fin_cases i <;> rfl
  rw [hT_eq, hW_eq, hK_eq]
  let hT : IsDirectedSpanningTree erratum3Weights erratum3Digraph (2 : Fin 3) :=
    erratum3_isDirectedSpanningTree
  let e0 : NonRoot (2 : Fin 3) := ⟨0, by decide⟩
  let e1 : NonRoot (2 : Fin 3) := ⟨1, by decide⟩
  have hW_nonneg : ∀ i j : Fin 3, 0 ≤ erratum3Weights i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [erratum3Weights]
  have hp0 : hT.parent e0 = 1 :=
    (hT.eq_parent_of_adj (v := e0) (Or.inr ⟨rfl, rfl⟩)).symm
  have hp1 : hT.parent e1 = 2 :=
    (hT.eq_parent_of_adj (v := e1) (Or.inl ⟨rfl, rfl⟩)).symm
  have hanc0 : pathAncestors hT 0 = {e0, e1} := by
    rw [pathAncestors_ne_root hT (by decide : (0 : Fin 3) ≠ 2), hp0,
      pathAncestors_ne_root hT (by decide : (1 : Fin 3) ≠ 2), hp1, pathAncestors_root]
    rfl
  have he_cases : ∀ e : NonRoot (2 : Fin 3), e = e0 ∨ e = e1 := by
    rintro ⟨v, hv⟩
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hv rfl).elim
  have hrootA : Polynomial.IsRoot (A.map Complex.ofReal).charpoly 1 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [A, Matrix.scalar_apply]
  refine ⟨hT, hW_nonneg, by simp [erratum3Weights], ?_, ⟨hrootA, by norm_num⟩, ?_⟩
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [witness3Gain2] at h01
  · refine theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23 hW_nonneg hT nl ?_ ?_
    · intro e hpe lam hlam
      rcases he_cases e with rfl | rfl
      · exfalso
        rw [hp0] at hpe
        exact absurd hpe (by decide)
      · have hcard : ((pathAncestors hT nl.1).card : ℝ) = 2 := by
          change ((pathAncestors hT 0).card : ℝ) = 2
          rw [hanc0, Finset.card_pair (by decide : e0 ≠ e1)]
          norm_num
        have hleft : ((-(erratum3Weights 2 nl.1 • (B * witness3Gain2 2))).map
            Complex.ofReal).blockLinftyNorm = 1 := by
          have hmat : (-(erratum3Weights 2 nl.1 • (B * witness3Gain2 2))).map Complex.ofReal =
              !![(0 : ℂ), -1; 0, 0] := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [nl, erratum3Weights, witness3Gain2, B]
          rw [hmat, blockLinftyNorm_finTwo_complex_local]
          norm_num
        have hright : ((A - erratum3Weights e1.1 2 • (B * witness3Gain2 e1.1)).map Complex.ofReal -
            lam • 1) = !![((-4 : ℝ) : ℂ) - lam, 1; 0, ((-10 : ℝ) : ℂ) - lam] := by
          ext i j; fin_cases i <;> fin_cases j
          · simp [A, B, erratum3Weights, witness3Gain2, e1]; ring
          · simp [A, B, erratum3Weights, witness3Gain2, e1]
          · simp [A, B, erratum3Weights, witness3Gain2, e1]
          · simp [A, B, erratum3Weights, witness3Gain2, e1]
        have hre4 : 4 ≤ ‖((-4 : ℝ) : ℂ) - lam‖ := by
          have h1 : |-4 - lam.re| ≤ ‖((-4 : ℝ) : ℂ) - lam‖ := by
            simpa using Complex.abs_re_le_norm (((-4 : ℝ) : ℂ) - lam)
          linarith [(abs_le.mp (h1.trans le_rfl)).1]
        have hre10 : 10 ≤ ‖((-10 : ℝ) : ℂ) - lam‖ := by
          have h1 : |-10 - lam.re| ≤ ‖((-10 : ℝ) : ℂ) - lam‖ := by
            simpa using Complex.abs_re_le_norm (((-10 : ℝ) : ℂ) - lam)
          linarith [(abs_le.mp (h1.trans le_rfl)).1]
        have hmin : (2 : ℝ) <
            min (‖((-4 : ℝ) : ℂ) - lam‖ - ‖(1 : ℂ)‖) ‖((-10 : ℝ) : ℂ) - lam‖ := by
          rw [norm_one]
          exact lt_min (by linarith) (by linarith)
        rw [hcard, hleft, mul_one, hright]
        exact hmin.trans_le
          (blockLowerBound_finTwo_upperDiag_ge (((-4 : ℝ) : ℂ) - lam) 1 (((-10 : ℝ) : ℂ) - lam))
    · intro e hp lam hlam
      rcases he_cases e with rfl | rfl
      · have hpar : hT.parent ⟨hT.parent e0, hp⟩ = 2 := by
          have hsub : (⟨hT.parent e0, hp⟩ : NonRoot (2 : Fin 3)) = e1 := Subtype.ext hp0
          rw [hsub, hp1]
        have hleft : ((erratum3Weights (hT.parent e0) (hT.parent ⟨hT.parent e0, hp⟩) •
            (B * witness3Gain2 (hT.parent e0))).map Complex.ofReal).blockLinftyNorm = 5 := by
          have hmat : (erratum3Weights (hT.parent e0) (hT.parent ⟨hT.parent e0, hp⟩) •
              (B * witness3Gain2 (hT.parent e0))).map Complex.ofReal =
              !![(5 : ℂ), 0; 0, 0] := by
            rw [hpar, hp0]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [erratum3Weights, witness3Gain2, B]
          rw [hmat, blockLinftyNorm_finTwo_complex_local]
          norm_num
        have hright : ((A - erratum3Weights e0.1 (hT.parent e0) •
            (B * witness3Gain2 e0.1)).map Complex.ofReal - lam • 1) =
            !![((-7 : ℝ) : ℂ) - lam, 1; 0, ((-10 : ℝ) : ℂ) - lam] := by
          rw [hp0]
          ext i j; fin_cases i <;> fin_cases j
          · simp [A, B, erratum3Weights, witness3Gain2, e0]; ring
          · simp [A, B, erratum3Weights, witness3Gain2, e0]
          · simp [A, B, erratum3Weights, witness3Gain2, e0]
          · simp [A, B, erratum3Weights, witness3Gain2, e0]
        have hre7 : 7 ≤ ‖((-7 : ℝ) : ℂ) - lam‖ := by
          have h1 : |-7 - lam.re| ≤ ‖((-7 : ℝ) : ℂ) - lam‖ := by
            simpa using Complex.abs_re_le_norm (((-7 : ℝ) : ℂ) - lam)
          linarith [(abs_le.mp (h1.trans le_rfl)).1]
        have hre10 : 10 ≤ ‖((-10 : ℝ) : ℂ) - lam‖ := by
          have h1 : |-10 - lam.re| ≤ ‖((-10 : ℝ) : ℂ) - lam‖ := by
            simpa using Complex.abs_re_le_norm (((-10 : ℝ) : ℂ) - lam)
          linarith [(abs_le.mp (h1.trans le_rfl)).1]
        have hmin : (5 : ℝ) <
            min (‖((-7 : ℝ) : ℂ) - lam‖ - ‖(1 : ℂ)‖) ‖((-10 : ℝ) : ℂ) - lam‖ := by
          rw [norm_one]
          exact lt_min (by linarith) (by linarith)
        rw [hleft, hright]
        exact hmin.trans_le
          (blockLowerBound_finTwo_upperDiag_ge (((-7 : ℝ) : ℂ) - lam) 1 (((-10 : ℝ) : ℂ) - lam))
      · exfalso
        exact hp hp1

end SingleReturnProtocol

section ErrataCounterexamples

private def erratum3Gain : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ
  | 0 => Matrix.of fun _ _ ↦ 6
  | 1 => Matrix.of fun _ _ ↦ 5
  | 2 => Matrix.of fun _ _ ↦ -3

/-- **Erratum 2 counterexample (`ccdc.tex:269`)**: for `A = [[1, 1], [1, -1]]`, `IsUnit A` and
`A⁻¹.blockLinftyNorm⁻¹ = 1`, whereas the minimum row `ℓ₁` norm
`min_i ∑_j ‖A i j‖` equals `2`. -/
theorem erratum2_invNorm_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1]
    IsUnit A ∧
      A⁻¹.blockLinftyNorm⁻¹ = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖) = 2 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, -(1 / 2)]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hunit : IsUnit A := isUnit_iff_exists_inv.mpr ⟨B, hAB⟩
  have hinv : A⁻¹ = B := inv_eq_right_inv hAB
  refine ⟨hunit, ?_, ?_⟩
  · rw [hinv]
    have hnorm : B.blockLinftyNorm = 1 := by
      apply le_antisymm
      · rw [Matrix.blockLinftyNorm_le_iff (A := B) zero_le_one]
        intro i
        fin_cases i <;> simp [B, Fin.sum_univ_two, abs_of_pos, abs_of_neg] <;> norm_num
      · have hrow0 : ∑ j : Fin 2, ‖B 0 j‖ = 1 := by
          simp [B, Fin.sum_univ_two]
          norm_num
        exact hrow0 ▸ Matrix.rowSum_norm_le_blockLinftyNorm B 0
    rw [hnorm, inv_one]
  · apply le_antisymm
    · refine (Finset.inf'_le (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖) (Finset.mem_univ 0)).trans ?_
      simp [A, Fin.sum_univ_two]
      norm_num
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

/-- **Erratum 3 counterexample (`ccdc.tex:272-283`, Eqs. (22)–(23))**: on a 3-agent path DST
`2 → 1 → 0` with nonnegative weights `W` and positive return weight `W 2 0 = 1` on link `(0, 2)`,
`A = 0`, `B = 1`, `K 0 = 6`, `K 1 = 5`, `K 2 = -3`, the literal Eq. (22) sum over `n_1 = 1, n_2 = 0`
gives `‖-w_{2,1} B K_2‖ + ‖-w_{2,0} B K_2‖ = 0 + 3 = 3 < 5` and Eq. (23) gives `5 < 6` (so both
literal discs lie strictly in `{ Re λ < 0 }`), yet the closed-loop fundamental edge matrix is
`[[-6, 5], [3, -2]]` with determinant `-3 < 0`, so asymptotic consensus fails. -/
theorem erratum3_literalTheorem3_counterexample :
    let T : Digraph (Fin 3) := { Adj := fun u v ↦ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) }
    let W : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    let K : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦
      Matrix.of fun _ _ ↦ match i with | 0 => 6 | 1 => 5 | 2 => -3
    let nl : NonRoot (2 : Fin 3) := ⟨0, by decide⟩
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ hT : IsDirectedSpanningTree W T (2 : Fin 3),
      (∀ i j : Fin 3, 0 ≤ W i j) ∧ 0 < W 2 0 ∧
      ¬ IsAsymptoticConsensus A B (singleReturnWeights W hT nl) K ∧
        (∀ lam : ℂ, 0 ≤ lam.re →
          ((-W 2 1) • (B * K 2)).blockLinftyNorm + ((-W 2 0) • (B * K 2)).blockLinftyNorm <
            ((A - W 1 2 • (B * K 1)).map Complex.ofReal - lam • 1).blockLowerBound) ∧
        (∀ lam : ℂ, 0 ≤ lam.re →
          (W 1 2 • (B * K 1)).blockLinftyNorm <
            ((A - W 0 1 • (B * K 0)).map Complex.ofReal - lam • 1).blockLowerBound) := by
  intro T W K nl A B
  have hT_eq : T = erratum3Digraph := rfl
  have hW_eq : W = erratum3Weights := rfl
  have hK_eq : K = erratum3Gain := by
    ext i a b
    fin_cases i <;> rfl
  rw [hT_eq, hW_eq, hK_eq]
  let hT : IsDirectedSpanningTree erratum3Weights erratum3Digraph (2 : Fin 3) :=
    erratum3_isDirectedSpanningTree
  let e0 : NonRoot (2 : Fin 3) := ⟨0, by decide⟩
  let e1 : NonRoot (2 : Fin 3) := ⟨1, by decide⟩
  have hW_nonneg : ∀ i j : Fin 3, 0 ≤ erratum3Weights i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [erratum3Weights]
  have hp0 : hT.parent e0 = 1 :=
    (hT.eq_parent_of_adj (v := e0) (Or.inr ⟨rfl, rfl⟩)).symm
  have hp1 : hT.parent e1 = 2 :=
    (hT.eq_parent_of_adj (v := e1) (Or.inl ⟨rfl, rfl⟩)).symm
  have hW_ret : singleReturnWeights erratum3Weights hT nl = erratum3Weights := by
    ext i j
    fin_cases i
    · have hrow : ∀ c : Fin 3,
          singleReturnWeights erratum3Weights hT nl 0 c = erratum3Weights 0 c := by
        intro c
        rw [singleReturnWeights_of_ne erratum3Weights hT nl (by decide : (0 : Fin 3) ≠ 2) c, hp0]
        fin_cases c <;> simp [erratum3Weights]
      exact hrow j
    · have hrow : ∀ c : Fin 3,
          singleReturnWeights erratum3Weights hT nl 1 c = erratum3Weights 1 c := by
        intro c
        rw [singleReturnWeights_of_ne erratum3Weights hT nl (by decide : (1 : Fin 3) ≠ 2) c, hp1]
        fin_cases c <;> simp [erratum3Weights]
      exact hrow j
    · have hrow : ∀ c : Fin 3,
          singleReturnWeights erratum3Weights hT nl 2 c = erratum3Weights 2 c := by
        intro c
        fin_cases c <;> simp [singleReturnWeights_root, erratum3Weights, nl]
      exact hrow j
  refine ⟨hT, hW_nonneg, ?_, ?_, ?_, ?_⟩
  · simp [erratum3Weights]
  · intro hcons
    rw [hW_ret] at hcons
    have hhurwitz : (closedLoopEdgeMatrix A B erratum3Weights erratum3Gain hT).IsHurwitzStable :=
      (isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix hW_nonneg hT).mp hcons
    let idxEquiv : Fin 2 ≃ NonRoot (2 : Fin 3) × Fin 1 :=
      { toFun := fun k ↦ if k = 0 then (e0, 0) else (e1, 0)
        invFun := fun ea ↦ if ea.1.1 = 0 then 0 else 1
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨⟨v, hv⟩, a⟩ ↦ by
          fin_cases a
          fin_cases v
          · rfl
          · rfl
          · exact (hv rfl).elim }
    rw [← Matrix.isHurwitzStable_reindex_iff idxEquiv.symm] at hhurwitz
    have hmat : (closedLoopEdgeMatrix A B erratum3Weights erratum3Gain hT).reindex
        idxEquiv.symm idxEquiv.symm = !![(-6 : ℝ), 5; 3, -2] := by
      let hT_ret := isDirectedSpanningTree_singleReturnWeights erratum3Weights hT nl
      have hre := closedLoopEdgeMatrix_singleReturn_reindex A B erratum3Weights hW_nonneg hT nl
        erratum3Gain hT_ret
      have hM_eq : ∀ (W' : Matrix (Fin 3) (Fin 3) ℝ) (hW' : W' = erratum3Weights)
          (hT' : IsDirectedSpanningTree W' erratum3Digraph (2 : Fin 3)),
          closedLoopEdgeMatrix A B W' erratum3Gain hT' =
            closedLoopEdgeMatrix A B erratum3Weights erratum3Gain hT := by
        rintro W' rfl hT'
        rfl
      have hM_eq_inst := hM_eq (singleReturnWeights erratum3Weights hT nl) hW_ret hT_ret
      have hanc0 : pathAncestors hT 0 = {e0, e1} := by
        rw [pathAncestors_ne_root hT (by decide : (0 : Fin 3) ≠ 2), hp0,
          pathAncestors_ne_root hT (by decide : (1 : Fin 3) ≠ 2), hp1, pathAncestors_root]
        rfl
      have hmem0 : e0 ∈ pathAncestors hT 0 := by rw [hanc0]; simp
      have hmem1 : e1 ∈ pathAncestors hT 0 := by rw [hanc0]; simp
      ext i j
      fin_cases i <;> fin_cases j
      · have h00 := congrFun (congrFun hre ⟨e0, 0⟩) ⟨e0, 0⟩
        change closedLoopEdgeMatrix A B (singleReturnWeights erratum3Weights hT nl)
          erratum3Gain hT_ret (e0, 0) (e0, 0) =
          singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e0 e0 0 0 at h00
        have hrhs : singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e0 e0 0 0 =
            -6 := by
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hp0,
            ite_eq_right_iff.mpr fun h ↦ by cases h.1]
          simp [A, B, erratum3Weights, erratum3Gain, e0, Fin.isValue]
        rw [hM_eq_inst, hrhs] at h00
        simpa [idxEquiv, Fin.isValue] using h00
      · have h01 := congrFun (congrFun hre ⟨e0, 0⟩) ⟨e1, 0⟩
        have hne : e0 ≠ e1 := by decide
        change closedLoopEdgeMatrix A B (singleReturnWeights erratum3Weights hT nl)
          erratum3Gain hT_ret (e0, 0) (e1, 0) =
          singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e0 e1 0 0 at h01
        have hrhs : singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e0 e1 0 0 =
            5 := by
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hp0,
            ite_eq_left_iff.mpr fun h ↦ (h (by decide)).elim, hp1,
            ite_eq_left_iff.mpr fun h ↦ (h (by decide : e1.1 = (1 : Fin 3))).elim]
          simp [B, erratum3Weights, erratum3Gain, e1, Fin.isValue]
        rw [hM_eq_inst, hrhs] at h01
        simpa [idxEquiv, Fin.isValue] using h01
      · have h10 := congrFun (congrFun hre ⟨e1, 0⟩) ⟨e0, 0⟩
        have hne : e1 ≠ e0 := by decide
        change closedLoopEdgeMatrix A B (singleReturnWeights erratum3Weights hT nl)
          erratum3Gain hT_ret (e1, 0) (e0, 0) =
          singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e1 e0 0 0 at h10
        have hrhs : singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e1 e0 0 0 =
            3 := by
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hp1,
            ite_eq_right_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hmem0).elim]
          simp [B, erratum3Weights, erratum3Gain, nl, Fin.isValue]
        rw [hM_eq_inst, hrhs] at h10
        simpa [idxEquiv, Fin.isValue] using h10
      · have h11 := congrFun (congrFun hre ⟨e1, 0⟩) ⟨e1, 0⟩
        change closedLoopEdgeMatrix A B (singleReturnWeights erratum3Weights hT nl)
          erratum3Gain hT_ret (e1, 0) (e1, 0) =
          singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e1 e1 0 0 at h11
        have hrhs : singleReturnBlockMatrix A B erratum3Weights hT nl erratum3Gain e1 e1 0 0 =
            -2 := by
          dsimp only [singleReturnBlockMatrix]
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hp1,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, hmem1⟩).elim]
          simp [A, B, erratum3Weights, erratum3Gain, e1, nl, Fin.isValue]
          norm_num
        rw [hM_eq_inst, hrhs] at h11
        simpa [idxEquiv, Fin.isValue] using h11
    rw [hmat, Matrix.isHurwitzStable_fin_two_iff] at hhurwitz
    have hdet : (!![(-6 : ℝ), 5; 3, -2]).det = -3 := by
      simp [Matrix.det_fin_two]
      norm_num
    linarith [hhurwitz.2]
  · intro lam hlam
    have hleft1 : ((-erratum3Weights 2 1) • (B * erratum3Gain 2)).blockLinftyNorm = 0 := by
      simp [erratum3Weights, Matrix.blockLinftyNorm_zero]
    have hleft2 : ((-erratum3Weights 2 0) • (B * erratum3Gain 2)).blockLinftyNorm = 3 := by
      have hmat : (-erratum3Weights 2 0) • (B * erratum3Gain 2) =
          Matrix.of fun (_ _ : Fin 1) ↦ (3 : ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [erratum3Weights, erratum3Gain, B]
      rw [hmat, blockLinftyNorm_finOne_real_local]
      norm_num
    have hright : ((A - erratum3Weights 1 2 • (B * erratum3Gain 1)).map Complex.ofReal -
        lam • 1) = Matrix.of fun (_ _ : Fin 1) ↦ ((-5 : ℝ) : ℂ) - lam := by
      ext i j; fin_cases i; fin_cases j
      simp [A, B, erratum3Weights, erratum3Gain]
    rw [hleft1, hleft2, zero_add, hright, blockLowerBound_finOne_complex_local]
    have hre : |-5 - lam.re| ≤ ‖((-5 : ℝ) : ℂ) - lam‖ := by
      simpa using Complex.abs_re_le_norm (((-5 : ℝ) : ℂ) - lam)
    linarith [(abs_le.mp (hre.trans le_rfl)).1]
  · intro lam hlam
    have hleft : (erratum3Weights 1 2 • (B * erratum3Gain 1)).blockLinftyNorm = 5 := by
      have hmat : erratum3Weights 1 2 • (B * erratum3Gain 1) =
          Matrix.of fun (_ _ : Fin 1) ↦ (5 : ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [erratum3Weights, erratum3Gain, B]
      rw [hmat, blockLinftyNorm_finOne_real_local]
      norm_num
    have hright : ((A - erratum3Weights 0 1 • (B * erratum3Gain 0)).map Complex.ofReal -
        lam • 1) = Matrix.of fun (_ _ : Fin 1) ↦ ((-6 : ℝ) : ℂ) - lam := by
      ext i j; fin_cases i; fin_cases j
      simp [A, B, erratum3Weights, erratum3Gain]
    rw [hleft, hright, blockLowerBound_finOne_complex_local]
    have hre : |-6 - lam.re| ≤ ‖((-6 : ℝ) : ℂ) - lam‖ := by
      simpa using Complex.abs_re_le_norm (((-6 : ℝ) : ℂ) - lam)
    linarith [(abs_le.mp (hre.trans le_rfl)).1]

end ErrataCounterexamples

end Papers.arxiv_2603_16182
