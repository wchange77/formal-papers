module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Xiangke Wang, Ziyan Luo, "Dual
   Quaternion Matrices in Multi-Agent Formation Control", arXiv:2204.01229,
   https://arxiv.org/abs/2204.01229. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01229.DualQuatOrder
public import Papers.arxiv_2204_01229.DualQuatLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Mutual Visibility Graph Model of Multi-Agent Formation Control

This module formalizes Section 3 of Qi, Wang, and Luo (`arXiv:2204.01229`):

1. **Graph-associated dual quaternion adjacency matrices**: given an undirected mutual visibility
   graph `G : SimpleGraph V`, the relative configuration adjacency matrix `relConfigAdj`
   (`Ĉ(G)`), the logarithm adjacency matrix `logAdj` (`Ln̂(G)`), the principal logarithm
   adjacency matrix `principalLogAdj` (`Ln̂₀(G)`), and the relative twist adjacency matrix
   `relTwistAdj` (`T̂(G)`).
2. **Theorem `\ref{dqmhermitian}` and eq. `(\ref{lnudq})` Hermiticity discrepancy**: unconditional
   Hermiticity of `Ĉ(G)` (`relConfigAdj_isHermitian`) and of the principal logarithm adjacency
   matrix `principalLogAdj` (`principalLogAdj_isHermitian`), agreement and Hermiticity of
   `Ln̂(G)` when body translations are parallel to unit rotation axes with `|θ_{ij}| < 2π`
   (`principalLogAdj_eq_logAdj_of_parallel`, `logAdj_isHermitian_of_parallel`), the 2-agent
   counterexample `erratum_eq9_logAdj_not_isHermitian` showing `Ln̂(G)` fails Hermiticity in
   general, and the cycle product identity `∏_{i=1}^k q̂_{j_i j_{i+1}} = 1` (`\eqref{cycle}`).
3. **Cycle-edge deletion and spanning-tree reduction**: on any connected mutual visibility graph,
   deleting cycle edges yields a spanning tree `T ≤ G` whose edge relative configurations
   uniquely reconstruct the relative configuration `q̂_{uv}` along every walk between agents.

## Main declarations

- `relConfigAdj`, `logAdj`, `principalLogAdj`, `relTwistAdj`.
- `relConfigAdj_isHermitian`, `principalLogAdj_isHermitian`,
  `principalLogAdj_eq_logAdj_of_parallel`, `logAdj_isHermitian_of_parallel`,
  `erratum_eq9_logAdj_not_isHermitian`.
- `cycle_relConfig_prod_eq_one`, `cycle_relConfigAdj_prod_eq_one`,
  `closedWalk_relConfig_prod_eq_one`, `closedWalk_relConfigAdj_prod_eq_one`.
- `walk_relConfig_prod_eq`, `relConfig_eq_of_deleteEdges_reachable`,
  `deleteEdges_cycle_connected`, `exists_spanningTree_relConfig_reconstruct`.

## Source correspondence

- `main.tex`, Section 3 (`\ref{dqmhermitian}`, `\eqref{cycle}`–
  `\eqref{entryconj}`): relative configuration, logarithm, and relative twist adjacency matrices
  of a mutual visibility graph, Hermiticity, cycle product law, and spanning-tree reduction.

## Source discrepancies

See `Papers/arxiv-2204.01229/README.md` (`## Formalization Notes`) and `DualQuatLog.lean` for the
eq. `(\ref{lnudq})` logarithm inversion discrepancy (`erratum_eq9_logAdj_not_isHermitian`).
-/

public section

namespace Papers.arxiv_2204_01229

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

section VisibilityMatrices

variable {V : Type*}

/-- Relative configuration adjacency matrix `Ĉ(G) ∈ ℍ[ℝ[ε]]^{V × V}` of an undirected mutual
visibility graph `G`, with `(i, j)` entry `q̂_{ij} = q̂_i^* q̂_j` when `G.Adj i j` and `0`
otherwise (Section 3). -/
def relConfigAdj (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → ℍ[ℝ[ε]]) :
    Matrix V V ℍ[ℝ[ε]] :=
  Matrix.of fun i j ↦ if G.Adj i j then relConfig (q i) (q j) else 0

/-- Logarithm adjacency matrix `Ln̂(G) ∈ ℍ[ℝ[ε]]^{V × V}` of `G`, with `(i, j)` entry
`ln q̂_{ij} = (1/2)(θ_{ij} x_{ij} + ε p_{ij}^b)` when `G.Adj i j` and `0` otherwise (Section 3). -/
noncomputable def logAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (theta : V → V → ℝ) (axis p_b : V → V → EuclideanSpace ℝ (Fin 3)) :
    Matrix V V ℍ[ℝ[ε]] :=
  Matrix.of fun i j ↦ if G.Adj i j then dualQuatLog (theta i j) (axis i j) (p_b i j) else 0

/-- Principal logarithm adjacency matrix `Ln̂₀(G) ∈ ℍ[ℝ[ε]]^{V × V}` of `G`, with `(i, j)`
entry `dualQuatPrincipalLog (relConfig (q i) (q j))` when `G.Adj i j` and `0` otherwise. -/
noncomputable def principalLogAdj (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → ℍ[ℝ[ε]]) :
    Matrix V V ℍ[ℝ[ε]] :=
  Matrix.of fun i j ↦ if G.Adj i j then dualQuatPrincipalLog (relConfig (q i) (q j)) else 0

/-- Relative twist adjacency matrix `T̂(G) ∈ ℍ[ℝ[ε]]^{V × V}` of `G`, with `(i, j)` entry
`ξ̂_{ij}^b` when `G.Adj i j` and `0` otherwise (Section 3). -/
def relTwistAdj (G : SimpleGraph V) [DecidableRel G.Adj] (xi : V → V → ℍ[ℝ[ε]]) :
    Matrix V V ℍ[ℝ[ε]] :=
  Matrix.of fun i j ↦ if G.Adj i j then xi i j else 0

@[simp] theorem relConfigAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → ℍ[ℝ[ε]]) (i j : V) :
    relConfigAdj G q i j = if G.Adj i j then relConfig (q i) (q j) else 0 := by
  unfold relConfigAdj
  rfl

@[simp] theorem logAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (theta : V → V → ℝ) (axis p_b : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    logAdj G theta axis p_b i j =
      if G.Adj i j then dualQuatLog (theta i j) (axis i j) (p_b i j) else 0 := by
  unfold logAdj
  rfl

@[simp] theorem principalLogAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → ℍ[ℝ[ε]]) (i j : V) :
    principalLogAdj G q i j =
      if G.Adj i j then dualQuatPrincipalLog (relConfig (q i) (q j)) else 0 := by
  unfold principalLogAdj
  rfl

@[simp] theorem relTwistAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (xi : V → V → ℍ[ℝ[ε]]) (i j : V) :
    relTwistAdj G xi i j = if G.Adj i j then xi i j else 0 := by
  unfold relTwistAdj
  rfl

theorem relConfigAdj_diag_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → ℍ[ℝ[ε]]) (i : V) : relConfigAdj G q i i = 0 := by
  simp

theorem logAdj_diag_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (theta : V → V → ℝ) (axis p_b : V → V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    logAdj G theta axis p_b i i = 0 := by
  simp

theorem principalLogAdj_diag_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → ℍ[ℝ[ε]]) (i : V) : principalLogAdj G q i i = 0 := by
  simp

theorem relTwistAdj_diag_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (xi : V → V → ℍ[ℝ[ε]]) (i : V) : relTwistAdj G xi i i = 0 := by
  simp

theorem relConfigAdj_entry_isUnitDualQuat (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ v, isUnitDualQuat (q v)) {i j : V} (hij : G.Adj i j) :
    isUnitDualQuat (relConfigAdj G q i j) := by
  simp only [relConfigAdj_apply, hij, ↓reduceIte]
  exact relConfig_isUnitDualQuat (hq i) (hq j)

theorem logAdj_entry_isImagDualQuat (G : SimpleGraph V) [DecidableRel G.Adj]
    (theta : V → V → ℝ) (axis p_b : V → V → EuclideanSpace ℝ (Fin 3))
    {i j : V} (hij : G.Adj i j) :
    isImagDualQuat (logAdj G theta axis p_b i j) := by
  simp only [logAdj_apply, hij, ↓reduceIte]
  exact dualQuatLog_isImagDualQuat _ _ _

theorem principalLogAdj_entry_isImagDualQuat (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → ℍ[ℝ[ε]]) {i j : V} (hij : G.Adj i j) :
    isImagDualQuat (principalLogAdj G q i j) := by
  simp only [principalLogAdj_apply, hij, ↓reduceIte]
  exact dualQuatPrincipalLog_isImagDualQuat _

theorem relTwistAdj_entry_isImagDualQuat (G : SimpleGraph V) [DecidableRel G.Adj]
    {xi : V → V → ℍ[ℝ[ε]]} (hxi : ∀ {a b}, G.Adj a b → isImagDualQuat (xi a b))
    {i j : V} (hij : G.Adj i j) :
    isImagDualQuat (relTwistAdj G xi i j) := by
  simp only [relTwistAdj_apply, hij, ↓reduceIte]
  exact hxi hij

/-- **Theorem `\ref{dqmhermitian}` (Part 1)**: the relative configuration adjacency matrix
`Ĉ(G)` of an undirected mutual visibility graph `G` is Hermitian (`Ĉ(G)^* = Ĉ(G)`). -/
theorem relConfigAdj_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → ℍ[ℝ[ε]]) : (relConfigAdj G q).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.conjTranspose_apply, relConfigAdj_apply]
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := G.adj_comm i j |>.mp hij
    simp only [hij, hji, ↓reduceIte]
    rw [relConfig_swap_eq_star, star_star]
  · have hji : ¬G.Adj j i := fun h ↦ hij (G.adj_comm i j |>.mpr h)
    simp [hij, hji]

/-- **Theorem `\ref{dqmhermitian}` (Part 2, repaired via principal logarithm)**: the principal
logarithm adjacency matrix `principalLogAdj G q` of an undirected mutual visibility graph `G` is
unconditionally Hermitian. -/
theorem principalLogAdj_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → ℍ[ℝ[ε]]) : (principalLogAdj G q).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.conjTranspose_apply, principalLogAdj_apply]
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := G.adj_comm i j |>.mp hij
    simp only [hij, hji, ↓reduceIte]
    rw [relConfig_swap_eq_star, dualQuatPrincipalLog_star_eq_neg, star_neg,
      (isImagDualQuat_iff_star_eq_neg _).mp (dualQuatPrincipalLog_isImagDualQuat _), neg_neg]
  · have hji : ¬G.Adj j i := fun h ↦ hij (G.adj_comm i j |>.mpr h)
    simp [hij, hji]

/-- Agreement of `principalLogAdj` with `logAdj` when relative body translations `c i j • axis i j`
are parallel to unit rotation axes `axis i j` with `|theta i j| < 2π`. -/
theorem principalLogAdj_eq_logAdj_of_parallel (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : V → ℍ[ℝ[ε]]} {theta c : V → V → ℝ} {axis : V → V → EuclideanSpace ℝ (Fin 3)}
    (haxis : ∀ {i j}, G.Adj i j → ‖axis i j‖ = 1)
    (htheta : ∀ {i j}, G.Adj i j → |theta i j| < 2 * Real.pi)
    (hrel : ∀ {i j}, G.Adj i j →
      relConfig (q i) (q j) =
        rigidPose (Quaternion.axisAngleQuat (axis i j) (theta i j / 2))
          (Quaternion.ofVec (c i j • axis i j))) :
    principalLogAdj G q = logAdj G theta axis (fun i j ↦ c i j • axis i j) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [principalLogAdj_apply, logAdj_apply]
  by_cases hij : G.Adj i j
  · simp only [hij, ↓reduceIte]
    rw [hrel hij]
    exact dualQuatPrincipalLog_eq_dualQuatLog_of_parallel (haxis hij) (htheta hij)
  · simp [hij]

/-- Hermiticity of `logAdj` when relative body translations `c i j • axis i j` are parallel to
unit rotation axes `axis i j` with `|theta i j| < 2π`. -/
theorem logAdj_isHermitian_of_parallel (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : V → ℍ[ℝ[ε]]} {theta c : V → V → ℝ} {axis : V → V → EuclideanSpace ℝ (Fin 3)}
    (haxis : ∀ {i j}, G.Adj i j → ‖axis i j‖ = 1)
    (htheta : ∀ {i j}, G.Adj i j → |theta i j| < 2 * Real.pi)
    (hrel : ∀ {i j}, G.Adj i j →
      relConfig (q i) (q j) =
        rigidPose (Quaternion.axisAngleQuat (axis i j) (theta i j / 2))
          (Quaternion.ofVec (c i j • axis i j))) :
    (logAdj G theta axis (fun i j ↦ c i j • axis i j)).IsHermitian := by
  rw [← principalLogAdj_eq_logAdj_of_parallel G haxis htheta hrel]
  exact principalLogAdj_isHermitian G q

/-- **Counterexample to Theorem `\ref{dqmhermitian}` (Part 2) for `logAdj`**: on the 2-agent
complete graph `K_2` with poses `q 0 = 1` and
`q 1 = rigidPose (axisAngleQuat (0, 0, 1) (π / 4)) (ofVec (1, 0, 0))`, the body-frame screw
parameters `θ_{01} = π/2`, `p^b_{01} = (1, 0, 0)` and `θ_{10} = -π/2`, `p^b_{10} = (0, -1, 0)`
match `relConfig (q 0) (q 1)` and `relConfig (q 1) (q 0)`, yet `logAdj G theta axis p_b` is not
Hermitian. -/
theorem erratum_eq9_logAdj_not_isHermitian :
    let G : SimpleGraph (Fin 2) := ⊤
    let q : Fin 2 → ℍ[ℝ[ε]] :=
      ![1, rigidPose (Quaternion.axisAngleQuat !₂[0, 0, 1] (Real.pi / 4))
        (Quaternion.ofVec !₂[1, 0, 0])]
    let theta : Fin 2 → Fin 2 → ℝ :=
      fun i j ↦ if i < j then Real.pi / 2 else if j < i then -(Real.pi / 2) else 0
    let axis : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ !₂[0, 0, 1]
    let p_b : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i j ↦ if i < j then !₂[1, 0, 0] else if j < i then !₂[0, -1, 0] else 0
    (∀ v, isUnitDualQuat (q v)) ∧
      (∀ i j, ‖axis i j‖ = 1) ∧
      relConfig (q 0) (q 1) =
        rigidPose (Quaternion.axisAngleQuat (axis 0 1) (theta 0 1 / 2))
          (Quaternion.ofVec (p_b 0 1)) ∧
      relConfig (q 1) (q 0) =
        rigidPose (Quaternion.axisAngleQuat (axis 1 0) (theta 1 0 / 2))
          (Quaternion.ofVec (p_b 1 0)) ∧
      ¬ (logAdj G theta axis p_b).IsHermitian := by
  intro G q theta axis p_b
  obtain ⟨hunit1, hstar1, _, hneq⟩ := erratum_eq9_log_not_skew
  have hunit : ∀ v, isUnitDualQuat (q v) := by
    intro v
    fin_cases v
    · exact isUnitDualQuat_one
    · exact hunit1
  have haxis : ∀ i j, ‖axis i j‖ = 1 := by
    intro i j
    have hsq : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp
    change ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1
    nlinarith [norm_nonneg (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))]
  have hrel01 : relConfig (q 0) (q 1) =
      rigidPose (Quaternion.axisAngleQuat (axis 0 1) (theta 0 1 / 2))
        (Quaternion.ofVec (p_b 0 1)) := by
    have hq0 : q 0 = 1 := rfl
    have hq1 : q 1 = rigidPose (Quaternion.axisAngleQuat !₂[0, 0, 1] (Real.pi / 4))
        (Quaternion.ofVec !₂[1, 0, 0]) := rfl
    have hth : theta 0 1 / 2 = Real.pi / 4 := by
      have h01 : theta 0 1 = Real.pi / 2 := by simp [theta]
      rw [h01]; ring
    have hax : axis 0 1 = !₂[0, 0, 1] := rfl
    have hpb : p_b 0 1 = !₂[1, 0, 0] := by simp [p_b]
    rw [relConfig_def, hq0, star_one, one_mul, hq1, hth, hax, hpb]
  have hrel10 : relConfig (q 1) (q 0) =
      rigidPose (Quaternion.axisAngleQuat (axis 1 0) (theta 1 0 / 2))
        (Quaternion.ofVec (p_b 1 0)) := by
    have hq0 : q 0 = 1 := rfl
    have hth : theta 1 0 / 2 = -Real.pi / 4 := by
      have h10 : theta 1 0 = -(Real.pi / 2) := by simp [theta]
      rw [h10]; ring
    have hax : axis 1 0 = !₂[0, 0, 1] := rfl
    have hpb : p_b 1 0 = !₂[0, -1, 0] := by simp [p_b]
    rw [relConfig_def, hq0, mul_one, hth, hax, hpb]
    exact hstar1
  have hnotHerm : ¬ (logAdj G theta axis p_b).IsHermitian := by
    intro hherm
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] ↦ M 1 0) hherm.eq
    have hadj01 : G.Adj 0 1 := by simp [G]
    have hadj10 : G.Adj 1 0 := by simp [G]
    simp only [Matrix.conjTranspose_apply, logAdj_apply, hadj01, hadj10, ↓reduceIte] at h10
    have hth01 : theta 0 1 = Real.pi / 2 := by simp [theta]
    have hth10 : theta 1 0 = -(Real.pi / 2) := by simp [theta]
    have hpb01 : p_b 0 1 = !₂[1, 0, 0] := by simp [p_b]
    have hpb10 : p_b 1 0 = !₂[0, -1, 0] := by simp [p_b]
    rw [hth01, hth10, hpb01, hpb10] at h10
    exact hneq h10.symm
  exact ⟨hunit, haxis, hrel01, hrel10, hnotHerm⟩

private lemma relConfig_trans {a b c : ℍ[ℝ[ε]]} (hb : isUnitDualQuat b) :
    relConfig a b * relConfig b c = relConfig a c := by
  calc relConfig a b * relConfig b c
      = (star a * b) * (star b * c) := by simp only [relConfig_def]
    _ = ((star a * b) * star b) * c := by apply dqExt <;> simp [mul_assoc, mul_add]
    _ = (star a * (b * star b)) * c := by
          congr 1; apply dqExt <;> simp [mul_assoc, mul_add]
    _ = star a * c := by
          rw [isUnitDualQuat_mul_star_self hb]
          have h1 : star a * 1 = star a := by apply dqExt <;> simp
          rw [h1]
    _ = relConfig a c := (relConfig_def a c).symm

private lemma relConfig_self_eq_one {a : ℍ[ℝ[ε]]} (ha : isUnitDualQuat a) :
    relConfig a a = 1 := by
  rw [relConfig_def]
  exact isUnitDualQuat_star_mul_self ha

/-- **Theorem `\ref{dqmhermitian}` (Part 3, `\eqref{cycle}`)**: around any closed vertex loop
`j_0, j_1, ..., j_{k-1}, j_k = j_0` of unit dual quaternion poses, the ordered product of
relative configurations equals `1`. -/
theorem cycle_relConfig_prod_eq_one {k : ℕ} (hk : 0 < k) (j : Fin k → V)
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ v, isUnitDualQuat (q v)) :
    (List.ofFn fun i : Fin k ↦
      relConfig (q (j i)) (q (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩))).prod = 1 := by
  have hprefix : ∀ m : ℕ, (hm : m ≤ k) →
      ((List.ofFn fun i : Fin k ↦
        relConfig (q (j i)) (q (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩))).take m).prod =
        if m = 0 then 1 else relConfig (q (j ⟨0, hk⟩)) (q (j ⟨m % k, Nat.mod_lt _ hk⟩)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_le hm
      have htake : (List.ofFn fun i : Fin k ↦
          relConfig (q (j i)) (q (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩))).take (m + 1) =
        ((List.ofFn fun i : Fin k ↦
          relConfig (q (j i)) (q (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩))).take m) ++
        [relConfig (q (j ⟨m, hm'⟩)) (q (j ⟨(m + 1) % k, Nat.mod_lt _ hk⟩))] := by
        simp only [List.take_add_one, List.getElem?_ofFn, hm', ↓reduceDIte, Option.toList_some]
      rw [htake, List.prod_append, List.prod_singleton, ih (Nat.le_of_lt hm')]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, Nat.succ_ne_zero]
        have h1 : (1 : ℍ[ℝ[ε]]) *
            relConfig (q (j ⟨0, hm'⟩)) (q (j ⟨1 % k, Nat.mod_lt _ hk⟩)) =
            relConfig (q (j ⟨0, hm'⟩)) (q (j ⟨1 % k, Nat.mod_lt _ hk⟩)) := by
          apply dqExt <;> simp
        exact h1
      · simp only [hm0, ↓reduceIte, Nat.succ_ne_zero]
        have hmod : (⟨m % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨m, hm'⟩ := by
          ext; exact Nat.mod_eq_of_lt hm'
        rw [hmod]
        exact relConfig_trans (hq (j ⟨m, hm'⟩))
  have hfull := hprefix k le_rfl
  rw [List.take_of_length_le (by simp), ite_eq_right fun h ↦ absurd h (Nat.ne_of_gt hk)] at hfull
  have hmodk : (⟨k % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ := by
    ext; exact Nat.mod_self k
  rw [hfull, hmodk]
  exact relConfig_self_eq_one (hq (j ⟨0, hk⟩))

/-- **Theorem `\ref{dqmhermitian}` (Part 3, `\eqref{cycle}`) for `relConfigAdj`**: around any
closed vertex loop `j_0, j_1, ..., j_{k-1}, j_k = j_0` of mutually visible agents, the ordered
product of the `(j_i, j_{i+1})` entries of `Ĉ(G)` equals `1`. -/
theorem cycle_relConfigAdj_prod_eq_one {k : ℕ} (hk : 0 < k) (j : Fin k → V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hadj : ∀ i : Fin k, G.Adj (j i) (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩))
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ v, isUnitDualQuat (q v)) :
    (List.ofFn fun i : Fin k ↦
      relConfigAdj G q (j i) (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)).prod = 1 := by
  have hmap : (fun i : Fin k ↦
      relConfigAdj G q (j i) (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)) =
      fun i : Fin k ↦ relConfig (q (j i)) (q (j ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)) := by
    funext i
    simp only [relConfigAdj_apply, hadj i, ↓reduceIte]
  rw [hmap]
  exact cycle_relConfig_prod_eq_one hk j hq

/-- Along any walk `p` in `G` from `u` to `v`, the product of edge relative configurations
telescopes to `relConfig (q u) (q v)`. -/
theorem walk_relConfig_prod_eq {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ x, isUnitDualQuat (q x)) :
    (p.darts.map fun d ↦ relConfig (q d.fst) (q d.snd)).prod = relConfig (q u) (q v) := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.darts_nil, List.map_nil, List.prod_nil]
    exact (relConfig_self_eq_one (hq _)).symm
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.prod_cons, ih]
    exact relConfig_trans (hq b)

/-- Corollary of `\eqref{cycle}` for any closed walk `p : G.Walk u u`. -/
theorem closedWalk_relConfig_prod_eq_one {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ x, isUnitDualQuat (q x)) :
    (p.darts.map fun d ↦ relConfig (q d.fst) (q d.snd)).prod = 1 := by
  rw [walk_relConfig_prod_eq p hq]
  exact relConfig_self_eq_one (hq u)

/-- Corollary of `\eqref{cycle}` for `relConfigAdj` along any closed walk `p : G.Walk u u`. -/
theorem closedWalk_relConfigAdj_prod_eq_one {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (p : G.Walk u u) {q : V → ℍ[ℝ[ε]]} (hq : ∀ x, isUnitDualQuat (q x)) :
    (p.darts.map fun d ↦ relConfigAdj G q d.fst d.snd).prod = 1 := by
  have hmap : (p.darts.map fun d ↦ relConfigAdj G q d.fst d.snd) =
      p.darts.map fun d ↦ relConfig (q d.fst) (q d.snd) := by
    refine List.map_congr_left fun d _ ↦ ?_
    simp only [relConfigAdj_apply, d.adj, ↓reduceIte]
  rw [hmap]
  exact closedWalk_relConfig_prod_eq_one p hq

/-- **Cycle-edge deletion reduction (Section 3)**: if deleting an edge `e` leaves `u` and `v`
reachable (i.e., `e` belongs to a cycle), then `relConfig (q u) (q v)` is reconstructed as the
product of edge relative configurations along a walk in `G.deleteEdges {e}`. -/
theorem relConfig_eq_of_deleteEdges_reachable {G : SimpleGraph V} {e : Sym2 V} {u v : V}
    (hreach : (G.deleteEdges {e}).Reachable u v)
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ x, isUnitDualQuat (q x)) :
    ∃ p : (G.deleteEdges {e}).Walk u v,
      relConfig (q u) (q v) = (p.darts.map fun d ↦ relConfig (q d.fst) (q d.snd)).prod := by
  obtain ⟨p⟩ := hreach
  exact ⟨p, (walk_relConfig_prod_eq p hq).symm⟩

/-- **Cycle-edge deletion preserves connectivity (Section 3)**: deleting any edge `e` belonging to
a cycle `p` in a connected mutual visibility graph `G` yields a connected graph
`G.deleteEdges {e}`. -/
theorem deleteEdges_cycle_connected {G : SimpleGraph V} (hconn : G.Connected) {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) {e : Sym2 V} (he : e ∈ p.edges) :
    (G.deleteEdges {e}).Connected := by
  have hnotBridge : ¬ G.IsBridge e := fun hb ↦ hb.notMem_edges_of_isCycle hp he
  exact hconn.preconnected.connected_deleteEdges_of_not_isBridge hnotBridge

/-- **Spanning-tree reduction (Section 3)**: every connected mutual visibility graph `G`
contains a spanning tree `T ≤ G` such that `T` connects every pair of agents `u, v : V` and
every walk `p : T.Walk u v` uniquely reconstructs `relConfig (q u) (q v)`. -/
theorem exists_spanningTree_relConfig_reconstruct {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ T ≤ G, T.IsTree ∧
      ∀ (q : V → ℍ[ℝ[ε]]), (∀ x, isUnitDualQuat (q x)) →
        ∀ u v : V, Nonempty (T.Walk u v) ∧
          ∀ p : T.Walk u v,
            (p.darts.map fun d ↦ relConfig (q d.fst) (q d.snd)).prod = relConfig (q u) (q v) := by
  obtain ⟨T, hTG, htree⟩ := hconn.exists_isTree_le
  refine ⟨T, hTG, htree, fun q hq u v ↦ ?_⟩
  exact ⟨htree.1.preconnected u v, fun p ↦ walk_relConfig_prod_eq p hq⟩

end VisibilityMatrices

end Papers.arxiv_2204_01229
