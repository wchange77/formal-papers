module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen, "Designing
   Capacitated Subnetworks for Shortest Path Routing", arXiv:2605.06319,
   https://arxiv.org/abs/2605.06319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06319.ColumnGeneration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Counterexample: Pricing Termination Without `(4d)` Separation (`arXiv:2605.06319`)

Formalization of a 14-vertex counterexample to the pricing termination claim in Section 3.1 of
Chimani and Ilsen, *Designing Capacitated Subnetworks for Shortest Path Routing*
(`arXiv:2605.06319`, `main.tex:459-462`).

When a path `P ∈ P_{s,t} \ P'_{s,t}` is absent from the restricted master problem (RMP), both its
variable `z_P` and its shortest-path constraint `(4d)` are absent (`main.tex:459`). Consequently,
an optimal RMP primal-dual pair `(sol, d)` can satisfy dual constraint `(5)` on **every** path in
the network while violating `(4d)` on an omitted path `P`, yielding a solution that is infeasible
for the full MSPND LP, non-SPR-routable, and strictly below the true LP optimum.

## Main definitions

* `Papers.arxiv_2605_06319.CGVertex`, `Papers.arxiv_2605_06319.cgNetwork`,
  `Papers.arxiv_2605_06319.cgTraffic`: 14-vertex DAG with 5 initial shortest `s`–`t` paths
  `R_0..R_4` (lengths `3..7`), `P₁ = (s → v → t)` (length `8`), and `P₂ = (s → u → t)` (length `9`).
* `Papers.arxiv_2605_06319.cgRMPSet`, `Papers.arxiv_2605_06319.cgRMPSol`,
  `Papers.arxiv_2605_06319.cgRMPDual`: active RMP path family (containing all five initial
  shortest paths) and primal-dual optimal RMP pair of value `4`.

## Main results

* `Papers.arxiv_2605_06319.cgRMPChi_not_isSPRRoutable`: the integral connection vector
  underlying `cgRMPSol` is not SPR-routable under any `PathOrder`.
* `Papers.arxiv_2605_06319.column_generation_pricing_termination_not_optimal`: under every
  `PathOrder`, `cgNetwork` satisfies Standing Assumption 1 (full-network SPR-routability),
  `cgRMPSet .s .t` contains all five shortest `s`–`t` paths, `(cgRMPSol, cgRMPDual)` is RMP
  optimal of value `4`, every path in the network satisfies dual constraint `(5)`, yet `cgRMPSol`
  is not full-LP feasible, `cgRMPChi` is not SPR-routable, and every full-LP feasible solution has
  objective at least `5 > 4`.
-/

public section

namespace Papers.arxiv_2605_06319

open Finset TauCeti

/-- Fourteen-vertex DAG exhibiting that pricing termination (`dualPathLHS ≤ 0` for every path in
the network) without separating omitted shortest-path constraints `(4d)` can halt at an RMP
solution that is infeasible for the full MSPND LP and strictly below the true LP optimum. -/
inductive CGVertex : Type
  | s | v | u | t
  | r1 (i : Fin 5)
  | r2 (i : Fin 5)
  deriving DecidableEq

/-- Explicit `Fintype` instance on the 14-vertex counterexample `CGVertex`. -/
instance : Fintype CGVertex where
  elems :=
    {CGVertex.s, CGVertex.v, CGVertex.u, CGVertex.t,
      CGVertex.r1 0, CGVertex.r1 1, CGVertex.r1 2, CGVertex.r1 3, CGVertex.r1 4,
      CGVertex.r2 0, CGVertex.r2 1, CGVertex.r2 2, CGVertex.r2 3, CGVertex.r2 4}
  complete := by
    intro x
    cases x with
    | s | v | u | t => simp
    | r1 i => fin_cases i <;> simp
    | r2 i => fin_cases i <;> simp

/-- Directed adjacency of the 14-vertex column-generation counterexample DAG. -/
@[expose]
def cgAdj : CGVertex → CGVertex → Prop
  | .s, .v => True
  | .v, .t => True
  | .s, .u => True
  | .u, .t => True
  | .s, .r1 _ => True
  | .r1 i, .r2 j => i = j
  | .r2 _, .t => True
  | _, _ => False

/-- Decidability of `cgAdj`. -/
instance : DecidableRel cgAdj := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [cgAdj] <;> infer_instance

/-- Underlying digraph of the column-generation counterexample. -/
@[expose]
def cgGraph : Digraph CGVertex :=
  ⟨cgAdj⟩

/-- Decidability of `cgGraph.Adj`. -/
instance : DecidableRel cgGraph.Adj := inferInstanceAs (DecidableRel cgAdj)

/-- Computable `Fintype` instance on adjacency arrows of `cgGraph`. -/
instance (a b : CGVertex) : Fintype (cgGraph.AdjHom a b) :=
  CapacitatedNetwork.fintypeAdjHom cgGraph a b

/-- Capacitated network for the column-generation counterexample:
* 5 three-arc paths `R_i = (s → r1 i → r2 i → t)` (`i : Fin 5`) of lengths `3, 4, 5, 6, 7`,
  `ccap = 10`, `mult = 1`;
* `P₁ = (s → v → t)` of length `4 + 4 = 8` (the 6th shortest `s`–`t` path), with
  `ccap(s, v) = 11, mult(s, v) = 1` and `ccap(v, t) = 1, mult(v, t) = 11`;
* `P₂ = (s → u → t)` of length `5 + 4 = 9` (the 7th shortest `s`–`t` path),
  `ccap = 10, mult = 1`. -/
@[expose]
def cgNetwork : CapacitatedNetwork CGVertex where
  graph := cgGraph
  len := fun a b _ ↦ match a, b with
    | .s, .v => 4
    | .v, .t => 4
    | .s, .u => 5
    | .u, .t => 4
    | .s, .r1 _ => 1
    | .r1 _, .r2 _ => 1
    | .r2 i, .t => 1 + i.val
    | _, _ => 1
  len_pos := fun a b _ ↦ by
    cases a <;> cases b <;> dsimp only <;> omega
  ccap := fun a b _ ↦ match a, b with
    | .s, .v => 11
    | .v, .t => 1
    | _, _ => 10
  ccap_pos := fun a b _ ↦ by
    cases a <;> cases b <;> dsimp only <;> omega
  mult := fun a b _ ↦ match a, b with
    | .v, .t => 11
    | _, _ => 1
  mult_pos := fun a b _ ↦ by
    cases a <;> cases b <;> dsimp only <;> omega

/-- Traffic matrix for the column-generation counterexample:
`T(s, t) = 10`, `T(s, v) = 1`, `T(v, t) = 1`, and `0` elsewhere. -/
@[expose]
def cgTraffic : TrafficMatrix CGVertex
  | .s, .t => 10
  | .s, .v => 1
  | .v, .t => 1
  | _, _ => 0

/-- Decidability of `cgNetwork.graph.Adj`. -/
instance : DecidableRel cgNetwork.graph.Adj :=
  inferInstanceAs (DecidableRel cgAdj)

/-- Computable `Fintype` instance on adjacency arrows of `cgNetwork.graph`. -/
instance (a b : CGVertex) : Fintype (cgNetwork.graph.AdjHom a b) :=
  inferInstanceAs (Fintype (cgGraph.AdjHom a b))

private theorem cg_mem_arrows_iff {a b : CGVertex} (e : cgNetwork.graph.AdjHom a b)
    (l : List (Arc cgNetwork.graph)) :
    (⟨a, b, e⟩ : Arc cgNetwork.graph) ∈ l ↔ (a, b) ∈ l.map (fun x ↦ (x.1, x.2.1)) := by
  constructor
  · intro h; exact List.mem_map.mpr ⟨⟨a, b, e⟩, h, rfl⟩
  · intro h
    obtain ⟨⟨x, y, e'⟩, hm, heq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simpa [Subsingleton.elim e e'] using hm

private def cgE_sv : cgNetwork.graph.AdjHom .s .v := ⟨trivial⟩
private def cgE_vt : cgNetwork.graph.AdjHom .v .t := ⟨trivial⟩
private def cgE_su : cgNetwork.graph.AdjHom .s .u := ⟨trivial⟩
private def cgE_ut : cgNetwork.graph.AdjHom .u .t := ⟨trivial⟩
private def cgE_sr1 (i : Fin 5) : cgNetwork.graph.AdjHom .s (.r1 i) := ⟨trivial⟩
private def cgE_r1r2 (i : Fin 5) : cgNetwork.graph.AdjHom (.r1 i) (.r2 i) := ⟨rfl⟩
private def cgE_r2t (i : Fin 5) : cgNetwork.graph.AdjHom (.r2 i) .t := ⟨trivial⟩

private theorem cgArc_cases {a b : CGVertex} (e : cgNetwork.graph.AdjHom a b) :
    (⟨a, b, e⟩ : Arc cgNetwork.graph) = ⟨.s, .v, cgE_sv⟩ ∨
    (⟨a, b, e⟩ : Arc cgNetwork.graph) = ⟨.v, .t, cgE_vt⟩ ∨
    (⟨a, b, e⟩ : Arc cgNetwork.graph) = ⟨.s, .u, cgE_su⟩ ∨
    (⟨a, b, e⟩ : Arc cgNetwork.graph) = ⟨.u, .t, cgE_ut⟩ ∨
    (∃ i : Fin 5, (⟨a, b, e⟩ : Arc cgNetwork.graph) = ⟨.s, .r1 i, cgE_sr1 i⟩) ∨
    (∃ i : Fin 5, (⟨a, b, e⟩ : Arc cgNetwork.graph) = ⟨.r1 i, .r2 i, cgE_r1r2 i⟩) ∨
    (∃ i : Fin 5, (⟨a, b, e⟩ : Arc cgNetwork.graph) = ⟨.r2 i, .t, cgE_r2t i⟩) := by
  rcases e with ⟨he⟩
  cases a <;> cases b <;>
    try (exfalso; exact he)
  · left; rfl
  · right; right; left; rfl
  · right; right; right; right; left; exact ⟨_, rfl⟩
  · right; left; rfl
  · right; right; right; left; rfl
  · cases he; right; right; right; right; right; left; exact ⟨_, rfl⟩
  · right; right; right; right; right; right; exact ⟨_, rfl⟩

private def cgPath_sv : SimplePath cgNetwork.graph .s .v :=
  SimplePath.single cgE_sv (by decide)

private def cgPath_vt : SimplePath cgNetwork.graph .v .t :=
  SimplePath.single cgE_vt (by decide)

/-- The 6th shortest `s`–`t` path `P₁ = (s → v → t)` (length `8`), omitted from `P'_{s,t}`. -/
def cgPathP1 : SimplePath cgNetwork.graph .s .t where
  walk := ((ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons cgE_sv).cons cgE_vt
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

/-- The 7th shortest `s`–`t` path `P₂ = (s → u → t)` (length `9`), included in `P'_{s,t}`. -/
def cgPathP2 : SimplePath cgNetwork.graph .s .t where
  walk := ((ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons cgE_su).cons cgE_ut
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

/-- The five initial shortest `s`–`t` paths `R_i = (s → r1 i → r2 i → t)` (lengths `3 + i`). -/
def cgPathR (i : Fin 5) : SimplePath cgNetwork.graph .s .t where
  walk :=
    (((ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons (cgE_sr1 i)).cons
      (cgE_r1r2 i)).cons (cgE_r2t i)
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

private theorem cgPathP1_arrows :
    cgPathP1.arrows = [⟨.s, .v, cgE_sv⟩, ⟨.v, .t, cgE_vt⟩] := by
  simp [SimplePath.arrows_eq, cgPathP1]

private theorem cgPathP2_arrows :
    cgPathP2.arrows = [⟨.s, .u, cgE_su⟩, ⟨.u, .t, cgE_ut⟩] := by
  simp [SimplePath.arrows_eq, cgPathP2]

private theorem cgPathR_arrows (i : Fin 5) :
    (cgPathR i).arrows =
      [⟨.s, .r1 i, cgE_sr1 i⟩, ⟨.r1 i, .r2 i, cgE_r1r2 i⟩, ⟨.r2 i, .t, cgE_r2t i⟩] := by
  simp [SimplePath.arrows_eq, cgPathR]

private theorem cgWalk_to_s {x : CGVertex} (w : ArrowWalk cgNetwork.graph.AdjHom x .s) :
    x = .s := by
  cases w with
  | nil => rfl
  | cons _ e =>
    rename_i mid
    have h := e.down
    cases mid <;> simp [cgNetwork, cgGraph, cgAdj] at h

private theorem cgWalk_s_s (w : ArrowWalk cgNetwork.graph.AdjHom .s .s) :
    w = ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s := by
  cases w with
  | nil => rfl
  | cons _ e =>
    rename_i mid
    have h := e.down
    cases mid <;> simp [cgNetwork, cgGraph, cgAdj] at h

private theorem cgWalk_from_s_unique {dst : CGVertex} (hdst : dst ≠ .s)
    (e₀ : cgNetwork.graph.AdjHom .s dst)
    (hin : ∀ mid : CGVertex, cgNetwork.graph.Adj mid dst → mid = .s)
    (w : ArrowWalk cgNetwork.graph.AdjHom .s dst) :
    w = (ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons e₀ := by
  cases w with
  | nil => exact absurd rfl hdst
  | cons w' e =>
    rename_i mid
    obtain rfl := hin mid e.down
    rw [cgWalk_s_s w']
    cases e; cases e₀; rfl

private theorem cgWalk_s_v (w : ArrowWalk cgNetwork.graph.AdjHom .s .v) :
    w = (ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons cgE_sv :=
  cgWalk_from_s_unique (by decide) cgE_sv
    (fun mid h ↦ by cases mid <;> first | rfl | simp [cgNetwork, cgGraph, cgAdj] at h) w

private theorem cgWalk_s_u (w : ArrowWalk cgNetwork.graph.AdjHom .s .u) :
    w = (ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons cgE_su :=
  cgWalk_from_s_unique (by decide) cgE_su
    (fun mid h ↦ by cases mid <;> first | rfl | simp [cgNetwork, cgGraph, cgAdj] at h) w

private theorem cgWalk_s_r1 (i : Fin 5) (w : ArrowWalk cgNetwork.graph.AdjHom .s (.r1 i)) :
    w = (ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons (cgE_sr1 i) :=
  cgWalk_from_s_unique (fun h ↦ by cases h) (cgE_sr1 i)
    (fun mid h ↦ by cases mid <;> first | rfl | simp [cgNetwork, cgGraph, cgAdj] at h) w

private theorem cgWalk_s_r2 (i : Fin 5) (w : ArrowWalk cgNetwork.graph.AdjHom .s (.r2 i)) :
    w = ((ArrowWalk.nil (Q := cgNetwork.graph.AdjHom) .s).cons (cgE_sr1 i)).cons (cgE_r1r2 i) := by
  cases w with
  | cons w' e =>
    rename_i mid
    have he := e.down
    cases mid with
    | r1 j =>
      have hji : j = i := he
      subst hji
      rw [cgWalk_s_r1 j w']
      cases e; rfl
    | _ => simp [cgNetwork, cgGraph, cgAdj] at he

private theorem cgPath_sv_unique (p : SimplePath cgNetwork.graph .s .v) :
    p = cgPath_sv := by
  apply SimplePath.ext_vertices
  rw [cgWalk_s_v p.walk, cgPath_sv, SimplePath.vertices_single]
  simp

private theorem cgPath_vt_unique (p : SimplePath cgNetwork.graph .v .t) :
    p = cgPath_vt := by
  rcases p with ⟨w, hw⟩
  cases w with
  | cons w' e =>
    rename_i mid
    have he := e.down
    cases mid with
    | v =>
      cases w' with
      | nil =>
        apply SimplePath.ext_vertices
        rw [cgPath_vt, SimplePath.vertices_single]
        simp
      | cons w2 e2 =>
        rename_i mid2
        have h2 := e2.down
        cases mid2 with
        | s => exact absurd (cgWalk_to_s w2) (by decide)
        | _ => simp [cgNetwork, cgGraph, cgAdj] at h2
    | u =>
      cases w' with
      | cons w2 e2 =>
        rename_i mid2
        have h2 := e2.down
        cases mid2 with
        | s => exact absurd (cgWalk_to_s w2) (by decide)
        | _ => simp [cgNetwork, cgGraph, cgAdj] at h2
    | r2 j =>
      cases w' with
      | cons w2 e2 =>
        rename_i mid2
        have h2 := e2.down
        cases mid2 with
        | r1 k =>
          cases w2 with
          | cons w3 e3 =>
            rename_i mid3
            have h3 := e3.down
            cases mid3 with
            | s => exact absurd (cgWalk_to_s w3) (by decide)
            | _ => simp [cgNetwork, cgGraph, cgAdj] at h3
        | _ => simp [cgNetwork, cgGraph, cgAdj] at h2
    | _ => simp [cgNetwork, cgGraph, cgAdj] at he

private theorem cgPath_st_cases (p : SimplePath cgNetwork.graph .s .t) :
    p = cgPathP1 ∨ p = cgPathP2 ∨ ∃ i : Fin 5, p = cgPathR i := by
  rcases p with ⟨w, hw⟩
  cases w with
  | cons w' e =>
    rename_i mid
    have he := e.down
    cases mid with
    | v =>
      left
      apply SimplePath.ext; dsimp only [cgPathP1]
      rw [cgWalk_s_v w']; cases e; rfl
    | u =>
      right; left
      apply SimplePath.ext; dsimp only [cgPathP2]
      rw [cgWalk_s_u w']; cases e; rfl
    | r2 i =>
      right; right
      refine ⟨i, SimplePath.ext ?_⟩
      dsimp only [cgPathR]
      rw [cgWalk_s_r2 i w']; cases e; rfl
    | _ => simp [cgNetwork, cgGraph, cgAdj] at he

private theorem cgPathP1_len : cgNetwork.pathLen cgPathP1 = 8 := by
  rw [CapacitatedNetwork.pathLen_eq, cgPathP1_arrows]; rfl

private theorem cgPathP2_len : cgNetwork.pathLen cgPathP2 = 9 := by
  rw [CapacitatedNetwork.pathLen_eq, cgPathP2_arrows]; rfl

private theorem cgPathR_len (i : Fin 5) : cgNetwork.pathLen (cgPathR i) = 3 + i.val := by
  rw [CapacitatedNetwork.pathLen_eq, cgPathR_arrows]
  simp [cgNetwork]; omega

private theorem cgPath_ne_P1_P2 : cgPathP1 ≠ cgPathP2 := by
  intro h; have := congrArg cgNetwork.pathLen h; rw [cgPathP1_len, cgPathP2_len] at this; omega

private theorem cgPath_ne_R_P1 (i : Fin 5) : cgPathR i ≠ cgPathP1 := by
  intro h; have := congrArg cgNetwork.pathLen h; rw [cgPathR_len, cgPathP1_len] at this; omega

private theorem cgPath_ne_R_P2 (i : Fin 5) : cgPathR i ≠ cgPathP2 := by
  intro h; have := congrArg cgNetwork.pathLen h; rw [cgPathR_len, cgPathP2_len] at this; omega

private theorem cgPathR_inj {i j : Fin 5} (h : cgPathR i = cgPathR j) : i = j := by
  have := congrArg cgNetwork.pathLen h
  rw [cgPathR_len, cgPathR_len] at this
  exact Fin.ext (by omega)

/-- Active path subset `P'` for the column-generation counterexample: `P'_{s,t}` contains all five
shortest `s`–`t` paths `R_0, ..., R_4` plus `P₂ = (s → u → t)`, omitting only the 6th shortest
path `P₁ = (s → v → t)`. -/
noncomputable def cgRMPSet (a b : CGVertex) : Finset (SimplePath cgNetwork.graph a b) := by
  classical
  exact match a, b with
    | .s, .t => {cgPathR 0, cgPathR 1, cgPathR 2, cgPathR 3, cgPathR 4, cgPathP2}
    | .s, .v => {cgPath_sv}
    | .v, .t => {cgPath_vt}
    | _, _ => ∅

/-- Primal RMP solution of objective `4`: activates `s → v → t` and `s → u → t` (`x = y = 1`),
routing `(s, t)` on `P₂` (`z(P₂) = 1`) instead of the shorter active path `P₁`. -/
noncomputable def cgRMPSol : MSPNDSolution cgNetwork where
  x := fun a b _ ↦ match a, b with
    | .s, .v | .v, .t | .s, .u | .u, .t => 1
    | _, _ => 0
  y := fun a b _ ↦ match a, b with
    | .s, .v | .v, .t | .s, .u | .u, .t => 1
    | _, _ => 0
  z := fun a b p ↦ by
    classical
    exact match a, b, p with
      | .s, .v, _ => 1
      | .v, .t, _ => 1
      | .s, .t, p => if p = cgPathP2 then 1 else 0
      | _, _, _ => 0

/-- Integral connection vector corresponding to `cgRMPSol.x` (`1` on `sv, vt, su, ut`, else `0`). -/
def cgRMPChi : Assignment cgNetwork.graph.AdjHom ℕ :=
  fun a b _ ↦ match a, b with
    | .s, .v | .v, .t | .s, .u | .u, .t => 1
    | _, _ => 0

/-- Optimal dual RMP solution of objective `4` that satisfies dual constraint `(5)` on every path
of `cgNetwork` (including strict slack `-8 ≤ 0` on the omitted path `P₁`). -/
def cgRMPDual : MSPNDDual cgNetwork where
  α := fun a b ↦ match a, b with
    | .s, .v => 1
    | .v, .t => 1
    | .s, .t => 2
    | _, _ => 0
  β := fun src dst a b _ ↦ match src, dst, a, b with
    | .s, .v, .s, .v => 1
    | .s, .t, .s, .u => 1
    | .s, .t, .u, .t => 1
    | .s, .t, .s, .r1 _ => 1
    | .s, .t, .r1 _, .r2 _ => 1
    | .s, .t, .r2 _, .t => 1
    | _, _, _, _ => 0
  γ := fun a b _ ↦ match a, b with
    | .v, .t => 1
    | _, _ => 0
  δ := fun _ _ _ ↦ 0
  μ := fun a b _ ↦ match a, b with
    | .s, .v | .s, .u | .u, .t | .s, .r1 _ | .r1 _, .r2 _ | .r2 _, .t => 1
    | _, _ => 0
  ν := fun _ _ _ ↦ 0
  u := fun _ _ _ ↦ 0
  v := fun _ _ _ ↦ 0

private theorem cgTraffic_pos_iff (a b : CGVertex) :
    0 < cgTraffic a b ↔ (a = .s ∧ b = .t) ∨ (a = .s ∧ b = .v) ∨ (a = .v ∧ b = .t) := by
  cases a <;> cases b <;> simp [cgTraffic]

private theorem cg_allSimplePaths_sv :
    allSimplePaths cgNetwork.graph .s .v = {cgPath_sv} := by
  apply allSimplePaths_eq_of_forall_mem
  intro p; simp [cgPath_sv_unique p]

private theorem cg_allSimplePaths_vt :
    allSimplePaths cgNetwork.graph .v .t = {cgPath_vt} := by
  apply allSimplePaths_eq_of_forall_mem
  intro p; simp [cgPath_vt_unique p]

private theorem cg_sum_st (f : SimplePath cgNetwork.graph .s .t → ℝ) :
    (∑ p ∈ allSimplePaths cgNetwork.graph .s .t, f p) =
      f cgPathP1 + f cgPathP2 + ∑ i : Fin 5, f (cgPathR i) := by
  classical
  have hall : allSimplePaths cgNetwork.graph .s .t =
      {cgPathP1, cgPathP2, cgPathR 0, cgPathR 1, cgPathR 2, cgPathR 3, cgPathR 4} := by
    apply allSimplePaths_eq_of_forall_mem
    intro p
    rcases cgPath_st_cases p with rfl | rfl | ⟨i, rfl⟩
    · simp
    · simp
    · fin_cases i <;> simp
  rw [hall, Fin.sum_univ_five]
  have hn1 : cgPathP1 ∉ ({cgPathP2, cgPathR 0, cgPathR 1, cgPathR 2, cgPathR 3, cgPathR 4} :
      Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨cgPath_ne_P1_P2, (cgPath_ne_R_P1 0).symm, (cgPath_ne_R_P1 1).symm,
      (cgPath_ne_R_P1 2).symm, (cgPath_ne_R_P1 3).symm, (cgPath_ne_R_P1 4).symm⟩
  have hn2 : cgPathP2 ∉ ({cgPathR 0, cgPathR 1, cgPathR 2, cgPathR 3, cgPathR 4} :
      Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(cgPath_ne_R_P2 0).symm, (cgPath_ne_R_P2 1).symm, (cgPath_ne_R_P2 2).symm,
      (cgPath_ne_R_P2 3).symm, (cgPath_ne_R_P2 4).symm⟩
  have hnr : ∀ (i j : Fin 5), i ≠ j → cgPathR i ≠ cgPathR j :=
    fun _ _ hij heq ↦ hij (cgPathR_inj heq)
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2]
  rw [Finset.sum_insert (by simp [hnr 0 1, hnr 0 2, hnr 0 3, hnr 0 4])]
  rw [Finset.sum_insert (by simp [hnr 1 2, hnr 1 3, hnr 1 4])]
  rw [Finset.sum_insert (by simp [hnr 2 3, hnr 2 4])]
  rw [Finset.sum_insert (by simp [hnr 3 4])]
  rw [Finset.sum_singleton]
  ring

private theorem cg_sum_univ (g : CGVertex → ℝ) :
    (∑ b : CGVertex, g b) =
      g .s + g .v + g .u + g .t +
      g (.r1 0) + g (.r1 1) + g (.r1 2) + g (.r1 3) + g (.r1 4) +
      g (.r2 0) + g (.r2 1) + g (.r2 2) + g (.r2 3) + g (.r2 4) := by
  change Finset.sum {CGVertex.s, CGVertex.v, CGVertex.u, CGVertex.t,
    CGVertex.r1 0, CGVertex.r1 1, CGVertex.r1 2, CGVertex.r1 3, CGVertex.r1 4,
    CGVertex.r2 0, CGVertex.r2 1, CGVertex.r2 2, CGVertex.r2 3, CGVertex.r2 4} g = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    CGVertex.r1.injEq, CGVertex.r2.injEq, Fin.reduceEq, or_self, not_false_eq_true, reduceCtorEq]
  ring

private theorem cg_arrowSum_eq {f : Assignment cgNetwork.graph.AdjHom ℝ} :
    arrowSum f Finset.univ Finset.univ =
      f cgE_sv + f cgE_vt + f cgE_su + f cgE_ut +
      ∑ i : Fin 5, (f (cgE_sr1 i) + f (cgE_r1r2 i) + f (cgE_r2t i)) := by
  have hterm : ∀ (a b : CGVertex),
      (∑ e : cgNetwork.graph.AdjHom a b, f e) =
        if h : cgNetwork.graph.Adj a b then f ⟨h⟩ else 0 := by
    intro a b
    by_cases h : cgNetwork.graph.Adj a b
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_single (⟨h⟩ : cgNetwork.graph.AdjHom a b)
        (fun x _ hx ↦ (hx (Subsingleton.elim x (⟨h⟩ : cgNetwork.graph.AdjHom a b))).elim)
        (fun hn ↦ (hn (Finset.mem_univ _)).elim)
    · simp only [h, ↓reduceDIte]
      have hemp : IsEmpty (cgNetwork.graph.AdjHom a b) := ⟨fun x ↦ h x.down⟩
      exact Finset.sum_of_isEmpty _
  rw [arrowSum_def]
  simp_rw [hterm]
  have h1 : ∀ a : CGVertex,
      (∑ b : CGVertex, if h : cgNetwork.graph.Adj a b then f ⟨h⟩ else 0) =
        match a with
        | .s => f cgE_sv + f cgE_su +
            (f (cgE_sr1 0) + f (cgE_sr1 1) + f (cgE_sr1 2) + f (cgE_sr1 3) + f (cgE_sr1 4))
        | .v => f cgE_vt
        | .u => f cgE_ut
        | .t => 0
        | .r1 i => f (cgE_r1r2 i)
        | .r2 i => f (cgE_r2t i) := by
    intro a
    rw [cg_sum_univ]
    cases a with
    | s =>
      simp only [cgNetwork, cgGraph, cgAdj, ↓reduceDIte, add_zero, zero_add]
      change f cgE_sv + f cgE_su + f (cgE_sr1 0) + f (cgE_sr1 1) + f (cgE_sr1 2) +
        f (cgE_sr1 3) + f (cgE_sr1 4) = _
      ring
    | v => simp [cgNetwork, cgGraph, cgAdj, cgE_vt]
    | u => simp [cgNetwork, cgGraph, cgAdj, cgE_ut]
    | t => simp [cgNetwork, cgGraph, cgAdj]
    | r1 i => fin_cases i <;> simp [cgNetwork, cgGraph, cgAdj, cgE_r1r2]
    | r2 i => fin_cases i <;> simp [cgNetwork, cgGraph, cgAdj, cgE_r2t]
  simp_rw [h1]
  rw [cg_sum_univ, Fin.sum_univ_five]
  ring

private theorem cg_sum_K_nat (g : CGVertex → CGVertex → ℕ)
    (hg : ∀ x y, cgTraffic x y = 0 → g x y = 0) :
    (∑ x : CGVertex, ∑ y : CGVertex, g x y) = g .s .t + g .s .v + g .v .t := by
  have hinner : ∀ x : CGVertex,
      (∑ y : CGVertex, g x y) =
        match x with
        | .s => g .s .t + g .s .v
        | .v => g .v .t
        | _ => 0 := by
    intro x
    cases x with
    | s =>
      rw [Finset.sum_eq_add CGVertex.t CGVertex.v (by decide)]
      · rintro y _ ⟨hyt, hyv⟩; apply hg .s y; cases y <;> simp_all [cgTraffic]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | v =>
      rw [Finset.sum_eq_single CGVertex.t]
      · intro y _ hyt; apply hg .v y; cases y <;> simp_all [cgTraffic]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | u | t | r1 _ | r2 _ =>
      apply Finset.sum_eq_zero; intro y _
      apply hg _ y; cases y <;> simp [cgTraffic]
  simp_rw [hinner]
  rw [Finset.sum_eq_add CGVertex.s CGVertex.v (by decide)]
  · rintro x _ ⟨hxs, hxv⟩; cases x <;> simp_all
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem cg_sum_K_real (g : CGVertex → CGVertex → ℝ) :
    (∑ a : CGVertex, ∑ b : CGVertex, if 0 < cgTraffic a b then g a b else 0) =
      g .s .t + g .s .v + g .v .t := by
  have hinner : ∀ a : CGVertex,
      (∑ b : CGVertex, if 0 < cgTraffic a b then g a b else 0) =
        match a with
        | .s => g .s .t + g .s .v
        | .v => g .v .t
        | _ => 0 := by
    intro a
    cases a with
    | s =>
      rw [Finset.sum_eq_add CGVertex.t CGVertex.v (by decide)]
      · simp [cgTraffic]
      · rintro y _ ⟨hyt, hyv⟩
        have h0 : ¬ (0 < cgTraffic .s y) := by cases y <;> simp_all [cgTraffic]
        simp [h0]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | v =>
      rw [Finset.sum_eq_single CGVertex.t]
      · simp [cgTraffic]
      · intro y _ hyt
        have h0 : ¬ (0 < cgTraffic .v y) := by cases y <;> simp_all [cgTraffic]
        simp [h0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | u | t | r1 _ | r2 _ =>
      apply Finset.sum_eq_zero; intro y _
      simp [cgTraffic]
  simp_rw [hinner]
  rw [Finset.sum_eq_add CGVertex.s CGVertex.v (by decide)]
  · rintro x _ ⟨hxs, hxv⟩; cases x <;> simp_all
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem cg_full_isSPRRoutable (ord : PathOrder cgNetwork) :
    cgNetwork.IsSPRRoutable ord cgNetwork.mult cgTraffic := by
  classical
  rw [CapacitatedNetwork.isSPRRoutable_iff]
  let route : ∀ (a b : CGVertex), 0 < cgTraffic a b → SimplePath cgNetwork.graph a b :=
    fun a b h ↦
      if h1 : a = .s ∧ b = .t then h1.1.symm ▸ h1.2.symm ▸ cgPathR 0
      else if h2 : a = .s ∧ b = .v then h2.1.symm ▸ h2.2.symm ▸ cgPath_sv
      else
        have h3 : a = .v ∧ b = .t := by
          rcases (cgTraffic_pos_iff a b).mp h with h' | h' | h'
          · exact (h1 h').elim
          · exact (h2 h').elim
          · exact h'
        h3.1.symm ▸ h3.2.symm ▸ cgPath_vt
  have hrt_st : route .s .t (by simp [cgTraffic]) = cgPathR 0 := by simp [route]
  have hrt_sv : route .s .v (by simp [cgTraffic]) = cgPath_sv := by simp [route]
  have hrt_vt : route .v .t (by simp [cgTraffic]) = cgPath_vt := by simp [route]
  refine ⟨route, fun a b hab ↦ ?_, fun a b e ↦ ?_⟩
  · rcases (cgTraffic_pos_iff a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hrt_st, CapacitatedNetwork.isShortestActivePath_iff]
      refine ⟨(CapacitatedNetwork.isActivePath_iff _).mpr fun x _ ↦ cgNetwork.mult_pos x.2.2,
        fun q _ ↦ ?_⟩
      rcases cgPath_st_cases q with rfl | rfl | ⟨i, rfl⟩
      · right; exact ord.of_pathLen_lt (by rw [cgPathR_len, cgPathP1_len]; simp)
      · right; exact ord.of_pathLen_lt (by rw [cgPathR_len, cgPathP2_len]; simp)
      · by_cases hi : i = 0
        · left; subst hi; rfl
        · right
          exact ord.of_pathLen_lt (by
            rw [cgPathR_len, cgPathR_len]
            have : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
            omega)
    · rw [hrt_sv, CapacitatedNetwork.isShortestActivePath_iff]
      exact ⟨(CapacitatedNetwork.isActivePath_iff _).mpr fun x _ ↦ cgNetwork.mult_pos x.2.2,
        fun q _ ↦ Or.inl (cgPath_sv_unique q)⟩
    · rw [hrt_vt, CapacitatedNetwork.isShortestActivePath_iff]
      exact ⟨(CapacitatedNetwork.isActivePath_iff _).mpr fun x _ ↦ cgNetwork.mult_pos x.2.2,
        fun q _ ↦ Or.inl (cgPath_vt_unique q)⟩
  · rw [cg_sum_K_nat _ (fun x y h0 ↦ by simp [h0])]
    simp only [hrt_st, hrt_sv, hrt_vt, cgTraffic, cg_mem_arrows_iff,
      cgPathR_arrows, cgPath_sv, cgPath_vt, SimplePath.arrows_single]
    rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        reduceCtorEq, CGVertex.r1.injEq, CGVertex.r2.injEq, and_false, true_and,
        and_true, or_false, false_or, or_self, ↓reduceIte, cgNetwork]
    all_goals try omega
    all_goals split_ifs <;> omega

/-- The integral connection vector `cgRMPChi` underlying `cgRMPSol` is **not** SPR-routable under
any `PathOrder` (since `P₁ = (s → v → t)` is the shortest active `s`–`t` path, overflowing `vt`). -/
theorem cgRMPChi_not_isSPRRoutable (ord : PathOrder cgNetwork) :
    ¬ cgNetwork.IsSPRRoutable ord cgRMPChi cgTraffic := by
  intro hspr
  rw [CapacitatedNetwork.isSPRRoutable_iff] at hspr
  obtain ⟨route, hshort, hcap⟩ := hspr
  have hst : 0 < cgTraffic .s .t := by simp [cgTraffic]
  have hvt : 0 < cgTraffic .v .t := by simp [cgTraffic]
  have hP1_act : cgNetwork.IsActivePath cgRMPChi cgPathP1 := by
    rw [CapacitatedNetwork.isActivePath_iff]
    intro a ha
    rw [cgPathP1_arrows] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [cgRMPChi]
  have hrt_st : route .s .t hst = cgPathP1 := by
    have hsp := (CapacitatedNetwork.isShortestActivePath_iff _).mp (hshort .s .t hst)
    rcases cgPath_st_cases (route .s .t hst) with h | h | ⟨i, h⟩
    · exact h
    · exfalso
      rcases hsp.2 cgPathP1 hP1_act with hEq | hgt
      · exact cgPath_ne_P1_P2 (hEq.trans h)
      · rw [h] at hgt
        exact ord.asymm hgt (ord.of_pathLen_lt (by rw [cgPathP1_len, cgPathP2_len]; omega))
    · exfalso
      have hact := (CapacitatedNetwork.isActivePath_iff _).mp hsp.1
      have hmem : (⟨.s, .r1 i, cgE_sr1 i⟩ : Arc cgNetwork.graph) ∈ (route .s .t hst).arrows := by
        rw [h, cgPathR_arrows]; simp
      have hpos := hact _ hmem
      simp [cgRMPChi] at hpos
  have hrt_vt : route .v .t hvt = cgPath_vt := cgPath_vt_unique _
  have hcap_vt := hcap cgE_vt
  rw [cg_sum_K_nat _ (fun x y h0 ↦ by simp [h0])] at hcap_vt
  have hmem_st : (⟨.v, .t, cgE_vt⟩ : Arc cgNetwork.graph) ∈ (route .s .t hst).arrows := by
    rw [hrt_st, cgPathP1_arrows]; simp
  have hmem_vt : (⟨.v, .t, cgE_vt⟩ : Arc cgNetwork.graph) ∈ (route .v .t hvt).arrows := by
    rw [hrt_vt, cgPath_vt, SimplePath.arrows_single]; simp
  simp only [hst, hvt, ↓reduceDIte, hmem_st, hmem_vt, ↓reduceIte] at hcap_vt
  simp only [cgTraffic, cgNetwork, cgRMPChi] at hcap_vt
  omega

private theorem cg_rmp_primal_feasible (ord : PathOrder cgNetwork) :
    IsRMPPrimalFeasible cgNetwork ord cgTraffic cgRMPSet cgRMPSol := by
  classical
  have hP1_notmem : cgPathP1 ∉ cgRMPSet .s .t := by
    simp only [cgRMPSet, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(cgPath_ne_R_P1 0).symm, (cgPath_ne_R_P1 1).symm, (cgPath_ne_R_P1 2).symm,
      (cgPath_ne_R_P1 3).symm, (cgPath_ne_R_P1 4).symm, cgPath_ne_P1_P2⟩
  have harc_sv : ∀ {a b : CGVertex} (e : cgNetwork.graph.AdjHom a b),
      arcPathFlow cgRMPSol .s .v e = if (a, b) ∈ [(.s, .v)] then 1 else 0 := by
    intro a b e
    rw [arcPathFlow_eq_sum, cg_allSimplePaths_sv, Finset.sum_singleton]
    simp only [cg_mem_arrows_iff, cgPath_sv, SimplePath.arrows_single, List.map_cons,
      List.map_nil, cgRMPSol]
  have harc_vt : ∀ {a b : CGVertex} (e : cgNetwork.graph.AdjHom a b),
      arcPathFlow cgRMPSol .v .t e = if (a, b) ∈ [(.v, .t)] then 1 else 0 := by
    intro a b e
    rw [arcPathFlow_eq_sum, cg_allSimplePaths_vt, Finset.sum_singleton]
    simp only [cg_mem_arrows_iff, cgPath_vt, SimplePath.arrows_single, List.map_cons,
      List.map_nil, cgRMPSol]
  have harc_st : ∀ {a b : CGVertex} (e : cgNetwork.graph.AdjHom a b),
      arcPathFlow cgRMPSol .s .t e = if (a, b) ∈ [(.s, .u), (.u, .t)] then 1 else 0 := by
    intro a b e
    rw [arcPathFlow_eq_sum, Finset.sum_eq_single cgPathP2]
    · simp only [cg_mem_arrows_iff, cgPathP2_arrows, List.map_cons, List.map_nil, cgRMPSol,
        ↓reduceIte]
    · intro p _ hpne; simp [cgRMPSol, hpne]
    · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
  exact
    { z_zero_outside := fun a b hab p hnot ↦ by
        rcases (cgTraffic_pos_iff a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hpne : p ≠ cgPathP2 := by
            intro h; subst h; exact hnot (by simp [cgRMPSet])
          simp [cgRMPSol, hpne]
        · exact (hnot (by rw [cgPath_sv_unique p]; simp [cgRMPSet])).elim
        · exact (hnot (by rw [cgPath_vt_unique p]; simp [cgRMPSet])).elim
      conn := fun a b hab ↦ by
        rcases (cgTraffic_pos_iff a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 : ∑ p ∈ allSimplePaths cgNetwork.graph .s .t, cgRMPSol.z p = 1 := by
            rw [Finset.sum_eq_single cgPathP2]
            · simp [cgRMPSol]
            · intro p _ hpne; simp [cgRMPSol, hpne]
            · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
          linarith
        · rw [cg_allSimplePaths_sv, Finset.sum_singleton]; simp [cgRMPSol]
        · rw [cg_allSimplePaths_vt, Finset.sum_singleton]; simp [cgRMPSol]
      edgeBuying := fun src dst hst a b e ↦ by
        rcases (cgTraffic_pos_iff src dst).mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [harc_st e]
          rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [cgRMPSol]
        · rw [harc_sv e]
          rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [cgRMPSol]
        · rw [harc_vt e]
          rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [cgRMPSol]
      cap := fun a b e ↦ by
        rw [cg_sum_K_real, harc_st e, harc_sv e, harc_vt e]
        rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;>
          simp [cgTraffic, cgNetwork, cgRMPSol]
      shortest_active := fun src dst hst p hp_mem ↦ by
        rcases (cgTraffic_pos_iff src dst).mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hlf : longerPathFlow ord cgRMPSol p = if ord.lt p cgPathP2 then 1 else 0 := by
            rw [longerPathFlow_eq_sum, Finset.sum_eq_single cgPathP2]
            · simp [cgRMPSol]
            · intro q _ hqne; simp [cgRMPSol, hqne]
            · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
          rw [hlf]
          rcases cgPath_st_cases p with rfl | rfl | ⟨i, rfl⟩
          · exact (hP1_notmem hp_mem).elim
          · have hec : cgPathP2.edgeCount = 2 := by
              rw [← SimplePath.length_arrows, cgPathP2_arrows]; rfl
            rw [hec, pathYSum_eq, cgPathP2_arrows]
            simp [ord.irrefl, cgRMPSol]; norm_num
          · have hec : (cgPathR i).edgeCount = 3 := by
              rw [← SimplePath.length_arrows, cgPathR_arrows]; rfl
            rw [hec, pathYSum_eq, cgPathR_arrows]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cgRMPSol]
            split_ifs <;> norm_num
        · rw [cgPath_sv_unique p, longerPathFlow_eq_sum, cg_allSimplePaths_sv, Finset.sum_singleton]
          simp [ord.irrefl, pathYSum_single, cgPath_sv, SimplePath.edgeCount_single, cgRMPSol]
        · rw [cgPath_vt_unique p, longerPathFlow_eq_sum, cg_allSimplePaths_vt, Finset.sum_singleton]
          simp [ord.irrefl, pathYSum_single, cgPath_vt, SimplePath.edgeCount_single, cgRMPSol]
      connDown := fun a b e ↦ by
        rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [cgRMPSol]
      connUp := fun a b e ↦ by
        rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [cgRMPSol, cgNetwork]
      x_nonneg := fun a b e ↦ by
        rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [cgRMPSol]
      x_le_mult := fun a b e ↦ by
        rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [cgRMPSol, cgNetwork]
      y_nonneg := fun a b e ↦ by
        rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [cgRMPSol]
      y_le_one := fun a b e ↦ by
        rcases cgArc_cases e with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [cgRMPSol]
      z_nonneg := fun a b _ p ↦ by
        dsimp only [cgRMPSol]; split <;> try norm_num
        split_ifs <;> norm_num }

private theorem cg_dual_all_paths (ord : PathOrder cgNetwork) :
    ∀ a b : CGVertex, 0 < cgTraffic a b →
      ∀ p : SimplePath cgNetwork.graph a b,
        dualPathLHS cgNetwork ord cgTraffic cgRMPDual a b p ≤ 0 := by
  classical
  intro a b hab p
  rw [dualPathLHS_eq]
  have hδ0 : (∑ q ∈ allSimplePaths cgNetwork.graph a b,
      if ord.lt q p then cgRMPDual.δ q else 0) = 0 := by
    apply Finset.sum_eq_zero; intro q _; simp [cgRMPDual]
  rw [hδ0]
  rcases (cgTraffic_pos_iff a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases cgPath_st_cases p with rfl | rfl | ⟨i, rfl⟩
    · rw [cgPathP1_arrows]; simp [cgRMPDual, cgTraffic]; norm_num
    · rw [cgPathP2_arrows]; simp [cgRMPDual, cgTraffic]; norm_num
    · rw [cgPathR_arrows]; simp [cgRMPDual, cgTraffic]; norm_num
  · rw [cgPath_sv_unique p, cgPath_sv, SimplePath.arrows_single]
    simp [cgRMPDual, cgTraffic]
  · rw [cgPath_vt_unique p, cgPath_vt, SimplePath.arrows_single]
    simp [cgRMPDual, cgTraffic]

private theorem cg_rmp_dual_feasible (ord : PathOrder cgNetwork) :
    IsRMPDualFeasible cgNetwork ord cgTraffic cgRMPSet cgRMPDual := by
  classical
  exact
    { δ_zero_outside := fun _ _ _ _ _ ↦ rfl
      α_nonneg := fun a b _ ↦ by dsimp only [cgRMPDual]; split <;> norm_num
      β_nonneg := fun src dst _ a b _ ↦ by dsimp only [cgRMPDual]; split <;> norm_num
      γ_nonneg := fun a b _ ↦ by dsimp only [cgRMPDual]; split <;> norm_num
      δ_nonneg := fun _ _ _ _ ↦ le_rfl
      μ_nonneg := fun a b _ ↦ by dsimp only [cgRMPDual]; split <;> norm_num
      ν_nonneg := fun _ _ _ ↦ le_rfl
      u_nonneg := fun _ _ _ ↦ le_rfl
      v_nonneg := fun _ _ _ ↦ le_rfl
      dual_x := fun a b _ ↦ by
        dsimp only [cgRMPDual, cgNetwork]
        cases a <;> cases b <;> norm_num
      dual_y := fun a b e ↦ by
        have harc0 : ∀ src dst, arcDeltaSum cgRMPDual src dst e = 0 := by
          intro src dst; rw [arcDeltaSum_eq_sum]
          apply Finset.sum_eq_zero; intro p _; simp [cgRMPDual]
        simp_rw [harc0, sub_zero]
        rw [cg_sum_K_real]
        dsimp only [cgRMPDual]
        cases a <;> cases b <;> norm_num
      dual_z_active := fun a b hab p _ ↦ cg_dual_all_paths ord a b hab p }

private theorem cg_rmp_not_full_lp (ord : PathOrder cgNetwork) :
    ¬ IsMSPNDLPFeasible cgNetwork ord cgTraffic cgRMPSol := by
  classical
  intro hfull
  have hshort := hfull.shortest .s .t (by simp [cgTraffic]) cgPathP1
  have hlt : ord.lt cgPathP1 cgPathP2 :=
    ord.of_pathLen_lt (by rw [cgPathP1_len, cgPathP2_len]; omega)
  have hlf : longerPathFlow ord cgRMPSol cgPathP1 = 1 := by
    rw [longerPathFlow_eq_sum, Finset.sum_eq_single cgPathP2]
    · simp [cgRMPSol, hlt]
    · intro q _ hqne; simp [cgRMPSol, hqne]
    · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
  have hys : pathYSum cgRMPSol cgPathP1 = 2 := by
    rw [pathYSum_eq, cgPathP1_arrows]; simp [cgRMPSol]; norm_num
  have hec : (cgPathP1.edgeCount : ℝ) = 2 := by
    have : cgPathP1.edgeCount = 2 := by rw [← SimplePath.length_arrows, cgPathP1_arrows]; rfl
    exact_mod_cast this
  linarith

private theorem cg_full_lp_ge_five (ord : PathOrder cgNetwork)
    {sol' : MSPNDSolution cgNetwork}
    (hsol' : IsMSPNDLPFeasible cgNetwork ord cgTraffic sol') :
    5 ≤ mspndObj cgNetwork sol' := by
  classical
  have hsv_ge : 1 ≤ sol'.z cgPath_sv := by
    have h := hsol'.conn .s .v (by simp [cgTraffic])
    rw [cg_allSimplePaths_sv, Finset.sum_singleton] at h
    exact h
  have hvt_ge : 1 ≤ sol'.z cgPath_vt := by
    have h := hsol'.conn .v .t (by simp [cgTraffic])
    rw [cg_allSimplePaths_vt, Finset.sum_singleton] at h
    exact h
  have hy_sv : sol'.y cgE_sv = 1 := by
    have hmem : (⟨.s, .v, cgE_sv⟩ : Arc cgNetwork.graph) ∈ cgPath_sv.arrows := by
      simp [cgPath_sv, SimplePath.arrows_single]
    have hle := (z_le_arcPathFlow hsol' (by simp [cgTraffic]) cgE_sv hmem).trans
      (hsol'.edgeBuying .s .v (by simp [cgTraffic]) cgE_sv)
    linarith [hsol'.y_le_one cgE_sv]
  have hy_vt : sol'.y cgE_vt = 1 := by
    have hmem : (⟨.v, .t, cgE_vt⟩ : Arc cgNetwork.graph) ∈ cgPath_vt.arrows := by
      simp [cgPath_vt, SimplePath.arrows_single]
    have hle := (z_le_arcPathFlow hsol' (by simp [cgTraffic]) cgE_vt hmem).trans
      (hsol'.edgeBuying .v .t (by simp [cgTraffic]) cgE_vt)
    linarith [hsol'.y_le_one cgE_vt]
  have hx_sv : 1 ≤ sol'.x cgE_sv := by linarith [hsol'.connDown cgE_sv]
  have hz_P2 : sol'.z cgPathP2 = 0 := by
    have hlt : ord.lt cgPathP1 cgPathP2 :=
      ord.of_pathLen_lt (by rw [cgPathP1_len, cgPathP2_len]; omega)
    have hshort := hsol'.shortest .s .t (by simp [cgTraffic]) cgPathP1
    have hys : pathYSum sol' cgPathP1 = sol'.y cgE_sv + sol'.y cgE_vt := by
      rw [pathYSum_eq, cgPathP1_arrows]; simp
    have hec : (cgPathP1.edgeCount : ℝ) = 2 := by
      have : cgPathP1.edgeCount = 2 := by rw [← SimplePath.length_arrows, cgPathP1_arrows]; rfl
      exact_mod_cast this
    have hle := (z_le_longerPathFlow hsol' (by simp [cgTraffic]) hlt).trans hshort
    have h0 := hsol'.z_nonneg .s .t (by simp [cgTraffic]) cgPathP2
    linarith
  have hx_vt : 1 + 10 * sol'.z cgPathP1 ≤ sol'.x cgE_vt := by
    have hcap := hsol'.cap cgE_vt
    rw [cg_sum_K_real] at hcap
    have hf_st : sol'.z cgPathP1 ≤ arcPathFlow sol' .s .t cgE_vt :=
      z_le_arcPathFlow hsol' (by simp [cgTraffic]) cgE_vt (by rw [cgPathP1_arrows]; simp)
    have hf_sv : 0 ≤ arcPathFlow sol' .s .v cgE_vt := by
      rw [arcPathFlow_eq_sum]
      refine Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact hsol'.z_nonneg .s .v (by simp [cgTraffic]) p
        · exact le_rfl
    have hf_vt : sol'.z cgPath_vt ≤ arcPathFlow sol' .v .t cgE_vt :=
      z_le_arcPathFlow hsol' (by simp [cgTraffic]) cgE_vt
        (by simp [cgPath_vt, SimplePath.arrows_single])
    have hccap : (cgNetwork.ccap cgE_vt : ℝ) = 1 := by simp [cgNetwork]
    have hTst : (cgTraffic .s .t : ℝ) = 10 := by simp [cgTraffic]
    have hTsv : (cgTraffic .s .v : ℝ) = 1 := by simp [cgTraffic]
    have hTvt : (cgTraffic .v .t : ℝ) = 1 := by simp [cgTraffic]
    rw [hccap, hTst, hTsv, hTvt] at hcap
    linarith
  have hx_R : ∀ i : Fin 5,
      3 * sol'.z (cgPathR i) ≤
        sol'.x (cgE_sr1 i) + sol'.x (cgE_r1r2 i) + sol'.x (cgE_r2t i) := by
    intro i
    have h1 : sol'.z (cgPathR i) ≤ sol'.x (cgE_sr1 i) :=
      (z_le_arcPathFlow hsol' (by simp [cgTraffic]) (cgE_sr1 i)
        (by rw [cgPathR_arrows]; simp)).trans
        ((hsol'.edgeBuying .s .t (by simp [cgTraffic]) (cgE_sr1 i)).trans
          (hsol'.connDown (cgE_sr1 i)))
    have h2 : sol'.z (cgPathR i) ≤ sol'.x (cgE_r1r2 i) :=
      (z_le_arcPathFlow hsol' (by simp [cgTraffic]) (cgE_r1r2 i)
        (by rw [cgPathR_arrows]; simp)).trans
        ((hsol'.edgeBuying .s .t (by simp [cgTraffic]) (cgE_r1r2 i)).trans
          (hsol'.connDown (cgE_r1r2 i)))
    have h3 : sol'.z (cgPathR i) ≤ sol'.x (cgE_r2t i) :=
      (z_le_arcPathFlow hsol' (by simp [cgTraffic]) (cgE_r2t i)
        (by rw [cgPathR_arrows]; simp)).trans
        ((hsol'.edgeBuying .s .t (by simp [cgTraffic]) (cgE_r2t i)).trans
          (hsol'.connDown (cgE_r2t i)))
    linarith
  have hconn_st : 1 ≤ sol'.z cgPathP1 + ∑ i : Fin 5, sol'.z (cgPathR i) := by
    have h := hsol'.conn .s .t (by simp [cgTraffic])
    rw [cg_sum_st, hz_P2] at h
    linarith
  have hsum_R : 3 * ∑ i : Fin 5, sol'.z (cgPathR i) ≤
      ∑ i : Fin 5, (sol'.x (cgE_sr1 i) + sol'.x (cgE_r1r2 i) + sol'.x (cgE_r2t i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hx_R i
  rw [mspndObj_eq_arrowSum, cg_arrowSum_eq]
  have hzP1_nn := hsol'.z_nonneg .s .t (by simp [cgTraffic]) cgPathP1
  have hx_su_nn := hsol'.x_nonneg cgE_su
  have hx_ut_nn := hsol'.x_nonneg cgE_ut
  linarith

/-- **Case-1 counterexample to column-generation pricing termination without `(4d)` separation
(`main.tex:459-462`).**
On the 14-vertex network `cgNetwork` with traffic `cgTraffic`, for **every** tie-breaking
`PathOrder ord`:
1. Standing Assumption 1 holds: `cgTraffic` is SPR-routable in the full network `cgNetwork.mult`.
2. The active RMP path set `cgRMPSet .s .t` contains all five shortest `s`–`t` paths (`R_0`..`R_4`,
   lengths `3..7 < 8 = len(P₁)`), omitting only `P₁ = (s → v → t)`.
3. `(cgRMPSol, cgRMPDual)` is primal-dual optimal for the RMP with equal objective `4`.
4. **Every** path `p` in `cgNetwork` (for every `(s, t) ∈ K`, including the omitted `P₁`) satisfies
   dual constraint `(5)` (`dualPathLHS ≤ 0`), so the pricing routine terminates with no beneficial
   columns.
5. Yet `cgRMPSol` is **not** full-LP feasible (it violates `(4d)` on `P₁`), its integral connection
   vector `cgRMPChi` is **not** SPR-routable, and **every** full-LP feasible solution has objective
   `≥ 5 > 4`. -/
theorem column_generation_pricing_termination_not_optimal (ord : PathOrder cgNetwork) :
    cgNetwork.IsSPRRoutable ord cgNetwork.mult cgTraffic ∧
    (∀ i : Fin 5, cgPathR i ∈ cgRMPSet .s .t) ∧
    (∀ i : Fin 5, cgNetwork.pathLen (cgPathR i) < cgNetwork.pathLen cgPathP1) ∧
    cgPathP1 ∉ cgRMPSet .s .t ∧
    IsRMPPrimalFeasible cgNetwork ord cgTraffic cgRMPSet cgRMPSol ∧
    IsRMPDualFeasible cgNetwork ord cgTraffic cgRMPSet cgRMPDual ∧
    mspndObj cgNetwork cgRMPSol = 4 ∧
    mspndDualObj cgNetwork cgTraffic cgRMPDual = 4 ∧
    (∀ a b : CGVertex, 0 < cgTraffic a b → ∀ p : SimplePath cgNetwork.graph a b,
      dualPathLHS cgNetwork ord cgTraffic cgRMPDual a b p ≤ 0) ∧
    ¬ IsMSPNDLPFeasible cgNetwork ord cgTraffic cgRMPSol ∧
    ¬ cgNetwork.IsSPRRoutable ord cgRMPChi cgTraffic ∧
    (∀ sol' : MSPNDSolution cgNetwork, IsMSPNDLPFeasible cgNetwork ord cgTraffic sol' →
      5 ≤ mspndObj cgNetwork sol') := by
  have hmem_R : ∀ i : Fin 5, cgPathR i ∈ cgRMPSet .s .t := by
    intro i; fin_cases i <;> simp [cgRMPSet]
  have hlen_R : ∀ i : Fin 5, cgNetwork.pathLen (cgPathR i) < cgNetwork.pathLen cgPathP1 := by
    intro i; rw [cgPathR_len, cgPathP1_len]; omega
  have hP1_notmem : cgPathP1 ∉ cgRMPSet .s .t := by
    simp only [cgRMPSet, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(cgPath_ne_R_P1 0).symm, (cgPath_ne_R_P1 1).symm, (cgPath_ne_R_P1 2).symm,
      (cgPath_ne_R_P1 3).symm, (cgPath_ne_R_P1 4).symm, cgPath_ne_P1_P2⟩
  have hobj_p : mspndObj cgNetwork cgRMPSol = 4 := by
    rw [mspndObj_eq_arrowSum, cg_arrowSum_eq]
    simp [cgRMPSol, cgE_sv, cgE_vt, cgE_su, cgE_ut, cgE_sr1, cgE_r1r2, cgE_r2t]
    norm_num
  have hobj_d : mspndDualObj cgNetwork cgTraffic cgRMPDual = 4 := by
    rw [mspndDualObj_eq, cg_sum_K_real]
    have hδ0 : (∑ a : CGVertex, ∑ b : CGVertex, if 0 < cgTraffic a b then
        ∑ p ∈ allSimplePaths cgNetwork.graph a b,
          (p.edgeCount : ℝ) * cgRMPDual.δ p else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
      split_ifs
      · apply Finset.sum_eq_zero; intro p _; simp [cgRMPDual]
      · rfl
    have hu0 : arrowSum (Q := cgNetwork.graph.AdjHom)
        (fun _ _ e ↦ (cgNetwork.mult e : ℝ) * cgRMPDual.u e) Finset.univ Finset.univ = 0 := by
      rw [cg_arrowSum_eq]; simp [cgRMPDual]
    have hv0 : arrowSum cgRMPDual.v Finset.univ Finset.univ = 0 := by
      rw [cg_arrowSum_eq]; simp [cgRMPDual]
    rw [hδ0, hu0, hv0]
    simp [cgRMPDual]; norm_num
  exact ⟨cg_full_isSPRRoutable ord, hmem_R, hlen_R, hP1_notmem,
    cg_rmp_primal_feasible ord, cg_rmp_dual_feasible ord, hobj_p, hobj_d,
    cg_dual_all_paths ord, cg_rmp_not_full_lp ord, cgRMPChi_not_isSPRRoutable ord,
    fun _ h ↦ cg_full_lp_ge_five ord h⟩

end Papers.arxiv_2605_06319
