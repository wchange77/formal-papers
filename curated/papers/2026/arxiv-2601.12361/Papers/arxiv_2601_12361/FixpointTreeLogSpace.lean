module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Space
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
public import Papers.arxiv_2601_12361.FixpointEval
public import Papers.arxiv_2601_12361.FixpointTree
public import Papers.arxiv_2601_12361.HornSAT
public import Papers.arxiv_2601_12361.LogSpaceWriter
public import Papers.arxiv_2601_12361.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Doubled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Log-Space `P`-Completeness of `MC[Fixpoint, Tree]` (Section 3)

This module completes **Theorem `proofs:fppcomplete:complete`** (`main.tex:443-514`) by realizing
the composition `hornToTree ∘ tableauToHorn` as a logarithmic-space read-machine writer
(`IndexedWriterSpec`), proving both logarithmic-space and polynomial-time `P`-completeness of
`MC[Fixpoint, Tree]` for the fixed closed Fixpoint Hyper²LTL_fp formula `phiHorn`.

## Main definitions

* `treeWriterSpec`: `IndexedWriterSpec` emitting `encKripke (hornToTree (tableauToHorn tm C d w))`.

## Main results

* `computableInLogSpace_tableauToTree`: log-space computability of `hornToTree ∘ tableauToHorn`.
* `mcFixpointTree_logSpaceHard`: `LogSpaceHard @P encKripke (MCFixpointTree phiHorn)`.
* `mcFixpointTree_logSpaceComplete`: **Theorem `proofs:fppcomplete:complete`** (`MC[Fixpoint, Tree]`
  is `P`-complete under logarithmic-space reductions).
* `mcFixpointTree_polyTimeComplete`: polynomial-time `P`-completeness corollary.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing MultiTapeTM

section LogSpaceReduction

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : MultiTapeTM k Bool State) (C d : ℕ)

/-- Encoded label list of an input-clause branch (`B` states) for `inputHornClause i b`. -/
private def inputBranchLabelsEnc (posId topId : ℕ) : ℕ → List Bool
  | 0 => []
  | m + 1 =>
      inputBranchLabelsEnc posId topId m ++
        frame (encList encNat (clauseLabelIds posId topId topId m))

private theorem inputBranchLabelsEnc_eq (posId topId B : ℕ) :
    inputBranchLabelsEnc posId topId B =
      encList (encList encNat) ((List.range B).map (clauseLabelIds posId topId topId)) := by
  induction B with
  | zero => rfl
  | succ m ih =>
    simp only [inputBranchLabelsEnc, List.range_succ, List.map_append, List.map_singleton,
      encList_append, encList_cons, encList_nil, List.append_nil, ih]

private theorem length_clauseLabelIds_le (p n1 n2 m : ℕ) :
    (frame (encList encNat (clauseLabelIds p n1 n2 m))).length ≤ 40 := by
  have hlen : ∀ (b : Bool) (a : ℕ), (encList encNat (if b then [a] else [])).length ≤
      2 * (encNat a).length + 1 := by
    intro b a
    cases b <;> simp [encList_cons, encList_nil, length_frame]
  have h0 : (encNat apPos).length = 0 := by decide
  have h1 : (encNat apNeg1).length = 1 := by decide
  have h2 : (encNat apNeg2).length = 2 := by decide
  have h3 : (encNat apClause).length = 2 := by decide
  have hp := hlen (p.testBit m) apPos
  have hn1 := hlen (n1.testBit m) apNeg1
  have hn2 := hlen (n2.testBit m) apNeg2
  simp only [clauseLabelIds_eq, length_frame, encList_append, List.length_append]
  have hc' : (encList encNat (if m = 0 then [apClause] else [])).length ≤
      2 * (encNat apClause).length + 1 := by
    by_cases hm : m = 0 <;> simp [hm, encList_cons, encList_nil, length_frame]
  omega

private theorem length_inputBranchLabelsEnc_le (posId topId m : ℕ) :
    (inputBranchLabelsEnc posId topId m).length ≤ 40 * m := by
  induction m with
  | zero => simp [inputBranchLabelsEnc]
  | succ m ih =>
    simp only [inputBranchLabelsEnc, List.length_append]
    have h := length_clauseLabelIds_le posId topId topId m
    omega

/-- Chunk body of `treeWriterSpec` parameterized by precomputed dimensions `(n, T, N, K, B, M)`. -/
private noncomputable def treeChunkBody (n T N K B M j : ℕ) : List Bool :=
  let p1 := M
  let p2 := p1 + M * B
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + (K + 2) * B
  let p6 := p5 + (K + 2) * B
  let p7 := p6 + 3 * N * B
  if j < p1 then
    doubled (frame (encPair encNat encNat (0, 1 + j * B)))
  else if j < p2 then
    let idx := j - p1
    let b := idx / B
    let m := idx % B
    doubled (frame (encPair encNat encNat
      (1 + b * B + m, 1 + b * B + (if m + 1 < B then m + 1 else B - 1))))
  else if j < p3 then
    [false]
  else if j < p4 then
    frame (encList encNat [])
  else if j < p5 then
    let idx := j - p4
    frame (encList encNat (posLabel K (idx / B + 1) (idx % B)))
  else if j < p6 then
    let idx := j - p5
    frame (encList encNat (negLabel K (idx / B + 1) (idx % B)))
  else if j < p7 then
    let idx := j - p6
    let clIdx := idx / B
    let m := idx % B
    let g := clIdx / 3
    let r := clIdx % 3
    let gc := Tableau.gateCode tm n T g
    let c := (gateHornClauses (n + g) gc.1 gc.2).getD r default
    frame (encList encNat (clauseLabel K c m))
  else
    let m := j - p7
    let out := Tableau.outWire k State n T
    frame (encList encNat (clauseLabel K (outputHornClause out) m))

/-- The `IndexedWriterSpec` emitting `encKripke (hornToTree (tableauToHorn tm C d w))`. -/
noncomputable def treeWriterSpec : IndexedWriterSpec where
  countUnit := []
  countEnd := frame (encNat 0)
  numChunks n :=
    let T := CircuitValue.timeBound C d n
    let N := Tableau.numGates k State T
    let K := 2 * (n + N)
    let B := hornWidth K
    let M := 2 * (K + 2) + (3 * N + 1 + n)
    M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B + B
  chunk n j :=
    let T := CircuitValue.timeBound C d n
    let N := Tableau.numGates k State T
    let K := 2 * (n + N)
    let B := hornWidth K
    let M := 2 * (K + 2) + (3 * N + 1 + n)
    treeChunkBody tm n T N K B M j
  trailer _ := []
  copyBit n i b :=
    let T := CircuitValue.timeBound C d n
    let N := Tableau.numGates k State T
    let K := 2 * (n + N)
    let B := hornWidth K
    let posId := (if b then 2 * i else 2 * i + 1) + 1
    inputBranchLabelsEnc posId (K + 1) B

private theorem encList_eq_flatten_frame_tree {α : Type} (enc : α ↪ List Bool) (l : List α) :
    encList enc l = (l.map fun x ↦ frame (enc x)).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [encList_cons, ih]

private theorem range_split_map_flatten {β : Type} (a b : ℕ) (f : ℕ → List β) :
    ((List.range (a + b)).map f).flatten =
      ((List.range a).map f).flatten ++ ((List.range b).map fun j ↦ f (a + j)).flatten := by
  rw [List.range_add, List.map_append, List.flatten_append, List.map_map]
  rfl

private theorem gateClauses_flatMap_eq (n T K B : ℕ) :
    let N := Tableau.numGates k State T
    let gcs := (List.range N).flatMap fun g ↦
      let gc := Tableau.gateCode tm n T g
      gateHornClauses (n + g) gc.1 gc.2
    (gcs.flatMap fun c ↦ (List.range B).map (clauseLabel K c)) =
      (List.range (3 * N * B)).map fun idx ↦
        let clIdx := idx / B
        let m := idx % B
        let g := clIdx / 3
        let r := clIdx % 3
        let gc := Tableau.gateCode tm n T g
        clauseLabel K ((gateHornClauses (n + g) gc.1 gc.2).getD r default) m := by
  intro N gcs
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · simp [List.flatMap_eq_nil_iff]
  · have hgcs_len : gcs.length = 3 * N := by
      simp only [gcs, List.length_flatMap, length_gateHornClauses, List.map_const',
        List.sum_replicate, List.length_range, smul_eq_mul]
      omega
    have hgcs_get : ∀ clIdx (hcl : clIdx < 3 * N),
        gcs[clIdx]'(by rw [hgcs_len]; exact hcl) =
          let g := clIdx / 3
          let r := clIdx % 3
          let gc := Tableau.gateCode tm n T g
          (gateHornClauses (n + g) gc.1 gc.2).getD r default := by
      intro clIdx hcl
      have hflat : ∀ (M : ℕ) (j : ℕ), j < 3 * M →
          ((List.range M).flatMap fun g ↦
            let gc := Tableau.gateCode tm n T g
            gateHornClauses (n + g) gc.1 gc.2)[j]? =
          some ((gateHornClauses (n + j / 3) (Tableau.gateCode tm n T (j / 3)).1
            (Tableau.gateCode tm n T (j / 3)).2).getD (j % 3) default) := by
        intro M
        induction M with
        | zero => intro j hj; omega
        | succ M ih =>
          intro j hj
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hlenM : ((List.range M).flatMap fun g ↦
              let gc := Tableau.gateCode tm n T g
              gateHornClauses (n + g) gc.1 gc.2).length = 3 * M := by
            simp only [List.length_flatMap, length_gateHornClauses, List.map_const',
              List.sum_replicate, List.length_range, smul_eq_mul]
            omega
          by_cases hjlt : j < 3 * M
          · rw [List.getElem?_append_left (by omega)]
            exact ih j hjlt
          · rw [List.getElem?_append_right (by omega), hlenM]
            have hdiv : j / 3 = M := by omega
            have hmod : j % 3 = j - 3 * M := by omega
            rw [hdiv, hmod]
            have hlt3 : j - 3 * M <
                (gateHornClauses (n + M) (Tableau.gateCode tm n T M).1
                  (Tableau.gateCode tm n T M).2).length := by
              rw [length_gateHornClauses]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt3, Option.getD_some]
      have h1 := hflat N clIdx hcl
      have hcl' : clIdx < gcs.length := by rw [hgcs_len]; exact hcl
      rw [List.getElem?_eq_getElem hcl'] at h1
      exact Option.some.inj h1
    apply List.ext_getElem
    · simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
        List.sum_replicate, smul_eq_mul, hgcs_len]
    · intro idx h1 h2
      simp only [List.length_map, List.length_range] at h2
      have hcl : idx / B < 3 * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
      have hflat2 : ∀ (cs : List HornClause3) (q : ℕ) (hq : q < cs.length * B),
          (cs.flatMap fun c ↦ (List.range B).map (clauseLabel K c))[q]? =
            some (clauseLabel K
              (cs[q / B]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq))) (q % B)) := by
        intro cs
        induction cs with
        | nil => intro q hq; simp at hq
        | cons c cs ih =>
          intro q hq
          simp only [List.flatMap_cons]
          have hlenB : ((List.range B).map (clauseLabel K c)).length = B := by simp
          by_cases hqB : q < B
          · rw [List.getElem?_append_left (by omega)]
            have hdiv0 : q / B = 0 := Nat.div_eq_of_lt hqB
            have hmod0 : q % B = q := Nat.mod_eq_of_lt hqB
            simp [hqB, hdiv0, hmod0]
          · rw [List.getElem?_append_right (by omega), hlenB]
            have hq' : q - B < cs.length * B := by
              simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hq; omega
            rw [ih (q - B) hq']
            have hmodS : (q - B) % B = q % B := (Nat.mod_eq_sub_mod (by omega : B ≤ q)).symm
            have hdivS : q / B = (q - B) / B + 1 := by
              have h1 := Nat.div_add_mod q B
              have h2 := Nat.div_add_mod (q - B) B
              have h3 : B * (q / B) = B * ((q - B) / B + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              exact Nat.eq_of_mul_eq_mul_left hBpos h3
            simp [hdivS, hmodS]
      have hq := hflat2 gcs idx (by rw [hgcs_len]; exact h2)
      rw [List.getElem?_eq_getElem h1] at hq
      have heq := Option.some.inj hq
      simp only [List.getElem_map, List.getElem_range]
      rw [heq, hgcs_get (idx / B) hcl]

private theorem treeChunkBody_ranges (n T N K B M : ℕ) :
    ((List.range (M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B + B)).map
      (treeChunkBody tm n T N K B M)).flatten =
      ((List.range M).map fun b ↦
        doubled (frame (encPair encNat encNat (0, 1 + b * B)))).flatten ++
      ((List.range (M * B)).map fun idx ↦
        doubled (frame (encPair encNat encNat
          (1 + idx / B * B + idx % B,
            1 + idx / B * B + (if idx % B + 1 < B then idx % B + 1 else B - 1))))).flatten ++
      [false] ++
      frame (encList encNat []) ++
      ((List.range ((K + 2) * B)).map fun idx ↦
        frame (encList encNat (posLabel K (idx / B + 1) (idx % B)))).flatten ++
      ((List.range ((K + 2) * B)).map fun idx ↦
        frame (encList encNat (negLabel K (idx / B + 1) (idx % B)))).flatten ++
      ((List.range (3 * N * B)).map fun idx ↦
        let clIdx := idx / B; let m := idx % B; let g := clIdx / 3; let r := clIdx % 3
        let gc := Tableau.gateCode tm n T g
        frame (encList encNat
          (clauseLabel K ((gateHornClauses (n + g) gc.1 gc.2).getD r default) m))).flatten ++
      ((List.range B).map fun m ↦
        frame (encList encNat
          (clauseLabel K (outputHornClause (Tableau.outWire k State n T)) m))).flatten := by
  rw [range_split_map_flatten, range_split_map_flatten, range_split_map_flatten,
    range_split_map_flatten, range_split_map_flatten, range_split_map_flatten,
    range_split_map_flatten]
  have s1 : ((List.range M).map (treeChunkBody tm n T N K B M)).flatten =
      ((List.range M).map fun b ↦
        doubled (frame (encPair encNat encNat (0, 1 + b * B)))).flatten := by
    congr 1; apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [treeChunkBody, hj, ↓reduceIte]
  have s2 : ((List.range (M * B)).map fun j ↦ treeChunkBody tm n T N K B M (M + j)).flatten =
      ((List.range (M * B)).map fun idx ↦
        doubled (frame (encPair encNat encNat
          (1 + idx / B * B + idx % B,
            1 + idx / B * B + (if idx % B + 1 < B then idx % B + 1 else B - 1))))).flatten := by
    congr 1; apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [treeChunkBody]
    have h1 : ¬(M + j < M) := by omega
    have h2 : M + j < M + M * B := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  have s3 : ((List.range 1).map fun j ↦ treeChunkBody tm n T N K B M (M + M * B + j)).flatten =
      [false] := by
    simp only [List.range_one, List.map_singleton, List.flatten_singleton, Nat.add_zero,
      treeChunkBody]
    have h1 : ¬(M + M * B < M) := by omega
    have h3 : M + M * B < M + M * B + 1 := by omega
    simp [h1, h3]
  have s4 : ((List.range 1).map fun j ↦
      treeChunkBody tm n T N K B M (M + M * B + 1 + j)).flatten = frame (encList encNat []) := by
    simp only [List.range_one, List.map_singleton, List.flatten_singleton, Nat.add_zero,
      treeChunkBody]
    have h1 : ¬(M + M * B + 1 < M) := by omega
    have h2 : ¬(M + M * B + 1 < M + M * B) := by omega
    have h4 : M + M * B + 1 < M + M * B + 1 + 1 := by omega
    simp [h1, h2, h4]
  have s5 : ((List.range ((K + 2) * B)).map fun j ↦
      treeChunkBody tm n T N K B M (M + M * B + 1 + 1 + j)).flatten =
      ((List.range ((K + 2) * B)).map fun idx ↦
        frame (encList encNat (posLabel K (idx / B + 1) (idx % B)))).flatten := by
    congr 1; apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [treeChunkBody]
    have h1 : ¬(M + M * B + 1 + 1 + j < M) := by omega
    have h2 : ¬(M + M * B + 1 + 1 + j < M + M * B) := by omega
    have h3 : ¬(M + M * B + 1 + 1 + j < M + M * B + 1) := by omega
    have h4 : ¬(M + M * B + 1 + 1 + j < M + M * B + 1 + 1) := by omega
    have h5 : M + M * B + 1 + 1 + j < M + M * B + 1 + 1 + (K + 2) * B := by omega
    simp only [h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left]
  have s6 : ((List.range ((K + 2) * B)).map fun j ↦
      treeChunkBody tm n T N K B M (M + M * B + 1 + 1 + (K + 2) * B + j)).flatten =
      ((List.range ((K + 2) * B)).map fun idx ↦
        frame (encList encNat (negLabel K (idx / B + 1) (idx % B)))).flatten := by
    congr 1; apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [treeChunkBody]
    have h1 : ¬(M + M * B + 1 + 1 + (K + 2) * B + j < M) := by omega
    have h2 : ¬(M + M * B + 1 + 1 + (K + 2) * B + j < M + M * B) := by omega
    have h3 : ¬(M + M * B + 1 + 1 + (K + 2) * B + j < M + M * B + 1) := by omega
    have h4 : ¬(M + M * B + 1 + 1 + (K + 2) * B + j < M + M * B + 1 + 1) := by omega
    have h5 : ¬(M + M * B + 1 + 1 + (K + 2) * B + j < M + M * B + 1 + 1 + (K + 2) * B) := by omega
    have h6 : M + M * B + 1 + 1 + (K + 2) * B + j <
        M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Nat.add_sub_cancel_left]
  have s7 : ((List.range (3 * N * B)).map fun j ↦
      treeChunkBody tm n T N K B M
        (M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + j)).flatten =
      ((List.range (3 * N * B)).map fun idx ↦
        let clIdx := idx / B; let m := idx % B; let g := clIdx / 3; let r := clIdx % 3
        let gc := Tableau.gateCode tm n T g
        frame (encList encNat
          (clauseLabel K ((gateHornClauses (n + g) gc.1 gc.2).getD r default) m))).flatten := by
    congr 1; apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [treeChunkBody]
    set base := M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B
    have h1 : ¬(base + j < M) := by omega
    have h2 : ¬(base + j < M + M * B) := by omega
    have h3 : ¬(base + j < M + M * B + 1) := by omega
    have h4 : ¬(base + j < M + M * B + 1 + 1) := by omega
    have h5 : ¬(base + j < M + M * B + 1 + 1 + (K + 2) * B) := by omega
    have h6 : ¬(base + j < base) := by omega
    have h7 : base + j < base + 3 * N * B := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Nat.add_sub_cancel_left]
  have s8 : ((List.range B).map fun j ↦
      treeChunkBody tm n T N K B M
        (M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B + j)).flatten =
      ((List.range B).map fun m ↦
        frame (encList encNat
          (clauseLabel K (outputHornClause (Tableau.outWire k State n T)) m))).flatten := by
    congr 1; apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [treeChunkBody]
    set base := M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B
    have h1 : ¬(base + j < M) := by omega
    have h2 : ¬(base + j < M + M * B) := by omega
    have h3 : ¬(base + j < M + M * B + 1) := by omega
    have h4 : ¬(base + j < M + M * B + 1 + 1) := by omega
    have h5 : ¬(base + j < M + M * B + 1 + 1 + (K + 2) * B) := by omega
    have h6 : ¬(base + j < M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B) := by omega
    have h7 : ¬(base + j < base) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

private theorem treeWriterSpec_output (w : List Bool) :
    encKripke (hornToTree (tableauToHorn tm C d w)) = (treeWriterSpec tm C d).output w := by
  set n := w.length
  set T := CircuitValue.timeBound C d n
  set N := Tableau.numGates k State T
  set K := 2 * (n + N)
  set B := hornWidth K
  set M := 2 * (K + 2) + (3 * N + 1 + n)
  have hcl_len : (tableauToHorn tm C d w).clauses.length = 3 * N + 1 + n :=
    tableauToHorn_numClauses tm C d w
  have hnumV : (tableauToHorn tm C d w).numVars = K := rfl
  have hedge_min : ∀ m < B, min (m + 1) (B - 1) = if m + 1 < B then m + 1 else B - 1 := by
    intro m hm; split_ifs <;> omega
  simp only [encKripke_apply, encPair_apply, hornToTree_init, hornToTree_edges, hornToTree_labels,
    hnumV, hcl_len]
  conv_lhs =>
    arg 2
    arg 1
    rw [frame_eq_doubled, encList_append, doubled_append, encList_eq_flatten_frame_tree,
      encList_eq_flatten_frame_tree, doubled_flatten, doubled_flatten]
    simp only [List.map_map, Function.comp_def]
  simp only [encList_cons, encList_append]
  have hcl_split : (tableauToHorn tm C d w).clauses =
      ((List.range N).flatMap fun g ↦
        let gc := Tableau.gateCode tm n T g
        gateHornClauses (n + g) gc.1 gc.2) ++
      [outputHornClause (Tableau.outWire k State n T)] ++
      ((List.range n).map fun i ↦ inputHornClause i (w.getD i false)) := rfl
  rw [hcl_split]
  simp only [List.flatMap_append, List.flatMap_singleton, encList_append]
  rw [gateClauses_flatMap_eq tm n T K B]
  have hpos_enc : encList (encList encNat)
      ((List.range ((K + 2) * B)).map fun idx ↦ posLabel K (idx / B + 1) (idx % B)) =
      ((List.range ((K + 2) * B)).map fun idx ↦
        frame (encList encNat (posLabel K (idx / B + 1) (idx % B)))).flatten := by
    rw [encList_eq_flatten_frame_tree, List.map_map]; rfl
  have hneg_enc : encList (encList encNat)
      ((List.range ((K + 2) * B)).map fun idx ↦ negLabel K (idx / B + 1) (idx % B)) =
      ((List.range ((K + 2) * B)).map fun idx ↦
        frame (encList encNat (negLabel K (idx / B + 1) (idx % B)))).flatten := by
    rw [encList_eq_flatten_frame_tree, List.map_map]; rfl
  have hgate_enc : encList (encList encNat)
      ((List.range (3 * N * B)).map fun idx ↦
        let clIdx := idx / B; let m := idx % B; let g := clIdx / 3; let r := clIdx % 3
        let gc := Tableau.gateCode tm n T g
        clauseLabel K ((gateHornClauses (n + g) gc.1 gc.2).getD r default) m) =
      ((List.range (3 * N * B)).map fun idx ↦
        let clIdx := idx / B; let m := idx % B; let g := clIdx / 3; let r := clIdx % 3
        let gc := Tableau.gateCode tm n T g
        frame (encList encNat
          (clauseLabel K ((gateHornClauses (n + g) gc.1 gc.2).getD r default) m))).flatten := by
    rw [encList_eq_flatten_frame_tree, List.map_map]; rfl
  have hout_enc : encList (encList encNat)
      ((List.range B).map (clauseLabel K (outputHornClause (Tableau.outWire k State n T)))) =
      ((List.range B).map fun m ↦
        frame (encList encNat
          (clauseLabel K (outputHornClause (Tableau.outWire k State n T)) m))).flatten := by
    rw [encList_eq_flatten_frame_tree, List.map_map]; rfl
  have hinp_enc : encList (encList encNat)
      (((List.range n).map fun i ↦ inputHornClause i (w.getD i false)).flatMap
        fun c ↦ (List.range B).map (clauseLabel K c)) =
      ((List.range n).map fun i ↦
        inputBranchLabelsEnc
          ((if w.getD i false then 2 * i else 2 * i + 1) + 1) (K + 1) B).flatten := by
    have hfl : ∀ (l : List ℕ) (f : ℕ → List (List ℕ)),
        encList (encList encNat) (l.flatMap f) =
          (l.map fun i ↦ encList (encList encNat) (f i)).flatten := by
      intro l f
      induction l with
      | nil => rfl
      | cons x xs ih => simp [encList_append, ih]
    rw [List.flatMap_map, hfl]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    rw [inputBranchLabelsEnc_eq]
    apply congrArg (encList (encList encNat))
    apply List.map_congr_left
    intro m _
    cases w.getD i false <;>
      simp [clauseLabel_eq, inputHornClause_eq, litId_var, litId_top]
  rw [hpos_enc, hneg_enc, hgate_enc, hout_enc, hinp_enc]
  have hBpos : 0 < B := lt_of_lt_of_le (by omega) (hornWidth_ge_two K)
  have hbranch_eq :
      ((List.range (M * B)).map fun idx ↦
        doubled (frame (encPair encNat encNat
          (1 + idx / B * B + idx % B,
            1 + idx / B * B + min (idx % B + 1) (B - 1))))).flatten =
      ((List.range (M * B)).map fun idx ↦
        doubled (frame (encPair encNat encNat
          (1 + idx / B * B + idx % B,
            1 + idx / B * B + (if idx % B + 1 < B then idx % B + 1 else B - 1))))).flatten := by
    congr 1
    apply List.map_congr_left
    intro idx _
    rw [hedge_min (idx % B) (Nat.mod_lt _ hBpos)]
  rw [hbranch_eq]
  have hout_spec : (treeWriterSpec tm C d).output w =
      frame (encNat 0) ++
      ((List.range (M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B + B)).map
        (treeChunkBody tm n T N K B M)).flatten ++
      ((List.range n).map fun i ↦
        inputBranchLabelsEnc
          ((if w.getD i false then 2 * i else 2 * i + 1) + 1) (K + 1) B).flatten := by
    simp only [IndexedWriterSpec.output_eq]
    change (List.replicate n ([] : List Bool)).flatten ++ frame (encNat 0) ++
      ((List.range (M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B + B)).map
        (treeChunkBody tm n T N K B M)).flatten ++ [] ++
      ((List.range n).map fun i ↦
        inputBranchLabelsEnc
          ((if w.getD i false then 2 * i else 2 * i + 1) + 1) (K + 1) B).flatten = _
    simp only [List.flatten_replicate_nil, List.nil_append, List.append_nil]
  rw [hout_spec, treeChunkBody_ranges]
  simp only [List.append_assoc]
  rfl

section TreeSpaceProof

open ComputableInSpace IndexedWriterSpec

private theorem budget_testBit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a m : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hm : ComputableInSpace m encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (a x).testBit (m x)) encIn encBool Bs :=
  budget_comp_lin (g := fun q : ℕ × ℕ ↦ q.1.testBit q.2) natTestBit (linear_mul 32)
    (budget_prod ha hm)

private theorem frame_encList_clauseLabelIds_inSpace {α : Type} {encIn : α ↪ List Bool}
    {Bs : α → ℕ} {p n1 n2 m : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) (hn1 : ComputableInSpace n1 encIn encNat Bs)
    (hn2 : ComputableInSpace n2 encIn encNat Bs) (hm : ComputableInSpace m encIn encNat Bs) :
    ComputableInSpace (fun x ↦ frame (encList encNat (clauseLabelIds (p x) (n1 x) (n2 x) (m x))))
      encIn encBits Bs := by
  have b1 := budget_ite (budget_testBit hp hm)
    (budget_const (encB := encBits) (frame (encNat apPos))) (budget_const (encB := encBits) [])
  have b2 := budget_ite (budget_testBit hn1 hm)
    (budget_const (encB := encBits) (frame (encNat apNeg1))) (budget_const (encB := encBits) [])
  have b3 := budget_ite (budget_testBit hn2 hm)
    (budget_const (encB := encBits) (frame (encNat apNeg2))) (budget_const (encB := encBits) [])
  have b4 := budget_ite (budget_natIsZero hm)
    (budget_const (encB := encBits) (frame (encNat apClause))) (budget_const (encB := encBits) [])
  have hall := budget_bitsAppend (budget_bitsAppend (budget_bitsAppend b1 b2) b3) b4
  refine (budget_comp_linear (ComputableInSpace.frame encBits) hall).of_enc_eq fun x ↦ ?_
  simp only [encBits_apply, clauseLabelIds_eq, encList_append]
  congr 1
  have h1 : ∀ (c : Bool) (a : ℕ), encList encNat (if c then [a] else []) =
      if c then frame (encNat a) else [] := by
    intro c a; cases c <;> simp [encList_cons, encList_nil]
  rw [h1, h1, h1]
  have h4 : encList encNat (if m x = 0 then [apClause] else []) =
      if decide (m x = 0) then frame (encNat apClause) else [] := by
    by_cases h0 : m x = 0 <;> simp [h0, encList_cons, encList_nil]
  rw [h4]

private theorem gateClauseLabel_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {K w r m : α → ℕ} {gc : α → Op × List ℕ}
    (hK : ComputableInSpace K encIn encNat Bs) (hw : ComputableInSpace w encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs) (hm : ComputableInSpace m encIn encNat Bs)
    (hgc : ComputableInSpace gc encIn encGate Bs) :
    ComputableInSpace
      (fun x ↦ frame (encList encNat
        (clauseLabel (K x) ((gateHornClauses (w x) (gc x).1 (gc x).2).getD (r x) default) (m x))))
      encIn encBits Bs := by
  have hop : ComputableInSpace (fun x ↦ (gc x).1) encIn encOp Bs := fst' hgc
  have hargs : ComputableInSpace (fun x ↦ (gc x).2) encIn (encList encNat) Bs := snd' hgc
  have ha : ComputableInSpace (fun x ↦ (gc x).2.getD 0 0) encIn encNat Bs :=
    (budget_headD 0 hargs).of_enc_eq fun x ↦ by cases (gc x).2 <;> rfl
  have hb : ComputableInSpace (fun x ↦ (gc x).2.getD 1 0) encIn encNat Bs :=
    (budget_headD 0 (budget_tail hargs)).of_enc_eq fun x ↦ by
      cases (gc x).2 with
      | nil => rfl
      | cons _ xs => cases xs <;> rfl
  have c1 : ComputableInSpace (fun _ : α ↦ (1 : ℕ)) encIn encNat Bs := budget_const 1
  have c2 : ComputableInSpace (fun _ : α ↦ (2 : ℕ)) encIn encNat Bs := budget_const 2
  have htop := budget_natAdd hK c1
  have hwT := budget_natAdd (budget_natMul c2 hw) c1
  have hwF := budget_natAdd hwT c1
  have haT := budget_natAdd (budget_natMul c2 ha) c1
  have haF := budget_natAdd haT c1
  have hbT := budget_natAdd (budget_natMul c2 hb) c1
  have hbF := budget_natAdd hbT c1
  have hfls := frame_encList_clauseLabelIds_inSpace hwF htop htop hm
  have htru := frame_encList_clauseLabelIds_inSpace hwT htop htop hm
  have r0 := budget_natIsZero hr
  have r1 := budget_natEq hr c1
  have hnot := budget_ite r0
    (frame_encList_clauseLabelIds_inSpace hwF haT htop hm)
    (frame_encList_clauseLabelIds_inSpace hwT haF htop hm)
  have hand := budget_ite r0
    (frame_encList_clauseLabelIds_inSpace hwT haT hbT hm)
    (budget_ite r1
      (frame_encList_clauseLabelIds_inSpace hwF haF htop hm)
      (frame_encList_clauseLabelIds_inSpace hwF hbF htop hm))
  have hor := budget_ite r0
    (frame_encList_clauseLabelIds_inSpace hwT haT htop hm)
    (budget_ite r1
      (frame_encList_clauseLabelIds_inSpace hwT hbT htop hm)
      (frame_encList_clauseLabelIds_inSpace hwF haF hbF hm))
  have isFls := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .const false)) hop
  have isTru := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .const true)) hop
  have isNot := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .not)) hop
  have isAnd := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .and)) hop
  have hlt3 := budget_natLt hr (budget_const 3)
  have hdef := frame_encList_clauseLabelIds_inSpace c1 c1 c1 hm
  refine (budget_ite hlt3
    (budget_ite isFls hfls
      (budget_ite isTru htru
        (budget_ite isNot hnot
          (budget_ite isAnd hand hor)))) hdef).of_enc_eq fun x ↦ ?_
  simp only [encBits_apply]
  by_cases hr3 : r x < 3
  · have hcases : r x = 0 ∨ r x = 1 ∨ r x = 2 := by omega
    cases ho : (gc x).1 with
    | const b =>
      cases b <;> rcases hcases with hr | hr | hr <;>
        simp [hr, gateHornClauses_const_false, gateHornClauses_const_true, clauseLabel_eq,
          litId_var, litId_top]
    | not =>
      rcases hcases with hr | hr | hr <;>
        simp [hr, gateHornClauses_not, clauseLabel_eq, litId_var, litId_top]
    | and =>
      rcases hcases with hr | hr | hr <;>
        simp [hr, gateHornClauses_and, clauseLabel_eq, litId_var, litId_top]
    | or =>
      rcases hcases with hr | hr | hr <;>
        simp [hr, gateHornClauses_or, clauseLabel_eq, litId_var, litId_top]
  · have hge : (gateHornClauses (w x) (gc x).1 (gc x).2).length ≤ r x := by
      rw [length_gateHornClauses]; omega
    simp only [hr3, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
      Option.getD_none, clauseLabel_eq]
    rfl

private theorem frame_encPosLabel_eq (K id m : ℕ) :
    frame (encList encNat (posLabel K id m)) =
      frame (encBits ((if id.testBit m = true then frame (encNat apPos) else []) ++
        if decide (m = 0) = true then
          if decide (id = K + 1) = true then frame (encNat apInit) else []
        else [])) := by
  apply congrArg frame
  simp only [encBits_apply, posLabel_eq, encList_append]
  cases h1 : id.testBit m <;> by_cases h2 : m = 0 <;> by_cases h3 : id = K + 1 <;>
    simp [h2, h3, encList_cons, encList_nil]

private theorem frame_encNegLabel_eq (K id m : ℕ) :
    frame (encList encNat (negLabel K id m)) =
      frame (encBits ((if id.testBit m = true then frame (encNat apNeg1) else []) ++
        if decide (m = 0) = true then
          if decide (id = K + 2) = true then frame (encNat apInit) else []
        else [])) := by
  apply congrArg frame
  simp only [encBits_apply, negLabel_eq, encList_append]
  cases h1 : id.testBit m <;> by_cases h2 : m = 0 <;> by_cases h3 : id = K + 2 <;>
    simp [h2, h3, encList_cons, encList_nil]

private abbrev BranchIterState := (ℕ × ℕ) × (ℕ × List Bool)

private abbrev encBranchIterState : BranchIterState ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat encBits)

private def branchIterStep (s : BranchIterState) : BranchIterState :=
  ((s.1.1, s.1.2), (s.2.1 + 1,
    s.2.2 ++ frame (encList encNat (clauseLabelIds s.1.1 s.1.2 s.1.2 s.2.1))))

private theorem iterate_branchIterStep (posId topId m : ℕ) :
    branchIterStep^[m] ((posId, topId), (0, [])) =
      ((posId, topId), (m, inputBranchLabelsEnc posId topId m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private theorem branchIterStep_inSpace :
    ComputableInSpace branchIterStep encBranchIterState encBranchIterState
      (fun s ↦ (encBranchIterState s).length) := by
  have hid := budget_id (BigOLe.refl fun s : BranchIterState ↦ (encBranchIterState s).length)
  have h1 := fst' hid
  have h2 := snd' hid
  have hp := fst' h1
  have ht := snd' h1
  have hm := fst' h2
  have hacc := snd' h2
  have hlbl := frame_encList_clauseLabelIds_inSpace hp ht ht hm
  exact budget_prod (budget_prod hp ht)
    (budget_prod (budget_natSucc hm) (budget_bitsAppend hacc hlbl))

/-- Log-space computability of `hornToTree ∘ tableauToHorn` on framed inputs. -/
theorem computableInLogSpace_tableauToTree :
    ComputableInLogSpace (fun w ↦ hornToTree (tableauToHorn tm C d w))
      (encFramed encBits) encKripke := by
  have hin : (fun p ↦ (IndexedWriterSpec.encStepIn p).length) ≼
      fun p ↦ IndexedWriterSpec.budget p.1 :=
    .of_le_linear 2 0 fun p ↦ by
      simp only [length_encPair, encBool_apply, IndexedWriterSpec.budget_eq]
      enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff]
  have hs := (ComputableInSpace.fst encNat3 encBool).weaken hin
  have hb := (ComputableInSpace.snd encNat3 encBool).weaken hin
  have hn := fst' (snd' hs)
  have hj := snd' (snd' hs)
  have hT := CircuitValue.timeBound_inSpace C d hn
  have hN := CircuitValue.numGates_inSpace (k := k) (State := State) hT
  have c0 : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ (0 : ℕ))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 := budget_const 0
  have c1 : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ (1 : ℕ))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 := budget_const 1
  have c2 : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ (2 : ℕ))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 := budget_const 2
  have c3 : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ (3 : ℕ))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 := budget_const 3
  have hK := budget_natMul c2 (budget_natAdd hn hN)
  have hK2 := budget_natAdd hK c2
  have hB : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦
        hornWidth (2 * (p.1.2.1 + Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1))))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 :=
    (budget_comp_linear natSize hK2).of_enc_eq fun _ ↦ rfl
  have h3N := budget_natMul c3 hN
  have hM := budget_natAdd (budget_natMul c2 hK2) (budget_natAdd (budget_natAdd h3N c1) hn)
  have hMB := budget_natMul hM hB
  have hK2B := budget_natMul hK2 hB
  have h3NB := budget_natMul h3N hB
  have hp1 := hM
  have hp2 := budget_natAdd hp1 hMB
  have hp3 := budget_natAdd hp2 c1
  have hp4 := budget_natAdd hp3 c1
  have hp5 := budget_natAdd hp4 hK2B
  have hp6 := budget_natAdd hp5 hK2B
  have hp7 := budget_natAdd hp6 h3NB
  have hNumChunks : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (treeWriterSpec tm C d).numChunks p.1.2.1)
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 :=
    budget_natAdd hp7 hB
  have hChunk : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (treeWriterSpec tm C d).chunk p.1.2.1 p.1.2.2)
      IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
    have mkEdge : ∀ {f g : (ℕ × ℕ × ℕ) × Bool → ℕ},
        ComputableInSpace f IndexedWriterSpec.encStepIn encNat
          (fun p ↦ IndexedWriterSpec.budget p.1) →
        ComputableInSpace g IndexedWriterSpec.encStepIn encNat
          (fun p ↦ IndexedWriterSpec.budget p.1) →
        ComputableInSpace (fun p ↦ doubled (frame (encPair encNat encNat (f p, g p))))
          IndexedWriterSpec.encStepIn encBits (fun p ↦ IndexedWriterSpec.budget p.1) := fun u v ↦
      budget_comp_linear doubled_inSpace
        (budget_comp_linear (ComputableInSpace.frame encBits)
          ((budget_prod u v).of_enc_eq fun _ ↦ rfl))
    have hc1 := mkEdge c0 (budget_natAdd c1 (budget_natMul hj hB))
    have hidx2 := budget_natSub hj hp1
    have hb2 := budget_natDiv hidx2 hB
    have hm2 := budget_natMod hidx2 hB
    have hbase2 := budget_natAdd c1 (budget_natMul hb2 hB)
    have hnext2 := budget_ite (budget_natLt (budget_natAdd hm2 c1) hB)
      (budget_natAdd hm2 c1) (budget_natSub hB c1)
    have hc2 := mkEdge (budget_natAdd hbase2 hm2) (budget_natAdd hbase2 hnext2)
    have hc3 : ComputableInSpace
        (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ ([false] : List Bool))
        IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 :=
      budget_const (encB := encBits) [false]
    have hc4 : ComputableInSpace
        (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ frame (encList encNat []))
        IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 :=
      budget_const (encB := encBits) (frame (encList encNat []))
    have hidx5 := budget_natSub hj hp4
    have hid5 := budget_natAdd (budget_natDiv hidx5 hB) c1
    have hm5 := budget_natMod hidx5 hB
    have hc5 : ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool ↦
          let K := 2 * (p.1.2.1 + Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1))
          let B := hornWidth K
          let M := 2 * (K + 2) +
            (3 * Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1) + 1 + p.1.2.1)
          let idx := p.1.2.2 - (M + M * B + 1 + 1)
          frame (encList encNat (posLabel K (idx / B + 1) (idx % B))))
        IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
      have bp := budget_ite (budget_testBit hid5 hm5)
        (budget_const (encB := encBits) (frame (encNat apPos))) (budget_const (encB := encBits) [])
      have bi := budget_ite (budget_natIsZero hm5)
        (budget_ite (budget_natEq hid5 (budget_natAdd hK c1))
          (budget_const (encB := encBits) (frame (encNat apInit)))
          (budget_const (encB := encBits) []))
        (budget_const (encB := encBits) [])
      exact (budget_comp_linear (ComputableInSpace.frame encBits)
        (budget_bitsAppend bp bi)).of_enc_eq fun p ↦ frame_encPosLabel_eq _ _ _
    have hidx6 := budget_natSub hj hp5
    have hid6 := budget_natAdd (budget_natDiv hidx6 hB) c1
    have hm6 := budget_natMod hidx6 hB
    have hc6 : ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool ↦
          let K := 2 * (p.1.2.1 + Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1))
          let B := hornWidth K
          let M := 2 * (K + 2) +
            (3 * Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1) + 1 + p.1.2.1)
          let idx := p.1.2.2 - (M + M * B + 1 + 1 + (K + 2) * B)
          frame (encList encNat (negLabel K (idx / B + 1) (idx % B))))
        IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
      have bn := budget_ite (budget_testBit hid6 hm6)
        (budget_const (encB := encBits) (frame (encNat apNeg1)))
        (budget_const (encB := encBits) [])
      have bi := budget_ite (budget_natIsZero hm6)
        (budget_ite (budget_natEq hid6 hK2)
          (budget_const (encB := encBits) (frame (encNat apInit)))
          (budget_const (encB := encBits) []))
        (budget_const (encB := encBits) [])
      exact (budget_comp_linear (ComputableInSpace.frame encBits)
        (budget_bitsAppend bn bi)).of_enc_eq fun p ↦ frame_encNegLabel_eq _ _ _
    have hidx7 := budget_natSub hj hp6
    have hcl7 := budget_natDiv hidx7 hB
    have hm7 := budget_natMod hidx7 hB
    have hg7 := budget_natDiv hcl7 c3
    have hr7 := budget_natMod hcl7 c3
    have hgc7 := Tableau.gateCode_inSpace tm hn hT hg7
    have hc7 := gateClauseLabel_inSpace hK (budget_natAdd hn hg7) hr7 hm7 hgc7
    have hm8 := budget_natSub hj hp7
    have hout := Tableau.outWire_inSpace (k := k) (State := State) hT hn
    have houtF := budget_natAdd (budget_natAdd (budget_natMul c2 hout) c1) c1
    have hc8 : ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool ↦
          let K := 2 * (p.1.2.1 + Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1))
          let B := hornWidth K
          let N := Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1)
          let M := 2 * (K + 2) + (3 * N + 1 + p.1.2.1)
          let m := p.1.2.2 - (M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B)
          frame (encList encNat
            (clauseLabel K (outputHornClause (Tableau.outWire k State p.1.2.1
              (CircuitValue.timeBound C d p.1.2.1))) m)))
        IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
      refine (frame_encList_clauseLabelIds_inSpace hK2 houtF (budget_natAdd hK c1) hm8).of_enc_eq
        fun p ↦ ?_
      simp [clauseLabel_eq, outputHornClause_eq, litId_var, litId_top, litId_bot]
    refine (budget_ite (budget_natLt hj hp1) hc1
      (budget_ite (budget_natLt hj hp2) hc2
        (budget_ite (budget_natLt hj hp3) hc3
          (budget_ite (budget_natLt hj hp4) hc4
            (budget_ite (budget_natLt hj hp5) hc5
              (budget_ite (budget_natLt hj hp6) hc6
                (budget_ite (budget_natLt hj hp7) hc7 hc8))))))).of_enc_eq fun p ↦ ?_
    simp [treeWriterSpec, treeChunkBody]
  have hTrailer : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (treeWriterSpec tm C d).trailer p.1.2.1)
      IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 :=
    budget_const (encB := encBits) []
  have hCopy : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (treeWriterSpec tm C d).copyBit p.1.2.1 p.1.2.2 p.2)
      IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
    have hposId := budget_natAdd
      (budget_ite hb (budget_natMul c2 hj) (budget_natAdd (budget_natMul c2 hj) c1)) c1
    have htopId := budget_natAdd hK c1
    have hinit : ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool ↦
          (((if p.2 then 2 * p.1.2.2 else 2 * p.1.2.2 + 1) + 1,
            2 * (p.1.2.1 + Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1)) + 1),
            (0, ([] : List Bool))))
        IndexedWriterSpec.encStepIn encBranchIterState fun p ↦ IndexedWriterSpec.budget p.1 :=
      budget_prod (budget_prod hposId htopId) (budget_prod c0 (budget_const (encB := encBits) []))
    let Bbound : (ℕ × ℕ × ℕ) × Bool → ℕ := fun p ↦
      4 * (encNat ((if p.2 then 2 * p.1.2.2 else 2 * p.1.2.2 + 1) + 1)).length +
      2 * (encNat (2 * (p.1.2.1 + Tableau.numGates k State
        (CircuitValue.timeBound C d p.1.2.1)) + 1)).length +
      44 * (encNat (2 * (p.1.2.1 + Tableau.numGates k State
        (CircuitValue.timeBound C d p.1.2.1)) + 2)).length + 12
    have hBbound_le : Bbound ≼ fun p ↦ IndexedWriterSpec.budget p.1 := by
      have h1 := hposId.length_le
      have h2 := htopId.length_le
      have h3 := hK2.length_le
      exact (((h1.const_mul 4).add (h2.const_mul 2)).add (h3.const_mul 44)).add
        (.of_le_linear 0 12 fun _ ↦ by simp [IndexedWriterSpec.budget_eq])
    have hstate : ∀ p, ∀ m ≤ hornWidth (2 * (p.1.2.1 +
        Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1))),
        (encBranchIterState (branchIterStep^[m]
          (((if p.2 then 2 * p.1.2.2 else 2 * p.1.2.2 + 1) + 1,
            2 * (p.1.2.1 + Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1)) + 1),
            (0, [])))).length ≤ Bbound p := by
      intro p m hm
      rw [iterate_branchIterStep]
      have hacc := length_inputBranchLabelsEnc_le
        ((if p.2 then 2 * p.1.2.2 else 2 * p.1.2.2 + 1) + 1)
        (2 * (p.1.2.1 + Tableau.numGates k State (CircuitValue.timeBound C d p.1.2.1)) + 1) m
      have hm_enc : (encNat m).length ≤ m := length_encNat_le_self m
      have hB_eq : hornWidth (2 * (p.1.2.1 + Tableau.numGates k State
          (CircuitValue.timeBound C d p.1.2.1))) =
          (encNat (2 * (p.1.2.1 + Tableau.numGates k State
            (CircuitValue.timeBound C d p.1.2.1)) + 2)).length := by
        simp only [hornWidth_eq, encNat_apply, Nat.size_eq_bits_len]
      simp only [encBranchIterState, length_encPair, encBits_apply, Bbound]
      omega
    have hiter := budget_iterate hB hinit branchIterStep_inSpace hstate hBbound_le
    exact (snd' (snd' hiter)).of_enc_eq fun p ↦ by
      rw [iterate_branchIterStep]
      rfl
  have hpoly : PolynomiallyBounded (treeWriterSpec tm C d).numChunks := by
    have hNpoly := CircuitValue.polynomiallyBounded_numGates_timeBound (k := k) (State := State) C d
    have hB_le : ∀ n,
        hornWidth (2 * (n + Tableau.numGates k State (CircuitValue.timeBound C d n))) ≤
          2 * (n + Tableau.numGates k State (CircuitValue.timeBound C d n)) + 2 := fun n ↦ by
      simp only [hornWidth_eq]
      rw [← Nat.size_eq_bits_len]
      simpa only [encNat_apply] using length_encNat_le_self
        (2 * (n + Tableau.numGates k State (CircuitValue.timeBound C d n)) + 2)
    obtain ⟨CN, dN, hNle⟩ := polynomiallyBounded_iff_le.mp hNpoly
    refine polynomiallyBounded_iff_le.mpr ⟨100 * (CN + 4) ^ 2, 2 * dN + 2, fun n ↦ ?_⟩
    set N := Tableau.numGates k State (CircuitValue.timeBound C d n)
    set K := 2 * (n + N)
    set B := hornWidth K
    set M := 2 * (K + 2) + (3 * N + 1 + n)
    have hB1 : B ≤ K + 2 := hB_le n
    have hN1 : N ≤ CN * (n + 1) ^ dN := hNle n
    have hn1 : n ≤ (n + 1) ^ (dN + 1) := by
      have : n ≤ n + 1 := by omega
      exact this.trans (Nat.le_self_pow (by omega) _)
    have hN2 : N ≤ CN * (n + 1) ^ (dN + 1) :=
      hN1.trans (Nat.mul_le_mul_left CN (Nat.pow_le_pow_right (by omega) (by omega)))
    have hK_le : K + 2 ≤ (2 * CN + 4) * (n + 1) ^ (dN + 1) := by
      have h1 : 1 ≤ (n + 1) ^ (dN + 1) := Nat.one_le_pow _ _ (by omega)
      dsimp only [K]
      nlinarith
    have hM_le : M ≤ (7 * CN + 10) * (n + 1) ^ (dN + 1) := by
      have h1 : 1 ≤ (n + 1) ^ (dN + 1) := Nat.one_le_pow _ _ (by omega)
      dsimp only [M]
      nlinarith
    have hpow : (n + 1) ^ (dN + 1) * (n + 1) ^ (dN + 1) = (n + 1) ^ (2 * dN + 2) := by
      rw [← pow_add]; congr 1; omega
    have h1 : 1 ≤ (n + 1) ^ (dN + 1) := Nat.one_le_pow _ _ (by omega)
    change M + M * B + 1 + 1 + (K + 2) * B + (K + 2) * B + 3 * N * B + B ≤
      100 * (CN + 4) ^ 2 * (n + 1) ^ (2 * dN + 2)
    have hMB : M * B ≤ (7 * CN + 10) * (2 * CN + 4) * (n + 1) ^ (2 * dN + 2) := by
      calc M * B ≤ ((7 * CN + 10) * (n + 1) ^ (dN + 1)) * ((2 * CN + 4) * (n + 1) ^ (dN + 1)) :=
            Nat.mul_le_mul hM_le (hB1.trans hK_le)
        _ = (7 * CN + 10) * (2 * CN + 4) * ((n + 1) ^ (dN + 1) * (n + 1) ^ (dN + 1)) := by ring
        _ = _ := by rw [hpow]
    have hKB : (K + 2) * B ≤ (2 * CN + 4) * (2 * CN + 4) * (n + 1) ^ (2 * dN + 2) := by
      calc (K + 2) * B
          ≤ ((2 * CN + 4) * (n + 1) ^ (dN + 1)) * ((2 * CN + 4) * (n + 1) ^ (dN + 1)) :=
            Nat.mul_le_mul hK_le (hB1.trans hK_le)
        _ = (2 * CN + 4) * (2 * CN + 4) * ((n + 1) ^ (dN + 1) * (n + 1) ^ (dN + 1)) := by ring
        _ = _ := by rw [hpow]
    have hNB : N * B ≤ CN * (2 * CN + 4) * (n + 1) ^ (2 * dN + 2) := by
      calc N * B ≤ (CN * (n + 1) ^ (dN + 1)) * ((2 * CN + 4) * (n + 1) ^ (dN + 1)) :=
            Nat.mul_le_mul hN2 (hB1.trans hK_le)
        _ = CN * (2 * CN + 4) * ((n + 1) ^ (dN + 1) * (n + 1) ^ (dN + 1)) := by ring
        _ = _ := by rw [hpow]
    have h12 : 1 ≤ (n + 1) ^ (2 * dN + 2) := Nat.one_le_pow _ _ (by omega)
    have hle_pow : (n + 1) ^ (dN + 1) ≤ (n + 1) ^ (2 * dN + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact IndexedWriterSpec.computableInLogSpace (treeWriterSpec_output tm C d)
    hNumChunks hChunk hTrailer hCopy hpoly

end TreeSpaceProof

end LogSpaceReduction

/-! ### Theorem `proofs:fppcomplete:complete` -/

/-- **`MC[Fixpoint, Tree]` for `phiHorn` is `P`-hard under logarithmic-space reductions**
(Section 3, `main.tex:443-514`). -/
theorem mcFixpointTree_logSpaceHard :
    LogSpaceHard @P encKripke (MCFixpointTree phiHorn) := by
  intro α enc A hA
  obtain ⟨f, hfpoly, hAf⟩ := hA
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := hfpoly
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, d, htle⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨fun a ↦ hornToTree (tableauToHorn tm C d (enc a)),
    (computableInLogSpace_tableauToTree tm C d).comp (computableInLogSpace_frame enc),
    fun a ↦ ?_⟩
  simp only [mem_mcFixpointTree_iff, hornToTree_isTreeShaped, true_and]
  rw [hornToTree_models_phiHorn_iff (tableauToHorn_wellFormed tm C d (enc a)),
    tableauToHorn_mem_iff tm C d (enc a),
    CircuitValue.eval_tableau_of_computesFun tm C d htm htle a, hAf a]

/-- **Theorem `proofs:fppcomplete:complete`** (`main.tex:443`): `MC[Fixpoint, Tree]` is
`P`-complete under logarithmic-space reductions (witnessed by the fixed closed formula
`phiHorn`). -/
theorem mcFixpointTree_logSpaceComplete :
    LogSpaceComplete @P encKripke (MCFixpointTree phiHorn) :=
  ⟨mcFixpointTree_mem_P phiHorn, mcFixpointTree_logSpaceHard⟩

/-- **Corollary (polynomial-time `P`-completeness)**: `MC[Fixpoint, Tree]` for `phiHorn` is
`P`-complete under polynomial-time many-one reductions. -/
theorem mcFixpointTree_polyTimeComplete :
    PolyTimeComplete @P encKripke (MCFixpointTree phiHorn) :=
  ⟨mcFixpointTree_mem_P phiHorn,
    fun α enc A hA ↦ (mcFixpointTree_logSpaceHard (α := α) enc A hA).polyTimeReducible⟩

end Papers.arxiv_2601_12361
