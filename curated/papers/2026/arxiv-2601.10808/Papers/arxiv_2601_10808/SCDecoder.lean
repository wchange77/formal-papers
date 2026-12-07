module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10808.DBILLRRecursion
public import Papers.arxiv_2601_10808.LayerVectors
public import Papers.arxiv_2601_10808.RecursionTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LLR-Domain Successive Cancellation Decoder (Algorithms 1–5) and Counterexamples

This module formalizes the LLR-domain successive cancellation (SC) decoding algorithm of Section 3.4
(Algorithms 1–5, `\label{alg:sc-main}`--`\label{alg:calc-llrs-right}`) from Mikhail Chernikov and
Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`):

1. **Decoder state and branch LLR routines**: `SCState` (`Res`, `Hlp`, `LeftLLR`, `RightLLR`,
   `Mem`), `calcLLRsLeftBranch` (Algorithm 3), `calcLLRsMiddleBranch` (Algorithm 4), and
   `calcLLRsRightBranch` (Algorithm 5).
2. **Recursive tree decoder and top-level endpoint**: `decodeNodeAt` / `decodeNode` (Algorithm 2)
   and `scDecodeCodeword` (Algorithm 1).
3. **Sequential LLR SC reference and inductive invariants**: `seqSCDecodeMsg` /
   `seqSCDecodeCodeword` (the bit-by-bit LLR SC rule `\label{eq:boundary-approx-channel-1}`--
   `\label{eq:prev-approx-llr}` and hard-decision rule at $\lambda = m$), `nodeObsY`,
   `nodeLayerVec`, `NodeBoundaryInv`, `LeftBoundaryInv`, `NodePreInv`, and `NodePostInv`
   (proved in `SCDecoderCorrectness.lean`).
4. **Printed Algorithm 3 & 4 counterexamples**: `alg3_addc_sign_counterexample` and
   `alg4_middle_branch_counterexample`.

## Main declarations

* `Papers.arxiv_2601_10808.SCState`, `Papers.arxiv_2601_10808.initSCState`
* `Papers.arxiv_2601_10808.calcLLRsLeftBranch`,
  `Papers.arxiv_2601_10808.calcLLRsMiddleBranch`,
  `Papers.arxiv_2601_10808.calcLLRsRightBranch`
* `Papers.arxiv_2601_10808.decodeNodeAt`, `Papers.arxiv_2601_10808.decodeNode`,
  `Papers.arxiv_2601_10808.scDecodeCodeword`
* `Papers.arxiv_2601_10808.seqSCDecodeMsg`, `Papers.arxiv_2601_10808.seqSCDecodeCodeword`,
  `Papers.arxiv_2601_10808.NodePreInv`, `Papers.arxiv_2601_10808.NodePostInv`
* `Papers.arxiv_2601_10808.alg3_addc_sign_counterexample`,
  `Papers.arxiv_2601_10808.alg4_middle_branch_counterexample`

## Source correspondence

* Section 3.4, Algorithm 1: `initSCState`, `scDecodeCodeword`.
* Section 3.4, Algorithm 2: `decodeNodeAt`, `decodeNode`.
* Section 3.4, Algorithm 3: `calcLLRsLeftBranch`; for the v2
  `2i \in \mathcal{I}_A^{(\lambda+1)}` sign swap, see `alg3_addc_sign_counterexample` and
  `Papers/arxiv_2601_10808/README.md` (`## Formalization Notes`).
* Section 3.4, Algorithm 4: `calcLLRsMiddleBranch`; for the v2
  `\label{line:reuse-2}` index read (`\Res[\lambda,\beta]` vs. `\Res[\lambda+1,\beta]`), see
  `alg4_middle_branch_counterexample` and `Papers/arxiv_2601_10808/README.md`
  (`## Formalization Notes`).
* Section 3.4, Algorithm 5: `calcLLRsRightBranch`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Decoder state arrays and functional update helpers (Section 3.4) -/

/-- State arrays maintained by the recursive LLR-domain SC decoder:
* `res lam beta`: $\Res[\lambda, \beta] \in \mathbb{F}_2$ (estimated bit
  $\hat u_{i,\beta}^{(\lambda)}$)
* `hlp lam beta`: $\Hlp[\lambda, \beta] \in \mathbb{F}_2$ (helper bit for phase $(\lambda, i + 1)$)
* `leftLLR lam beta`: $\LeftLLR[\lambda, \beta] \in \mathbb{R}$
* `rightLLR lam beta b`: $\RightLLR[\lambda, \beta][b] \in \mathbb{R}$ ($b \in \mathbb{F}_2$)
* `mem lam beta a b`: $\Mem[\lambda, \beta][a, b] \in \mathbb{R}$ ($a, b \in \mathbb{F}_2$) -/
structure SCState where
  /-- Decoded bit array $\Res[\lambda, \beta]$. -/
  res : ℕ → ℕ → ZMod 2
  /-- Helper bit array $\Hlp[\lambda, \beta]$ carried from $(\lambda, i)$ to $(\lambda, i + 1)$. -/
  hlp : ℕ → ℕ → ZMod 2
  /-- Left DBI LLR array $\LeftLLR[\lambda, \beta]$. -/
  leftLLR : ℕ → ℕ → ℝ
  /-- Right DBI LLR array $\RightLLR[\lambda, \beta][b]$. -/
  rightLLR : ℕ → ℕ → ZMod 2 → ℝ
  /-- Intermediate reusable LLR table $\Mem[\lambda, \beta][a, b]$. -/
  mem : ℕ → ℕ → ZMod 2 → ZMod 2 → ℝ

/-- Default all-zero decoder state for `SCState`. -/
scoped instance instInhabitedSCState : Inhabited SCState where
  default :=
    { res := fun _ _ ↦ 0
      hlp := fun _ _ ↦ 0
      leftLLR := fun _ _ ↦ 0
      rightLLR := fun _ _ _ ↦ 0
      mem := fun _ _ _ _ ↦ 0 }

/-- Point update on a 2-dimensional array `arr[lam, beta]`. -/
def set2D {α : Type*} (arr : ℕ → ℕ → α) (lam beta : ℕ) (v : α) : ℕ → ℕ → α :=
  fun l b ↦ if l = lam ∧ b = beta then v else arr l b

/-- Point update on a 3-dimensional array `arr[lam, beta][x]`. -/
def set3D {α : Type*} (arr : ℕ → ℕ → ZMod 2 → α) (lam beta : ℕ) (x : ZMod 2) (v : α) :
    ℕ → ℕ → ZMod 2 → α :=
  fun l b c ↦ if l = lam ∧ b = beta ∧ c = x then v else arr l b c

/-- Point update on a 4-dimensional array `arr[lam, beta][x, y]`. -/
def set4D {α : Type*} (arr : ℕ → ℕ → ZMod 2 → ZMod 2 → α) (lam beta : ℕ) (x y : ZMod 2) (v : α) :
    ℕ → ℕ → ZMod 2 → ZMod 2 → α :=
  fun l b c d ↦ if l = lam ∧ b = beta ∧ c = x ∧ d = y then v else arr l b c d

@[simp]
theorem set2D_apply {α : Type*} (arr : ℕ → ℕ → α) (lam beta l b : ℕ) (v : α) :
    set2D arr lam beta v l b = if l = lam ∧ b = beta then v else arr l b := by
  rfl

@[simp]
theorem set3D_apply {α : Type*} (arr : ℕ → ℕ → ZMod 2 → α) (lam beta l b : ℕ)
    (x c : ZMod 2) (v : α) :
    set3D arr lam beta x v l b c = if l = lam ∧ b = beta ∧ c = x then v else arr l b c := by
  rfl

@[simp]
theorem set4D_apply {α : Type*} (arr : ℕ → ℕ → ZMod 2 → ZMod 2 → α) (lam beta l b : ℕ)
    (x y c d : ZMod 2) (v : α) :
    set4D arr lam beta x y v l b c d =
      if l = lam ∧ b = beta ∧ c = x ∧ d = y then v else arr l b c d := by
  rfl

/-! ### Branch LLR calculation routines (Algorithms 3, 4, and 5) -/

/-- Single bit-value update (`b ∈ {0, 1}`) inside `calcLLRsLeftBranch` for computing
$\Mem[\lambda, \beta][b, \cdot]$ and
$\RightLLR[\lambda+1, \beta][b]$. -/
noncomputable def calcLLRsLeftBranchBit (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i beta : ℕ)
    (b : ZMod 2) (st : SCState) : SCState :=
  let beta' := beta + 2 ^ (m - lam - 1)
  let L_lay := layers (lam + 1)
  if 2 * i ∉ L_lay.allSet then
    let rVal := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') b
    { st with rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }
  else
    let R0 := llrMinSum (st.rightLLR lam beta b) (st.rightLLR lam beta' 0)
    let R1 := llrMinSum (st.rightLLR lam beta (b + 1)) (st.rightLLR lam beta' 1)
    let L := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') b
    if 2 * i ∈ L_lay.swapSet then
      let m0 := L + min 0 R0 - min 0 R1
      let m1 := L - max 0 R0 + max 0 R1
      let rVal := R1 + max 0 m0 - max 0 m1
      { st with
        mem := set4D (set4D st.mem lam beta b 0 m0) lam beta b 1 m1
        rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }
    else
      let m0 := L + min 0 R0 + max 0 R1
      let m1 := -L + max 0 R0 + min 0 R1
      let rVal := -R1 + max 0 m0 + min 0 m1
      { st with
        mem := set4D (set4D st.mem lam beta b 0 m0) lam beta b 1 m1
        rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }

/-- Algorithm 3 (`CalculateLLRs_LeftBranch(\lambda, i, \beta)`):
computes $\LeftLLR[\lambda+1, \beta]$ and (when $(\lambda+1, 2i-1)$ is not right-separated)
$\RightLLR[\lambda+1, \beta][0..1]$ and $\Mem[\lambda, \beta][0..1, 0..1]$. -/
noncomputable def calcLLRsLeftBranch (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ)
    (st : SCState) (beta : ℕ) : SCState :=
  let beta' := beta + 2 ^ (m - lam - 1)
  let lVal :=
    if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
      let r0 := st.res (lam + 1) beta
      st.rightLLR (lam + 1) beta r0
    else
      llrMinSum (st.leftLLR lam beta) (st.leftLLR lam beta')
  let st1 := { st with leftLLR := set2D st.leftLLR (lam + 1) beta lVal }
  if ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1) then
    calcLLRsLeftBranchBit layers m lam i beta 1
      (calcLLRsLeftBranchBit layers m lam i beta 0 st1)
  else
    st1

/-- Algorithm 4 (`CalculateLLRs_MiddleBranch(\lambda, i, \beta)`):
computes $\LeftLLR[\lambda+1, \beta]$ and (when $(\lambda+1, 2i)$ is not right-separated)
$\RightLLR[\lambda+1, \beta][0..1]$ before processing node $(\lambda+1, 2i)$. -/
noncomputable def calcLLRsMiddleBranch (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ)
    (st : SCState) (beta : ℕ) : SCState :=
  let beta' := beta + 2 ^ (m - lam - 1)
  let r1 := st.res lam beta
  let r1' := st.res (lam + 1) beta
  let L_lay := layers (lam + 1)
  let L := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') r1
  let R0 := llrMinSum (st.rightLLR lam beta r1) (st.rightLLR lam beta' 0)
  let R1 := llrMinSum (st.rightLLR lam beta (r1 + 1)) (st.rightLLR lam beta' 1)
  let st1 :=
    if IsRightSeparated layers m (lam + 1) (2 * i - 1) ∧ 2 * i ∈ L_lay.allSet then
      if 2 * i ∈ L_lay.swapSet then
        let m0 := L + min 0 R0 - min 0 R1
        let m1 := L - max 0 R0 + max 0 R1
        { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
      else
        let m0 := L + min 0 R0 + max 0 R1
        let m1 := -L + max 0 R0 + min 0 R1
        { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
    else
      st
  let lVal :=
    if ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1) then
      st1.rightLLR (lam + 1) beta r1'
    else if 2 * i ∉ L_lay.allSet then
      L
    else if 2 * i ∈ L_lay.swapSet then
      R1 + max 0 (st1.mem lam beta r1 0) - max 0 (st1.mem lam beta r1 1)
    else
      -R1 + max 0 (st1.mem lam beta r1 0) + min 0 (st1.mem lam beta r1 1)
  let st2 := { st1 with leftLLR := set2D st1.leftLLR (lam + 1) beta lVal }
  if ¬ IsRightSeparated layers m (lam + 1) (2 * i) then
    if 2 * i ∉ L_lay.allSet then
      { st2 with rightLLR := set3D (set3D st2.rightLLR (lam + 1) beta 0 R0) (lam + 1) beta 1 R1 }
    else
      { st2 with
        rightLLR :=
          set3D (set3D st2.rightLLR (lam + 1) beta 0 (st2.mem lam beta r1 0))
            (lam + 1) beta 1 (st2.mem lam beta r1 1) }
  else
    st2

/-- Algorithm 5 (`CalculateLLRs_RightBranch(\lambda, i, \beta)`):
computes $\LeftLLR[\lambda+1, \beta]$ and (when $(\lambda+1, 2i+1)$ is not right-separated)
$\RightLLR[\lambda+1, \beta][0..1]$ before processing node $(\lambda+1, 2i+1)$. -/
noncomputable def calcLLRsRightBranch (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ)
    (st : SCState) (beta : ℕ) : SCState :=
  let beta' := beta + 2 ^ (m - lam - 1)
  let r1 := st.res lam beta
  let r2 := st.res lam beta'
  let st1 := { st with leftLLR := set2D st.leftLLR (lam + 1) beta (st.mem lam beta r1 r2) }
  if ¬ IsRightSeparated layers m (lam + 1) (2 * i + 1) then
    let L_lay := layers (lam + 1)
    let rVal0 :=
      if 2 * i ∈ L_lay.swapSet then
        llrCheckNode (st1.rightLLR lam beta (r1 + 0)) (st1.rightLLR lam beta' 0) r2
      else
        llrCheckNode (st1.rightLLR lam beta (r1 + r2 + 0)) (st1.rightLLR lam beta' (r2 + 0)) 0
    let rVal1 :=
      if 2 * i ∈ L_lay.swapSet then
        llrCheckNode (st1.rightLLR lam beta (r1 + 1)) (st1.rightLLR lam beta' 1) r2
      else
        llrCheckNode (st1.rightLLR lam beta (r1 + r2 + 1)) (st1.rightLLR lam beta' (r2 + 1)) 1
    { st1 with
      rightLLR := set3D (set3D st1.rightLLR (lam + 1) beta 0 rVal0) (lam + 1) beta 1 rVal1 }
  else
    st1

/-! ### Recursive node processor and top-level SC decoder (Algorithms 1 and 2) -/

/-- Height-indexed recursive node processor `decodeNodeAt spec d i st` corresponding to
`DecodeNode(m - d, i)` (Algorithm 2) at height `d` above layer `m`. -/
noncomputable def decodeNodeAt {m : ℕ} (spec : ABSCodeSpec m) : ℕ → ℕ → SCState → SCState
  | 0, i, st =>
      let bit : ZMod 2 :=
        if h : i - 1 < 2 ^ m then
          if (⟨i - 1, h⟩ : Fin (2 ^ m)) ∉ spec.frozen ∧ st.leftLLR m 1 < 0 then 1 else 0
        else
          0
      { st with res := set2D st.res m 1 bit }
  | d + 1, i, st =>
      let lam := m - (d + 1)
      let half := 2 ^ (m - lam - 1)
      let betas := List.range' 1 half
      let L_lay := spec.layer (lam + 1)
      let stAfterLeft :=
        if 2 * (i - 1) ∉ L_lay.allSet then
          let stL := betas.foldl (calcLLRsLeftBranch spec.layer m lam i) st
          let stChildL := decodeNodeAt spec d (2 * i - 1) stL
          betas.foldl (fun s beta ↦
            { s with res := set2D s.res lam beta (s.res (lam + 1) beta) }) stChildL
        else
          betas.foldl (fun s beta ↦
            { s with res := set2D s.res lam beta (s.hlp lam beta) }) st
      let stM := betas.foldl (calcLLRsMiddleBranch spec.layer m lam i) stAfterLeft
      let stChildM := decodeNodeAt spec d (2 * i) stM
      if 2 * i ∉ L_lay.allSet then
        betas.foldl (fun s beta ↦
          let beta' := beta + half
          let r1 := s.res lam beta
          let r2 := s.res (lam + 1) beta
          { s with res := set2D (set2D s.res lam beta (r1 + r2)) lam beta' r2 }) stChildM
      else
        let stCopyM := betas.foldl (fun s beta ↦
          { s with res := set2D s.res lam (beta + half) (s.res (lam + 1) beta) }) stChildM
        let stR := betas.foldl (calcLLRsRightBranch spec.layer m lam i) stCopyM
        let stChildR := decodeNodeAt spec d (2 * i + 1) stR
        betas.foldl (fun s beta ↦
          let beta' := beta + half
          let r1 := s.res lam beta
          let r2 := s.res lam beta'
          let r3 := s.res (lam + 1) beta
          if 2 * i ∈ L_lay.swapSet then
            { s with
              res := set2D (set2D s.res lam beta (r1 + r3)) lam beta' r3
              hlp := set2D s.hlp lam beta r2 }
          else
            { s with
              res := set2D (set2D s.res lam beta (r1 + r2 + r3)) lam beta' (r2 + r3)
              hlp := set2D s.hlp lam beta r3 }) stChildR

/-- Algorithm 2 (`DecodeNode(\lambda, i)`). -/
noncomputable def decodeNode {m : ℕ} (spec : ABSCodeSpec m) (lam i : ℕ) (st : SCState) : SCState :=
  decodeNodeAt spec (m - lam) i st

/-- Channel LLR initialization (Algorithm 1):
$\LeftLLR[0, \beta] \gets \ln \frac{W(y_\beta \mid 0)}{W(y_\beta \mid 1)}$ for
$1 \le \beta \le 2^m$. -/
noncomputable def initSCState {Y : Type*} (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) : SCState :=
  (List.range' 1 (2 ^ m)).foldl
    (fun st beta ↦
      if h : beta - 1 < 2 ^ m then
        let idx : Fin (2 ^ m) := ⟨beta - 1, h⟩
        { st with
          leftLLR := set2D st.leftLLR 0 beta (Real.log (W 0 (y idx) / W 1 (y idx))) }
      else
        st)
    default

/-- Algorithm 1 (`SC(y_1, \dots, y_n)`): initializes $\LeftLLR[0, *]$,
invokes `DecodeNode(0, 1)`, and outputs $\hat c_\beta = \Res[0, \beta]$ for
$1 \le \beta \le 2^m$. -/
noncomputable def scDecodeCodeword {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) : Fin (2 ^ m) → ZMod 2 :=
  let stFinal := decodeNode spec 0 1 (initSCState m W y)
  fun j ↦ stFinal.res 0 (j.val + 1)

/-- Definitional unfolding of `calcLLRsLeftBranchBit`. -/
theorem calcLLRsLeftBranchBit_def (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i beta : ℕ)
    (b : ZMod 2) (st : SCState) :
    calcLLRsLeftBranchBit layers m lam i beta b st =
      let beta' := beta + 2 ^ (m - lam - 1)
      let L_lay := layers (lam + 1)
      if 2 * i ∉ L_lay.allSet then
        let rVal := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') b
        { st with rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }
      else
        let R0 := llrMinSum (st.rightLLR lam beta b) (st.rightLLR lam beta' 0)
        let R1 := llrMinSum (st.rightLLR lam beta (b + 1)) (st.rightLLR lam beta' 1)
        let L := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') b
        if 2 * i ∈ L_lay.swapSet then
          let m0 := L + min 0 R0 - min 0 R1
          let m1 := L - max 0 R0 + max 0 R1
          let rVal := R1 + max 0 m0 - max 0 m1
          { st with
            mem := set4D (set4D st.mem lam beta b 0 m0) lam beta b 1 m1
            rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }
        else
          let m0 := L + min 0 R0 + max 0 R1
          let m1 := -L + max 0 R0 + min 0 R1
          let rVal := -R1 + max 0 m0 + min 0 m1
          { st with
            mem := set4D (set4D st.mem lam beta b 0 m0) lam beta b 1 m1
            rightLLR := set3D st.rightLLR (lam + 1) beta b rVal } := by
  rfl

/-- Definitional unfolding of `calcLLRsLeftBranch`. -/
theorem calcLLRsLeftBranch_def (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ)
    (st : SCState) (beta : ℕ) :
    calcLLRsLeftBranch layers m lam i st beta =
      let beta' := beta + 2 ^ (m - lam - 1)
      let lVal :=
        if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
          let r0 := st.res (lam + 1) beta
          st.rightLLR (lam + 1) beta r0
        else
          llrMinSum (st.leftLLR lam beta) (st.leftLLR lam beta')
      let st1 := { st with leftLLR := set2D st.leftLLR (lam + 1) beta lVal }
      if ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1) then
        calcLLRsLeftBranchBit layers m lam i beta 1
          (calcLLRsLeftBranchBit layers m lam i beta 0 st1)
      else
        st1 := by
  rfl

/-- Definitional unfolding of `calcLLRsMiddleBranch`. -/
theorem calcLLRsMiddleBranch_def (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ)
    (st : SCState) (beta : ℕ) :
    calcLLRsMiddleBranch layers m lam i st beta =
      let beta' := beta + 2 ^ (m - lam - 1)
      let r1 := st.res lam beta
      let r1' := st.res (lam + 1) beta
      let L_lay := layers (lam + 1)
      let L := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') r1
      let R0 := llrMinSum (st.rightLLR lam beta r1) (st.rightLLR lam beta' 0)
      let R1 := llrMinSum (st.rightLLR lam beta (r1 + 1)) (st.rightLLR lam beta' 1)
      let st1 :=
        if IsRightSeparated layers m (lam + 1) (2 * i - 1) ∧ 2 * i ∈ L_lay.allSet then
          if 2 * i ∈ L_lay.swapSet then
            let m0 := L + min 0 R0 - min 0 R1
            let m1 := L - max 0 R0 + max 0 R1
            { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
          else
            let m0 := L + min 0 R0 + max 0 R1
            let m1 := -L + max 0 R0 + min 0 R1
            { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
        else
          st
      let lVal :=
        if ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1) then
          st1.rightLLR (lam + 1) beta r1'
        else if 2 * i ∉ L_lay.allSet then
          L
        else if 2 * i ∈ L_lay.swapSet then
          R1 + max 0 (st1.mem lam beta r1 0) - max 0 (st1.mem lam beta r1 1)
        else
          -R1 + max 0 (st1.mem lam beta r1 0) + min 0 (st1.mem lam beta r1 1)
      let st2 := { st1 with leftLLR := set2D st1.leftLLR (lam + 1) beta lVal }
      if ¬ IsRightSeparated layers m (lam + 1) (2 * i) then
        if 2 * i ∉ L_lay.allSet then
          { st2 with
            rightLLR := set3D (set3D st2.rightLLR (lam + 1) beta 0 R0) (lam + 1) beta 1 R1 }
        else
          { st2 with
            rightLLR :=
              set3D (set3D st2.rightLLR (lam + 1) beta 0 (st2.mem lam beta r1 0))
                (lam + 1) beta 1 (st2.mem lam beta r1 1) }
      else
        st2 := by
  rfl

/-- Definitional unfolding of `calcLLRsRightBranch`. -/
theorem calcLLRsRightBranch_def (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ)
    (st : SCState) (beta : ℕ) :
    calcLLRsRightBranch layers m lam i st beta =
      let beta' := beta + 2 ^ (m - lam - 1)
      let r1 := st.res lam beta
      let r2 := st.res lam beta'
      let st1 := { st with leftLLR := set2D st.leftLLR (lam + 1) beta (st.mem lam beta r1 r2) }
      if ¬ IsRightSeparated layers m (lam + 1) (2 * i + 1) then
        let L_lay := layers (lam + 1)
        let rVal0 :=
          if 2 * i ∈ L_lay.swapSet then
            llrCheckNode (st1.rightLLR lam beta (r1 + 0)) (st1.rightLLR lam beta' 0) r2
          else
            llrCheckNode
              (st1.rightLLR lam beta (r1 + r2 + 0)) (st1.rightLLR lam beta' (r2 + 0)) 0
        let rVal1 :=
          if 2 * i ∈ L_lay.swapSet then
            llrCheckNode (st1.rightLLR lam beta (r1 + 1)) (st1.rightLLR lam beta' 1) r2
          else
            llrCheckNode
              (st1.rightLLR lam beta (r1 + r2 + 1)) (st1.rightLLR lam beta' (r2 + 1)) 1
        { st1 with
          rightLLR := set3D (set3D st1.rightLLR (lam + 1) beta 0 rVal0) (lam + 1) beta 1 rVal1 }
      else
        st1 := by
  rfl

/-- Leaf-layer unfolding of `decodeNodeAt` at height `0`. -/
theorem decodeNodeAt_zero {m : ℕ} (spec : ABSCodeSpec m) (i : ℕ) (st : SCState) :
    decodeNodeAt spec 0 i st =
      let bit : ZMod 2 :=
        if h : i - 1 < 2 ^ m then
          if (⟨i - 1, h⟩ : Fin (2 ^ m)) ∉ spec.frozen ∧ st.leftLLR m 1 < 0 then 1 else 0
        else
          0
      { st with res := set2D st.res m 1 bit } := by
  rfl

/-- Recursive step unfolding of `decodeNodeAt` at height `d + 1`. -/
theorem decodeNodeAt_succ {m : ℕ} (spec : ABSCodeSpec m) (d i : ℕ) (st : SCState) :
    decodeNodeAt spec (d + 1) i st =
      let lam := m - (d + 1)
      let half := 2 ^ (m - lam - 1)
      let betas := List.range' 1 half
      let L_lay := spec.layer (lam + 1)
      let stAfterLeft :=
        if 2 * (i - 1) ∉ L_lay.allSet then
          let stL := betas.foldl (calcLLRsLeftBranch spec.layer m lam i) st
          let stChildL := decodeNodeAt spec d (2 * i - 1) stL
          betas.foldl (fun s beta ↦
            { s with res := set2D s.res lam beta (s.res (lam + 1) beta) }) stChildL
        else
          betas.foldl (fun s beta ↦
            { s with res := set2D s.res lam beta (s.hlp lam beta) }) st
      let stM := betas.foldl (calcLLRsMiddleBranch spec.layer m lam i) stAfterLeft
      let stChildM := decodeNodeAt spec d (2 * i) stM
      if 2 * i ∉ L_lay.allSet then
        betas.foldl (fun s beta ↦
          let beta' := beta + half
          let r1 := s.res lam beta
          let r2 := s.res (lam + 1) beta
          { s with res := set2D (set2D s.res lam beta (r1 + r2)) lam beta' r2 }) stChildM
      else
        let stCopyM := betas.foldl (fun s beta ↦
          { s with res := set2D s.res lam (beta + half) (s.res (lam + 1) beta) }) stChildM
        let stR := betas.foldl (calcLLRsRightBranch spec.layer m lam i) stCopyM
        let stChildR := decodeNodeAt spec d (2 * i + 1) stR
        betas.foldl (fun s beta ↦
          let beta' := beta + half
          let r1 := s.res lam beta
          let r2 := s.res lam beta'
          let r3 := s.res (lam + 1) beta
          if 2 * i ∈ L_lay.swapSet then
            { s with
              res := set2D (set2D s.res lam beta (r1 + r3)) lam beta' r3
              hlp := set2D s.hlp lam beta r2 }
          else
            { s with
              res := set2D (set2D s.res lam beta (r1 + r2 + r3)) lam beta' (r2 + r3)
              hlp := set2D s.hlp lam beta r3 }) stChildR := by
  rfl

/-- Definitional unfolding of `decodeNode`. -/
theorem decodeNode_def {m : ℕ} (spec : ABSCodeSpec m) (lam i : ℕ) (st : SCState) :
    decodeNode spec lam i st = decodeNodeAt spec (m - lam) i st := by
  rfl

/-- Definitional unfolding of `initSCState`. -/
theorem initSCState_def {Y : Type*} (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) :
    initSCState m W y =
      (List.range' 1 (2 ^ m)).foldl
        (fun st beta ↦
          if h : beta - 1 < 2 ^ m then
            let idx : Fin (2 ^ m) := ⟨beta - 1, h⟩
            { st with
              leftLLR := set2D st.leftLLR 0 beta (Real.log (W 0 (y idx) / W 1 (y idx))) }
          else
            st)
        default := by
  rfl

/-- Definitional unfolding of `scDecodeCodeword`. -/
theorem scDecodeCodeword_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) :
    scDecodeCodeword spec W y =
      let stFinal := decodeNode spec 0 1 (initSCState m W y)
      fun j ↦ stFinal.res 0 (j.val + 1) := by
  rfl

/-! ### Sequential LLR-domain SC reference decoder (Section 2.2 & Equation (19)) -/

/-- Sequential bit-by-bit LLR SC prefix builder (Algorithm 2): given
already decoded 1-based prefix $u_1^{k} \in \mathbb{F}_2^k$ ($k < 2^m$), appends bit $k + 1$
decided as `1` iff $k \notin \mathcal{F}$ and $\mathbf{S}_{k+1}^{(m)}(y_1^n, u_1^k) < 0$. -/
noncomputable def seqSCDecodePrefix {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) : (k : ℕ) → k ≤ 2 ^ m → (Fin k → ZMod 2)
  | 0, _ => fun j ↦ False.elim (Nat.not_lt_zero j.val j.isLt)
  | k + 1, hk =>
      let prev := seqSCDecodePrefix spec W y k (by omega)
      let llr := approxBitLLR spec.layer m W (k + 1) (by omega) hk (y, prev)
      let bit : ZMod 2 :=
        if (⟨k, hk⟩ : Fin (2 ^ m)) ∉ spec.frozen ∧ llr < 0 then 1 else 0
      fun j ↦ if h : j.val < k then prev ⟨j.val, h⟩ else bit

/-- Sequential bit-by-bit LLR-domain SC message decoder $\hat u_1^n \in \mathbb{F}_2^{2^m}$. -/
noncomputable def seqSCDecodeMsg {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) : Fin (2 ^ m) → ZMod 2 :=
  seqSCDecodePrefix spec W y (2 ^ m) le_rfl

/-- Sequential bit-by-bit LLR-domain SC codeword decoder
$\hat c_1^n = \hat u_1^n G_m^{\mathrm{ABS}+} \in \mathbb{F}_2^{2^m}$. -/
noncomputable def seqSCDecodeCodeword {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) : Fin (2 ^ m) → ZMod 2 :=
  seqSCDecodeMsg spec W y ᵥ* absGeneratorMatrix spec

/-- Definitional unfolding of `seqSCDecodeMsg`. -/
theorem seqSCDecodeMsg_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) :
    seqSCDecodeMsg spec W y = seqSCDecodePrefix spec W y (2 ^ m) le_rfl := by
  rfl

/-- Definitional unfolding of `seqSCDecodeCodeword`. -/
theorem seqSCDecodeCodeword_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) :
    seqSCDecodeCodeword spec W y = seqSCDecodeMsg spec W y ᵥ* absGeneratorMatrix spec := by
  rfl

private theorem seqSCDecodePrefix_agree {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ m) (j : Fin k),
      seqSCDecodePrefix spec W y k hk j = seqSCDecodeMsg spec W y ⟨j.val, by omega⟩ := by
  have hstep : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ 2 ^ m) (j : Fin a),
      seqSCDecodePrefix spec W y a (by omega) j =
        seqSCDecodePrefix spec W y b hb ⟨j.val, by omega⟩ := by
    intro a b ha
    induction b with
    | zero =>
        intro hb j
        have hj := j.isLt
        omega
    | succ b ih =>
        intro hb j
        by_cases hab : a = b + 1
        · subst hab; rfl
        · have ha' : a ≤ b := by omega
          simp only [seqSCDecodePrefix, show j.val < b by omega, ↓reduceDIte]
          exact ih ha' (by omega) j
  intro k hk j
  exact hstep k (2 ^ m) hk le_rfl j

/-- Each coordinate $j \in \{0, \dots, 2^m - 1\}$ of `seqSCDecodeMsg` satisfies the hard-decision
rule (Equation (19)) against the prefix `prefixOf (j + 1) _ (seqSCDecodeMsg spec W y)`. -/
theorem seqSCDecodeMsg_apply {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (j : Fin (2 ^ m)) :
    seqSCDecodeMsg spec W y j =
      if j ∉ spec.frozen ∧
          approxBitLLR spec.layer m W (j.val + 1) (by omega) j.isLt
            (y, prefixOf (j.val + 1) (by omega) (seqSCDecodeMsg spec W y)) < 0 then
        1
      else
        0 := by
  have hpre := seqSCDecodePrefix_agree spec W y (j.val + 1) j.isLt ⟨j.val, Nat.lt_succ_self _⟩
  have hj_eq : (⟨(⟨j.val, Nat.lt_succ_self _⟩ : Fin (j.val + 1)).val,
      by omega⟩ : Fin (2 ^ m)) = j := Fin.ext rfl
  rw [hj_eq] at hpre
  rw [← hpre]
  simp only [seqSCDecodePrefix, Nat.lt_irrefl, ↓reduceDIte]
  have hp_eq : seqSCDecodePrefix spec W y j.val (by omega) =
      prefixOf (j.val + 1) (by omega) (seqSCDecodeMsg spec W y) := by
    ext r
    rw [prefixOf_apply]
    exact seqSCDecodePrefix_agree spec W y j.val (by omega) r
  rw [hp_eq]

/-! ### Recursive observation channels and layer-vector extraction -/

/-- Sub-block received vector $y_{i, \beta}^{(\lambda)} \in \mathcal{Y}^{2^\lambda}$ at layer
$\lambda \le m$ and 1-based sub-block index $1 \le \beta \le 2^{m - \lambda}$, defined recursively
by splitting into even and odd halves at each layer. -/
def nodeObsY {Y : Type*} (m : ℕ) : (lam : ℕ) → ℕ → (Fin (2 ^ m) → Y) → (Fin (2 ^ lam) → Y)
  | 0, beta, y, _ =>
      if h : beta - 1 < 2 ^ m then y ⟨beta - 1, h⟩ else y ⟨0, Nat.two_pow_pos m⟩
  | lam + 1, beta, y, r =>
      let q : Fin (2 ^ lam) := ⟨r.val / 2, by
        have hr : r.val < 2 * 2 ^ lam := by
          simpa [Nat.pow_succ, Nat.mul_comm] using r.isLt
        omega⟩
      if Even r.val then
        nodeObsY m lam beta y q
      else
        nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y q

theorem nodeObsY_zero {Y : Type*} (m beta : ℕ) (y : Fin (2 ^ m) → Y) (r : Fin (2 ^ 0)) :
    nodeObsY m 0 beta y r =
      if h : beta - 1 < 2 ^ m then y ⟨beta - 1, h⟩ else y ⟨0, Nat.two_pow_pos m⟩ := by
  rfl

@[simp]
theorem evenHalf_nodeObsY {Y : Type*} (m lam beta : ℕ) (y : Fin (2 ^ m) → Y) :
    evenHalf (nodeObsY m (lam + 1) beta y) = nodeObsY m lam beta y := by
  ext r
  rw [evenHalf_apply]
  dsimp only [nodeObsY]
  simp only [even_two_mul, ↓reduceIte]
  congr 1
  ext
  simp

@[simp]
theorem oddHalf_nodeObsY {Y : Type*} (m lam beta : ℕ) (y : Fin (2 ^ m) → Y) :
    oddHalf (nodeObsY m (lam + 1) beta y) = nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y := by
  ext r
  have hodd : ¬ Even (2 * r.val + 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨r.val, rfl⟩
  rw [oddHalf_apply]
  dsimp only [nodeObsY]
  simp only [hodd, ↓reduceIte]
  congr 1
  ext
  dsimp
  omega

private theorem nodeObsY_top_aux {Y : Type*} (m : ℕ) (y : Fin (2 ^ m) → Y) :
    ∀ (lam : ℕ) (hlam : lam ≤ m) (beta : ℕ) (hbeta : 1 ≤ beta)
      (hbeta_le : beta ≤ 2 ^ (m - lam)) (r : Fin (2 ^ lam)),
      nodeObsY m lam beta y r =
        y ⟨(beta - 1) + r.val * 2 ^ (m - lam), by
          have hr := r.isLt
          have hpow : 2 ^ lam * 2 ^ (m - lam) = 2 ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hlam]
          calc (beta - 1) + r.val * 2 ^ (m - lam)
              < 2 ^ (m - lam) + r.val * 2 ^ (m - lam) := by omega
            _ = (r.val + 1) * 2 ^ (m - lam) := by ring
            _ ≤ 2 ^ lam * 2 ^ (m - lam) := Nat.mul_le_mul_right _ hr
            _ = 2 ^ m := hpow⟩
  | 0, hlam, beta, hbeta, hbeta_le, r => by
      have hr0 : r.val = 0 := by have := r.isLt; omega
      have hlt : beta - 1 < 2 ^ m := by
        have hpow : 2 ^ (m - 0) = 2 ^ m := by simp
        omega
      simp only [nodeObsY, hlt, ↓reduceDIte]
      exact congrArg y (Fin.ext (by simp))
  | lam + 1, hlam, beta, hbeta, hbeta_le, r => by
      have hsub : m - lam = (m - lam - 1) + 1 := by omega
      have hpow_half : 2 ^ (m - lam) = 2 * 2 ^ (m - lam - 1) := by
        have hp : 2 ^ (m - lam) = 2 ^ ((m - lam - 1) + 1) := congrArg (2 ^ ·) hsub
        rw [hp, Nat.pow_succ]; ring
      have hsub' : m - (lam + 1) = m - lam - 1 := by omega
      have hpow_eq : 2 ^ (m - (lam + 1)) = 2 ^ (m - lam - 1) := by rw [hsub']
      by_cases hev : Even r.val
      · obtain ⟨k, hk⟩ := hev
        have hk' : r.val = 2 * k := by omega
        have hev' : Even r.val := ⟨k, hk⟩
        dsimp only [nodeObsY]
        simp only [hev', ↓reduceIte]
        rw [nodeObsY_top_aux m y lam (by omega) beta hbeta (by omega)]
        refine congrArg y (Fin.ext ?_)
        simp only [hk', Nat.mul_div_cancel_left _ (by decide : 0 < 2), hsub', hpow_half]
        ring
      · have hodd : ¬ Even r.val := hev
        rw [Nat.not_even_iff_odd] at hev
        obtain ⟨k, hk⟩ := hev
        dsimp only [nodeObsY]
        simp only [hodd, ↓reduceIte]
        rw [nodeObsY_top_aux m y lam (by omega) (beta + 2 ^ (m - lam - 1)) (by omega) (by omega)]
        refine congrArg y (Fin.ext ?_)
        have hdiv : (2 * k + 1) / 2 = k := by omega
        have hbeta_sub : beta + 2 ^ (m - lam - 1) - 1 = (beta - 1) + 2 ^ (m - lam - 1) := by omega
        simp only [hk, hdiv, hsub', hpow_half, hbeta_sub]
        ring

@[simp]
theorem nodeObsY_self {Y : Type*} (m : ℕ) (y : Fin (2 ^ m) → Y) :
    nodeObsY m m 1 y = y := by
  ext r
  rw [nodeObsY_top_aux m y m le_rfl 1 le_rfl (by simp)]
  exact congrArg y (Fin.ext (by simp))

/-- Vector of all layer-$\lambda$ bits
$(u_{1, \beta}^{(\lambda)}, \dots, u_{2^\lambda, \beta}^{(\lambda)}) \in \mathbb{F}_2^{2^\lambda}$
at sub-block index $1 \le \beta \le 2^{m - \lambda}$. -/
def nodeLayerVec (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam beta : ℕ)
    (u : Fin (2 ^ m) → ZMod 2) : Fin (2 ^ lam) → ZMod 2 :=
  fun r ↦
    if h : beta - 1 < 2 ^ (m - lam) then
      layerVec layers m (m - lam) (r.val + 1) u ⟨beta - 1, h⟩
    else
      0

theorem nodeLayerVec_apply (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam beta : ℕ}
    (hbeta : beta - 1 < 2 ^ (m - lam)) (u : Fin (2 ^ m) → ZMod 2) (r : Fin (2 ^ lam)) :
    nodeLayerVec layers m lam beta u r =
      layerVec layers m (m - lam) (r.val + 1) u ⟨beta - 1, hbeta⟩ := by
  simp [nodeLayerVec, hbeta]

@[simp]
theorem nodeLayerVec_self (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (u : Fin (2 ^ m) → ZMod 2) :
    nodeLayerVec layers m m 1 u = u := by
  ext r
  have h0 : 1 - 1 < 2 ^ (m - m) := by simp
  rw [nodeLayerVec_apply layers h0]
  have hsub0 : m - m = 0 := Nat.sub_self m
  rw [layerVec_def]
  split_ifs with hlt2
  · simp only [hsub0, layerState_zero]
    exact congrArg u (Fin.ext (by simp))
  · exact False.elim (hlt2 (by simp))

theorem evenHalf_nodeLayerVec_vecMul (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam beta : ℕ}
    (hlam : lam < m) (hbeta1 : 1 ≤ beta) (hbeta2 : beta ≤ 2 ^ (m - lam - 1))
    (u : Fin (2 ^ m) → ZMod 2) :
    evenHalf (nodeLayerVec layers m (lam + 1) beta u ᵥ* absStepMatrix layers lam) =
      nodeLayerVec layers m lam beta u := by
  have hd : m - lam = (m - (lam + 1)) + 1 := by omega
  have hsub' : m - (lam + 1) = m - lam - 1 := by omega
  have hpow_eq : 2 ^ (m - (lam + 1)) = 2 ^ (m - lam - 1) := by rw [hsub']
  have hpow : 2 ^ (m - lam) = 2 * 2 ^ (m - (lam + 1)) := by
    have hp : 2 ^ (m - lam) = 2 ^ ((m - (lam + 1)) + 1) := congrArg (2 ^ ·) hd
    rw [hp, Nat.pow_succ]; ring
  have hb_lam : beta - 1 < 2 ^ (m - lam) := by omega
  have hb_next : beta - 1 < 2 ^ (m - (lam + 1)) := by omega
  ext r
  rw [nodeLayerVec_apply layers hb_lam]
  have hr_sub : r = ⟨(r.val + 1) - 1, by have := r.isLt; omega⟩ := by ext; simp
  conv_lhs => rw [hr_sub]
  rw [evenHalf_absStepMatrix_apply layers lam _ (r.val + 1) (by omega) (by omega)]
  have hlam_sub : m - (m - (lam + 1) + 1) = lam := by omega
  have hstep := layerVec_succ_eq layers m (m - (lam + 1)) (r.val + 1) (by omega) (by omega)
    (by have := r.isLt; rw [hlam_sub]; omega) u ⟨beta - 1, hb_next⟩
  have hidx0 : (⟨(⟨beta - 1, hb_next⟩ : Fin (2 ^ (m - (lam + 1)))).val, by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2)
        (by omega : m - (lam + 1) ≤ m - (lam + 1) + 1)
      omega⟩ : Fin (2 ^ (m - (lam + 1) + 1))) = ⟨beta - 1, by omega⟩ := rfl
  have hvec := hstep.1
  rw [hidx0] at hvec
  have hcongr : layerVec layers m (m - (lam + 1) + 1) (r.val + 1) u ⟨beta - 1, by omega⟩ =
      layerVec layers m (m - lam) (r.val + 1) u ⟨beta - 1, hb_lam⟩ := by
    simp only [layerVec_def, show m - (lam + 1) + 1 = m - lam by omega]
  rw [hcongr, hlam_sub] at hvec
  rw [hvec]
  simp only [nodeLayerVec_apply layers hb_next]
  split_ifs with hs ha hsp
  · simp only [Nat.add_sub_cancel, show 2 * (r.val + 1) = 2 * r.val + 1 + 1 by omega]
  · simp only [Nat.add_sub_cancel, show 2 * (r.val + 1) = 2 * r.val + 1 + 1 by omega]
  · obtain ⟨hpos, _⟩ := (layers (lam + 1)).swap_mem_bounds _ hsp
    simp only [Nat.add_sub_cancel, show 2 * (r.val + 1) = 2 * r.val + 1 + 1 by omega]
    congr 2
    omega
  · simp only [Nat.add_sub_cancel, show 2 * (r.val + 1) = 2 * r.val + 1 + 1 by omega]

theorem oddHalf_nodeLayerVec_vecMul (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam beta : ℕ}
    (hlam : lam < m) (hbeta1 : 1 ≤ beta) (hbeta2 : beta ≤ 2 ^ (m - lam - 1))
    (u : Fin (2 ^ m) → ZMod 2) :
    oddHalf (nodeLayerVec layers m (lam + 1) beta u ᵥ* absStepMatrix layers lam) =
      nodeLayerVec layers m lam (beta + 2 ^ (m - lam - 1)) u := by
  have hd : m - lam = (m - (lam + 1)) + 1 := by omega
  have hsub' : m - (lam + 1) = m - lam - 1 := by omega
  have hpow_eq : 2 ^ (m - (lam + 1)) = 2 ^ (m - lam - 1) := by rw [hsub']
  have hpow : 2 ^ (m - lam) = 2 * 2 ^ (m - (lam + 1)) := by
    have hp : 2 ^ (m - lam) = 2 ^ ((m - (lam + 1)) + 1) := congrArg (2 ^ ·) hd
    rw [hp, Nat.pow_succ]; ring
  have hb_lam : (beta + 2 ^ (m - lam - 1)) - 1 < 2 ^ (m - lam) := by omega
  have hb_next : beta - 1 < 2 ^ (m - (lam + 1)) := by omega
  ext r
  rw [nodeLayerVec_apply layers hb_lam]
  have hr_sub : r = ⟨(r.val + 1) - 1, by have := r.isLt; omega⟩ := by ext; simp
  conv_lhs => rw [hr_sub]
  rw [oddHalf_absStepMatrix_apply layers lam _ (r.val + 1) (by omega) (by omega)]
  have hlam_sub : m - (m - (lam + 1) + 1) = lam := by omega
  have hstep := layerVec_succ_eq layers m (m - (lam + 1)) (r.val + 1) (by omega) (by omega)
    (by have := r.isLt; rw [hlam_sub]; omega) u ⟨beta - 1, hb_next⟩
  have hidx1 : (⟨(⟨beta - 1, hb_next⟩ : Fin (2 ^ (m - (lam + 1)))).val + 2 ^ (m - (lam + 1)), by
      have := hb_next; rw [Nat.pow_succ]; omega⟩ :
      Fin (2 ^ (m - (lam + 1) + 1))) = ⟨(beta + 2 ^ (m - lam - 1)) - 1, by omega⟩ := by
    ext; simp; omega
  have hvec := hstep.2
  rw [hidx1] at hvec
  have hcongr : layerVec layers m (m - (lam + 1) + 1) (r.val + 1) u
        ⟨(beta + 2 ^ (m - lam - 1)) - 1, by omega⟩ =
      layerVec layers m (m - lam) (r.val + 1) u ⟨(beta + 2 ^ (m - lam - 1)) - 1, hb_lam⟩ := by
    simp only [layerVec_def, show m - (lam + 1) + 1 = m - lam by omega]
  rw [hcongr, hlam_sub] at hvec
  rw [hvec]
  simp only [nodeLayerVec_apply layers hb_next]
  split_ifs with hs ha <;>
    simp only [Nat.add_sub_cancel, show 2 * (r.val + 1) = 2 * r.val + 1 + 1 by omega]

theorem stepObsPair_nodeObs {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam i beta : ℕ}
    (hlam : lam < m) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ lam)
    (hcut : 2 * (i - 1) ∉ (layers (lam + 1)).allSet)
    (hbeta1 : 1 ≤ beta) (hbeta2 : beta ≤ 2 ^ (m - lam - 1))
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    stepObsPair layers (by omega : i - 1 ≤ 2 ^ lam) (nodeObsY m (lam + 1) beta y)
      (prefixOf (2 * i - 1) (by rw [Nat.pow_succ]; omega)
        (nodeLayerVec layers m (lam + 1) beta u)) =
    ((nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec layers m lam beta u)),
     (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
      prefixOf i (by omega) (nodeLayerVec layers m lam (beta + 2 ^ (m - lam - 1)) u))) := by
  have hev := evenHalf_nodeLayerVec_vecMul layers hlam hbeta1 hbeta2 u
  have hodd := oddHalf_nodeLayerVec_vecMul layers hlam hbeta1 hbeta2 u
  have hpref : prefixOf (2 * i - 1) (by rw [Nat.pow_succ]; omega)
      (nodeLayerVec layers m (lam + 1) beta u) ∘
        finCongr (by omega : 2 * (i - 1) = 2 * i - 2) =
      cutPrefix (2 * (i - 1)) (by rw [Nat.pow_succ]; omega)
        (nodeLayerVec layers m (lam + 1) beta u) := by
    ext j
    simp [prefixOf_apply, cutPrefix_apply]
  rw [stepObsPair_def]
  simp only [evenHalf_nodeObsY, oddHalf_nodeObsY, hpref]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · dsimp only
    have he := stepEvenPrefix_eq_of_cut layers (by omega : i - 1 ≤ 2 ^ lam) hcut
      (nodeLayerVec layers m (lam + 1) beta u)
    rw [← he, hev]
    ext j
    simp [prefixOf_apply, cutPrefix_apply]
  · dsimp only
    have ho := stepOddPrefix_eq_of_cut layers (by omega : i - 1 ≤ 2 ^ lam) hcut
      (nodeLayerVec layers m (lam + 1) beta u)
    rw [← ho, hodd]
    ext j
    simp [prefixOf_apply, cutPrefix_apply]

theorem stepObsOddPair_nodeObs {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    {m lam i beta : ℕ} (hlam : lam < m) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ lam)
    (hbeta1 : 1 ≤ beta) (hbeta2 : beta ≤ 2 ^ (m - lam - 1))
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    stepObsOddPair layers hi1 hi2 (nodeObsY m (lam + 1) beta y)
      (prefixOf (2 * i) (by rw [Nat.pow_succ]; omega) (nodeLayerVec layers m (lam + 1) beta u)) =
    ((nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec layers m lam beta u)),
     (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
      prefixOf i (by omega) (nodeLayerVec layers m lam (beta + 2 ^ (m - lam - 1)) u))) := by
  have hev := evenHalf_nodeLayerVec_vecMul layers hlam hbeta1 hbeta2 u
  have hodd := oddHalf_nodeLayerVec_vecMul layers hlam hbeta1 hbeta2 u
  rw [stepObsOddPair_def]
  simp only [evenHalf_nodeObsY, oddHalf_nodeObsY]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · dsimp only
    rw [evenPrefOddLen_def, ← hev]
    ext r
    rw [prefixOf_apply, prefixOf_apply]
    have hr_lt := r.isLt
    have hr_sub : (⟨r.val, by omega⟩ : Fin (2 ^ lam)) = ⟨(r.val + 1) - 1, by omega⟩ := by
      ext; simp
    rw [hr_sub, evenHalf_absStepMatrix_apply layers lam _ (r.val + 1) (by omega) (by omega),
      evenHalf_absStepMatrix_apply layers lam _ (r.val + 1) (by omega) (by omega)]
    split_ifs with hs ha hsp <;>
      simp [prefixOf_apply, show 2 * r.val < 2 * i - 1 by omega,
        show 2 * (r.val + 1) < 2 * i - 1 by omega,
        show 2 * r.val + 1 < 2 * i - 1 by omega,
        show 2 * r.val - 1 < 2 * i - 1 by omega]
  · dsimp only
    rw [oddPrefOddLen_def, ← hodd]
    ext r
    rw [prefixOf_apply, prefixOf_apply]
    have hr_lt := r.isLt
    have hr_sub : (⟨r.val, by omega⟩ : Fin (2 ^ lam)) = ⟨(r.val + 1) - 1, by omega⟩ := by
      ext; simp
    rw [hr_sub, oddHalf_absStepMatrix_apply layers lam _ (r.val + 1) (by omega) (by omega),
      oddHalf_absStepMatrix_apply layers lam _ (r.val + 1) (by omega) (by omega)]
    split_ifs with hs ha <;>
      simp [prefixOf_apply,
        show 2 * (r.val + 1) < 2 * i - 1 by omega,
        show 2 * r.val + 1 < 2 * i - 1 by omega]

/-! ### Leftmost / rightmost tree paths and cross-subtree boundary invariants -/

/-- Leftmost node index at layer `lam + t` in the subtree of `(lam, i)`. -/
def leftmostNodeAt (layers : (lam : ℕ) → ABSLayerSpec lam) (lam i : ℕ) : ℕ → ℕ
  | 0 => i
  | t + 1 =>
      let q := leftmostNodeAt layers lam i t
      if 2 * (q - 1) ∈ (layers (lam + t + 1)).allSet then 2 * q else 2 * q - 1

/-- Rightmost node index at layer `lam + t` in the subtree of `(lam, i)`. -/
def rightmostNodeAt (layers : (lam : ℕ) → ABSLayerSpec lam) (lam i : ℕ) : ℕ → ℕ
  | 0 => i
  | t + 1 =>
      let q := rightmostNodeAt layers lam i t
      if 2 * q ∈ (layers (lam + t + 1)).allSet then 2 * q + 1 else 2 * q

@[simp]
theorem leftmostNodeAt_zero (layers : (lam : ℕ) → ABSLayerSpec lam) (lam i : ℕ) :
    leftmostNodeAt layers lam i 0 = i := by
  rfl

@[simp]
theorem rightmostNodeAt_zero (layers : (lam : ℕ) → ABSLayerSpec lam) (lam i : ℕ) :
    rightmostNodeAt layers lam i 0 = i := by
  rfl

theorem rightmostNodeAt_add_one_eq_leftmostNodeAt
    (layers : (lam : ℕ) → ABSLayerSpec lam) (lam i : ℕ) :
    ∀ t : ℕ, rightmostNodeAt layers lam i t + 1 = leftmostNodeAt layers lam (i + 1) t
  | 0 => rfl
  | t + 1 => by
      have ih := rightmostNodeAt_add_one_eq_leftmostNodeAt layers lam i t
      simp only [rightmostNodeAt, leftmostNodeAt, ← ih, Nat.add_sub_cancel]
      split_ifs <;> omega

/-- Boundary handoff invariant at node `(l, j)`:
1. Whenever $1 < j$ and $2(j - 1) \in \mathcal{I}^{(l+1)}$, `st.hlp l beta` holds
   $\hat u_{2j-2,\beta}^{(l+1)}$ (swap) or $\hat u_{2j-1,\beta}^{(l+1)}$ (addition).
2. Whenever $1 < j$, $2(j - 1) \notin \mathcal{I}^{(l+1)}$, and $(l + 1, 2(j - 1))$ is not
   right-separated, `st.res (l + 1) beta` holds $\hat u_{2j-2,\beta}^{(l+1)}$ and
   `st.rightLLR (l + 1) beta b` holds $\mathbf{R}_{2j-2}^{(l+1)}(\cdot; b)$.
3. Whenever $1 < j$, $2(j - 1) \in \mathcal{I}^{(l+1)}$, and $(l + 1, 2j - 1)$ is not
   right-separated, `st.res (l + 1) beta` holds $\hat u_{2j-1,\beta}^{(l+1)}$ and
   `st.rightLLR (l + 1) beta b` holds $\mathbf{R}_{2j-1}^{(l+1)}(\cdot; b)$. -/
def NodeBoundaryInv {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (l j : ℕ) (st : SCState) : Prop :=
  ∀ (hl : l < m) (hj1 : 1 < j) (hj2 : j ≤ 2 ^ l)
    (hpow_eq : 2 ^ (m - (l + 1)) = 2 ^ (m - l - 1)),
    (2 * (j - 1) ∈ (layers (l + 1)).allSet →
      ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - l - 1)),
        st.hlp l beta =
          if 2 * (j - 1) ∈ (layers (l + 1)).swapSet then
            layerVec layers m (m - (l + 1)) (2 * j - 2) u
              ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩
          else
            layerVec layers m (m - (l + 1)) (2 * j - 1) u
              ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩) ∧
    (2 * (j - 1) ∉ (layers (l + 1)).allSet →
      ¬ IsRightSeparated layers m (l + 1) (2 * (j - 1)) →
      ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - l - 1)),
        st.res (l + 1) beta =
          layerVec layers m (m - (l + 1)) (2 * j - 2) u
            ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩ ∧
        ∀ (h2j2 : 2 * (j - 1) < 2 ^ (l + 1)) (b : ZMod 2),
          st.rightLLR (l + 1) beta b =
            dbiRightLLR (approxDBISubchannel layers (l + 1) W (2 * (j - 1)) (by omega) h2j2)
              (nodeObsY m (l + 1) beta y,
               prefixOf (2 * (j - 1)) (by omega)
                 (nodeLayerVec layers m (l + 1) beta u)) b) ∧
    (2 * (j - 1) ∈ (layers (l + 1)).allSet →
      ¬ IsRightSeparated layers m (l + 1) (2 * j - 1) →
      ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - l - 1)),
        st.res (l + 1) beta =
          layerVec layers m (m - (l + 1)) (2 * j - 1) u
            ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩ ∧
        ∀ (h2j1 : 2 * j - 1 < 2 ^ (l + 1)) (b : ZMod 2),
          st.rightLLR (l + 1) beta b =
            dbiRightLLR (approxDBISubchannel layers (l + 1) W (2 * j - 1) (by omega) h2j1)
              (nodeObsY m (l + 1) beta y,
               prefixOf (2 * j - 1) (by omega)
                 (nodeLayerVec layers m (l + 1) beta u)) b)

/-- Boundary handoff invariant along the entire leftmost boundary of the subtree of `(lam, i)`. -/
def LeftBoundaryInv {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (lam i : ℕ) (st : SCState) : Prop :=
  ∀ t ≤ m - lam, NodeBoundaryInv layers m W y u (lam + t) (leftmostNodeAt layers lam i t) st

/-- Definitional unfolding of `NodeBoundaryInv`. -/
theorem NodeBoundaryInv_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (l j : ℕ) (st : SCState) :
    NodeBoundaryInv layers m W y u l j st ↔
      ∀ (hl : l < m) (hj1 : 1 < j) (hj2 : j ≤ 2 ^ l)
        (hpow_eq : 2 ^ (m - (l + 1)) = 2 ^ (m - l - 1)),
        (2 * (j - 1) ∈ (layers (l + 1)).allSet →
          ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - l - 1)),
            st.hlp l beta =
              if 2 * (j - 1) ∈ (layers (l + 1)).swapSet then
                layerVec layers m (m - (l + 1)) (2 * j - 2) u
                  ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩
              else
                layerVec layers m (m - (l + 1)) (2 * j - 1) u
                  ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩) ∧
        (2 * (j - 1) ∉ (layers (l + 1)).allSet →
          ¬ IsRightSeparated layers m (l + 1) (2 * (j - 1)) →
          ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - l - 1)),
            st.res (l + 1) beta =
              layerVec layers m (m - (l + 1)) (2 * j - 2) u
                ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩ ∧
            ∀ (h2j2 : 2 * (j - 1) < 2 ^ (l + 1)) (b : ZMod 2),
              st.rightLLR (l + 1) beta b =
                dbiRightLLR (approxDBISubchannel layers (l + 1) W (2 * (j - 1)) (by omega) h2j2)
                  (nodeObsY m (l + 1) beta y,
                   prefixOf (2 * (j - 1)) (by omega)
                     (nodeLayerVec layers m (l + 1) beta u)) b) ∧
        (2 * (j - 1) ∈ (layers (l + 1)).allSet →
          ¬ IsRightSeparated layers m (l + 1) (2 * j - 1) →
          ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - l - 1)),
            st.res (l + 1) beta =
              layerVec layers m (m - (l + 1)) (2 * j - 1) u
                ⟨beta - 1, hpow_eq ▸ (by omega : beta - 1 < 2 ^ (m - l - 1))⟩ ∧
            ∀ (h2j1 : 2 * j - 1 < 2 ^ (l + 1)) (b : ZMod 2),
              st.rightLLR (l + 1) beta b =
                dbiRightLLR (approxDBISubchannel layers (l + 1) W (2 * j - 1) (by omega) h2j1)
                  (nodeObsY m (l + 1) beta y,
                   prefixOf (2 * j - 1) (by omega)
                     (nodeLayerVec layers m (l + 1) beta u)) b) := by
  rfl

/-- Definitional unfolding of `LeftBoundaryInv`. -/
theorem LeftBoundaryInv_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (lam i : ℕ) (st : SCState) :
    LeftBoundaryInv layers m W y u lam i st ↔
      ∀ t ≤ m - lam, NodeBoundaryInv layers m W y u (lam + t) (leftmostNodeAt layers lam i t) st :=
  by rfl

theorem nodeBoundaryInv_of_one {Y : Type*} {layers : (lam : ℕ) → ABSLayerSpec lam} {m : ℕ}
    {W : ZMod 2 → Y → ℝ} {y : Fin (2 ^ m) → Y} {u : Fin (2 ^ m) → ZMod 2} {l : ℕ}
    (st : SCState) :
    NodeBoundaryInv layers m W y u l 1 st := by
  intro _ h1
  exact False.elim (Nat.lt_irrefl 1 h1)

theorem leftBoundaryInv_one {Y : Type*} {layers : (lam : ℕ) → ABSLayerSpec lam} {m : ℕ}
    {W : ZMod 2 → Y → ℝ} {y : Fin (2 ^ m) → Y} {u : Fin (2 ^ m) → ZMod 2}
    (lam : ℕ) (st : SCState) :
    LeftBoundaryInv layers m W y u lam 1 st := by
  have hleft : ∀ t, leftmostNodeAt layers lam 1 t = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        simp only [leftmostNodeAt, ih, Nat.sub_self, Nat.mul_zero]
        have hnot : 0 ∉ (layers (lam + t + 1)).allSet := by
          intro hmem
          obtain ⟨hpos, _⟩ := (layers (lam + t + 1)).allSet_bounds_even hmem
          omega
        simp [hnot]
  intro t _
  rw [hleft t]
  exact nodeBoundaryInv_of_one st

theorem leftmostNodeAt_succ_start (layers : (lam : ℕ) → ABSLayerSpec lam) (lam i : ℕ) :
    ∀ t : ℕ,
      leftmostNodeAt layers lam i (t + 1) =
        leftmostNodeAt layers (lam + 1)
          (if 2 * (i - 1) ∈ (layers (lam + 1)).allSet then 2 * i else 2 * i - 1) t
  | 0 => rfl
  | t + 1 => by
      have ih := leftmostNodeAt_succ_start layers lam i t
      conv_lhs => rw [leftmostNodeAt]
      conv_rhs => rw [leftmostNodeAt]
      rw [ih, show lam + (t + 1) + 1 = lam + 1 + t + 1 by omega]

/-- Precondition before `decodeNodeAt spec d i st` at `(lam, i)` (`lam = m - d`). -/
def NodePreInv {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) (lam i : ℕ) (st : SCState) : Prop :=
  (∀ (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ lam) (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam)),
    st.leftLLR lam beta =
      approxBitLLR spec.layer lam W i hi1 hi2
        (nodeObsY m lam beta y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) ∧
    (¬ IsRightSeparated spec.layer m lam i →
      ∀ (hil : i < 2 ^ lam) (b : ZMod 2),
        st.rightLLR lam beta b =
          dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil)
            (nodeObsY m lam beta y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) b)) ∧
  LeftBoundaryInv spec.layer m W y u lam i st

/-- Postcondition after `st' := decodeNodeAt spec d i st` at `(lam, i)` (`lam = m - d`). -/
def NodePostInv {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (lam i : ℕ) (st st' : SCState) : Prop :=
  (∀ (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ lam) (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam)),
    st'.res lam beta = layerVec spec.layer m (m - lam) i u ⟨beta - 1, by omega⟩) ∧
  LeftBoundaryInv spec.layer m W y u lam (i + 1) st' ∧
  (∀ l < lam, ∀ beta,
    st'.res l beta = st.res l beta ∧
    st'.hlp l beta = st.hlp l beta ∧
    st'.leftLLR l beta = st.leftLLR l beta ∧
    (∀ b, st'.rightLLR l beta b = st.rightLLR l beta b) ∧
    (∀ a b, st'.mem l beta a b = st.mem l beta a b))

/-- Definitional unfolding of `NodePreInv`. -/
theorem NodePreInv_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) (lam i : ℕ) (st : SCState) :
    NodePreInv spec W y u lam i st ↔
      (∀ (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ lam) (beta : ℕ),
        1 ≤ beta → beta ≤ 2 ^ (m - lam) →
        st.leftLLR lam beta =
          approxBitLLR spec.layer lam W i hi1 hi2
            (nodeObsY m lam beta y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) ∧
        (¬ IsRightSeparated spec.layer m lam i →
          ∀ (hil : i < 2 ^ lam) (b : ZMod 2),
            st.rightLLR lam beta b =
              dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil)
                (nodeObsY m lam beta y,
                 prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) b)) ∧
      LeftBoundaryInv spec.layer m W y u lam i st := by
  rfl

/-- Definitional unfolding of `NodePostInv`. -/
theorem NodePostInv_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (lam i : ℕ) (st st' : SCState) :
    NodePostInv spec W y u lam i st st' ↔
      (∀ (_hi1 : 1 ≤ i) (_hi2 : i ≤ 2 ^ lam) (beta : ℕ)
          (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam)),
        st'.res lam beta = layerVec spec.layer m (m - lam) i u ⟨beta - 1, by omega⟩) ∧
      LeftBoundaryInv spec.layer m W y u lam (i + 1) st' ∧
      (∀ l < lam, ∀ beta,
        st'.res l beta = st.res l beta ∧
        st'.hlp l beta = st.hlp l beta ∧
        st'.leftLLR l beta = st.leftLLR l beta ∧
        (∀ b, st'.rightLLR l beta b = st.rightLLR l beta b) ∧
        (∀ a b, st'.mem l beta a b = st.mem l beta a b)) := by
  rfl

/-! ### Algorithm 3 counterexample -/

/-- Verbatim printed bit update from v2 Algorithm 3 (`\label{alg:calc-llrs-left}`,
`abs-decoding.tex:L618-640`): all writes target layer $\lambda + 1$, while lines 633 & 635
retain the `+ \min\{0, R_1\}` / `+ \max\{0, R_1\}` sign swap in the
$2i \in \mathcal{I}_A^{(\lambda+1)}$ branch. -/
noncomputable def calcLLRsLeftBranchPrintedBit (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m lam i beta : ℕ) (b : ZMod 2) (st : SCState) : SCState :=
  let beta' := beta + 2 ^ (m - lam - 1)
  let L_lay := layers (lam + 1)
  if 2 * i ∉ L_lay.allSet then
    let rVal := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') b
    { st with rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }
  else
    let R0 := llrMinSum (st.rightLLR lam beta b) (st.rightLLR lam beta' 0)
    let R1 := llrMinSum (st.rightLLR lam beta (b + 1)) (st.rightLLR lam beta' 1)
    let L := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') b
    if 2 * i ∈ L_lay.swapSet then
      let m0 := L + min 0 R0 - min 0 R1
      let m1 := L - max 0 R0 + max 0 R1
      let rVal := R1 + max 0 m0 - max 0 m1
      { st with
        mem := set4D (set4D st.mem lam beta b 0 m0) lam beta b 1 m1
        rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }
    else
      let m0 := L + min 0 R0 + min 0 R1
      let m1 := -L + max 0 R0 + max 0 R1
      let rVal := -R1 + max 0 m0 + min 0 m1
      { st with
        mem := set4D (set4D st.mem lam beta b 0 m0) lam beta b 1 m1
        rightLLR := set3D st.rightLLR (lam + 1) beta b rVal }

/-- Verbatim printed v2 Algorithm 3 (`\label{alg:calc-llrs-left}`,
`abs-decoding.tex:L606-641`). -/
noncomputable def calcLLRsLeftBranchPrinted (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m lam i : ℕ) (st : SCState) (beta : ℕ) : SCState :=
  let beta' := beta + 2 ^ (m - lam - 1)
  let lVal :=
    if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
      let r0 := st.res (lam + 1) beta
      st.rightLLR (lam + 1) beta r0
    else
      llrMinSum (st.leftLLR lam beta) (st.leftLLR lam beta')
  let st1 := { st with leftLLR := set2D st.leftLLR (lam + 1) beta lVal }
  if ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1) then
    calcLLRsLeftBranchPrintedBit layers m lam i beta 1
      (calcLLRsLeftBranchPrintedBit layers m lam i beta 0 st1)
  else
    st1

/-- Three-layer ABS+ family with $\mathcal{I}_A^{(2)} = \mathcal{I}_A^{(3)} = \{2\}$ used to
witness the v2 Algorithm 3 sign-swap counterexample. -/
def alg3ErratumAddLayers : (lam : ℕ) → ABSLayerSpec lam
  | 2 =>
    { swapSet := ∅
      addSet := {2}
      swap_mem_bounds := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      add_mem_bounds := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; decide
      swap_even := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      add_even := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; exact ⟨1, rfl⟩
      disjoint_sets := Finset.disjoint_empty_left _
      spacing := fun a ha b hb hab ↦ by
        rw [Finset.empty_union, Finset.mem_singleton] at ha hb
        exact False.elim (hab (ha.trans hb.symm)) }
  | 3 =>
    { swapSet := ∅
      addSet := {2}
      swap_mem_bounds := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      add_mem_bounds := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; decide
      swap_even := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      add_even := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; exact ⟨1, rfl⟩
      disjoint_sets := Finset.disjoint_empty_left _
      spacing := fun a ha b hb hab ↦ by
        rw [Finset.empty_union, Finset.mem_singleton] at ha hb
        exact False.elim (hab (ha.trans hb.symm)) }
  | m => ABSLayerSpec.empty m

/-- Counterexample to v2 Algorithm 3 (`\label{alg:calc-llrs-left}`,
`abs-decoding.tex:L633-635`): at `(m, lam, i, beta) = (3, 1, 1, 1)` in the
$2i \in \mathcal{I}_A^{(\lambda+1)}$ branch, printed Algorithm 3 uses `+ \min\{0, R_1\}` and
`+ \max\{0, R_1\}`, giving $\Mem[1,1][0,0] = 0$ and $\Mem[1,1][0,1] = 2$ instead of the
`\label{eq:llr-c-0}` ($s = 1$) and Algorithm 4 values `2` and `0`. -/
theorem alg3_addc_sign_counterexample :
    let st : SCState :=
      { (default : SCState) with
        rightLLR := fun l b c ↦ if l = 1 ∧ (b = 1 ∨ b = 3) ∧ c = 1 then 2 else 0 }
    (calcLLRsLeftBranchPrinted alg3ErratumAddLayers 3 1 1 st 1).mem 1 1 0 0 = 0 ∧
    (calcLLRsLeftBranchPrinted alg3ErratumAddLayers 3 1 1 st 1).mem 1 1 0 1 = 2 ∧
    (calcLLRsLeftBranch alg3ErratumAddLayers 3 1 1 st 1).mem 1 1 0 0 = 2 ∧
    (calcLLRsLeftBranch alg3ErratumAddLayers 3 1 1 st 1).mem 1 1 0 1 = 0 := by
  have hnot_rs : ¬ IsRightSeparated alg3ErratumAddLayers 3 2 1 := by
    rw [isRightSeparated_iff_forall alg3ErratumAddLayers (by omega : 2 ≤ 3) 1]
    push Not
    refine ⟨0, by omega, ?_⟩
    simp [alg3ErratumAddLayers, ABSLayerSpec.allSet_def]
  have hall : 2 * 1 ∈ (alg3ErratumAddLayers 2).allSet := by
    simp [alg3ErratumAddLayers, ABSLayerSpec.allSet_def]
  have hswap : 2 * 1 ∉ (alg3ErratumAddLayers 2).swapSet := by
    simp [alg3ErratumAddLayers]
  have h2 : Real.sign (2 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  have h0 : Real.sign (0 : ℝ) = 0 := Real.sign_zero
  intro st
  dsimp only [st, calcLLRsLeftBranchPrinted, calcLLRsLeftBranchPrintedBit,
    calcLLRsLeftBranch, calcLLRsLeftBranchBit]
  simp only [hnot_rs, not_false_eq_true, hall, not_true_eq_false, hswap, ↓reduceIte,
    lt_self_iff_false, false_and, llrMinSum_def, llrCheckNode_def, set4D_apply, default,
    apply_ite Real.sign, h2, h0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Algorithm 4 counterexample -/

/-- Verbatim printed v2 Algorithm 4 (`\label{alg:calc-llrs-middle}`,
`abs-decoding.tex:L647-692`): identical to `calcLLRsMiddleBranch` except that line 668 indexes
`\RightLLR[\lambda+1, \beta]` by `r_1 = \Res[\lambda, \beta]`
instead of `\Res[\lambda+1, \beta]`. -/
noncomputable def calcLLRsMiddleBranchPrinted (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m lam i : ℕ) (st : SCState) (beta : ℕ) : SCState :=
  let beta' := beta + 2 ^ (m - lam - 1)
  let r1 := st.res lam beta
  let L_lay := layers (lam + 1)
  let L := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam beta') r1
  let R0 := llrMinSum (st.rightLLR lam beta r1) (st.rightLLR lam beta' 0)
  let R1 := llrMinSum (st.rightLLR lam beta (r1 + 1)) (st.rightLLR lam beta' 1)
  let st1 :=
    if IsRightSeparated layers m (lam + 1) (2 * i - 1) ∧ 2 * i ∈ L_lay.allSet then
      if 2 * i ∈ L_lay.swapSet then
        let m0 := L + min 0 R0 - min 0 R1
        let m1 := L - max 0 R0 + max 0 R1
        { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
      else
        let m0 := L + min 0 R0 + max 0 R1
        let m1 := -L + max 0 R0 + min 0 R1
        { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
    else
      st
  let lVal :=
    if ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1) then
      st1.rightLLR (lam + 1) beta r1
    else if 2 * i ∉ L_lay.allSet then
      L
    else if 2 * i ∈ L_lay.swapSet then
      R1 + max 0 (st1.mem lam beta r1 0) - max 0 (st1.mem lam beta r1 1)
    else
      -R1 + max 0 (st1.mem lam beta r1 0) + min 0 (st1.mem lam beta r1 1)
  let st2 := { st1 with leftLLR := set2D st1.leftLLR (lam + 1) beta lVal }
  if ¬ IsRightSeparated layers m (lam + 1) (2 * i) then
    if 2 * i ∉ L_lay.allSet then
      { st2 with rightLLR := set3D (set3D st2.rightLLR (lam + 1) beta 0 R0) (lam + 1) beta 1 R1 }
    else
      { st2 with
        rightLLR :=
          set3D (set3D st2.rightLLR (lam + 1) beta 0 (st2.mem lam beta r1 0))
            (lam + 1) beta 1 (st2.mem lam beta r1 1) }
  else
    st2

/-- Three-layer ABS+ family with $\mathcal{I}_S^{(2)} = \{2\}$ and $\mathcal{I}_S^{(3)} = \{6\}$
used to witness the v2 Algorithm 4
reuse-index counterexample. -/
def alg4ErratumSwapReuseLayers : (lam : ℕ) → ABSLayerSpec lam
  | 2 =>
    { swapSet := {2}
      addSet := ∅
      swap_mem_bounds := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; decide
      add_mem_bounds := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      swap_even := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; exact ⟨1, rfl⟩
      add_even := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      disjoint_sets := Finset.disjoint_empty_right _
      spacing := fun a ha b hb hab ↦ by
        rw [Finset.union_empty, Finset.mem_singleton] at ha hb
        exact False.elim (hab (ha.trans hb.symm)) }
  | 3 =>
    { swapSet := {6}
      addSet := ∅
      swap_mem_bounds := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; decide
      add_mem_bounds := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      swap_even := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; exact ⟨3, rfl⟩
      add_even := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      disjoint_sets := Finset.disjoint_empty_right _
      spacing := fun a ha b hb hab ↦ by
        rw [Finset.union_empty, Finset.mem_singleton] at ha hb
        exact False.elim (hab (ha.trans hb.symm)) }
  | m => ABSLayerSpec.empty m

/-- Counterexample to v2 Algorithm 4 (`\label{alg:calc-llrs-middle}`,
`abs-decoding.tex:L668`): on `alg4ErratumSwapReuseLayers` at
`(m, lam, i, beta) = (3, 1, 2, 1)`, $2(2 - 1) = 2 \in \mathcal{I}_S^{(2)}$ (so Algorithm 2
`\label{line:restore}` restores `\Res[1, 1] ← \Hlp[1, 1] = \hat u_{2,1}^{(2)} = 0` while
`\Res[2, 1]` holds $\hat u_{3,1}^{(2)} = 1$) and node `(2, 3)` is not right-separated. Indexing
`\RightLLR[2, 1]` by `r_1 = \Res[1, 1] = 0` yields `LeftLLR[2, 1] = 3` instead of the true
value `7` indexed by `\Res[2, 1] = 1`. -/
theorem alg4_middle_branch_counterexample :
    let st : SCState :=
      { (default : SCState) with
        res := fun l b ↦ if l = 2 ∧ b = 1 then 1 else 0
        rightLLR := fun l b c ↦
          if l = 2 ∧ b = 1 then (if c = 0 then 3 else 7) else 0 }
    2 * (2 - 1) ∈ (alg4ErratumSwapReuseLayers 2).swapSet ∧
    ¬ IsRightSeparated alg4ErratumSwapReuseLayers 3 2 3 ∧
    (calcLLRsMiddleBranchPrinted alg4ErratumSwapReuseLayers 3 1 2 st 1).leftLLR 2 1 = 3 ∧
    (calcLLRsMiddleBranch alg4ErratumSwapReuseLayers 3 1 2 st 1).leftLLR 2 1 = 7 := by
  have hswap : 2 * (2 - 1) ∈ (alg4ErratumSwapReuseLayers 2).swapSet := by
    simp [alg4ErratumSwapReuseLayers]
  have hnot_rs : ¬ IsRightSeparated alg4ErratumSwapReuseLayers 3 2 3 := by
    rw [isRightSeparated_iff_forall alg4ErratumSwapReuseLayers (by omega : 2 ≤ 3) 3]
    push Not
    refine ⟨0, by omega, ?_⟩
    simp [alg4ErratumSwapReuseLayers, ABSLayerSpec.allSet_def]
  intro st
  have hst_res1 : st.res 1 1 = 0 := by dsimp only [st]; simp
  have hst_res2 : st.res 2 1 = 1 := by dsimp only [st]; simp
  have hst_r0 : st.rightLLR 2 1 0 = 3 := by dsimp only [st]; simp
  have hst_r1 : st.rightLLR 2 1 1 = 7 := by
    dsimp only [st]
    split_ifs <;>
      first | rfl | omega | exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) ‹_›)
  refine ⟨hswap, hnot_rs, ?_, ?_⟩
  · dsimp only [calcLLRsMiddleBranchPrinted]
    simp only [hnot_rs, not_false_eq_true, false_and, ↓reduceIte, hst_res1, hst_r0]
    split_ifs <;> simp only [set2D_apply, and_self, ↓reduceIte]
  · dsimp only [calcLLRsMiddleBranch]
    simp only [hnot_rs, not_false_eq_true, false_and, ↓reduceIte, hst_res2, hst_r1]
    split_ifs <;> simp only [set2D_apply, and_self, ↓reduceIte]

end Papers.arxiv_2601_10808
