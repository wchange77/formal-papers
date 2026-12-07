module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.EnumeratorMem
public import Papers.arxiv_2606_31030.CDAWGSearchProg
public import Papers.arxiv_2606_31030.WeightedAncestorProg
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Enumerator State Invariants, `O(m)` Preprocessing (`enumInitCode`), and WA Caller (Section 4)

This module defines the `Fin 1200` register interface (`EnumReg`) and persistent `O(λ + 1)`-word
mutable state representation (`EnumModelState`, `EnumStateRep`) for the Section 4 enumerator
(`arXiv:2606.31030`, Theorem 2, `main.tex:477-566`), together with:

* `enumInitCode w`: `O(m)` worst-case preprocessing (`≤ 400700 * m + 260` instructions, zero
  weighted-ancestor queries) that runs `searchAndVerifyCode w` and initializes the 4-mode
  enumerator state buffer `[statePtr, statePtr + 10 * lam + 32)`.
* `callWA w`: embedded caller invoking Theorem 3's `WeightedAncestor.queryCode w` (`Fin 1120`)
  on either `𝒯` (`rWA`) or `𝒯'` (`lWA`) in `O(1 + log log(Δ + 2))` worst-case time.

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.EnumReg`: caller-visible register interface on `Fin 1200`.
* `Papers.arxiv_2606_31030.Enumerator.EnumModelState`: abstract enumerator state with ghost
  birth-depth bounds guaranteeing stack height `≤ λ`.
* `Papers.arxiv_2606_31030.Enumerator.EnumStateRep`: flat RAM layout of the `10 * λ + 32`-word
  enumerator state buffer.
* `Papers.arxiv_2606_31030.Enumerator.enumInitCode`: `O(m)` preprocessing Word-RAM program.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.enumInitCode_spec`: exact `O(m)` preprocessing correctness.
* `Papers.arxiv_2606_31030.Enumerator.callWA_spec`: embedded Theorem 3 weighted-ancestor spec.
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar
open Papers.arxiv_2606_31030.Contextual

/-! ## Section 1: Calling convention and register map (`Fin 1200`) -/

-- Caller-visible register interface for `enumInitCode w` and `enumNextCode w` on `Fin 1200`.
namespace EnumReg
/-- Input: base address of `EnumeratorIndex.Rep` (preserved). -/
@[expose] def base : Fin 1200 := ⟨0, by decide⟩
/-- Input: base address of mutable `10 * lam + 32`-word enumerator state (preserved). -/
@[expose] def statePtr : Fin 1200 := ⟨1, by decide⟩
/-- `enumInitCode` input: base address of pattern array `P[0..m-1]` (preserved). -/
@[expose] def patPtr : Fin 1200 := ⟨2, by decide⟩
/-- `enumInitCode` input: pattern length `m = P.length > 0` (preserved). -/
@[expose] def patLen : Fin 1200 := ⟨3, by decide⟩
/-- `enumInitCode` input: context length `λ` (preserved). -/
@[expose] def lam : Fin 1200 := ⟨4, by decide⟩
/-- `enumInitCode` input: temporary `5 * m + 16`-word scratch for blind search (preserved). -/
@[expose] def scratch : Fin 1200 := ⟨5, by decide⟩
/-- `enumNextCode` output: `1` if an occurrence was yielded, `0` when exhausted. -/
@[expose] def hasNext : Fin 1200 := ⟨6, by decide⟩
/-- `enumNextCode` output: yielded 0-indexed occurrence position when `hasNext = 1`. -/
@[expose] def outPos : Fin 1200 := ⟨7, by decide⟩
end EnumReg

/-- Internal register holding constant `0`. -/
@[expose] def erZero : Fin 1200 := ⟨8, by decide⟩
/-- Internal register holding constant `1`. -/
@[expose] def erOne : Fin 1200 := ⟨9, by decide⟩
/-- Internal register holding constant `2`. -/
@[expose] def erTwo : Fin 1200 := ⟨10, by decide⟩
/-- Internal register holding constant `3`. -/
@[expose] def erThree : Fin 1200 := ⟨11, by decide⟩
/-- Internal register holding `EnumeratorIndex.scdawgBase`. -/
@[expose] def erScBase : Fin 1200 := ⟨12, by decide⟩
/-- Internal register holding `(sinkNode S sentinel).val`. -/
@[expose] def erSink : Fin 1200 := ⟨13, by decide⟩
/-- Internal register holding the current enumerator mode (`0..3`). -/
@[expose] def erMode : Fin 1200 := ⟨14, by decide⟩
/-- Internal register holding context length `λ`. -/
@[expose] def erLam : Fin 1200 := ⟨15, by decide⟩
/-- Internal register holding right-context target depth `m + λ`. -/
@[expose] def erTargetR : Fin 1200 := ⟨16, by decide⟩
/-- Internal register holding right-stack height `rSp`. -/
@[expose] def erRSp : Fin 1200 := ⟨17, by decide⟩
/-- Internal register holding left-stack height `lSp`. -/
@[expose] def erLSp : Fin 1200 := ⟨18, by decide⟩
/-- Internal register holding right-stack base address `statePtr + 16`. -/
@[expose] def erRStkBase : Fin 1200 := ⟨19, by decide⟩
/-- Internal register holding left-stack base address `statePtr + 16 + 5 * λ + 8`. -/
@[expose] def erLStkBase : Fin 1200 := ⟨20, by decide⟩
/-- Internal register holding current right-traversal node `u`. -/
@[expose] def erU : Fin 1200 := ⟨21, by decide⟩
/-- Internal register holding current right-traversal depth `h`. -/
@[expose] def erH : Fin 1200 := ⟨22, by decide⟩
/-- Internal register holding current left-traversal node `v`. -/
@[expose] def erV : Fin 1200 := ⟨23, by decide⟩
/-- Internal register holding current left-traversal offset `h'`. -/
@[expose] def erHp : Fin 1200 := ⟨24, by decide⟩
/-- Internal register holding weighted-ancestor jump target `u*` / `v*`. -/
@[expose] def erStar : Fin 1200 := ⟨25, by decide⟩
/-- Internal register holding current CSR edge index. -/
@[expose] def erCurIdx : Fin 1200 := ⟨26, by decide⟩
/-- Internal register holding CSR end edge index for the active frame. -/
@[expose] def erEndIdx : Fin 1200 := ⟨27, by decide⟩
/-- Internal register holding frame stop-ancestor node id. -/
@[expose] def erStop : Fin 1200 := ⟨28, by decide⟩
/-- Internal register holding loaded edge destination node id. -/
@[expose] def erDst : Fin 1200 := ⟨29, by decide⟩
/-- Internal register holding loaded edge label length. -/
@[expose] def erELen : Fin 1200 := ⟨30, by decide⟩
/-- Internal register holding loaded edge representative occurrence position. -/
@[expose] def erEOcc : Fin 1200 := ⟨31, by decide⟩
/-- Internal register holding WA structure base address for `callWA`. -/
@[expose] def erWaBase : Fin 1200 := ⟨32, by decide⟩
/-- Internal register holding WA query node argument for `callWA`. -/
@[expose] def erWaNode : Fin 1200 := ⟨33, by decide⟩
/-- Internal register holding WA target weight argument for `callWA`. -/
@[expose] def erWaTarget : Fin 1200 := ⟨34, by decide⟩
/-- Internal register holding WA answer node returned by `callWA`. -/
@[expose] def erWaAns : Fin 1200 := ⟨35, by decide⟩
/-- Internal scratch register 1. -/
@[expose] def erTmp : Fin 1200 := ⟨36, by decide⟩
/-- Internal scratch register 2. -/
@[expose] def erTmp2 : Fin 1200 := ⟨37, by decide⟩
/-- Internal scratch register 3. -/
@[expose] def erTmp3 : Fin 1200 := ⟨38, by decide⟩
/-- Internal scratch register 4. -/
@[expose] def erTmp4 : Fin 1200 := ⟨39, by decide⟩

/-- Total mutable state-buffer size in machine words (`O(λ + 1)`). -/
@[expose] def enumStateSize (lam : ℕ) : ℕ := 10 * lam + 32

/-! ## Section 2: Ghost-ordered stack invariants and semantic model state -/

/-- A 5-tuple `(node, depthVal, cursor, stopNode, ghostBirth)` representing a live frame on the
tail-call-eliminated right or left enumerator stack. The first 4 fields (plus `endIdx`) are stored
in RAM; `ghostBirth` is a proof-only birth threshold proving stack height `≤ bound - low = λ`. -/
abbrev EnumFrame (V : ℕ) := Fin V × ℕ × ℕ × Fin V × ℕ

/-- Strict ghost-birth-depth ordering on an enumerator stack guaranteeing
`stk.length ≤ bound - low`. -/
@[expose] def EnumStackOrdered {V : ℕ} (low bound : ℕ) : List (EnumFrame V) → Prop
  | [] => True
  | f :: rest =>
    low ≤ f.2.2.2.2 ∧ f.2.2.2.2 < bound ∧ f.2.2.2.2 ≤ f.2.1 ∧
    EnumStackOrdered low f.2.2.2.2 rest

theorem EnumStackOrdered.mono {V : ℕ} {low b₁ b₂ : ℕ} {stk : List (EnumFrame V)}
    (h : EnumStackOrdered low b₁ stk) (hle : b₁ ≤ b₂) : EnumStackOrdered low b₂ stk := by
  cases stk with
  | nil => trivial
  | cons f rest => exact ⟨h.1, lt_of_lt_of_le h.2.1 hle, h.2.2.1, h.2.2.2⟩

theorem EnumStackOrdered.length_le {V : ℕ} {low bound : ℕ} {stk : List (EnumFrame V)}
    (h : EnumStackOrdered low bound stk) : stk.length ≤ bound - low := by
  induction stk generalizing bound with
  | nil => simp
  | cons f rest ih =>
    have hrest := ih h.2.2.2
    simp only [List.length_cons]
    have := h.1; have := h.2.1; omega

/-- Validity of a right-enumerator frame `(x, hx, k, stop, b)` on `𝒯`:
`stop` is a strict ancestor of `x`, `1 ≤ k < (rightEdgesFrom x).length`, every node on the
default chain from `x` up to (excluding) `stop` satisfies `RightInv` and `< m + lam`. -/
@[expose] def RightFrameValid {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (P : List ℕ) (lam : ℕ) (f : EnumFrame (numNodes S sentinel)) : Prop :=
  let (x, hx, k, stop, _) := f
  let D := csrRightDefault S sentinel
  let T := rightEnumTree hno D
  RightInv S sentinel P x hx ∧
  T.IsAncestor stop x ∧ stop ≠ x ∧
  1 ≤ k ∧ k < (rightEdgesFrom S sentinel x).length ∧
  ∀ z : Fin (numNodes S sentinel), T.IsAncestor z x → T.IsAncestor stop z → z ≠ stop →
    z ≠ sinkNode S sentinel ∧ hx + (rWeight D x - rWeight D z) < P.length + lam

/-- Validity of a left-enumerator frame `(y, hy, k, stop, b)` on `𝒯'`. -/
@[expose] def LeftFrameValid {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (P : List ℕ) (lam : ℕ) (f : EnumFrame (numNodes S sentinel)) : Prop :=
  let (y, hy, k, stop, _) := f
  let D := csrLeftDefault S sentinel
  let T := leftEnumTree hno D
  (∃ W, LeftInv S sentinel P y hy W) ∧
  T.IsAncestor stop y ∧ stop ≠ y ∧
  1 ≤ k ∧ k < (leftEdgesFrom S sentinel y).length ∧
  ∀ z : Fin (numNodes S sentinel), T.IsAncestor z y → T.IsAncestor stop z → z ≠ stop →
    z ≠ sinkNode S sentinel ∧ hy + (lWeight D y - lWeight D z) < lam

/-- Remaining right-context occurrences owned by a single right-enumerator frame. -/
def rEnumFrameOut {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (m lam : ℕ)
    (f : EnumFrame (numNodes S sentinel)) : List ℕ :=
  let (x, hx, k, stop, _) := f
  let D := csrRightDefault S sentinel
  let T := rightEnumTree hno D
  (((rightEdgesFrom S sentinel x).drop k).flatMap (rEdgeOut S sentinel m lam x hx)) ++
  ((chainToAnc T (T.depth x - T.depth stop - 1) (T.parent x)).flatMap fun z =>
    let hz := hx + (rWeight D x - rWeight D z)
    ((rightEdgesFrom S sentinel z).drop 1).flatMap (rEdgeOut S sentinel m lam z hz))

/-- Remaining left-context occurrences owned by a single left-enumerator frame. -/
def lEnumFrameOut {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (lam : ℕ)
    (f : EnumFrame (numNodes S sentinel)) : List ℕ :=
  let (y, hy, k, stop, _) := f
  let D := csrLeftDefault S sentinel
  let T := leftEnumTree hno D
  (((leftEdgesFrom S sentinel y).drop k).flatMap (lEdgeOut S sentinel lam hy)) ++
  ((chainToAnc T (T.depth y - T.depth stop - 1) (T.parent y)).flatMap fun z =>
    let hz := hy + (lWeight D y - lWeight D z)
    ((leftEdgesFrom S sentinel z).drop 1).flatMap (lEdgeOut S sentinel lam hz))

/-- Relating `rEnumFrameOut (u, h, 1, u*, b)` directly to `chainToAnc` in `rightOut_perm_rJump`. -/
theorem rEnumFrameOut_eq_chain {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    {u stop : Fin (numNodes S sentinel)} {h b : ℕ}
    (hanc : (rightEnumTree hno (csrRightDefault S sentinel)).IsAncestor stop u)
    (hne : stop ≠ u)
    (hmid_ns : ∀ z, (rightEnumTree hno (csrRightDefault S sentinel)).IsAncestor z u →
      (rightEnumTree hno (csrRightDefault S sentinel)).IsAncestor stop z → z ≠ stop →
      z ≠ sinkNode S sentinel) :
    let D := csrRightDefault S sentinel
    let T := rightEnumTree hno D
    rEnumFrameOut hno m lam (u, h, 1, stop, b) =
      (chainToAnc T (T.depth u - T.depth stop) u).flatMap fun x =>
        if hx_ns : x = sinkNode S sentinel then []
        else
          let hx := h + (rWeight D u - rWeight D x)
          ((rightEdgesFrom S sentinel x).erase (D.edge x hx_ns)).flatMap
            (rEdgeOut S sentinel m lam x hx) := by
  set D := csrRightDefault S sentinel
  set T := rightEnumTree hno D
  have hd_gt : T.depth stop < T.depth u := by
    have hle := hanc.1
    by_contra hge
    have heq : T.depth u = T.depth stop := by omega
    have h2 := hanc.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2; exact hne h2.symm
  have hsub : T.depth u - T.depth stop = (T.depth u - T.depth stop - 1) + 1 := by omega
  have hu_ns : u ≠ sinkNode S sentinel := hmid_ns u (T.isAncestor_refl u) hanc hne.symm
  unfold rEnumFrameOut; dsimp only
  rw [hsub, chainToAnc_succ, List.flatMap_cons, dite_eq_right hu_ns, Nat.sub_self, Nat.add_zero,
    rightEdgesFrom_erase_csrDefault hu_ns]
  congr 1
  have hmem_anc : ∀ (j : ℕ) (x₀ z : Fin (numNodes S sentinel)),
      T.IsAncestor stop x₀ → j ≤ T.depth x₀ - T.depth stop →
      z ∈ chainToAnc T j x₀ → T.IsAncestor z x₀ ∧ T.IsAncestor stop z ∧ z ≠ stop := by
    intro j; induction j with
    | zero => intro _ _ _ _ hz; simp [chainToAnc_zero] at hz
    | succ j ihj =>
      intro x₀ z hx₀ hj hz
      have hne₀ : x₀ ≠ stop := by
        intro heq; subst heq; omega
      rw [chainToAnc_succ] at hz
      rcases List.mem_cons.mp hz with rfl | htl
      · exact ⟨T.isAncestor_refl z, hx₀, hne₀⟩
      · have hpar_anc := T.isAncestor_parent_of_strict hx₀ hne₀.symm
        have hx₀_ns : x₀ ≠ T.root := by
          intro hr; subst hr
          have h1 := hx₀.1; rw [T.depth_root] at h1
          exact hne₀ ((T.depth_eq_zero_iff stop).mp (by omega)).symm
        have hdp := T.depth_parent x₀ hx₀_ns
        have hrec := ihj (T.parent x₀) z hpar_anc (by omega) htl
        exact ⟨T.isAncestor_trans hrec.1 (T.isAncestor_parent x₀), hrec.2.1, hrec.2.2⟩
  have hpar_anc : T.IsAncestor stop (T.parent u) := T.isAncestor_parent_of_strict hanc hne
  have hdp_u := T.depth_parent u (by rwa [rightEnumTree_root])
  refine List.flatMap_congr fun z hz => ?_
  have ⟨hz1, hz2, hz3⟩ := hmem_anc _ (T.parent u) z hpar_anc (by omega) hz
  have hz_ns := hmid_ns z (T.isAncestor_trans hz1 (T.isAncestor_parent u)) hz2 hz3
  rw [dite_eq_right hz_ns, rightEdgesFrom_erase_csrDefault hz_ns]

/-- Symmetric `lEnumFrameOut` identity for `leftOut_perm_lJump`. -/
theorem lEnumFrameOut_eq_chain {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {v stop : Fin (numNodes S sentinel)} {h' b : ℕ}
    (hanc : (leftEnumTree hno (csrLeftDefault S sentinel)).IsAncestor stop v)
    (hne : stop ≠ v)
    (hmid_ns : ∀ z, (leftEnumTree hno (csrLeftDefault S sentinel)).IsAncestor z v →
      (leftEnumTree hno (csrLeftDefault S sentinel)).IsAncestor stop z → z ≠ stop →
      z ≠ sinkNode S sentinel) :
    let D := csrLeftDefault S sentinel
    let T := leftEnumTree hno D
    lEnumFrameOut hno lam (v, h', 1, stop, b) =
      (chainToAnc T (T.depth v - T.depth stop) v).flatMap fun y =>
        if hy_ns : y = sinkNode S sentinel then []
        else
          let hy := h' + (lWeight D v - lWeight D y)
          ((leftEdgesFrom S sentinel y).erase (D.edge y hy_ns)).flatMap
            (lEdgeOut S sentinel lam hy) := by
  set D := csrLeftDefault S sentinel
  set T := leftEnumTree hno D
  have hd_gt : T.depth stop < T.depth v := by
    have hle := hanc.1
    by_contra hge
    have heq : T.depth v = T.depth stop := by omega
    have h2 := hanc.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2; exact hne h2.symm
  have hsub : T.depth v - T.depth stop = (T.depth v - T.depth stop - 1) + 1 := by omega
  have hv_ns : v ≠ sinkNode S sentinel := hmid_ns v (T.isAncestor_refl v) hanc hne.symm
  unfold lEnumFrameOut; dsimp only
  rw [hsub, chainToAnc_succ, List.flatMap_cons, dite_eq_right hv_ns, Nat.sub_self, Nat.add_zero,
    leftEdgesFrom_erase_csrDefault hv_ns]
  congr 1
  have hmem_anc : ∀ (j : ℕ) (y₀ z : Fin (numNodes S sentinel)),
      T.IsAncestor stop y₀ → j ≤ T.depth y₀ - T.depth stop →
      z ∈ chainToAnc T j y₀ → T.IsAncestor z y₀ ∧ T.IsAncestor stop z ∧ z ≠ stop := by
    intro j; induction j with
    | zero => intro _ _ _ _ hz; simp [chainToAnc_zero] at hz
    | succ j ihj =>
      intro y₀ z hy₀ hj hz
      have hne₀ : y₀ ≠ stop := by intro heq; subst heq; omega
      rw [chainToAnc_succ] at hz
      rcases List.mem_cons.mp hz with rfl | htl
      · exact ⟨T.isAncestor_refl z, hy₀, hne₀⟩
      · have hpar_anc := T.isAncestor_parent_of_strict hy₀ hne₀.symm
        have hy₀_ns : y₀ ≠ T.root := by
          intro hr; subst hr
          have h1 := hy₀.1; rw [T.depth_root] at h1
          exact hne₀ ((T.depth_eq_zero_iff stop).mp (by omega)).symm
        have hdp := T.depth_parent y₀ hy₀_ns
        have hrec := ihj (T.parent y₀) z hpar_anc (by omega) htl
        exact ⟨T.isAncestor_trans hrec.1 (T.isAncestor_parent y₀), hrec.2.1, hrec.2.2⟩
  have hpar_anc : T.IsAncestor stop (T.parent v) := T.isAncestor_parent_of_strict hanc hne
  have hdp_v := T.depth_parent v (by rwa [leftEnumTree_root])
  refine List.flatMap_congr fun z hz => ?_
  have ⟨hz1, hz2, hz3⟩ := hmem_anc _ (T.parent v) z hpar_anc (by omega) hz
  have hz_ns := hmid_ns z (T.isAncestor_trans hz1 (T.isAncestor_parent v)) hz2 hz3
  rw [dite_eq_right hz_ns, leftEdgesFrom_erase_csrDefault hz_ns]

/-- Exact 1-step frame-advance equation for `rEnumFrameOut` (used when popping/advancing 1
non-default edge in `O(1)` with ZERO pop cascades). -/
theorem rEnumFrameOut_step {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    {x stop : Fin (numNodes S sentinel)} {hx k b : ℕ}
    (hns : x ≠ sinkNode S sentinel)
    (hanc : (rightEnumTree hno (csrRightDefault S sentinel)).IsAncestor stop x) (hne : stop ≠ x)
    (hklt : k < (rightEdgesFrom S sentinel x).length) :
    let e := (rightEdgesFrom S sentinel x)[k]'hklt
    let D := csrRightDefault S sentinel
    let T := rightEnumTree hno D
    rEnumFrameOut hno m lam (x, hx, k, stop, b) =
      rEdgeOut S sentinel m lam x hx e ++
        (if k + 1 < (rightEdgesFrom S sentinel x).length then
           rEnumFrameOut hno m lam (x, hx, k + 1, stop, b)
         else if T.parent x = stop then []
         else rEnumFrameOut hno m lam
           (T.parent x, hx + (D.edge x hns).label.length, 1, stop, b)) := by
  set D := csrRightDefault S sentinel
  set T := rightEnumTree hno D
  set e := (rightEdgesFrom S sentinel x)[k]'hklt
  have hdrop : (rightEdgesFrom S sentinel x).drop k =
      e :: (rightEdgesFrom S sentinel x).drop (k + 1) :=
    (List.cons_getElem_drop_succ (h := hklt)).symm
  unfold rEnumFrameOut; dsimp only
  rw [hdrop, List.flatMap_cons, List.append_assoc]
  congr 1
  by_cases hnext : k + 1 < (rightEdgesFrom S sentinel x).length
  · rw [ite_eq_left hnext]
  · rw [ite_eq_right hnext]
    have hnil : (rightEdgesFrom S sentinel x).drop (k + 1) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hnil, List.flatMap_nil, List.nil_append]
    have hpar_anc : T.IsAncestor stop (T.parent x) := T.isAncestor_parent_of_strict hanc hne
    have hdp_x := T.depth_parent x (by rwa [rightEnumTree_root])
    have hpar_eq : T.parent x = (D.edge x hns).dst := rightEnumTree_parent_nonSink hno D hns
    have hwt_x := rWeight_nonSink hno D hns
    by_cases hps : T.parent x = stop
    · rw [ite_eq_left hps]
      have h0 : (rightEnumTree hno (csrRightDefault S sentinel)).depth x -
          (rightEnumTree hno (csrRightDefault S sentinel)).depth stop - 1 = 0 := by
        change T.depth x - T.depth stop - 1 = 0; rw [← hps]; omega
      rw [h0, chainToAnc_zero]; rfl
    · rw [ite_eq_right hps]
      have hd_gt : T.depth stop < T.depth (T.parent x) := by
        have hle := hpar_anc.1
        by_contra hge
        have heq : T.depth (T.parent x) = T.depth stop := by omega
        have h2 := hpar_anc.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2
        exact hps h2
      have hsub1 : T.depth x - T.depth stop - 1 =
          (T.depth (T.parent x) - T.depth stop - 1) + 1 := by omega
      rw [hsub1, chainToAnc_succ, List.flatMap_cons]
      have har0 : hx + (rWeight D x - rWeight D (T.parent x)) =
          hx + (D.edge x hns).label.length := by rw [hpar_eq, hwt_x]; omega
      rw [har0]
      congr 1
      have hmem_anc : ∀ (j : ℕ) (x₀ z : Fin (numNodes S sentinel)),
          z ∈ chainToAnc T j x₀ → T.IsAncestor z x₀ := by
        intro j; induction j with
        | zero => intro _ _ hz; simp [chainToAnc_zero] at hz
        | succ j ihj =>
          intro x₀ z hz
          rw [chainToAnc_succ] at hz
          rcases List.mem_cons.mp hz with rfl | htl
          · exact T.isAncestor_refl z
          · exact T.isAncestor_trans (ihj _ _ htl) (T.isAncestor_parent x₀)
      refine List.flatMap_congr fun z hz => ?_
      have hanc_z : T.IsAncestor z (T.parent x) :=
        T.isAncestor_trans (hmem_anc _ _ _ hz) (T.isAncestor_parent _)
      have hle_z := (rWeight_weaklyIncreasing hno D).ancestor_le hanc_z
      have harz : hx + (rWeight D x - rWeight D z) =
          hx + (D.edge x hns).label.length + (rWeight D (T.parent x) - rWeight D z) := by
        rw [hpar_eq] at hle_z ⊢; rw [hwt_x]; omega
      rw [harz]

/-- Symmetric 1-step frame-advance equation for `lEnumFrameOut`. -/
theorem lEnumFrameOut_step {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {y stop : Fin (numNodes S sentinel)} {hy k b : ℕ}
    (hns : y ≠ sinkNode S sentinel)
    (hanc : (leftEnumTree hno (csrLeftDefault S sentinel)).IsAncestor stop y) (hne : stop ≠ y)
    (hklt : k < (leftEdgesFrom S sentinel y).length) :
    let e := (leftEdgesFrom S sentinel y)[k]'hklt
    let D := csrLeftDefault S sentinel
    let T := leftEnumTree hno D
    lEnumFrameOut hno lam (y, hy, k, stop, b) =
      lEdgeOut S sentinel lam hy e ++
        (if k + 1 < (leftEdgesFrom S sentinel y).length then
           lEnumFrameOut hno lam (y, hy, k + 1, stop, b)
         else if T.parent y = stop then []
         else lEnumFrameOut hno lam
           (T.parent y, hy + (D.edge y hns).label.length, 1, stop, b)) := by
  set D := csrLeftDefault S sentinel
  set T := leftEnumTree hno D
  set e := (leftEdgesFrom S sentinel y)[k]'hklt
  have hdrop : (leftEdgesFrom S sentinel y).drop k =
      e :: (leftEdgesFrom S sentinel y).drop (k + 1) :=
    (List.cons_getElem_drop_succ (h := hklt)).symm
  unfold lEnumFrameOut; dsimp only
  rw [hdrop, List.flatMap_cons, List.append_assoc]
  congr 1
  by_cases hnext : k + 1 < (leftEdgesFrom S sentinel y).length
  · rw [ite_eq_left hnext]
  · rw [ite_eq_right hnext]
    have hnil : (leftEdgesFrom S sentinel y).drop (k + 1) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hnil, List.flatMap_nil, List.nil_append]
    have hpar_anc : T.IsAncestor stop (T.parent y) := T.isAncestor_parent_of_strict hanc hne
    have hdp_y := T.depth_parent y (by rwa [leftEnumTree_root])
    have hpar_eq : T.parent y = (D.edge y hns).dst := leftEnumTree_parent_nonSink hno D hns
    have hwt_y := lWeight_nonSink hno D hns
    by_cases hps : T.parent y = stop
    · rw [ite_eq_left hps]
      have h0 : (leftEnumTree hno (csrLeftDefault S sentinel)).depth y -
          (leftEnumTree hno (csrLeftDefault S sentinel)).depth stop - 1 = 0 := by
        change T.depth y - T.depth stop - 1 = 0; rw [← hps]; omega
      rw [h0, chainToAnc_zero]; rfl
    · rw [ite_eq_right hps]
      have hd_gt : T.depth stop < T.depth (T.parent y) := by
        have hle := hpar_anc.1
        by_contra hge
        have heq : T.depth (T.parent y) = T.depth stop := by omega
        have h2 := hpar_anc.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2
        exact hps h2
      have hsub1 : T.depth y - T.depth stop - 1 =
          (T.depth (T.parent y) - T.depth stop - 1) + 1 := by omega
      rw [hsub1, chainToAnc_succ, List.flatMap_cons]
      have har0 : hy + (lWeight D y - lWeight D (T.parent y)) =
          hy + (D.edge y hns).label.length := by rw [hpar_eq, hwt_y]; omega
      rw [har0]
      congr 1
      have hmem_anc : ∀ (j : ℕ) (y₀ z : Fin (numNodes S sentinel)),
          z ∈ chainToAnc T j y₀ → T.IsAncestor z y₀ := by
        intro j; induction j with
        | zero => intro _ _ hz; simp [chainToAnc_zero] at hz
        | succ j ihj =>
          intro y₀ z hz
          rw [chainToAnc_succ] at hz
          rcases List.mem_cons.mp hz with rfl | htl
          · exact T.isAncestor_refl z
          · exact T.isAncestor_trans (ihj _ _ htl) (T.isAncestor_parent y₀)
      refine List.flatMap_congr fun z hz => ?_
      have hanc_z : T.IsAncestor z (T.parent y) :=
        T.isAncestor_trans (hmem_anc _ _ _ hz) (T.isAncestor_parent _)
      have hle_z := (lWeight_weaklyIncreasing hno D).ancestor_le hanc_z
      have harz : hy + (lWeight D y - lWeight D z) =
          hy + (D.edge y hns).label.length + (lWeight D (T.parent y) - lWeight D z) := by
        rw [hpar_eq] at hle_z ⊢; rw [hwt_y]; omega
      rw [harz]

/-- Abstract 4-mode enumerator state (`done`, `unique`, `pending`, `active`). -/
inductive EnumModelState (S : List ℕ) (sentinel : ℕ) where
  | done
  | unique (p₀ : ℕ)
  | pending (u : Fin (numNodes S sentinel)) (h : ℕ)
  | active
      (rStk : List (EnumFrame (numNodes S sentinel)))
      (lStk : List (EnumFrame (numNodes S sentinel)))

/-- Semantic list of all remaining unyielded contextual occurrences for `st`. -/
@[expose] def EnumModelState.remOut {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (m lam : ℕ) :
    EnumModelState S sentinel → List ℕ
  | .done => []
  | .unique p₀ => [p₀]
  | .pending u h => rightOut S sentinel m lam (lam + 1) u h
  | .active rStk lStk =>
      lStk.flatMap (lEnumFrameOut hno lam) ++ rStk.flatMap (rEnumFrameOut hno m lam)

theorem EnumModelState.remOut_done {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (m lam : ℕ) :
    EnumModelState.remOut hno m lam .done = [] := rfl

theorem EnumModelState.remOut_unique {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (m lam p₀ : ℕ) :
    EnumModelState.remOut hno m lam (.unique p₀) = [p₀] := rfl

theorem EnumModelState.remOut_pending {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (m lam : ℕ) (u : Fin (numNodes S sentinel)) (h : ℕ) :
    EnumModelState.remOut hno m lam (.pending u h) = rightOut S sentinel m lam (lam + 1) u h := rfl

theorem EnumModelState.remOut_active {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (m lam : ℕ)
    (rStk lStk : List (EnumFrame (numNodes S sentinel))) :
    EnumModelState.remOut hno m lam (.active rStk lStk) =
      lStk.flatMap (lEnumFrameOut hno lam) ++ rStk.flatMap (rEnumFrameOut hno m lam) := rfl

/-- Validity invariant for `EnumModelState`. -/
@[expose] def EnumModelState.Valid {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (P : List ℕ) (lam : ℕ) : EnumModelState S sentinel → Prop
  | .done => True
  | .unique p₀ => p₀ ≤ S.length
  | .pending u h => RightInv S sentinel P u h
  | .active rStk lStk =>
      EnumStackOrdered P.length (P.length + lam) rStk ∧
      (∀ f ∈ rStk, RightFrameValid hno P lam f) ∧
      EnumStackOrdered 0 lam lStk ∧
      (∀ f ∈ lStk, LeftFrameValid hno P lam f)

/-- Flat RAM representation of a 5-word-per-frame enumerator stack (`stk` stored top-last). -/
def EnumStackRep {V : ℕ} (startFn : ℕ → ℕ) (stkBase : ℕ)
    (stk : List (EnumFrame V)) (mem : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < stk.length),
    let f := stk[stk.length - 1 - i]'(by omega)
    mem (stkBase + 5 * i) = f.1.val ∧
    mem (stkBase + 5 * i + 1) = f.2.1 ∧
    mem (stkBase + 5 * i + 2) = startFn f.1.val + f.2.2.1 ∧
    mem (stkBase + 5 * i + 3) = startFn (f.1.val + 1) ∧
    mem (stkBase + 5 * i + 4) = f.2.2.2.1.val

theorem enumStackRep_nil {V : ℕ} (startFn : ℕ → ℕ) (stkBase : ℕ) (mem : ℕ → ℕ) :
    EnumStackRep (V := V) startFn stkBase [] mem :=
  fun _ hi => by simp at hi

theorem enumStackRep_congr {V : ℕ} {startFn : ℕ → ℕ} {stkBase : ℕ}
    {stk : List (EnumFrame V)} {mem₁ mem₂ : ℕ → ℕ}
    (h : EnumStackRep startFn stkBase stk mem₁)
    (heq : ∀ a, stkBase ≤ a → a < stkBase + 5 * stk.length → mem₂ a = mem₁ a) :
    EnumStackRep startFn stkBase stk mem₂ := by
  intro i hi
  have hi' := h i hi
  exact ⟨(heq _ (by omega) (by omega)).trans hi'.1,
    (heq _ (by omega) (by omega)).trans hi'.2.1,
    (heq _ (by omega) (by omega)).trans hi'.2.2.1,
    (heq _ (by omega) (by omega)).trans hi'.2.2.2.1,
    (heq _ (by omega) (by omega)).trans hi'.2.2.2.2⟩

theorem enumStackRep_top {V : ℕ} {startFn : ℕ → ℕ} {stkBase : ℕ}
    {f : EnumFrame V} {rest : List (EnumFrame V)} {mem : ℕ → ℕ}
    (h : EnumStackRep startFn stkBase (f :: rest) mem) :
    mem (stkBase + 5 * rest.length) = f.1.val ∧
    mem (stkBase + 5 * rest.length + 1) = f.2.1 ∧
    mem (stkBase + 5 * rest.length + 2) = startFn f.1.val + f.2.2.1 ∧
    mem (stkBase + 5 * rest.length + 3) = startFn (f.1.val + 1) ∧
    mem (stkBase + 5 * rest.length + 4) = f.2.2.2.1.val := by
  have hi := h rest.length (by simp)
  simpa [Nat.sub_self] using hi

theorem enumStackRep_pop {V : ℕ} {startFn : ℕ → ℕ} {stkBase : ℕ}
    {f : EnumFrame V} {rest : List (EnumFrame V)} {mem : ℕ → ℕ}
    (h : EnumStackRep startFn stkBase (f :: rest) mem) :
    EnumStackRep startFn stkBase rest mem := by
  intro i hi
  have hi' := h i (by simp; omega)
  have hget : (f :: rest)[(f :: rest).length - 1 - i]'(by simp) =
      rest[rest.length - 1 - i]'(by omega) := by
    have hidx : (f :: rest).length - 1 - i = (rest.length - 1 - i) + 1 := by simp; omega
    simp only [hidx, List.getElem_cons_succ]
  simpa only [hget] using hi'

theorem enumStackRep_push {V : ℕ} {startFn : ℕ → ℕ} {stkBase : ℕ}
    {f : EnumFrame V} {rest : List (EnumFrame V)} {mem₁ mem₂ : ℕ → ℕ}
    (hrest : EnumStackRep startFn stkBase rest mem₁)
    (heq : ∀ a, stkBase ≤ a → a < stkBase + 5 * rest.length → mem₂ a = mem₁ a)
    (h0 : mem₂ (stkBase + 5 * rest.length) = f.1.val)
    (h1 : mem₂ (stkBase + 5 * rest.length + 1) = f.2.1)
    (h2 : mem₂ (stkBase + 5 * rest.length + 2) = startFn f.1.val + f.2.2.1)
    (h3 : mem₂ (stkBase + 5 * rest.length + 3) = startFn (f.1.val + 1))
    (h4 : mem₂ (stkBase + 5 * rest.length + 4) = f.2.2.2.1.val) :
    EnumStackRep startFn stkBase (f :: rest) mem₂ := by
  intro i hi
  simp only [List.length_cons] at hi
  by_cases htop : i = rest.length
  · subst htop; simpa [Nat.sub_self] using ⟨h0, h1, h2, h3, h4⟩
  · have hilt : i < rest.length := by omega
    have hget : (f :: rest)[(f :: rest).length - 1 - i]'(by simp) =
        rest[rest.length - 1 - i]'(by omega) := by
      have hidx : (f :: rest).length - 1 - i = (rest.length - 1 - i) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ]
    simpa only [hget] using enumStackRep_congr hrest heq i hilt

/-- Flat RAM representation of the persistent `10 * lam + 32`-word enumerator state buffer at
`[statePtr, statePtr + enumStateSize lam)`. -/
structure EnumStateRep {S : List ℕ} {sentinel : ℕ} (m lam statePtr : ℕ)
    (st : EnumModelState S sentinel) (mem : ℕ → ℕ) : Prop where
  lam_rep : mem (statePtr + 3) = lam
  tgt_rep : mem (statePtr + 4) = m + lam
  rsb_rep : mem (statePtr + 7) = statePtr + 16
  lsb_rep : mem (statePtr + 8) = statePtr + 16 + 5 * lam + 8
  mode_rep : match st with
    | .done => mem statePtr = 0
    | .unique p₀ => mem statePtr = 1 ∧ mem (statePtr + 1) = p₀
    | .pending u h =>
        mem statePtr = 2 ∧ mem (statePtr + 1) = u.val ∧ mem (statePtr + 2) = h ∧
        mem (statePtr + 5) = 0 ∧ mem (statePtr + 6) = 0
    | .active rStk lStk =>
        mem statePtr = 3 ∧
        mem (statePtr + 5) = rStk.length ∧ mem (statePtr + 6) = lStk.length ∧
        EnumStackRep (rCsrStart S sentinel) (statePtr + 16) rStk mem ∧
        EnumStackRep (lCsrStart S sentinel) (statePtr + 16 + 5 * lam + 8) lStk mem

theorem EnumStateRep.congr {S : List ℕ} {sentinel m lam statePtr : ℕ}
    {st : EnumModelState S sentinel} {mem₁ mem₂ : ℕ → ℕ}
    (h : EnumStateRep m lam statePtr st mem₁)
    (hr_le : match st with | .active rStk _ => rStk.length ≤ lam | _ => True)
    (hl_le : match st with | .active _ lStk => lStk.length ≤ lam | _ => True)
    (heq : ∀ a, statePtr ≤ a → a < statePtr + enumStateSize lam → mem₂ a = mem₁ a) :
    EnumStateRep m lam statePtr st mem₂ := by
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  refine ⟨(heq _ (by omega) (by omega)).trans h.lam_rep,
    (heq _ (by omega) (by omega)).trans h.tgt_rep,
    (heq _ (by omega) (by omega)).trans h.rsb_rep,
    (heq _ (by omega) (by omega)).trans h.lsb_rep, ?_⟩
  cases st with
  | done => exact (heq _ (by omega) (by omega)).trans h.mode_rep
  | unique p₀ =>
    exact ⟨(heq _ (by omega) (by omega)).trans h.mode_rep.1,
      (heq _ (by omega) (by omega)).trans h.mode_rep.2⟩
  | pending u h' =>
    have hm := h.mode_rep
    exact ⟨(heq _ (by omega) (by omega)).trans hm.1,
      (heq _ (by omega) (by omega)).trans hm.2.1,
      (heq _ (by omega) (by omega)).trans hm.2.2.1,
      (heq _ (by omega) (by omega)).trans hm.2.2.2.1,
      (heq _ (by omega) (by omega)).trans hm.2.2.2.2⟩
  | active rStk lStk =>
    have hm := h.mode_rep
    dsimp only at hr_le hl_le
    exact ⟨(heq _ (by omega) (by omega)).trans hm.1,
      (heq _ (by omega) (by omega)).trans hm.2.1,
      (heq _ (by omega) (by omega)).trans hm.2.2.1,
      enumStackRep_congr hm.2.2.2.1 (fun a ha1 ha2 => heq a (by omega) (by omega)),
      enumStackRep_congr hm.2.2.2.2 (fun a ha1 ha2 => heq a (by omega) (by omega))⟩

/-! ## Section 3: Embedded callers (`callSearchEnum`, `callWA`) and `enumInitCode` -/

private def embedSearchE : Fin 920 → Fin 1200 := fun i => ⟨40 + i.val, by omega⟩

private theorem embedSearchE_inj : Function.Injective embedSearchE := by
  intro i j h; apply Fin.ext
  have := congrArg Fin.val h; dsimp [embedSearchE] at this; omega

/-- Register embedding of `WeightedAncestor.queryCode w` (`Fin 1120`) inside `Fin 1200`. -/
def embedWA : Fin 1120 → Fin 1200 := fun i => ⟨40 + i.val, by omega⟩

theorem embedWA_inj : Function.Injective embedWA := by
  intro i j h; apply Fin.ext
  have := congrArg Fin.val h; dsimp [embedWA] at this; omega

/-- Embedded caller invoking Theorem 3's `WeightedAncestor.queryCode w` using `(erWaBase, erWaNode,
erWaTarget)` and capturing `ans` into `erWaAns`. -/
def callWA (w : ℕ) : Code .standard 1200 :=
  .seq
    (.seq (.op (.copy (embedWA WeightedAncestor.Reg.base) erWaBase)) <|
     .seq (.op (.copy (embedWA WeightedAncestor.Reg.node) erWaNode)) <|
     .op (.copy (embedWA WeightedAncestor.Reg.target) erWaTarget)) <|
  .seq ((WeightedAncestor.queryCode w).rename embedWA) <|
  .op (.copy erWaAns (embedWA WeightedAncestor.Reg.ans))

/-- Specification of `callWA w` preserving all memory and all low registers `< 40` except
`erWaAns`. -/
theorem callWA_spec {w n waBase t : ℕ} (hw : 4 ≤ w)
    {T : RootedTree n} {wt : Fin n → ℕ}
    (hmono : T.WeaklyIncreasing wt) (hwt_fit : ∀ v : Fin n, Fits w (wt v))
    (S : WeightedAncestor.Structure w T wt (by omega))
    (u : Fin n) (ht : Fits w t) (harena : Fits w (waBase + S.span))
    {x : Data 1200}
    (hxb : x.regs erWaBase = waBase) (hxn : x.regs erWaNode = u.val)
    (hxt : x.regs erWaTarget = t) (hrep : S.Rep waBase x.mem) :
    ∃ y, ExecWithin w (callWA w) x y
        (13000105 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 1200, r.val < 40 → r ≠ erWaAns → y.regs r = x.regs r) ∧
      (match T.weightedAncestor wt u t with
       | some a => y.regs erWaAns = a.val
       | none => True) := by
  let x₁ := x.set (embedWA WeightedAncestor.Reg.base) waBase
  let x₂ := x₁.set (embedWA WeightedAncestor.Reg.node) u.val
  let x₃ := x₂.set (embedWA WeightedAncestor.Reg.target) t
  have hex_in : ExecWithin (B := .standard) w
      (.seq (.op (.copy (embedWA WeightedAncestor.Reg.base) erWaBase)) <|
       .seq (.op (.copy (embedWA WeightedAncestor.Reg.node) erWaNode)) <|
       .op (.copy (embedWA WeightedAncestor.Reg.target) erWaTarget)) x x₃ 3 := by
    have h1 : ExecWithin (B := .standard) w
        (.op (.copy (embedWA WeightedAncestor.Reg.base) erWaBase)) x x₁ 1 := by
      simpa [x₁, hxb] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedWA WeightedAncestor.Reg.base)
          (s := erWaBase) (x := x)
    have h2 : ExecWithin (B := .standard) w
        (.op (.copy (embedWA WeightedAncestor.Reg.node) erWaNode)) x₁ x₂ 1 := by
      have hne : erWaNode ≠ embedWA WeightedAncestor.Reg.base := by decide
      simpa [x₂, x₁, Data.set_regs, Function.update_of_ne hne, hxn] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedWA WeightedAncestor.Reg.node)
          (s := erWaNode) (x := x₁)
    have h3 : ExecWithin (B := .standard) w
        (.op (.copy (embedWA WeightedAncestor.Reg.target) erWaTarget)) x₂ x₃ 1 := by
      have hne1 : erWaTarget ≠ embedWA WeightedAncestor.Reg.node := by decide
      have hne2 : erWaTarget ≠ embedWA WeightedAncestor.Reg.base := by decide
      simpa [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, hxt] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedWA WeightedAncestor.Reg.target)
          (s := erWaTarget) (x := x₂)
    exact h1.seq (h2.seq h3)
  let subIn : Data 1120 := ⟨x₃.regs ∘ embedWA, x₃.mem⟩
  have hsb : subIn.regs WeightedAncestor.Reg.base = waBase := by
    change x₃.regs (embedWA WeightedAncestor.Reg.base) = waBase
    have h1 : embedWA WeightedAncestor.Reg.base ≠ embedWA WeightedAncestor.Reg.target :=
      embedWA_inj.ne (by decide)
    have h2 : embedWA WeightedAncestor.Reg.base ≠ embedWA WeightedAncestor.Reg.node :=
      embedWA_inj.ne (by decide)
    simp [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
  have hsn : subIn.regs WeightedAncestor.Reg.node = u.val := by
    change x₃.regs (embedWA WeightedAncestor.Reg.node) = u.val
    have h1 : embedWA WeightedAncestor.Reg.node ≠ embedWA WeightedAncestor.Reg.target :=
      embedWA_inj.ne (by decide)
    simp [x₃, x₂, Data.set_regs, Function.update_of_ne h1]
  have hst : subIn.regs WeightedAncestor.Reg.target = t := by
    change x₃.regs (embedWA WeightedAncestor.Reg.target) = t
    simp [x₃, Data.set_regs]
  obtain ⟨subOut, hex_sub, hsub_m, _, _, _, hsub_res⟩ :=
    WeightedAncestor.queryCode_spec hw hmono hwt_fit S u ht harena hsb hsn hst hrep
  obtain ⟨x₄, hex_ren, hcomap, hx4_out⟩ :=
    ExecWithin.rename_post_of_exec embedWA_inj hex_sub
  have hx4_emb : ∀ i, x₄.regs (embedWA i) = subOut.regs i :=
    fun i => congrArg (fun d => d.regs i) hcomap
  have hx4_mem : x₄.mem = subOut.mem := congrArg Data.mem hcomap
  let y := x₄.set erWaAns (subOut.regs WeightedAncestor.Reg.ans)
  have hex_out : ExecWithin (B := .standard) w
      (.op (.copy erWaAns (embedWA WeightedAncestor.Reg.ans))) x₄ y 1 := by
    simpa [y, hx4_emb] using
      ExecWithin.copy (B := .standard) (w := w) (d := erWaAns)
        (s := embedWA WeightedAncestor.Reg.ans) (x := x₄)
  refine ⟨y, (hex_in.seq (hex_ren.seq hex_out)).mono (by omega),
    hx4_mem.trans hsub_m, fun r hr hne => ?_, ?_⟩
  · have hnot_emb : ∀ i : Fin 1120, embedWA i ≠ r := fun i h => by
      have := congrArg Fin.val h; dsimp [embedWA] at this; omega
    have h1 : y.regs r = x₄.regs r := by simp [y, Data.set_regs, Function.update_of_ne hne]
    have h2 : x₃.regs r = x.regs r := by
      simp only [x₃, x₂, x₁, Data.set_regs,
        Function.update_of_ne (hnot_emb _).symm]
    exact h1.trans ((hx4_out r hnot_emb).trans h2)
  · cases hwa : T.weightedAncestor wt u t with
    | none => trivial
    | some a =>
      rw [hwa] at hsub_res
      simp [y, Data.set_regs, hsub_res.2]

private def callSearchEnum (w : ℕ) : Code .standard 1200 :=
  .seq
    (.seq (.op (.load erScBase EnumReg.base)) <|
     .seq (.op (.load erTmp erScBase)) <|
     .seq (.op (.copy (embedSearchE SearchReg.base) erTmp)) <|
     .seq (.op (.copy (embedSearchE SearchReg.patPtr) EnumReg.patPtr)) <|
     .seq (.op (.copy (embedSearchE SearchReg.patLen) EnumReg.patLen)) <|
     .op (.copy (embedSearchE SearchReg.scratch) EnumReg.scratch)) <|
  .seq ((searchAndVerifyCode w).rename embedSearchE) <|
    (.seq (.op (.copy erTmp (embedSearchE SearchReg.found))) <|
     .seq (.op (.copy erU (embedSearchE SearchReg.locus))) <|
     .seq (.op (.copy erH (embedSearchE SearchReg.pathLen))) <|
     .seq (.op (.copy erTmp2 (embedSearchE SearchReg.isSink))) <|
     .op (.copy erTmp3 (embedSearchE SearchReg.uniquePos)))

private def initHeaderCode : Code .standard 1200 :=
  ram[
    erZero ← #0; erOne ← #1; erTwo ← #2; erThree ← #3; erRSp ← #8;
    erTmp4 ← EnumReg.statePtr + erThree; *erTmp4 ← EnumReg.lam;
    erTmp4 ← erTmp4 + erOne; erTargetR ← EnumReg.patLen + EnumReg.lam; *erTmp4 ← erTargetR;
    erTmp4 ← erTmp4 + erOne; *erTmp4 ← erZero;
    erTmp4 ← erTmp4 + erOne; *erTmp4 ← erZero;
    erTmp4 ← erTmp4 + erOne;
    erRStkBase ← EnumReg.statePtr + erRSp; erRStkBase ← erRStkBase + erRSp;
    *erTmp4 ← erRStkBase;
    erTmp4 ← erTmp4 + erOne;
    erLStkBase ← EnumReg.lam + EnumReg.lam;
    erLStkBase ← erLStkBase + erLStkBase;
    erLStkBase ← erLStkBase + EnumReg.lam;
    erLStkBase ← erRStkBase + erLStkBase;
    erLStkBase ← erLStkBase + erRSp;
    *erTmp4 ← erLStkBase
  ]

private def finishInitCode : Code .standard 1200 :=
  .branch (.eq erTmp erZero)
    (ram[ *EnumReg.statePtr ← erZero ])
    (.branch (.eq erTmp2 erOne)
      (ram[
        *EnumReg.statePtr ← erOne;
        erTmp4 ← EnumReg.statePtr + erOne; *erTmp4 ← erTmp3
      ])
      (ram[
        *EnumReg.statePtr ← erTwo;
        erTmp4 ← EnumReg.statePtr + erOne; *erTmp4 ← erU;
        erTmp4 ← erTmp4 + erOne; *erTmp4 ← erH
      ]))

/-- **`O(m)` worst-case preprocessing program** for Section 4 (`main.tex:480,565`): runs
`searchAndVerifyCode w` (zero weighted-ancestor queries) and initializes the `O(λ + 1)`-word
persistent enumerator state buffer at `EnumReg.statePtr`. -/
def enumInitCode (w : ℕ) : Code .standard 1200 :=
  .seq (callSearchEnum w) (.seq initHeaderCode finishInitCode)

private theorem fits_small_e {w k : ℕ} (hw : 4 ≤ w) (hk : k < 16) : Fits w k := by
  change k < 2 ^ w
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega

private theorem callSearchEnum_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w}
    (hPpos : 0 < P.length) (hPno : sentinel ∉ P) (hPfit : ∀ c ∈ P, Fits w c)
    (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    {baseAddr patPtr scratchAddr : ℕ}
    (hSfit_len : Fits w (P.length + S.length + 1))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hpat_arena : Fits w (patPtr + P.length))
    (hscr_arena : Fits w (scratchAddr + 5 * P.length + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ baseAddr)
    (hdisj_pat : patPtr + P.length ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ patPtr)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hxp : x.regs EnumReg.patPtr = patPtr)
    (hxm : x.regs EnumReg.patLen = P.length)
    (hxs : x.regs EnumReg.scratch = scratchAddr)
    (hrep : idx.Rep baseAddr x.mem)
    (hpat : ∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) :
    ∃ y, ExecWithin w (callSearchEnum w) x y (400700 * P.length + 212) ∧
      (∀ a, a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a → y.mem a = x.mem a) ∧
      (∀ r : Fin 1200, r ∈ ([EnumReg.base, EnumReg.statePtr, EnumReg.patPtr, EnumReg.patLen,
          EnumReg.lam, EnumReg.scratch] : List (Fin 1200)) → y.regs r = x.regs r) ∧
      (if occursPos S P = ∅ then y.regs erTmp = 0
       else y.regs erTmp = 1 ∧
         ∃ (u : Fin (numNodes S sentinel)) (h : ℕ),
           y.regs erU = u.val ∧ y.regs erH = h ∧ P.length ≤ h ∧
           (if u = sinkNode S sentinel then
              y.regs erTmp2 = 1 ∧ occursPos S P = {y.regs erTmp3}
            else
              y.regs erTmp2 = 0 ∧
              h ≤ (nodeLabel S sentinel u).length ∧
              P <+: suf (nodeLabel S sentinel u) h ∧
              occursPos S P = occursPos S (suf (nodeLabel S sentinel u) h) ∧
              endPos S (suf (nodeLabel S sentinel u) h) = endPos S (nodeLabel S sentinel u) ∧
              occursPos S P = (occursPos S (nodeLabel S sentinel u)).image
                (fun j => j + ((nodeLabel S sentinel u).length - h)))) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  set cdBase := SCDAWGIndex.cdawgBase S sentinel scBase
  have ⟨hsc_ge, hsc_le, hcd_ge, hcd_eq⟩ :
      baseAddr ≤ scBase ∧ scBase + idx.scdawg.span ≤ baseAddr + idx.span ∧
      scBase ≤ cdBase ∧ cdBase + idx.scdawg.cdawgIdx.span = scBase + idx.scdawg.span := by
    obtain ⟨he1, he2, he3, he4, he5, he6, he7, hesp⟩ := idx.layout_eqs baseAddr
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hssp⟩ :=
      idx.scdawg.layout_eqs scBase
    omega
  have hcd_arena : Fits w (cdBase + idx.scdawg.cdawgIdx.span) := hidx_arena.of_le (by omega)
  have hdisj_cd : cdBase + idx.scdawg.cdawgIdx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ cdBase := by
    rcases hdisj_idx with h | h <;> [left; right] <;> omega
  let x₀ := x.set erScBase scBase
  let x₁ := x₀.set erTmp cdBase
  let x₂ := x₁.set (embedSearchE SearchReg.base) cdBase
  let x₃ := x₂.set (embedSearchE SearchReg.patPtr) patPtr
  let x₄ := x₃.set (embedSearchE SearchReg.patLen) P.length
  let x₅ := x₄.set (embedSearchE SearchReg.scratch) scratchAddr
  have hex_in : ExecWithin (B := .standard) w
      (.seq (.op (.load erScBase EnumReg.base)) <|
       .seq (.op (.load erTmp erScBase)) <|
       .seq (.op (.copy (embedSearchE SearchReg.base) erTmp)) <|
       .seq (.op (.copy (embedSearchE SearchReg.patPtr) EnumReg.patPtr)) <|
       .seq (.op (.copy (embedSearchE SearchReg.patLen) EnumReg.patLen)) <|
       .op (.copy (embedSearchE SearchReg.scratch) EnumReg.scratch)) x x₅ 6 := by
    have h0 : ExecWithin (B := .standard) w (.op (.load erScBase EnumReg.base)) x x₀ 1 := by
      have hm0 := hrep.hdr0
      simpa [x₀, scBase, hxb, hm0] using
        ExecWithin.load (B := .standard) (w := w) (d := erScBase) (a := EnumReg.base) (x := x)
    have h1 : ExecWithin (B := .standard) w (.op (.load erTmp erScBase)) x₀ x₁ 1 := by
      have hm0 := hrep.scdawg_rep.hdr0
      simpa [x₁, x₀, cdBase, scBase, Data.set_regs, hm0] using
        ExecWithin.load (B := .standard) (w := w) (d := erTmp) (a := erScBase) (x := x₀)
    have h2 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearchE SearchReg.base) erTmp)) x₁ x₂ 1 := by
      simpa [x₂, x₁, Data.set_regs] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearchE SearchReg.base)
          (s := erTmp) (x := x₁)
    have h3 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearchE SearchReg.patPtr) EnumReg.patPtr)) x₂ x₃ 1 := by
      have hne1 : EnumReg.patPtr ≠ embedSearchE SearchReg.base := by decide
      have hne2 : EnumReg.patPtr ≠ erTmp := by decide
      have hne3 : EnumReg.patPtr ≠ erScBase := by decide
      simpa [x₃, x₂, x₁, x₀, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3, hxp] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearchE SearchReg.patPtr)
          (s := EnumReg.patPtr) (x := x₂)
    have h4 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearchE SearchReg.patLen) EnumReg.patLen)) x₃ x₄ 1 := by
      have hne1 : EnumReg.patLen ≠ embedSearchE SearchReg.patPtr := by decide
      have hne2 : EnumReg.patLen ≠ embedSearchE SearchReg.base := by decide
      have hne3 : EnumReg.patLen ≠ erTmp := by decide
      have hne4 : EnumReg.patLen ≠ erScBase := by decide
      simpa [x₄, x₃, x₂, x₁, x₀, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3,
        Function.update_of_ne hne4, hxm] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearchE SearchReg.patLen)
          (s := EnumReg.patLen) (x := x₃)
    have h5 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearchE SearchReg.scratch) EnumReg.scratch)) x₄ x₅ 1 := by
      have hne1 : EnumReg.scratch ≠ embedSearchE SearchReg.patLen := by decide
      have hne2 : EnumReg.scratch ≠ embedSearchE SearchReg.patPtr := by decide
      have hne3 : EnumReg.scratch ≠ embedSearchE SearchReg.base := by decide
      have hne4 : EnumReg.scratch ≠ erTmp := by decide
      have hne5 : EnumReg.scratch ≠ erScBase := by decide
      simpa [x₅, x₄, x₃, x₂, x₁, x₀, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3,
        Function.update_of_ne hne4, Function.update_of_ne hne5, hxs] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearchE SearchReg.scratch)
          (s := EnumReg.scratch) (x := x₄)
    exact h0.seq (h1.seq (h2.seq (h3.seq (h4.seq h5))))
  let subIn : Data 920 := ⟨x₅.regs ∘ embedSearchE, x₅.mem⟩
  have hsub_b : subIn.regs SearchReg.base = cdBase := by
    change x₅.regs (embedSearchE SearchReg.base) = cdBase
    have h1 : embedSearchE SearchReg.base ≠ embedSearchE SearchReg.scratch :=
      embedSearchE_inj.ne (by decide)
    have h2 : embedSearchE SearchReg.base ≠ embedSearchE SearchReg.patLen :=
      embedSearchE_inj.ne (by decide)
    have h3 : embedSearchE SearchReg.base ≠ embedSearchE SearchReg.patPtr :=
      embedSearchE_inj.ne (by decide)
    simp [x₅, x₄, x₃, x₂, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3]
  have hsub_p : subIn.regs SearchReg.patPtr = patPtr := by
    change x₅.regs (embedSearchE SearchReg.patPtr) = patPtr
    have h1 : embedSearchE SearchReg.patPtr ≠ embedSearchE SearchReg.scratch :=
      embedSearchE_inj.ne (by decide)
    have h2 : embedSearchE SearchReg.patPtr ≠ embedSearchE SearchReg.patLen :=
      embedSearchE_inj.ne (by decide)
    simp [x₅, x₄, x₃, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
  have hsub_m : subIn.regs SearchReg.patLen = P.length := by
    change x₅.regs (embedSearchE SearchReg.patLen) = P.length
    have h1 : embedSearchE SearchReg.patLen ≠ embedSearchE SearchReg.scratch :=
      embedSearchE_inj.ne (by decide)
    simp [x₅, x₄, Data.set_regs, Function.update_of_ne h1]
  have hsub_s : subIn.regs SearchReg.scratch = scratchAddr := by
    change x₅.regs (embedSearchE SearchReg.scratch) = scratchAddr
    simp [x₅, Data.set_regs]
  obtain ⟨subOut, hex_sub, hsub_mem, _, _, _, _, hsub_res⟩ :=
    searchAndVerifyCode_spec hw hPpos hPno hPfit idx.scdawg.cdawgIdx hSfit_len hcd_arena
      hpat_arena hscr_arena hdisj_cd hdisj_pat hsub_b hsub_p hsub_m hsub_s
      hrep.scdawg_rep.cdawg_rep hpat
  obtain ⟨x₆, hex_ren, hcomap, hx6_out⟩ :=
    ExecWithin.rename_post_of_exec embedSearchE_inj hex_sub
  have hx6_emb : ∀ i, x₆.regs (embedSearchE i) = subOut.regs i :=
    fun i => congrArg (fun d => d.regs i) hcomap
  have hx6_mem : x₆.mem = subOut.mem := congrArg Data.mem hcomap
  let y₁ := x₆.set erTmp (subOut.regs SearchReg.found)
  let y₂ := y₁.set erU (subOut.regs SearchReg.locus)
  let y₃ := y₂.set erH (subOut.regs SearchReg.pathLen)
  let y₄ := y₃.set erTmp2 (subOut.regs SearchReg.isSink)
  let y₅ := y₄.set erTmp3 (subOut.regs SearchReg.uniquePos)
  have hex_out : ExecWithin (B := .standard) w
      (.seq (.op (.copy erTmp (embedSearchE SearchReg.found))) <|
       .seq (.op (.copy erU (embedSearchE SearchReg.locus))) <|
       .seq (.op (.copy erH (embedSearchE SearchReg.pathLen))) <|
       .seq (.op (.copy erTmp2 (embedSearchE SearchReg.isSink))) <|
       .op (.copy erTmp3 (embedSearchE SearchReg.uniquePos))) x₆ y₅ 5 := by
    have h1 : ExecWithin (B := .standard) w
        (.op (.copy erTmp (embedSearchE SearchReg.found))) x₆ y₁ 1 := by
      simpa [y₁, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := erTmp)
          (s := embedSearchE SearchReg.found) (x := x₆)
    have h2 : ExecWithin (B := .standard) w
        (.op (.copy erU (embedSearchE SearchReg.locus))) y₁ y₂ 1 := by
      have hne : embedSearchE SearchReg.locus ≠ erTmp := by decide
      simpa [y₂, y₁, Data.set_regs, Function.update_of_ne hne, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := erU)
          (s := embedSearchE SearchReg.locus) (x := y₁)
    have h3 : ExecWithin (B := .standard) w
        (.op (.copy erH (embedSearchE SearchReg.pathLen))) y₂ y₃ 1 := by
      have hne1 : embedSearchE SearchReg.pathLen ≠ erU := by decide
      have hne2 : embedSearchE SearchReg.pathLen ≠ erTmp := by decide
      simpa [y₃, y₂, y₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := erH)
          (s := embedSearchE SearchReg.pathLen) (x := y₂)
    have h4 : ExecWithin (B := .standard) w
        (.op (.copy erTmp2 (embedSearchE SearchReg.isSink))) y₃ y₄ 1 := by
      have hne1 : embedSearchE SearchReg.isSink ≠ erH := by decide
      have hne2 : embedSearchE SearchReg.isSink ≠ erU := by decide
      have hne3 : embedSearchE SearchReg.isSink ≠ erTmp := by decide
      simpa [y₄, y₃, y₂, y₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := erTmp2)
          (s := embedSearchE SearchReg.isSink) (x := y₃)
    have h5 : ExecWithin (B := .standard) w
        (.op (.copy erTmp3 (embedSearchE SearchReg.uniquePos))) y₄ y₅ 1 := by
      have hne1 : embedSearchE SearchReg.uniquePos ≠ erTmp2 := by decide
      have hne2 : embedSearchE SearchReg.uniquePos ≠ erH := by decide
      have hne3 : embedSearchE SearchReg.uniquePos ≠ erU := by decide
      have hne4 : embedSearchE SearchReg.uniquePos ≠ erTmp := by decide
      simpa [y₅, y₄, y₃, y₂, y₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3,
        Function.update_of_ne hne4, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := erTmp3)
          (s := embedSearchE SearchReg.uniquePos) (x := y₄)
    exact h1.seq (h2.seq (h3.seq (h4.seq h5)))
  refine ⟨y₅, (hex_in.seq (hex_ren.seq hex_out)).mono (by omega),
    fun a ha => (congrFun hx6_mem a).trans (hsub_mem a ha), fun r hr => ?_, ?_⟩
  · have hlt : r.val < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hnot_emb : ∀ i : Fin 920, embedSearchE i ≠ r := fun i h => by
      have := congrArg Fin.val h; dsimp [embedSearchE] at this; omega
    have h1 : y₅.regs r = x₆.regs r := by
      simp only [y₅, y₄, y₃, y₂, y₁, Data.set_regs,
        Function.update_of_ne (by intro h; subst h; exact absurd hlt (by decide) : r ≠ erTmp3),
        Function.update_of_ne (by intro h; subst h; exact absurd hlt (by decide) : r ≠ erTmp2),
        Function.update_of_ne (by intro h; subst h; exact absurd hlt (by decide) : r ≠ erH),
        Function.update_of_ne (by intro h; subst h; exact absurd hlt (by decide) : r ≠ erU),
        Function.update_of_ne (by intro h; subst h; exact absurd hlt (by decide) : r ≠ erTmp)]
    have h2 : x₅.regs r = x.regs r := by
      simp only [x₅, x₄, x₃, x₂, x₁, x₀, Data.set_regs,
        Function.update_of_ne (hnot_emb _).symm,
        Function.update_of_ne (by intro h; subst h; exact absurd hlt (by decide) : r ≠ erTmp),
        Function.update_of_ne (by intro h; subst h; exact absurd hlt (by decide) : r ≠ erScBase)]
    exact h1.trans ((hx6_out r hnot_emb).trans h2)
  · have hf : y₅.regs erTmp = subOut.regs SearchReg.found := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs, erTmp, erU, erH, erTmp2, erTmp3]
    have hu : y₅.regs erU = subOut.regs SearchReg.locus := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs, erU, erH, erTmp2, erTmp3]
    have hh : y₅.regs erH = subOut.regs SearchReg.pathLen := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs, erH, erTmp2, erTmp3]
    have his : y₅.regs erTmp2 = subOut.regs SearchReg.isSink := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs, erTmp2, erTmp3]
    have hup : y₅.regs erTmp3 = subOut.regs SearchReg.uniquePos := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs]
    simpa only [hf, hu, hh, his, hup] using hsub_res

private theorem initHeaderCode_spec {w : ℕ} (hw : 4 ≤ w)
    {statePtr m lam : ℕ}
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (htgt_fit : Fits w (m + lam))
    {x : Data 1200}
    (hxst : x.regs EnumReg.statePtr = statePtr)
    (hxm : x.regs EnumReg.patLen = m)
    (hxlam : x.regs EnumReg.lam = lam) :
    ∃ x₁, ExecWithin (B := .standard) w initHeaderCode x x₁ 26 ∧
      (∀ a, a < statePtr + 3 ∨ statePtr + 9 ≤ a → x₁.mem a = x.mem a) ∧
      x₁.mem (statePtr + 3) = lam ∧
      x₁.mem (statePtr + 4) = m + lam ∧
      x₁.mem (statePtr + 5) = 0 ∧
      x₁.mem (statePtr + 6) = 0 ∧
      x₁.mem (statePtr + 7) = statePtr + 16 ∧
      x₁.mem (statePtr + 8) = statePtr + 16 + 5 * lam + 8 ∧
      x₁.regs erZero = 0 ∧ x₁.regs erOne = 1 ∧ x₁.regs erTwo = 2 ∧
      (∀ r : Fin 1200, r ∉ ([erZero, erOne, erTwo, erThree, erRSp, erTmp4, erTargetR,
          erRStkBase, erLStkBase] : List (Fin 1200)) → x₁.regs r = x.regs r) := by
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hf1 : Fits w 1 := fits_small_e hw (by omega)
  have hf2 : Fits w 2 := fits_small_e hw (by omega)
  have hf3 : Fits w 3 := fits_small_e hw (by omega)
  have hf8 : Fits w 8 := fits_small_e hw (by omega)
  have hf_s3 : Fits w (statePtr + 3) := hst_arena.of_le (by omega)
  have hf_s4 : Fits w (statePtr + 3 + 1) := hst_arena.of_le (by omega)
  have hf_s5 : Fits w (statePtr + 3 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_s6 : Fits w (statePtr + 3 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_s7 : Fits w (statePtr + 3 + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_s8 : Fits w (statePtr + 3 + 1 + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_r8 : Fits w (statePtr + 8) := hst_arena.of_le (by omega)
  have hf_r16 : Fits w (statePtr + 8 + 8) := hst_arena.of_le (by omega)
  have hf_2l : Fits w (lam + lam) := hst_arena.of_le (by omega)
  have hf_4l : Fits w (lam + lam + (lam + lam)) := hst_arena.of_le (by omega)
  have hf_5l : Fits w (lam + lam + (lam + lam) + lam) := hst_arena.of_le (by omega)
  have hf_l0 : Fits w (statePtr + 8 + 8 + (lam + lam + (lam + lam) + lam)) :=
    hst_arena.of_le (by omega)
  have hf_l8 : Fits w (statePtr + 8 + 8 + (lam + lam + (lam + lam) + lam) + 8) :=
    hst_arena.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold initHeaderCode
  wram_exec [fits_zero w, hf1, hf2, hf3, hf8, hxst, hf_s3, hxlam, hf_s4, hxm, htgt_fit,
    hf_s5, hf_s6, hf_s7, hf_r8, hf_r16, hf_s8, hf_2l, hf_4l, hf_5l, hf_l0, hf_l8]
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, by wram_simp, by wram_simp,
    fun r hr => ?_⟩
  · simp only [Data.write, Data.set,
      Function.update_of_ne (by omega : a ≠ statePtr + 3 + 1 + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ statePtr + 3 + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ statePtr + 3 + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ statePtr + 3 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ statePtr + 3 + 1),
      Function.update_of_ne (by omega : a ≠ statePtr + 3)]
  · simp only [Data.write, Data.set,
      Function.update_of_ne (by omega : statePtr + 3 ≠ statePtr + 3 + 1 + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : statePtr + 3 ≠ statePtr + 3 + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : statePtr + 3 ≠ statePtr + 3 + 1 + 1 + 1),
      Function.update_of_ne (by omega : statePtr + 3 ≠ statePtr + 3 + 1 + 1),
      Function.update_of_ne (by omega : statePtr + 3 ≠ statePtr + 3 + 1),
      Function.update_self]
  · have h4 : statePtr + 4 = statePtr + 3 + 1 := by omega
    rw [h4]
    simp only [Data.write, Data.set,
      Function.update_of_ne
        (by omega : statePtr + 3 + 1 ≠ statePtr + 3 + 1 + 1 + 1 + 1 + 1),
      Function.update_of_ne
        (by omega : statePtr + 3 + 1 ≠ statePtr + 3 + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : statePtr + 3 + 1 ≠ statePtr + 3 + 1 + 1 + 1),
      Function.update_of_ne (by omega : statePtr + 3 + 1 ≠ statePtr + 3 + 1 + 1),
      Function.update_self]
  · have h5 : statePtr + 5 = statePtr + 3 + 1 + 1 := by omega
    rw [h5]
    simp only [Data.write, Data.set,
      Function.update_of_ne
        (by omega : statePtr + 3 + 1 + 1 ≠ statePtr + 3 + 1 + 1 + 1 + 1 + 1),
      Function.update_of_ne
        (by omega : statePtr + 3 + 1 + 1 ≠ statePtr + 3 + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : statePtr + 3 + 1 + 1 ≠ statePtr + 3 + 1 + 1 + 1),
      Function.update_self]
  · have h6 : statePtr + 6 = statePtr + 3 + 1 + 1 + 1 := by omega
    rw [h6]
    simp only [Data.write, Data.set,
      Function.update_of_ne
        (by omega : statePtr + 3 + 1 + 1 + 1 ≠ statePtr + 3 + 1 + 1 + 1 + 1 + 1),
      Function.update_of_ne
        (by omega : statePtr + 3 + 1 + 1 + 1 ≠ statePtr + 3 + 1 + 1 + 1 + 1),
      Function.update_self]
  · have h7 : statePtr + 7 = statePtr + 3 + 1 + 1 + 1 + 1 := by omega
    rw [h7]
    simp only [Data.write, Data.set,
      Function.update_of_ne
        (by omega : statePtr + 3 + 1 + 1 + 1 + 1 ≠ statePtr + 3 + 1 + 1 + 1 + 1 + 1),
      Function.update_self]
  · have h8 : statePtr + 8 = statePtr + 3 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h8]; simp only [Data.write, Data.set, Function.update_self]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
      Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
      Function.update_of_ne hr.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1,
      Function.update_of_ne hr.2.2.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.2.2.1,
      Function.update_of_ne hr.2.2.2.2.2.2.2.2]

/-- **`O(m)` preprocessing specification for `enumInitCode w`** (`main.tex:480,565`): executes in
`≤ 400700 * P.length + 260` standard Word-RAM instructions (zero weighted-ancestor queries),
modifies ONLY `[scratchAddr, scratchAddr + 5 * P.length + 16)` and
`[statePtr, statePtr + enumStateSize lam)`, preserves all caller input registers, and produces a
valid initial `EnumModelState` whose `remOut` solves `SolvesContextualPM` for
`(S ++ [sentinel], P, sentinel, lam)`. -/
theorem enumInitCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w}
    (hPpos : 0 < P.length) (hPno : sentinel ∉ P) (hPfit : ∀ c ∈ P, Fits w c)
    (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    {baseAddr statePtr patPtr scratchAddr : ℕ}
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hpat_arena : Fits w (patPtr + P.length))
    (hscr_arena : Fits w (scratchAddr + 5 * P.length + 16))
    (hdisj_is : baseAddr + idx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ baseAddr)
    (hdisj_ps : patPtr + P.length ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ patPtr)
    (hdisj_ist : baseAddr + idx.span ≤ statePtr ∨ statePtr + enumStateSize lam ≤ baseAddr)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hxst : x.regs EnumReg.statePtr = statePtr)
    (hxp : x.regs EnumReg.patPtr = patPtr)
    (hxm : x.regs EnumReg.patLen = P.length)
    (hxlam : x.regs EnumReg.lam = lam)
    (hxs : x.regs EnumReg.scratch = scratchAddr)
    (hrep : idx.Rep baseAddr x.mem)
    (hpat : ∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) :
    ∃ (y : Data 1200) (st : EnumModelState S sentinel),
      ExecWithin w (enumInitCode w) x y (400700 * P.length + 260) ∧
      (∀ a, (a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a) →
        (a < statePtr ∨ statePtr + enumStateSize lam ≤ a) → y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      EnumStateRep P.length lam statePtr st y.mem ∧
      st.Valid hno P lam ∧
      SolvesContextualPM (S ++ [sentinel]) P sentinel lam (st.remOut hno P.length lam) ∧
      (st.remOut hno P.length lam).length = occ (S ++ [sentinel]) P sentinel lam ∧
      (∀ r : Fin 1200, r ∈ ([EnumReg.base, EnumReg.statePtr, EnumReg.patPtr, EnumReg.patLen,
          EnumReg.lam, EnumReg.scratch] : List (Fin 1200)) → y.regs r = x.regs r) := by
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  obtain ⟨x₁, hex1, hx1out, hx1call, hx1res⟩ :=
    callSearchEnum_spec hw hPpos hPno hPfit idx (hSlen.of_le (by omega)) hidx_arena hpat_arena
      hscr_arena hdisj_is hdisj_ps hxb hxp hxm hxs hrep hpat
  obtain ⟨x₂, hex2, hx2out, hx2m3, hx2m4, hx2m5, hx2m6, hx2m7, hx2m8, hx2z, hx2o, hx22, hx2pres⟩ :=
    initHeaderCode_spec hw hst_arena (hSlen.of_le (by omega))
      ((hx1call _ (by decide)).trans hxst) ((hx1call _ (by decide)).trans hxm)
      ((hx1call _ (by decide)).trans hxlam)
  have hx2call : ∀ r : Fin 1200, r ∈ ([EnumReg.base, EnumReg.statePtr, EnumReg.patPtr,
      EnumReg.patLen, EnumReg.lam, EnumReg.scratch] : List (Fin 1200)) → x₂.regs r = x.regs r := by
    intro r hr
    have hnot : r ∉ ([erZero, erOne, erTwo, erThree, erRSp, erTmp4, erTargetR,
        erRStkBase, erLStkBase] : List (Fin 1200)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hx2pres r hnot).trans (hx1call r hr)
  have hx2tmp : x₂.regs erTmp = x₁.regs erTmp := hx2pres erTmp (by decide)
  have hx2tmp2 : x₂.regs erTmp2 = x₁.regs erTmp2 := hx2pres erTmp2 (by decide)
  have hx2tmp3 : x₂.regs erTmp3 = x₁.regs erTmp3 := hx2pres erTmp3 (by decide)
  have hx2u : x₂.regs erU = x₁.regs erU := hx2pres erU (by decide)
  have hx2h : x₂.regs erH = x₁.regs erH := hx2pres erH (by decide)
  have hx2st : x₂.regs EnumReg.statePtr = statePtr := (hx2call _ (by decide)).trans hxst
  have hf_st1 : Fits w (statePtr + 1) := hst_arena.of_le (by omega)
  have hf_st2 : Fits w (statePtr + 1 + 1) := hst_arena.of_le (by omega)
  by_cases hempty : occursPos S P = ∅
  · rw [ite_eq_left hempty] at hx1res
    have hcf : (Cond.eq erTmp erZero).Holds x₂ := by simp [Cond.holds_eq, hx2tmp, hx1res, hx2z]
    let y := x₂.write statePtr 0
    have hex3 : ExecWithin (B := .standard) w (ram[ *EnumReg.statePtr ← erZero ]) x₂ y 1 := by
      simpa [y, hx2st, hx2z] using
        ExecWithin.store (B := .standard) (w := w) (a := EnumReg.statePtr) (s := erZero) (x := x₂)
    have ⟨hsol, hocc0⟩ := solvesContextualPM_nil (lam := lam) hno hPpos hPno hempty
    have hyout : ∀ a, (a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a) →
        (a < statePtr ∨ statePtr + enumStateSize lam ≤ a) → y.mem a = x.mem a := fun a ha1 ha2 => by
      have hne : a ≠ statePtr := by rcases ha2 with h | h <;> omega
      change Function.update x₂.mem statePtr 0 a = x.mem a
      rw [Function.update_of_ne hne]
      exact (hx2out a (by rcases ha2 with h | h <;> [left; right] <;> omega)).trans (hx1out a ha1)
    refine ⟨y, .done, (hex1.seq (hex2.seq (ExecWithin.branch_pos hcf hex3))).mono (by omega),
      hyout, hrep.congr (fun a ha1 ha2 => hyout a
        (by rcases hdisj_is with h | h <;> [left; right] <;> omega)
        (by rcases hdisj_ist with h | h <;> [left; right] <;> omega)),
      ⟨by change Function.update x₂.mem statePtr 0 (statePtr + 3) = _;
          rw [Function.update_of_ne (by omega)]; exact hx2m3,
       by change Function.update x₂.mem statePtr 0 (statePtr + 4) = _;
          rw [Function.update_of_ne (by omega)]; exact hx2m4,
       by change Function.update x₂.mem statePtr 0 (statePtr + 7) = _;
          rw [Function.update_of_ne (by omega)]; exact hx2m7,
       by change Function.update x₂.mem statePtr 0 (statePtr + 8) = _;
          rw [Function.update_of_ne (by omega)]; exact hx2m8,
       by change Function.update x₂.mem statePtr 0 statePtr = 0; exact Function.update_self _ _ _⟩,
      trivial, hsol, by simp [EnumModelState.remOut, hocc0], fun r hr => hx2call r hr⟩
  · rw [ite_eq_right hempty] at hx1res
    obtain ⟨hx1f, u, h, hx1u, hx1h, hPlen_le, hcase⟩ := hx1res
    have hcf : ¬ (Cond.eq erTmp erZero).Holds x₂ := by simp [Cond.holds_eq, hx2tmp, hx1f, hx2z]
    by_cases husink : u = sinkNode S sentinel
    · rw [ite_eq_left husink] at hcase
      obtain ⟨hx1is, hsing⟩ := hcase
      have hcs : (Cond.eq erTmp2 erOne).Holds x₂ := by simp [Cond.holds_eq, hx2tmp2, hx1is, hx2o]
      have ⟨hsol, hocc1⟩ := solvesContextualPM_singleton (lam := lam) hno hPpos hPno hsing
      have hp0_le : x₁.regs erTmp3 ≤ S.length := by
        have : x₁.regs erTmp3 ∈ occursPos S P := by rw [hsing]; simp
        exact (mem_occursPos.mp this).1 |> fun h1 => by omega
      have hwr : ∃ y, ExecWithin (B := .standard) w (ram[
          *EnumReg.statePtr ← erOne;
          erTmp4 ← EnumReg.statePtr + erOne; *erTmp4 ← erTmp3 ]) x₂ y 3 ∧
          y.mem = Function.update (Function.update x₂.mem statePtr 1) (statePtr + 1)
            (x₁.regs erTmp3) ∧
          (∀ r : Fin 1200, r ≠ erTmp4 → y.regs r = x₂.regs r) := by
        refine WP.exists_execWithin ?_
        wram_exec [hx2st, hx2o, hf_st1, hx2tmp3]
        exact ⟨by simp [Data.write, Data.set], fun r hr => by
          simp [Data.set_regs, Data.write, Function.update_of_ne hr]⟩
      obtain ⟨y, hex3, hym, hypres⟩ := hwr
      have hyout : ∀ a, (a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a) →
          (a < statePtr ∨ statePtr + enumStateSize lam ≤ a) → y.mem a = x.mem a :=
        fun a ha1 ha2 => by
          rw [hym, Function.update_of_ne (by rcases ha2 with h | h <;> omega),
            Function.update_of_ne (by rcases ha2 with h | h <;> omega)]
          exact (hx2out a (by rcases ha2 with h | h <;> [left; right] <;> omega)).trans
            (hx1out a ha1)
      refine ⟨y, .unique (x₁.regs erTmp3),
        (hex1.seq (hex2.seq (ExecWithin.branch_neg hcf
          (ExecWithin.branch_pos hcs hex3)))).mono (by omega),
        hyout, hrep.congr (fun a ha1 ha2 => hyout a
          (by rcases hdisj_is with h | h <;> [left; right] <;> omega)
          (by rcases hdisj_ist with h | h <;> [left; right] <;> omega)),
        ⟨by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hx2m3,
         by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hx2m4,
         by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hx2m7,
         by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hx2m8,
         ⟨by rw [hym, Function.update_of_ne (by omega), Function.update_self],
          by rw [hym, Function.update_self]⟩⟩,
        hp0_le, hsol, by simp [EnumModelState.remOut, hocc1], fun r hr => ?_⟩
      have hne : r ≠ erTmp4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hypres r hne).trans (hx2call r hr)
    · rw [ite_eq_right husink] at hcase
      obtain ⟨hx1is, hle_u, hP_pref, hocc_suf, hend_suf, hocc_img⟩ := hcase
      have hcs : ¬ (Cond.eq erTmp2 erOne).Holds x₂ := by simp [Cond.holds_eq, hx2tmp2, hx1is, hx2o]
      have hR : RightInv S sentinel P u h := ⟨husink, hPlen_le, hle_u, hP_pref, hend_suf⟩
      have ⟨hsol, hlen_occ, _⟩ :=
        rightOut_solvesContextualPM (lam := lam) hno hPpos hPno hR hocc_img
      have hwr : ∃ y, ExecWithin (B := .standard) w (ram[
          *EnumReg.statePtr ← erTwo;
          erTmp4 ← EnumReg.statePtr + erOne; *erTmp4 ← erU;
          erTmp4 ← erTmp4 + erOne; *erTmp4 ← erH ]) x₂ y 5 ∧
          y.mem = Function.update (Function.update (Function.update x₂.mem statePtr 2)
            (statePtr + 1) u.val) (statePtr + 2) h ∧
          (∀ r : Fin 1200, r ≠ erTmp4 → y.regs r = x₂.regs r) := by
        refine WP.exists_execWithin ?_
        have h2u : x₂.regs erU = u.val := hx2u.trans hx1u
        have h2h : x₂.regs erH = h := hx2h.trans hx1h
        wram_exec [hx2st, hx22, hx2o, hf_st1, h2u, hf_st2, h2h]
        exact ⟨by have h12 : statePtr + 1 + 1 = statePtr + 2 := by omega
                  simp [Data.write, Data.set, h12],
          fun r hr => by simp [Data.set_regs, Data.write, Function.update_of_ne hr]⟩
      obtain ⟨y, hex3, hym, hypres⟩ := hwr
      have hyout : ∀ a, (a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a) →
          (a < statePtr ∨ statePtr + enumStateSize lam ≤ a) → y.mem a = x.mem a :=
        fun a ha1 ha2 => by
          rw [hym, Function.update_of_ne (by rcases ha2 with h | h <;> omega),
            Function.update_of_ne (by rcases ha2 with h | h <;> omega),
            Function.update_of_ne (by rcases ha2 with h | h <;> omega)]
          exact (hx2out a (by rcases ha2 with h | h <;> [left; right] <;> omega)).trans
            (hx1out a ha1)
      refine ⟨y, .pending u h,
        (hex1.seq (hex2.seq (ExecWithin.branch_neg hcf
          (ExecWithin.branch_neg hcs hex3)))).mono (by omega),
        hyout, hrep.congr (fun a ha1 ha2 => hyout a
          (by rcases hdisj_is with h | h <;> [left; right] <;> omega)
          (by rcases hdisj_ist with h | h <;> [left; right] <;> omega)),
        ⟨by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact hx2m3,
         by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact hx2m4,
         by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact hx2m7,
         by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact hx2m8,
         ⟨by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               Function.update_self],
          by rw [hym, Function.update_of_ne (by omega), Function.update_self],
          by rw [hym, Function.update_self],
          by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               Function.update_of_ne (by omega)]; exact hx2m5,
          by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               Function.update_of_ne (by omega)]; exact hx2m6⟩⟩,
        hR, hsol, hlen_occ, fun r hr => ?_⟩
      have hne : r ≠ erTmp4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hypres r hne).trans (hx2call r hr)

end Papers.arxiv_2606_31030.Enumerator
