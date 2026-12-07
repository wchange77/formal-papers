module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
public import Papers.arxiv_1910_09072.Equivalence
public import Papers.arxiv_1910_09072.PreimageBMC
public import Papers.arxiv_1910_09072.TypeChecking
public import Papers.arxiv_1910_09072.Functionality
public import Papers.arxiv_1910_09072.Undecidability
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Worked Examples, Figure 5 Non-GSM-Definability, Formalization Notes & Non-Vacuity Witnesses

This module formalizes the concrete examples and remarks from *Regular Model Checking with Regular
Relations* (`arXiv:1910.09072`):

1. **Example 1 (`ex:first`, `fig:wnsst`, `fig:mso`, `main.tex:410-504, 637-731`)**:
   The concrete 3-state, 4-variable ω-NSST `ex1NBT : FinNBT 3 3` for `R_{\overleftarrow{u}u}`,
   explicit accepting runs witnessing both Figure 2 (`fig:mso`) outputs (`bbbbbb#abba#a^ω` and
   `bbbb#aa#a^ω`) on `abbb#ba#a^ω`, non-functionality `¬ IsFunctionalRel ex1NBT.rel`, and
   regularity `IsRegularRelation ex1NBT.rel`.
2. **Example 2 & Appendix A (`ex:msot`, `main.tex:621-635, 1077-1099`)**:
   Verbatim `OmegaMSOFormula` encodings of `ψ^{1,1}`, `ψ^{1,2}`, `ψ^{2,2}`, `ψ^{2,1}`, and `φ^n_β`,
   together with compiling counterexample witnesses for the three formalization-note discrepancies:
   - `literalEx2Psi22_drops_tail_edges` (`ψ^{2,2}` drops edges past the first post-final-`#` bit),
   - `literalEx2Psi21_branching_outdegree` (`ψ^{2,1}` allows out-degree `≥ 2` across `#`-blocks),
   - `literalEx2Phi_creates_isolated_nodes` (`φ^n_β := β(x)` labels isolated copy-1 `#`-nodes).
3. **Figure 5 (`fig:sst-square`, `main.tex:1039-1059`)**:
   The concrete 3-state, 3-variable binary squaring ω-SST `squareNBT : FinNBT 2 2`, proof that
   `(1^n 0^ω, 1^{n-1} 0^n 1 0^ω) ∈ squareNBT.rel` for all `n ≥ 1`, functionality
   `IsFunctionalRel squareNBT.rel`, exact real binary value identity
   `binVal (binSquareWord n) = (binVal (binWord n)) ^ 2 = (1 - 2⁻¹ ^ n) ^ 2`, and an unconditional
   proof `squareNBT_not_gsmDefinable` that `squareNBT.rel` cannot be expressed by any (even
   nondeterministic) finite-state generalized sequential machine (`OmegaGSM`).
4. **Unconditional Non-Degenerate Joint Non-Vacuity Witnesses**:
   Concrete witnesses exercising Theorems 1, 2, 3a, 3b, Corollary 1, and the Section 4 inductive and
   `k`-inductive (`k = 2`, strictly non-`1`-inductive) invariant safety rules.

## Main definitions
- `Papers.arxiv_1910_09072.ex1NBT`: Figure 1 ω-NSST for Example 1 (`R_{\overleftarrow{u}u}`).
- `Papers.arxiv_1910_09072.literalEx2Psi11`, `literalEx2Psi12`, `literalEx2Psi22`,
  `literalEx2Psi21`, `literalEx2Phi`: verbatim Appendix A / Example 2 MSO formulae.
- `Papers.arxiv_1910_09072.squareNBT`, `binWord`, `binSquareWord`, `binVal`, `OmegaGSM`,
  `IsGSMDefinable`: Figure 5 binary squaring ω-SST and generalized sequential machines.

## Main results
- `Papers.arxiv_1910_09072.ex1NBT_rel_fig2Blue`, `ex1NBT_rel_fig2Green`,
  `ex1NBT_not_functional`, `ex1NBT_isRegularRelation`: Example 1 & Figure 2 results.
- `Papers.arxiv_1910_09072.literalEx2Psi22_drops_tail_edges`,
  `literalEx2Psi21_branching_outdegree`, `literalEx2Phi_creates_isolated_nodes`: Example 2 notes.
- `Papers.arxiv_1910_09072.squareNBT_rel_binWord`, `squareNBT_isFunctional`,
  `binVal_binSquareWord`, `squareNBT_not_gsmDefinable`: Figure 5 results.
- `Papers.arxiv_1910_09072.witness_theorem2_pos_neg`, `witness_corollary1_safe_unsafe`,
  `witness_theorem3b_eq_neq`, `witness_twoInductive_not_oneInductive`: non-vacuity witnesses.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter Set

public section

/-! ### Generic Prepend Helper -/

/-- Prepend a finite list `u` to an ω-sequence `w`. -/
@[expose] def prependList {A : Type*} (u : List A) (w : ωSequence A) : ωSequence A :=
  ⟨fun n => if h : n < u.length then u[n] else w (n - u.length)⟩

private theorem prependList_take_ge {A : Type*} (u : List A) (w : ωSequence A) (k : ℕ) :
    (prependList u w).take (u.length + k) = u ++ (List.range k).map w := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have h1' : ((prependList u w).take (u.length + k))[i]'h1 = prependList u w i := by simp
  rw [h1']
  change (if h : i < u.length then u[i] else w (i - u.length)) = _
  by_cases hi : i < u.length
  · simp [hi, List.getElem_append_left hi]
  · simp [hi, List.getElem_append_right (Nat.not_lt.mp hi)]

private theorem convergesTo_of_prepend {A : Type*} {v : ωSequence A}
    {seq : ℕ → List A} (N : ℕ) (pre : List A) (tail : ωSequence A)
    (hmono : ∀ n, seq n <+: seq (n + 1))
    (hge : ∀ k, seq (N + k) = pre ++ (List.range k).map tail)
    (hv : v = prependList pre tail) :
    ConvergesTo seq v := by
  have hpref_le : ∀ a b, a ≤ b → seq a <+: seq b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih => exact ih.trans (hmono (a + d))
  have htake : ∀ k, v.take (pre.length + k) = pre ++ (List.range k).map tail := fun k => by
    rw [hv]; exact prependList_take_ge pre tail k
  refine ⟨fun n => ?_, fun k => ⟨N + k, ?_⟩⟩
  · by_cases hle : N ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [hge k, List.length_append, List.length_map, List.length_range, htake k]
    · obtain ⟨t, ht⟩ := hpref_le n N (by omega)
      have hN0 : seq N = pre := by simpa using hge 0
      have hN : seq N = v.take (seq N).length := by
        simpa [hN0] using (htake 0).symm
      have hlen : (seq n).length ≤ (seq N).length := by rw [← ht]; simp
      have htk := congrArg (List.take (seq n).length) hN
      conv_lhs at htk => rw [← ht, List.take_left]
      conv_rhs at htk => rw [ωSequence.take_take, Nat.min_eq_right hlen]
      exact htk
  · rw [hge k, List.length_append, List.length_map, List.length_range]; omega

private theorem finNBT_toOmegaNBT_updates_finite {a b : ℕ} (T : FinNBT a b) :
    T.toOmegaNBT.updates.Finite := by
  classical
  refine ((T.trans.map fun t => t.2.2.1).toFinset.finite_toSet).subset fun u hu => ?_
  obtain ⟨s, c, s', hmem⟩ := hu
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(s, c, u, s'), hmem, rfl⟩)

/-! ### Part 1: Example 1 (`ex:first`, `fig:wnsst`, `fig:mso`, `main.tex:410-504, 637-731`) -/

/-- Figure 1 update at `s₀` reading `α ∈ {a, b}`: append `α` to lookahead variable `w`. -/
@[expose] def ex1KeepW (α : Fin 3) : VarUpdate (Fin 4) (Fin 3)
  | ⟨0, _⟩ => [Sum.inl 0] | ⟨1, _⟩ => [Sum.inl 1, Sum.inr α]
  | ⟨2, _⟩ => [Sum.inl 2] | ⟨3, _⟩ => [Sum.inl 3]

/-- Figure 1 update at `s₀` reading `#`: emit `#` and clear `w`. -/
@[expose] def ex1FlushHash0 : VarUpdate (Fin 4) (Fin 3)
  | ⟨0, _⟩ => [Sum.inl 0, Sum.inr 2] | ⟨1, _⟩ => []
  | ⟨2, _⟩ => [Sum.inl 2] | ⟨3, _⟩ => [Sum.inl 3]

/-- Figure 1 update accumulating `α` into `w, x` (forward) and `y` (reversed). -/
@[expose] def ex1Accum (α : Fin 3) : VarUpdate (Fin 4) (Fin 3)
  | ⟨0, _⟩ => [Sum.inl 0] | ⟨1, _⟩ => [Sum.inl 1, Sum.inr α]
  | ⟨2, _⟩ => [Sum.inl 2, Sum.inr α] | ⟨3, _⟩ => [Sum.inr α, Sum.inl 3]

/-- Figure 1 update at `s₁` reading `#`: flush `y x #` into output `z` and clear `w, x, y`. -/
@[expose] def ex1FlushHash1 : VarUpdate (Fin 4) (Fin 3)
  | ⟨0, _⟩ => [Sum.inl 0, Sum.inl 3, Sum.inl 2, Sum.inr 2] | _ => []

/-- Figure 1 update transitioning into tail-copy state `s₂` on `α`: flush `w α` into `z`. -/
@[expose] def ex1ToTail (α : Fin 3) : VarUpdate (Fin 4) (Fin 3)
  | ⟨0, _⟩ => [Sum.inl 0, Sum.inl 1, Sum.inr α] | ⟨1, _⟩ => []
  | ⟨2, _⟩ => [Sum.inl 2] | ⟨3, _⟩ => [Sum.inl 3]

/-- Figure 1 update at `s₂` copying tail letter `α` directly into output `z`. -/
@[expose] def ex1CopyTail (α : Fin 3) : VarUpdate (Fin 4) (Fin 3)
  | ⟨0, _⟩ => [Sum.inl 0, Sum.inr α] | ⟨1, _⟩ => [Sum.inl 1]
  | ⟨2, _⟩ => [Sum.inl 2] | ⟨3, _⟩ => [Sum.inl 3]

private theorem ex1_isCopyless_decide (u : VarUpdate (Fin 4) (Fin 3))
    (h : ∀ (y₁ y₂ : Fin 4) (i₁ : Fin (u y₁).length) (i₂ : Fin (u y₂).length) (x : Fin 4),
      (u y₁)[i₁] = Sum.inl x → (u y₂)[i₂] = Sum.inl x → y₁ = y₂ ∧ i₁.val = i₂.val) :
    u.IsCopyless := h

/-- Concrete 3-state, 4-variable ω-NSST from Figure 1 (`fig:wnsst`, `main.tex:410-483`)
implementing `R_{\overleftarrow{u}u}` over `A ∪ {#} = {a, b, #}` (`0 = a`, `1 = b`, `2 = #`). -/
@[expose] def ex1NBT : FinNBT 3 3 where
  numStates := 3
  numVars := 4
  outVar := 0
  init := [0]
  accept := [0, 1, 2]
  trans :=
    [(0, 0, ex1KeepW 0, 0), (0, 1, ex1KeepW 1, 0), (0, 2, ex1FlushHash0, 0),
     (0, 0, ex1Accum 0, 1), (0, 1, ex1Accum 1, 1), (1, 0, ex1Accum 0, 1),
     (1, 1, ex1Accum 1, 1), (1, 2, ex1FlushHash1, 0), (1, 0, ex1ToTail 0, 2),
     (1, 1, ex1ToTail 1, 2), (0, 0, ex1ToTail 0, 2), (0, 1, ex1ToTail 1, 2),
     (2, 0, ex1CopyTail 0, 2), (2, 1, ex1CopyTail 1, 2)]
  copyless := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact ex1_isCopyless_decide _ (by decide)
  appendOnly := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals exact ⟨_, rfl⟩

/-- Input ω-string `a b b b # b a # a^ω` of Figure 2 (`fig:mso`, `main.tex:643-651`). -/
@[expose] def fig2Input : ωSequence (Fin 3) :=
  prependList [0, 1, 1, 1, 2, 1, 0, 2] ⟨fun _ => 0⟩

/-- Blue output `b b b b b b # a b b a # a^ω` of Figure 2 (`fig:mso`, `main.tex:672-694`). -/
@[expose] def fig2BlueOut : ωSequence (Fin 3) :=
  prependList [1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 0, 2] ⟨fun _ => 0⟩

/-- Green output `b b b b # a a # a^ω` of Figure 2 (`fig:mso`, `main.tex:696-704`). -/
@[expose] def fig2GreenOut : ωSequence (Fin 3) :=
  prependList [1, 1, 1, 1, 2, 0, 0, 2] ⟨fun _ => 0⟩

private theorem mem_ex1NBT_trans (s a : Fin 3) (u : VarUpdate (Fin 4) (Fin 3)) (s' : Fin 3) :
    (u, s') ∈ ex1NBT.toOmegaNBT.trans s a ↔ (s, a, u, s') ∈
      ([(0, 0, ex1KeepW 0, 0), (0, 1, ex1KeepW 1, 0), (0, 2, ex1FlushHash0, 0),
        (0, 0, ex1Accum 0, 1), (0, 1, ex1Accum 1, 1), (1, 0, ex1Accum 0, 1),
        (1, 1, ex1Accum 1, 1), (1, 2, ex1FlushHash1, 0), (1, 0, ex1ToTail 0, 2),
        (1, 1, ex1ToTail 1, 2), (0, 0, ex1ToTail 0, 2), (0, 1, ex1ToTail 1, 2),
        (2, 0, ex1CopyTail 0, 2), (2, 1, ex1CopyTail 1, 2)] :
        List (Fin 3 × Fin 3 × VarUpdate (Fin 4) (Fin 3) × Fin 3)) := Iff.rfl

private theorem ex1NBT_run_tail (pre : List (Fin 3))
    (ρ : ωSequence (Fin 3)) (us : ωSequence (VarUpdate (Fin 4) (Fin 3)))
    (h0 : ρ 0 = 0)
    (hlt : ∀ k < 9, (us k, ρ (k + 1)) ∈ ex1NBT.toOmegaNBT.trans (ρ k) (fig2Input k))
    (hge : ∀ k ≥ 9, ρ k = 2 ∧ us k = ex1CopyTail 0)
    (hval : runVal us 9 0 = pre ++ [0]) :
    (fig2Input, prependList pre ⟨fun _ => 0⟩) ∈ ex1NBT.rel := by
  have hrun : ex1NBT.toOmegaNBT.toOmegaNSSTBase.Run fig2Input ρ us := by
    refine ⟨by change ρ 0 ∈ [0]; rw [h0]; decide, fun k => ?_⟩
    by_cases hk : k < 9
    · exact hlt k hk
    · have hk' : k ≥ 9 := Nat.not_lt.mp hk
      have hw : fig2Input k = 0 := by
        change (if h : k < 8 then _ else (0 : Fin 3)) = 0
        simp [show ¬ (k < 8) by omega]
      refine (mem_ex1NBT_trans (ρ k) (fig2Input k) (us k) (ρ (k + 1))).mpr ?_
      rw [(hge k hk').1, (hge k hk').2, (hge (k + 1) (by omega)).1, hw]
      simp
  have hacc : (ρ.infOcc ∩ ex1NBT.toOmegaNBT.accept).Nonempty := by
    refine ⟨2, ?_, by change (2 : Fin 3) ∈ [0, 1, 2]; decide⟩
    change ∃ᶠ k in atTop, ρ k = 2
    rw [Filter.frequently_atTop]; intro N
    exact ⟨max N 9, le_max_left _ _, (hge _ (le_max_right _ _)).1⟩
  have hval_ge : ∀ k, runVal us (9 + k) 0 = (pre ++ [0]) ++ (List.range k).map (fun _ => 0) := by
    intro k
    induction k with
    | zero => simpa using hval
    | succ k ih =>
      rw [show 9 + (k + 1) = (9 + k) + 1 by omega, runVal_succ, (hge (9 + k) (by omega)).2]
      simp [Valuation.apply_var, ex1CopyTail, ih, List.range_succ, List.append_assoc]
  have hpre_eq : prependList pre ⟨fun _ => 0⟩ = prependList (pre ++ [0]) ⟨fun _ => 0⟩ := by
    apply ωSequence.ext; intro n
    change (if h : n < pre.length then pre[n] else 0) =
      (if h : n < (pre ++ [0]).length then (pre ++ [0])[n] else 0)
    by_cases hn : n < pre.length
    · have hn' : n < (pre ++ [0]).length := by simp; omega
      simp only [hn, hn', ↓reduceDIte, List.getElem_append_left hn]
    · by_cases hne : n = pre.length
      · subst hne; simp [List.getElem_append_right le_rfl]
      · have hn' : ¬ (n < (pre ++ [0]).length) := by simp; omega
        simp only [hn, hn', ↓reduceDIte]
  exact ⟨ρ, us, ⟨hrun, hacc⟩, convergesTo_of_prepend 9 (pre ++ [0]) ⟨fun _ => 0⟩
    (fun n => ex1NBT.toOmegaNBT.toOmegaNSSTBase.outputSeq_prefix_succ hrun n) hval_ge hpre_eq⟩

/-- Figure 1 ω-NSST `ex1NBT` produces the Figure 2 blue output `bbbbbb#abba#a^ω` on
`abbb#ba#a^ω` (`main.tex:410-504, 672-694`). -/
theorem ex1NBT_rel_fig2Blue : (fig2Input, fig2BlueOut) ∈ ex1NBT.rel := by
  let stL : List (Fin 3) := [0, 0, 1, 1, 1, 0, 1, 1, 0]
  let upL : List (VarUpdate (Fin 4) (Fin 3)) :=
    [ex1KeepW 0, ex1Accum 1, ex1Accum 1, ex1Accum 1, ex1FlushHash1,
     ex1Accum 1, ex1Accum 0, ex1FlushHash1, ex1ToTail 0]
  let ρ : ωSequence (Fin 3) := ⟨fun k => stL.getD k 2⟩
  let us : ωSequence (VarUpdate (Fin 4) (Fin 3)) := ⟨fun k => upL.getD k (ex1CopyTail 0)⟩
  apply ex1NBT_run_tail [1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 0, 2] ρ us rfl
  · intro k hk
    rw [mem_ex1NBT_trans]
    interval_cases k <;> simp [ρ, us, stL, upL, fig2Input, prependList]
  · intro k hk
    have h1 : stL.getD k 2 = 2 := by
      have hlen : stL.length ≤ k := by simp [stL]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    have h2 : upL.getD k (ex1CopyTail 0) = ex1CopyTail 0 := by
      have hlen : upL.length ≤ k := by simp [upL]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    exact ⟨h1, h2⟩
  · decide

/-- Figure 1 ω-NSST `ex1NBT` produces the Figure 2 green output `bbbb#aa#a^ω` on
`abbb#ba#a^ω` (`main.tex:410-504, 696-704`). -/
theorem ex1NBT_rel_fig2Green : (fig2Input, fig2GreenOut) ∈ ex1NBT.rel := by
  let stL : List (Fin 3) := [0, 0, 0, 1, 1, 0, 0, 1, 0]
  let upL : List (VarUpdate (Fin 4) (Fin 3)) :=
    [ex1KeepW 0, ex1KeepW 1, ex1Accum 1, ex1Accum 1, ex1FlushHash1,
     ex1KeepW 1, ex1Accum 0, ex1FlushHash1, ex1ToTail 0]
  let ρ : ωSequence (Fin 3) := ⟨fun k => stL.getD k 2⟩
  let us : ωSequence (VarUpdate (Fin 4) (Fin 3)) := ⟨fun k => upL.getD k (ex1CopyTail 0)⟩
  apply ex1NBT_run_tail [1, 1, 1, 1, 2, 0, 0, 2] ρ us rfl
  · intro k hk
    rw [mem_ex1NBT_trans]
    interval_cases k <;> simp [ρ, us, stL, upL, fig2Input, prependList]
  · intro k hk
    have h1 : stL.getD k 2 = 2 := by
      have hlen : stL.length ≤ k := by simp [stL]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    have h2 : upL.getD k (ex1CopyTail 0) = ex1CopyTail 0 := by
      have hlen : upL.length ≤ k := by simp [upL]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    exact ⟨h1, h2⟩
  · decide

/-- `ex1NBT` defines a genuinely non-functional regular relation (`fig2Input` has at least two
distinct outputs). -/
theorem ex1NBT_not_functional : ¬ IsFunctionalRel ex1NBT.rel := by
  intro hf
  have heq := hf fig2Input fig2BlueOut fig2GreenOut ex1NBT_rel_fig2Blue ex1NBT_rel_fig2Green
  have h4 := congrArg (fun w : ωSequence (Fin 3) => w 4) heq
  exact absurd h4 (by decide)

/-- By Theorem 1 (`thm:mso_nsst_eq`), `ex1NBT.rel` is an MSO-definable regular relation
(non-vacuity witness for Theorem 1 on a non-functional relation). -/
theorem ex1NBT_isRegularRelation : IsRegularRelation ex1NBT.rel :=
  (isRegularRelation_iff_isNBTDefinable ex1NBT.rel).mpr
    ⟨Fin ex1NBT.numStates, Fin ex1NBT.numVars, inferInstance, inferInstance,
      ex1NBT.toOmegaNBT, finNBT_toOmegaNBT_updates_finite ex1NBT, rfl⟩

/-! ### Part 2: Example 2 & Appendix A (`main.tex:621-635, 1077-1099`) Discrepancy Witnesses -/

/-- Helper MSO formula `first(x) := ¬ ∃ y. y < x` (`main.tex:1081`). -/
@[expose] def msoFirst {A : Type*} {m k : ℕ} (x : Fin m) : OmegaMSOFormula A m k :=
  .not (.ex (.lt (Fin.last m) x.castSucc))

/-- Helper MSO formula `prec(x, y) := x < y ∧ ¬ ∃ z. z < y ∧ x < z` (`main.tex:1082`). -/
@[expose] def msoPrec {A : Type*} {m k : ℕ} (x y : Fin m) : OmegaMSOFormula A m k :=
  .and (.lt x y) (.not (.ex (.and (.lt (Fin.last m) y.castSucc) (.lt x.castSucc (Fin.last m)))))

/-- Helper MSO formula `btw(z, x, y) := (x < z ∧ z < y) ∨ (y < z ∧ z < x)` (`main.tex:1083`). -/
@[expose] def msoBtw {A : Type*} {m k : ℕ} (z x y : Fin m) : OmegaMSOFormula A m k :=
  .or (.and (.lt x z) (.lt z y)) (.and (.lt y z) (.lt z x))

/-- Verbatim Appendix A (`main.tex:1087-1088`) formula `ψ^{1,1}(x, y, X₁)` on `Fin 3` (`2 = #`). -/
@[expose] def literalEx2Psi11 : OmegaMSOFormula (Fin 3) 2 1 :=
  .and (.mem 0 0) (.and (.mem 1 0) (.and (.not (.letter 2 0)) (.and (.not (.letter 2 1))
    (.and (msoPrec 1 0) (.ex (.and (.letter 2 2) (.and (.lt 0 2)
      (.not (.ex (.and (msoBtw 3 0 2) (.not (.mem 3 0))))))))))))

/-- Verbatim Appendix A (`main.tex:1090-1091`) formula `ψ^{1,2}(x, y, X₁)` on `Fin 3`. -/
@[expose] def literalEx2Psi12 : OmegaMSOFormula (Fin 3) 2 1 :=
  .and (.not (.or (.lt 0 1) (.lt 1 0))) (.and (.mem 0 0)
    (.or (msoFirst 0) (.ex (.and (msoPrec 2 0) (.not (.mem 2 0))))))

/-- Verbatim Appendix A (`main.tex:1093-1095`) formula `ψ^{2,2}(x, y, X₁)` on `Fin 3`. -/
@[expose] def literalEx2Psi22 : OmegaMSOFormula (Fin 3) 2 1 :=
  .and (msoPrec 0 1)
    (.or
      (.and (.letter 2 0) (.not (.ex (.and (.lt 0 2) (.letter 2 2)))))
      (.and (.ex (.and (.lt 1 2) (.and (.letter 2 2)
        (.not (.ex (.and (msoBtw 3 1 2) (.not (.mem 3 0))))))))
        (.and (.mem 0 0) (.or (.mem 1 0) (.letter 2 1)))))

/-- Verbatim Appendix A (`main.tex:1097-1098`) formula `ψ^{2,1}(x, y, X₁)` on `Fin 3`. -/
@[expose] def literalEx2Psi21 : OmegaMSOFormula (Fin 3) 2 1 :=
  .and (.letter 2 0) (.and (.lt 0 1)
    (.or
      (.and (.not (.letter 2 1)) (.and (.mem 1 0) (.ex (.and (msoPrec 1 2) (.letter 2 2)))))
      (.and (.letter 2 1) (.not (.ex (.and (msoBtw 2 0 1) (.mem 2 0)))))))

/-- Verbatim Example 2 (`main.tex:626`) node formula `φ^n_β(x, X₁) := β(x)`. -/
@[expose] def literalEx2Phi (β : Fin 3) : OmegaMSOFormula (Fin 3) 1 1 :=
  .letter β 0

private theorem realize_msoPrec {A : Type*} {m k : ℕ} {w : ωSequence A}
    {v : Fin m → ℕ} {V : Fin k → Set ℕ} (x y : Fin m) :
    (msoPrec x y).Realize w v V ↔ v y = v x + 1 := by
  simp only [msoPrec, OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_lt,
    OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_ex, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    exact hno ⟨v x + 1, by omega, by omega⟩
  · intro heq
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz1, hz2⟩; omega

private theorem realize_msoBtw {A : Type*} {m k : ℕ} {w : ωSequence A}
    {v : Fin m → ℕ} {V : Fin k → Set ℕ} (z x y : Fin m) :
    (msoBtw z x y).Realize w v V ↔ (v x < v z ∧ v z < v y) ∨ (v y < v z ∧ v z < v x) :=
  Iff.rfl

/-- Witness for Formalization Note on Appendix A (`main.tex:1093-1095`): on `# a^ω` with `X₁ = ∅`,
the literal `ψ^{2,2}` connects `(0, 1)` but fails to connect `(1, 2)` (and all further tail
positions) because its tail disjunct requires `#(x)`. -/
theorem literalEx2Psi22_drops_tail_edges :
    let w : ωSequence (Fin 3) := prependList [2] ⟨fun _ => 0⟩
    literalEx2Psi22.Realize w ![0, 1] ![∅] ∧
    ¬ literalEx2Psi22.Realize w ![1, 2] ![∅] := by
  intro w
  constructor
  · simp only [literalEx2Psi22, realize_msoPrec, OmegaMSOFormula.realize_and,
      OmegaMSOFormula.realize_or, OmegaMSOFormula.realize_letter, OmegaMSOFormula.realize_not,
      OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_mem,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨trivial, Or.inl ⟨rfl, ?_⟩⟩
    rintro ⟨z, hz0, hwz⟩
    change 0 < z at hz0
    change w z = 2 at hwz
    have : w z = 0 := by
      change (if h : z < 1 then _ else (0 : Fin 3)) = 0
      simp [show ¬ (z < 1) by omega]
    rw [this] at hwz; exact absurd hwz (by decide)
  · simp only [literalEx2Psi22, realize_msoPrec, OmegaMSOFormula.realize_and,
      OmegaMSOFormula.realize_or, OmegaMSOFormula.realize_letter, OmegaMSOFormula.realize_not,
      OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_mem,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨_, ⟨hw1, _⟩ | ⟨_, hmem, _⟩⟩
    · exact absurd hw1 (by decide)
    · exact hmem

/-- Witness for Formalization Note on Appendix A (`main.tex:1097-1098`): on `# a # a # a^ω` with
`X₁ = {1, 3}`, the literal `ψ^{2,1}` holds at BOTH `(0, 1)` and `(0, 3)`, giving copy-2 position `0`
out-degree at least `2` because `ψ^{2,1}` omits a no-intervening-`#` guard. -/
theorem literalEx2Psi21_branching_outdegree :
    let w : ωSequence (Fin 3) := prependList [2, 0, 2, 0, 2] ⟨fun _ => 0⟩
    let X₁ : Set ℕ := {1, 3}
    literalEx2Psi21.Realize w ![0, 1] ![X₁] ∧
    literalEx2Psi21.Realize w ![0, 3] ![X₁] := by
  intro w X₁
  constructor
  · simp only [literalEx2Psi21, realize_msoPrec, OmegaMSOFormula.realize_and,
      OmegaMSOFormula.realize_or, OmegaMSOFormula.realize_letter, OmegaMSOFormula.realize_lt,
      OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_not,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨rfl, by omega, Or.inl ⟨by decide, by simp [X₁], ⟨2, rfl, rfl⟩⟩⟩
  · simp only [literalEx2Psi21, realize_msoPrec, OmegaMSOFormula.realize_and,
      OmegaMSOFormula.realize_or, OmegaMSOFormula.realize_letter, OmegaMSOFormula.realize_lt,
      OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_not,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨rfl, by omega, Or.inl ⟨by decide, by simp [X₁], ⟨4, rfl, rfl⟩⟩⟩

/-- Witness for Formalization Note on Example 2 (`main.tex:626`): on `# a^ω` with `X₁ = ∅`,
the literal node formula `φ^1_#(0, X₁) := #(0)` holds at copy-1 index `0`, yet copy-1 index `0`
has no incident edge under `ψ^{1,1}`, `ψ^{1,2}`, or `ψ^{2,1}`. -/
theorem literalEx2Phi_creates_isolated_nodes :
    let w : ωSequence (Fin 3) := prependList [2] ⟨fun _ => 0⟩
    (literalEx2Phi 2).Realize w ![0] ![∅] ∧
    ∀ y : ℕ,
      ¬ literalEx2Psi11.Realize w ![0, y] ![∅] ∧
      ¬ literalEx2Psi11.Realize w ![y, 0] ![∅] ∧
      ¬ literalEx2Psi12.Realize w ![0, y] ![∅] ∧
      ¬ literalEx2Psi21.Realize w ![y, 0] ![∅] := by
  intro w
  refine ⟨rfl, fun y => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h; exact h.1
  · intro h; exact h.2.1
  · intro h; exact h.2.1
  · intro h; have : y < 0 := h.2.1; omega

/-! ### Part 3: Figure 5 (`fig:sst-square`, `main.tex:1039-1059`) & Non-GSM-Definability -/

/-- Figure 5 update on `s₀ --1--> s₁`: initialize `x := x` (empty), `y := 0`, `z := 1`. -/
@[expose] def sqInit : VarUpdate (Fin 3) (Fin 2)
  | ⟨0, _⟩ => [Sum.inl 0] | ⟨1, _⟩ => [Sum.inr 0] | ⟨2, _⟩ => [Sum.inr 1]

/-- Figure 5 update on `s₁ --1--> s₁`: append `1` to `x` and `0` to `y`. -/
@[expose] def sqLoop1 : VarUpdate (Fin 3) (Fin 2)
  | ⟨0, _⟩ => [Sum.inl 0, Sum.inr 1] | ⟨1, _⟩ => [Sum.inl 1, Sum.inr 0] | ⟨2, _⟩ => [Sum.inl 2]

/-- Figure 5 update on `s₁ --0--> s₂`: flush `y 1` into `x` and clear `y`. -/
@[expose] def sqMid : VarUpdate (Fin 3) (Fin 2)
  | ⟨0, _⟩ => [Sum.inl 0, Sum.inl 1, Sum.inr 1] | ⟨1, _⟩ => [] | ⟨2, _⟩ => [Sum.inl 2]

/-- Figure 5 update on `s₂ --0--> s₂`: append trailing `0` to `x`. -/
@[expose] def sqLoop0 : VarUpdate (Fin 3) (Fin 2)
  | ⟨0, _⟩ => [Sum.inl 0, Sum.inr 0] | ⟨1, _⟩ => [] | ⟨2, _⟩ => [Sum.inl 2]

private theorem sq_isCopyless_decide (u : VarUpdate (Fin 3) (Fin 2))
    (h : ∀ (y₁ y₂ : Fin 3) (i₁ : Fin (u y₁).length) (i₂ : Fin (u y₂).length) (x : Fin 3),
      (u y₁)[i₁] = Sum.inl x → (u y₂)[i₂] = Sum.inl x → y₁ = y₂ ∧ i₁.val = i₂.val) :
    u.IsCopyless := h

/-- Concrete 3-state, 3-variable binary squaring ω-SST from Figure 5 (`fig:sst-square`,
`main.tex:1039-1059`). -/
@[expose] def squareNBT : FinNBT 2 2 where
  numStates := 3
  numVars := 3
  outVar := 0
  init := [0]
  accept := [1, 2]
  trans :=
    [(0, 1, sqInit, 1),
     (1, 1, sqLoop1, 1),
     (1, 0, sqMid, 2),
     (2, 0, sqLoop0, 2)]
  copyless := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact sq_isCopyless_decide _ (by decide)
  appendOnly := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- Binary expansion `1^n 0^ω` representing `1 - 2^{-n}` in `[0, 1]`. -/
@[expose] def binWord (n : ℕ) : ωSequence (Fin 2) :=
  ⟨fun k => if k < n then 1 else 0⟩

/-- Binary expansion `1^{n-1} 0^n 1 0^ω` representing `(1 - 2^{-n})^2` for `n ≥ 1`. -/
@[expose] def binSquareWord (n : ℕ) : ωSequence (Fin 2) :=
  ⟨fun k => if k < n - 1 ∨ k = 2 * n - 1 then 1 else 0⟩

/-- Real number in `[0, 1]` encoded by an infinite binary expansion `0.w(0)w(1)...₂`. -/
@[expose] noncomputable def binVal (w : ωSequence (Fin 2)) : ℝ :=
  ∑' k : ℕ, ((w k).val : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)

private theorem sum_inv_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Binary value of `1^n 0^ω` is `1 - 2^{-n}`. -/
theorem binVal_binWord (n : ℕ) : binVal (binWord n) = 1 - (2 : ℝ)⁻¹ ^ n := by
  unfold binVal
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [← sum_inv_two_pow n]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < n := Finset.mem_range.mp hk
    change ((if k < n then (1 : Fin 2) else 0).val : ℝ) * _ = _
    simp [hlt]
  · intro k hk
    have hge : ¬ (k < n) := by simpa [Finset.mem_range] using hk
    change ((if k < n then (1 : Fin 2) else 0).val : ℝ) * _ = 0
    simp [hge]

/-- Binary value of `1^{n-1} 0^n 1 0^ω` equals `(1 - 2^{-n})^2 = (binVal (binWord n))^2` for all
`n ≥ 1` (`fig:sst-square`, `main.tex:1057`). -/
theorem binVal_binSquareWord (n : ℕ) (hn : 1 ≤ n) :
    binVal (binSquareWord n) = (binVal (binWord n)) ^ 2 := by
  rw [binVal_binWord]
  unfold binVal
  rw [tsum_eq_sum (s := Finset.range (2 * n))]
  · have hsplit : 2 * n = (2 * n - 1) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ]
    have hlast : ((binSquareWord n (2 * n - 1)).val : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n - 1 + 1) =
        ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
      have h1 : binSquareWord n (2 * n - 1) = 1 := by
        change (if 2 * n - 1 < n - 1 ∨ 2 * n - 1 = 2 * n - 1 then (1 : Fin 2) else 0) = 1
        simp
      rw [h1, show 2 * n - 1 + 1 = n * 2 by omega, pow_mul]; norm_num
    have hpref : ∑ k ∈ Finset.range (2 * n - 1),
        ((binSquareWord n k).val : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) =
        ∑ k ∈ Finset.range (n - 1), (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n - 1 ≤ 2 * n - 1))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < n - 1 := Finset.mem_range.mp hk
        have h1 : binSquareWord n k = 1 := by
          change (if k < n - 1 ∨ k = 2 * n - 1 then (1 : Fin 2) else 0) = 1; simp [hlt]
        simp [h1]
      · intro k hk hnot
        have h1 : k < 2 * n - 1 := Finset.mem_range.mp hk
        have h2 : ¬ (k < n - 1) := by simpa [Finset.mem_range] using hnot
        have h0 : binSquareWord n k = 0 := by
          change (if k < n - 1 ∨ k = 2 * n - 1 then (1 : Fin 2) else 0) = 0
          simp [h2, show k ≠ 2 * n - 1 by omega]
        simp [h0]
    rw [hlast, hpref, sum_inv_two_pow (n - 1)]
    have hpow : (2 : ℝ)⁻¹ ^ (n - 1) = 2 * (2 : ℝ)⁻¹ ^ n := by
      have hn' : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn', pow_succ]
      ring
    rw [hpow]; ring
  · intro k hk
    have hge : 2 * n ≤ k := by simpa [Finset.mem_range] using hk
    have h0 : binSquareWord n k = 0 := by
      change (if k < n - 1 ∨ k = 2 * n - 1 then (1 : Fin 2) else 0) = 0
      simp [show ¬ (k < n - 1) by omega, show k ≠ 2 * n - 1 by omega]
    simp [h0]

private theorem mem_squareNBT_trans (s : Fin 3) (a : Fin 2)
    (u : VarUpdate (Fin 3) (Fin 2)) (s' : Fin 3) :
    (u, s') ∈ squareNBT.toOmegaNBT.trans s a ↔
      (s, a, u, s') ∈
        ([(0, 1, sqInit, 1),
          (1, 1, sqLoop1, 1),
          (1, 0, sqMid, 2),
          (2, 0, sqLoop0, 2)] :
          List (Fin 3 × Fin 2 × VarUpdate (Fin 3) (Fin 2) × Fin 3)) :=
  Iff.rfl

/-- Figure 5 ω-SST `squareNBT` maps `1^n 0^ω` to `1^{n-1} 0^n 1 0^ω` for all `n ≥ 1`. -/
theorem squareNBT_rel_binWord (n : ℕ) (hn : 1 ≤ n) :
    (binWord n, binSquareWord n) ∈ squareNBT.rel := by
  let ρ : ωSequence (Fin 3) := ⟨fun k => if k = 0 then 0 else if k ≤ n then 1 else 2⟩
  let us : ωSequence (VarUpdate (Fin 3) (Fin 2)) :=
    ⟨fun k => if k = 0 then sqInit else if k < n then sqLoop1 else if k = n then sqMid else sqLoop0⟩
  have hrun : squareNBT.toOmegaNBT.toOmegaNSSTBase.Run (binWord n) ρ us := by
    refine ⟨by change (0 : Fin 3) ∈ [0]; decide, fun k => ?_⟩
    refine (mem_squareNBT_trans (ρ k) (binWord n k) (us k) (ρ (k + 1))).mpr ?_
    by_cases h0 : k = 0
    · subst h0
      have hw : binWord n 0 = 1 := by
        change (if 0 < n then (1 : Fin 2) else 0) = 1; simp [show 0 < n by omega]
      have hρ1 : ρ 1 = 1 := by
        change (if (1 : ℕ) = 0 then (0 : Fin 3) else if 1 ≤ n then 1 else 2) = 1; simp [hn]
      rw [hw, hρ1]; simp [ρ, us]
    · by_cases hlt : k < n
      · have hw : binWord n k = 1 := by
          change (if k < n then (1 : Fin 2) else 0) = 1; simp [hlt]
        have hρk : ρ k = 1 := by
          change (if k = 0 then (0 : Fin 3) else if k ≤ n then 1 else 2) = 1
          simp [h0, show k ≤ n by omega]
        have hρk1 : ρ (k + 1) = 1 := by
          change (if k + 1 = 0 then (0 : Fin 3) else if k + 1 ≤ n then 1 else 2) = 1
          simp [show k + 1 ≤ n by omega]
        have husk : us k = sqLoop1 := by
          change (if k = 0 then _ else if k < n then _ else _) = _; simp [h0, hlt]
        rw [hw, hρk, hρk1, husk]; simp
      · by_cases heq : k = n
        · subst k
          have hw : binWord n n = 0 := by
            change (if n < n then (1 : Fin 2) else 0) = 0; simp
          have hρk : ρ n = 1 := by
            change (if n = 0 then (0 : Fin 3) else if n ≤ n then 1 else 2) = 1; simp [h0]
          have hρk1 : ρ (n + 1) = 2 := by
            change (if n + 1 = 0 then (0 : Fin 3) else if n + 1 ≤ n then 1 else 2) = 2; simp
          have husk : us n = sqMid := by
            change (if n = 0 then _ else if n < n then _ else if n = n then _ else _) = _
            simp [h0]
          rw [hw, hρk, hρk1, husk]; simp
        · have hw : binWord n k = 0 := by
            change (if k < n then (1 : Fin 2) else 0) = 0; simp [hlt]
          have hρk : ρ k = 2 := by
            change (if k = 0 then (0 : Fin 3) else if k ≤ n then 1 else 2) = 2
            simp [h0, show ¬ (k ≤ n) by omega]
          have hρk1 : ρ (k + 1) = 2 := by
            change (if k + 1 = 0 then (0 : Fin 3) else if k + 1 ≤ n then 1 else 2) = 2
            simp [show ¬ (k + 1 ≤ n) by omega]
          have husk : us k = sqLoop0 := by
            change (if k = 0 then _ else if k < n then _ else if k = n then _ else _) = _
            simp [h0, hlt, heq]
          rw [hw, hρk, hρk1, husk]; simp
  have hacc : (ρ.infOcc ∩ squareNBT.toOmegaNBT.accept).Nonempty := by
    refine ⟨2, ?_, by change (2 : Fin 3) ∈ [1, 2]; decide⟩
    change ∃ᶠ k in atTop, ρ k = 2
    rw [Filter.frequently_atTop]; intro N
    refine ⟨max N (n + 1), le_max_left _ _, ?_⟩
    have hge : n + 1 ≤ max N (n + 1) := le_max_right _ _
    change (if max N (n + 1) = 0 then (0 : Fin 3) else if max N (n + 1) ≤ n then 1 else 2) = 2
    simp [show max N (n + 1) ≠ 0 by omega, show ¬ (max N (n + 1) ≤ n) by omega]
  have hval_le : ∀ t, 1 ≤ t → t ≤ n →
      runVal us t 0 = List.replicate (t - 1) 1 ∧ runVal us t 1 = List.replicate t 0 := by
    intro t ht1 htn
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        rw [runVal_succ, runVal_zero]
        have hu0 : us 0 = sqInit := rfl
        rw [hu0]; simp [Valuation.apply_var, sqInit, Valuation.empty_var]
      | succ t' =>
        obtain ⟨hx, hy⟩ := ih (by omega) (by omega)
        rw [runVal_succ]
        have hut : us (t' + 1) = sqLoop1 := by
          dsimp only [us]; simp [show t' + 1 < n by omega]
        rw [hut]
        refine ⟨?_, ?_⟩
        · simp only [Valuation.apply_var, sqLoop1, Valuation.evalWord_cons_inl,
            Valuation.evalWord_cons_inr, Valuation.evalWord_nil, hx, Nat.add_sub_cancel,
            List.replicate_succ']
        · simp only [Valuation.apply_var, sqLoop1, Valuation.evalWord_cons_inl,
            Valuation.evalWord_cons_inr, Valuation.evalWord_nil, hy, List.replicate_succ']
  let pre : List (Fin 2) := List.replicate (n - 1) 1 ++ List.replicate n 0 ++ [1]
  have hval_mid : runVal us (n + 1) 0 = pre := by
    obtain ⟨hx, hy⟩ := hval_le n hn le_rfl
    rw [runVal_succ]
    have hun : us n = sqMid := by dsimp only [us]; simp [show n ≠ 0 by omega]
    rw [hun]
    simp [Valuation.apply_var, sqMid, hx, hy, pre, List.append_assoc]
  have hval_ge : ∀ k, runVal us (n + 1 + k) 0 = pre ++ (List.range k).map (fun _ => 0) := by
    intro k
    induction k with
    | zero => simpa using hval_mid
    | succ k ih =>
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, runVal_succ]
      have huk : us (n + 1 + k) = sqLoop0 := by
        dsimp only [us]; simp [show ¬ (n + 1 + k < n) by omega, show n + 1 + k ≠ n by omega]
      rw [huk]
      simp [Valuation.apply_var, sqLoop0, ih, List.range_succ, List.append_assoc]
  have hpre_eq : binSquareWord n = prependList pre ⟨fun _ => 0⟩ := by
    apply ωSequence.ext; intro k
    have hplen : pre.length = 2 * n := by simp [pre]; omega
    change (if k < n - 1 ∨ k = 2 * n - 1 then (1 : Fin 2) else 0) =
      (if h : k < pre.length then pre[k] else 0)
    by_cases h1 : k < n - 1
    · simp only [h1, true_or, ↓reduceIte, show k < pre.length by omega, ↓reduceDIte]
      simp only [pre]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
    · by_cases h2 : k < 2 * n - 1
      · simp only [h1, show k ≠ 2 * n - 1 by omega, or_self, ↓reduceIte,
          show k < pre.length by omega, ↓reduceDIte]
        simp only [pre]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_replicate]
      · by_cases h3 : k = 2 * n - 1
        · subst h3
          simp only [or_true, ↓reduceIte, show 2 * n - 1 < pre.length by omega, ↓reduceDIte]
          simp only [pre]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        · simp [h1, h3, show ¬ (k < pre.length) by omega]
  exact ⟨ρ, us, ⟨hrun, hacc⟩, convergesTo_of_prepend (n + 1) pre ⟨fun _ => 0⟩
    (fun m => squareNBT.toOmegaNBT.toOmegaNSSTBase.outputSeq_prefix_succ hrun m) hval_ge hpre_eq⟩

/-- `squareNBT` is deterministic, hence defines a regular function (`IsFunctionalRel`). -/
theorem squareNBT_isFunctional : IsFunctionalRel squareNBT.rel := by
  have hdet : ∀ {s : Fin 3} {a : Fin 2} {u₁ u₂ : VarUpdate (Fin 3) (Fin 2)} {s₁ s₂ : Fin 3},
      (u₁, s₁) ∈ squareNBT.toOmegaNBT.trans s a →
      (u₂, s₂) ∈ squareNBT.toOmegaNBT.trans s a → u₁ = u₂ ∧ s₁ = s₂ := by
    intro s a u₁ u₂ s₁ s₂ h₁ h₂
    rw [mem_squareNBT_trans] at h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ |
        ⟨hs1, ha1, hu1, ht1⟩ <;>
    rcases h₂ with ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩ |
        ⟨hs2, ha2, hu2, ht2⟩
    all_goals first
      | exact ⟨hu1.trans hu2.symm, ht1.trans ht2.symm⟩
      | exact absurd (hs1.symm.trans hs2) (by decide)
      | exact absurd (ha1.symm.trans ha2) (by decide)
  rintro w v₁ v₂ ⟨ρ₁, us₁, ⟨hr₁, _⟩, hconv₁⟩ ⟨ρ₂, us₂, ⟨hr₂, _⟩, hconv₂⟩
  have hρ : ∀ k, ρ₁ k = ρ₂ k := by
    intro k
    induction k with
    | zero =>
      have h1 : ρ₁ 0 = (0 : Fin 3) := List.mem_singleton.mp hr₁.start
      have h2 : ρ₂ 0 = (0 : Fin 3) := List.mem_singleton.mp hr₂.start
      exact h1.trans h2.symm
    | succ k ih =>
      have h1 := hr₁.step k
      have h2 := hr₂.step k
      rw [← ih] at h2
      exact (hdet h1 h2).2
  have hus : us₁ = us₂ := ωSequence.ext fun k => by
    have h1 := hr₁.step k
    have h2 := hr₂.step k
    rw [← hρ k] at h2
    exact (hdet h1 h2).1
  rw [hus] at hconv₁
  exact hconv₁.unique hconv₂

/-- By Theorem 1 (`thm:mso_nsst_eq`), `squareNBT.rel` is a regular function
(`IsRegularFunction`). -/
theorem squareNBT_isRegularFunction : IsRegularFunction squareNBT.rel :=
  (isRegularFunction_iff_isFunctionalNBTDefinable squareNBT.rel).mpr
    ⟨⟨Fin squareNBT.numStates, Fin squareNBT.numVars, inferInstance, inferInstance,
      squareNBT.toOmegaNBT, finNBT_toOmegaNBT_updates_finite squareNBT, rfl⟩,
      squareNBT_isFunctional⟩

/-- Nondeterministic finite-state generalized sequential machine (ω-GSM) over infinite strings:
each transition reads one input letter and appends a bounded-length finite output word directly to
the output stream (with Büchi acceptance). -/
structure OmegaGSM (A B S : Type*) where
  /-- Initial states. -/
  init : Set S
  /-- Büchi accepting states. -/
  accept : Set S
  /-- Transition relation `s --(a / u)--> s'`. -/
  trans : S → A → Set (List B × S)
  /-- Uniform finite bound on the output word emitted per transition. -/
  bounded : ∃ M : ℕ, ∀ s a u s', (u, s') ∈ trans s a → u.length ≤ M

/-- Relation implemented by an `OmegaGSM`. -/
@[expose] def OmegaGSM.rel {A B S : Type*} (G : OmegaGSM A B S) :
    Set (ωSequence A × ωSequence B) :=
  { p | ∃ (ρ : ωSequence S) (us : ωSequence (List B)),
      ρ 0 ∈ G.init ∧
      (∀ k, (us k, ρ (k + 1)) ∈ G.trans (ρ k) (p.1 k)) ∧
      (ρ.infOcc ∩ G.accept).Nonempty ∧
      ConvergesTo (fun n => (List.range n).flatMap us) p.2 }

/-- A relation on ω-strings is GSM-definable if implemented by some finite-state `OmegaGSM`. -/
@[expose] def IsGSMDefinable {A B : Type*} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ (S : Type) (_ : Finite S) (G : OmegaGSM A B S), G.rel = R

/-- **Figure 5 caption (`fig:sst-square`, `main.tex:1057`)**: the binary squaring relation
`squareNBT.rel` cannot be expressed by any finite-state (even nondeterministic) generalized
sequential machine (`¬ IsGSMDefinable squareNBT.rel`). -/
theorem squareNBT_not_gsmDefinable : ¬ IsGSMDefinable squareNBT.rel := by
  rintro ⟨S, hFinS, G, hG⟩
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨M, hM⟩ := G.bounded
  let N := Fintype.card S
  let n := (M + 1) * N + 2
  have hN_le : N ≤ (M + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos M)
  have hMN_le : N * M ≤ (M + 1) * N := by
    rw [Nat.mul_comm N M]; exact Nat.mul_le_mul_right N (Nat.le_succ M)
  have hn : 1 ≤ n := by omega
  have hmem : (binWord n, binSquareWord n) ∈ G.rel := by
    rw [hG]; exact squareNBT_rel_binWord n hn
  obtain ⟨ρ, us, hinit, htr, ⟨qAcc, hqInf, hqAcc⟩, hconv⟩ := hmem
  have hpig : ∃ i j : Fin (N + 1), i ≠ j ∧ ρ i.val = ρ j.val :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) => ρ k.val) (by simp [N])
  obtain ⟨i₀, j₀, hne, heq⟩ := hpig
  obtain ⟨i, j, hij, hjN, hρij⟩ : ∃ i j, i < j ∧ j ≤ N ∧ ρ i = ρ j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i₀.val, j₀.val, hlt, by omega, heq⟩
    · exact ⟨j₀.val, i₀.val, hgt, by omega, heq.symm⟩
  let d := j - i
  have hd : 1 ≤ d := by omega
  -- Splice the `1`-cycle `i .. j-1` once to produce a valid accepting run on `binWord (n + d)`.
  let ρ' : ωSequence S :=
    ⟨fun k => if k < j then ρ k else if k < j + d then ρ (i + (k - j)) else ρ (k - d)⟩
  let us' : ωSequence (List (Fin 2)) :=
    ⟨fun k => if k < j then us k else if k < j + d then us (i + (k - j)) else us (k - d)⟩
  have htr' : ∀ k, (us' k, ρ' (k + 1)) ∈ G.trans (ρ' k) (binWord (n + d) k) := by
    intro k
    by_cases h1 : k < j
    · have hbw : binWord (n + d) k = binWord n k := by
        change (if k < n + d then (1 : Fin 2) else 0) = (if k < n then 1 else 0)
        simp [show k < n + d by omega, show k < n by omega]
      have hρk : ρ' k = ρ k := by change (if k < j then _ else _) = _; simp [h1]
      have husk : us' k = us k := by change (if k < j then _ else _) = _; simp [h1]
      have hρk1 : ρ' (k + 1) = ρ (k + 1) := by
        by_cases h1' : k + 1 < j
        · change (if k + 1 < j then _ else _) = _; simp [h1']
        · have heqk : k + 1 = j := by omega
          change (if k + 1 < j then _ else if k + 1 < j + d then _ else _) = _
          rw [heqk]; simp [show j < j + d by omega, hρij]
      rw [hbw, hρk, husk, hρk1]; exact htr k
    · by_cases h2 : k < j + d
      · have hbw : binWord (n + d) k = binWord n (i + (k - j)) := by
          change (if k < n + d then (1 : Fin 2) else 0) = (if i + (k - j) < n then 1 else 0)
          simp [show k < n + d by omega, show i + (k - j) < n by omega]
        have hρk : ρ' k = ρ (i + (k - j)) := by
          change (if k < j then _ else if k < j + d then _ else _) = _; simp [h1, h2]
        have husk : us' k = us (i + (k - j)) := by
          change (if k < j then _ else if k < j + d then _ else _) = _; simp [h1, h2]
        have hρk1 : ρ' (k + 1) = ρ (i + (k - j) + 1) := by
          by_cases h2' : k + 1 < j + d
          · change (if k + 1 < j then _ else if k + 1 < j + d then _ else _) = _
            simp [show ¬ (k + 1 < j) by omega, h2', show i + (k + 1 - j) = i + (k - j) + 1 by omega]
          · change (if k + 1 < j then _ else if k + 1 < j + d then _ else _) = _
            simp [show ¬ (k + 1 < j) by omega, h2', show k + 1 - d = j by omega,
              show i + (k - j) + 1 = j by omega]
        rw [hbw, hρk, husk, hρk1]; exact htr (i + (k - j))
      · have hbw : binWord (n + d) k = binWord n (k - d) := by
          change (if k < n + d then (1 : Fin 2) else 0) = (if k - d < n then 1 else 0)
          by_cases hk : k < n + d <;> simp [hk, show k - d < n ↔ k < n + d by omega]
        have hρk : ρ' k = ρ (k - d) := by
          change (if k < j then _ else if k < j + d then _ else _) = _; simp [h1, h2]
        have husk : us' k = us (k - d) := by
          change (if k < j then _ else if k < j + d then _ else _) = _; simp [h1, h2]
        have hρk1 : ρ' (k + 1) = ρ (k - d + 1) := by
          change (if k + 1 < j then _ else if k + 1 < j + d then _ else _) = _
          simp [show ¬ (k + 1 < j) by omega, show ¬ (k + 1 < j + d) by omega,
            show k + 1 - d = k - d + 1 by omega]
        rw [hbw, hρk, husk, hρk1]; exact htr (k - d)
  have hacc' : (ρ'.infOcc ∩ G.accept).Nonempty := by
    refine ⟨qAcc, ?_, hqAcc⟩
    change ∃ᶠ k in atTop, ρ' k = qAcc
    change ∃ᶠ k in atTop, ρ k = qAcc at hqInf
    rw [Filter.frequently_atTop] at hqInf ⊢
    intro K
    obtain ⟨m, hm, hqm⟩ := hqInf (max K j)
    refine ⟨m + d, by omega, ?_⟩
    have hm1 : ¬ (m + d < j) := by omega
    have hm2 : ¬ (m + d < j + d) := by omega
    change (if m + d < j then _ else if m + d < j + d then _ else ρ (m + d - d)) = qAcc
    simp [hm1, hm2, hqm]
  -- Compute the cycle output `C` and show every letter in `C` is `1`.
  let preA := (List.range i).flatMap us
  let cycC := (List.range d).flatMap fun t => us (i + t)
  have hflat_split : ∀ (a b : ℕ) (f : ℕ → List (Fin 2)),
      (List.range (a + b)).flatMap f =
        (List.range a).flatMap f ++ (List.range b).flatMap (fun t => f (a + t)) := by
    intro a b f
    induction b with
    | zero => simp
    | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.flatMap_append,
        List.range_succ, List.flatMap_append, ih, List.append_assoc]
      simp
  have hlen_le : ∀ m, ((List.range m).flatMap us).length ≤ m * M := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
      have hstep := hM (ρ m) (binWord n m) (us m) (ρ (m + 1)) (htr m)
      calc ((List.range m).flatMap us).length + (us m).length
          ≤ m * M + M := Nat.add_le_add ih hstep
        _ = (m + 1) * M := by ring
  have hAC_eq : preA ++ cycC = (List.range j).flatMap us := by
    have h := hflat_split i d us
    rw [show i + d = j by omega] at h
    exact h.symm
  have hAC_len : (preA ++ cycC).length ≤ n - 1 := by
    rw [hAC_eq]
    have h1 := hlen_le j
    have h2 : j * M ≤ N * M := Nat.mul_le_mul_right M hjN
    omega
  have hAC_ones : ∀ x ∈ preA ++ cycC, x = 1 := by
    intro x hx
    rw [hAC_eq, List.mem_iff_getElem] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have htk : (List.range j).flatMap us =
        (binSquareWord n).take ((List.range j).flatMap us).length := hconv.1 j
    have hp' : p < ((binSquareWord n).take ((List.range j).flatMap us).length).length := by
      simpa [← htk] using hp
    have hget := congrArg (fun l : List (Fin 2) => l.getD p 0) htk
    have hl : ((List.range j).flatMap us).getD p 0 = ((List.range j).flatMap us)[p]'hp := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
    have hr : ((binSquareWord n).take ((List.range j).flatMap us).length).getD p 0 =
        binSquareWord n p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']; simp
    rw [hl, hr] at hget
    rw [hget]
    have hplt : p < n - 1 := by rw [← hAC_eq] at hp; omega
    change (if p < n - 1 ∨ p = 2 * n - 1 then (1 : Fin 2) else 0) = 1
    simp [hplt]
  have hcyc_rep : cycC = List.replicate cycC.length 1 :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hAC_ones x (List.mem_append_right _ hx)⟩
  -- The spliced run converges to `prependList cycC (binSquareWord n)`.
  let v' : ωSequence (Fin 2) := prependList cycC (binSquareWord n)
  have hpref_shift : ∀ m ≥ j,
      (List.range (m + d)).flatMap us' = cycC ++ (List.range m).flatMap us := by
    intro m hm
    have h1 : (List.range (j + d)).flatMap us' = preA ++ cycC ++ cycC := by
      rw [hflat_split j d us']
      have hleft : (List.range j).flatMap us' = preA ++ cycC := by
        rw [hAC_eq]; apply List.flatMap_congr; intro t ht
        have htl : t < j := List.mem_range.mp ht
        change (if t < j then _ else _) = _; simp [htl]
      have hright : (List.range d).flatMap (fun t => us' (j + t)) = cycC := by
        apply List.flatMap_congr; intro t ht
        have htl : t < d := List.mem_range.mp ht
        change (if j + t < j then _ else if j + t < j + d then _ else _) = _
        simp [show ¬ (j + t < j) by omega, show j + t < j + d by omega]
      rw [hleft, hright]
    have hcomm : preA ++ cycC = cycC ++ preA := by
      have ha : preA = List.replicate preA.length 1 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hAC_ones x (List.mem_append_left _ hx)⟩
      rw [ha, hcyc_rep, ← List.replicate_add, ← List.replicate_add, Nat.add_comm]
    have hrot : preA ++ cycC ++ cycC = cycC ++ (preA ++ cycC) :=
      calc (preA ++ cycC) ++ cycC = (cycC ++ preA) ++ cycC := by rw [hcomm]
        _ = cycC ++ (preA ++ cycC) := List.append_assoc _ _ _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show j + k + d = (j + d) + k by omega, hflat_split (j + d) k us', h1, hrot,
      hflat_split j k us, ← hAC_eq, List.append_assoc]
    congr 1; congr 1
    apply List.flatMap_congr; intro t _
    change (if j + d + t < j then _ else if j + d + t < j + d then _ else _) = _
    simp [show ¬ (j + d + t < j) by omega, show ¬ (j + d + t < j + d) by omega,
      show j + d + t - d = j + t by omega]
  have htake_v' : ∀ m ≥ j,
      (List.range (m + d)).flatMap us' = v'.take ((List.range (m + d)).flatMap us').length := by
    intro m hm
    have hcm : (List.range m).flatMap us =
        (binSquareWord n).take ((List.range m).flatMap us).length := hconv.1 m
    rw [hpref_shift m hm, hcm, List.length_append]
    apply List.ext_getElem (by simp)
    intro p hp1 hp2
    have hget_rhs : (v'.take (cycC.length +
        ((binSquareWord n).take ((List.range m).flatMap us).length).length))[p]'hp2 = v' p := by
      simp
    rw [hget_rhs]
    by_cases hp : p < cycC.length
    · rw [List.getElem_append_left hp]; simp [v', prependList, hp]
    · rw [List.getElem_append_right (Nat.not_lt.mp hp)]; simp [v', prependList, hp]
  have hconv' : ConvergesTo (fun m => (List.range m).flatMap us') v' := by
    refine ⟨fun m => ?_, fun k => ?_⟩
    · dsimp only
      by_cases hm : j + d ≤ m
      · have h := htake_v' (m - d) (by omega)
        rwa [show m - d + d = m by omega] at h
      · have hle : m ≤ j + d := by omega
        have hpref : (List.range m).flatMap us' <+: (List.range (j + d)).flatMap us' := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
          rw [ht, hflat_split]; exact List.prefix_append _ _
        obtain ⟨rest, hrest⟩ := hpref
        have hjd := htake_v' j le_rfl
        have hlen : ((List.range m).flatMap us').length ≤
            ((List.range (j + d)).flatMap us').length := by
          rw [← hrest]; simp
        have htk := congrArg (List.take ((List.range m).flatMap us').length) hjd
        conv_lhs at htk => rw [← hrest, List.take_left]
        conv_rhs at htk => rw [ωSequence.take_take, Nat.min_eq_right hlen]
        exact htk
    · obtain ⟨m, hm⟩ := hconv.2 k
      dsimp only at hm
      refine ⟨max m j + d, ?_⟩
      dsimp only
      rw [hpref_shift (max m j) (le_max_right _ _), List.length_append]
      have hmono : ((List.range m).flatMap us).length ≤
          ((List.range (max m j)).flatMap us).length := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left m j)
        rw [ht, hflat_split, List.length_append]; omega
      omega
  have hv'_mem : (binWord (n + d), v') ∈ squareNBT.rel := by
    rw [← hG]
    refine ⟨ρ', us', ?_, htr', hacc', hconv'⟩
    change (if 0 < j then ρ 0 else _) ∈ G.init
    simp [show 0 < j by omega, hinit]
  have hv'_eq : v' = binSquareWord (n + d) :=
    squareNBT_isFunctional (binWord (n + d)) v' (binSquareWord (n + d)) hv'_mem
      (squareNBT_rel_binWord (n + d) (by omega))
  -- Compare bit positions to obtain `1 = 0`.
  set r := cycC.length
  rcases lt_trichotomy r d with hlt | heq | hgt
  · have hbit := congrArg (fun w : ωSequence (Fin 2) => w (r + (n - 1))) hv'_eq
    have hl : v' (r + (n - 1)) = 0 := by
      change (if h : r + (n - 1) < r then _ else binSquareWord n (r + (n - 1) - r)) = 0
      simp only [show ¬ (r + (n - 1) < r) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      change (if n - 1 < n - 1 ∨ n - 1 = 2 * n - 1 then (1 : Fin 2) else 0) = 0
      simp [show n - 1 ≠ 2 * n - 1 by omega]
    have hr : binSquareWord (n + d) (r + (n - 1)) = 1 := by
      change (if r + (n - 1) < n + d - 1 ∨ r + (n - 1) = 2 * (n + d) - 1
        then (1 : Fin 2) else 0) = 1
      simp [show r + (n - 1) < n + d - 1 by omega]
    rw [hl, hr] at hbit; exact absurd hbit (by decide)
  · have hbit := congrArg (fun w : ωSequence (Fin 2) => w (r + (2 * n - 1))) hv'_eq
    have hl : v' (r + (2 * n - 1)) = 1 := by
      change (if h : r + (2 * n - 1) < r then _ else binSquareWord n (r + (2 * n - 1) - r)) = 1
      simp only [show ¬ (r + (2 * n - 1) < r) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      change (if 2 * n - 1 < n - 1 ∨ 2 * n - 1 = 2 * n - 1 then (1 : Fin 2) else 0) = 1
      simp
    have hr : binSquareWord (n + d) (r + (2 * n - 1)) = 0 := by
      change (if r + (2 * n - 1) < n + d - 1 ∨ r + (2 * n - 1) = 2 * (n + d) - 1
        then (1 : Fin 2) else 0) = 0
      simp [show ¬ (r + (2 * n - 1) < n + d - 1) by omega,
        show r + (2 * n - 1) ≠ 2 * (n + d) - 1 by omega]
    rw [hl, hr] at hbit; exact absurd hbit (by decide)
  · have hbit := congrArg (fun w : ωSequence (Fin 2) => w (n + d - 1)) hv'_eq
    have hl : v' (n + d - 1) = 1 := by
      change (if h : n + d - 1 < r then cycC[n + d - 1]
        else binSquareWord n (n + d - 1 - r)) = 1
      by_cases hk : n + d - 1 < r
      · simp only [hk, ↓reduceDIte]
        exact hAC_ones _ (List.mem_append_right _ (List.getElem_mem hk))
      · simp only [hk, ↓reduceDIte]
        change (if n + d - 1 - r < n - 1 ∨ n + d - 1 - r = 2 * n - 1 then (1 : Fin 2) else 0) = 1
        simp [show n + d - 1 - r < n - 1 by omega]
    have hr : binSquareWord (n + d) (n + d - 1) = 0 := by
      change (if n + d - 1 < n + d - 1 ∨ n + d - 1 = 2 * (n + d) - 1 then (1 : Fin 2) else 0) = 0
      simp [show n + d - 1 ≠ 2 * (n + d) - 1 by omega]
    rw [hl, hr] at hbit; exact absurd hbit (by decide)

/-! ### Part 4: Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Constant ω-sequence `c^ω`. -/
@[expose] def constWord {A : Type*} (c : A) : ωSequence A := ⟨fun _ => c⟩

/-- Single-variable append-literal update `x := x c`. -/
@[expose] def uLit1 {b : ℕ} (c : Fin b) : VarUpdate (Fin 1) (Fin b) :=
  fun _ => [Sum.inl 0, Sum.inr c]

private theorem isCopyless_uLit1 {b : ℕ} (c : Fin b) : (uLit1 c).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x h₁ h₂
  have hy1 : y₁ = 0 := Fin.eq_zero y₁
  have hy2 : y₂ = 0 := Fin.eq_zero y₂
  subst hy1; subst hy2
  have hi : ∀ i : Fin (uLit1 c 0).length, (uLit1 c 0)[i] = Sum.inl x → i.val = 0 := by
    intro i hi
    rcases h0 : i.val with _ | _ | k
    · rfl
    · have hi' : i = ⟨1, by simp [uLit1]⟩ := Fin.ext h0; subst hi'; simp [uLit1] at hi
    · have := i.isLt; simp [uLit1] at this; omega
  exact ⟨rfl, (hi i₁ h₁).trans (hi i₂ h₂).symm⟩

/-- 1-state `FinNBT 2 2` flipping every bit (`0 ↦ 1`, `1 ↦ 0`). -/
@[expose] def bitFlipNBT : FinNBT 2 2 where
  numStates := 1
  numVars := 1
  outVar := 0
  init := [0]
  accept := [0]
  trans := [(0, 0, uLit1 1, 0), (0, 1, uLit1 0, 0)]
  copyless := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact isCopyless_uLit1 _
  appendOnly := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact ⟨_, rfl⟩

/-- Distinct 2-state `FinNBT 2 2` implementing the same bit-flipping relation as `bitFlipNBT`. -/
@[expose] def bitFlipNBT2 : FinNBT 2 2 where
  numStates := 2
  numVars := 1
  outVar := 0
  init := [0]
  accept := [0, 1]
  trans :=
    [(0, 0, uLit1 1, 1), (0, 1, uLit1 0, 1),
     (1, 0, uLit1 1, 0), (1, 1, uLit1 0, 0)]
  copyless := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact isCopyless_uLit1 _
  appendOnly := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- 1-state identity `FinNBT 2 2`. -/
@[expose] def idNBT2 : FinNBT 2 2 where
  numStates := 1
  numVars := 1
  outVar := 0
  init := [0]
  accept := [0]
  trans := [(0, 0, uLit1 0, 0), (0, 1, uLit1 1, 0)]
  copyless := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact isCopyless_uLit1 _
  appendOnly := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private theorem relPow_one_eq {A : Type*} (R : Set (ωSequence A × ωSequence A)) :
    relPow R 1 = R := by
  ext ⟨x, y⟩; simp [relPow_succ, relPow_zero, mem_relComp]

private theorem runVal_uLit1 {b : ℕ} (f : ℕ → Fin b) (n : ℕ) :
    runVal (⟨fun k => uLit1 (f k)⟩ : ωSequence (VarUpdate (Fin 1) (Fin b))) n 0 =
      (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runVal_succ]
    simp [Valuation.apply_var, uLit1, ih, List.range_succ]

private theorem convergesTo_uLit1 {b : ℕ} (f : ℕ → Fin b) :
    ConvergesTo
      (fun n => runVal (⟨fun k => uLit1 (f k)⟩ : ωSequence (VarUpdate (Fin 1) (Fin b))) n 0)
      ⟨f⟩ := by
  refine ⟨fun n => ?_, fun k => ⟨k, by dsimp only; rw [runVal_uLit1]; simp⟩⟩
  dsimp only
  rw [runVal_uLit1]
  apply List.ext_getElem (by simp)
  intro i hi _; simp

private theorem mem_bitFlipNBT_trans (s : Fin 1) (a : Fin 2)
    (u : VarUpdate (Fin 1) (Fin 2)) (s' : Fin 1) :
    (u, s') ∈ bitFlipNBT.toOmegaNBT.trans s a ↔
      (s, a, u, s') ∈ ([(0, 0, uLit1 1, 0), (0, 1, uLit1 0, 0)] :
        List (Fin 1 × Fin 2 × VarUpdate (Fin 1) (Fin 2) × Fin 1)) := Iff.rfl

private theorem mem_bitFlipNBT2_trans (s : Fin 2) (a : Fin 2)
    (u : VarUpdate (Fin 1) (Fin 2)) (s' : Fin 2) :
    (u, s') ∈ bitFlipNBT2.toOmegaNBT.trans s a ↔
      (s, a, u, s') ∈ ([(0, 0, uLit1 1, 1), (0, 1, uLit1 0, 1),
        (1, 0, uLit1 1, 0), (1, 1, uLit1 0, 0)] :
        List (Fin 2 × Fin 2 × VarUpdate (Fin 1) (Fin 2) × Fin 2)) := Iff.rfl

private theorem mem_idNBT2_trans (s : Fin 1) (a : Fin 2)
    (u : VarUpdate (Fin 1) (Fin 2)) (s' : Fin 1) :
    (u, s') ∈ idNBT2.toOmegaNBT.trans s a ↔
      (s, a, u, s') ∈ ([(0, 0, uLit1 0, 0), (0, 1, uLit1 1, 0)] :
        List (Fin 1 × Fin 2 × VarUpdate (Fin 1) (Fin 2) × Fin 1)) := Iff.rfl

private theorem bitFlipNBT_rel_iff (w v : ωSequence (Fin 2)) :
    (w, v) ∈ bitFlipNBT.rel ↔ ∀ k, v k = if w k = 0 then 1 else 0 := by
  constructor
  · rintro ⟨ρ, us, ⟨hr, _⟩, hconv⟩
    have hus : us = (⟨fun k => uLit1 (if w k = 0 then 1 else 0)⟩ :
        ωSequence (VarUpdate (Fin 1) (Fin 2))) := by
      apply ωSequence.ext; intro k
      change us k = uLit1 (if w k = 0 then 1 else 0)
      have hk := (mem_bitFlipNBT_trans (ρ k) (w k) (us k) (ρ (k + 1))).mp (hr.step k)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hk | hk
      · have hw0 : w k = 0 := congrArg (fun t => t.2.1) hk
        have hu : us k = uLit1 1 := congrArg (fun t => t.2.2.1) hk
        rw [hw0, hu]; rfl
      · have hw1 : w k = 1 := congrArg (fun t => t.2.1) hk
        have hu : us k = uLit1 0 := congrArg (fun t => t.2.2.1) hk
        rw [hw1, hu]; rfl
    rw [hus] at hconv
    intro k; exact congrArg (fun s => s k)
      (hconv.unique (convergesTo_uLit1 (fun k => if w k = 0 then 1 else 0)))
  · intro hv
    have hv' : v = ⟨fun k => if w k = 0 then 1 else 0⟩ := ωSequence.ext hv
    subst hv'
    let ρ : ωSequence (Fin 1) := ⟨fun _ => 0⟩
    let us : ωSequence (VarUpdate (Fin 1) (Fin 2)) := ⟨fun k => uLit1 (if w k = 0 then 1 else 0)⟩
    refine ⟨ρ, us, ⟨⟨by change (0 : Fin 1) ∈ [0]; decide, fun k => ?_⟩,
      ⟨(0 : Fin 1), Filter.Frequently.of_forall (fun _ => rfl),
        by change (0 : Fin 1) ∈ [0]; decide⟩⟩,
      convergesTo_uLit1 (fun k => if w k = 0 then 1 else 0)⟩
    refine (mem_bitFlipNBT_trans (ρ k) (w k) (us k) (ρ (k + 1))).mpr ?_
    rcases fin2_cases (w k) with h | h <;> simp [ρ, us, h]

private theorem bitFlipNBT2_rel_eq : bitFlipNBT2.rel = bitFlipNBT.rel := by
  ext ⟨w, v⟩
  rw [bitFlipNBT_rel_iff]
  constructor
  · rintro ⟨ρ, us, ⟨hr, _⟩, hconv⟩
    have hus : us = (⟨fun k => uLit1 (if w k = 0 then 1 else 0)⟩ :
        ωSequence (VarUpdate (Fin 1) (Fin 2))) := by
      apply ωSequence.ext; intro k
      change us k = uLit1 (if w k = 0 then 1 else 0)
      have hk := (mem_bitFlipNBT2_trans (ρ k) (w k) (us k) (ρ (k + 1))).mp (hr.step k)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hk | hk | hk | hk
      · rw [show w k = 0 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 1 from congrArg (fun t => t.2.2.1) hk]; rfl
      · rw [show w k = 1 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 0 from congrArg (fun t => t.2.2.1) hk]; rfl
      · rw [show w k = 0 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 1 from congrArg (fun t => t.2.2.1) hk]; rfl
      · rw [show w k = 1 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 0 from congrArg (fun t => t.2.2.1) hk]; rfl
    rw [hus] at hconv
    intro k; exact congrArg (fun s => s k)
      (hconv.unique (convergesTo_uLit1 (fun k => if w k = 0 then 1 else 0)))
  · intro hv
    have hv' : v = ⟨fun k => if w k = 0 then 1 else 0⟩ := ωSequence.ext hv
    subst hv'
    let ρ : ωSequence (Fin 2) := ⟨fun k => if k % 2 = 0 then 0 else 1⟩
    let us : ωSequence (VarUpdate (Fin 1) (Fin 2)) := ⟨fun k => uLit1 (if w k = 0 then 1 else 0)⟩
    refine ⟨ρ, us, ⟨⟨by change (0 : Fin 2) ∈ [0]; decide, fun k => ?_⟩, ?_⟩,
      convergesTo_uLit1 (fun k => if w k = 0 then 1 else 0)⟩
    · refine (mem_bitFlipNBT2_trans (ρ k) (w k) (us k) (ρ (k + 1))).mpr ?_
      have hpar : (k % 2 = 0 ∧ (k + 1) % 2 = 1) ∨ (k % 2 = 1 ∧ (k + 1) % 2 = 0) := by omega
      rcases fin2_cases (w k) with hw | hw <;>
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ρ, us, hw, h1, h2]
    · refine ⟨(0 : Fin 2), ?_, by change (0 : Fin 2) ∈ [0, 1]; decide⟩
      change ∃ᶠ k in atTop, ρ k = 0
      rw [Filter.frequently_atTop]; intro N
      exact ⟨2 * N, by omega, by change (if (2 * N) % 2 = 0 then (0 : Fin 2) else 1) = 0; simp⟩

/-- Deterministic Muller automaton on `Fin 2` recognizing `{constWord c}`. -/
@[expose] def constDMA (c : Fin 2) : FinDMA 2 where
  numStates := 2
  init := 0
  trans q a := if q = 0 ∧ a = c then 0 else 1
  accSets := [[0]]

private theorem constDMA_accepts_iff (c : Fin 2) (w : ωSequence (Fin 2)) :
    (constDMA c).Accepts w ↔
      ∃ F ∈ ([[(0 : Fin 2)]] : List (List (Fin 2))),
        ((constDMA c).run w : ωSequence (Fin 2)).infOcc = { q : Fin 2 | q ∈ F } := Iff.rfl

private theorem constDMA_lang (c : Fin 2) : (constDMA c).lang = {constWord c} := by
  ext w
  change (constDMA c).Accepts w ↔ w = constWord c
  rw [constDMA_accepts_iff]
  let ρ : ωSequence (Fin 2) := (constDMA c).run w
  have htr : ∀ k, ρ (k + 1) = if ρ k = 0 ∧ w k = c then 0 else 1 := fun k => rfl
  constructor
  · rintro ⟨F, hF, hinf⟩
    have hF0 : F = [(0 : Fin 2)] := List.mem_singleton.mp hF
    subst hF0
    have h0inf : (0 : Fin 2) ∈ ρ.infOcc := by
      change (0 : Fin 2) ∈ ((constDMA c).run w : ωSequence (Fin 2)).infOcc
      rw [hinf]; exact List.mem_singleton.mpr rfl
    have hstay1 : ∀ k, ρ k = 1 → ∀ j, ρ (k + j) = 1 := by
      intro k hk j; induction j with
      | zero => simpa using hk
      | succ j ih => rw [show k + (j + 1) = (k + j) + 1 by omega, htr (k + j), ih]; simp
    have hall0 : ∀ k, ρ k = 0 := by
      intro k
      rcases fin2_cases (ρ k) with h | h
      · exact h
      · exfalso
        change ∃ᶠ n in atTop, ρ n = 0 at h0inf
        rw [Filter.frequently_atTop] at h0inf
        obtain ⟨m, hm, hm0⟩ := h0inf k
        have hm1 : ρ m = 1 := by
          simpa [show k + (m - k) = m by omega] using hstay1 k h (m - k)
        rw [hm0] at hm1; exact absurd hm1 (by decide)
    apply ωSequence.ext; intro k
    have hstep := htr k; rw [hall0 k, hall0 (k + 1)] at hstep
    by_cases hwc : w k = c
    · exact hwc
    · simp [hwc] at hstep
  · rintro rfl
    refine ⟨[(0 : Fin 2)], List.mem_singleton.mpr rfl, ?_⟩
    let ρc : ωSequence (Fin 2) := (constDMA c).run (constWord c)
    have htrc : ∀ k, ρc (k + 1) = if ρc k = 0 ∧ c = c then 0 else 1 := fun k => rfl
    have hall0 : ∀ k, ρc k = (0 : Fin 2) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [htrc k, ih]; simp
    change ρc.infOcc = { q : Fin 2 | q ∈ ([(0 : Fin 2)] : List (Fin 2)) }
    ext q
    change (∃ᶠ k in atTop, ρc k = q) ↔ q ∈ ([(0 : Fin 2)] : List (Fin 2))
    rw [Filter.frequently_atTop, List.mem_singleton]
    constructor
    · intro h; obtain ⟨k, _, hk⟩ := h 0; exact (hall0 k).symm.trans hk |>.symm
    · rintro rfl N; exact ⟨N, le_rfl, hall0 N⟩

/-- Concrete `FinNBA 2` recognizing `{constWord c}`. -/
@[expose] def constNBA (c : Fin 2) : FinNBA 2 where
  numStates := 1
  init _ := true
  accept _ := true
  trans _ a _ := decide (a = c)

private theorem constNBA_lang (c : Fin 2) : (constNBA c).lang = {constWord c} := by
  ext w
  change (constNBA c).Accepts w ↔ w = constWord c
  rw [FinNBA.accepts_iff]
  simp only [constNBA, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, htr, _⟩; apply ωSequence.ext; exact htr
  · rintro rfl
    exact ⟨(⟨fun _ => (0 : Fin 1)⟩ : ωSequence (Fin 1)), trivial, fun _ => rfl,
      Filter.Frequently.of_forall fun _ => trivial⟩

/-- Non-vacuity witness for **Theorem 2 (`thm:typecheck`)**: concrete positive and negative
instances of `TypeCheckingProblem` on non-trivial `FinDMA`s and `bitFlipNBT`. -/
theorem witness_theorem2_pos_neg :
    (⟨2, 2, constDMA 0, bitFlipNBT, constDMA 1⟩ : TypeCheckingInstance) ∈ TypeCheckingProblem ∧
    (⟨2, 2, constDMA 0, bitFlipNBT, constDMA 0⟩ : TypeCheckingInstance) ∉ TypeCheckingProblem := by
  have hflip01 : (constWord (0 : Fin 2), constWord (1 : Fin 2)) ∈ bitFlipNBT.rel :=
    (bitFlipNBT_rel_iff _ _).mpr fun _ => rfl
  constructor
  · refine ⟨fun w hw => ?_, fun w' ⟨w, hw, hrel⟩ => ?_⟩
    · have hw0 : w = constWord 0 := by rw [constDMA_lang] at hw; exact hw
      subst hw0; exact ⟨constWord 1, hflip01⟩
    · have hw0 : w = constWord 0 := by rw [constDMA_lang] at hw; exact hw
      subst hw0
      rw [constDMA_lang]
      apply ωSequence.ext; intro k; exact (bitFlipNBT_rel_iff _ _).mp hrel k
  · intro hmem
    have h1 : constWord (1 : Fin 2) ∈ (constDMA 0).lang :=
      hmem.2 _ ⟨constWord 0, by rw [constDMA_lang]; rfl, hflip01⟩
    rw [constDMA_lang] at h1
    have h0 := congrArg (fun s : ωSequence (Fin 2) => s 0) h1
    exact absurd h0 (by decide)

/-- Non-vacuity witness for **Corollary 1 (`BoundedUnsafeNBA`)**: `{0^ω}` under `bitFlipNBT` is
safe at bound `0` and unsafe at bound `1` for `Bad = {1^ω}`. -/
theorem witness_corollary1_safe_unsafe :
    ¬ BoundedUnsafeNBA (constNBA 0) (constNBA 1) bitFlipNBT 0 ∧
    BoundedUnsafeNBA (constNBA 0) (constNBA 1) bitFlipNBT 1 := by
  constructor
  · rintro ⟨j, hj, w', ⟨w, hw, hpow⟩, hbad⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [relPow_zero, mem_relId] at hpow
    rw [constNBA_lang] at hw hbad
    have hw0 : w = constWord 0 := hw
    have hw1 : w' = constWord 1 := hbad
    rw [hw0, hw1] at hpow
    exact absurd (congrArg (fun s : ωSequence (Fin 2) => s 0) hpow) (by decide)
  · refine ⟨1, le_rfl, constWord 1, ⟨constWord 0, by rw [constNBA_lang]; rfl, ?_⟩,
      by rw [constNBA_lang]; rfl⟩
    rw [relPow_one_eq]
    exact (bitFlipNBT_rel_iff _ _).mpr fun _ => rfl

/-- Non-vacuity witness for **Theorem 3a & 3b**: `bitFlipNBT` and `bitFlipNBT2` are distinct
functional ω-NBTs with equal relations (`bitFlipNBT.rel = bitFlipNBT2.rel`), while `idNBT2` is a
functional ω-NBT with `bitFlipNBT.rel ≠ idNBT2.rel`. -/
theorem witness_theorem3b_eq_neq :
    IsFunctionalRel bitFlipNBT.rel ∧
    IsFunctionalRel bitFlipNBT2.rel ∧
    bitFlipNBT.numStates ≠ bitFlipNBT2.numStates ∧
    bitFlipNBT.rel = bitFlipNBT2.rel ∧
    bitFlipNBT.rel ≠ idNBT2.rel := by
  have hfunc1 : IsFunctionalRel bitFlipNBT.rel := by
    intro w v₁ v₂ h₁ h₂
    apply ωSequence.ext; intro k
    rw [(bitFlipNBT_rel_iff _ _).mp h₁ k, (bitFlipNBT_rel_iff _ _).mp h₂ k]
  refine ⟨hfunc1, by rw [bitFlipNBT2_rel_eq]; exact hfunc1, by decide,
    bitFlipNBT2_rel_eq.symm, fun heq => ?_⟩
  have h01 : (constWord (0 : Fin 2), constWord (1 : Fin 2)) ∈ idNBT2.rel := by
    rw [← heq]; exact (bitFlipNBT_rel_iff _ _).mpr fun _ => rfl
  obtain ⟨ρ, us, ⟨hr, _⟩, hconv⟩ := h01
  have hus : us = (⟨fun _ => uLit1 (0 : Fin 2)⟩ : ωSequence (VarUpdate (Fin 1) (Fin 2))) := by
    apply ωSequence.ext; intro k
    have hk := (mem_idNBT2_trans (ρ k) (0 : Fin 2) (us k) (ρ (k + 1))).mp (hr.step k)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with hk | hk
    · exact congrArg (fun t => t.2.2.1) hk
    · have h01' : (0 : Fin 2) = 1 := congrArg (fun t => t.2.1) hk
      exact absurd h01' (by decide)
  rw [hus] at hconv
  have h01' := hconv.unique (convergesTo_uLit1 (fun _ => (0 : Fin 2)))
  exact absurd (congrArg (fun s : ωSequence (Fin 2) => s 0) h01') (by decide)

/-- 1-state `FinNBT 4 4` acting letterwise by `0 ↦ 1, 1 ↦ 0, 2 ↦ 3, 3 ↦ 0`, used to witness a
`2`-inductive invariant that is strictly NOT `1`-inductive (Section 4, `main.tex:1010-1017`). -/
@[expose] def twoIndNBT : FinNBT 4 4 where
  numStates := 1
  numVars := 1
  outVar := 0
  init := [0]
  accept := [0]
  trans := [(0, 0, uLit1 1, 0), (0, 1, uLit1 0, 0), (0, 2, uLit1 3, 0), (0, 3, uLit1 0, 0)]
  copyless := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact isCopyless_uLit1 _
  appendOnly := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private def twoIndStep : Fin 4 → Fin 4
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 0

private theorem mem_twoIndNBT_trans (s : Fin 1) (a : Fin 4)
    (u : VarUpdate (Fin 1) (Fin 4)) (s' : Fin 1) :
    (u, s') ∈ twoIndNBT.toOmegaNBT.trans s a ↔
      (s, a, u, s') ∈ ([(0, 0, uLit1 1, 0), (0, 1, uLit1 0, 0),
        (0, 2, uLit1 3, 0), (0, 3, uLit1 0, 0)] :
        List (Fin 1 × Fin 4 × VarUpdate (Fin 1) (Fin 4) × Fin 1)) := Iff.rfl

private theorem twoIndNBT_rel_iff (w v : ωSequence (Fin 4)) :
    (w, v) ∈ twoIndNBT.rel ↔ ∀ k, v k = twoIndStep (w k) := by
  constructor
  · rintro ⟨ρ, us, ⟨hr, _⟩, hconv⟩
    have hus : us = (⟨fun k => uLit1 (twoIndStep (w k))⟩ :
        ωSequence (VarUpdate (Fin 1) (Fin 4))) := by
      apply ωSequence.ext; intro k
      change us k = uLit1 (twoIndStep (w k))
      have hk := (mem_twoIndNBT_trans (ρ k) (w k) (us k) (ρ (k + 1))).mp (hr.step k)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hk | hk | hk | hk
      · rw [show w k = 0 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 1 from congrArg (fun t => t.2.2.1) hk]; rfl
      · rw [show w k = 1 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 0 from congrArg (fun t => t.2.2.1) hk]; rfl
      · rw [show w k = 2 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 3 from congrArg (fun t => t.2.2.1) hk]; rfl
      · rw [show w k = 3 from congrArg (fun t => t.2.1) hk,
            show us k = uLit1 0 from congrArg (fun t => t.2.2.1) hk]; rfl
    rw [hus] at hconv
    intro k
    exact congrArg (fun s => s k) (hconv.unique (convergesTo_uLit1 (fun k => twoIndStep (w k))))
  · intro hv
    have hv' : v = ⟨fun k => twoIndStep (w k)⟩ := ωSequence.ext hv
    subst hv'
    let ρ : ωSequence (Fin 1) := ⟨fun _ => 0⟩
    let us : ωSequence (VarUpdate (Fin 1) (Fin 4)) := ⟨fun k => uLit1 (twoIndStep (w k))⟩
    refine ⟨ρ, us, ⟨⟨by change (0 : Fin 1) ∈ [0]; decide, fun k => ?_⟩,
      ⟨(0 : Fin 1), Filter.Frequently.of_forall (fun _ => rfl),
        by change (0 : Fin 1) ∈ [0]; decide⟩⟩,
      convergesTo_uLit1 (fun k => twoIndStep (w k))⟩
    refine (mem_twoIndNBT_trans (ρ k) (w k) (us k) (ρ (k + 1))).mpr ?_
    rcases fin4_cases (w k) with h | h | h | h <;> simp [ρ, us, h, twoIndStep]

/-- Non-vacuity witness separating Section 4's `k`-inductive invariant rule (`k = 2`) from
`1`-inductive invariants (`main.tex:1010-1017`): for `twoIndNBT`, `L = {0^ω, 1^ω, 2^ω}` is
`2`-inductive (hence proves `R*({0^ω}) ⊆ {3^ω}ᶜ` via `safety_of_kInductiveInvariant`), yet NOT
`1`-inductive (`R(2^ω) = {3^ω} ⊄ L`). -/
theorem witness_twoInductive_not_oneInductive :
    let Init : ωLanguage (Fin 4) := ωLanguage.ofSet {constWord (0 : Fin 4)}
    let Bad : ωLanguage (Fin 4) := ωLanguage.ofSet {constWord (3 : Fin 4)}
    let L : ωLanguage (Fin 4) :=
      ωLanguage.ofSet {constWord (0 : Fin 4), constWord (1 : Fin 4), constWord (2 : Fin 4)}
    (∀ j < 2, relImage (relPow twoIndNBT.rel j) Init ⊆ L) ∧
    relImage (relPow twoIndNBT.rel 2) L ⊆ L ∧
    L ⊆ Badᶜ ∧
    ¬ (relImage twoIndNBT.rel L ⊆ L) ∧
    relImage (relStar twoIndNBT.rel) Init ⊆ Badᶜ := by
  intro Init Bad L
  have hstep_const : ∀ c : Fin 4, ∀ v,
      (constWord c, v) ∈ twoIndNBT.rel ↔ v = constWord (twoIndStep c) := fun c v => by
    rw [twoIndNBT_rel_iff]
    exact ⟨fun h => ωSequence.ext h, fun h k => congrArg (fun s => s k) h⟩
  have hbase : ∀ j < 2, relImage (relPow twoIndNBT.rel j) Init ⊆ L := by
    intro j hj y ⟨x, hx, hxy⟩
    have hx0 : x = constWord (0 : Fin 4) := hx
    subst hx0
    interval_cases j
    · simp only [relPow_zero, mem_relId] at hxy; subst hxy; exact Or.inl rfl
    · rw [relPow_one_eq, hstep_const] at hxy; subst hxy; exact Or.inr (Or.inl rfl)
  have hstep2 : relImage (relPow twoIndNBT.rel 2) L ⊆ L := by
    rintro z ⟨x, hx, hxz⟩
    rw [relPow_succ, relPow_one_eq, mem_relComp] at hxz
    obtain ⟨y, hxy, hyz⟩ := hxz
    rcases (show x = constWord 0 ∨ x = constWord 1 ∨ x = constWord 2 from hx) with rfl | rfl | rfl
    · rw [hstep_const] at hxy; subst hxy; rw [hstep_const] at hyz; subst hyz; exact Or.inl rfl
    · rw [hstep_const] at hxy; subst hxy; rw [hstep_const] at hyz; subst hyz
      exact Or.inr (Or.inl rfl)
    · rw [hstep_const] at hxy; subst hxy; rw [hstep_const] at hyz; subst hyz; exact Or.inl rfl
  have hsafe : L ⊆ Badᶜ := by
    intro x hx hbad
    have hb : x = constWord (3 : Fin 4) := hbad
    rcases (show x = constWord 0 ∨ x = constWord 1 ∨ x = constWord 2 from hx) with rfl | rfl | rfl
    all_goals exact absurd (congrArg (fun s : ωSequence (Fin 4) => s 0) hb) (by decide)
  have hnot1 : ¬ (relImage twoIndNBT.rel L ⊆ L) := by
    intro hsub
    have h3 : constWord (3 : Fin 4) ∈ L :=
      hsub ⟨constWord (2 : Fin 4), Or.inr (Or.inr rfl), (hstep_const 2 _).mpr rfl⟩
    rcases (show constWord (3 : Fin 4) = constWord 0 ∨ constWord (3 : Fin 4) = constWord 1 ∨
        constWord (3 : Fin 4) = constWord 2 from h3) with h | h | h
    all_goals exact absurd (congrArg (fun s : ωSequence (Fin 4) => s 0) h) (by decide)
  exact ⟨hbase, hstep2, hsafe, hnot1,
    safety_of_kInductiveInvariant twoIndNBT.rel Init Bad L 2 (by omega) hbase hstep2 hsafe⟩

end

end Papers.arxiv_1910_09072
