module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Finite Time Privacy Preserving Quantized Average Consensus
   with Transmission Stopping", arXiv:2207.08244 (v1), https://arxiv.org/abs/2207.08244.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import Mathlib.Basic.Real.Basic

/-!
# Definitions and Algorithm Specification for Privacy-Preserving Quantized Consensus

This module formalizes the network setup, substate initialization constraints, Algorithm 1
and Algorithm 1.A event-triggered quantized average consensus protocol, privacy definition,
and non-vacuity witness for `arXiv:2207.08244v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08244.OutOrder`, `Papers.arxiv_2207_08244.rrNext`
- `Papers.arxiv_2207_08244.IsValidSubstates`,
  `Papers.arxiv_2207_08244.IsValidPrivateSubstates`,
  `Papers.arxiv_2207_08244.exists_validPrivateSubstates`
- `Papers.arxiv_2207_08244.AlgoState`, `Papers.arxiv_2207_08244.initState`,
  `Papers.arxiv_2207_08244.yPost`, `Papers.arxiv_2207_08244.zPost`,
  `Papers.arxiv_2207_08244.algoStep`, `Papers.arxiv_2207_08244.algoExec`
- `Papers.arxiv_2207_08244.IsLeadingMass`, `Papers.arxiv_2207_08244.HasReachedConsensus`,
  `Papers.arxiv_2207_08244.IsSilent`, `Papers.arxiv_2207_08244.CuriousIndistinguishable`,
  `Papers.arxiv_2207_08244.PreservesPrivacy`
- `Papers.arxiv_2207_08244.figOne_nonVacuous`

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Section II (`preliminaries`, lines 285-307): `OutOrder`, `rrNext` (reusing
    `Digraph.maxOutDegree`)
  - Definition 1 (`\label{Definition_Quant_Privacy}`, lines 339-342): `PreservesPrivacy`
  - Equations `\eqref{initial_average}`-`\eqref{alpha_q}` (lines 349-360):
    `HasReachedConsensus`
  - Substate constraints (`\label{Offset_values}`, lines 403-412, Remark lines 435-440):
    `IsValidSubstates`, `IsValidPrivateSubstates`
  - Algorithm 1 & Algorithm 1.A (`\label{algorithm_max}`,
    lines 451-519): `AlgoState`, `initState`, `algoStep`, `algoExec`
  - Setup (`\eqref{great_z_prop1_det}`, `\eqref{great_z_prop2_det}`, lines 591-600):
    `IsLeadingMass`
  - Figure 1 (`\label{prob_form_graph}`, lines 317-324): `figOne_nonVacuous`

## Formalization Notes

None in this module (see `README.md#formalization-notes` for discrepancies in `\eqref{alpha_z_y}`,
Lemma 2,
Theorem 1, and Proposition 1).
-/

public section

namespace Papers.arxiv_2207_08244

section GraphSetup

variable {V : Type*} [Fintype V]

/-- In a loopless strongly connected digraph with at least two vertices, every vertex has
positive out-degree. -/
theorem outDegree_pos_of_stronglyConnected {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (_hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (v : V) :
    0 < D.outDegree v := by
  have h1 : 1 < Fintype.card V := lt_of_lt_of_le (by decide) hNontriv
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨w, hw⟩ := exists_ne v
  have hwalk := hSC.reflTransGen v w
  obtain ⟨u, hvu, _⟩ := Relation.ReflTransGen.cases_head hwalk |>.resolve_left hw.symm
  exact D.outDegree_pos_iff.mpr ⟨u, hvu⟩

/-- In a loopless strongly connected digraph with at least two vertices, every vertex has
positive in-degree. -/
theorem inDegree_pos_of_stronglyConnected {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (v : V) :
    0 < D.inDegree v := by
  have hrev := outDegree_pos_of_stronglyConnected hNontriv
    (Digraph.isLoopless_reverse_iff.mpr hLoopless) hSC.reverse v
  simpa using hrev

/-- In a loopless strongly connected digraph with at least two vertices, `1 ≤ D.maxOutDegree`. -/
theorem one_le_maxOutDegree_of_stronglyConnected {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) :
    1 ≤ D.maxOutDegree := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hNontriv)
  obtain ⟨v⟩ := hne
  exact Nat.succ_le_of_lt (lt_of_lt_of_le
    (outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC v)
    (D.outDegree_le_maxOutDegree v))

/-- Predetermined round-robin ordering `P_{lj} \in \{0, \dots, \mathcal{D}_j^+ - 1\}` of the
outgoing edges at every vertex `j : V`. -/
abbrev OutOrder (D : Digraph V) : Type _ :=
  ∀ j : V, Fin (D.outDegree j) ≃ D.outNeighborSet j

/-- Target out-neighbor selected by vertex `j` at round-robin counter `r`, guarded by `j` when
`D.outDegree j = 0`. -/
noncomputable def rrNext (D : Digraph V) (outOrder : OutOrder D) (j : V) (r : ℕ) : V :=
  if h : 0 < D.outDegree j then (outOrder j ⟨r % D.outDegree j, Nat.mod_lt r h⟩).1 else j

/-- Definitional unfolding of `rrNext`. -/
lemma rrNext_def (D : Digraph V) (outOrder : OutOrder D) (j : V) (r : ℕ) :
    rrNext D outOrder j r =
      if h : 0 < D.outDegree j then (outOrder j ⟨r % D.outDegree j, Nat.mod_lt r h⟩).1
      else j := by rfl

/-- When `0 < D.outDegree j`, `rrNext D outOrder j r` is an out-neighbor of `j`. -/
theorem rrNext_adj {D : Digraph V} (outOrder : OutOrder D) {j : V} (hpos : 0 < D.outDegree j)
    (r : ℕ) : D.Adj j (rrNext D outOrder j r) := by
  simp only [rrNext_def, hpos, ↓reduceDIte]
  exact (outOrder j ⟨r % D.outDegree j, Nat.mod_lt r hpos⟩).2

/-- Every out-neighbor of `j` is visited by `rrNext` at its assigned index `< D.outDegree j`. -/
theorem rrNext_eq_of_mem {D : Digraph V} (outOrder : OutOrder D) {j l : V} (hl : D.Adj j l) :
    ∃ idx : Fin (D.outDegree j), rrNext D outOrder j idx.1 = l := by
  have hpos : 0 < D.outDegree j := D.outDegree_pos_iff.mpr ⟨l, hl⟩
  refine ⟨(outOrder j).symm ⟨l, hl⟩, ?_⟩
  simp only [rrNext_def, hpos, ↓reduceDIte]
  have hlt : ((outOrder j).symm ⟨l, hl⟩).1 < D.outDegree j :=
    ((outOrder j).symm ⟨l, hl⟩).isLt
  simp [Nat.mod_eq_of_lt hlt]

/-- Periodicity of `rrNext` modulo `D.outDegree j`. -/
theorem rrNext_mod (D : Digraph V) (outOrder : OutOrder D) (j : V) (r : ℕ) :
    rrNext D outOrder j (r % D.outDegree j) = rrNext D outOrder j r := by
  by_cases h : 0 < D.outDegree j
  · simp [rrNext_def, h, Nat.mod_eq_of_lt (Nat.mod_lt r h)]
  · simp [rrNext_def, h]

/-- Adding `D.outDegree j` preserves `rrNext`. -/
theorem rrNext_add_outDegree (D : Digraph V) (outOrder : OutOrder D) (j : V) (r : ℕ) :
    rrNext D outOrder j (r + D.outDegree j) = rrNext D outOrder j r := by
  by_cases h : 0 < D.outDegree j
  · simp [rrNext_def, h]
  · simp [rrNext_def, h]

end GraphSetup

section Substates

/-- Non-private / general sum and support constraints `(4b)-(4e)` on substate decompositions
`u_j^y, u_j^z`. -/
structure IsValidSubstates (Dmax : ℕ) (yInit : ℤ) (uy : ℕ → ℤ) (uz : ℕ → ℕ) : Prop where
  /-- Vanishing of `y`-substates after step `Dmax + 1` (`\eqref{Offset_value_1bbb}`). -/
  uy_zero_after : ∀ s, Dmax + 1 < s → uy s = 0
  /-- Unit `z`-substates for steps `0 .. Dmax + 1` (`\eqref{Offset_value_1d}`). -/
  uz_one_le : ∀ s, s ≤ Dmax + 1 → uz s = 1
  /-- Vanishing of `z`-substates after step `Dmax + 1` (`\eqref{Offset_value_1dd}`). -/
  uz_zero_after : ∀ s, Dmax + 1 < s → uz s = 0
  /-- Sum of `y`-substates equals `(Dmax + 2) * yInit` (`\eqref{Offset_value_1e}`). -/
  uy_sum : ∑ s ∈ Finset.range (Dmax + 2), uy s = (Dmax + 2 : ℤ) * yInit

/-- Privacy-preserving substate decomposition constraints `(4a)-(4e)` (`\eqref{Offset_values}`).
-/
structure IsValidPrivateSubstates (Dmax : ℕ) (yInit : ℤ) (uy : ℕ → ℤ) (uz : ℕ → ℕ) :
    Prop extends IsValidSubstates Dmax yInit uy uz where
  /-- All `Dmax + 2` active `y`-substates are pairwise distinct (`\eqref{Offset_value_1bb}`). -/
  uy_pairwise_ne : ∀ s s', s ≤ Dmax + 1 → s' ≤ Dmax + 1 → s ≠ s' → uy s ≠ uy s'
  /-- No active `y`-substate equals `yInit` (`\eqref{Offset_value_1bb}`). -/
  uy_ne_init : ∀ s, s ≤ Dmax + 1 → uy s ≠ yInit

/-- Rational average form of `\eqref{Offset_value_1e}`: the mean of the `Dmax + 2` substates
equals `yInit`. -/
theorem IsValidSubstates.uy_avg_rat {Dmax : ℕ} {yInit : ℤ} {uy : ℕ → ℤ} {uz : ℕ → ℕ}
    (h : IsValidSubstates Dmax yInit uy uz) :
    (∑ s ∈ Finset.range (Dmax + 2), (uy s : ℚ)) / ((Dmax + 2 : ℕ) : ℚ) = (yInit : ℚ) := by
  have hsum : ∑ s ∈ Finset.range (Dmax + 2), (uy s : ℚ) =
      ((Dmax + 2 : ℕ) : ℚ) * (yInit : ℚ) := by
    exact_mod_cast h.uy_sum
  have hne : ((Dmax + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hsum, mul_div_cancel_left₀ _ hne]

/-- Trivial (non-private) substate `y`-sequence `u_i^y[s] = yInit` for `s ≤ Dmax + 1` (Remark,
lines 437-438). -/
def nonPrivateUy (Dmax : ℕ) (yInit : ℤ) (s : ℕ) : ℤ :=
  if s ≤ Dmax + 1 then yInit else 0

/-- Canonical `z`-substate sequence `u_j^z[s] = 1` for `s ≤ Dmax + 1` and `0` thereafter. -/
def canonicalUz (Dmax : ℕ) (s : ℕ) : ℕ :=
  if s ≤ Dmax + 1 then 1 else 0

/-- Evaluation of `nonPrivateUy` for `s ≤ Dmax + 1`. -/
@[simp] theorem nonPrivateUy_of_le {Dmax : ℕ} {yInit : ℤ} {s : ℕ} (hs : s ≤ Dmax + 1) :
    nonPrivateUy Dmax yInit s = yInit := by
  simp [nonPrivateUy, hs]

/-- Evaluation of `nonPrivateUy` for `Dmax + 1 < s`. -/
@[simp] theorem nonPrivateUy_of_gt {Dmax : ℕ} {yInit : ℤ} {s : ℕ} (hs : Dmax + 1 < s) :
    nonPrivateUy Dmax yInit s = 0 := by
  simp [nonPrivateUy, not_le.mpr hs]

/-- Evaluation of `canonicalUz` for `s ≤ Dmax + 1`. -/
@[simp] theorem canonicalUz_of_le {Dmax : ℕ} {s : ℕ} (hs : s ≤ Dmax + 1) :
    canonicalUz Dmax s = 1 := by
  simp [canonicalUz, hs]

/-- Evaluation of `canonicalUz` for `Dmax + 1 < s`. -/
@[simp] theorem canonicalUz_of_gt {Dmax : ℕ} {s : ℕ} (hs : Dmax + 1 < s) :
    canonicalUz Dmax s = 0 := by
  simp [canonicalUz, not_le.mpr hs]

/-- Non-private substates satisfy `IsValidSubstates`. -/
theorem isValidSubstates_nonPrivate (Dmax : ℕ) (yInit : ℤ) :
    IsValidSubstates Dmax yInit (nonPrivateUy Dmax yInit) (canonicalUz Dmax) where
  uy_zero_after _ hs := nonPrivateUy_of_gt hs
  uz_one_le _ hs := canonicalUz_of_le hs
  uz_zero_after _ hs := canonicalUz_of_gt hs
  uy_sum := by
    have hcongr : ∑ s ∈ Finset.range (Dmax + 2), nonPrivateUy Dmax yInit s =
        ∑ _ ∈ Finset.range (Dmax + 2), yInit := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact nonPrivateUy_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl

/-- Every initial value `yInit : ℤ` and degree bound `Dmax : ℕ` admits a valid private
substate decomposition satisfying `(4a)-(4e)`. -/
theorem exists_validPrivateSubstates (Dmax : ℕ) (yInit : ℤ) :
    ∃ uy uz, IsValidPrivateSubstates Dmax yInit uy uz := by
  let S : ℤ := ∑ s ∈ Finset.Ico 1 (Dmax + 2), (s : ℤ)
  let uy : ℕ → ℤ := fun s ↦
    if s = 0 then yInit - S
    else if s ≤ Dmax + 1 then yInit + (s : ℤ)
    else 0
  have hS_pos : 1 ≤ S := by
    have h1 : 1 ∈ Finset.Ico 1 (Dmax + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hnonneg : ∀ x ∈ Finset.Ico 1 (Dmax + 2), (0 : ℤ) ≤ (x : ℤ) := fun _ _ ↦ by omega
    simpa using Finset.single_le_sum hnonneg h1
  refine ⟨uy, canonicalUz Dmax, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    have hs0 : s ≠ 0 := by omega
    have hnot : ¬ s ≤ Dmax + 1 := by omega
    simp [uy, hs0, hnot]
  · intro s hs; exact canonicalUz_of_le hs
  · intro s hs; exact canonicalUz_of_gt hs
  · have hsplit : Finset.range (Dmax + 2) = insert 0 (Finset.Ico 1 (Dmax + 2)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : uy 0 = yInit - S := by simp [uy]
    have hrest : ∑ s ∈ Finset.Ico 1 (Dmax + 2), uy s =
        ∑ s ∈ Finset.Ico 1 (Dmax + 2), (yInit + (s : ℤ)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rcases Finset.mem_Ico.mp hs with ⟨hs1, hs2⟩
      have hs0 : s ≠ 0 := by omega
      have hsle : s ≤ Dmax + 1 := by omega
      simp [uy, hs0, hsle]
    have hcard : (Finset.Ico 1 (Dmax + 2)).card = Dmax + 1 := by simp
    rw [h0, hrest, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    simp only [S]; push_cast; ring
  · intro s s' hs hs' hne
    by_cases hs0 : s = 0 <;> by_cases hs'0 : s' = 0
    · exact (hne (hs0.trans hs'0.symm)).elim
    · have hs'le : 1 ≤ (s' : ℤ) := by omega
      simp only [uy, hs0, ↓reduceIte, hs'0, hs', ne_eq]
      omega
    · have hsle : 1 ≤ (s : ℤ) := by omega
      simp only [uy, hs0, ↓reduceIte, hs'0, hs, ne_eq]
      omega
    · simp only [uy, hs0, ↓reduceIte, hs'0, hs, hs', ne_eq]
      omega
  · intro s hs
    by_cases hs0 : s = 0
    · simp only [uy, hs0, ↓reduceIte, ne_eq]; omega
    · simp only [uy, hs0, ↓reduceIte, hs, ne_eq]; omega

end Substates

section Algorithm

/-- Network-wide state of Algorithm 1 at the start of iteration `k`. -/
@[ext]
structure AlgoState (V : Type*) where
  /-- Stored mass numerator `y_j` held in buffer at node `j`. -/
  yBuf : V → ℤ
  /-- Stored mass denominator `z_j` held in buffer at node `j`. -/
  zBuf : V → ℕ
  /-- Broadcast state numerator `y_j^s` at node `j`. -/
  ys : V → ℤ
  /-- Broadcast state denominator `z_j^s` at node `j`. -/
  zs : V → ℕ
  /-- Substate index counter `s_j` at node `j`. -/
  subCnt : V → ℕ
  /-- Round-robin outgoing link counter at node `j`. -/
  rrPtr : V → ℕ
  /-- Pending directed mass message `(y, z)` transmitted from `i` to `j` in the prior step. -/
  inMass : V → V → Option (ℤ × ℕ)
  /-- Pending state broadcast `(y^s, z^s)` transmitted from `i` to `j` in the prior step. -/
  inState : V → V → Option (ℤ × ℕ)

/-- State ratio `q_j^s[k] = y_j^s[k] / z_j^s[k]` (in `ℚ`). -/
def AlgoState.qs {V : Type*} (st : AlgoState V) (j : V) : ℚ :=
  (st.ys j : ℚ) / (st.zs j : ℚ)

/-- Definitional unfolding of `AlgoState.qs`. -/
lemma AlgoState.qs_def {V : Type*} (st : AlgoState V) (j : V) :
    st.qs j = (st.ys j : ℚ) / (st.zs j : ℚ) := by rfl

/-- Initialization (Steps 1-5 of Algorithm 1, lines 455-462) producing state at `k = 0`. -/
noncomputable def initState {V : Type*} (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) :
    AlgoState V where
  yBuf j := uy j 0
  zBuf j := uz j 0
  ys j := uy j 0
  zs j := uz j 0
  subCnt _ := 1
  rrPtr _ := 0
  inMass _ _ := none
  inState i l := by
    classical exact if D.Adj i l then some (uy i 0, uz i 0) else none

section InitEval
variable {V : Type*}

@[simp] theorem initState_yBuf (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) :
    (initState D uy uz).yBuf j = uy j 0 := by rfl

@[simp] theorem initState_zBuf (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) :
    (initState D uy uz).zBuf j = uz j 0 := by rfl

@[simp] theorem initState_ys (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) :
    (initState D uy uz).ys j = uy j 0 := by rfl

@[simp] theorem initState_zs (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) :
    (initState D uy uz).zs j = uz j 0 := by rfl

@[simp] theorem initState_subCnt (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) :
    (initState D uy uz).subCnt j = 1 := by rfl

@[simp] theorem initState_rrPtr (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) :
    (initState D uy uz).rrPtr j = 0 := by rfl

@[simp] theorem initState_inMass (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (i j : V) :
    (initState D uy uz).inMass i j = none := by rfl

@[simp] theorem initState_inState (D : Digraph V) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (i l : V) :
    (initState D uy uz).inState i l =
      @ite _ (D.Adj i l) (Classical.propDecidable _) (some (uy i 0, uz i 0)) none := by
  classical rfl

theorem initState_inState_of_adj {D : Digraph V} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {i l : V}
    (h : D.Adj i l) : (initState D uy uz).inState i l = some (uy i 0, uz i 0) := by
  classical simp [h]

theorem initState_inState_of_not_adj {D : Digraph V} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {i l : V}
    (h : ¬ D.Adj i l) : (initState D uy uz).inState i l = none := by
  classical simp [h]

/-- Received state variables `(y_i^s, z_i^s)` at node `j` from in-neighbor `i` (Iteration Step 1,
defaulting to `(0, 0)` when no message was received). -/
def rxState (st : AlgoState V) (j i : V) : ℤ × ℕ :=
  match st.inState i j with
  | some p => p
  | none => (0, 0)

/-- Definitional unfolding of `rxState`. -/
lemma rxState_def (st : AlgoState V) (j i : V) :
    rxState st j i = match st.inState i j with | some p => p | none => (0, 0) := by rfl

@[simp] theorem rxState_none {st : AlgoState V} {j i : V} (h : st.inState i j = none) :
    rxState st j i = (0, 0) := by simp [rxState_def, h]

@[simp] theorem rxState_some {st : AlgoState V} {j i : V} {p : ℤ × ℕ}
    (h : st.inState i j = some p) : rxState st j i = p := by simp [rxState_def, h]

/-- Iteration Step 3 guard (line 474): whether any in-neighbor sent a mass message or nonzero
state denominator. -/
def triggerCond (D : Digraph V) (st : AlgoState V) (j : V) : Prop :=
  ∃ i : V, D.Adj i j ∧ ((st.inMass i j).isSome ∨ (rxState st j i).2 ≠ 0)

/-- Definitional unfolding of `triggerCond`. -/
lemma triggerCond_def (D : Digraph V) (st : AlgoState V) (j : V) :
    triggerCond D st j =
      (∃ i : V, D.Adj i j ∧ ((st.inMass i j).isSome ∨ (rxState st j i).2 ≠ 0)) := by rfl

end InitEval

section LexOrder

/-- Lexicographic strict order on `(z, y) : ℕ × ℤ`. -/
def lexLt (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) : Prop :=
  z₁ < z₂ ∨ (z₁ = z₂ ∧ y₁ < y₂)

/-- Lexicographic non-strict order on `(z, y) : ℕ × ℤ`. -/
def lexLe (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) : Prop :=
  z₁ < z₂ ∨ (z₁ = z₂ ∧ y₁ ≤ y₂)

lemma lexLt_def (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) :
    lexLt z₁ y₁ z₂ y₂ = (z₁ < z₂ ∨ (z₁ = z₂ ∧ y₁ < y₂)) := by rfl

lemma lexLe_def (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) :
    lexLe z₁ y₁ z₂ y₂ = (z₁ < z₂ ∨ (z₁ = z₂ ∧ y₁ ≤ y₂)) := by rfl

theorem lexLt_iff_toLex {z₁ : ℕ} {y₁ : ℤ} {z₂ : ℕ} {y₂ : ℤ} :
    lexLt z₁ y₁ z₂ y₂ ↔ toLex (z₁, y₁) < toLex (z₂, y₂) := by
  simp [lexLt_def, Prod.Lex.lt_iff]

theorem lexLe_iff_toLex {z₁ : ℕ} {y₁ : ℤ} {z₂ : ℕ} {y₂ : ℤ} :
    lexLe z₁ y₁ z₂ y₂ ↔ toLex (z₁, y₁) ≤ toLex (z₂, y₂) := by
  simp [lexLe_def, Prod.Lex.le_iff]

theorem lexLe_refl (z : ℕ) (y : ℤ) : lexLe z y z y := Or.inr ⟨rfl, le_rfl⟩

theorem lexLe_trans {z₁ : ℕ} {y₁ : ℤ} {z₂ : ℕ} {y₂ : ℤ} {z₃ : ℕ} {y₃ : ℤ}
    (h₁ : lexLe z₁ y₁ z₂ y₂) (h₂ : lexLe z₂ y₂ z₃ y₃) : lexLe z₁ y₁ z₃ y₃ :=
  lexLe_iff_toLex.mpr ((lexLe_iff_toLex.mp h₁).trans (lexLe_iff_toLex.mp h₂))

theorem lexLt_of_lexLt_of_lexLe {z₁ : ℕ} {y₁ : ℤ} {z₂ : ℕ} {y₂ : ℤ} {z₃ : ℕ} {y₃ : ℤ}
    (h₁ : lexLt z₁ y₁ z₂ y₂) (h₂ : lexLe z₂ y₂ z₃ y₃) : lexLt z₁ y₁ z₃ y₃ :=
  lexLt_iff_toLex.mpr (lt_of_lt_of_le (lexLt_iff_toLex.mp h₁) (lexLe_iff_toLex.mp h₂))

theorem lexLt_of_lexLe_of_lexLt {z₁ : ℕ} {y₁ : ℤ} {z₂ : ℕ} {y₂ : ℤ} {z₃ : ℕ} {y₃ : ℤ}
    (h₁ : lexLe z₁ y₁ z₂ y₂) (h₂ : lexLt z₂ y₂ z₃ y₃) : lexLt z₁ y₁ z₃ y₃ :=
  lexLt_iff_toLex.mpr (lt_of_le_of_lt (lexLe_iff_toLex.mp h₁) (lexLt_iff_toLex.mp h₂))

theorem lexLt_or_lexLe {z₁ : ℕ} {y₁ : ℤ} {z₂ : ℕ} {y₂ : ℤ} :
    lexLt z₁ y₁ z₂ y₂ ∨ lexLe z₂ y₂ z₁ y₁ := by
  rw [lexLt_iff_toLex, lexLe_iff_toLex]
  exact lt_or_ge _ _

theorem not_lexLt_iff_lexLe {z₁ : ℕ} {y₁ : ℤ} {z₂ : ℕ} {y₂ : ℤ} :
    ¬ lexLt z₁ y₁ z₂ y₂ ↔ lexLe z₂ y₂ z₁ y₁ := by
  rw [lexLt_iff_toLex, lexLe_iff_toLex, not_lt]

end LexOrder

/-- Event Trigger Conditions 1 guard (Algorithm 1.A Step 1, lines 496-498). -/
def etc1Cond {V : Type*} (D : Digraph V) (st : AlgoState V) (j : V) : Prop :=
  ∃ i : V, D.Adj i j ∧ lexLt (st.zs j) (st.ys j) (rxState st j i).2 (rxState st j i).1

/-- Definitional unfolding of `etc1Cond`. -/
lemma etc1Cond_def {V : Type*} (D : Digraph V) (st : AlgoState V) (j : V) :
    etc1Cond D st j =
      (∃ i : V, D.Adj i j ∧
        lexLt (st.zs j) (st.ys j) (rxState st j i).2 (rxState st j i).1) := by rfl

section FiniteAlgo

variable {V : Type*} [Fintype V]

/-- Post-reception mass numerator `y_j[k+1]` in Iteration Step 2 (lines 468-469). -/
noncomputable def yPost (D : Digraph V) (st : AlgoState V) (j : V) : ℤ := by
  classical
  exact st.yBuf j + ∑ i ∈ Finset.univ.filter (fun i ↦ D.Adj i j),
    match st.inMass i j with | some (ym, _) => ym | none => 0

/-- Post-reception mass denominator `z_j[k+1]` in Iteration Step 2 (lines 471-472). -/
noncomputable def zPost (D : Digraph V) (st : AlgoState V) (j : V) : ℕ := by
  classical
  exact st.zBuf j + ∑ i ∈ Finset.univ.filter (fun i ↦ D.Adj i j),
    match st.inMass i j with | some (_, zm) => zm | none => 0

/-- Definitional unfolding of `yPost`. -/
lemma yPost_def (D : Digraph V) (st : AlgoState V) (j : V) :
    yPost D st j =
      st.yBuf j + ∑ i ∈ @Finset.filter V (fun i ↦ D.Adj i j)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
        match st.inMass i j with | some (ym, _) => ym | none => 0 := by
  classical rfl

/-- Definitional unfolding of `zPost`. -/
lemma zPost_def (D : Digraph V) (st : AlgoState V) (j : V) :
    zPost D st j =
      st.zBuf j + ∑ i ∈ @Finset.filter V (fun i ↦ D.Adj i j)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
        match st.inMass i j with | some (_, zm) => zm | none => 0 := by
  classical rfl

/-- `yPost` using an arbitrary `DecidableRel D.Adj` instance. -/
theorem yPost_eq_filter (D : Digraph V) [DecidableRel D.Adj] (st : AlgoState V) (j : V) :
    yPost D st j = st.yBuf j + ∑ i ∈ Finset.univ.filter (fun i ↦ D.Adj i j),
      match st.inMass i j with | some (ym, _) => ym | none => 0 := by
  rw [yPost_def]; congr 2; ext; simp

/-- `zPost` using an arbitrary `DecidableRel D.Adj` instance. -/
theorem zPost_eq_filter (D : Digraph V) [DecidableRel D.Adj] (st : AlgoState V) (j : V) :
    zPost D st j = st.zBuf j + ∑ i ∈ Finset.univ.filter (fun i ↦ D.Adj i j),
      match st.inMass i j with | some (_, zm) => zm | none => 0 := by
  rw [zPost_def]; congr 2; ext; simp

/-- Unfiltered `Fintype` sum expression for `yPost`. -/
theorem yPost_eq_sum (D : Digraph V) [DecidableRel D.Adj] (st : AlgoState V) (j : V) :
    yPost D st j = st.yBuf j + ∑ i : V,
      if D.Adj i j then match st.inMass i j with | some (ym, _) => ym | none => 0 else 0 := by
  rw [yPost_eq_filter, Finset.sum_filter]

/-- Unfiltered `Fintype` sum expression for `zPost`. -/
theorem zPost_eq_sum (D : Digraph V) [DecidableRel D.Adj] (st : AlgoState V) (j : V) :
    zPost D st j = st.zBuf j + ∑ i : V,
      if D.Adj i j then match st.inMass i j with | some (_, zm) => zm | none => 0 else 0 := by
  rw [zPost_eq_filter, Finset.sum_filter]

theorem zBuf_le_zPost (D : Digraph V) (st : AlgoState V) (j : V) :
    st.zBuf j ≤ zPost D st j := by
  rw [zPost_def]
  exact Nat.le_add_right _ _

/-- State pair `(z, y)` after Event Trigger Conditions 1 (Algorithm 1.A Step 1, lines 501-506). -/
noncomputable def etc1Pair (D : Digraph V) (st : AlgoState V) (j : V) : ℕ × ℤ := by
  classical
  exact ofLex ((insert (toLex (st.zs j, st.ys j))
    ((Finset.univ.filter fun i ↦ D.Adj i j).image
      fun i ↦ toLex ((rxState st j i).2, (rxState st j i).1))).max'
    (Finset.insert_nonempty _ _))

/-- Definitional unfolding of `etc1Pair`. -/
lemma etc1Pair_def (D : Digraph V) (st : AlgoState V) (j : V) :
    etc1Pair D st j =
      ofLex ((insert (toLex (st.zs j, st.ys j))
        ((@Finset.filter V (fun i ↦ D.Adj i j)
            (fun _ ↦ Classical.propDecidable _) Finset.univ).image
          fun i ↦ toLex ((rxState st j i).2, (rxState st j i).1))).max'
        (Finset.insert_nonempty _ _)) := by
  classical rfl

/-- `etc1Pair` is lexicographically `≥` the node's own `(zs j, ys j)`. -/
theorem lexLe_etc1Pair_self (D : Digraph V) (st : AlgoState V) (j : V) :
    lexLe (st.zs j) (st.ys j) (etc1Pair D st j).1 (etc1Pair D st j).2 := by
  classical
  rw [lexLe_iff_toLex, etc1Pair_def]
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- `etc1Pair` is lexicographically `≥` every in-neighbor's received state `(rxZ, rxY)`. -/
theorem lexLe_etc1Pair_neighbor {D : Digraph V} {st : AlgoState V} {j i : V} (hij : D.Adj i j) :
    lexLe (rxState st j i).2 (rxState st j i).1 (etc1Pair D st j).1 (etc1Pair D st j).2 := by
  classical
  rw [lexLe_iff_toLex, etc1Pair_def]
  refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, rfl⟩

/-- When `¬ etc1Cond`, `etc1Pair` stays at `(st.zs j, st.ys j)`. -/
theorem etc1Pair_eq_self_of_not (D : Digraph V) (st : AlgoState V) (j : V)
    (h : ¬ etc1Cond D st j) : etc1Pair D st j = (st.zs j, st.ys j) := by
  classical
  rw [etc1Pair_def]
  let S : Finset (Lex (ℕ × ℤ)) :=
    insert (toLex (st.zs j, st.ys j))
      ((Finset.univ.filter fun i ↦ D.Adj i j).image
        fun i ↦ toLex ((rxState st j i).2, (rxState st j i).1))
  have hmax : ∀ x ∈ S, x ≤ toLex (st.zs j, st.ys j) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
      have hij : D.Adj i j := (Finset.mem_filter.mp hi).2
      rw [← lexLe_iff_toLex, ← not_lexLt_iff_lexLe]
      exact fun hlt ↦ h ⟨i, hij, hlt⟩
  have heq : S.max' (Finset.insert_nonempty _ _) = toLex (st.zs j, st.ys j) :=
    le_antisymm (Finset.max'_le _ _ _ hmax) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  exact congrArg ofLex heq

/-- When `etc1Cond` holds, `etc1Pair` strictly increases `(zs j, ys j)` and equals some
in-neighbor's received state pair. -/
theorem etc1Pair_of_cond {D : Digraph V} {st : AlgoState V} {j : V} (h : etc1Cond D st j) :
    lexLt (st.zs j) (st.ys j) (etc1Pair D st j).1 (etc1Pair D st j).2 ∧
      ∃ i : V, D.Adj i j ∧ etc1Pair D st j = ((rxState st j i).2, (rxState st j i).1) := by
  classical
  obtain ⟨i₀, hi₀, hlt₀⟩ := h
  have hlt_max : lexLt (st.zs j) (st.ys j) (etc1Pair D st j).1 (etc1Pair D st j).2 :=
    lexLt_of_lexLt_of_lexLe hlt₀ (lexLe_etc1Pair_neighbor hi₀)
  refine ⟨hlt_max, ?_⟩
  rw [etc1Pair_def]
  let S : Finset (Lex (ℕ × ℤ)) :=
    insert (toLex (st.zs j, st.ys j))
      ((Finset.univ.filter fun i ↦ D.Adj i j).image
        fun i ↦ toLex ((rxState st j i).2, (rxState st j i).1))
  have hmem : S.max' (Finset.insert_nonempty _ _) ∈ S := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hmem with hself | hnbr
  · exfalso
    rw [etc1Pair_def] at hlt_max
    change lexLt (st.zs j) (st.ys j) (ofLex (S.max' _)).1 (ofLex (S.max' _)).2 at hlt_max
    rw [hself] at hlt_max
    rcases hlt_max with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hnbr
    refine ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
    simpa using congrArg ofLex heq.symm

/-- Event Trigger Conditions 2 guard (Algorithm 1.A Step 2, lines 507-510). -/
noncomputable def etc2Cond (D : Digraph V) (st : AlgoState V) (j : V) : Prop :=
  lexLt (etc1Pair D st j).1 (etc1Pair D st j).2 (zPost D st j) (yPost D st j)

/-- Definitional unfolding of `etc2Cond`. -/
lemma etc2Cond_def (D : Digraph V) (st : AlgoState V) (j : V) :
    etc2Cond D st j =
      lexLt (etc1Pair D st j).1 (etc1Pair D st j).2 (zPost D st j) (yPost D st j) := by rfl

/-- Updated state `(z_j^s[k+1], y_j^s[k+1])` after Algorithm 1 Step 3 (and Algorithm 1.A). -/
noncomputable def nextStatePair (D : Digraph V) (st : AlgoState V) (j : V) : ℕ × ℤ := by
  classical
  exact if triggerCond D st j then
    if etc2Cond D st j then (zPost D st j, yPost D st j) else etc1Pair D st j
  else (st.zs j, st.ys j)

/-- Definitional unfolding of `nextStatePair`. -/
lemma nextStatePair_def (D : Digraph V) (st : AlgoState V) (j : V) :
    nextStatePair D st j =
      @ite _ (triggerCond D st j) (Classical.propDecidable _)
        (@ite _ (etc2Cond D st j) (Classical.propDecidable _)
          (zPost D st j, yPost D st j) (etc1Pair D st j))
        (st.zs j, st.ys j) := by
  classical rfl

theorem nextStatePair_of_not_trigger {D : Digraph V} {st : AlgoState V} {j : V}
    (h : ¬ triggerCond D st j) : nextStatePair D st j = (st.zs j, st.ys j) := by
  classical simp [nextStatePair_def, h]

theorem nextStatePair_of_etc2 {D : Digraph V} {st : AlgoState V} {j : V}
    (ht : triggerCond D st j) (h2 : etc2Cond D st j) :
    nextStatePair D st j = (zPost D st j, yPost D st j) := by
  classical simp [nextStatePair_def, ht, h2]

theorem nextStatePair_of_not_etc2 {D : Digraph V} {st : AlgoState V} {j : V}
    (ht : triggerCond D st j) (h2 : ¬ etc2Cond D st j) :
    nextStatePair D st j = etc1Pair D st j := by
  classical simp [nextStatePair_def, ht, h2]

theorem lexLe_self_nextStatePair (D : Digraph V) (st : AlgoState V) (j : V) :
    lexLe (st.zs j) (st.ys j) (nextStatePair D st j).1 (nextStatePair D st j).2 := by
  classical
  by_cases ht : triggerCond D st j
  · by_cases h2 : etc2Cond D st j
    · rw [nextStatePair_of_etc2 ht h2]
      exact (lexLt_of_lexLe_of_lexLt (lexLe_etc1Pair_self D st j) h2).elim
        Or.inl fun ⟨heq, hlt⟩ ↦ Or.inr ⟨heq, hlt.le⟩
    · rw [nextStatePair_of_not_etc2 ht h2]
      exact lexLe_etc1Pair_self D st j
  · rw [nextStatePair_of_not_trigger ht]
    exact lexLe_refl _ _

/-- State broadcast flag `S_br_j` after Step 3 (`triggerCond` ∧ (`etc1Cond` ∨ `etc2Cond`)). -/
noncomputable def sBrFlag (D : Digraph V) (st : AlgoState V) (j : V) : Prop :=
  triggerCond D st j ∧ (etc1Cond D st j ∨ etc2Cond D st j)

/-- Definitional unfolding of `sBrFlag`. -/
lemma sBrFlag_def (D : Digraph V) (st : AlgoState V) (j : V) :
    sBrFlag D st j = (triggerCond D st j ∧ (etc1Cond D st j ∨ etc2Cond D st j)) := by rfl

/-- Event Trigger Conditions 3 guard (Algorithm 1.A Step 3, lines 511-514). -/
noncomputable def etc3Cond (D : Digraph V) (st : AlgoState V) (j : V) : Prop :=
  let ns := nextStatePair D st j
  (0 < zPost D st j ∧ zPost D st j < ns.1) ∨
    (zPost D st j = ns.1 ∧ yPost D st j < ns.2)

/-- Definitional unfolding of `etc3Cond`. -/
lemma etc3Cond_def (D : Digraph V) (st : AlgoState V) (j : V) :
    etc3Cond D st j =
      ((0 < zPost D st j ∧ zPost D st j < (nextStatePair D st j).1) ∨
        (zPost D st j = (nextStatePair D st j).1 ∧
          yPost D st j < (nextStatePair D st j).2)) := by rfl

/-- Mass-transmission flag `M_tr_j` after Step 3 and Step 4 (lines 474-475, 514). -/
noncomputable def mTrFlag (D : Digraph V) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) : Prop :=
  (triggerCond D st j ∧ etc3Cond D st j) ∨ uz j (st.subCnt j) = 1

/-- Definitional unfolding of `mTrFlag`. -/
lemma mTrFlag_def (D : Digraph V) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) :
    mTrFlag D uz st j =
      ((triggerCond D st j ∧ etc3Cond D st j) ∨ uz j (st.subCnt j) = 1) := by rfl

/-- One synchronous iteration (Steps 1-7) of Algorithm 1 (lines 463-481). -/
noncomputable def algoStep (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) : AlgoState V := by
  classical
  exact
    { yBuf := fun j ↦ if mTrFlag D uz st j then 0 else yPost D st j
      zBuf := fun j ↦ if mTrFlag D uz st j then 0 else zPost D st j
      ys := fun j ↦ (nextStatePair D st j).2
      zs := fun j ↦ (nextStatePair D st j).1
      subCnt := fun j ↦ if mTrFlag D uz st j then st.subCnt j + 1 else st.subCnt j
      rrPtr := fun j ↦
        if mTrFlag D uz st j then (st.rrPtr j + 1) % D.outDegree j else st.rrPtr j
      inMass := fun i l ↦
        if mTrFlag D uz st i ∧ rrNext D outOrder i (st.rrPtr i) = l then
          some (yPost D st i + uy i (st.subCnt i), zPost D st i + uz i (st.subCnt i))
        else none
      inState := fun i l ↦
        if sBrFlag D st i ∧ D.Adj i l then
          some ((nextStatePair D st i).2, (nextStatePair D st i).1)
        else none }

@[simp] theorem algoStep_yBuf (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) :
    (algoStep D outOrder uy uz st).yBuf j =
      @ite _ (mTrFlag D uz st j) (Classical.propDecidable _) 0 (yPost D st j) := by
  classical rfl

@[simp] theorem algoStep_zBuf (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) :
    (algoStep D outOrder uy uz st).zBuf j =
      @ite _ (mTrFlag D uz st j) (Classical.propDecidable _) 0 (zPost D st j) := by
  classical rfl

@[simp] theorem algoStep_ys (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) :
    (algoStep D outOrder uy uz st).ys j = (nextStatePair D st j).2 := by rfl

@[simp] theorem algoStep_zs (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) :
    (algoStep D outOrder uy uz st).zs j = (nextStatePair D st j).1 := by rfl

@[simp] theorem algoStep_subCnt (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) :
    (algoStep D outOrder uy uz st).subCnt j =
      @ite _ (mTrFlag D uz st j) (Classical.propDecidable _)
        (st.subCnt j + 1) (st.subCnt j) := by
  classical rfl

@[simp] theorem algoStep_rrPtr (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (j : V) :
    (algoStep D outOrder uy uz st).rrPtr j =
      @ite _ (mTrFlag D uz st j) (Classical.propDecidable _)
        ((st.rrPtr j + 1) % D.outDegree j) (st.rrPtr j) := by
  classical rfl

@[simp] theorem algoStep_inMass (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (i l : V) :
    (algoStep D outOrder uy uz st).inMass i l =
      @ite _ (mTrFlag D uz st i ∧ rrNext D outOrder i (st.rrPtr i) = l)
        (Classical.propDecidable _)
        (some (yPost D st i + uy i (st.subCnt i), zPost D st i + uz i (st.subCnt i)))
        none := by
  classical
  by_cases h1 : mTrFlag D uz st i <;> by_cases h2 : rrNext D outOrder i (st.rrPtr i) = l <;>
    simp [algoStep, h1, h2]

@[simp] theorem algoStep_inState (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (st : AlgoState V) (i l : V) :
    (algoStep D outOrder uy uz st).inState i l =
      @ite _ (sBrFlag D st i ∧ D.Adj i l) (Classical.propDecidable _)
        (some ((nextStatePair D st i).2, (nextStatePair D st i).1))
        none := by
  classical
  by_cases h1 : sBrFlag D st i <;> by_cases h2 : D.Adj i l <;>
    simp [algoStep, h1, h2]

theorem algoStep_subCnt_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : mTrFlag D uz st j) : (algoStep D outOrder uy uz st).subCnt j = st.subCnt j + 1 := by
  classical simp [h]

theorem algoStep_subCnt_neg {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : ¬ mTrFlag D uz st j) : (algoStep D outOrder uy uz st).subCnt j = st.subCnt j := by
  classical simp [h]

theorem algoStep_rrPtr_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : mTrFlag D uz st j) :
    (algoStep D outOrder uy uz st).rrPtr j = (st.rrPtr j + 1) % D.outDegree j := by
  classical simp [h]

theorem algoStep_rrPtr_neg {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : ¬ mTrFlag D uz st j) : (algoStep D outOrder uy uz st).rrPtr j = st.rrPtr j := by
  classical simp [h]

theorem algoStep_yBuf_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : mTrFlag D uz st j) : (algoStep D outOrder uy uz st).yBuf j = 0 := by
  classical simp [h]

theorem algoStep_yBuf_neg {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : ¬ mTrFlag D uz st j) : (algoStep D outOrder uy uz st).yBuf j = yPost D st j := by
  classical simp [h]

theorem algoStep_zBuf_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : mTrFlag D uz st j) : (algoStep D outOrder uy uz st).zBuf j = 0 := by
  classical simp [h]

theorem algoStep_zBuf_neg {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {j : V}
    (h : ¬ mTrFlag D uz st j) : (algoStep D outOrder uy uz st).zBuf j = zPost D st j := by
  classical simp [h]

theorem algoStep_inMass_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {i l : V}
    (hm : mTrFlag D uz st i) (hl : rrNext D outOrder i (st.rrPtr i) = l) :
    (algoStep D outOrder uy uz st).inMass i l =
      some (yPost D st i + uy i (st.subCnt i), zPost D st i + uz i (st.subCnt i)) := by
  classical simp [hm, hl]

theorem algoStep_inMass_neg {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {i l : V}
    (h : ¬ (mTrFlag D uz st i ∧ rrNext D outOrder i (st.rrPtr i) = l)) :
    (algoStep D outOrder uy uz st).inMass i l = none := by
  classical simp [h]

theorem algoStep_inState_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {i l : V}
    (hs : sBrFlag D st i) (hadj : D.Adj i l) :
    (algoStep D outOrder uy uz st).inState i l =
      some ((nextStatePair D st i).2, (nextStatePair D st i).1) := by
  classical simp [hs, hadj]

theorem algoStep_inState_neg {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {st : AlgoState V} {i l : V}
    (h : ¬ (sBrFlag D st i ∧ D.Adj i l)) :
    (algoStep D outOrder uy uz st).inState i l = none := by
  classical simp [h]

/-- Trajectory of Algorithm 1 starting from `initState`. -/
noncomputable def algoExec (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) : ℕ → AlgoState V
  | 0 => initState D uy uz
  | k + 1 => algoStep D outOrder uy uz (algoExec D outOrder uy uz k)

@[simp] theorem algoExec_zero (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) :
    algoExec D outOrder uy uz 0 = initState D uy uz := by rfl

@[simp] theorem algoExec_succ (D : Digraph V) (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (k : ℕ) :
    algoExec D outOrder uy uz (k + 1) =
      algoStep D outOrder uy uz (algoExec D outOrder uy uz k) := by rfl

end FiniteAlgo

end Algorithm

section Predicates

/-- Valid substate assignment across the network respecting privacy roles `Vp` (Remark, lines
435-440; `Offset_values`, lines 403-412). -/
def IsValidAssignment {V : Type*} (Dmax : ℕ) (Vp : Set V) (yInit : V → ℤ)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) : Prop :=
  (∀ j, j ∈ Vp → IsValidPrivateSubstates Dmax (yInit j) (uy j) (uz j)) ∧
    (∀ i, i ∉ Vp → IsValidSubstates Dmax (yInit i) (uy i) (uz i))

/-- Definitional unfolding of `IsValidAssignment`. -/
lemma isValidAssignment_def {V : Type*} (Dmax : ℕ) (Vp : Set V) (yInit : V → ℤ)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) :
    IsValidAssignment Dmax Vp yInit uy uz =
      ((∀ j, j ∈ Vp → IsValidPrivateSubstates Dmax (yInit j) (uy j) (uz j)) ∧
        (∀ i, i ∉ Vp → IsValidSubstates Dmax (yInit i) (uy i) (uz i))) := by rfl

variable {V : Type*} [Fintype V]

/-- Leading mass condition (`\eqref{great_z_prop1_det}`, `\eqref{great_z_prop2_det}`,
lines 593-600) evaluated on post-reception mass variables `(zPost, yPost)` at step `k`. -/
def IsLeadingMass (D : Digraph V) (st : AlgoState V) (j : V) : Prop :=
  (∀ i : V, zPost D st i ≤ zPost D st j) ∧
    (∀ l : V, zPost D st l = zPost D st j → yPost D st l ≤ yPost D st j)

/-- Definitional unfolding of `IsLeadingMass`. -/
lemma isLeadingMass_def (D : Digraph V) (st : AlgoState V) (j : V) :
    IsLeadingMass D st j =
      ((∀ i : V, zPost D st i ≤ zPost D st j) ∧
        (∀ l : V, zPost D st l = zPost D st j → yPost D st l ≤ yPost D st j)) := by rfl

/-- `IsLeadingMass` is equivalent to `∀ i, lexLe (zPost i) (yPost i) (zPost j) (yPost j)`. -/
theorem isLeadingMass_iff_lexLe {D : Digraph V} {st : AlgoState V} {j : V} :
    IsLeadingMass D st j ↔
      ∀ i : V, lexLe (zPost D st i) (yPost D st i) (zPost D st j) (yPost D st j) := by
  constructor
  · rintro ⟨hz, hy⟩ i
    rcases lt_or_eq_of_le (hz i) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hy i heq⟩
  · intro h
    refine ⟨fun i ↦ ?_, fun l hl ↦ ?_⟩
    · rcases h i with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    · rcases h l with hlt | ⟨_, hle⟩
      · omega
      · exact hle

/-- Quantized average consensus condition `\eqref{initial_average}`, `\eqref{alpha_q}`
(lines 349-360): every node's rational state `q_j^s` equals `(∑ yInit) / n`. -/
def HasReachedConsensus (st : AlgoState V) (yInit : V → ℤ) : Prop :=
  ∀ j : V, st.qs j = (∑ l : V, (yInit l : ℚ)) / (Fintype.card V : ℚ)

/-- Definitional unfolding of `HasReachedConsensus`. -/
lemma hasReachedConsensus_def (st : AlgoState V) (yInit : V → ℤ) :
    HasReachedConsensus st yInit =
      (∀ j : V, st.qs j = (∑ l : V, (yInit l : ℚ)) / (Fintype.card V : ℚ)) := by rfl

/-- Silence condition (Problem P3, line 366): no node triggers mass transmission or state
broadcast during the iteration starting at `st`. -/
def IsSilent (D : Digraph V) (uz : V → ℕ → ℕ) (st : AlgoState V) : Prop :=
  ∀ j : V, ¬ mTrFlag D uz st j ∧ ¬ sBrFlag D st j

/-- Definitional unfolding of `IsSilent`. -/
lemma isSilent_def (D : Digraph V) (uz : V → ℕ → ℕ) (st : AlgoState V) :
    IsSilent D uz st = (∀ j : V, ¬ mTrFlag D uz st j ∧ ¬ sBrFlag D st j) := by rfl

/-- Exact observation equivalence for curious nodes `Vc`: two valid configurations are
indistinguishable to `Vc` if they agree on all `Vc` initial data and produce identical incoming
mass and state messages at every `c ∈ Vc` for all time steps `k : ℕ`. -/
def CuriousIndistinguishable (D : Digraph V) (outOrder : OutOrder D) (Vc : Set V)
    (yInit₁ : V → ℤ) (uy₁ : V → ℕ → ℤ) (uz₁ : V → ℕ → ℕ)
    (yInit₂ : V → ℤ) (uy₂ : V → ℕ → ℤ) (uz₂ : V → ℕ → ℕ) : Prop :=
  (∀ c, c ∈ Vc → yInit₁ c = yInit₂ c ∧ uy₁ c = uy₂ c ∧ uz₁ c = uz₂ c) ∧
    (∀ k : ℕ, ∀ i : V, ∀ c, c ∈ Vc →
      (algoExec D outOrder uy₁ uz₁ k).inMass i c =
        (algoExec D outOrder uy₂ uz₂ k).inMass i c ∧
      (algoExec D outOrder uy₁ uz₁ k).inState i c =
        (algoExec D outOrder uy₂ uz₂ k).inState i c)

/-- Definitional unfolding of `CuriousIndistinguishable`. -/
lemma curiousIndistinguishable_def (D : Digraph V) (outOrder : OutOrder D) (Vc : Set V)
    (yInit₁ : V → ℤ) (uy₁ : V → ℕ → ℤ) (uz₁ : V → ℕ → ℕ)
    (yInit₂ : V → ℤ) (uy₂ : V → ℕ → ℤ) (uz₂ : V → ℕ → ℕ) :
    CuriousIndistinguishable D outOrder Vc yInit₁ uy₁ uz₁ yInit₂ uy₂ uz₂ =
      ((∀ c, c ∈ Vc → yInit₁ c = yInit₂ c ∧ uy₁ c = uy₂ c ∧ uz₁ c = uz₂ c) ∧
        (∀ k : ℕ, ∀ i : V, ∀ c, c ∈ Vc →
          (algoExec D outOrder uy₁ uz₁ k).inMass i c =
            (algoExec D outOrder uy₂ uz₂ k).inMass i c ∧
          (algoExec D outOrder uy₁ uz₁ k).inState i c =
            (algoExec D outOrder uy₂ uz₂ k).inState i c)) := by rfl

/-- Definition 1 (`\label{Definition_Quant_Privacy}`, lines 339-342): node `j ∈ Vp` preserves
privacy of `yInit j` against curious nodes `Vc` if no finite closed real interval `[α, β]`
(`α < β`) contains all values `yInit' j` consistent with valid assignments indistinguishable
to `Vc`. -/
def PreservesPrivacy (D : Digraph V) (outOrder : OutOrder D) (Vp Vc : Set V)
    (yInit : V → ℤ) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) : Prop :=
  ∀ α β : ℝ, α < β →
    ∃ yInit' uy' uz',
      IsValidAssignment D.maxOutDegree Vp yInit' uy' uz' ∧
        CuriousIndistinguishable D outOrder Vc yInit uy uz yInit' uy' uz' ∧
        ((yInit' j : ℝ) < α ∨ β < (yInit' j : ℝ))

/-- Definitional unfolding of `PreservesPrivacy`. -/
lemma preservesPrivacy_def (D : Digraph V) (outOrder : OutOrder D) (Vp Vc : Set V)
    (yInit : V → ℤ) (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (j : V) :
    PreservesPrivacy D outOrder Vp Vc yInit uy uz j =
      (∀ α β : ℝ, α < β →
        ∃ yInit' uy' uz',
          IsValidAssignment D.maxOutDegree Vp yInit' uy' uz' ∧
            CuriousIndistinguishable D outOrder Vc yInit uy uz yInit' uy' uz' ∧
            ((yInit' j : ℝ) < α ∨ β < (yInit' j : ℝ))) := by rfl

end Predicates

section NonVacuity

/-- The 4-node network digraph of Figure 1 (`\label{prob_form_graph}`, lines 317-324):
`0` (`v_{j₁} ∈ Vp`), `1` (`v_{j₂} ∈ Vp`), `2` (`v_c ∈ Vc`), `3` (`v_λ ∈ Vn`), with directed
arcs `3 → 0 → 1 → 3` and `1 → 2 → 0`. -/
def figOneDigraph : Digraph (Fin 4) :=
  Digraph.ofArcSet {(3, 0), (0, 1), (1, 3), (1, 2), (2, 0)}

/-- Non-vacuity witness: the standing hypotheses (`n ≥ 2`, loopless strongly connected digraph,
disjoint `Vp, Vc`, nonempty `Vp, Vc, Vn`, valid `OutOrder`, and valid `IsValidAssignment` with
`1 ≤ D.maxOutDegree`) are jointly inhabited on the Figure 1 network. -/
theorem figOne_nonVacuous :
    ∃ (D : Digraph (Fin 4)) (_ : OutOrder D) (Vp Vc : Set (Fin 4))
      (yInit : Fin 4 → ℤ) (uy : Fin 4 → ℕ → ℤ) (uz : Fin 4 → ℕ → ℕ),
      2 ≤ Fintype.card (Fin 4) ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
        Disjoint Vp Vc ∧ Vp.Nonempty ∧ Vc.Nonempty ∧ (Set.univ \ (Vp ∪ Vc)).Nonempty ∧
        IsValidAssignment D.maxOutDegree Vp yInit uy uz := by
  classical
  have hLoopless : figOneDigraph.IsLoopless := by
    intro v hv
    fin_cases v <;> simp [figOneDigraph, Digraph.ofArcSet_adj] at hv
  have hSC : figOneDigraph.IsStronglyConnected := by
    have h30 : Relation.ReflTransGen figOneDigraph.Adj 3 0 :=
      .single (by simp [figOneDigraph])
    have h01 : Relation.ReflTransGen figOneDigraph.Adj 0 1 :=
      .single (by simp [figOneDigraph])
    have h13 : Relation.ReflTransGen figOneDigraph.Adj 1 3 :=
      .single (by simp [figOneDigraph])
    have h12 : Relation.ReflTransGen figOneDigraph.Adj 1 2 :=
      .single (by simp [figOneDigraph])
    have h20 : Relation.ReflTransGen figOneDigraph.Adj 2 0 :=
      .single (by simp [figOneDigraph])
    intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact h01
    · exact h01.trans h12
    · exact h01.trans h13
    · exact h13.trans h30
    · exact .refl
    · exact h12
    · exact h13
    · exact h20
    · exact h20.trans h01
    · exact .refl
    · exact (h20.trans h01).trans h13
    · exact h30
    · exact h30.trans h01
    · exact (h30.trans h01).trans h12
    · exact .refl
  have outOrder : OutOrder figOneDigraph := fun j ↦ by
    have hdeg : Fintype.card (figOneDigraph.outNeighborSet j) = figOneDigraph.outDegree j := by
      rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
      simp
    exact (Fintype.equivFinOfCardEq hdeg).symm
  let Vp : Set (Fin 4) := {0, 1}
  let Vc : Set (Fin 4) := {2}
  have hDisj : Disjoint Vp Vc := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    simp only [Vp, Vc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    omega
  let yInit : Fin 4 → ℤ := ![4, 7, 1, 2]
  have hpriv : ∀ j : Fin 4,
      ∃ uy_j uz_j, IsValidPrivateSubstates figOneDigraph.maxOutDegree (yInit j) uy_j uz_j :=
    fun j ↦ exists_validPrivateSubstates figOneDigraph.maxOutDegree (yInit j)
  choose uyPriv uzPriv huyPriv using hpriv
  let uy : Fin 4 → ℕ → ℤ := fun j s ↦
    if j ∈ Vp then uyPriv j s else nonPrivateUy figOneDigraph.maxOutDegree (yInit j) s
  let uz : Fin 4 → ℕ → ℕ := fun j s ↦
    if j ∈ Vp then uzPriv j s else canonicalUz figOneDigraph.maxOutDegree s
  refine ⟨figOneDigraph, outOrder, Vp, Vc, yInit, uy, uz, by decide, hLoopless, hSC, hDisj,
    ⟨0, by simp [Vp]⟩, ⟨2, by simp [Vc]⟩, ⟨3, by simp [Vp, Vc]⟩, ?_⟩
  refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [uy, uz, hj] using huyPriv j
  · simpa [uy, uz, hi] using isValidSubstates_nonPrivate figOneDigraph.maxOutDegree (yInit i)

end NonVacuity

end Papers.arxiv_2207_08244
