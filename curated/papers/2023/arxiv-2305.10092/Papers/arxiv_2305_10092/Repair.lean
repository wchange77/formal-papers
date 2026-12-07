module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Bard, Swen Jacobs, Yakir Vizel,
   "Automatic and Incremental Repair for Speculative Information Leaks", arXiv:2305.10092,
   https://arxiv.org/abs/2305.10092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10092.SpeculativeSemantics

/-!
# Leaking-Trace Analysis, Fence Insertion, and Incremental Refinement

This module formalizes Section 4.1 (`main.tex:916-967`) and Lemma 5 (Incrementality,
`lemma:refinement`, `main.tex:994-1014`) of Bard, Jacobs, and Vizel, "Automatic and Incremental
Repair for Speculative Information Leaks" (`arXiv:2305.10092`).

## Main definitions

- `IsSpeculativeSplitPoint`, `nonSpecPrefix`, `specSuffix`: speculative split point `k`,
  non-speculating prefix `π^{[0..k-1]}`, and speculating suffix `π^k` (Definition 2,
  `main.tex:921-928`).
- `InSpecSuffix`: execution of an instruction `i ∈ P` (or its guarded assertion `a_i`) inside
  the speculating suffix `π^k`.
- `refinementRel`: simulation relation between `M̂_i` and `M̂` (`main.tex:936-943, 994-999`).
- `CoreSpecState`, `coreSpecInit`, `coreSpecTS`, `coreSpecBad`: fence-independent `(X, spec)`
  projection of `M̂`, supporting sound incremental SPACER frame reuse across `AddFence` steps.

## Main results

- `exists_unique_speculativeSplitPoint`, `nonSpecPrefix_spec_zero`, `specSuffix_spec_pos`:
  existence, uniqueness, and `spec` signs on the prefix and suffix of a leaking trace.
- `lemma_repair` (Lemma 4, `lemma:repair`, `main.tex:952-960`): every `i ∈ π^k` satisfies
  `i ∉ B`, and adding a fence at `i` eliminates both `π` and every execution ending with `π^k`
  (both literally and under updated fence valuations with `fence_i = true`).
- `exists_inSpecSuffix_of_bad`, `specTS_safe_of_all_fenced`: every leaking execution has an
  unfenced instruction in `π^k`, and fencing all instructions makes `M̂` SAFE (`main.tex:991`).
- `lemma_refinement` (Lemma 5, `lemma:refinement`, `main.tex:994-999`): `M ≤_sim M̂_i ≤_sim M̂`
  via `Cslib.LTS.IsSimulation`, plus step-bounded reachability inclusion
  (`lemma_refinement_reachability`) and incremental PDR frame preservation
  (`spacerInvariant_addFence`).
-/

public section

namespace Papers.arxiv_2305_10092

universe u v w

/-!
## Definitions 2–3 and Lemma 4 (`lemma:repair`, `main.tex:921-960`)
-/

section SplitAndRepair

variable {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
variable {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}

/-- Definition 2 (`main.tex:921-928`): `split` is the *speculative split point* of an execution
`π` if `0 < split < π.length`, `π[split - 1].spec = 0`, and `0 < π[split].spec`. -/
def IsSpeculativeSplitPoint (π : List (SpecState Var SortOf Loc)) (split : ℕ) : Prop :=
  0 < split ∧ ∃ hlt : split < π.length,
    (π[split - 1]'(by omega)).spec = 0 ∧ 0 < (π[split]'hlt).spec

/-- Characterization of `IsSpeculativeSplitPoint`. -/
theorem isSpeculativeSplitPoint_iff {π : List (SpecState Var SortOf Loc)} {split : ℕ} :
    IsSpeculativeSplitPoint π split ↔
      0 < split ∧ ∃ hlt : split < π.length,
        (π[split - 1]'(by omega)).spec = 0 ∧ 0 < (π[split]'hlt).spec :=
  Iff.rfl

/-- The non-speculating prefix `π^{[0..split-1]}` (`main.tex:925`). -/
@[expose]
def nonSpecPrefix (π : List (SpecState Var SortOf Loc)) (split : ℕ) :
    List (SpecState Var SortOf Loc) :=
  π.take split

/-- Length of `nonSpecPrefix π split`. -/
@[simp]
theorem nonSpecPrefix_length (π : List (SpecState Var SortOf Loc)) (split : ℕ) :
    (nonSpecPrefix π split).length = min split π.length :=
  List.length_take

/-- Indexing into `nonSpecPrefix π split`. -/
@[simp]
theorem nonSpecPrefix_getElem (π : List (SpecState Var SortOf Loc)) (split t : ℕ)
    (ht : t < (nonSpecPrefix π split).length) :
    (nonSpecPrefix π split)[t] = π[t]'(by
      have hlen : (nonSpecPrefix π split).length = min split π.length := List.length_take
      omega) :=
  List.getElem_take

/-- The speculating suffix `π^{split}` (`main.tex:926`). -/
@[expose]
def specSuffix (π : List (SpecState Var SortOf Loc)) (split : ℕ) :
    List (SpecState Var SortOf Loc) :=
  π.drop split

/-- Every leaking execution of `M̂` (for a non-speculatively safe program `M`) has a unique
speculative split point (`main.tex:919-928`, corollary of Lemma 2). -/
theorem exists_unique_speculativeSplitPoint
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    {π : List (SpecState Var SortOf Loc)} (hex : (specTS P vinst k B).IsExecution π)
    (hbad : specBad (π.getLast hex.ne_nil)) :
    ∃! split : ℕ, IsSpeculativeSplitPoint π split := by
  obtain ⟨_, _, j, ⟨hj_lt, hj0, hj1⟩, huniq⟩ := lemma_gspec hsafeM hex hbad
  refine ⟨j + 1, ⟨Nat.zero_lt_succ j, hj_lt, hj0, hj1⟩, ?_⟩
  rintro s ⟨hs_pos, hs_lt, hs0, hs1⟩
  have heq : s - 1 = j := huniq (s - 1) ⟨by omega, hs0, by
    have hidx : s - 1 + 1 = s := by omega
    simpa only [hidx] using hs1⟩
  omega

/-- Every state in the non-speculating prefix `π^{[0..split-1]}` has `spec = 0` (`main.tex:930`). -/
theorem nonSpecPrefix_spec_zero {π : List (SpecState Var SortOf Loc)}
    (hp : (specTS P vinst k B).IsPath π) {split : ℕ} (hsplit : IsSpeculativeSplitPoint π split)
    {t : ℕ} (ht : t < (nonSpecPrefix π split).length) :
    (nonSpecPrefix π split)[t].spec = 0 := by
  rcases hsplit with ⟨hs_pos, hs_lt, hs0, _⟩
  have ht_lt : t < split := by
    simp only [nonSpecPrefix, List.length_take] at ht
    omega
  have hmono := specTS_spec_mono_index hp (by omega : t ≤ split - 1) (by omega)
  simp only [nonSpecPrefix, List.getElem_take]
  omega

/-- Every state in the speculating suffix `π^{split}` has `spec > 0` (`main.tex:932`). -/
theorem specSuffix_spec_pos {π : List (SpecState Var SortOf Loc)}
    (hp : (specTS P vinst k B).IsPath π) {split : ℕ} (hsplit : IsSpeculativeSplitPoint π split)
    {t : ℕ} (ht : t < (specSuffix π split).length) :
    0 < (specSuffix π split)[t].spec := by
  rcases hsplit with ⟨_, hs_lt, _, hs1⟩
  have hlt : split + t < π.length := by
    simp only [specSuffix, List.length_drop] at ht
    omega
  have hmono := specTS_spec_mono_index hp (Nat.le_add_right split t) hlt
  simp only [specSuffix, List.getElem_drop]
  omega

/-- Definition 3 (`main.tex:936-943`): after adding a fence to `i`, `Init̂_i` sets `fence_i = true`
and preserves all other fence initializations. -/
theorem specInit_addFence_self {i : Loc} {s : SpecState Var SortOf Loc}
    (h : specInit P (insert i B) s) : s.fences i = true := by
  rcases h with ⟨_, _, _, _, _, hf⟩
  exact (hf i).mpr (Set.mem_insert i B)

/-- Adding a fence to `i` leaves the initial value of every `fence_j` (`j ≠ i`) unchanged. -/
theorem specInit_addFence_ne {i j : Loc} (hne : j ≠ i) {s : SpecState Var SortOf Loc}
    (h : specInit P (insert i B) s) : s.fences j = true ↔ j ∈ B := by
  rcases h with ⟨_, _, _, _, _, hf⟩
  rw [hf j, Set.mem_insert_iff]
  exact ⟨fun h' ↦ h'.resolve_left hne, Or.inr⟩

/-- An instruction `i ∈ P` executes in the speculating suffix `π^{split}` (`i ∈ π^k`,
`main.tex:956`) if some step `j ≥ split` with `j + 1 < π.length` executes at `inst i` or its
guarded assertion `check i`. -/
def InSpecSuffix (i : Loc) (π : List (SpecState Var SortOf Loc)) (split : ℕ) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < π.length),
    split ≤ j ∧ (π[j].pc = .inst i ∨ π[j].pc = .check i)

/-- Characterization of `InSpecSuffix`. -/
theorem inSpecSuffix_iff {i : Loc} {π : List (SpecState Var SortOf Loc)} {split : ℕ} :
    InSpecSuffix i π split ↔
      ∃ (j : ℕ) (hj : j + 1 < π.length),
        split ≤ j ∧ (π[j].pc = .inst i ∨ π[j].pc = .check i) :=
  Iff.rfl

/-- Helper: once a path in `specTS` reaches a state with `spec > 0`, `pc ∈ {inst i, check i}`,
and `fences i = true`, every subsequent state along the path equals that state. -/
private theorem fenced_path_stutters {π : List (SpecState Var SortOf Loc)}
    (hp : (specTS P vinst k B).IsPath π) {i : Loc} {j : ℕ} (hj : j < π.length)
    (hpc : π[j].pc = .inst i ∨ π[j].pc = .check i)
    (hf : π[j].fences i = true) (hpos : 0 < π[j].spec) :
    ∀ (r : ℕ) (hr : r < π.length), j ≤ r → π[r] = π[j] := by
  have hstep := (TransitionSystem.isPath_iff_index.mp hp).2
  intro r hr hle
  induction hle with
  | refl => rfl
  | @step m hjm ih =>
    have heq : π[m] = π[j] := ih (by omega)
    have htr := hstep m hr
    rw [heq] at htr
    exact specTS_fenced_stutters htr hpc hf hpos

/-- **Lemma 4 (`lemma:repair`, `main.tex:952-960`)**: let `π = σ_0, …, σ_N` be an execution of
`M̂` with `σ_N ⊨ Bad̂` and speculative split point `split`, and let `i ∈ π^{split}`. Then:
1. `i ∉ B` (equivalently `Init̂ ⊨ ¬fence_i`);
2. `π` is not an execution of `M̂_i`, and remains infeasible even after setting `fence_i := true`
   on every state of `π`;
3. for every execution `πhat` of `M̂_i`, neither `πhat ++ π^{split}` nor its `fence_i := true`
   re-valuation is an execution of `M̂_i`. -/
theorem lemma_repair {π : List (SpecState Var SortOf Loc)}
    (hex : (specTS P vinst k B).IsExecution π) (hbad : specBad (π.getLast hex.ne_nil))
    {split : ℕ} (hsplit : IsSpeculativeSplitPoint π split)
    {i : Loc} (hi : InSpecSuffix i π split) :
    i ∉ B ∧
    ¬ (specTS P vinst k (insert i B)).IsExecution π ∧
    (∀ f : Loc → Bool, f i = true →
      ¬ (specTS P vinst k (insert i B)).IsExecution (π.map (SpecState.withFences f))) ∧
    (∀ πhat, (specTS P vinst k (insert i B)).IsExecution πhat →
      ¬ (specTS P vinst k (insert i B)).IsExecution (πhat ++ specSuffix π split)) ∧
    (∀ πhat (f : Loc → Bool), f i = true →
      (specTS P vinst k (insert i B)).IsExecution πhat →
      ¬ (specTS P vinst k (insert i B)).IsExecution
        (πhat ++ (specSuffix π split).map (SpecState.withFences f))) := by
  rcases hsplit with ⟨hs_pos, hs_lt, hs0, hs1⟩
  rcases hi with ⟨j, hj_lt, hle_sj, hpc_j⟩
  have hpos_j : 0 < (π[j]'(by omega)).spec := by
    have hmono := specTS_spec_mono_index hex.isPath hle_sj (by omega)
    omega
  have hlast_bot : (π[π.length - 1]'(by omega)).pc = .bot := by
    rw [← List.getLast_eq_getElem hex.ne_nil]
    exact hbad
  have hi_not_mem : i ∉ B := by
    intro himem
    have hfj : (π[j]'(by omega)).fences i = true :=
      (specTS_fences_of_execution hex (by omega) i).mpr himem
    have hst := fenced_path_stutters hex.isPath (by omega) hpc_j hfj hpos_j
      (π.length - 1) (by omega) (by omega)
    have hbot' : (π[j]'(by omega)).pc = .bot := by rw [← hst]; exact hlast_bot
    rcases hpc_j with h | h <;> rw [h] at hbot' <;> cases hbot'
  have hnot_exec : ¬ (specTS P vinst k (insert i B)).IsExecution π := by
    intro hex'
    have hfj : (π[j]'(by omega)).fences i = true :=
      (specTS_fences_of_execution hex' (by omega) i).mpr (Set.mem_insert i B)
    have hfj_false : (π[j]'(by omega)).fences i ≠ true := fun h ↦
      hi_not_mem ((specTS_fences_of_execution hex (by omega) i).mp h)
    exact hfj_false hfj
  have hnot_map : ∀ f : Loc → Bool, f i = true →
      ¬ (specTS P vinst k (insert i B)).IsExecution (π.map (SpecState.withFences f)) := by
    intro f hfi hex'
    let π' := π.map (SpecState.withFences f)
    change (specTS P vinst k (insert i B)).IsExecution π' at hex'
    have hlen' : π'.length = π.length := List.length_map _
    have hpc' : (π'[j]'(by omega)).pc = .inst i ∨ (π'[j]'(by omega)).pc = .check i := by
      simpa only [π', List.getElem_map, SpecState.withFences_pc] using hpc_j
    have hf' : (π'[j]'(by omega)).fences i = true := by
      simpa only [π', List.getElem_map, SpecState.withFences_fences] using hfi
    have hpos' : 0 < (π'[j]'(by omega)).spec := by
      simpa only [π', List.getElem_map, SpecState.withFences_spec] using hpos_j
    have hst := fenced_path_stutters hex'.isPath (by omega) hpc' hf' hpos'
      (π'.length - 1) (by omega) (by omega)
    have hbot' : (π'[j]'(by omega)).pc = .bot := by
      rw [← hst]
      have hidx : π'.length - 1 = π.length - 1 := by omega
      simp only [π', List.getElem_map, SpecState.withFences_pc, hidx]
      exact hlast_bot
    rcases hpc' with h | h <;> rw [h] at hbot' <;> cases hbot'
  have hnot_cat_gen : ∀ (πhat : List (SpecState Var SortOf Loc)) (f : Loc → Bool),
      ¬ (specTS P vinst k (insert i B)).IsExecution
        (πhat ++ (specSuffix π split).map (SpecState.withFences f)) := by
    intro πhat f hex'
    let suf := (specSuffix π split).map (SpecState.withFences f)
    let full := πhat ++ suf
    have hsuf_len : suf.length = π.length - split := by
      simp [suf, specSuffix]
    have hj_full : πhat.length + (j - split) < full.length := by
      simp only [full, List.length_append]; omega
    have hlast_full : πhat.length + (π.length - 1 - split) < full.length := by
      simp only [full, List.length_append]; omega
    have hget_j : full[πhat.length + (j - split)]'hj_full =
        SpecState.withFences f (π[j]'(by omega)) := by
      simp only [full, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, suf, List.getElem_map, specSuffix, List.getElem_drop]
      congr 2
      omega
    have hget_last : full[πhat.length + (π.length - 1 - split)]'hlast_full =
        SpecState.withFences f (π[π.length - 1]'(by omega)) := by
      simp only [full, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, suf, List.getElem_map, specSuffix, List.getElem_drop]
      congr 2
      omega
    have hpc' : (full[πhat.length + (j - split)]'hj_full).pc = .inst i ∨
        (full[πhat.length + (j - split)]'hj_full).pc = .check i := by
      rw [hget_j]; exact hpc_j
    have hf' : (full[πhat.length + (j - split)]'hj_full).fences i = true :=
      (specTS_fences_of_execution hex' hj_full i).mpr (Set.mem_insert i B)
    have hpos' : 0 < (full[πhat.length + (j - split)]'hj_full).spec := by
      rw [hget_j]; exact hpos_j
    have hst := fenced_path_stutters hex'.isPath hj_full hpc' hf' hpos'
      (πhat.length + (π.length - 1 - split)) hlast_full (by omega)
    have hbot' : (full[πhat.length + (j - split)]'hj_full).pc = .bot := by
      rw [← hst, hget_last]
      exact hlast_bot
    rcases hpc' with h | h <;> rw [h] at hbot' <;> cases hbot'
  refine ⟨hi_not_mem, hnot_exec, hnot_map, ?_, ?_⟩
  · intro πhat _ hex'
    let full := πhat ++ specSuffix π split
    have hj_full : πhat.length + (j - split) < full.length := by
      simp only [full, specSuffix, List.length_append, List.length_drop]; omega
    have hfj : (full[πhat.length + (j - split)]'hj_full).fences i = true :=
      (specTS_fences_of_execution hex' hj_full i).mpr (Set.mem_insert i B)
    have hget_j : full[πhat.length + (j - split)]'hj_full = π[j]'(by omega) := by
      simp only [full, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, specSuffix, List.getElem_drop]
      congr 1
      omega
    rw [hget_j] at hfj
    exact hi_not_mem ((specTS_fences_of_execution hex (by omega) i).mp hfj)
  · intro πhat f _ _ hex'
    exact hnot_cat_gen πhat f hex'

/-- Progress property: every leaking execution of `M̂` (for a non-speculatively safe program `M`)
contains at least one instruction `i ∈ P` in its speculating suffix `π^{split}`. -/
theorem exists_inSpecSuffix_of_bad
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    {π : List (SpecState Var SortOf Loc)} (hex : (specTS P vinst k B).IsExecution π)
    (hbad : specBad (π.getLast hex.ne_nil))
    {split : ℕ} (hsplit : IsSpeculativeSplitPoint π split) :
    ∃ i : Loc, InSpecSuffix i π split := by
  have hpath := (TransitionSystem.isPath_iff_index.mp hex.isPath).2
  have hpos_len : 0 < π.length := List.length_pos_iff_ne_nil.mpr hex.ne_nil
  have hlast_bot : (π[π.length - 1]'(by omega)).pc = .bot := by
    rw [← List.getLast_eq_getElem hex.ne_nil]
    exact hbad
  classical
  have hex_bot : ∃ r : ℕ, ∃ hr : r < π.length, π[r].pc = .bot :=
    ⟨π.length - 1, by omega, hlast_bot⟩
  let r := Nat.find hex_bot
  rcases Nat.find_spec hex_bot with ⟨hr_lt, hr_bot⟩
  change r < π.length at hr_lt
  change π[r].pc = .bot at hr_bot
  have hr_pos_spec : 0 < π[r].spec := by
    by_contra h0
    have hsp0 : π[r].spec = 0 := by omega
    have hreachM := specTS_reachable_toProgramState_of_spec_zero (hex.mem_reachable hr_lt) hsp0
    have hbadM : Program.bad π[r].toProgramState := by
      simp [hr_bot]
    exact (TransitionSystem.isSafe_iff_forall_reachable.mp hsafeM) _ hreachM hbadM
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hsp0 : (π[0]'hpos_len).spec = 0 := (lemma_gspec hsafeM hex hbad).1
    have hsp_r : π[r].spec = 0 := by simpa only [hr0] using hsp0
    omega
  have hprev_ne_bot : (π[r - 1]'(by omega)).pc ≠ .bot := fun hbot ↦
    Nat.find_min hex_bot (by omega : r - 1 < r) ⟨by omega, hbot⟩
  have hprev_pos_spec : 0 < (π[r - 1]'(by omega)).spec := by
    by_contra h0
    have hsp0 : (π[r - 1]'(by omega)).spec = 0 := by omega
    have hstep := hpath (r - 1) (by omega)
    have hidx : r - 1 + 1 = r := by omega
    simp only [hidx] at hstep
    rcases hstep with ⟨μ, hμ⟩
    rcases hμ with ⟨_, _, heq⟩ | ⟨_, hbody⟩
    · exact hprev_ne_bot (heq.symm ▸ hr_bot)
    · cases hpc : (π[r - 1]'(by omega)).pc with
      | bot => exact hprev_ne_bot hpc
      | check m =>
        simp only [hpc] at hbody
        rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, heq⟩ | ⟨_, hpos, _, _⟩
        · omega
        · rw [heq] at hr_bot; cases hr_bot
        · omega
      | inst m =>
        simp only [hpc] at hbody
        rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, hst⟩
        · omega
        · cases hm : P.instr m with
          | condBranch cond t e =>
            rw [specInstStep_condBranch hm] at hst
            rcases hst.2.2 with ⟨hred, _⟩ | ⟨hred, _⟩ <;>
              exact SpecPC.ne_bot_of_isRedirect hred hr_bot
          | uncond upd nxt =>
            rw [specInstStep_uncond hm] at hst
            exact SpecPC.ne_bot_of_isRedirect hst.2.2.1 hr_bot
          | assume cond nxt =>
            rw [specInstStep_assume hm] at hst
            rcases hst.2.2.2 with ⟨_, hred⟩ | ⟨_, hred⟩ <;>
              exact SpecPC.ne_bot_of_isRedirect hred hr_bot
          | assert cond nxt =>
            rw [specInstStep_assert hm] at hst
            have hsp_r : π[r].spec = 0 := by
              have h := hst.2.2.1
              simp only [hsp0, lt_self_iff_false, ↓reduceIte] at h
              exact h
            omega
  have hsplit_le : split ≤ r - 1 := by
    by_contra hlt
    have hpre := nonSpecPrefix_spec_zero hex.isPath hsplit (t := r - 1) (by
      simp only [nonSpecPrefix, List.length_take]; omega)
    simp only [nonSpecPrefix, List.getElem_take] at hpre
    omega
  cases hpc : (π[r - 1]'(by omega)).pc with
  | bot => exact absurd hpc hprev_ne_bot
  | inst i => exact ⟨i, r - 1, by omega, hsplit_le, Or.inl hpc⟩
  | check i => exact ⟨i, r - 1, by omega, hsplit_le, Or.inr hpc⟩

/-- Fencing every instruction (`B = Set.univ`) eliminates all speculative leaks (`main.tex:991`). -/
theorem specTS_safe_of_all_fenced
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad) :
    (specTS P vinst k Set.univ).IsSafe specBad := by
  rw [TransitionSystem.isSafe_iff_no_counterexample]
  intro n hcex
  rcases TransitionSystem.hasCounterexample_iff.mp hcex with ⟨π, hex, _, hbad⟩
  obtain ⟨split, hsplit, _⟩ := exists_unique_speculativeSplitPoint hsafeM hex hbad
  obtain ⟨i, hi⟩ := exists_inSpecSuffix_of_bad hsafeM hex hbad hsplit
  exact (lemma_repair hex hbad hsplit hi).1 (Set.mem_univ i)

end SplitAndRepair

/-!
## Lemma 5 (`lemma:refinement`, Incrementality, `main.tex:994-999`)
-/

/-- Simulation relation for Lemma 5 (`lemma:refinement`): relates states of `M̂_i` (with fence
set `insert i B`) and `M̂` (with fence set `B`) that agree on `(vars, pc, spec)`. -/
@[expose]
def refinementRel {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (B : Set Loc) (i : Loc) (s₁ s₂ : SpecState Var SortOf Loc) : Prop :=
  s₁.vars = s₂.vars ∧ s₁.pc = s₂.pc ∧ s₁.spec = s₂.spec ∧
    (∀ l : Loc, s₁.fences l = true ↔ l ∈ insert i B) ∧
    (∀ l : Loc, s₂.fences l = true ↔ l ∈ B)

/-- Every initial state of `M̂_i` is related by `refinementRel B i` to an initial state of `M̂`. -/
theorem refinementRel_init {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (B : Set Loc) (i : Loc)
    {s₁ : SpecState Var SortOf Loc} (hinit : specInit P (insert i B) s₁) :
    ∃ s₂, specInit P B s₂ ∧ refinementRel B i s₁ s₂ := by
  classical
  rcases hinit with ⟨s₀, h0, hv, hpc, hsp, hf⟩
  refine ⟨⟨s₁.vars, s₁.pc, s₁.spec, fun l ↦ decide (l ∈ B)⟩, ?_, ?_⟩
  · exact ⟨s₀, h0, hv, hpc, hsp, fun l ↦ by simp⟩
  · exact ⟨rfl, rfl, rfl, hf, fun l ↦ by simp⟩

/-- Helper: `specInstStep` is invariant under changing the fence valuation consistently across
pre- and post-states. -/
private theorem specInstStep_congr_fences {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {j : Loc}
    {s₁ s₁' s₂ : SpecState Var SortOf Loc}
    (hstep : specInstStep P vinst j s₁ s₁')
    (hv : s₁.vars = s₂.vars) (hsp : s₁.spec = s₂.spec) :
    specInstStep P vinst j s₂ { s₁' with fences := s₂.fences } := by
  cases hj : P.instr j with
  | condBranch cond t e =>
    rw [specInstStep_condBranch hj] at hstep ⊢
    rw [← hv, ← hsp]
    exact ⟨hstep.1, rfl, hstep.2.2⟩
  | uncond upd nxt =>
    rw [specInstStep_uncond hj] at hstep ⊢
    rw [← hv, ← hsp]
    exact ⟨hstep.1, rfl, hstep.2.2.1, hstep.2.2.2⟩
  | assume cond nxt =>
    rw [specInstStep_assume hj] at hstep ⊢
    rw [← hv, ← hsp]
    exact ⟨hstep.1, rfl, hstep.2.2.1, hstep.2.2.2⟩
  | assert cond nxt =>
    rw [specInstStep_assert hj] at hstep ⊢
    rw [← hv, ← hsp]
    exact ⟨hstep.1, rfl, hstep.2.2.1, hstep.2.2.2⟩

/-- **Lemma 5 (Incrementality, `lemma:refinement`, `main.tex:994-999`)**: for any program `P`,
positive speculation bound `0 < k`, fence set `B`, and instruction `i`:
`M ≤_sim M̂_i` and `M̂_i ≤_sim M̂` (via `Cslib.LTS.IsSimulation` into `.saturate`). -/
theorem lemma_refinement {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) {k : WithTop ℕ} (hk : 0 < k)
    (B : Set Loc) (i : Loc) :
    Cslib.LTS.IsSimulation P.toTransitionSystem.lts
      (specLTS P vinst k).saturate (simRel (insert i B)) ∧
    Cslib.LTS.IsSimulation (specLTS P vinst k)
      (specLTS P vinst k).saturate (refinementRel B i) := by
  refine ⟨lemma_simulation P vinst hk (insert i B), ?_⟩
  intro s₁ s₂ hrel μ s₁' htr
  rcases hrel with ⟨hv, hpc, hsp, hf₁, hf₂⟩
  have hf_eq : ∀ l : Loc, l ≠ i → s₁.fences l = s₂.fences l := by
    intro l hne
    have hiff : s₁.fences l = true ↔ s₂.fences l = true := by
      rw [hf₁ l, hf₂ l, Set.mem_insert_iff]
      exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩
    cases h₁ : s₁.fences l <;> cases h₂ : s₂.fences l <;> simp_all
  rcases htr with ⟨hle, rfl, rfl⟩ | ⟨hlt, hbody⟩
  · refine ⟨s₂, ?_, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
    rw [Cslib.LTS.saturate_tr_sTr]
    exact Cslib.LTS.STr.single (Or.inl ⟨hsp ▸ hle, rfl, rfl⟩)
  · have hlt₂ : (s₂.spec : WithTop ℕ) < k := hsp ▸ hlt
    cases hpc₁ : s₁.pc with
    | bot =>
      simp only [hpc₁] at hbody
      rcases hbody with ⟨rfl, rfl⟩
      refine ⟨s₂, ?_, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
      rw [Cslib.LTS.saturate_tr_sTr]
      exact Cslib.LTS.STr.single (Or.inr ⟨hlt₂, by simp [← hpc, hpc₁]⟩)
    | check l =>
      simp only [hpc₁] at hbody
      have hpc₂ : s₂.pc = .check l := hpc.symm.trans hpc₁
      rcases hbody with ⟨hfl, hpos, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩ | ⟨hfl, hpos, rfl, rfl⟩
      · refine ⟨s₂, ?_, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
        rw [Cslib.LTS.saturate_tr_sTr]
        exact Cslib.LTS.STr.refl
      · refine ⟨{ s₂ with pc := .inst l }, ?_, ⟨hv, rfl, hsp, hf₁, hf₂⟩⟩
        rw [Cslib.LTS.saturate_tr_sTr]
        exact Cslib.LTS.STr.single (Or.inr ⟨hlt₂, by simp [hpc₂, ← hsp, h0]⟩)
      · have hne : l ≠ i := by
          intro heq
          subst heq
          have htrue : s₁.fences l = true := (hf₁ l).mpr (Set.mem_insert l B)
          rw [htrue] at hfl
          cases hfl
        have hfl₂ : s₂.fences l = false := (hf_eq l hne).symm.trans hfl
        refine ⟨{ s₂ with pc := .bot }, ?_, ⟨hv, rfl, hsp, hf₁, hf₂⟩⟩
        rw [Cslib.LTS.saturate_tr_sTr]
        exact Cslib.LTS.STr.single (Or.inr ⟨hlt₂, by simp [hpc₂, hfl₂, ← hsp, hpos]⟩)
    | inst l =>
      simp only [hpc₁] at hbody
      have hpc₂ : s₂.pc = .inst l := hpc.symm.trans hpc₁
      rcases hbody with ⟨hfl, hpos, rfl, rfl⟩ | ⟨hng, rfl, hst⟩
      · refine ⟨s₂, ?_, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
        rw [Cslib.LTS.saturate_tr_sTr]
        exact Cslib.LTS.STr.refl
      · have hng₂ : ¬ (s₂.fences l = true ∧ 0 < s₂.spec) := by
          rintro ⟨hfl₂, hpos₂⟩
          have hlB : l ∈ B := (hf₂ l).mp hfl₂
          have hfl₁ : s₁.fences l = true := (hf₁ l).mpr (Set.mem_insert_of_mem i hlB)
          exact hng ⟨hfl₁, hsp.symm ▸ hpos₂⟩
        have hst₂ := specInstStep_congr_fences hst hv hsp
        have hfeq₁ := (specInstStep_fences_and_spec hst).1
        refine ⟨{ s₁' with fences := s₂.fences }, ?_, ⟨rfl, rfl, rfl, ?_, hf₂⟩⟩
        · rw [Cslib.LTS.saturate_tr_sTr]
          refine Cslib.LTS.STr.single (Or.inr ⟨hlt₂, ?_⟩)
          simp only [hpc₂]
          exact Or.inr ⟨hng₂, trivial, hst₂⟩
        · intro m; rw [hfeq₁]; exact hf₁ m

/-- Step-bounded reachability inclusion (`main.tex:1004-1009`): every state reachable in at most
`j` steps in `M̂_i` corresponds under `refinementRel B i` to a state reachable in at most `j`
steps in `M̂`. -/
theorem lemma_refinement_reachability {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc} {i : Loc}
    {j : ℕ} {s₁ : SpecState Var SortOf Loc}
    (hr : (specTS P vinst k (insert i B)).ReachableIn j s₁) :
    ∃ s₂, (specTS P vinst k B).ReachableIn j s₂ ∧ refinementRel B i s₁ s₂ := by
  induction hr with
  | init hinit =>
    obtain ⟨s₂, hinit₂, hrel⟩ := refinementRel_init P B i hinit
    exact ⟨s₂, .init hinit₂, hrel⟩
  | mono _ ih =>
    obtain ⟨s₂, hr₂, hrel⟩ := ih
    exact ⟨s₂, .mono hr₂, hrel⟩
  | @step m s₁ s₁' _ htr ih =>
    obtain ⟨s₂, hr₂, hrel⟩ := ih
    rcases hrel with ⟨hv, hpc, hsp, hf₁, hf₂⟩
    have hf_eq : ∀ l : Loc, l ≠ i → s₁.fences l = s₂.fences l := by
      intro l hne
      have hiff : s₁.fences l = true ↔ s₂.fences l = true := by
        rw [hf₁ l, hf₂ l, Set.mem_insert_iff]
        exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩
      cases h₁ : s₁.fences l <;> cases h₂ : s₂.fences l <;> simp_all
    rcases htr with ⟨μ, hμ⟩
    rcases hμ with ⟨hle, rfl, rfl⟩ | ⟨hlt, hbody⟩
    · exact ⟨s₂, hr₂.mono, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
    · have hlt₂ : (s₂.spec : WithTop ℕ) < k := hsp ▸ hlt
      cases hpc₁ : s₁.pc with
      | bot =>
        simp only [hpc₁] at hbody
        rw [hbody.2]
        exact ⟨s₂, hr₂.mono, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
      | check l =>
        simp only [hpc₁] at hbody
        have hpc₂ : s₂.pc = .check l := hpc.symm.trans hpc₁
        rcases hbody with ⟨_, _, _, rfl⟩ | ⟨h0, _, rfl⟩ | ⟨hfl, hpos, _, rfl⟩
        · exact ⟨s₂, hr₂.mono, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
        · refine ⟨{ s₂ with pc := .inst l }, hr₂.step ⟨.tau, Or.inr ⟨hlt₂, ?_⟩⟩,
            ⟨hv, rfl, hsp, hf₁, hf₂⟩⟩
          simp [hpc₂, ← hsp, h0]
        · have hne : l ≠ i := by
            intro heq; subst heq
            have ht := (hf₁ l).mpr (Set.mem_insert l B)
            rw [ht] at hfl; cases hfl
          have hfl₂ : s₂.fences l = false := (hf_eq l hne).symm.trans hfl
          refine ⟨{ s₂ with pc := .bot }, hr₂.step ⟨.step, Or.inr ⟨hlt₂, ?_⟩⟩,
            ⟨hv, rfl, hsp, hf₁, hf₂⟩⟩
          simp [hpc₂, hfl₂, ← hsp, hpos]
      | inst l =>
        simp only [hpc₁] at hbody
        have hpc₂ : s₂.pc = .inst l := hpc.symm.trans hpc₁
        rcases hbody with ⟨_, _, _, rfl⟩ | ⟨hng, _, hst⟩
        · exact ⟨s₂, hr₂.mono, ⟨hv, hpc, hsp, hf₁, hf₂⟩⟩
        · have hng₂ : ¬ (s₂.fences l = true ∧ 0 < s₂.spec) := by
            rintro ⟨hfl₂, hpos₂⟩
            exact hng ⟨(hf₁ l).mpr (Set.mem_insert_of_mem i ((hf₂ l).mp hfl₂)), hsp.symm ▸ hpos₂⟩
          have hst₂ := specInstStep_congr_fences hst hv hsp
          have hfeq₁ := (specInstStep_fences_and_spec hst).1
          refine ⟨{ s₁' with fences := s₂.fences },
            hr₂.step ⟨.step, Or.inr ⟨hlt₂, ?_⟩⟩,
            ⟨rfl, rfl, rfl, fun q ↦ by rw [hfeq₁]; exact hf₁ q, hf₂⟩⟩
          simp only [hpc₂]
          exact Or.inr ⟨hng₂, trivial, hst₂⟩

/-!
## Fence-Independent `(X, spec)` Projection and Incremental PDR Frame Reuse
-/

/-- Projected speculative state over `X ∪ {spec}` (without the constant fence valuation `ℱ`).
Maintaining SPACER frames over `CoreSpecState` ensures `Init → F_0` and all relative
inductiveness invariants remain intact across `AddFence` steps (`main.tex:868-869, 1004-1009`). -/
@[ext]
structure CoreSpecState (Var : Type u) (SortOf : Var → Type v) (Loc : Type w) :
    Type (max u v w) where
  /-- Valuation of program variables `X \ {pc}`. -/
  vars : Valuation Var SortOf
  /-- Extended program counter `pc`. -/
  pc : SpecPC Loc
  /-- Speculation counter `spec ∈ ℕ_0`. -/
  spec : ℕ

/-- Project a full `SpecState` onto `CoreSpecState`. -/
@[expose]
def SpecState.toCore {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (s : SpecState Var SortOf Loc) : CoreSpecState Var SortOf Loc :=
  ⟨s.vars, s.pc, s.spec⟩

/-- Lift a `CoreSpecState` to a `SpecState` with fence valuation `f`. -/
@[expose]
def CoreSpecState.toSpec {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (c : CoreSpecState Var SortOf Loc) : SpecState Var SortOf Loc :=
  ⟨c.vars, c.pc, c.spec, f⟩

/-- Variable valuation of `c.toSpec f`. -/
@[simp]
theorem CoreSpecState.toSpec_vars {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (c : CoreSpecState Var SortOf Loc) : (c.toSpec f).vars = c.vars := rfl

/-- Program counter of `c.toSpec f`. -/
@[simp]
theorem CoreSpecState.toSpec_pc {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (c : CoreSpecState Var SortOf Loc) : (c.toSpec f).pc = c.pc := rfl

/-- Speculation counter of `c.toSpec f`. -/
@[simp]
theorem CoreSpecState.toSpec_spec {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (c : CoreSpecState Var SortOf Loc) : (c.toSpec f).spec = c.spec := rfl

/-- Fence valuation of `c.toSpec f`. -/
@[simp]
theorem CoreSpecState.toSpec_fences {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (c : CoreSpecState Var SortOf Loc) : (c.toSpec f).fences = f := rfl

/-- Initial-state predicate of the projected speculative system (`Init(X) ∧ spec = 0`). -/
@[expose]
def coreSpecInit {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (c : CoreSpecState Var SortOf Loc) : Prop :=
  ∃ s₀ : ProgramState Var SortOf Loc, s₀ ∈ P.init ∧ c.vars = s₀.vars ∧ c.pc = s₀.pc.toSpecPC ∧
    c.spec = 0

/-- Bad-state predicate on `CoreSpecState` (`pc = ⊥`). -/
@[expose]
def coreSpecBad {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (c : CoreSpecState Var SortOf Loc) : Prop :=
  c.pc = .bot

/-- A projected speculative state is bad iff its program counter is `⊥`. -/
@[simp]
theorem coreSpecBad_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {c : CoreSpecState Var SortOf Loc} : coreSpecBad c ↔ c.pc = .bot :=
  Iff.rfl

/-- Projected speculative transition system parameterized by fence set `B ⊆ P`. -/
@[expose]
def coreSpecTS {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) (B : Set Loc) :
    TransitionSystem (CoreSpecState Var SortOf Loc) where
  init := { c | coreSpecInit P c }
  lts :=
    { Tr := fun c μ c' ↦ ∃ f : Loc → Bool, (∀ l, f l = true ↔ l ∈ B) ∧
        (specLTS P vinst k).Tr (c.toSpec f) μ (c'.toSpec f) }

/-- Monotonicity of `coreSpecTS` transitions under enlarging the fence set `B₁ ⊆ B₂`: every
transition under `B₂` is either stuttering (`c' = c`) or already a transition under `B₁`. -/
theorem coreSpecTS_tr_mono_or_stutter {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B₁ B₂ : Set Loc}
    (hsub : B₁ ⊆ B₂) {c c' : CoreSpecState Var SortOf Loc}
    (htr : (coreSpecTS P vinst k B₂).tr c c') :
    c' = c ∨ (coreSpecTS P vinst k B₁).tr c c' := by
  classical
  let f₁ : Loc → Bool := fun l ↦ decide (l ∈ B₁)
  have hf₁ : ∀ l, f₁ l = true ↔ l ∈ B₁ := fun l ↦ by simp [f₁]
  rcases htr with ⟨μ, f₂, hf₂, hμ⟩
  rcases hμ with ⟨_, _, heq⟩ | ⟨hlt, hbody⟩
  · exact Or.inl (congrArg SpecState.toCore heq)
  · cases hpc : c.pc with
    | bot =>
      simp only [CoreSpecState.toSpec, hpc] at hbody
      have hcore : c' = { c with pc := .bot } := congrArg SpecState.toCore hbody.2
      left; rw [hcore]; cases c; simp_all
    | check l =>
      simp only [CoreSpecState.toSpec, hpc] at hbody
      rcases hbody with ⟨_, _, _, heq⟩ | ⟨h0, _, heq⟩ | ⟨hfl₂, hpos, _, heq⟩
      · have hcore : c' = { c with pc := .check l } := congrArg SpecState.toCore heq
        left; rw [hcore]; cases c; simp_all
      · right
        refine ⟨.tau, f₁, hf₁, Or.inr ⟨hlt, ?_⟩⟩
        simp only [CoreSpecState.toSpec, hpc]
        have hcore : c' = { c with pc := .inst l } := congrArg SpecState.toCore heq
        refine Or.inr (Or.inl ⟨h0, trivial, ?_⟩)
        rw [hcore]
      · have hfl₁ : f₁ l = false := by
          cases h : f₁ l with
          | false => rfl
          | true =>
            have hl₂ : f₂ l = true := (hf₂ l).mpr (hsub ((hf₁ l).mp h))
            rw [hl₂] at hfl₂; cases hfl₂
        right
        refine ⟨.step, f₁, hf₁, Or.inr ⟨hlt, ?_⟩⟩
        simp only [CoreSpecState.toSpec, hpc]
        have hcore : c' = { c with pc := .bot } := congrArg SpecState.toCore heq
        refine Or.inr (Or.inr ⟨hfl₁, hpos, trivial, ?_⟩)
        rw [hcore]
    | inst l =>
      simp only [CoreSpecState.toSpec, hpc] at hbody
      rcases hbody with ⟨_, _, _, heq⟩ | ⟨hng₂, _, hst⟩
      · have hcore : c' = { c with pc := .inst l } := congrArg SpecState.toCore heq
        left; rw [hcore]; cases c; simp_all
      · have hng₁ : ¬ (f₁ l = true ∧ 0 < c.spec) := by
          rintro ⟨hfl₁, hpos⟩
          exact hng₂ ⟨(hf₂ l).mpr (hsub ((hf₁ l).mp hfl₁)), hpos⟩
        right
        refine ⟨.step, f₁, hf₁, Or.inr ⟨hlt, ?_⟩⟩
        simp only [CoreSpecState.toSpec, hpc]
        exact Or.inr ⟨hng₁, trivial, specInstStep_congr_fences hst rfl rfl⟩

/-- Incremental PDR frame preservation (`main.tex:868-869, 1004-1009`): enlarging the fence set
`B₁ ⊆ B₂` preserves all SPACER frames `F_0, F_1, ...`, the current level `N`, and the inductive
invariant `F_∞` verbatim when resetting `𝒬 ← ∅` and `Reach ← Init`. -/
theorem spacerInvariant_addFence {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B₁ B₂ : Set Loc}
    (hsub : B₁ ⊆ B₂) {sp : SpacerState (CoreSpecState Var SortOf Loc)}
    (hinv : SpacerInvariant (coreSpecTS P vinst k B₁) coreSpecBad sp) :
    SpacerInvariant (coreSpecTS P vinst k B₂) coreSpecBad
      { sp with queue := ∅, reach := { c | coreSpecInit P c } } where
  init_le_frame0 := hinv.init_le_frame0
  frame0_le_init := hinv.frame0_le_init
  tail_stab := hinv.tail_stab
  frame_mono := hinv.frame_mono
  frame_tr j c c' hc htr := by
    rcases coreSpecTS_tr_mono_or_stutter hsub htr with heq | htr₁
    · rw [heq]; exact hinv.frame_mono j c hc
    · exact hinv.frame_tr j c c' hc htr₁
  frame_safe := hinv.frame_safe
  inv_init := hinv.inv_init
  inv_tr c c' hc htr := by
    rcases coreSpecTS_tr_mono_or_stutter hsub htr with heq | htr₁
    · rw [heq]; exact hc
    · exact hinv.inv_tr c c' hc htr₁
  init_le_reach _ h := h
  reach_le_reachable _ h := .of_init h
  queue_sound _ _ hq := absurd hq (Set.notMem_empty _)

/-- Lifting a safe inductive invariant from `coreSpecTS` to the full `specTS`. -/
theorem liftSafeInductiveInvariant {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    {inv : CoreSpecState Var SortOf Loc → Prop}
    (hinv : (coreSpecTS P vinst k B).IsSafeInductiveInvariant coreSpecBad inv) :
    (specTS P vinst k B).IsSafeInductiveInvariant specBad
      (fun s ↦ (∀ l, s.fences l = true ↔ l ∈ B) ∧ inv s.toCore) where
  init_imp s hs := by
    change specInit P B s at hs
    rcases hs with ⟨s₀, h0, hv, hpc, hsp, hf⟩
    exact ⟨hf, hinv.init_imp s.toCore ⟨s₀, h0, hv, hpc, hsp⟩⟩
  tr_imp s s' h htr := by
    rcases h with ⟨hf, hs⟩
    rcases htr with ⟨μ, hμ⟩
    have hfeq : s'.fences = s.fences := specLTS_fences_eq hμ
    have htr' : (coreSpecTS P vinst k B).tr s.toCore s'.toCore :=
      ⟨μ, s.fences, hf, by
        have h1 : s.toCore.toSpec s.fences = s := by cases s; rfl
        have h2 : s'.toCore.toSpec s.fences = s' := by
          cases s'; simp [SpecState.toCore, CoreSpecState.toSpec, ← hfeq]
        rw [h1, h2]
        exact hμ⟩
    exact ⟨fun l ↦ by rw [hfeq]; exact hf l, hinv.tr_imp s.toCore s'.toCore hs htr'⟩
  safe_imp s h := hinv.safe_imp s.toCore h.2

/-- Exact equivalence of `IsUnsafe` between `coreSpecTS` and `specTS`. -/
theorem coreSpecTS_isUnsafe_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc} :
    (coreSpecTS P vinst k B).IsUnsafe coreSpecBad ↔ (specTS P vinst k B).IsUnsafe specBad := by
  classical
  let fB : Loc → Bool := fun l ↦ decide (l ∈ B)
  have hfB : ∀ l, fB l = true ↔ l ∈ B := fun l ↦ by simp [fB]
  rw [TransitionSystem.isUnsafe_iff_exists_counterexample,
    TransitionSystem.isUnsafe_iff_exists_counterexample]
  constructor
  · rintro ⟨n, hcex⟩
    rcases TransitionSystem.hasCounterexample_iff.mp hcex with ⟨π, hex, hlen, hbad⟩
    let π' := π.map (CoreSpecState.toSpec fB)
    have hne' : π' ≠ [] := by simp [π', hex.ne_nil]
    have hpath' : (specTS P vinst k B).IsPath π' := by
      rw [TransitionSystem.isPath_iff_index]
      refine ⟨by simp [π', List.length_pos_iff_ne_nil.mpr hex.ne_nil], fun t ht ↦ ?_⟩
      simp only [π', List.length_map] at ht
      have hstep := (TransitionSystem.isPath_iff_index.mp hex.isPath).2 t ht
      rcases hstep with ⟨μ, f, hf, hμ⟩
      have hfeq : f = fB := by
        funext l
        have hiff : f l = true ↔ fB l = true := (hf l).trans (hfB l).symm
        cases h₁ : f l <;> cases h₂ : fB l <;> simp_all
      subst hfeq
      simpa only [π', List.getElem_map] using ⟨μ, hμ⟩
    have hinit' : π'.head hne' ∈ (specTS P vinst k B).init := by
      have hi := hex.head_init
      change coreSpecInit P _ at hi
      rcases hi with ⟨s₀, h0, hv, hpc, hsp⟩
      have hhd : π'.head hne' = (π.head hex.ne_nil).toSpec fB := List.head_map _
      rw [hhd]
      exact ⟨s₀, h0, hv, hpc, hsp, hfB⟩
    refine ⟨n, TransitionSystem.hasCounterexample_iff.mpr
      ⟨π', TransitionSystem.IsExecution.mk hne' hinit' hpath', by simp [π', hlen], ?_⟩⟩
    have hlst : π'.getLast hne' = (π.getLast hex.ne_nil).toSpec fB := List.getLast_map _
    rw [hlst]
    exact hbad
  · rintro ⟨n, hcex⟩
    rcases TransitionSystem.hasCounterexample_iff.mp hcex with ⟨π, hex, hlen, hbad⟩
    let π' := π.map SpecState.toCore
    have hne' : π' ≠ [] := by simp [π', hex.ne_nil]
    have hpath' : (coreSpecTS P vinst k B).IsPath π' := by
      rw [TransitionSystem.isPath_iff_index]
      refine ⟨by simp [π', List.length_pos_iff_ne_nil.mpr hex.ne_nil], fun t ht ↦ ?_⟩
      simp only [π', List.length_map] at ht
      have hstep := (TransitionSystem.isPath_iff_index.mp hex.isPath).2 t ht
      rcases hstep with ⟨μ, hμ⟩
      have hfeq := specLTS_fences_eq hμ
      have hft := specTS_fences_of_execution hex (t := t) (by omega)
      refine ⟨μ, π[t].fences, hft, ?_⟩
      have h1 : (π'[t]'(by simp [π']; omega)).toSpec π[t].fences = π[t] := by
        simp [π', SpecState.toCore, CoreSpecState.toSpec]
      have h2 : (π'[t + 1]'(by simp [π']; omega)).toSpec π[t].fences = π[t + 1] := by
        simp [π', SpecState.toCore, CoreSpecState.toSpec, ← hfeq]
      rw [h1, h2]
      exact hμ
    have hinit' : π'.head hne' ∈ (coreSpecTS P vinst k B).init := by
      have hi := hex.head_init
      change specInit P B _ at hi
      rcases hi with ⟨s₀, h0, hv, hpc, hsp, _⟩
      have hhd : π'.head hne' = (π.head hex.ne_nil).toCore := List.head_map _
      rw [hhd]
      exact ⟨s₀, h0, hv, hpc, hsp⟩
    refine ⟨n, TransitionSystem.hasCounterexample_iff.mpr
      ⟨π', TransitionSystem.IsExecution.mk hne' hinit' hpath', by simp [π', hlen], ?_⟩⟩
    have hlst : π'.getLast hne' = (π.getLast hex.ne_nil).toCore := List.getLast_map _
    rw [hlst]
    exact hbad

/-- Exact equivalence of `IsSafe` between `coreSpecTS` and `specTS`. -/
theorem coreSpecTS_isSafe_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc} :
    (coreSpecTS P vinst k B).IsSafe coreSpecBad ↔ (specTS P vinst k B).IsSafe specBad := by
  have h := not_congr (coreSpecTS_isUnsafe_iff (P := P) (vinst := vinst) (k := k) (B := B))
  rwa [TransitionSystem.isUnsafe_iff_not_isSafe, TransitionSystem.isUnsafe_iff_not_isSafe,
    not_not, not_not] at h

end Papers.arxiv_2305_10092
