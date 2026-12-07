module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hardin, "Hardware/Software Co-Assurance
   using the Rust Programming Language and ACL2", arXiv:2205.11709 (v1),
   https://arxiv.org/abs/2205.11709 (EPTCS 359, 2022, pp. 202-216, doi:10.4204/EPTCS.359.16).
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Papers.arxiv_2205_11709.ChainLemmas
public import Papers.arxiv_2205_11709.Defs

/-!
# Functional Correctness of `aset_del` and `aset_element_prev_from`

Formalizes the specification of `aset_element_prev_from` and the full functional correctness and
invariant-preservation theorems for `aset_del` from Sections 5.1 and 5.3 of David Hardin,
*Hardware/Software Co-Assurance using the Rust Programming Language and ACL2*
(`arXiv:2205.11709v1`, EPTCS 359, 2022).

## Main declarations

- `Arrayset.elementPrevFrom_eq_n_of_not_mem_tail`: if `val` does not occur in the tail of the used
  list, then `elementPrevFrom` returns the sentinel `n`.
- `Arrayset.elementPrevFrom_spec_of_mem_tail`: if `val ∈ a.toFinset` is not at the head of the
  used list, then `elementPrevFrom` returns a valid index `prevIdx < n` whose successor holds
  `val`.
- `Arrayset.del_eq_self_of_not_mem`: deleting an element not in the set leaves `a` unchanged.
- `Arrayset.del_isElementNat_eq_zero`, `Arrayset.del_isElement_eq_false`,
  `Arrayset.del_isElement_eq_true_iff`: under `GoodState val a`, `(a.del val).isElementNat val = 0`,
  `(a.del val).isElement val = false`, and `(a.del val).isElement x = true ↔ x ≠ val ∧
  a.isElement x = true` (functional correctness of `aset_del`, Section 5.3, lines 841–844).
- `Arrayset.del_toFinset`: under `GoodState val a`, `(a.del val).toFinset = a.toFinset.erase val`.
- `Arrayset.del_isWellFormed_and_len_sum`, `Arrayset.del_goodStateAll`,
  `Arrayset.del_goodState_self`, `Arrayset.del_goodState`: `aset_del` preserves `IsWellFormed`,
  `FreeHeadUsedHeadRel`, `NoDupsAll`, `NoDups`, `GoodState`, and `len + lenFree = n`.
- `Arrayset.del_len_and_lenFree_of_mem`: deleting an existing element decreases `len` by `1` and
  increases `lenFree` by `1` (matching Figures `\ref{arrayset-pic}`–`\ref{arrayset-del-pic}`,
  lines 644–648).

## Source correspondence

- `hardin-rar.tex`:
  - Section 5.1 (, lines 644–655, 696–749, Figure `\ref{aset-del}`):
    `elementPrevFrom_eq_n_of_not_mem_tail`, `elementPrevFrom_spec_of_mem_tail`,
    `del_eq_self_of_not_mem`, `del_toFinset`, `del_isElement_eq_true_iff`,
    `del_goodState_self`, `del_len_and_lenFree_of_mem`.
  - Section 5.3 (, lines 841–844): `del_isElementNat_eq_zero`,
    `del_isElement_eq_false`, `del_isWellFormed_and_len_sum`, `del_goodStateAll`, `del_goodState`.

## Formalization notes

None. See `Papers/arxiv_2205_11709/README.md`.
-/

public section

namespace Papers.arxiv_2205_11709

namespace Arrayset

variable {n : ℕ}

/-! ### Analysis of `elementPrevFromAux` and Splice-Out on Acyclic Chains -/

/-- If `val` does not occur among the values of the tail of `chain anext (fuel + 1) idx`, then
`elementPrevFromAux` returns `n`. -/
private lemma elementPrevFromAux_eq_n_of_not_mem {anext : Fin n → ℕ} {avals : Fin n → ℤ}
    {val : ℤ} :
    ∀ (fuel idx : ℕ),
      (∀ i ∈ (chain anext (fuel + 1) idx).tail, avals i ≠ val) →
      elementPrevFromAux anext avals val fuel idx = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx _
    rfl
  | succ f ih =>
    intro idx hnot
    by_cases hlt : idx < n
    · by_cases hnxt : anext ⟨idx, hlt⟩ < n
      · have htail : (chain anext (f + 1 + 1) idx).tail =
            ⟨anext ⟨idx, hlt⟩, hnxt⟩ :: chain anext f (anext ⟨anext ⟨idx, hlt⟩, hnxt⟩) := by
          rw [chain_succ_of_lt _ _ _ hlt, List.tail_cons, chain_succ_of_lt _ _ _ hnxt]
        have hhead_ne : avals ⟨anext ⟨idx, hlt⟩, hnxt⟩ ≠ val := by
          apply hnot
          rw [htail]
          exact List.mem_cons_self
        rw [elementPrevFromAux_succ_of_ne anext avals val f idx hlt hnxt hhead_ne]
        apply ih
        intro j hj
        apply hnot
        rw [htail]
        have hchain_nxt : chain anext (f + 1) (anext ⟨idx, hlt⟩) =
            ⟨anext ⟨idx, hlt⟩, hnxt⟩ :: chain anext f (anext ⟨anext ⟨idx, hlt⟩, hnxt⟩) :=
          chain_succ_of_lt _ _ _ hnxt
        rw [hchain_nxt, List.tail_cons] at hj
        exact List.mem_cons_of_mem _ hj
      · exact elementPrevFromAux_succ_of_next_ge anext avals val f idx hlt (not_lt.mp hnxt)
    · exact elementPrevFromAux_succ_of_ge anext avals val f idx (not_lt.mp hlt)

/-- Structural characterization of `elementPrevFromAux`: if `chain anext (fuel + 1) idx` is
duplicate-free, starts with `idx < n`, and contains some node in its tail with value `val`, then
`elementPrevFromAux` returns a valid index `prev < n` whose successor `curr = anext prev < n` has
`avals curr = val`, and splitting `chain anext (fuel + 1) idx` at `prev` yields
`pre ++ prev :: curr :: suf` with `val` absent from `(pre ++ [prev]).map avals` (except possibly
at the very head `idx`). -/
private lemma elementPrevFromAux_found {anext : Fin n → ℕ} {avals : Fin n → ℤ} {val : ℤ} :
    ∀ (fuel idx : ℕ), idx < n →
      (chain anext (fuel + 1) idx).Nodup →
      chainTerminates anext (fuel + 1) idx →
      (∃ j ∈ (chain anext (fuel + 1) idx).tail, avals j = val) →
      ∃ (prev curr : Fin n) (pre suf : List (Fin n)),
        elementPrevFromAux anext avals val fuel idx = prev.val ∧
        anext prev = curr.val ∧
        avals curr = val ∧
        chain anext (fuel + 1) idx = pre ++ prev :: curr :: suf ∧
        chain anext fuel (anext curr) = suf ∧
        chainTerminates anext fuel (anext curr) ∧
        (∀ k ∈ pre ++ [prev], k ≠ curr) ∧
        (∀ k ∈ suf, k ≠ prev ∧ k ≠ curr) ∧
        (∀ k ∈ suf, k ∉ pre) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hlt _ _ hex
    rw [chain_succ_of_lt _ _ _ hlt, chain_zero, List.tail_cons] at hex
    rcases hex with ⟨_, hmem, _⟩
    simp at hmem
  | succ f ih =>
    intro idx hlt hnd hterm hex
    have hchain0 : chain anext (f + 1 + 1) idx =
        ⟨idx, hlt⟩ :: chain anext (f + 1) (anext ⟨idx, hlt⟩) :=
      chain_succ_of_lt _ _ _ hlt
    rw [hchain0, List.tail_cons] at hex
    -- Since `chain anext (f + 1) (anext ⟨idx, hlt⟩)` is nonempty, `anext ⟨idx, hlt⟩ < n`
    have hnxt : anext ⟨idx, hlt⟩ < n := by
      by_contra hge
      have hnil := chain_of_ge anext (f + 1) (anext ⟨idx, hlt⟩) (not_lt.mp hge)
      rcases hex with ⟨j, hj, _⟩
      rw [hnil] at hj
      simp at hj
    set p0 : Fin n := ⟨idx, hlt⟩
    set c0 : Fin n := ⟨anext p0, hnxt⟩
    have hchain1 : chain anext (f + 1) (anext p0) = c0 :: chain anext f (anext c0) :=
      chain_succ_of_lt _ _ _ hnxt
    have hterm1 : chainTerminates anext (f + 1) (anext p0) := by
      rwa [chainTerminates_succ_of_lt _ _ _ hlt] at hterm
    have hterm2 : chainTerminates anext f (anext c0) := by
      rwa [chainTerminates_succ_of_lt _ _ _ hnxt] at hterm1
    by_cases heq : avals c0 = val
    · -- Found immediately at `p0`, with successor `c0`
      refine ⟨p0, c0, [], chain anext f (anext c0), ?_, rfl, heq, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact elementPrevFromAux_succ_of_eq anext avals val f idx hlt hnxt heq
      · simp [hchain0, hchain1, p0, c0]
      · exact chain_eq_of_chainTerminates hterm2 (Nat.le_succ f)
      · exact chainTerminates_mono hterm2 (Nat.le_succ f)
      · intro k hk
        simp only [List.nil_append, List.mem_singleton] at hk
        subst hk
        rw [hchain0, hchain1, List.nodup_cons] at hnd
        intro hpc
        exact hnd.1 (hpc ▸ List.mem_cons_self)
      · intro k hk
        rw [hchain0, hchain1, List.nodup_cons, List.nodup_cons] at hnd
        constructor
        · intro hkp
          exact hnd.1 (List.mem_cons_of_mem _ (hkp ▸ hk))
        · intro hkc
          exact hnd.2.1 (hkc ▸ hk)
      · intro k _; simp
    · -- Recurse from `c0`
      have hex' : ∃ j ∈ (chain anext (f + 1) (anext p0)).tail, avals j = val := by
        rcases hex with ⟨j, hj, hval⟩
        rw [hchain1, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact (heq hval).elim
        · exact ⟨j, by rwa [hchain1, List.tail_cons], hval⟩
      have hnd1 : (chain anext (f + 1) (anext p0)).Nodup := by
        rw [hchain0, List.nodup_cons] at hnd
        exact hnd.2
      obtain ⟨prev, curr, pre, suf, hrec, hnext, hval, hsplit, hsuf, hsterm,
              hpre_ne, hsuf_ne, hsuf_disj⟩ :=
        ih (anext p0) hnxt hnd1 hterm1 hex'
      have hp0_not_in : p0 ∉ pre ++ prev :: curr :: suf := by
        rw [← hsplit]
        rw [hchain0, List.nodup_cons] at hnd
        exact hnd.1
      refine ⟨prev, curr, p0 :: pre, suf, ?_, hnext, hval, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [elementPrevFromAux_succ_of_ne anext avals val f idx hlt hnxt heq]
        exact hrec
      · rw [hchain0, hsplit]; rfl
      · rw [chain_eq_of_chainTerminates hsterm (Nat.le_succ f), hsuf]
      · exact chainTerminates_mono hsterm (Nat.le_succ f)
      · intro k hk
        simp only [List.cons_append, List.mem_cons] at hk
        rcases hk with rfl | hk
        · intro hpc
          apply hp0_not_in
          rw [hpc]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hpre_ne k hk
      · exact hsuf_ne
      · intro k hk hmem_pre
        rw [List.mem_cons] at hmem_pre
        rcases hmem_pre with rfl | hmem_pre
        · apply hp0_not_in
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
        · exact hsuf_disj k hk hmem_pre

/-- Splicing out `curr` after `prev` in a chain: if `chain anext fuel idx = pre ++ prev :: curr ::
suf` with `anext prev = curr.val`, and we update `anext` at `prev` to `anext curr` and at `curr`
to some arbitrary `v` (where neither `prev` nor `curr` appears in `pre` or `suf`, and `prev ≠
curr`), then the updated chain starting from `idx` is `pre ++ prev :: suf` and terminates within
`fuel` steps. -/
private lemma chain_splice_update {anext : Fin n → ℕ} {prev curr : Fin n} {v : ℕ}
    (hne_pc : prev ≠ curr) :
    ∀ (fuel idx : ℕ) (pre suf : List (Fin n)),
      chain anext fuel idx = pre ++ prev :: curr :: suf →
      chainTerminates anext fuel idx →
      anext prev = curr.val →
      (pre ++ prev :: curr :: suf).Nodup →
      let anext' := Function.update (Function.update anext prev (anext curr)) curr v
      chain anext' fuel idx = pre ++ prev :: suf ∧
      chainTerminates anext' fuel idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx pre suf hchain _ _ _
    simp at hchain
  | succ f ih =>
    intro idx pre suf hchain hterm hnext hnd anext'
    by_cases hlt : idx < n
    · rw [chain_succ_of_lt _ _ _ hlt] at hchain
      rw [chainTerminates_succ_of_lt _ _ _ hlt] at hterm
      cases pre with
      | nil =>
        -- Here `⟨idx, hlt⟩ = prev`
        simp only [List.nil_append, List.cons.injEq] at hchain
        rcases hchain with ⟨hidx_prev, htail⟩
        -- Since `curr :: suf = chain anext f (anext ⟨idx, hlt⟩)`, `f` must be `f' + 1`
        cases f with
        | zero => simp at htail
        | succ f' =>
          have hprev_eq : (⟨idx, hlt⟩ : Fin n) = prev := hidx_prev
          have hcurr_lt : anext ⟨idx, hlt⟩ < n := by
            rw [hprev_eq, hnext]; exact curr.isLt
          rw [chain_succ_of_lt _ _ _ hcurr_lt] at htail
          rw [chainTerminates_succ_of_lt _ _ _ hcurr_lt] at hterm
          simp only [List.cons.injEq] at htail
          have hcurr_eq : (⟨anext ⟨idx, hlt⟩, hcurr_lt⟩ : Fin n) = curr := htail.1
          have hsuf_eq : chain anext f' (anext curr) = suf := by
            simpa [hcurr_eq] using htail.2
          have hterm_suf : chainTerminates anext f' (anext curr) := by
            simpa [hcurr_eq] using hterm
          -- `prev` and `curr` are not in `suf`
          simp only [List.nil_append, List.nodup_cons] at hnd
          have hprev_not_suf : prev ∉ suf := fun hm => hnd.1 (List.mem_cons_of_mem _ hm)
          have hcurr_not_suf : curr ∉ suf := hnd.2.1
          -- `anext' prev = anext curr`
          have hanext'_prev : anext' ⟨idx, hlt⟩ = anext curr := by
            rw [hprev_eq]
            simp only [anext', Function.update_of_ne hne_pc, Function.update_self]
          -- On `suf`, neither `prev` nor `curr` is visited, so `anext'` agrees with `anext`
          have hchain_suf_eq : chain anext (f' + 1) (anext curr) = suf := by
            rw [chain_eq_of_chainTerminates hterm_suf (Nat.le_succ f'), hsuf_eq]
          have hprev_not_c : prev ∉ chain anext (f' + 1) (anext curr) := by
            rwa [hchain_suf_eq]
          have hcurr_not_c : curr ∉ chain (Function.update anext prev (anext curr))
              (f' + 1) (anext curr) := by
            rw [chain_update_of_not_mem hprev_not_c, hchain_suf_eq]
            exact hcurr_not_suf
          have hsuf_updated : chain anext' (f' + 1) (anext curr) = suf := by
            rw [show anext' = Function.update (Function.update anext prev (anext curr)) curr v
              from rfl]
            rw [chain_update_of_not_mem hcurr_not_c, chain_update_of_not_mem hprev_not_c,
                hchain_suf_eq]
          have hterm_updated : chainTerminates anext' (f' + 1) (anext curr) := by
            rw [show anext' = Function.update (Function.update anext prev (anext curr)) curr v
              from rfl]
            rw [chainTerminates_update_of_not_mem hcurr_not_c,
                chainTerminates_update_of_not_mem hprev_not_c]
            exact chainTerminates_mono hterm_suf (Nat.le_succ f')
          constructor
          · rw [chain_succ_of_lt _ _ _ hlt, hanext'_prev, hsuf_updated, hprev_eq]
            rfl
          · rw [chainTerminates_succ_of_lt _ _ _ hlt, hanext'_prev]
            exact hterm_updated
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hchain
        rcases hchain with ⟨hhd, htail⟩
        simp only [List.cons_append, List.nodup_cons] at hnd
        have hhd_ne_prev : hd ≠ prev := by
          intro h; apply hnd.1; rw [h]; exact List.mem_append_right _ List.mem_cons_self
        have hhd_ne_curr : hd ≠ curr := by
          intro h; apply hnd.1; rw [h]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hanext'_hd : anext' ⟨idx, hlt⟩ = anext ⟨idx, hlt⟩ := by
          rw [hhd]
          simp only [anext', Function.update_of_ne hhd_ne_curr, Function.update_of_ne hhd_ne_prev]
        have hrec := ih (anext ⟨idx, hlt⟩) tl suf htail hterm hnext hnd.2
        constructor
        · rw [chain_succ_of_lt _ _ _ hlt, hanext'_hd, hrec.1, hhd]
          rfl
        · rw [chainTerminates_succ_of_lt _ _ _ hlt, hanext'_hd]
          exact hrec.2
    · rw [chain_succ_of_ge _ _ _ (not_lt.mp hlt)] at hchain
      cases pre <;> simp at hchain

/-! ### High-Level Specification of `elementPrevFrom` and `del` -/

/-- If `val` is not in the tail of `a.usedIndices`, then `a.elementPrevFrom a.usedHead val = n`. -/
theorem elementPrevFrom_eq_n_of_not_mem_tail {a : Arrayset n} (hwf : a.IsWellFormed)
    (val : ℤ) (hnot : ∀ i ∈ a.usedIndices.tail, a.avals i ≠ val) :
    a.elementPrevFrom a.usedHead val = n := by
  rw [elementPrevFrom_def]
  apply elementPrevFromAux_eq_n_of_not_mem
  intro i hi
  have hchain : chain a.anext (n + 1) a.usedHead = a.usedIndices :=
    chain_succ_eq_of_terminates hwf.used_terminates
  rw [hchain] at hi
  exact hnot i hi

/-- If `val ∈ a.toFinset` is not at the head of the used list, then
`a.elementPrevFrom a.usedHead val` returns a valid index `prevIdx < n` whose successor
`a.anext ⟨prevIdx, hprev⟩ < n` stores `val`. -/
theorem elementPrevFrom_spec_of_mem_tail {a : Arrayset n} (hwf : a.IsWellFormed)
    (hused : a.usedHead < n) {val : ℤ} (hhead : a.avals ⟨a.usedHead, hused⟩ ≠ val)
    (hmem : val ∈ a.toFinset) :
    let prevIdx := a.elementPrevFrom a.usedHead val
    ∃ hprev : prevIdx < n, ∃ hcurr : a.anext ⟨prevIdx, hprev⟩ < n,
      a.avals ⟨a.anext ⟨prevIdx, hprev⟩, hcurr⟩ = val := by
  dsimp only
  have hchain_succ : chain a.anext (n + 1) a.usedHead = a.usedIndices :=
    chain_succ_eq_of_terminates hwf.used_terminates
  have hterm_succ : chainTerminates a.anext (n + 1) a.usedHead :=
    chainTerminates_mono hwf.used_terminates (Nat.le_succ n)
  have hnd_succ : (chain a.anext (n + 1) a.usedHead).Nodup := by
    rw [hchain_succ]; exact hwf.used_nodup
  have hex : ∃ j ∈ (chain a.anext (n + 1) a.usedHead).tail, a.avals j = val := by
    rw [mem_toFinset_iff, usedVals_def, List.mem_map] at hmem
    rcases hmem with ⟨j, hj, hval⟩
    rw [← hchain_succ, chain_succ_of_lt _ _ _ hused, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact (hhead hval).elim
    · exact ⟨j, by rw [chain_succ_of_lt _ _ _ hused, List.tail_cons]; exact hj, hval⟩
  obtain ⟨prev, curr, _, _, hprev_eq, hnext, hval_curr, _⟩ :=
    elementPrevFromAux_found n a.usedHead hused hnd_succ hterm_succ hex
  have hprev_lt : a.elementPrevFrom a.usedHead val < n := by
    rw [elementPrevFrom_def, hprev_eq]; exact prev.isLt
  have hprev_fin : (⟨a.elementPrevFrom a.usedHead val, hprev_lt⟩ : Fin n) = prev := by
    ext; simp [elementPrevFrom_def, hprev_eq]
  have hcurr_lt : a.anext ⟨a.elementPrevFrom a.usedHead val, hprev_lt⟩ < n := by
    rw [hprev_fin, hnext]; exact curr.isLt
  have hcurr_fin :
      (⟨a.anext ⟨a.elementPrevFrom a.usedHead val, hprev_lt⟩, hcurr_lt⟩ : Fin n) = curr := by
    ext; simp [hprev_fin, hnext]
  exact ⟨hprev_lt, hcurr_lt, by rw [hcurr_fin, hval_curr]⟩

/-- Deleting an element `val ∉ a.toFinset` leaves a well-formed `Arrayset` unchanged. -/
theorem del_eq_self_of_not_mem {a : Arrayset n} (hwf : a.IsWellFormed) {val : ℤ}
    (hnot : val ∉ a.toFinset) :
    a.del val = a := by
  rw [del_def]
  by_cases hused : a.usedHead < n
  · simp only [hused, ↓reduceDIte]
    have hhead : a.avals ⟨a.usedHead, hused⟩ ≠ val := by
      intro hval
      have hmem_idx : (⟨a.usedHead, hused⟩ : Fin n) ∈ a.usedIndices := by
        cases n with
        | zero => omega
        | succ m =>
          rw [usedIndices_def, chain_succ_of_lt _ _ _ hused]
          exact List.mem_cons_self
      have hmem_val : val ∈ a.toFinset := by
        rw [mem_toFinset_iff, usedVals_def, ← hval]
        exact List.mem_map_of_mem hmem_idx
      exact hnot hmem_val
    have hbeq : (a.avals ⟨a.usedHead, hused⟩ == val) = false := beq_false_of_ne hhead
    have hprev : a.elementPrevFrom a.usedHead val = n := by
      apply elementPrevFrom_eq_n_of_not_mem_tail hwf val
      intro i hi hval
      have hmem_idx : i ∈ a.usedIndices := List.mem_of_mem_tail hi
      have hmem_val : val ∈ a.toFinset := by
        rw [mem_toFinset_iff, usedVals_def, ← hval]
        exact List.mem_map_of_mem hmem_idx
      exact hnot hmem_val
    simp [hbeq, hprev]
  · simp [hused]

/-- Head-deletion branch: when `a.usedHead < n` and `a.avals ⟨a.usedHead, _⟩ = val`, describe the
resulting `usedIndices`, `freeIndices`, and termination explicitly. -/
private lemma del_head_lists {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (hused : a.usedHead < n) (val : ℤ)
    (hhead : a.avals ⟨a.usedHead, hused⟩ = val) :
    let curr : Fin n := ⟨a.usedHead, hused⟩
    a.usedIndices = curr :: (a.del val).usedIndices ∧
    (a.del val).freeIndices = curr :: a.freeIndices ∧
    (a.del val).avals = a.avals ∧
    chainTerminates (a.del val).anext n (a.del val).usedHead ∧
    chainTerminates (a.del val).anext n (a.del val).freeHead := by
  intro curr
  have hbeq : (a.avals curr == val) = true := beq_iff_eq.mpr hhead
  have hdel : a.del val =
      { a with
        usedHead := a.anext curr
        anext := Function.update a.anext curr a.freeHead
        freeHead := a.usedHead } := by
    rw [del_def]
    simp [hused, hbeq, curr]
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hused
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  have hused_cons : a.usedIndices = curr :: chain a.anext m (a.anext curr) := by
    rw [usedIndices_def, chain_succ_of_lt _ _ _ hused]
  have hused_term_m : chainTerminates a.anext m (a.anext curr) := by
    have ht := hwf.used_terminates
    rwa [chainTerminates_succ_of_lt _ _ _ hused] at ht
  have hcurr_not_tail : curr ∉ chain a.anext m (a.anext curr) := by
    have hnd := hwf.used_nodup
    rw [hused_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hcurr_mem_used : curr ∈ a.usedIndices := by
    rw [hused_cons]; exact List.mem_cons_self
  have hcurr_not_free : curr ∉ a.freeIndices := fun hf => hwf.disjoint_lists hcurr_mem_used hf
  have hlen_pos : 1 ≤ a.len := by
    rw [len_def, hused_cons, List.length_cons]; omega
  have hlenFree_le_m : a.lenFree ≤ m := by omega
  have hfree_term_m : chainTerminates a.anext m a.freeHead :=
    chainTerminates_of_length_le hwf.free_terminates
      (by simpa [lenFree_def, freeIndices_def] using hlenFree_le_m)
  have hfree_eq_m : chain a.anext m a.freeHead = a.freeIndices :=
    (chain_eq_of_chainTerminates hfree_term_m (Nat.le_succ m)).symm
  have hcurr_not_free_m : curr ∉ chain a.anext m a.freeHead := by
    rwa [hfree_eq_m]
  -- Compute `(a.del val).usedIndices`
  have hused_tail_eq : chain a.anext (m + 1) (a.anext curr) = chain a.anext m (a.anext curr) :=
    chain_eq_of_chainTerminates hused_term_m (Nat.le_succ m)
  have hcurr_not_tail_succ : curr ∉ chain a.anext (m + 1) (a.anext curr) := by
    rwa [hused_tail_eq]
  have hnew_used : (a.del val).usedIndices = chain a.anext m (a.anext curr) := by
    rw [usedIndices_def, hdel]
    dsimp only
    rw [chain_update_of_not_mem hcurr_not_tail_succ, hused_tail_eq]
  have hnew_used_term : chainTerminates (a.del val).anext (m + 1) (a.del val).usedHead := by
    rw [hdel]
    dsimp only
    rw [chainTerminates_update_of_not_mem hcurr_not_tail_succ]
    exact chainTerminates_mono hused_term_m (Nat.le_succ m)
  -- Compute `(a.del val).freeIndices`
  have hnew_free : (a.del val).freeIndices = curr :: a.freeIndices := by
    rw [freeIndices_def, hdel]
    dsimp only
    rw [chain_succ_of_lt _ _ _ hused, Function.update_self,
        chain_update_of_not_mem hcurr_not_free_m, hfree_eq_m]
  have hnew_free_term : chainTerminates (a.del val).anext (m + 1) (a.del val).freeHead := by
    rw [hdel]
    dsimp only
    rw [chainTerminates_succ_of_lt _ _ _ hused, Function.update_self]
    exact (chainTerminates_update_of_not_mem hcurr_not_free_m).mpr hfree_term_m
  refine ⟨?_, hnew_free, ?_, hnew_used_term, hnew_free_term⟩
  · rw [hused_cons, hnew_used]
  · rw [hdel]

/-- Non-head deletion branch: when `a.usedHead < n`, `a.avals ⟨a.usedHead, _⟩ ≠ val`, and
`val ∈ a.toFinset`, describe the resulting `usedIndices` (splicing out `curr`), `freeIndices`
(prepending `curr`), and termination explicitly. -/
private lemma del_tail_lists {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (hused : a.usedHead < n) (val : ℤ)
    (hhead : a.avals ⟨a.usedHead, hused⟩ ≠ val) (hmem : val ∈ a.toFinset) :
    ∃ (prev curr : Fin n) (pre suf : List (Fin n)),
      a.usedIndices = pre ++ prev :: curr :: suf ∧
      (a.del val).usedIndices = pre ++ prev :: suf ∧
      (a.del val).freeIndices = curr :: a.freeIndices ∧
      (a.del val).avals = a.avals ∧
      a.avals curr = val ∧
      (a.del val).freeHead = curr.val ∧
      (a.del val).usedHead = a.usedHead ∧
      (∀ i : Fin n, (a.del val).anext i ≤ n) ∧
      chainTerminates (a.del val).anext n (a.del val).usedHead ∧
      chainTerminates (a.del val).anext n (a.del val).freeHead := by
  have hchain_succ : chain a.anext (n + 1) a.usedHead = a.usedIndices :=
    chain_succ_eq_of_terminates hwf.used_terminates
  have hterm_succ : chainTerminates a.anext (n + 1) a.usedHead :=
    chainTerminates_mono hwf.used_terminates (Nat.le_succ n)
  have hnd_succ : (chain a.anext (n + 1) a.usedHead).Nodup := by
    rw [hchain_succ]; exact hwf.used_nodup
  -- Show `val` occurs in the tail of `chain a.anext (n + 1) a.usedHead`
  have hex : ∃ j ∈ (chain a.anext (n + 1) a.usedHead).tail, a.avals j = val := by
    rw [mem_toFinset_iff, usedVals_def, List.mem_map] at hmem
    rcases hmem with ⟨j, hj, hval⟩
    rw [← hchain_succ] at hj
    rw [chain_succ_of_lt _ _ _ hused] at hj
    rw [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact (hhead hval).elim
    · exact ⟨j, by rw [chain_succ_of_lt _ _ _ hused, List.tail_cons]; exact hj, hval⟩
  obtain ⟨prev, curr, pre, suf, hprev_eq, hnext, hval_curr, hsplit_succ, _, _,
          hpre_ne, _, _⟩ :=
    elementPrevFromAux_found n a.usedHead hused hnd_succ hterm_succ hex
  have hsplit : a.usedIndices = pre ++ prev :: curr :: suf := by
    rw [← hchain_succ, hsplit_succ]
  have hne_pc : prev ≠ curr := hpre_ne prev (List.mem_append_right _ List.mem_cons_self)
  -- Express `a.del val` explicitly
  have hbeq : (a.avals ⟨a.usedHead, hused⟩ == val) = false := beq_false_of_ne hhead
  have hprev_fn : a.elementPrevFrom a.usedHead val = prev.val := hprev_eq
  have hdel : a.del val =
      { a with
        anext := Function.update (Function.update a.anext prev (a.anext curr)) curr a.freeHead
        freeHead := curr.val } := by
    rw [del_def]
    simp only [hused, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, hprev_fn,
               prev.isLt, hnext, curr.isLt]
  -- Apply `chain_splice_update` to `usedIndices`
  have hsplice := chain_splice_update hne_pc n a.usedHead pre suf
    (by simpa [usedIndices_def] using hsplit) hwf.used_terminates hnext
    (by rw [← hsplit]; exact hwf.used_nodup) (v := a.freeHead)
  have hnew_used : (a.del val).usedIndices = pre ++ prev :: suf := by
    rw [usedIndices_def, hdel]
    exact hsplice.1
  have hnew_used_term : chainTerminates (a.del val).anext n (a.del val).usedHead := by
    rw [hdel]
    exact hsplice.2
  -- Compute `(a.del val).freeIndices`
  have hprev_mem_used : prev ∈ a.usedIndices := by
    rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
  have hcurr_mem_used : curr ∈ a.usedIndices := by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hprev_not_free : prev ∉ a.freeIndices := fun hf => hwf.disjoint_lists hprev_mem_used hf
  have hcurr_not_free : curr ∉ a.freeIndices := fun hf => hwf.disjoint_lists hcurr_mem_used hf
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) curr.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  have hlen_ge_two : 2 ≤ a.len := by
    rw [len_def, hsplit]
    simp
    omega
  have hlenFree_le_m : a.lenFree ≤ m := by omega
  have hfree_term_m : chainTerminates a.anext m a.freeHead :=
    chainTerminates_of_length_le hwf.free_terminates
      (by simpa [lenFree_def, freeIndices_def] using hlenFree_le_m)
  have hfree_eq_m : chain a.anext m a.freeHead = a.freeIndices :=
    (chain_eq_of_chainTerminates hfree_term_m (Nat.le_succ m)).symm
  have hprev_not_free_m : prev ∉ chain a.anext m a.freeHead := by rwa [hfree_eq_m]
  have hcurr_not_free_m : curr ∉ chain (Function.update a.anext prev (a.anext curr))
      m a.freeHead := by
    rw [chain_update_of_not_mem hprev_not_free_m, hfree_eq_m]
    exact hcurr_not_free
  have hnew_free : (a.del val).freeIndices = curr :: a.freeIndices := by
    rw [freeIndices_def, hdel]
    dsimp only
    rw [chain_succ_of_lt _ _ _ curr.isLt, Fin.eta, Function.update_self,
        chain_update_of_not_mem hcurr_not_free_m,
        chain_update_of_not_mem hprev_not_free_m, hfree_eq_m]
  have hnew_free_term : chainTerminates (a.del val).anext (m + 1) (a.del val).freeHead := by
    rw [hdel]
    dsimp only
    rw [chainTerminates_succ_of_lt _ _ _ curr.isLt, Fin.eta, Function.update_self,
        chainTerminates_update_of_not_mem hcurr_not_free_m,
        chainTerminates_update_of_not_mem hprev_not_free_m]
    exact hfree_term_m
  have hanext_le' : ∀ i : Fin (m + 1), (a.del val).anext i ≤ m + 1 := by
    intro i
    rw [hdel]
    dsimp only
    by_cases hic : i = curr
    · subst hic; simpa using hwf.freeHead_le
    · rw [Function.update_of_ne hic]
      by_cases hip : i = prev
      · subst hip; simpa using hwf.anext_le curr
      · rw [Function.update_of_ne hip]; exact hwf.anext_le i
  refine ⟨prev, curr, pre, suf, hsplit, hnew_used, hnew_free, ?_, hval_curr, ?_, ?_,
          hanext_le', hnew_used_term, hnew_free_term⟩
  · rw [hdel]
  · rw [hdel]
  · rw [hdel]

/-! ### Main Correctness Theorems for `aset_del` -/

/-- `aset_del` preserves `IsWellFormed` and `len + lenFree = n`. -/
theorem del_isWellFormed_and_len_sum {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (val : ℤ) :
    (a.del val).IsWellFormed ∧ (a.del val).len + (a.del val).lenFree = n := by
  by_cases hmem : val ∈ a.toFinset
  · have hused : a.usedHead < n := by
      by_contra hge
      have hnil : a.usedIndices = [] := usedIndices_eq_nil_of_ge (not_lt.mp hge)
      rw [mem_toFinset_iff, usedVals_def, hnil] at hmem
      simp at hmem
    by_cases hhead : a.avals ⟨a.usedHead, hused⟩ = val
    · have hlists := del_head_lists hwf hsum hused val hhead
      set curr : Fin n := ⟨a.usedHead, hused⟩
      have hbeq : (a.avals curr == val) = true := beq_iff_eq.mpr hhead
      have hdel : a.del val =
          { a with
            usedHead := a.anext curr
            anext := Function.update a.anext curr a.freeHead
            freeHead := a.usedHead } := by
        rw [del_def]; simp [hused, hbeq, curr]
      have hused_nd : curr ∉ (a.del val).usedIndices ∧ (a.del val).usedIndices.Nodup := by
        have hnd := hwf.used_nodup
        rw [hlists.1, List.nodup_cons] at hnd
        exact hnd
      have hcurr_mem_used : curr ∈ a.usedIndices := by
        rw [hlists.1]; exact List.mem_cons_self
      have hcurr_not_free : curr ∉ a.freeIndices := fun hf => hwf.disjoint_lists hcurr_mem_used hf
      have hwf' : (a.del val).IsWellFormed :=
        { freeHead_le := by rw [hdel]; exact Nat.le_of_lt hused
          usedHead_le := by rw [hdel]; exact hwf.anext_le curr
          anext_le := by
            intro j
            rw [hdel]; dsimp only
            by_cases hj : j = curr
            · subst hj; simpa using hwf.freeHead_le
            · rw [Function.update_of_ne hj]; exact hwf.anext_le j
          used_terminates := hlists.2.2.2.1
          free_terminates := hlists.2.2.2.2
          used_nodup := hused_nd.2
          free_nodup := by
            rw [hlists.2.1, List.nodup_cons]
            exact ⟨hcurr_not_free, hwf.free_nodup⟩
          disjoint_lists := by
            rw [hlists.2.1]
            intro j hj_u hj_f
            rw [List.mem_cons] at hj_f
            rcases hj_f with rfl | hj_f
            · exact hused_nd.1 hj_u
            · exact hwf.disjoint_lists
                (by rw [hlists.1]; exact List.mem_cons_of_mem _ hj_u) hj_f }
      have hsum' : (a.del val).len + (a.del val).lenFree = n := by
        have h1 : a.len = (a.del val).len + 1 := by simp [len_def, hlists.1]
        have h2 : (a.del val).lenFree = a.lenFree + 1 := by simp [lenFree_def, hlists.2.1]
        omega
      exact ⟨hwf', hsum'⟩
    · obtain ⟨prev, curr, pre, suf, hsplit, hnew_used, hnew_free, _, _, hfh', huh',
              hanext_le', ht_used, ht_free⟩ :=
        del_tail_lists hwf hsum hused val hhead hmem
      have hnd_orig : (pre ++ prev :: curr :: suf).Nodup := hsplit ▸ hwf.used_nodup
      have hnd_new : (pre ++ prev :: suf).Nodup := by
        have hsub : (pre ++ prev :: suf).Sublist (pre ++ prev :: curr :: suf) := by
          apply List.Sublist.append_left
          exact List.Sublist.cons_cons prev (List.Sublist.cons curr (List.Sublist.refl suf))
        exact hnd_orig.sublist hsub
      have hcurr_not_new_used : curr ∉ pre ++ prev :: suf := by
        rw [List.nodup_append] at hnd_orig
        intro hc
        rw [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | rfl | hc
        · exact hnd_orig.2.2 curr hc curr (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        · have hnd_r := hnd_orig.2.1
          rw [List.nodup_cons] at hnd_r
          exact hnd_r.1 List.mem_cons_self
        · have hnd_r := hnd_orig.2.1
          rw [List.nodup_cons, List.nodup_cons] at hnd_r
          exact hnd_r.2.1 hc
      have hcurr_mem_used : curr ∈ a.usedIndices := by
        rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hcurr_not_free : curr ∉ a.freeIndices := fun hf => hwf.disjoint_lists hcurr_mem_used hf
      have hwf' : (a.del val).IsWellFormed :=
        { freeHead_le := by rw [hfh']; exact Nat.le_of_lt curr.isLt
          usedHead_le := by rw [huh']; exact hwf.usedHead_le
          anext_le := hanext_le'
          used_terminates := ht_used
          free_terminates := ht_free
          used_nodup := hnew_used ▸ hnd_new
          free_nodup := by
            rw [hnew_free, List.nodup_cons]
            exact ⟨hcurr_not_free, hwf.free_nodup⟩
          disjoint_lists := by
            rw [hnew_used, hnew_free]
            intro j hj_u hj_f
            rw [List.mem_cons] at hj_f
            rcases hj_f with rfl | hj_f
            · exact hcurr_not_new_used hj_u
            · have hj_orig : j ∈ a.usedIndices := by
                rw [hsplit]
                rw [List.mem_append, List.mem_cons] at hj_u
                rcases hj_u with h | rfl | h
                · exact List.mem_append_left _ h
                · exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
              exact hwf.disjoint_lists hj_orig hj_f }
      have hsum' : (a.del val).len + (a.del val).lenFree = n := by
        have h1 : a.len = (a.del val).len + 1 := by
          simp [len_def, hsplit, hnew_used]; omega
        have h2 : (a.del val).lenFree = a.lenFree + 1 := by
          simp [lenFree_def, hnew_free]
        omega
      exact ⟨hwf', hsum'⟩
  · rw [del_eq_self_of_not_mem hwf hmem]
    exact ⟨hwf, hsum⟩

/-- Exact list-level effect of `aset_del` on `usedVals` when `val ∈ a.toFinset`:
`(a.del val).usedVals` is obtained by removing one occurrence of `val` from `a.usedVals`. -/
private lemma del_usedVals_perm {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) {val : ℤ} (hmem : val ∈ a.toFinset) :
    ∃ (l₁ l₂ : List ℤ),
      a.usedVals = l₁ ++ val :: l₂ ∧ (a.del val).usedVals = l₁ ++ l₂ := by
  have hused : a.usedHead < n := by
    by_contra hge
    have hnil : a.usedIndices = [] := usedIndices_eq_nil_of_ge (not_lt.mp hge)
    rw [mem_toFinset_iff, usedVals_def, hnil] at hmem
    simp at hmem
  by_cases hhead : a.avals ⟨a.usedHead, hused⟩ = val
  · have hlists := del_head_lists hwf hsum hused val hhead
    refine ⟨[], (a.del val).usedVals, ?_, rfl⟩
    rw [usedVals_def, hlists.1, List.map_cons, hhead, ← hlists.2.2.1, ← usedVals_def]
    rfl
  · obtain ⟨prev, curr, pre, suf, hsplit, hnew_used, _, havals', hval_curr, _, _, _, _, _⟩ :=
      del_tail_lists hwf hsum hused val hhead hmem
    refine ⟨(pre ++ [prev]).map a.avals, suf.map a.avals, ?_, ?_⟩
    · rw [usedVals_def, hsplit]
      simp [List.map_append, hval_curr]
    · rw [usedVals_def, hnew_used, havals']
      simp [List.map_append]

/-- **Functional correctness of `aset_del` (`toFinset`)**: under `GoodState val a` (in particular,
`val` appears at most once in the used list), deleting `val` removes `val` from `a.toFinset` and
leaves every other element untouched. -/
theorem del_toFinset {a : Arrayset n} {val : ℤ} (hgood : a.GoodState val) :
    (a.del val).toFinset = a.toFinset.erase val := by
  by_cases hmem : val ∈ a.toFinset
  · obtain ⟨l₁, l₂, h1, h2⟩ := del_usedVals_perm hgood.wf hgood.len_add_lenFree hmem
    have hcount : a.usedVals.count val ≤ 1 := (noDups_iff val a).mp hgood.no_dups
    rw [h1, List.count_append, List.count_cons_self] at hcount
    have hc1 : l₁.count val = 0 := by omega
    have hc2 : l₂.count val = 0 := by omega
    have hnot1 : val ∉ l₁ := List.count_eq_zero.mp hc1
    have hnot2 : val ∉ l₂ := List.count_eq_zero.mp hc2
    ext x
    simp only [mem_toFinset_iff, Finset.mem_erase, h1, h2, List.mem_append, List.mem_cons]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rintro rfl
        rcases hx with hx | hx
        · exact hnot1 hx
        · exact hnot2 hx
      · rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
    · rintro ⟨hne, hx | rfl | hx⟩
      · exact Or.inl hx
      · exact (hne rfl).elim
      · exact Or.inr hx
  · rw [del_eq_self_of_not_mem hgood.wf hmem, Finset.erase_eq_of_notMem hmem]

/-- ACL2-form functional correctness of `aset_del`: under `GoodState val a`, after `a.del val`,
the integer-valued membership query `(a.del val).isElementNat val` returns `0`. -/
theorem del_isElementNat_eq_zero {a : Arrayset n} {val : ℤ} (hgood : a.GoodState val) :
    (a.del val).isElementNat val = 0 := by
  rw [isElementNat_eq_zero_iff, isElement_eq_false_iff, del_toFinset hgood]
  exact Finset.notMem_erase val a.toFinset

/-- Boolean form of `aset_del` functional correctness: under `GoodState val a`,
`(a.del val).isElement val = false`. -/
theorem del_isElement_eq_false {a : Arrayset n} {val : ℤ} (hgood : a.GoodState val) :
    (a.del val).isElement val = false :=
  (isElementNat_eq_zero_iff val (a.del val)).mp (del_isElementNat_eq_zero hgood)

/-- Exact membership characterization after `aset_del` under `GoodState val a`. -/
theorem del_isElement_eq_true_iff {a : Arrayset n} {val : ℤ} (hgood : a.GoodState val) (x : ℤ) :
    (a.del val).isElement x = true ↔ x ≠ val ∧ a.isElement x = true := by
  simp [isElement_eq_true_iff, del_toFinset hgood]

/-- `aset_del` preserves `GoodStateAll` (well-formedness, `freeHead ≠ usedHead`, no duplicate
values, and `len + lenFree = n`). -/
theorem del_goodStateAll {a : Arrayset n} (hgood : a.GoodStateAll) (val : ℤ) :
    (a.del val).GoodStateAll := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hfh : a.freeHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.freeHead_le
    have huh : a.usedHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.usedHead_le
    exact (freeHeadUsedHeadRel_iff a).mp hgood.heads_ne (hfh.trans huh.symm)
  obtain ⟨hwf', hsum'⟩ := del_isWellFormed_and_len_sum hgood.wf hgood.len_add_lenFree val
  have hheads' : (a.del val).FreeHeadUsedHeadRel :=
    freeHeadUsedHeadRel_of_wf hn_pos hwf' hsum'
  have hnodup' : (a.del val).NoDupsAll := by
    by_cases hmem : val ∈ a.toFinset
    · obtain ⟨l₁, l₂, h1, h2⟩ := del_usedVals_perm hgood.wf hgood.len_add_lenFree hmem
      have hnd : (l₁ ++ val :: l₂).Nodup := h1 ▸ (noDupsAll_iff a).mp hgood.no_dups_all
      have hsub : (l₁ ++ l₂).Sublist (l₁ ++ val :: l₂) :=
        (List.Sublist.cons val (List.Sublist.refl l₂)).append_left l₁
      rw [noDupsAll_iff, h2]
      exact hnd.sublist hsub
    · rw [del_eq_self_of_not_mem hgood.wf hmem]
      exact hgood.no_dups_all
  exact ⟨hwf', hheads', hnodup', hsum'⟩

/-- `aset_del` preserves `GoodState val` (`good-statep val aset`) for any `Arrayset n`. -/
theorem del_goodState_self {a : Arrayset n} {val : ℤ} (hgood : a.GoodState val) :
    (a.del val).GoodState val := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hfh : a.freeHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.freeHead_le
    have huh : a.usedHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.usedHead_le
    exact (freeHeadUsedHeadRel_iff a).mp hgood.heads_ne (hfh.trans huh.symm)
  obtain ⟨hwf', hsum'⟩ := del_isWellFormed_and_len_sum hgood.wf hgood.len_add_lenFree val
  have hheads' : (a.del val).FreeHeadUsedHeadRel :=
    freeHeadUsedHeadRel_of_wf hn_pos hwf' hsum'
  have hnodup' : (a.del val).NoDups val := by
    by_cases hmem : val ∈ a.toFinset
    · obtain ⟨l₁, l₂, h1, h2⟩ := del_usedVals_perm hgood.wf hgood.len_add_lenFree hmem
      have hsub : (l₁ ++ l₂).Sublist (l₁ ++ val :: l₂) :=
        (List.Sublist.cons val (List.Sublist.refl l₂)).append_left l₁
      have hcnt_le : (l₁ ++ l₂).count val ≤ (l₁ ++ val :: l₂).count val := hsub.count_le val
      have hcnt : (l₁ ++ val :: l₂).count val ≤ 1 := h1 ▸ (noDups_iff val a).mp hgood.no_dups
      rw [noDups_iff, h2]
      omega
    · rw [del_eq_self_of_not_mem hgood.wf hmem]
      exact hgood.no_dups
  exact ⟨hwf', hheads', hnodup', hsum'⟩

/-- `aset_del` preserves `GoodState x` for every `x : ℤ` starting from `GoodStateAll`. -/
theorem del_goodState {a : Arrayset n} (hgood : a.GoodStateAll) (val x : ℤ) :
    (a.del val).GoodState x :=
  (del_goodStateAll hgood val).goodState x

/-- Deleting an existing element shortens the used list by `1` and lengthens the free list by
`1`. -/
theorem del_len_and_lenFree_of_mem {a : Arrayset n} {val : ℤ}
    (hgood : a.GoodState val) (hmem : val ∈ a.toFinset) :
    (a.del val).len + 1 = a.len ∧ (a.del val).lenFree = a.lenFree + 1 := by
  obtain ⟨l₁, l₂, h1, h2⟩ := del_usedVals_perm hgood.wf hgood.len_add_lenFree hmem
  have hlen_u : a.len = a.usedVals.length := by simp [len_def, usedVals_def]
  have hlen_u' : (a.del val).len = (a.del val).usedVals.length := by simp [len_def, usedVals_def]
  have hlen_eq : (a.del val).len + 1 = a.len := by
    rw [hlen_u, hlen_u', h1, h2]
    simp
    omega
  have hsum' := (del_isWellFormed_and_len_sum hgood.wf hgood.len_add_lenFree val).2
  have hsum := hgood.len_add_lenFree
  exact ⟨hlen_eq, by omega⟩

end Arrayset

end Papers.arxiv_2205_11709
