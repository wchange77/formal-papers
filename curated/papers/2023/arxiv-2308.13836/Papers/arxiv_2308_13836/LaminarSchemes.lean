module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "SoK: Authenticated Prefix
   Relations -- A Unified Perspective On Relative Time-Stamping and Append-Only Logs",
   arXiv:2308.13836, https://arxiv.org/abs/2308.13836. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13836.LinearAndSkipSchemes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Laminar & Unified `d`-ary Antimonotone Linking Schemes (`arXiv:2308.13836`, Section 6.3)

This module builds the general Buldas–Laud laminar (non-crossing antimonotone) binary linking
scheme framework and the unified `d`-ary antimonotone family (`d = 2` for `G_ls2`, `d = 3` for
`G_ls3`) from Section 6.3 (`main.tex:689–765`):

- **General Laminar Binary Linking Schemes**:
  - `IsLaminarJump`: Buldas–Laud non-crossing antimonotonicity (`∀ a < b, f b < a → f b ≤ f a`).
  - `mkLaminarGraph`: constructs a `LinkingSchemeGraph LinVertex` with `O(1)` out-degree
    (`laminar_outDegree_le_three`) and `≤ 3n` edges (`laminar_edges_le`).
  - Greedy path invariants (`laminarPath_props`, `mem_laminarPath_of_no_jump_over`,
    `jump_target_mem_laminarPath`, `barrier_mem_laminarPath`, `laminarPath_subset_of_mem`,
    `laminarPath_split_of_barrier_toFinset`) and general certificate-pool sufficiency
    (`labelDetermines_outNbhd_of_subset_union`).
- **Unified `d`-ary Antimonotone Family**:
  - Vertebrae `vertebra d t = (d^(t + 1) - 1) / (d - 1)`, generation `genOf d hd n` (`Nat.log 2 n`
    for `d = 2`, `Nat.log 3 (2 * n)` for `d = 3`), order `orderFun`, and jump function
    `antimonoJump`.
  - Shift invariance (`orderFun_shift`, `antimonoJump_shift`), vertebra barrier
    (`antimonoJump_no_cross_vertebra`), and laminarity (`antimonoJump_isLaminar`).
  - Valid certificate pools (`antimono_certPool_valid`), valid digest pools
    (`antimono_digestPool_valid`), skip-edge closure (`antimono_skip_stays_in_pool`), and exact
    out-neighborhood size reduction (`antimono_certPool_outNbhd_card` via `predCost`).
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## General Laminar (Antimonotone) Binary Linking Scheme Framework -/

/-- Buldas–Laud laminarity (non-crossing antimonotonicity) for a backward jump function `f`:
no edge `(b, f b)` crosses `(a, f a)` (`f a < f b < a < b` never occurs). -/
@[expose] def IsLaminarJump (f : ℕ → ℕ) : Prop :=
  (∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n) ∧
    (∀ a b, 2 ≤ a → a < b → f b < a → f b ≤ f a)

/-- Underlying DAG of a binary linking scheme with jump function `f`. -/
@[expose] def laminarDAG (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n) :
    FiniteOutDAG LinVertex :=
  mkLinExtensionDAG (fun n => if 2 ≤ n then {f n} else ∅) fun n _ m hm => by
    split_ifs at hm with h2
    · simp only [Finset.mem_singleton] at hm
      subst hm
      exact hf n h2
    · simp at hm

/-- Greedy step from `m` toward `s` (`1 ≤ s < m`): take `f m` if `s ≤ f m`, else `m - 1`. -/
@[expose] def laminarStep (f : ℕ → ℕ) (s m : ℕ) : ℕ :=
  if s ≤ f m then f m else m - 1

/-- When `s ≤ f m`, `laminarStep f s m` takes the skip edge `f m`. -/
theorem laminarStep_of_le (f : ℕ → ℕ) {s m : ℕ} (h : s ≤ f m) :
    laminarStep f s m = f m := by
  simp [laminarStep, h]

/-- When `f m < s`, `laminarStep f s m` steps backward to `m - 1`. -/
theorem laminarStep_of_lt (f : ℕ → ℕ) {s m : ℕ} (h : f m < s) :
    laminarStep f s m = m - 1 := by
  have hnot : ¬ s ≤ f m := by omega
  simp [laminarStep, hnot]

/-- Greedy path `[t, ..., s]` from `t` down to `s` (`1 ≤ s ≤ t`) in a binary linking scheme. -/
def laminarPath (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n) (s t : ℕ) : List ℕ :=
  if _h : 1 ≤ s ∧ s < t then
    t :: laminarPath f hf s (laminarStep f s t)
  else
    [t]
termination_by t
decreasing_by
  have h2 : 2 ≤ t := by omega
  have hlt := (hf t h2).2
  unfold laminarStep
  split_ifs <;> omega

/-- Certificate path stopping immediately before `s` (`1 ≤ s < t`). -/
def laminarCertList (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n) (s t : ℕ) : List ℕ :=
  (laminarPath f hf s t).dropLast

private theorem laminarAdj_step (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s m : ℕ} (hs : 1 ≤ s) (hlt : s < m) :
    (laminarDAG f hf).graph.Adj (.node m) (.node (laminarStep f s m)) := by
  have hm2 : 2 ≤ m := by omega
  unfold laminarStep
  split_ifs with hle
  · change LinVertex.node (f m) ∈ linExtensionOut (fun n => if 2 ≤ n then {f n} else ∅) (.node m)
    rw [linExtensionOut_of_two_le _ hm2]
    simp [hm2]
  · have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq]
    exact linExtension_adj_pred _ _ (by omega)

private theorem laminarAdj_jump (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {m : ℕ} (hm : 2 ≤ m) :
    (laminarDAG f hf).graph.Adj (.node m) (.node (f m)) := by
  change LinVertex.node (f m) ∈ linExtensionOut (fun n => if 2 ≤ n then {f n} else ∅) (.node m)
  rw [linExtensionOut_of_two_le _ hm]
  simp [hm]

/-- Base case of `laminarPath`: when `s = t`, the greedy path is `[s]`. -/
theorem laminarPath_eq_singleton (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s : ℕ} : laminarPath f hf s s = [s] := by
  rw [laminarPath]
  simp

/-- Recursive step of `laminarPath` when `1 ≤ s < t`. -/
theorem laminarPath_eq_cons (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s t : ℕ} (hs : 1 ≤ s) (hlt : s < t) :
    laminarPath f hf s t = t :: laminarPath f hf s (laminarStep f s t) := by
  rw [laminarPath]
  simp [hs, hlt]

/-- Core path properties of `laminarPath`: endpoints, range bounds, and `Digraph.Adj` chain. -/
theorem laminarPath_props (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s t : ℕ} (hs : 1 ≤ s) (hle : s ≤ t) :
    (laminarPath f hf s t).head? = some t ∧
    (laminarPath f hf s t).getLast? = some s ∧
    (∀ m ∈ laminarPath f hf s t, s ≤ m ∧ m ≤ t) ∧
    (∀ m ∈ (laminarPath f hf s t).dropLast, s < m ∧ m ≤ t) ∧
    ((laminarPath f hf s t).map LinVertex.node).IsChain (laminarDAG f hf).graph.Adj := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hEq : s = t
    · subst hEq
      rw [laminarPath_eq_singleton]
      exact ⟨rfl, rfl, fun m hm => by simp only [List.mem_singleton] at hm; omega,
        fun m hm => by simp at hm, List.IsChain.singleton _⟩
    · have hlt : s < t := Nat.lt_of_le_of_ne hle hEq
      have hstep_lt : laminarStep f s t < t := by
        have hltf := (hf t (by omega)).2
        unfold laminarStep; split_ifs <;> omega
      have hstep_ge : s ≤ laminarStep f s t := by
        unfold laminarStep; split_ifs with h <;> omega
      obtain ⟨hh, hl, hmem, hdrop, hchain⟩ := ih (laminarStep f s t) hstep_lt hstep_ge
      rw [laminarPath_eq_cons f hf hs hlt]
      have hne : laminarPath f hf s (laminarStep f s t) ≠ [] := by
        intro h0; simp [h0] at hh
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons, hl]
        rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hle, le_rfl⟩
        · have := hmem m hm; omega
      · intro m hm
        rw [List.dropLast_cons_of_ne_nil hne] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hlt, le_rfl⟩
        · have := hdrop m hm; omega
      · cases hp : laminarPath f hf s (laminarStep f s t) with
        | nil => exact (hne hp).elim
        | cons b bs =>
          rw [hp] at hh hchain
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          exact List.IsChain.cons_cons (laminarAdj_step f hf hs hlt) hchain

/-- Build a `LinkingSchemeGraph LinVertex` from any backward jump function `f`. -/
@[expose] def mkLaminarGraph (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n) :
    LinkingSchemeGraph LinVertex where
  dag := laminarDAG f hf
  sinkEmbed := LinVertex.sink
  sinkEmbed_inj := fun _ _ _ _ h => LinVertex.sink.inj h
  sinkEmbed_isSink := fun n _ => linExtension_sink_isSink _ _ n
  digestVertex := LinVertex.node
  certificateVertices := fun len_s len_t =>
    ((laminarCertList f hf len_s len_t).map LinVertex.node).toFinset
  digestVertex_tight := fun n hn => linExtension_tightCommitment _ _ hn
  certificateVertices_path := fun {len_s len_t} hs hlt => by
    obtain ⟨hh, _, _, hdrop, hchain⟩ := laminarPath_props f hf hs (le_of_lt hlt)
    have hne : laminarPath f hf len_s (laminarStep f len_s len_t) ≠ [] := by
      have hge : len_s ≤ laminarStep f len_s len_t := by
        unfold laminarStep; split_ifs with h <;> omega
      have ⟨hh', _, _, _, _⟩ := laminarPath_props f hf hs hge
      intro h0; simp [h0] at hh'
    have hhead_cert : (laminarCertList f hf len_s len_t).head? = some len_t := by
      unfold laminarCertList
      rw [laminarPath_eq_cons f hf hs hlt, List.dropLast_cons_of_ne_nil hne]
      rfl
    have hchain_cert : ((laminarCertList f hf len_s len_t).map LinVertex.node).IsChain
        (laminarDAG f hf).graph.Adj := by
      unfold laminarCertList
      rw [List.map_dropLast]
      exact hchain.prefix (List.dropLast_prefix _)
    exact linExtension_isSinglePath_of_chain _ _
      (fun m hm => by have := hdrop m hm; omega) hhead_cert hchain_cert
  digestVertex_mem_outNbhd := fun {len_s len_t} hs hlt => by
    obtain ⟨_, hl, _, hdrop, hchain⟩ := laminarPath_props f hf hs (le_of_lt hlt)
    rw [(laminarDAG f hf).mem_outNbhdFinset]
    have hpath := laminarPath_eq_cons f hf hs hlt
    have hlen_ge2 : 2 ≤ (laminarPath f hf len_s len_t).length := by
      rw [hpath, List.length_cons]
      have hge : len_s ≤ laminarStep f len_s len_t := by
        unfold laminarStep; split_ifs with h <;> omega
      have ⟨hh', _, _, _, _⟩ := laminarPath_props f hf hs hge
      cases hp : laminarPath f hf len_s (laminarStep f len_s len_t) with
      | nil => simp [hp] at hh'
      | cons _ _ => simp
    set lp := laminarPath f hf len_s len_t
    have hi_lt : lp.length - 2 < lp.length := by omega
    have hi1_lt : lp.length - 1 < lp.length := by omega
    set last := lp[lp.length - 2]'hi_lt
    have hlast_mem : last ∈ lp.dropLast := by
      have : last = lp.dropLast[lp.length - 2]'(by rw [List.length_dropLast]; omega) := by
        simp [last, List.getElem_dropLast]
      rw [this]
      exact List.getElem_mem _
    have hget_end : lp[lp.length - 1]'hi1_lt = len_s := by
      have hne : lp ≠ [] := by intro h0; simp [h0] at hlen_ge2
      have hgl : lp.getLast? = some (lp[lp.length - 1]'hi1_lt) := by
        rw [List.getLast?_eq_getElem?]
        exact List.getElem?_eq_getElem hi1_lt
      exact Option.some.inj (hgl.symm.trans hl)
    have hadj : (laminarDAG f hf).graph.Adj (.node last) (.node len_s) := by
      have hch := List.isChain_iff_getElem.mp hchain (lp.length - 2) (by
        rw [List.length_map]; omega)
      simp only [List.getElem_map] at hch
      have heq_idx : lp.length - 2 + 1 = lp.length - 1 := by omega
      have hval : lp[lp.length - 2 + 1]'(by omega) = len_s := by
        simpa [heq_idx] using hget_end
      simpa [last, hval] using hch
    refine ⟨?_, .node last, ?_, hadj⟩
    · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro m hm heq
      have := hdrop m hm
      have := LinVertex.node.inj heq
      omega
    · simp only [List.mem_toFinset, List.mem_map]
      exact ⟨last, hlast_mem, rfl⟩

/-- Every binary linking scheme has constant out-degree `≤ 3` (hence `O(1)` worst-case edges,
`O(n)` amortized edges, and `O(1)` identifiers; Table 1). -/
theorem laminar_outDegree_le_three (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n) (n : ℕ) :
    ((laminarDAG f hf).outFinset (.node n)).card ≤ 3 := by
  change (linExtensionOut (fun m => if 2 ≤ m then {f m} else ∅) (.node n)).card ≤ 3
  by_cases h0 : n = 0
  · subst h0; rw [linExtensionOut_zero]; simp
  · by_cases h1 : n = 1
    · subst h1; rw [linExtensionOut_one]; simp
    · have h2 : 2 ≤ n := by omega
      rw [linExtensionOut_of_two_le _ h2]
      simp only [h2, ↓reduceIte, Finset.image_singleton]
      calc
        (({LinVertex.sink n, LinVertex.node (n - 1)} ∪ {LinVertex.node (f n)} :
            Finset LinVertex)).card
            ≤ ({LinVertex.sink n, LinVertex.node (n - 1)} : Finset LinVertex).card +
                ({LinVertex.node (f n)} : Finset LinVertex).card := Finset.card_union_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add Finset.card_le_two (by simp)
        _ = 3 := rfl

/-- Total edge count of `[G]_n` in any binary linking scheme is at most `3 * n` (`O(n)`). -/
theorem laminar_edges_le (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, ((laminarDAG f hf).outFinset (.node m)).card ≤ 3 * n := by
  calc
    ∑ m ∈ Finset.Icc 1 n, ((laminarDAG f hf).outFinset (.node m)).card
        ≤ ∑ _m ∈ Finset.Icc 1 n, 3 :=
          Finset.sum_le_sum fun m _ => laminar_outDegree_le_three f hf m
    _ = 3 * n := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega

/-- **Laminar No-Skip-Over Lemma**: if `1 ≤ s ≤ y ≤ t` and no vertex `a ∈ (y, t]` jumps into
`[s, y)`, then the greedy path `laminarPath f hf s t` must pass through `y`. -/
theorem mem_laminarPath_of_no_jump_over (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s y t : ℕ} (hs : 1 ≤ s) (hsy : s ≤ y) (hyt : y ≤ t)
    (hnojump : ∀ a, y < a → a ≤ t → s ≤ f a → y ≤ f a) :
    y ∈ laminarPath f hf s t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hEq : y = t
    · subst hEq
      have ⟨hh, _, _, _, _⟩ := laminarPath_props f hf hs hsy
      exact List.mem_of_head? hh
    · have hlt_yt : y < t := Nat.lt_of_le_of_ne hyt hEq
      have hlt_st : s < t := lt_of_le_of_lt hsy hlt_yt
      rw [laminarPath_eq_cons f hf hs hlt_st]
      apply List.mem_cons_of_mem
      have hstep_lt : laminarStep f s t < t := by
        have := (hf t (by omega)).2
        unfold laminarStep; split_ifs <;> omega
      have hstep_ge : y ≤ laminarStep f s t := by
        unfold laminarStep
        split_ifs with hsf
        · exact hnojump t hlt_yt le_rfl hsf
        · omega
      exact ih (laminarStep f s t) hstep_lt hstep_ge fun a ha1 ha2 =>
        hnojump a ha1 (le_trans ha2 (le_of_lt hstep_lt))

/-- Corollary of laminarity: if `s ≤ f u < a ≤ t` with `a < u`, then `f u ∈ laminarPath f hf s t`
(no greedy path can jump strictly over the landing point `f u` of a jump from `u > t`!). -/
theorem jump_target_mem_laminarPath {f : ℕ → ℕ} (hlam : IsLaminarJump f)
    {s t u : ℕ} (hs : 1 ≤ s) (hsu : s ≤ f u) (htu : t < u) (hft : f u ≤ t) :
    f u ∈ laminarPath f hlam.1 s t := by
  refine mem_laminarPath_of_no_jump_over f hlam.1 hs hsu hft ?_
  intro a ha1 ha2 _
  have hau : a < u := lt_of_le_of_lt ha2 htu
  exact hlam.2 a u (by omega) hau ha1

/-- Corollary of laminarity: if `s < w ≤ t` and `f w < s`, then `w ∈ laminarPath f hf s t`! -/
theorem barrier_mem_laminarPath {f : ℕ → ℕ} (hlam : IsLaminarJump f)
    {s w t : ℕ} (hs : 1 ≤ s) (hsw : s < w) (hwt : w ≤ t) (hfw : f w < s) :
    w ∈ laminarPath f hlam.1 s t := by
  refine mem_laminarPath_of_no_jump_over f hlam.1 hs (le_of_lt hsw) hwt ?_
  intro a ha1 _ hsa
  by_contra hlt
  push Not at hlt
  have hle := hlam.2 w a (by omega) ha1 hlt
  omega

/-- Suffix invariance of `laminarPath`: if `w ∈ laminarPath f hf s t`, then `laminarPath f hf s w`
is a subset of `laminarPath f hf s t`. -/
theorem laminarPath_subset_of_mem (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s w t : ℕ} (hs : 1 ≤ s) (hle : s ≤ t) (hw : w ∈ laminarPath f hf s t) :
    ∀ x ∈ laminarPath f hf s w, x ∈ laminarPath f hf s t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hEq : s = t
    · subst hEq
      rw [laminarPath_eq_singleton] at hw ⊢
      simp only [List.mem_singleton] at hw
      subst hw
      rw [laminarPath_eq_singleton]
      exact fun _ hx => hx
    · have hlt : s < t := Nat.lt_of_le_of_ne hle hEq
      rw [laminarPath_eq_cons f hf hs hlt] at hw ⊢
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [laminarPath_eq_cons f hf hs hlt]
        exact fun _ hx => hx
      · have hstep_lt : laminarStep f s t < t := by
          have := (hf t (by omega)).2
          unfold laminarStep; split_ifs <;> omega
        have hstep_ge : s ≤ laminarStep f s t := by
          unfold laminarStep; split_ifs with h <;> omega
        intro x hx
        exact List.mem_cons_of_mem t (ih (laminarStep f s t) hstep_lt hstep_ge hw' x hx)

/-- Prefix-agreement lemma (exact `Finset` union): if `1 ≤ s₁ ≤ s₂ ≤ t` and every `a` with
`s₂ < a ≤ t` satisfies `s₂ ≤ f a` (no jump from `(s₂, t]` crosses strictly below `s₂`), then
`(laminarPath f hf s₁ t).toFinset` equals `(laminarPath f hf s₂ t).toFinset ∪
(laminarPath f hf s₁ s₂).toFinset`. -/
theorem laminarPath_split_of_barrier_toFinset (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s₁ s₂ t : ℕ} (hs1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) (h2t : s₂ ≤ t)
    (hbar : ∀ a, s₂ < a → a ≤ t → s₂ ≤ f a) :
    (laminarPath f hf s₁ t).toFinset =
      (laminarPath f hf s₂ t).toFinset ∪ (laminarPath f hf s₁ s₂).toFinset := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hEq : s₂ = t
    · subst hEq
      rw [laminarPath_eq_singleton]
      have hs2_mem : s₂ ∈ laminarPath f hf s₁ s₂ :=
        List.mem_of_head? (laminarPath_props f hf hs1 h12).1
      ext x
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
        Finset.mem_singleton, List.mem_toFinset]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact hs2_mem
        · exact h
    · have hlt2t : s₂ < t := Nat.lt_of_le_of_ne h2t hEq
      have hlt1t : s₁ < t := lt_of_le_of_lt h12 hlt2t
      have hft : s₂ ≤ f t := hbar t hlt2t le_rfl
      have hstep1 : laminarStep f s₁ t = f t := by
        unfold laminarStep; simp [le_trans h12 hft]
      have hstep2 : laminarStep f s₂ t = f t := by
        unfold laminarStep; simp [hft]
      have hft_lt : f t < t := (hf t (by omega)).2
      rw [laminarPath_eq_cons f hf hs1 hlt1t, hstep1,
        laminarPath_eq_cons f hf (by omega) hlt2t, hstep2,
        List.toFinset_cons, List.toFinset_cons,
        ih (f t) hft_lt hft (fun a ha1 ha2 => hbar a ha1 (le_trans ha2 (le_of_lt hft_lt))),
        Finset.insert_union]

/-- Prefix-agreement membership corollary of `laminarPath_split_of_barrier_toFinset`. -/
theorem laminarPath_split_of_barrier (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ n → 1 ≤ f n ∧ f n < n)
    {s₁ s₂ t : ℕ} (hs1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) (h2t : s₂ ≤ t)
    (hbar : ∀ a, s₂ < a → a ≤ t → s₂ ≤ f a) :
    ∀ x ∈ laminarPath f hf s₁ t, x ∈ laminarPath f hf s₂ t ∨ x ∈ laminarPath f hf s₁ s₂ := by
  intro x hx
  have := laminarPath_split_of_barrier_toFinset f hf hs1 h12 h2t hbar
  have hx' : x ∈ (laminarPath f hf s₁ t).toFinset := List.mem_toFinset.mpr hx
  rw [this, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hx'
  exact hx'

/-- General certificate-pool sufficiency lemma: if `P ⊆ A ∪ B` and `A, B` contain no sinks, then
`N⁺(A) ∪ N⁺(B)` label-determines every vertex in `N⁺(P)`. -/
theorem labelDetermines_outNbhd_of_subset_union {V : Type*} [LinearOrder V]
    (D : FiniteOutDAG V) {P A B : Finset V}
    (hsub : P ⊆ A ∪ B) (hnsA : ∀ w ∈ A, ¬ IsSink D.graph w)
    (hnsB : ∀ w ∈ B, ¬ IsSink D.graph w) :
    LabelDeterminesSet D.graph
      ((D.outNbhdFinset A : Set V) ∪ (D.outNbhdFinset B : Set V))
      (D.outNbhdFinset P : Set V) := by
  have hdet_in : ∀ (Q : Finset V), (∀ w ∈ Q, ¬ IsSink D.graph w) →
      ∀ v ∈ Q, LabelDetermines D.graph (D.outNbhdFinset Q : Set V) v := by
    intro Q hnsQ v hvQ π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
    have hs_not_Q : s ∉ Q := fun hsQ => hnsQ s hsQ hs
    have haux : ∀ l : List V, l.IsChain D.graph.Adj →
        ∀ a b, l.head? = some a → l.getLast? = some b → a ∈ Q → b ∉ Q →
        ∃ u ∈ l, u ∈ D.outNbhdFinset Q := by
      intro l
      induction l with
      | nil => intro _ _ _ h; simp at h
      | cons x xs ih =>
        intro hc a b hh hl ha hb
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          exact (hb ha).elim
        | cons y ys =>
          have hxy : D.graph.Adj x y := List.IsChain.rel hc
          by_cases hy : y ∈ Q
          · have hl' : (y :: ys).getLast? = some b := by simpa using hl
            obtain ⟨u, hu, huOut⟩ := ih hc.tail y b rfl hl' hy hb
            exact ⟨u, List.mem_cons_of_mem x hu, huOut⟩
          · exact ⟨y, List.mem_cons_of_mem x (List.mem_cons_self ..),
              (D.mem_outNbhdFinset).mpr ⟨hy, x, ha, hxy⟩⟩
    exact haux π hchain v s hhead hlast hvQ hs_not_Q
  intro w hwP
  obtain ⟨_, u, huP, huw⟩ := (D.mem_outNbhdFinset).mp hwP
  rcases Finset.mem_union.mp (hsub huP) with huA | huB
  · by_cases hwA : w ∈ A
    · exact labelDetermines_mono Set.subset_union_left (hdet_in A hnsA w hwA)
    · exact labelDetermines_of_mem (Or.inl ((D.mem_outNbhdFinset).mpr ⟨hwA, u, huA, huw⟩))
  · by_cases hwB : w ∈ B
    · exact labelDetermines_mono Set.subset_union_right (hdet_in B hnsB w hwB)
    · exact labelDetermines_of_mem (Or.inr ((D.mem_outNbhdFinset).mpr ⟨hwB, u, huB, huw⟩))

/-! ## Unified `d`-ary Antimonotone Family (`d = 2` gives `G_ls2`, `d = 3` gives `G_ls3`) -/

/-- The `t`-th vertebra `V_d(t) = (d^(t + 1) - 1) / (d - 1)` of the `d`-ary antimonotone scheme
(`d = 2`: `2^(t+1) - 1`, `main.tex:706`; `d = 3`: `(3^(t+1) - 1) / 2`, `main.tex:758`). -/
@[expose] def vertebra (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => d * vertebra d t + 1

/-- Base case `V_d(0) = 1`. -/
theorem vertebra_zero (d : ℕ) : vertebra d 0 = 1 :=
  rfl

/-- Recurrence `V_d(t + 1) = d * V_d(t) + 1`. -/
theorem vertebra_succ (d t : ℕ) : vertebra d (t + 1) = d * vertebra d t + 1 :=
  rfl

/-- Explicit closed form `(d - 1) * vertebra d t + 1 = d ^ (t + 1)`. -/
theorem vertebra_closed_form {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    (d - 1) * vertebra d t + 1 = d ^ (t + 1) := by
  induction t with
  | zero => simp [vertebra]; omega
  | succ t ih =>
    have hmul : (d - 1) * (d * vertebra d t + 1) + 1 = d * ((d - 1) * vertebra d t + 1) := by
      have : d = (d - 1) + 1 := by omega
      zify [show 1 ≤ d by omega]
      ring
    rw [vertebra, hmul, ih, ← pow_succ']

/-- Every vertebra is positive (`1 ≤ V_d(t)`). -/
theorem vertebra_pos (d t : ℕ) : 1 ≤ vertebra d t := by
  cases t <;> simp [vertebra]

/-- Vertebrae `V_d(t)` are strictly increasing in `t` for `d ≥ 2`. -/
theorem vertebra_strictMono {d : ℕ} (hd : 2 ≤ d) : StrictMono (vertebra d) :=
  strictMono_nat_of_lt_succ fun t => by
    have h1 := vertebra_pos d t
    simp only [vertebra]
    nlinarith

/-- Closed form `V_2(t) = 2^(t + 1) - 1`. -/
theorem vertebra_two (t : ℕ) : vertebra 2 t = 2 ^ (t + 1) - 1 := by
  have h := vertebra_closed_form (d := 2) le_rfl t
  omega

/-- Closed form `V_3(t) = (3^(t + 1) - 1) / 2`. -/
theorem vertebra_three (t : ℕ) : vertebra 3 t = (3 ^ (t + 1) - 1) / 2 := by
  have h := vertebra_closed_form (d := 3) (by decide) t
  omega

/-- Generation `gen_d(n)` of `n ≥ 1`: the smallest `t` with `n ≤ vertebra d t`. -/
def genOf (d : ℕ) (_hd : 2 ≤ d) (n : ℕ) : ℕ :=
  let S := (Finset.range (n + 1)).filter fun t => n ≤ vertebra d t
  if hne : S.Nonempty then S.min' hne else 0

private theorem le_vertebra_self {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : n ≤ vertebra d n := by
  induction n with
  | zero => simp [vertebra]
  | succ k ih =>
    simp only [vertebra]
    have h1 : 1 ≤ d := le_trans (by decide) hd
    exact Nat.add_le_add_right (le_trans (by omega : k ≤ 1 * k) (Nat.mul_le_mul h1 ih)) 1

/-- Characteristic bounds of `genOf d hd n`: `n ≤ V_d(gen)` and either `gen = 0` or
`V_d(gen - 1) < n`. -/
theorem genOf_spec {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (_hn : 1 ≤ n) :
    n ≤ vertebra d (genOf d hd n) ∧
      (genOf d hd n = 0 ∨ vertebra d (genOf d hd n - 1) < n) := by
  let S := (Finset.range (n + 1)).filter fun t => n ≤ vertebra d t
  have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_vertebra_self hd n⟩
  have hne : S.Nonempty := ⟨n, hnS⟩
  have hval : genOf d hd n = S.min' hne := by simp [genOf, S, hne]
  rw [hval]
  have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
  refine ⟨(Finset.mem_filter.mp hmin_mem).2, ?_⟩
  by_cases h0 : S.min' hne = 0
  · exact Or.inl h0
  · right
    by_contra hle
    push Not at hle
    have hlt_range : S.min' hne - 1 < n + 1 := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hmin_mem).1
      omega
    have hmem' : S.min' hne - 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_range, hle⟩
    have hle_min := Finset.min'_le S _ hmem'
    omega

/-- Uniqueness of generation `genOf d hd n` from the vertebra interval bounds. -/
theorem genOf_eq_of_bounds {d : ℕ} (hd : 2 ≤ d) {n t : ℕ}
    (hlo : t = 0 ∨ vertebra d (t - 1) < n) (hhi : n ≤ vertebra d t) (hn : 1 ≤ n) :
    genOf d hd n = t := by
  obtain ⟨h1, h2⟩ := genOf_spec hd hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hlo with rfl | hlo
    · omega
    · have hle : genOf d hd n ≤ t - 1 := by omega
      have := (vertebra_strictMono hd).monotone hle
      omega
  · rcases h2 with h0 | h2
    · omega
    · have hle : t ≤ genOf d hd n - 1 := by omega
      have := (vertebra_strictMono hd).monotone hle
      omega

/-- Exact match between `genOf 2` and `Nat.log 2 n` (`main.tex:706`). -/
theorem genOf_two_eq_log {n : ℕ} (hn : 1 ≤ n) :
    genOf 2 le_rfl n = Nat.log 2 n := by
  apply genOf_eq_of_bounds le_rfl _ _ hn
  · by_cases h0 : Nat.log 2 n = 0
    · exact Or.inl h0
    · right
      rw [vertebra_two]
      have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have heq : Nat.log 2 n - 1 + 1 = Nat.log 2 n := by omega
      rw [heq]
      omega
  · rw [vertebra_two]
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    omega

/-- Exact match between `genOf 3` and `Nat.log 3 (2 * n)` (`main.tex:758`). -/
theorem genOf_three_eq_log {n : ℕ} (hn : 1 ≤ n) :
    genOf 3 (by decide) n = Nat.log 3 (2 * n) := by
  apply genOf_eq_of_bounds (by decide) _ _ hn
  · by_cases h0 : Nat.log 3 (2 * n) = 0
    · exact Or.inl h0
    · right
      rw [vertebra_three]
      have hpow : 3 ^ Nat.log 3 (2 * n) ≤ 2 * n := Nat.pow_log_le_self 3 (by omega)
      have heq : Nat.log 3 (2 * n) - 1 + 1 = Nat.log 3 (2 * n) := by omega
      rw [heq]
      omega
  · rw [vertebra_three]
    have hlt : 2 * n < 3 ^ (Nat.log 3 (2 * n) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (2 * n)
    omega

/-- Auxiliary order function `orderFun d hd n` (`g(n)` for `d = 2`, `h(n)` for `d = 3`). -/
def orderFun (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : ℕ :=
  if _h1 : 1 ≤ n then
    let t := genOf d hd n
    if n = vertebra d t then
      t + 1
    else
      orderFun d hd (n - vertebra d (t - 1))
  else
    1
termination_by n
decreasing_by
  have ⟨hhi, hlo⟩ := genOf_spec hd _h1
  have hpos : 1 ≤ vertebra d (genOf d hd n - 1) := vertebra_pos d _
  rcases hlo with h0 | hlo
  · have : n ≤ 1 := by simpa [h0, vertebra] using hhi
    have : n = vertebra d (genOf d hd n) := by simp [h0, vertebra]; omega
    contradiction
  · omega

/-- Unified repaired `d`-ary antimonotone jump function `f_d(n)` (`f_2` for `d = 2`,
`f_3` for `d = 3`). -/
def antimonoJump (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : ℕ :=
  if n ≤ 1 then
    1
  else
    let t := genOf d hd n
    if n = vertebra d t then
      vertebra d (t - 1)
    else
      n - vertebra d (orderFun d hd n - 1)

/-- Recursive unfolding equation for `orderFun` on `1 ≤ n`. -/
theorem orderFun_eq {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    orderFun d hd n =
      if n = vertebra d (genOf d hd n) then
        genOf d hd n + 1
      else
        orderFun d hd (n - vertebra d (genOf d hd n - 1)) := by
  rw [orderFun]
  simp [hn]

/-- At a vertebra `V_d(t + 1)`, `antimonoJump` jumps to the previous vertebra `V_d(t)`. -/
theorem antimonoJump_vertebra {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    antimonoJump d hd (vertebra d (t + 1)) = vertebra d t := by
  have hgt1 : 1 < vertebra d (t + 1) := by
    have := vertebra_strictMono hd (Nat.zero_lt_succ t)
    simpa [vertebra] using this
  have hgen : genOf d hd (vertebra d (t + 1)) = t + 1 :=
    genOf_eq_of_bounds hd (Or.inr (vertebra_strictMono hd (Nat.lt_succ_self t))) le_rfl (by omega)
  unfold antimonoJump
  have hnotle : ¬ vertebra d (t + 1) ≤ 1 := by omega
  simp [hnotle, hgen]

/-- `orderFun` on a vertebra `V_d(t)` equals `t + 1`. -/
theorem orderFun_vertebra {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    orderFun d hd (vertebra d t) = t + 1 := by
  have hpos := vertebra_pos d t
  have hgen : genOf d hd (vertebra d t) = t := by
    apply genOf_eq_of_bounds hd _ le_rfl hpos
    cases t with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (vertebra_strictMono hd (Nat.lt_succ_self k))
  rw [orderFun]
  simp [hpos, hgen]

/-- Shift invariance of `orderFun` across copies `q * V_d(t) + x` (`1 ≤ q < d`,
`1 ≤ x ≤ V_d(t)`). -/
theorem orderFun_shift {d : ℕ} (hd : 2 ≤ d) (t q x : ℕ)
    (hq1 : 1 ≤ q) (hq2 : q < d) (hx1 : 1 ≤ x) (hx2 : x ≤ vertebra d t) :
    orderFun d hd (q * vertebra d t + x) = orderFun d hd x := by
  induction q with
  | zero => omega
  | succ r ih =>
    have hVpos := vertebra_pos d t
    have hlo : vertebra d t < (r + 1) * vertebra d t + x := by nlinarith
    have hhi : (r + 1) * vertebra d t + x < vertebra d (t + 1) := by
      simp only [vertebra]
      have : (r + 1) * vertebra d t + x ≤ (d - 1) * vertebra d t + vertebra d t := by
        have hle : r + 1 ≤ d - 1 := by omega
        nlinarith
      have : (d - 1) * vertebra d t + vertebra d t = d * vertebra d t := by
        have : d = (d - 1) + 1 := by omega
        nlinarith
      omega
    have hgen : genOf d hd ((r + 1) * vertebra d t + x) = t + 1 :=
      genOf_eq_of_bounds hd (Or.inr hlo) (le_of_lt hhi) (by omega)
    rw [orderFun]
    have hpos : 1 ≤ (r + 1) * vertebra d t + x := by omega
    have hne : (r + 1) * vertebra d t + x ≠ vertebra d (t + 1) := ne_of_lt hhi
    simp only [hpos, ↓reduceDIte, hgen, hne, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : (r + 1) * vertebra d t + x - vertebra d t = r * vertebra d t + x := by
      rw [add_mul, one_mul]; omega
    rw [hsub]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · exact ih (by omega) (by omega)

/-- Every `x` satisfies `1 ≤ orderFun d hd x` and `vertebra d (orderFun d hd x - 1) ≤ x`. -/
theorem orderFun_bounds {d : ℕ} (hd : 2 ≤ d) {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ orderFun d hd x ∧ vertebra d (orderFun d hd x - 1) ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [orderFun]
    simp only [hx, ↓reduceDIte]
    split_ifs with hEq
    · refine ⟨by omega, ?_⟩
      simp only [Nat.add_sub_cancel]
      exact le_of_eq hEq.symm
    · have ⟨hhi, hlo⟩ := genOf_spec hd hx
      rcases hlo with h0 | hlo
      · have : x ≤ 1 := by simpa [h0, vertebra] using hhi
        have : x = vertebra d (genOf d hd x) := by simp [h0, vertebra]; omega
        exact (hEq this).elim
      · have hposV := vertebra_pos d (genOf d hd x - 1)
        have ⟨h1, h2⟩ := ih (x - vertebra d (genOf d hd x - 1)) (by omega) (by omega)
        exact ⟨h1, le_trans h2 (Nat.sub_le _ _)⟩

/-- `orderFun d hd x` equals `t + 1` iff `x` is the vertebra `V_d(t)` (within `1 ≤ x ≤ V_d(t)`). -/
theorem orderFun_eq_of_spine {d : ℕ} (hd : 2 ≤ d) {x : ℕ} (hx : 1 ≤ x) :
    vertebra d (orderFun d hd x - 1) = x ↔ ∃ j, x = vertebra d j := by
  constructor
  · intro heq; exact ⟨orderFun d hd x - 1, heq.symm⟩
  · rintro ⟨j, rfl⟩
    rw [orderFun_vertebra hd j]
    simp

/-- **Recursive shift identity (spine case, `main.tex:717, 764`)**:
In copy `q` (`1 ≤ q < d`), every shifted spine vertex `q * V_d(t) + V_d(j)` (`V_d(j) ≤ V_d(t)`)
jumps directly to the copy base `q * V_d(t)`. -/
theorem antimonoJump_shift_spine {d : ℕ} (hd : 2 ≤ d) (t q x : ℕ)
    (hq1 : 1 ≤ q) (hq2 : q < d) (hx1 : 1 ≤ x) (hx2 : x ≤ vertebra d t)
    (hspine : ∃ j, x = vertebra d j) :
    antimonoJump d hd (q * vertebra d t + x) = q * vertebra d t := by
  have hVpos := vertebra_pos d t
  have hlo : vertebra d t < q * vertebra d t + x := by nlinarith
  have hhi : q * vertebra d t + x < vertebra d (t + 1) := by
    simp only [vertebra]
    have hqle : q ≤ d - 1 := by omega
    have h1 : q * vertebra d t + x ≤ (d - 1) * vertebra d t + vertebra d t := by nlinarith
    have h2 : (d - 1) * vertebra d t + vertebra d t = d * vertebra d t := by
      have : d = (d - 1) + 1 := by omega
      nlinarith
    omega
  have hgen : genOf d hd (q * vertebra d t + x) = t + 1 :=
    genOf_eq_of_bounds hd (Or.inr hlo) (le_of_lt hhi) (by omega)
  have hnotle : ¬ q * vertebra d t + x ≤ 1 := by omega
  have hneV : q * vertebra d t + x ≠ vertebra d (t + 1) := ne_of_lt hhi
  have hord := orderFun_shift hd t q x hq1 hq2 hx1 hx2
  have heq := (orderFun_eq_of_spine hd hx1).mpr hspine
  unfold antimonoJump
  simp only [hnotle, ↓reduceIte, hgen, hneV, hord, heq]
  omega

/-- **Recursive shift identity (non-spine case, `main.tex:717, 764`)**:
In copy `q` (`1 ≤ q < d`), every non-spine vertex `q * V_d(t) + x` (`1 ≤ x ≤ V_d(t)`)
jumps to `q * V_d(t) + antimonoJump d hd x`. -/
theorem antimonoJump_shift_nonspine {d : ℕ} (hd : 2 ≤ d) (t q x : ℕ)
    (hq1 : 1 ≤ q) (hq2 : q < d) (hx1 : 1 ≤ x) (hx2 : x ≤ vertebra d t)
    (hnon : ¬ ∃ j, x = vertebra d j) :
    antimonoJump d hd (q * vertebra d t + x) = q * vertebra d t + antimonoJump d hd x := by
  have hVpos := vertebra_pos d t
  have hlo : vertebra d t < q * vertebra d t + x := by nlinarith
  have hhi : q * vertebra d t + x < vertebra d (t + 1) := by
    simp only [vertebra]
    have hqle : q ≤ d - 1 := by omega
    have h1 : q * vertebra d t + x ≤ (d - 1) * vertebra d t + vertebra d t := by nlinarith
    have h2 : (d - 1) * vertebra d t + vertebra d t = d * vertebra d t := by
      have : d = (d - 1) + 1 := by omega
      nlinarith
    omega
  have hgen : genOf d hd (q * vertebra d t + x) = t + 1 :=
    genOf_eq_of_bounds hd (Or.inr hlo) (le_of_lt hhi) (by omega)
  have hnotle : ¬ q * vertebra d t + x ≤ 1 := by omega
  have hneV : q * vertebra d t + x ≠ vertebra d (t + 1) := ne_of_lt hhi
  have hord := orderFun_shift hd t q x hq1 hq2 hx1 hx2
  have hord_le : vertebra d (orderFun d hd x - 1) ≤ x := (orderFun_bounds hd hx1).2
  have hx_notle1 : ¬ x ≤ 1 := by
    intro hle1; exact hnon ⟨0, by simp [vertebra]; omega⟩
  have hx_neV : x ≠ vertebra d (genOf d hd x) := fun heq => hnon ⟨genOf d hd x, heq⟩
  unfold antimonoJump
  simp only [hnotle, ↓reduceIte, hgen, hneV, hord, hx_notle1, hx_neV]
  omega

/-- No edge from `m > V_d(t)` ever jumps strictly below `V_d(t)`. -/
theorem antimonoJump_no_cross_vertebra {d : ℕ} (hd : 2 ≤ d) (t m : ℕ)
    (hm : vertebra d t < m) :
    vertebra d t ≤ antimonoJump d hd m := by
  have hm1 : 1 ≤ m := by have := vertebra_pos d t; omega
  obtain ⟨hhi, hlo⟩ := genOf_spec hd hm1
  set g := genOf d hd m
  have hg_gt : t < g := by
    by_contra hle
    push Not at hle
    have := (vertebra_strictMono hd).monotone hle
    omega
  have hV_le : vertebra d t ≤ vertebra d (g - 1) :=
    (vertebra_strictMono hd).monotone (by omega)
  by_cases hEq : m = vertebra d g
  · have hg_eq : g = (g - 1) + 1 := by omega
    rw [hEq, hg_eq, antimonoJump_vertebra hd (g - 1)]
    exact hV_le
  · have hm_lt : m < vertebra d g := Nat.lt_of_le_of_ne hhi hEq
    have hm_gt_prev : vertebra d (g - 1) < m := by
      rcases hlo with h0 | hlo
      · omega
      · exact hlo
    set V := vertebra d (g - 1)
    have hVpos : 1 ≤ V := vertebra_pos d (g - 1)
    have hg_eq : g = (g - 1) + 1 := by omega
    have hVg : vertebra d g = d * V + 1 := by rw [hg_eq]; rfl
    set q := (m - 1) / V
    set x := (m - 1) % V + 1
    have hmx : m = q * V + x := by
      have hdiv : V * q + (m - 1) % V = m - 1 := Nat.div_add_mod (m - 1) V
      have hcomm : q * V = V * q := mul_comm q V
      omega
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hVpos).mpr (by omega)
    have hq2 : q < d := (Nat.div_lt_iff_lt_mul hVpos).mpr (by rw [hVg] at hm_lt; omega)
    have hx1 : 1 ≤ x := by omega
    have hx2 : x ≤ V := by
      have := Nat.mod_lt (m - 1) hVpos
      omega
    rw [hmx]
    by_cases hsp : ∃ j, x = vertebra d j
    · rw [antimonoJump_shift_spine hd (g - 1) q x hq1 hq2 hx1 hx2 hsp]
      exact le_trans hV_le (by nlinarith)
    · rw [antimonoJump_shift_nonspine hd (g - 1) q x hq1 hq2 hx1 hx2 hsp]
      exact le_trans hV_le (by nlinarith)

/-- Every `d`-ary antimonotone jump function `antimonoJump d hd` satisfies `IsLaminarJump`! -/
theorem antimonoJump_isLaminar {d : ℕ} (hd : 2 ≤ d) :
    IsLaminarJump (antimonoJump d hd) := by
  have hbounds : ∀ n, 2 ≤ n → 1 ≤ antimonoJump d hd n ∧ antimonoJump d hd n < n := by
    intro n hn
    have hnotle : ¬ n ≤ 1 := by omega
    unfold antimonoJump
    simp only [hnotle, ↓reduceIte]
    split_ifs with hEq
    · have ⟨_, hlo⟩ := genOf_spec hd (by omega : 1 ≤ n)
      refine ⟨vertebra_pos d _, ?_⟩
      rcases hlo with h0 | hlo
      · simp [h0, vertebra] at hEq; omega
      · exact hlo
    · have ⟨_, h2⟩ := orderFun_bounds hd (by omega : 1 ≤ n)
      have hVpos := vertebra_pos d (orderFun d hd n - 1)
      have hltV : vertebra d (orderFun d hd n - 1) < n := by
        by_contra hge
        have heq : vertebra d (orderFun d hd n - 1) = n := le_antisymm h2 (le_of_not_gt hge)
        obtain ⟨j, rfl⟩ := (orderFun_eq_of_spine hd (by omega : 1 ≤ n)).mp heq
        have hgj : genOf d hd (vertebra d j) = j := by
          apply genOf_eq_of_bounds hd _ le_rfl (vertebra_pos d j)
          cases j with
          | zero => exact Or.inl rfl
          | succ k => exact Or.inr (vertebra_strictMono hd (Nat.lt_succ_self k))
        rw [hgj] at hEq
        exact hEq rfl
      omega
  refine ⟨hbounds, ?_⟩
  suffices hrec : ∀ t a b, 2 ≤ a → a < b → b ≤ vertebra d t →
      antimonoJump d hd b < a → antimonoJump d hd b ≤ antimonoJump d hd a by
    intro a b ha hab hfb
    exact hrec b a b ha hab (le_vertebra_self hd b) hfb
  intro t
  induction t with
  | zero =>
    intro a b ha hab hb
    simp [vertebra] at hb; omega
  | succ t ih =>
    intro a b ha hab hb hfb
    set V := vertebra d t
    have hVpos : 1 ≤ V := vertebra_pos d t
    have hVt1 : vertebra d (t + 1) = d * V + 1 := rfl
    by_cases hb_top : b = d * V + 1
    · subst hb_top
      have hjb : antimonoJump d hd (d * V + 1) = V := antimonoJump_vertebra hd t
      rw [hjb] at hfb ⊢
      exact antimonoJump_no_cross_vertebra hd t a hfb
    · by_cases hb_le : b ≤ V
      · exact ih a b ha hab hb_le hfb
      · set q := (b - 1) / V
        set y := (b - 1) % V + 1
        have hby : b = q * V + y := by
          have hdiv : V * q + (b - 1) % V = b - 1 := Nat.div_add_mod (b - 1) V
          have hcomm : q * V = V * q := mul_comm q V
          omega
        have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hVpos).mpr (by omega)
        have hq2 : q < d := (Nat.div_lt_iff_lt_mul hVpos).mpr (by omega)
        have hy1 : 1 ≤ y := by omega
        have hy2 : y ≤ V := by have := Nat.mod_lt (b - 1) hVpos; omega
        have hjb_ge : q * V ≤ antimonoJump d hd b := by
          rw [hby]
          by_cases hsp : ∃ j, y = vertebra d j
          · rw [antimonoJump_shift_spine hd t q y hq1 hq2 hy1 hy2 hsp]
          · rw [antimonoJump_shift_nonspine hd t q y hq1 hq2 hy1 hy2 hsp]
            exact Nat.le_add_right _ _
        have ha_gt : q * V < a := lt_of_le_of_lt hjb_ge hfb
        set x := a - q * V
        have hax : a = q * V + x := by omega
        have hx1 : 1 ≤ x := by omega
        have hxy : x < y := by omega
        have hx2 : x ≤ V := by omega
        have hja_ge : q * V ≤ antimonoJump d hd a := by
          rw [hax]
          by_cases hsp : ∃ j, x = vertebra d j
          · rw [antimonoJump_shift_spine hd t q x hq1 hq2 hx1 hx2 hsp]
          · rw [antimonoJump_shift_nonspine hd t q x hq1 hq2 hx1 hx2 hsp]
            exact Nat.le_add_right _ _
        by_cases hy_sp : ∃ j, y = vertebra d j
        · rw [hby, antimonoJump_shift_spine hd t q y hq1 hq2 hy1 hy2 hy_sp]
          exact hja_ge
        · rw [hby, antimonoJump_shift_nonspine hd t q y hq1 hq2 hy1 hy2 hy_sp] at hfb ⊢
          by_cases hx_sp : ∃ j, x = vertebra d j
          · rw [hax, antimonoJump_shift_spine hd t q x hq1 hq2 hx1 hx2 hx_sp]
            exfalso
            have hfy_lt_x : antimonoJump d hd y < x := by
              change q * V + antimonoJump d hd y < a at hfb; omega
            obtain ⟨j, hj⟩ := hx_sp
            rw [hj] at hxy hfy_lt_x
            have hnc := antimonoJump_no_cross_vertebra hd j y hxy
            omega
          · rw [hax, antimonoJump_shift_nonspine hd t q x hq1 hq2 hx1 hx2 hx_sp]
            have hx2' : 2 ≤ x := by
              by_contra hlt2; exact hx_sp ⟨0, by simp [vertebra]; omega⟩
            have hfy_lt_x : antimonoJump d hd y < x := by
              change q * V + antimonoJump d hd y < a at hfb; omega
            have hih := ih x y hx2' hxy hy2 hfy_lt_x
            exact Nat.add_le_add_left hih _

/-! ## Certificate Pool and Digest Pool for Unified `d`-ary Schemes -/

/-- Certificate pool vertices (indices in `ℕ`) for `n ≥ 1` in the `d`-ary antimonotone scheme:
for `n = 1`, `{1}`; for generation `t ≥ 1`, the union of greedy paths `V_t → n`, `n → V_{t-1}`,
and `V_{t-1} → 1` (`main.tex:715, 758`). -/
@[expose] def antimonoPoolIdx (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Finset ℕ :=
  if genOf d hd n = 0 then
    {1}
  else
    (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 n
        (vertebra d (genOf d hd n))).toFinset ∪
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
        (vertebra d (genOf d hd n - 1)) n).toFinset ∪
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 1
        (vertebra d (genOf d hd n - 1))).toFinset

/-- Characterization of `antimonoPoolIdx` at positive generation (`genOf d hd n ≠ 0`). -/
theorem antimonoPoolIdx_of_pos {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hg : genOf d hd n ≠ 0) :
    antimonoPoolIdx d hd n =
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 n
          (vertebra d (genOf d hd n))).toFinset ∪
        (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
          (vertebra d (genOf d hd n - 1)) n).toFinset ∪
        (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 1
          (vertebra d (genOf d hd n - 1))).toFinset := by
  simp [antimonoPoolIdx, hg]

/-- Certificate pool as a `Finset LinVertex`. -/
@[expose] def antimonoCertPool (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Finset LinVertex :=
  (antimonoPoolIdx d hd n).image LinVertex.node

/-- Digest pool vertices (shortest path from `p_n` to the previous vertebra `V_{t-1}`,
`main.tex:736, 762`). -/
@[expose] def antimonoDigestPool (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Finset LinVertex :=
  if genOf d hd n = 0 then
    {LinVertex.node 1}
  else
    ((laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (vertebra d (genOf d hd n - 1)) n).map LinVertex.node).toFinset

/-- Characterization of `antimonoDigestPool` at positive generation (`genOf d hd n ≠ 0`). -/
theorem antimonoDigestPool_of_pos {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hg : genOf d hd n ≠ 0) :
    antimonoDigestPool d hd n =
      ((laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
        (vertebra d (genOf d hd n - 1)) n).map LinVertex.node).toFinset := by
  simp [antimonoDigestPool, hg]

/-- Every `d`-ary certificate pool is a valid `IsCertificatePool` (`main.tex:715, 758`). -/
theorem antimono_certPool_valid {d : ℕ} (hd : 2 ≤ d) :
    IsCertificatePool (mkLaminarGraph (antimonoJump d hd) (antimonoJump_isLaminar hd).1).toTPAG
      (antimonoCertPool d hd) := by
  set f := antimonoJump d hd
  have hlam := antimonoJump_isLaminar hd
  set hf := hlam.1
  intro len_s len_t hs hlt
  change LabelDeterminesSet (laminarDAG f hf).graph _ _
  refine labelDetermines_outNbhd_of_subset_union (laminarDAG f hf) ?_ ?_ ?_
  · -- Show `laminarCertList f hf len_s len_t ⊆ antimonoPoolIdx len_s ∪ antimonoPoolIdx len_t`.
    intro v hv
    rw [LinkingSchemeGraph.toTPAG_certificateVertices] at hv
    simp only [mkLaminarGraph, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w, hw_cert, rfl⟩ := hv
    have hw_path : w ∈ laminarPath f hf len_s len_t := List.mem_of_mem_dropLast hw_cert
    have ⟨hws, hwt⟩ := (laminarPath_props f hf hs (le_of_lt hlt)).2.2.2.1 w hw_cert
    simp only [Finset.mem_union, antimonoCertPool, Finset.mem_image]
    suffices hidx : w ∈ antimonoPoolIdx d hd len_s ∨ w ∈ antimonoPoolIdx d hd len_t by
      rcases hidx with h1 | h2
      · exact Or.inl ⟨w, h1, rfl⟩
      · exact Or.inr ⟨w, h2, rfl⟩
    set ts := genOf d hd len_s
    set tt := genOf d hd len_t
    have hts_le_tt : ts ≤ tt := by
      have ⟨ht_hi, _⟩ := genOf_spec hd (by omega : 1 ≤ len_t)
      have ⟨_, hs_lo⟩ := genOf_spec hd hs
      by_contra hgt
      push Not at hgt
      have h1 : vertebra d (genOf d hd len_t) ≤ vertebra d (genOf d hd len_s - 1) :=
        (vertebra_strictMono hd).monotone (by omega)
      rcases hs_lo with h0 | hs_lo
      · omega
      · omega
    have hpath_to_1_sub : ∀ m, 1 ≤ m →
        ∀ x ∈ laminarPath f hf 1 m, x ∈ antimonoPoolIdx d hd m := by
      intro m hm x hx
      unfold antimonoPoolIdx
      split_ifs with h0
      · have hm1 : m = 1 := by
          have ⟨hhi, _⟩ := genOf_spec hd hm
          simp [h0, vertebra] at hhi; omega
        subst hm1
        rw [laminarPath_eq_singleton] at hx
        simpa using hx
      · have ⟨_, hlo⟩ := genOf_spec hd hm
        have hVm : vertebra d (genOf d hd m - 1) ≤ m := by
          rcases hlo with h0' | hlo
          · exact (h0 h0').elim
          · exact le_of_lt hlo
        have hbar : ∀ a, vertebra d (genOf d hd m - 1) < a → a ≤ m →
            vertebra d (genOf d hd m - 1) ≤ f a :=
          fun a ha _ => antimonoJump_no_cross_vertebra hd _ a ha
        rcases laminarPath_split_of_barrier f hf le_rfl (vertebra_pos d _) hVm hbar x hx with
          hL | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hL))
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hR)
    by_cases hsame : ts = tt
    · -- Same generation `ts = tt ≥ 1`.
      have htt_pos : tt ≠ 0 := by
        intro h0
        have ⟨ht_hi, _⟩ := genOf_spec hd (by omega : 1 ≤ len_t)
        simp [tt, h0, vertebra] at ht_hi; omega
      have hVt_ge : len_t ≤ vertebra d tt := (genOf_spec hd (by omega : 1 ≤ len_t)).1
      -- Show `w ∈ laminarPath f hf 1 len_t ∨ w ∈ laminarPath f hf len_s (vertebra d ts)`.
      have hkey : ∀ m, len_s ≤ m → m ≤ len_t → ∀ z ∈ laminarPath f hf len_s m,
          z ∈ laminarPath f hf 1 m ∨ z ∈ laminarPath f hf len_s (vertebra d ts) := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hsm hmt z hz
          by_cases hEq : len_s = m
          · subst hEq
            rw [laminarPath_eq_singleton] at hz
            simp only [List.mem_singleton] at hz
            subst hz
            left
            exact List.mem_of_head? (laminarPath_props f hf le_rfl hs).1
          · have hlt_sm : len_s < m := Nat.lt_of_le_of_ne hsm hEq
            by_cases hfm : len_s ≤ f m
            · have hstep_s : laminarStep f len_s m = f m := by unfold laminarStep; simp [hfm]
              have hstep_1 : laminarStep f 1 m = f m := by
                unfold laminarStep; simp [le_trans hs hfm]
              rw [laminarPath_eq_cons f hf hs hlt_sm, hstep_s] at hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · left; exact List.mem_of_head? (laminarPath_props f hf le_rfl (by omega)).1
              · have hfm_lt : f m < m := (hf m (by omega)).2
                rcases ih (f m) hfm_lt hfm (le_trans (le_of_lt hfm_lt) hmt) z hz' with hL | hR
                · left
                  rw [laminarPath_eq_cons f hf le_rfl (by omega), hstep_1]
                  exact List.mem_cons_of_mem m hL
                · exact Or.inr hR
            · push Not at hfm
              -- `f m < len_s < m ≤ vertebra d ts`: by `barrier_mem_laminarPath`, `m` lies on
              -- `laminarPath f hf len_s (vertebra d ts)`!
              have hm_mem : m ∈ laminarPath f hf len_s (vertebra d ts) :=
                barrier_mem_laminarPath hlam hs hlt_sm (le_trans hmt (hsame ▸ hVt_ge)) hfm
              exact Or.inr (laminarPath_subset_of_mem f hf hs
                (le_trans (le_of_lt hlt) (hsame ▸ hVt_ge)) hm_mem z hz)
      rcases hkey len_t (le_of_lt hlt) le_rfl w hw_path with hL | hR
      · exact Or.inr (hpath_to_1_sub len_t (by omega) w hL)
      · left
        unfold antimonoPoolIdx
        have hts_ne : ts ≠ 0 := hsame ▸ htt_pos
        simp only [ts, hts_ne, ↓reduceIte]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hR))
    · -- Different generations `ts < tt`, so `len_s ≤ vertebra d ts < len_t`.
      have hVts_lt : vertebra d ts < len_t := by
        have ⟨_, ht_lo⟩ := genOf_spec hd (by omega : 1 ≤ len_t)
        rcases ht_lo with h0 | ht_lo
        · omega
        · exact lt_of_le_of_lt ((vertebra_strictMono hd).monotone (by omega)) ht_lo
      have hbar : ∀ a, vertebra d ts < a → a ≤ len_t → vertebra d ts ≤ f a :=
        fun a ha _ => antimonoJump_no_cross_vertebra hd ts a ha
      have hVs_ge : len_s ≤ vertebra d ts := (genOf_spec hd hs).1
      rcases laminarPath_split_of_barrier f hf hs hVs_ge (le_of_lt hVts_lt) hbar w hw_path with
        hL | hR
      · -- `w ∈ laminarPath f hf (vertebra d ts) len_t ⊆ laminarPath f hf 1 len_t`.
        right
        have hsub : ∀ m, vertebra d ts ≤ m → m ≤ len_t →
            ∀ x ∈ laminarPath f hf (vertebra d ts) m, x ∈ laminarPath f hf 1 m := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ih =>
            intro hle hm_le x hx
            by_cases hEq : vertebra d ts = m
            · subst hEq
              rw [laminarPath_eq_singleton] at hx
              simp only [List.mem_singleton] at hx
              subst hx
              exact List.mem_of_head? (laminarPath_props f hf le_rfl (vertebra_pos d ts)).1
            · have hltm : vertebra d ts < m := Nat.lt_of_le_of_ne hle hEq
              have hfm : vertebra d ts ≤ f m := hbar m hltm hm_le
              have hstep1 : laminarStep f (vertebra d ts) m = f m := by
                unfold laminarStep; simp [hfm]
              have hstep2 : laminarStep f 1 m = f m := by
                unfold laminarStep; simp [le_trans (vertebra_pos d ts) hfm]
              rw [laminarPath_eq_cons f hf (vertebra_pos d ts) hltm, hstep1] at hx
              rw [laminarPath_eq_cons f hf le_rfl (by have := vertebra_pos d ts; omega), hstep2]
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self ..
              · have hfm_lt : f m < m := (hf m (by have := vertebra_pos d ts; omega)).2
                exact List.mem_cons_of_mem m
                  (ih (f m) hfm_lt hfm (le_trans (le_of_lt hfm_lt) hm_le) x hx')
        exact hpath_to_1_sub len_t (by omega) w (hsub len_t (le_of_lt hVts_lt) le_rfl w hL)
      · left
        unfold antimonoPoolIdx
        by_cases hts0 : ts = 0
        · have hVs1 : vertebra d ts = 1 := by simp [hts0, vertebra]
          have hs1 : len_s = 1 := by omega
          rw [hVs1, hs1, laminarPath_eq_singleton] at hR
          simp only [List.mem_singleton] at hR
          omega
        · simp only [ts, hts0, ↓reduceIte]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hR))
  · intro w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    have hm1 : 1 ≤ m := by
      unfold antimonoPoolIdx at hm
      split_ifs at hm with h0
      · simp only [Finset.mem_singleton] at hm; omega
      · simp only [Finset.mem_union, List.mem_toFinset] at hm
        have ⟨hhi, hlo⟩ := genOf_spec hd hs
        rcases hm with (h1 | h2) | h3
        · have := (laminarPath_props f hf hs hhi).2.2.1 m h1; omega
        · have hVle : vertebra d (genOf d hd len_s - 1) ≤ len_s := by
            rcases hlo with h0' | hlo
            · exact (h0 h0').elim
            · exact le_of_lt hlo
          have := (laminarPath_props f hf (vertebra_pos d _) hVle).2.2.1 m h2
          have := vertebra_pos d (genOf d hd len_s - 1); omega
        · exact (laminarPath_props f hf le_rfl (vertebra_pos d _)).2.2.1 m h3 |>.1
    exact linExtension_node_not_isSink _ _ hm1
  · intro w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    have ht1 : 1 ≤ len_t := by omega
    have hm1 : 1 ≤ m := by
      unfold antimonoPoolIdx at hm
      split_ifs at hm with h0
      · simp only [Finset.mem_singleton] at hm; omega
      · simp only [Finset.mem_union, List.mem_toFinset] at hm
        have ⟨hhi, hlo⟩ := genOf_spec hd ht1
        rcases hm with (h1 | h2) | h3
        · have := (laminarPath_props f hf ht1 hhi).2.2.1 m h1; omega
        · have hVle : vertebra d (genOf d hd len_t - 1) ≤ len_t := by
            rcases hlo with h0' | hlo
            · exact (h0 h0').elim
            · exact le_of_lt hlo
          have := (laminarPath_props f hf (vertebra_pos d _) hVle).2.2.1 m h2
          have := vertebra_pos d (genOf d hd len_t - 1); omega
        · exact (laminarPath_props f hf le_rfl (vertebra_pos d _)).2.2.1 m h3 |>.1
    exact linExtension_node_not_isSink _ _ hm1

/-- Every `d`-ary digest pool (shortest path from `p_n` to the previous vertebra) is a valid
`IsDigestPool` (`main.tex:736, 762`). -/
theorem antimono_digestPool_valid {d : ℕ} (hd : 2 ≤ d) :
    IsDigestPool (mkLaminarGraph (antimonoJump d hd) (antimonoJump_isLaminar hd).1).toTPAG
      (antimonoDigestPool d hd) := by
  set f := antimonoJump d hd
  have hlam := antimonoJump_isLaminar hd
  set hf := hlam.1
  intro n hn
  have hfn_mem : LinVertex.node (f (n + 1)) ∈ antimonoDigestPool d hd n := by
    have ⟨_, hfn_lt⟩ := hf (n + 1) (by omega)
    have hfn_le : f (n + 1) ≤ n := by change f (n + 1) < n + 1 at hfn_lt; omega
    unfold antimonoDigestPool
    split_ifs with h0
    · have hn1 : n = 1 := by
        have ⟨hhi, _⟩ := genOf_spec hd hn
        simp [h0, vertebra] at hhi; omega
      subst hn1
      have : f 2 = 1 := by
        have h2 := hf 2 le_rfl
        change 1 ≤ f 2 ∧ f 2 < 2 at h2
        omega
      simp [this]
    · simp only [List.mem_toFinset, List.mem_map]
      refine ⟨f (n + 1), ?_, rfl⟩
      have ⟨_, hlo⟩ := genOf_spec hd hn
      have hVlt : vertebra d (genOf d hd n - 1) < n := by
        rcases hlo with h0' | hlo
        · exact (h0 h0').elim
        · exact hlo
      have hfn_ge : vertebra d (genOf d hd n - 1) ≤ f (n + 1) :=
        antimonoJump_no_cross_vertebra hd _ (n + 1) (by omega)
      exact jump_target_mem_laminarPath hlam (vertebra_pos d _) hfn_ge (Nat.lt_succ_self n) hfn_le
  have hn_mem : LinVertex.node n ∈ antimonoDigestPool d hd n := by
    unfold antimonoDigestPool
    split_ifs with h0
    · have hn1 : n = 1 := by
        have ⟨hhi, _⟩ := genOf_spec hd hn
        simp [h0, vertebra] at hhi; omega
      subst hn1; simp
    · simp only [List.mem_toFinset, List.mem_map]
      have ⟨_, hlo⟩ := genOf_spec hd hn
      have hVle : vertebra d (genOf d hd n - 1) ≤ n := by
        rcases hlo with h0' | hlo
        · exact (h0 h0').elim
        · exact le_of_lt hlo
      exact ⟨n, List.mem_of_head? (laminarPath_props f hf (vertebra_pos d _) hVle).1, rfl⟩
  have hdet_succ : LabelDetermines (laminarDAG f hf).graph
      ((antimonoDigestPool d hd n : Set LinVertex) ∪ {LinVertex.sink (n + 1)}) (.node (n + 1)) := by
    intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
    cases π with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases as with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact (linExtension_node_not_isSink _ _ (by omega) hs).elim
      | cons b bs =>
        have hab : b ∈ linExtensionOut (fun m => if 2 ≤ m then {f m} else ∅) (.node (n + 1)) :=
          List.IsChain.rel hchain
        have h2 : 2 ≤ n + 1 := by omega
        rw [linExtensionOut_of_two_le _ h2] at hab
        simp only [h2, ↓reduceIte, Finset.image_singleton,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.add_sub_cancel] at hab
        rcases hab with (rfl | rfl) | rfl
        · exact ⟨.sink (n + 1), List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inr rfl⟩
        · exact ⟨.node n, List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inl hn_mem⟩
        · exact ⟨.node (f (n + 1)), List.mem_cons_of_mem _ (List.mem_cons_self ..),
            Or.inl hfn_mem⟩
  refine ⟨hdet_succ, ?_⟩
  intro x hx
  simp only [Finset.mem_coe] at hx
  unfold antimonoDigestPool at hx
  split_ifs at hx with h0
  · have ⟨hhi, _⟩ := genOf_spec hd (by omega : 1 ≤ n + 1)
    simp [h0, vertebra] at hhi
    omega
  · simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    have ⟨_, hlo⟩ := genOf_spec hd (by omega : 1 ≤ n + 1)
    have hVlt : vertebra d (genOf d hd (n + 1) - 1) < n + 1 := by
      rcases hlo with h0' | hlo
      · exact (h0 h0').elim
      · exact hlo
    rw [laminarPath_eq_cons f hf (vertebra_pos d _) hVlt] at hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hdet_succ
    · -- `m` is on the tail from `laminarStep f V (n + 1) = f (n + 1)` to `V`!
      have hfn_ge : vertebra d (genOf d hd (n + 1) - 1) ≤ f (n + 1) :=
        antimonoJump_no_cross_vertebra hd _ (n + 1) hVlt
      have hstep_eq : laminarStep f (vertebra d (genOf d hd (n + 1) - 1)) (n + 1) = f (n + 1) := by
        unfold laminarStep; simp [hfn_ge]
      rw [hstep_eq] at hm'
      -- Show `LinVertex.node m ∈ antimonoDigestPool d hd n`!
      apply labelDetermines_of_mem
      left
      by_cases hnew : n = vertebra d (genOf d hd (n + 1) - 1)
      · have hfn_eq : f (n + 1) = n := by
          have hlt := (hf (n + 1) (by omega)).2
          change f (n + 1) < n + 1 at hlt
          omega
        rw [hfn_eq, ← hnew, laminarPath_eq_singleton] at hm'
        simp only [List.mem_singleton] at hm'
        subst hm'
        exact hn_mem
      · have hgen_eq : genOf d hd n = genOf d hd (n + 1) := by
          apply genOf_eq_of_bounds hd (Or.inr (by omega)) _ hn
          exact le_trans (Nat.le_succ n) (genOf_spec hd (by omega : 1 ≤ n + 1)).1
        have hgn_ne : genOf d hd n ≠ 0 := hgen_eq ▸ h0
        simp only [Finset.mem_coe]
        unfold antimonoDigestPool
        simp only [hgn_ne, ↓reduceIte, List.mem_toFinset, List.mem_map]
        refine ⟨m, ?_, rfl⟩
        rw [hgen_eq]
        have hfn_in : f (n + 1) ∈ laminarPath f hf (vertebra d (genOf d hd (n + 1) - 1)) n :=
          jump_target_mem_laminarPath hlam (vertebra_pos d _) hfn_ge (Nat.lt_succ_self n)
            (Nat.lt_succ_iff.mp (hf (n + 1) (by omega)).2)
        exact laminarPath_subset_of_mem f hf (vertebra_pos d _) (by omega) hfn_in m hm'

/-! ## Exact Positional Certificate Size Bounds (`5⌊log₂ n⌋ - 3` and `7⌊log₃(2n)⌋ - 4`) -/

/-- Every skip edge `(u, f u)` from any vertex `u ∈ antimonoPoolIdx d hd n` (`u ≥ 2`) stays inside
`antimonoPoolIdx d hd n` (`main.tex:723`). -/
theorem antimono_skip_stays_in_pool {d : ℕ} (hd : 2 ≤ d) {n u : ℕ} (hn : 1 ≤ n)
    (hu : u ∈ antimonoPoolIdx d hd n) (hu2 : 2 ≤ u) :
    antimonoJump d hd u ∈ antimonoPoolIdx d hd n := by
  set f := antimonoJump d hd
  have hlam := antimonoJump_isLaminar hd
  set hf := hlam.1
  unfold antimonoPoolIdx at hu ⊢
  split_ifs at hu ⊢ with h0
  · simp only [Finset.mem_singleton] at hu; omega
  · simp only [Finset.mem_union, List.mem_toFinset] at hu ⊢
    set t := genOf d hd n
    have ⟨hhi, hlo⟩ := genOf_spec hd hn
    have hVlt : vertebra d (t - 1) < n := by
      rcases hlo with h0' | hlo
      · exact (h0 h0').elim
      · exact hlo
    rcases hu with (h1 | h2) | h3
    · -- `u ∈ laminarPath f hf n (vertebra d t)`
      have ⟨hnu, _⟩ := (laminarPath_props f hf hn hhi).2.2.1 u h1
      by_cases hu_eq : u = n
      · rw [hu_eq]
        have hfn_ge : vertebra d (t - 1) ≤ f n := antimonoJump_no_cross_vertebra hd (t - 1) n hVlt
        have hstep : laminarStep f (vertebra d (t - 1)) n = f n := by
          unfold laminarStep; simp [hfn_ge]
        left; right
        rw [laminarPath_eq_cons f hf (vertebra_pos d _) hVlt, hstep]
        exact List.mem_cons_of_mem n
          (List.mem_of_head? (laminarPath_props f hf (vertebra_pos d _) hfn_ge).1)
      · have hnu_lt : n < u := Nat.lt_of_le_of_ne hnu (Ne.symm hu_eq)
        by_cases hfu : n ≤ f u
        · left; left
          have hstep : laminarStep f n u = f u := by unfold laminarStep; simp [hfu]
          have hmem_u := laminarPath_subset_of_mem f hf hn hhi h1
          apply hmem_u
          rw [laminarPath_eq_cons f hf hn hnu_lt, hstep]
          exact List.mem_cons_of_mem u (List.mem_of_head? (laminarPath_props f hf hn hfu).1)
        · push Not at hfu
          left; right
          have hfu_ge : vertebra d (t - 1) ≤ f u :=
            antimonoJump_no_cross_vertebra hd (t - 1) u (lt_trans hVlt hnu_lt)
          exact jump_target_mem_laminarPath hlam (vertebra_pos d _) hfu_ge hnu_lt (le_of_lt hfu)
    · -- `u ∈ laminarPath f hf (vertebra d (t - 1)) n`
      have ⟨hVu, _⟩ := (laminarPath_props f hf (vertebra_pos d _) (le_of_lt hVlt)).2.2.1 u h2
      by_cases hu_eq : u = vertebra d (t - 1)
      · rw [hu_eq] at hu2 ⊢
        right
        have h1f : 1 ≤ f (vertebra d (t - 1)) := (hf _ hu2).1
        have hstep : laminarStep f 1 (vertebra d (t - 1)) = f (vertebra d (t - 1)) := by
          unfold laminarStep; simp [h1f]
        rw [laminarPath_eq_cons f hf le_rfl (by omega), hstep]
        exact List.mem_cons_of_mem _
          (List.mem_of_head? (laminarPath_props f hf le_rfl h1f).1)
      · have hVu_lt : vertebra d (t - 1) < u := Nat.lt_of_le_of_ne hVu (Ne.symm hu_eq)
        have hfu_ge : vertebra d (t - 1) ≤ f u := antimonoJump_no_cross_vertebra hd (t - 1) u hVu_lt
        have hstep : laminarStep f (vertebra d (t - 1)) u = f u := by
          unfold laminarStep; simp [hfu_ge]
        left; right
        apply laminarPath_subset_of_mem f hf (vertebra_pos d _) (le_of_lt hVlt) h2
        rw [laminarPath_eq_cons f hf (vertebra_pos d _) hVu_lt, hstep]
        exact List.mem_cons_of_mem u
          (List.mem_of_head? (laminarPath_props f hf (vertebra_pos d _) hfu_ge).1)
    · -- `u ∈ laminarPath f hf 1 (vertebra d (t - 1))`
      right
      have h1f : 1 ≤ f u := (hf u hu2).1
      have hstep : laminarStep f 1 u = f u := by unfold laminarStep; simp [h1f]
      apply laminarPath_subset_of_mem f hf le_rfl (vertebra_pos d _) h3
      rw [laminarPath_eq_cons f hf le_rfl (by omega), hstep]
      exact List.mem_cons_of_mem u
        (List.mem_of_head? (laminarPath_props f hf le_rfl h1f).1)

/-- Cost function `|S| + #{u ∈ S : u > lo ∧ u - 1 ∉ S}` of a vertex index finset `S` above `lo`. -/
@[expose] def predCost (lo : ℕ) (S : Finset ℕ) : ℕ :=
  S.card + (S.filter fun u => lo < u ∧ u - 1 ∉ S).card

/-- Formula for `predCost lo S` as the sum of `S.card` and the count of non-contiguous entries
above `lo`. -/
theorem predCost_eq_card_add_card_filter (lo : ℕ) (S : Finset ℕ) :
    predCost lo S = S.card + (S.filter fun u => lo < u ∧ u - 1 ∉ S).card :=
  rfl

/-- Exact out-neighborhood cardinality formula for `antimonoCertPool` (`main.tex:723–734`):
because every skip edge stays inside the pool,
`|N⁺(pool)| = |pool| + #{u ∈ pool : u ≥ 2 ∧ u - 1 ∉ pool}`! -/
theorem antimono_certPool_outNbhd_card {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    ((laminarDAG (antimonoJump d hd) (antimonoJump_isLaminar hd).1).outNbhdFinset
        (antimonoCertPool d hd n)).card =
      predCost 1 (antimonoPoolIdx d hd n) := by
  set f := antimonoJump d hd
  have hlam := antimonoJump_isLaminar hd
  set hf := hlam.1
  set I := antimonoPoolIdx d hd n
  have hposI : ∀ m ∈ I, 1 ≤ m := by
    intro m hm
    unfold I antimonoPoolIdx at hm
    split_ifs at hm with h0
    · simp only [Finset.mem_singleton] at hm; omega
    · simp only [Finset.mem_union, List.mem_toFinset] at hm
      have ⟨hhi, hlo⟩ := genOf_spec hd hn
      rcases hm with (h1 | h2) | h3
      · have := (laminarPath_props f hf hn hhi).2.2.1 m h1; omega
      · have hVle : vertebra d (genOf d hd n - 1) ≤ n := by
          rcases hlo with h0' | hlo
          · exact (h0 h0').elim
          · exact le_of_lt hlo
        have := (laminarPath_props f hf (vertebra_pos d _) hVle).2.2.1 m h2
        have := vertebra_pos d (genOf d hd n - 1); omega
      · exact (laminarPath_props f hf le_rfl (vertebra_pos d _)).2.2.1 m h3 |>.1
  have hEq : (laminarDAG f hf).outNbhdFinset (antimonoCertPool d hd n) =
      I.image LinVertex.sink ∪ (I.filter fun u => 1 < u ∧ u - 1 ∉ I).image
        (fun u => LinVertex.node (u - 1)) := by
    ext v
    rw [(laminarDAG f hf).mem_outNbhdFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨hvnot, x, hx, hxv⟩
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      have hm1 := hposI m hm
      change v ∈ linExtensionOut (fun r => if 2 ≤ r then {f r} else ∅) (.node m) at hxv
      by_cases h1 : m = 1
      · subst h1
        rw [linExtensionOut_one, Finset.mem_singleton] at hxv
        exact Or.inl ⟨1, hm, hxv.symm⟩
      · have h2 : 2 ≤ m := by omega
        rw [linExtensionOut_of_two_le _ h2] at hxv
        simp only [h2, ↓reduceIte, Finset.image_singleton,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hxv with (rfl | rfl) | rfl
        · exact Or.inl ⟨m, hm, rfl⟩
        · right
          refine ⟨m, Finset.mem_filter.mpr ⟨hm, by omega, ?_⟩, rfl⟩
          intro hm'
          exact hvnot (Finset.mem_image.mpr ⟨m - 1, hm', rfl⟩)
        · exfalso
          exact hvnot (Finset.mem_image.mpr ⟨f m, antimono_skip_stays_in_pool hd hn hm h2, rfl⟩)
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · refine ⟨by simp [antimonoCertPool], .node m, Finset.mem_image.mpr ⟨m, hm, rfl⟩,
          linExtension_adj_sink _ _ (hposI m hm)⟩
      · have ⟨hmI, hm1, hpred_not⟩ := Finset.mem_filter.mp hm
        refine ⟨?_, .node m, Finset.mem_image.mpr ⟨m, hmI, rfl⟩, ?_⟩
        · simp only [antimonoCertPool, Finset.mem_image, not_exists, not_and]
          intro r hr heq
          have := LinVertex.node.inj heq
          subst this
          exact hpred_not hr
        · have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq]
          exact linExtension_adj_pred _ _ (by omega)
  rw [hEq]
  have hdisj : Disjoint (I.image LinVertex.sink)
      ((I.filter fun u => 1 < u ∧ u - 1 ∉ I).image fun u => LinVertex.node (u - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
    cases h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => LinVertex.sink.inj h),
    Finset.card_image_of_injOn]
  · rfl
  · intro a ha b hb heq
    have ha1 := (Finset.mem_filter.mp ha).2.1
    have hb1 := (Finset.mem_filter.mp hb).2.1
    have := LinVertex.node.inj heq
    omega


end Papers.arxiv_2308_13836
