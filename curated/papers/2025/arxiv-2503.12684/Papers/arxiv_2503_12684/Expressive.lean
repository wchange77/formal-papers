module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Rosenkrantz, Madhav V. Marathe,
   Zirou Qiu, S. S. Ravi, Richard E. Stearns, "On Some Fundamental Problems for Multi-Agent
   Systems Over Multilayer Networks", arXiv:2503.12684, https://arxiv.org/abs/2503.12684.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12684.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Expressive Power of MSyDSs

Formalizes Section 6 (`expressive.tex`) and Section 7 (`future.tex`) of `arXiv:2503.12684`:

* `Papers.arxiv_2503_12684.exists_equivalent_singleLayer`: Proposition 6.1
  (`pro:single_layer`) — every `k`-layer MSyDS is equivalent to a single-layer SyDS.
* `Papers.arxiv_2503_12684.layer_hierarchy`: Theorem 6.2 (`thm:layer_hierarchy`) — for every
  `k ≥ 2`, there is a `k`-layer threshold/`OR` MSyDS with no equivalent `k'`-layer symmetric/`OR`
  MSyDS for `k' < k`, yet with an equivalent 2-layer threshold/`AND` MSyDS.
* `Papers.arxiv_2503_12684.exists_equivalent_kLayer_of_singleLayer`: Proposition 7.1
  (`pro:msyds_for_syds`) — every single-layer SyDS has an equivalent `k`-layer MSyDS for any
  `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2503_12684

/-! ### Proposition 6.1: Collapsing any MSyDS to a single-layer SyDS -/

/-- The single-layer SyDS on the complete graph equivalent to an arbitrary `k`-layer MSyDS `S`
(`expressive.tex`, proof of Proposition 6.1). -/
def toSingleLayer {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : MSyDS V 1 where
  graph _ := ⊤
  localFn _ v C := S.step C v
  localFn_local _ v := isLocalFunction_iff.mpr fun C₁ C₂ h ↦ by
    have hEq : C₁ = C₂ := funext fun u ↦ h u (by rw [closedNbr_top]; exact Finset.mem_univ u)
    rw [hEq]
  masterFn _ w := w 0

/-- **Proposition 6.1** (`pro:single_layer`, `expressive.tex:9-20`): Every MSyDS is equivalent to
a single-layer SyDS. -/
theorem exists_equivalent_singleLayer {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    ∃ S' : MSyDS V 1, S.Equivalent S' := by
  refine ⟨toSingleLayer S, ?_⟩
  rw [MSyDS.equivalent_iff_step_eq]
  intro C
  funext v
  rw [MSyDS.step_apply (toSingleLayer S)]
  rfl

/-! ### Proposition 7.1: Lifting a single-layer SyDS to any `k ≥ 2` layers -/

/-- Lift a single-layer SyDS `S` to a `k`-layer MSyDS by duplicating the graph and local functions
across all `k` layers and taking `OR` as every master function (`future.tex`, Proposition 7.1). -/
def liftSingleLayer {V : Type*} [Fintype V] (S : MSyDS V 1) (k : ℕ) : MSyDS V k where
  graph _ := S.graph 0
  localFn _ v C := S.step C v
  localFn_local _ v := isLocalFunction_iff.mpr fun C₁ C₂ h ↦ by
    rw [MSyDS.step_apply, MSyDS.step_apply]
    congr 1
    funext i
    rw [Fin.eq_zero i]
    exact isLocalFunction_iff.mp (S.localFn_local 0 v) C₁ C₂ h
  masterFn _ := orMaster k

/-- **Proposition 7.1** (`pro:msyds_for_syds`, `future.tex:22-42`): For any single-layer SyDS `S`
and any `k ≥ 2`, there exists a `k`-layer MSyDS `S'` with identical phase space (and `OR` master
functions). -/
theorem exists_equivalent_kLayer_of_singleLayer {V : Type*} [Fintype V] (S : MSyDS V 1)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ S' : MSyDS V k, S'.AllOrMaster ∧ S.Equivalent S' := by
  refine ⟨liftSingleLayer S k, (MSyDS.allOrMaster_iff _).mpr fun _ ↦ rfl, ?_⟩
  rw [MSyDS.equivalent_iff_step_eq]
  intro C
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [MSyDS.step_apply (liftSingleLayer S k)]
  change S.step C v = true ↔ orMaster k (fun _ ↦ S.step C v) = true
  rw [orMaster_eq_true_iff]
  exact ⟨fun h ↦ ⟨⟨0, by omega⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Variant of Proposition 7.1 preserving local functions directly when the single-layer SyDS uses
the identity master function (`masterFn v w = w 0`): duplicating the graph and local functions
across `k ≥ 2` layers with `OR` master functions preserves both `AllThresholdLocal` and
`AllSymmetricLocal`. -/
theorem exists_equivalent_kLayer_of_singleLayer_id {V : Type*} [Fintype V] (S : MSyDS V 1)
    (hid : ∀ v w, S.masterFn v w = w 0) (k : ℕ) (hk : 2 ≤ k) :
    ∃ S' : MSyDS V k,
      S'.AllOrMaster ∧
      (S.AllThresholdLocal → S'.AllThresholdLocal) ∧
      (S.AllSymmetricLocal → S'.AllSymmetricLocal) ∧
      S.Equivalent S' := by
  let S' : MSyDS V k := {
    graph := fun _ ↦ S.graph 0
    localFn := fun _ v ↦ S.localFn 0 v
    localFn_local := fun _ v ↦ S.localFn_local 0 v
    masterFn := fun _ ↦ orMaster k
  }
  refine ⟨S',
    (MSyDS.allOrMaster_iff _).mpr fun _ ↦ rfl,
    fun h ↦ (MSyDS.allThresholdLocal_iff _).mpr fun _ v ↦ (MSyDS.allThresholdLocal_iff _).mp h 0 v,
    fun h ↦ (MSyDS.allSymmetricLocal_iff _).mpr fun _ v ↦ (MSyDS.allSymmetricLocal_iff _).mp h 0 v,
    ?_⟩
  rw [MSyDS.equivalent_iff_step_eq]
  intro C
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [MSyDS.step_apply S, MSyDS.step_apply S', hid v]
  change S.localFn 0 v C = true ↔ orMaster k (fun _ ↦ S.localFn 0 v C) = true
  rw [orMaster_eq_true_iff]
  exact ⟨fun h ↦ ⟨⟨0, by omega⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-! ### Theorem 6.2: Layer hierarchy for threshold/`OR` vs symmetric/`OR` and threshold/`AND` -/

/-- The single-edge graph on `Option (Fin k)` connecting the center `none` (node `a`) to `some i`
(node `b_i`). -/
def singleEdgeGraph (k : ℕ) (i : Fin k) : SimpleGraph (Option (Fin k)) where
  Adj u v := (u = none ∧ v = some i) ∨ (u = some i ∧ v = none)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> cases h2⟩

/-- The star graph on `Option (Fin k)` connecting `none` (node `a`) to every `some i` (`b_i`). -/
def starGraph (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj u v := (u = none ∧ v.isSome = true) ∨ (u.isSome = true ∧ v = none)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
    · exact Or.inr ⟨hv, rfl⟩
    · exact Or.inl ⟨rfl, hu⟩⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, h2⟩ | ⟨h1, rfl⟩ <;> simp at *⟩

/-- The `k`-layer threshold/`OR` MSyDS `S_k` on `k + 1` nodes (`Option (Fin k)`) from Theorem 6.2
(`expressive.tex:76-83`). -/
noncomputable def hierarchyOrSystem (k : ℕ) : MSyDS (Option (Fin k)) k :=
  MSyDS.ofThreshold
    (fun i ↦ singleEdgeGraph k i)
    (fun _ v ↦ match v with | none => 2 | some _ => k + 3)
    (fun _ ↦ orMaster k)

/-- The equivalent 2-layer threshold/`AND` MSyDS `S''` on `Option (Fin k)` from Theorem 6.2
(`expressive.tex:116-124`). -/
noncomputable def hierarchyAndSystem (k : ℕ) : MSyDS (Option (Fin k)) 2 :=
  MSyDS.ofThreshold
    (fun l ↦ if l = 0 then ⊥ else starGraph k)
    (fun l v ↦ match v with
      | none => if l = 0 then 1 else 2
      | some _ => k + 3)
    (fun _ ↦ andMaster 2)

private theorem closedNbr_singleEdge_none (k : ℕ) (i : Fin k) :
    closedNbr (singleEdgeGraph k i) none = {none, some i} := by
  ext u
  simp only [mem_closedNbr, singleEdgeGraph, Finset.mem_insert, Finset.mem_singleton]
  cases u with
  | none => simp
  | some j => simp [eq_comm]

private theorem closedNbrCount_singleEdge_none (k : ℕ) (i : Fin k) (C : Config (Option (Fin k))) :
    closedNbrCount (singleEdgeGraph k i) C none =
      (if C none = true then 1 else 0) + (if C (some i) = true then 1 else 0) := by
  rw [closedNbrCount_eq_card_filter, closedNbr_singleEdge_none]
  have hne : (none : Option (Fin k)) ≠ some i := by simp
  cases h0 : C none <;> cases h1 : C (some i) <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, hne]

private theorem hierarchyOrSystem_step_none (k : ℕ) (C : Config (Option (Fin k))) :
    (hierarchyOrSystem k).step C none = true ↔ C none = true ∧ ∃ i : Fin k, C (some i) = true := by
  rw [hierarchyOrSystem, MSyDS.ofThreshold_step, orMaster_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [thresholdFn_eq_true_iff, closedNbrCount_singleEdge_none] at hi
    cases h0 : C none <;> cases h1 : C (some i) <;> simp [h0, h1] at hi
    exact ⟨rfl, i, h1⟩
  · rintro ⟨h0, i, h1⟩
    refine ⟨i, ?_⟩
    rw [thresholdFn_eq_true_iff, closedNbrCount_singleEdge_none, h0, h1]
    simp

private theorem hierarchyOrSystem_step_some (k : ℕ) (C : Config (Option (Fin k))) (j : Fin k) :
    (hierarchyOrSystem k).step C (some j) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [hierarchyOrSystem, MSyDS.ofThreshold_step, orMaster_eq_true_iff] at h
  rcases h with ⟨i, hi⟩
  have hlt : (closedNbr (singleEdgeGraph k i) (some j)).card < k + 3 := by
    have hle : (closedNbr (singleEdgeGraph k i) (some j)).card ≤
        Fintype.card (Option (Fin k)) := Finset.card_le_univ _
    simp only [Fintype.card_option, Fintype.card_fin] at hle
    omega
  rw [thresholdFn_eq_false_of_card_lt _ _ hlt] at hi
  exact Bool.noConfusion hi

private theorem closedNbr_star_none (k : ℕ) :
    closedNbr (starGraph k) none = Finset.univ := by
  ext u
  cases u with
  | none => simp [mem_closedNbr]
  | some j => simp [mem_closedNbr, starGraph]

private theorem hierarchyAndSystem_step_none (k : ℕ) (C : Config (Option (Fin k))) :
    (hierarchyAndSystem k).step C none = true ↔ C none = true ∧ ∃ i : Fin k, C (some i) = true := by
  rw [hierarchyAndSystem, MSyDS.ofThreshold_step, andMaster_eq_true_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [↓reduceIte, thresholdFn_eq_true_iff, closedNbrCount_bot] at h0
    have h1ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [h1ne, ↓reduceIte, thresholdFn_eq_true_iff, closedNbrCount_eq_card_filter,
      closedNbr_star_none] at h1
    have hnone : C none = true := by
      cases hC : C none
      · simp [hC] at h0
      · rfl
    refine ⟨hnone, ?_⟩
    have hsub : ({none} : Finset (Option (Fin k))) ⊂
        (Finset.univ.filter fun u ↦ C u = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_singleton.mp hu]
        simp [hnone]
      · rw [← heq, Finset.card_singleton] at h1
        omega
    obtain ⟨u, hu_mem, hu_not⟩ := Finset.exists_of_ssubset hsub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
    simp only [Finset.mem_singleton] at hu_not
    cases u with
    | none => exact absurd rfl hu_not
    | some i => exact ⟨i, hu_mem⟩
  · rintro ⟨hnone, i, hi⟩ l
    fin_cases l
    · simp [thresholdFn_eq_true_iff, closedNbrCount_bot, hnone]
    · have h1ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, h1ne, ↓reduceIte, thresholdFn_eq_true_iff,
        closedNbrCount_eq_card_filter, closedNbr_star_none]
      have hpair : ({none, some i} : Finset (Option (Fin k))) ⊆
          (Finset.univ.filter fun u ↦ C u = true) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu with rfl | rfl <;> assumption
      have hcard : ({none, some i} : Finset (Option (Fin k))).card = 2 := by
        rw [Finset.card_pair]
        simp
      calc 2 = ({none, some i} : Finset (Option (Fin k))).card := hcard.symm
        _ ≤ (Finset.univ.filter fun u ↦ C u = true).card := Finset.card_le_card hpair

private theorem hierarchyAndSystem_step_some (k : ℕ) (C : Config (Option (Fin k))) (j : Fin k) :
    (hierarchyAndSystem k).step C (some j) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [hierarchyAndSystem, MSyDS.ofThreshold_step, andMaster_eq_true_iff] at h
  have h0 := h 0
  have hlt : (closedNbr (⊥ : SimpleGraph (Option (Fin k))) (some j)).card < k + 3 := by
    rw [closedNbr_bot, Finset.card_singleton]
    omega
  simp only [↓reduceIte] at h0
  rw [thresholdFn_eq_false_of_card_lt _ _ hlt] at h0
  exact Bool.noConfusion h0

/-- The 2-layer threshold/`AND` system `hierarchyAndSystem k` is equivalent to the `k`-layer
threshold/`OR` system `hierarchyOrSystem k`. -/
theorem hierarchyOrSystem_equivalent_andSystem (k : ℕ) :
    (hierarchyOrSystem k).Equivalent (hierarchyAndSystem k) := by
  rw [MSyDS.equivalent_iff_step_eq]
  intro C
  funext v
  cases v with
  | none =>
    apply Bool.eq_iff_iff.mpr
    rw [hierarchyOrSystem_step_none, hierarchyAndSystem_step_none]
  | some j =>
    rw [hierarchyOrSystem_step_some, hierarchyAndSystem_step_some]

/-- No `k'`-layer MSyDS with `k' < k`, symmetric local functions, and `OR` master functions can be
equivalent to `hierarchyOrSystem k`. -/
theorem not_exists_fewer_layers_symmetric_or (k : ℕ) {k' : ℕ} (hk' : k' < k)
    (S' : MSyDS (Option (Fin k)) k') (hsym : S'.AllSymmetricLocal) (hor : S'.AllOrMaster) :
    ¬(hierarchyOrSystem k).Equivalent S' := by
  intro heq
  have hstep := (MSyDS.equivalent_iff_step_eq _ _).mp heq
  -- Extract symmetry tables for node `none` in every layer `q : Fin k'`.
  have hsym_none : ∀ q : Fin k',
      ∃ table : ℕ → Bool, ∀ C : Config (Option (Fin k)),
        S'.localFn q none C = table (closedNbrCount (S'.graph q) C none) :=
    fun q ↦ isSymmetricLocal_iff.mp ((MSyDS.allSymmetricLocal_iff _).mp hsym q none)
  choose tbl htbl using hsym_none
  have hor_none : S'.masterFn none = orMaster k' := (MSyDS.allOrMaster_iff _).mp hor none
  -- Helper: evaluate `S'.step C none` using `OR` and symmetry tables.
  have hS'_none : ∀ C : Config (Option (Fin k)),
      S'.step C none = true ↔ ∃ q : Fin k', tbl q (closedNbrCount (S'.graph q) C none) = true := by
    intro C
    rw [MSyDS.step_apply, hor_none, orMaster_eq_true_iff]
    simp only [htbl]
  -- Step 1: From `C = {none}`, every layer has `tbl q 1 = false`.
  have htbl1 : ∀ q : Fin k', tbl q 1 = false := by
    intro q
    let C_a : Config (Option (Fin k)) := fun u ↦ decide (u = none)
    have hnone_false : (hierarchyOrSystem k).step C_a none = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [hierarchyOrSystem_step_none] at h
      rcases h with ⟨_, i, hi⟩
      simp [C_a] at hi
    have hcnt : closedNbrCount (S'.graph q) C_a none = 1 := by
      rw [closedNbrCount_eq_card_filter]
      have hf : ((closedNbr (S'.graph q) none).filter fun u ↦ C_a u = true) = {none} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton, C_a, decide_eq_true_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ self_mem_closedNbr _ _, h⟩⟩
      rw [hf, Finset.card_singleton]
    apply Bool.eq_false_iff.mpr
    intro h1
    have htrue : S'.step C_a none = true := (hS'_none C_a).mpr ⟨q, hcnt ▸ h1⟩
    have := congrFun (hstep C_a) none
    rw [hnone_false, htrue] at this
    exact Bool.noConfusion this
  -- Step 2: For each `i : Fin k`, from `C = {none, some i}`, find a layer `q_i` containing edge
  -- `{none, some i}` with `tbl q_i 2 = true`.
  have hex_layer : ∀ i : Fin k,
      ∃ q : Fin k', (S'.graph q).Adj none (some i) ∧ tbl q 2 = true := by
    intro i
    let C_ai : Config (Option (Fin k)) := fun u ↦ decide (u = none ∨ u = some i)
    have htrue : (hierarchyOrSystem k).step C_ai none = true := by
      rw [hierarchyOrSystem_step_none]
      exact ⟨by simp [C_ai], i, by simp [C_ai]⟩
    have hS'true : S'.step C_ai none = true := by
      rw [← congrFun (hstep C_ai) none, htrue]
    obtain ⟨q, hq⟩ := (hS'_none C_ai).mp hS'true
    by_cases hadj : (S'.graph q).Adj none (some i)
    · have hcnt : closedNbrCount (S'.graph q) C_ai none = 2 := by
        rw [closedNbrCount_eq_card_filter]
        have hf : ((closedNbr (S'.graph q) none).filter fun u ↦ C_ai u = true) =
            {none, some i} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, C_ai,
            decide_eq_true_eq]
          constructor
          · exact fun h ↦ h.2
          · rintro (rfl | rfl)
            · exact ⟨self_mem_closedNbr _ _, Or.inl rfl⟩
            · exact ⟨mem_closedNbr.mpr (Or.inr hadj), Or.inr rfl⟩
        rw [hf, Finset.card_pair (by simp)]
      rw [hcnt] at hq
      exact ⟨q, hadj, hq⟩
    · exfalso
      have hcnt : closedNbrCount (S'.graph q) C_ai none = 1 := by
        rw [closedNbrCount_eq_card_filter]
        have hf : ((closedNbr (S'.graph q) none).filter fun u ↦ C_ai u = true) = {none} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_singleton, C_ai, decide_eq_true_eq]
          constructor
          · rintro ⟨hmem, rfl | rfl⟩
            · rfl
            · rw [mem_closedNbr] at hmem
              rcases hmem with habs | hadj'
              · cases habs
              · exact absurd hadj' hadj
          · rintro rfl
            exact ⟨self_mem_closedNbr _ _, Or.inl rfl⟩
        rw [hf, Finset.card_singleton]
      rw [hcnt, htbl1 q] at hq
      exact Bool.noConfusion hq
  -- Step 3: Pigeonhole principle yields distinct `i ≠ j` sharing the same layer `q`.
  choose qFn hqFn using hex_layer
  have hcard : Fintype.card (Fin k') < Fintype.card (Fin k) := by
    simpa [Fintype.card_fin] using hk'
  obtain ⟨i, j, hij, hqeq⟩ := Fintype.exists_ne_map_eq_of_card_lt qFn hcard
  let q := qFn i
  have hadj_i : (S'.graph q).Adj none (some i) := (hqFn i).1
  have hadj_j : (S'.graph q).Adj none (some j) := by
    simpa only [q, hqeq] using (hqFn j).1
  have htbl2 : tbl q 2 = true := (hqFn i).2
  -- Step 4: Configuration `{some i, some j}` is an inequivalence witness.
  let C_ij : Config (Option (Fin k)) := fun u ↦ decide (u = some i ∨ u = some j)
  have hOr_false : (hierarchyOrSystem k).step C_ij none = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hierarchyOrSystem_step_none] at h
    rcases h with ⟨h0, _⟩
    simp [C_ij] at h0
  have hcnt_ij : closedNbrCount (S'.graph q) C_ij none = 2 := by
    rw [closedNbrCount_eq_card_filter]
    have hf : ((closedNbr (S'.graph q) none).filter fun u ↦ C_ij u = true) =
        {some i, some j} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, C_ij,
        decide_eq_true_eq]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl)
        · exact ⟨mem_closedNbr.mpr (Or.inr hadj_i), Or.inl rfl⟩
        · exact ⟨mem_closedNbr.mpr (Or.inr hadj_j), Or.inr rfl⟩
    rw [hf, Finset.card_pair (by simpa using hij)]
  have hS'_true : S'.step C_ij none = true := (hS'_none C_ij).mpr ⟨q, hcnt_ij ▸ htbl2⟩
  have hEq_ij := congrFun (hstep C_ij) none
  rw [hOr_false, hS'_true] at hEq_ij
  exact Bool.noConfusion hEq_ij

/-- **Theorem 6.2** (`thm:layer_hierarchy`, `expressive.tex:62-73`): For every `k ≥ 2`, there is a
`k`-layer MSyDS `S_k` on `k + 1` nodes with threshold local functions and `OR` master functions
such that:
1. No equivalent MSyDS with fewer than `k` layers has symmetric local functions and `OR` master
   functions;
2. There is an equivalent 2-layer MSyDS with threshold local functions and `AND` master functions.
-/
theorem layer_hierarchy (k : ℕ) (_hk : 2 ≤ k) :
    ∃ (S : MSyDS (Option (Fin k)) k),
      S.AllThresholdLocal ∧
      S.AllOrMaster ∧
      (∀ (k' : ℕ) (S' : MSyDS (Option (Fin k)) k'),
        k' < k → S'.AllSymmetricLocal → S'.AllOrMaster → ¬S.Equivalent S') ∧
      (∃ S'' : MSyDS (Option (Fin k)) 2,
        S''.AllThresholdLocal ∧ S''.AllAndMaster ∧ S.Equivalent S'') := by
  refine ⟨hierarchyOrSystem k,
    MSyDS.ofThreshold_allThresholdLocal _ _ _,
    (MSyDS.allOrMaster_iff _).mpr fun v ↦ by
      rw [hierarchyOrSystem, MSyDS.ofThreshold_masterFn],
    fun _ S' hk' hsym hor ↦ not_exists_fewer_layers_symmetric_or k hk' S' hsym hor,
    hierarchyAndSystem k,
    MSyDS.ofThreshold_allThresholdLocal _ _ _,
    (MSyDS.allAndMaster_iff _).mpr fun v ↦ by
      rw [hierarchyAndSystem, MSyDS.ofThreshold_masterFn],
    hierarchyOrSystem_equivalent_andSystem k⟩

end Papers.arxiv_2503_12684
