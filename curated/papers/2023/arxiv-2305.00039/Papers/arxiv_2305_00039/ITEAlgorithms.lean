module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Capogrosso, Luca Geretti, Marco
   Cristani, Franco Fummi, Tiziano Villa, "HermesBDD: A Multi-Core and Multi-Platform Binary
   Decision Diagram Package", arXiv:2305.00039, https://arxiv.org/abs/2305.00039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00039.UniqueTable

/-!
# Sequential `ite()` (Algorithm 4) and Multi-Core `p_ite()` (Algorithm 1)

Formalizes Algorithm 4 (`alg:seq_ite`, `main.tex:413-439`) and Algorithm 1 (`alg:para_ite`,
`main.tex:132-148`) of Capogrosso et al., *HermesBDD: A Multi-Core and Multi-Platform Binary
Decision Diagram Package* (`arXiv:2305.00039`).

## Main definitions

- `terminalCase?`, `minLevel`: terminal-case detection and top-variable level (`main.tex:418, 425`).
- `CacheKey`, `ComputedCache`, `IteState`, `IteState.Inv`: unique table paired with a sound
  computed cache (`main.tex:421-432`).
- `seqIte`: sequential memoized `ite(f, g, h)` (Algorithm 4, `main.tex:413-435`).
- `bddVar`, `bddAnd`, `bddOr`, `bddXor`: canonical BDD operations via `seqIte` and
  Table 4 (`main.tex:360-396`), with negation via constant-time `CEEdge.complement`.
- `ParTask`, `ParStep`, `ParSteps`: fine-grained multi-core fork-join operational semantics for
  `p_ite()` (Algorithm 1, `main.tex:135-148`) allowing arbitrary interleaving of `future_t` and
  `future_e` subtasks synchronized via atomic `updateUtable`.

## Main results

- `seqIte_inv`, `seqIte_extends`, `seqIte_validRef`, `seqIte_eval`, `seqIte_cache_hit`:
  full functional correctness, Minato-canonicity preservation, and cache soundness of Algorithm 4.
- `bddVar_spec`, `bddAnd_spec`, `bddOr_spec`, `bddXor_spec`: exact semantics of BDD combinators.
- `parSteps_sound`: under **any** concurrent interleaving of `future_t` and `future_e` subtasks,
  `p_ite()` preserves `UniqueTable.Inv` and computes `ITE(eval f, eval g, eval h)`.
- `parIte_eval_eq_seqIte`: schedule invariance — every parallel execution of `p_ite()` computes
  the exact same Boolean function as sequential `seqIte`.
- `exists_parSteps_leftFirst`, `exists_parSteps_rightFirst`: existence of terminating parallel
  executions in both left-first (Algorithm 1 lines 2–5) and right-first schedules.
-/

public section

namespace Papers.arxiv_2305_00039

open Cslib

/-! ### Terminal cases and top-variable selection (`main.tex:418-425`) -/

/-- Terminal cases of `ITE(f, g, h)` (`main.tex:418-419, 438`): resolves constant `f`, identical
branches `g = h`, and identity/negation cases immediately. -/
def terminalCase? (f g h : CEEdge ℕ) : Option (CEEdge ℕ) :=
  if f = CEEdge.one then some g
  else if f = CEEdge.zero then some h
  else if g = h then some g
  else if g = CEEdge.one ∧ h = CEEdge.zero then some f
  else if g = CEEdge.zero ∧ h = CEEdge.one then some f.complement
  else none

/-- Every terminal case returns a valid reference whenever `f, g, h` are valid. -/
theorem terminalCase_validRef {m : ℕ} {f g h r : CEEdge ℕ}
    (hf : ValidRef m f) (hg : ValidRef m g) (hh : ValidRef m h)
    (ht : terminalCase? f g h = some r) : ValidRef m r := by
  unfold terminalCase? at ht
  split_ifs at ht
  · cases ht; exact hg
  · cases ht; exact hh
  · cases ht; exact hg
  · cases ht; exact hf
  · cases ht; exact hf.complement

/-- Every terminal case computes the exact `iteOp` semantics. -/
theorem terminalCase_eval {n : ℕ} (ut : UniqueTable n) {f g h r : CEEdge ℕ}
    (ht : terminalCase? f g h = some r) :
    ut.evalTableRef r = iteOp (ut.evalTableRef f) (ut.evalTableRef g) (ut.evalTableRef h) := by
  unfold terminalCase? at ht
  split_ifs at ht with h1 h2 h3 h4 h5
  · cases ht; subst h1; simp
  · cases ht; subst h2; simp
  · cases ht; subst h3; simp
  · cases ht; rcases h4 with ⟨rfl, rfl⟩; simp
  · cases ht; rcases h5 with ⟨rfl, rfl⟩; simp [UniqueTable.evalTableRef_complement]

/-- Minimum variable level among `f, g, h`, corresponding to `top(f, g, h)`
(`main.tex:138, 425`). -/
def minLevel {n : ℕ} (ut : UniqueTable n) (f g h : CEEdge ℕ) : ℕ :=
  min (min (ut.refLevel f) (ut.refLevel g)) (ut.refLevel h)

/-- `minLevel` is invariant under monotone table extensions. -/
theorem minLevel_of_extends {n : ℕ} {ut ut' : UniqueTable n} (hext : ut.Extends ut')
    {f g h : CEEdge ℕ} (hf : ValidRef ut.nodes.length f) (hg : ValidRef ut.nodes.length g)
    (hh : ValidRef ut.nodes.length h) :
    minLevel ut' f g h = minLevel ut f g h := by
  simp only [minLevel, UniqueTable.refLevel_of_extends hext hf,
    UniqueTable.refLevel_of_extends hext hg, UniqueTable.refLevel_of_extends hext hh]

/-- Whenever `terminalCase? f g h = none` on valid references, at least `f` is an internal node,
so `minLevel ut f g h < n` and `top(f, g, h)` is a well-defined `Fin n` variable. -/
theorem minLevel_lt_of_terminalCase_none {n : ℕ} {ut : UniqueTable n} {f g h : CEEdge ℕ}
    (hf : ValidRef ut.nodes.length f) (ht : terminalCase? f g h = none) :
    minLevel ut f g h < n := by
  have hne1 : f ≠ CEEdge.one := by
    intro heq
    simp [terminalCase?, heq] at ht
  have hne0 : f ≠ CEEdge.zero := by
    intro heq
    simp [terminalCase?, heq, CEEdge.zero_ne_one] at ht
  rcases f with ⟨tf, cf⟩
  cases tf with
  | inr c =>
    have hc : c = false := ((CEEdge.usesOnlyZeroLeaf_iff _).mp hf.usesOnlyZeroLeaf) c rfl
    subst hc
    cases cf
    · exact absurd (CEEdge.ext (by simp) (by simp)) hne0
    · exact absurd (CEEdge.ext (by simp) (by simp)) hne1
  | inl id =>
    have hid := hf.lt_of_inl rfl
    have hget : ut.nodes[id]? = some ut.nodes[id] := List.getElem?_eq_getElem hid
    have hlv : ut.refLevel ⟨.inl id, cf⟩ = ut.nodes[id].var.val :=
      ut.refLevel_inl_eq hget
    have hlt : ut.refLevel ⟨.inl id, cf⟩ < n := by
      rw [hlv]
      exact ut.nodes[id].var.isLt
    exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) hlt

/-- Every terminal case returns a reference whose variable level is at least `minLevel ut f g h`. -/
theorem minLevel_le_of_terminalCase {n : ℕ} (ut : UniqueTable n) {f g h r : CEEdge ℕ}
    (ht : terminalCase? f g h = some r) :
    minLevel ut f g h ≤ ut.refLevel r := by
  unfold terminalCase? at ht
  split_ifs at ht
  · cases ht; exact le_trans (min_le_left _ _) (min_le_right _ _)
  · cases ht; exact min_le_right _ _
  · cases ht; exact le_trans (min_le_left _ _) (min_le_right _ _)
  · cases ht; exact le_trans (min_le_left _ _) (min_le_left _ _)
  · cases ht; rw [UniqueTable.refLevel_complement]
    exact le_trans (min_le_left _ _) (min_le_left _ _)

/-! ### Computed cache and Algorithm 4: Sequential `ite()` (`main.tex:413-439`) -/

/-- Cache key `(f, g, h)` for the computed table (`main.tex:421`). -/
abbrev CacheKey := CEEdge ℕ × CEEdge ℕ × CEEdge ℕ

/-- Association-list computed cache mapping `(f, g, h)` to its canonical `ITE` result. -/
abbrev ComputedCache := List (CacheKey × CEEdge ℕ)

/-- Lookup a triple `(f, g, h)` in the computed cache (`main.tex:422`). -/
def lookupCache (k : CacheKey) : ComputedCache → Option (CEEdge ℕ)
  | [] => none
  | (k', r) :: rest => if k' = k then some r else lookupCache k rest

/-- If `lookupCache k cache = some r`, then `(k, r) ∈ cache`. -/
theorem mem_of_lookupCache_some {k : CacheKey} {cache : ComputedCache} {r : CEEdge ℕ}
    (h : lookupCache k cache = some r) : (k, r) ∈ cache := by
  induction cache with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k', r'⟩
    simp only [lookupCache] at h
    split_ifs at h with heq
    · cases h; subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Combined unique table and computed cache state for Algorithm 4 (`main.tex:413-435`). -/
@[ext]
structure IteState (n : ℕ) where
  /-- Shared canonical unique table. -/
  ut : UniqueTable n
  /-- Computed-table memoization cache. -/
  cache : ComputedCache

namespace IteState

variable {n : ℕ}

/-- Initial empty state with empty unique table and empty computed cache. -/
def empty (n : ℕ) : IteState n := ⟨UniqueTable.empty n, []⟩

/-- Soundness invariant for `IteState`: the unique table is Minato-canonical, and every cached
entry `((f, g, h), r)` has valid references and exact `iteOp` semantics. -/
structure Inv (st : IteState n) : Prop where
  /-- Unique table satisfies Minato-canonical `UniqueTable.Inv`. -/
  ut_inv : st.ut.Inv
  /-- Every cache entry is valid and semantically sound. -/
  cache_sound : ∀ f g h r, ((f, g, h), r) ∈ st.cache →
    ValidRef st.ut.nodes.length f ∧ ValidRef st.ut.nodes.length g ∧
      ValidRef st.ut.nodes.length h ∧ ValidRef st.ut.nodes.length r ∧
      st.ut.evalTableRef r = iteOp (st.ut.evalTableRef f) (st.ut.evalTableRef g)
        (st.ut.evalTableRef h) ∧
      minLevel st.ut f g h ≤ st.ut.refLevel r

/-- The empty state satisfies `IteState.Inv`. -/
theorem inv_empty (n : ℕ) : (IteState.empty n).Inv where
  ut_inv := UniqueTable.inv_empty n
  cache_sound _ _ _ _ h := by cases h

/-- Extending the unique table preserves cache soundness for all existing cache entries. -/
theorem Inv.extend_ut {st : IteState n} (hst : st.Inv) {ut' : UniqueTable n}
    (hut' : ut'.Inv) (hext : st.ut.Extends ut') : (IteState.mk ut' st.cache).Inv where
  ut_inv := hut'
  cache_sound f g h r hmem := by
    obtain ⟨hf, hg, hh, hr, heval, hlv⟩ := hst.cache_sound f g h r hmem
    refine ⟨hf.mono hext.length_le, hg.mono hext.length_le, hh.mono hext.length_le,
      hr.mono hext.length_le, ?_, ?_⟩
    · rw [UniqueTable.evalTableRef_of_extends hst.ut_inv hext hr,
        UniqueTable.evalTableRef_of_extends hst.ut_inv hext hf,
        UniqueTable.evalTableRef_of_extends hst.ut_inv hext hg,
        UniqueTable.evalTableRef_of_extends hst.ut_inv hext hh, heval]
    · rw [minLevel_of_extends hext hf hg hh, UniqueTable.refLevel_of_extends hext hr]
      exact hlv

end IteState

private def seqIteAux {n : ℕ} :
    ℕ → IteState n → CEEdge ℕ → CEEdge ℕ → CEEdge ℕ → IteState n × CEEdge ℕ
  | fuel, st, f, g, h =>
    match terminalCase? f g h with
    | some r => (st, r)
    | none =>
      match lookupCache (f, g, h) st.cache with
      | some r => (st, r)
      | none =>
        match fuel with
        | 0 => (st, CEEdge.zero)
        | k + 1 =>
          if hlt : minLevel st.ut f g h < n then
            let x : Fin n := ⟨minLevel st.ut f g h, hlt⟩
            let ft := st.ut.cofactorRef f x true
            let gt := st.ut.cofactorRef g x true
            let ht := st.ut.cofactorRef h x true
            let resT := seqIteAux k st ft gt ht
            let st₁ := resT.1
            let t := resT.2
            let fe := st₁.ut.cofactorRef f x false
            let ge := st₁.ut.cofactorRef g x false
            let he := st₁.ut.cofactorRef h x false
            let resE := seqIteAux k st₁ fe ge he
            let st₂ := resE.1
            let e := resE.2
            if t = e then
              (st₂, t)
            else
              let resU := st₂.ut.updateUtable x t e
              (⟨resU.1, ((f, g, h), resU.2) :: st₂.cache⟩, resU.2)
          else
            (st, CEEdge.zero)

/-- **Algorithm 4 (`alg:seq_ite`, `main.tex:413-435`)**: sequential memoized `ite(f, g, h)`
returning the updated unique-table/cache state and canonical result reference. -/
def seqIte {n : ℕ} (st : IteState n) (f g h : CEEdge ℕ) : IteState n × CEEdge ℕ :=
  seqIteAux n st f g h

private theorem seqIteAux_spec {n : ℕ} :
    ∀ (k : ℕ) (st : IteState n) (f g h : CEEdge ℕ),
      st.Inv → ValidRef st.ut.nodes.length f → ValidRef st.ut.nodes.length g →
      ValidRef st.ut.nodes.length h → n - minLevel st.ut f g h ≤ k →
      let res := seqIteAux k st f g h
      res.1.Inv ∧ st.ut.Extends res.1.ut ∧ ValidRef res.1.ut.nodes.length res.2 ∧
        res.1.ut.evalTableRef res.2 =
          iteOp (st.ut.evalTableRef f) (st.ut.evalTableRef g) (st.ut.evalTableRef h) ∧
        minLevel st.ut f g h ≤ res.1.ut.refLevel res.2 := by
  intro k
  induction k with
  | zero =>
    intro st f g h hst hf hg hh hk
    simp only [seqIteAux]
    cases hterm : terminalCase? f g h with
    | some r =>
      exact ⟨hst, UniqueTable.Extends.refl _, terminalCase_validRef hf hg hh hterm,
        terminalCase_eval st.ut hterm, minLevel_le_of_terminalCase st.ut hterm⟩
    | none =>
      cases hcache : lookupCache (f, g, h) st.cache with
      | some r =>
        obtain ⟨_, _, _, hr, heval, hlv⟩ :=
          hst.cache_sound f g h r (mem_of_lookupCache_some hcache)
        exact ⟨hst, UniqueTable.Extends.refl _, hr, heval, hlv⟩
      | none =>
        have hlt := minLevel_lt_of_terminalCase_none hf hterm
        omega
  | succ k ih =>
    intro st f g h hst hf hg hh hk
    simp only [seqIteAux]
    cases hterm : terminalCase? f g h with
    | some r =>
      exact ⟨hst, UniqueTable.Extends.refl _, terminalCase_validRef hf hg hh hterm,
        terminalCase_eval st.ut hterm, minLevel_le_of_terminalCase st.ut hterm⟩
    | none =>
      cases hcache : lookupCache (f, g, h) st.cache with
      | some r =>
        obtain ⟨_, _, _, hr, heval, hlv⟩ :=
          hst.cache_sound f g h r (mem_of_lookupCache_some hcache)
        exact ⟨hst, UniqueTable.Extends.refl _, hr, heval, hlv⟩
      | none =>
        have hlt : minLevel st.ut f g h < n := minLevel_lt_of_terminalCase_none hf hterm
        simp only [hlt, ↓reduceDIte]
        set x : Fin n := ⟨minLevel st.ut f g h, hlt⟩
        have hxval : x.val = minLevel st.ut f g h := rfl
        have hxf : x.val ≤ st.ut.refLevel f := le_trans (min_le_left _ _) (min_le_left _ _)
        have hxg : x.val ≤ st.ut.refLevel g := le_trans (min_le_left _ _) (min_le_right _ _)
        have hxh : x.val ≤ st.ut.refLevel h := min_le_right _ _
        set ft := st.ut.cofactorRef f x true
        set gt := st.ut.cofactorRef g x true
        set ht := st.ut.cofactorRef h x true
        have hft_v : ValidRef st.ut.nodes.length ft :=
          st.ut.validRef_cofactorRef hst.ut_inv hf x true
        have hgt_v : ValidRef st.ut.nodes.length gt :=
          st.ut.validRef_cofactorRef hst.ut_inv hg x true
        have hht_v : ValidRef st.ut.nodes.length ht :=
          st.ut.validRef_cofactorRef hst.ut_inv hh x true
        have hft_lv : x.val < st.ut.refLevel ft :=
          st.ut.lt_refLevel_cofactorRef hst.ut_inv hxf true
        have hgt_lv : x.val < st.ut.refLevel gt :=
          st.ut.lt_refLevel_cofactorRef hst.ut_inv hxg true
        have hht_lv : x.val < st.ut.refLevel ht :=
          st.ut.lt_refLevel_cofactorRef hst.ut_inv hxh true
        have hminT_gt : x.val < minLevel st.ut ft gt ht :=
          lt_min (lt_min hft_lv hgt_lv) hht_lv
        have hkT : n - minLevel st.ut ft gt ht ≤ k := by omega
        obtain ⟨hst₁, hext₁, ht_v, ht_eval, ht_lv⟩ := ih st ft gt ht hst hft_v hgt_v hht_v hkT
        set st₁ := (seqIteAux k st ft gt ht).1
        set t := (seqIteAux k st ft gt ht).2
        have hf₁ : ValidRef st₁.ut.nodes.length f := hf.mono hext₁.length_le
        have hg₁ : ValidRef st₁.ut.nodes.length g := hg.mono hext₁.length_le
        have hh₁ : ValidRef st₁.ut.nodes.length h := hh.mono hext₁.length_le
        have hxf₁ : x.val ≤ st₁.ut.refLevel f := by
          rw [UniqueTable.refLevel_of_extends hext₁ hf]; exact hxf
        have hxg₁ : x.val ≤ st₁.ut.refLevel g := by
          rw [UniqueTable.refLevel_of_extends hext₁ hg]; exact hxg
        have hxh₁ : x.val ≤ st₁.ut.refLevel h := by
          rw [UniqueTable.refLevel_of_extends hext₁ hh]; exact hxh
        set fe := st₁.ut.cofactorRef f x false
        set ge := st₁.ut.cofactorRef g x false
        set he := st₁.ut.cofactorRef h x false
        have hfe_v : ValidRef st₁.ut.nodes.length fe :=
          st₁.ut.validRef_cofactorRef hst₁.ut_inv hf₁ x false
        have hge_v : ValidRef st₁.ut.nodes.length ge :=
          st₁.ut.validRef_cofactorRef hst₁.ut_inv hg₁ x false
        have hhe_v : ValidRef st₁.ut.nodes.length he :=
          st₁.ut.validRef_cofactorRef hst₁.ut_inv hh₁ x false
        have hfe_lv : x.val < st₁.ut.refLevel fe :=
          st₁.ut.lt_refLevel_cofactorRef hst₁.ut_inv hxf₁ false
        have hge_lv : x.val < st₁.ut.refLevel ge :=
          st₁.ut.lt_refLevel_cofactorRef hst₁.ut_inv hxg₁ false
        have hhe_lv : x.val < st₁.ut.refLevel he :=
          st₁.ut.lt_refLevel_cofactorRef hst₁.ut_inv hxh₁ false
        have hminE_gt : x.val < minLevel st₁.ut fe ge he :=
          lt_min (lt_min hfe_lv hge_lv) hhe_lv
        have hkE : n - minLevel st₁.ut fe ge he ≤ k := by omega
        obtain ⟨hst₂, hext₂, he_v, he_eval, he_lv⟩ := ih st₁ fe ge he hst₁ hfe_v hge_v hhe_v hkE
        set st₂ := (seqIteAux k st₁ fe ge he).1
        set e := (seqIteAux k st₁ fe ge he).2
        have hext₁₂ : st.ut.Extends st₂.ut := hext₁.trans hext₂
        have ht_v₂ : ValidRef st₂.ut.nodes.length t := ht_v.mono hext₂.length_le
        have ht_lv₂ : x.val < st₂.ut.refLevel t := by
          rw [UniqueTable.refLevel_of_extends hext₂ ht_v]
          exact lt_of_lt_of_le hminT_gt ht_lv
        have he_lv₂ : x.val < st₂.ut.refLevel e := lt_of_lt_of_le hminE_gt he_lv
        have ht_eval₂ : st₂.ut.evalTableRef t =
            iteOp (cofactor (st.ut.evalTableRef f) x true)
              (cofactor (st.ut.evalTableRef g) x true)
              (cofactor (st.ut.evalTableRef h) x true) := by
          rw [UniqueTable.evalTableRef_of_extends hst₁.ut_inv hext₂ ht_v, ht_eval,
            st.ut.evalTableRef_cofactorRef hst.ut_inv hf hxf true,
            st.ut.evalTableRef_cofactorRef hst.ut_inv hg hxg true,
            st.ut.evalTableRef_cofactorRef hst.ut_inv hh hxh true]
        have he_eval₂ : st₂.ut.evalTableRef e =
            iteOp (cofactor (st.ut.evalTableRef f) x false)
              (cofactor (st.ut.evalTableRef g) x false)
              (cofactor (st.ut.evalTableRef h) x false) := by
          rw [he_eval,
            st₁.ut.evalTableRef_cofactorRef hst₁.ut_inv hf₁ hxf₁ false,
            st₁.ut.evalTableRef_cofactorRef hst₁.ut_inv hg₁ hxg₁ false,
            st₁.ut.evalTableRef_cofactorRef hst₁.ut_inv hh₁ hxh₁ false,
            UniqueTable.evalTableRef_of_extends hst.ut_inv hext₁ hf,
            UniqueTable.evalTableRef_of_extends hst.ut_inv hext₁ hg,
            UniqueTable.evalTableRef_of_extends hst.ut_inv hext₁ hh]
        have hcomb : iteOp (bfVar x) (st₂.ut.evalTableRef t) (st₂.ut.evalTableRef e) =
            iteOp (st.ut.evalTableRef f) (st.ut.evalTableRef g) (st.ut.evalTableRef h) := by
          rw [ht_eval₂, he_eval₂, ← iteOp_rec]
        split_ifs with hte
        · refine ⟨hst₂, hext₁₂, ht_v₂, ?_, le_of_lt ht_lv₂⟩
          rw [← hcomb, ← hte, iteOp_same]
        · have hut₃ := st₂.ut.updateUtable_inv hst₂.ut_inv x t e ht_v₂ he_v ht_lv₂ he_lv₂
          have hext₃ := st₂.ut.updateUtable_extends x t e
          have hr_v := st₂.ut.updateUtable_validRef x t e he_v
          have hr_eval := st₂.ut.updateUtable_eval hst₂.ut_inv x t e ht_v₂ he_v ht_lv₂ he_lv₂
          have hr_lv := st₂.ut.le_refLevel_updateUtable x t e he_lv₂
          have hext_all : st.ut.Extends (st₂.ut.updateUtable x t e).1 := hext₁₂.trans hext₃
          have hst_base := hst₂.extend_ut hut₃ hext₃
          have hst₃ : (IteState.mk (st₂.ut.updateUtable x t e).1
              (((f, g, h), (st₂.ut.updateUtable x t e).2) :: st₂.cache)).Inv := by
            refine ⟨hut₃, fun f' g' h' r' hmem ↦ ?_⟩
            rcases List.mem_cons.mp hmem with hhead | htail
            · cases hhead
              refine ⟨hf.mono hext_all.length_le, hg.mono hext_all.length_le,
                hh.mono hext_all.length_le, hr_v, ?_, ?_⟩
              · rw [UniqueTable.evalTableRef_of_extends hst.ut_inv hext_all hf,
                  UniqueTable.evalTableRef_of_extends hst.ut_inv hext_all hg,
                  UniqueTable.evalTableRef_of_extends hst.ut_inv hext_all hh, hr_eval, hcomb]
              · rw [minLevel_of_extends hext_all hf hg hh]
                exact hr_lv
            · exact hst_base.cache_sound f' g' h' r' htail
          exact ⟨hst₃, hext_all, hr_v, hr_eval.trans hcomb, hr_lv⟩

/-- **Algorithm 4 invariant preservation**: `seqIte` preserves `IteState.Inv`. -/
theorem seqIte_inv {n : ℕ} {st : IteState n} (hst : st.Inv) {f g h : CEEdge ℕ}
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g)
    (hh : ValidRef st.ut.nodes.length h) : (seqIte st f g h).1.Inv :=
  (seqIteAux_spec n st f g h hst hf hg hh (Nat.sub_le _ _)).1

/-- **Algorithm 4 table monotonicity**: `seqIte` monotonically extends the unique table. -/
theorem seqIte_extends {n : ℕ} {st : IteState n} (hst : st.Inv) {f g h : CEEdge ℕ}
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g)
    (hh : ValidRef st.ut.nodes.length h) : st.ut.Extends (seqIte st f g h).1.ut :=
  (seqIteAux_spec n st f g h hst hf hg hh (Nat.sub_le _ _)).2.1

/-- **Algorithm 4 reference validity**: `seqIte` returns a valid canonical reference. -/
theorem seqIte_validRef {n : ℕ} {st : IteState n} (hst : st.Inv) {f g h : CEEdge ℕ}
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g)
    (hh : ValidRef st.ut.nodes.length h) :
    ValidRef (seqIte st f g h).1.ut.nodes.length (seqIte st f g h).2 :=
  (seqIteAux_spec n st f g h hst hf hg hh (Nat.sub_le _ _)).2.2.1

/-- **Algorithm 4 functional correctness (`alg:seq_ite`, `main.tex:413-439`)**: evaluating the
returned reference in the resulting unique table computes `ITE(eval f, eval g, eval h)`. -/
theorem seqIte_eval {n : ℕ} {st : IteState n} (hst : st.Inv) {f g h : CEEdge ℕ}
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g)
    (hh : ValidRef st.ut.nodes.length h) :
    (seqIte st f g h).1.ut.evalTableRef (seqIte st f g h).2 =
      iteOp (st.ut.evalTableRef f) (st.ut.evalTableRef g) (st.ut.evalTableRef h) :=
  (seqIteAux_spec n st f g h hst hf hg hh (Nat.sub_le _ _)).2.2.2.1

/-- **Algorithm 4 cache hit (`main.tex:421-423`)**: when `(f, g, h)` is already cached (and not a
terminal case), `seqIte` returns the cached canonical reference without mutating state. -/
theorem seqIte_cache_hit {n : ℕ} (st : IteState n) {f g h r : CEEdge ℕ}
    (hterm : terminalCase? f g h = none) (hcache : lookupCache (f, g, h) st.cache = some r) :
    seqIte st f g h = (st, r) := by
  unfold seqIte
  cases n <;> simp [seqIteAux, hterm, hcache]

/-! ### Canonical BDD operations via `seqIte` and Table 4 (`main.tex:360-396`) -/

/-- Build the canonical BDD reference for variable `x_i` via `updateUtable i 1 0`. -/
def bddVar {n : ℕ} (st : IteState n) (i : Fin n) : IteState n × CEEdge ℕ :=
  let res := st.ut.updateUtable i CEEdge.one CEEdge.zero
  (⟨res.1, st.cache⟩, res.2)

/-- Build the canonical BDD conjunction `f ∧ g = ITE(f, g, 0)` (Table 4, Row 1). -/
def bddAnd {n : ℕ} (st : IteState n) (f g : CEEdge ℕ) : IteState n × CEEdge ℕ :=
  seqIte st f g CEEdge.zero

/-- Build the canonical BDD disjunction `f ∨ g = ITE(f, 1, g)` (Table 4, Row 7). -/
def bddOr {n : ℕ} (st : IteState n) (f g : CEEdge ℕ) : IteState n × CEEdge ℕ :=
  seqIte st f CEEdge.one g

/-- Build the canonical BDD exclusive-or `f ⊕ g = ITE(f, g', g)` (Table 4, Row 6). -/
def bddXor {n : ℕ} (st : IteState n) (f g : CEEdge ℕ) : IteState n × CEEdge ℕ :=
  seqIte st f g.complement g

/-- Specification of `bddVar`: preserves `IteState.Inv`, extends `ut`, returns a valid reference,
and computes `bfVar i`. -/
theorem bddVar_spec {n : ℕ} {st : IteState n} (hst : st.Inv) (i : Fin n) :
    (bddVar st i).1.Inv ∧ st.ut.Extends (bddVar st i).1.ut ∧
      ValidRef (bddVar st i).1.ut.nodes.length (bddVar st i).2 ∧
      (bddVar st i).1.ut.evalTableRef (bddVar st i).2 = bfVar i := by
  have h1 := validRef_one st.ut.nodes.length
  have h0 := validRef_zero st.ut.nodes.length
  have hlv1 : i.val < st.ut.refLevel CEEdge.one := by simp [i.isLt]
  have hlv0 : i.val < st.ut.refLevel CEEdge.zero := by simp [i.isLt]
  have hut' := st.ut.updateUtable_inv hst.ut_inv i CEEdge.one CEEdge.zero h1 h0 hlv1 hlv0
  have hext := st.ut.updateUtable_extends i CEEdge.one CEEdge.zero
  have hr := st.ut.updateUtable_validRef i CEEdge.one CEEdge.zero h0
  have hev := st.ut.updateUtable_eval hst.ut_inv i CEEdge.one CEEdge.zero h1 h0 hlv1 hlv0
  refine ⟨hst.extend_ut hut' hext, hext, hr, ?_⟩
  simpa [bddVar] using hev

/-- Specification of `bddAnd`: computes exact conjunction `bfAnd`. -/
theorem bddAnd_spec {n : ℕ} {st : IteState n} (hst : st.Inv) {f g : CEEdge ℕ}
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g) :
    (bddAnd st f g).1.Inv ∧ st.ut.Extends (bddAnd st f g).1.ut ∧
      ValidRef (bddAnd st f g).1.ut.nodes.length (bddAnd st f g).2 ∧
      (bddAnd st f g).1.ut.evalTableRef (bddAnd st f g).2 =
        bfAnd (st.ut.evalTableRef f) (st.ut.evalTableRef g) := by
  have h0 := validRef_zero st.ut.nodes.length
  refine ⟨seqIte_inv hst hf hg h0, seqIte_extends hst hf hg h0, seqIte_validRef hst hf hg h0, ?_⟩
  rw [bddAnd, seqIte_eval hst hf hg h0, UniqueTable.evalTableRef_zero, ← table4_row1]

/-- Specification of `bddOr`: computes exact disjunction `bfOr`. -/
theorem bddOr_spec {n : ℕ} {st : IteState n} (hst : st.Inv) {f g : CEEdge ℕ}
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g) :
    (bddOr st f g).1.Inv ∧ st.ut.Extends (bddOr st f g).1.ut ∧
      ValidRef (bddOr st f g).1.ut.nodes.length (bddOr st f g).2 ∧
      (bddOr st f g).1.ut.evalTableRef (bddOr st f g).2 =
        bfOr (st.ut.evalTableRef f) (st.ut.evalTableRef g) := by
  have h1 := validRef_one st.ut.nodes.length
  refine ⟨seqIte_inv hst hf h1 hg, seqIte_extends hst hf h1 hg, seqIte_validRef hst hf h1 hg, ?_⟩
  rw [bddOr, seqIte_eval hst hf h1 hg, UniqueTable.evalTableRef_one, ← table4_row7]

/-- Specification of `bddXor`: computes exact exclusive-or `bfXor`. -/
theorem bddXor_spec {n : ℕ} {st : IteState n} (hst : st.Inv) {f g : CEEdge ℕ}
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g) :
    (bddXor st f g).1.Inv ∧ st.ut.Extends (bddXor st f g).1.ut ∧
      ValidRef (bddXor st f g).1.ut.nodes.length (bddXor st f g).2 ∧
      (bddXor st f g).1.ut.evalTableRef (bddXor st f g).2 =
        bfXor (st.ut.evalTableRef f) (st.ut.evalTableRef g) := by
  refine ⟨seqIte_inv hst hf hg.complement hg, seqIte_extends hst hf hg.complement hg,
    seqIte_validRef hst hf hg.complement hg, ?_⟩
  rw [bddXor, seqIte_eval hst hf hg.complement hg, UniqueTable.evalTableRef_complement,
    ← table4_row6]

/-! ### Algorithm 1: Multi-Core `p_ite()` Fork-Join Operational Semantics (`main.tex:132-148`) -/

/-- Parallel fork-join task tree for multi-core `p_ite()` (`alg:para_ite`, `main.tex:135-145`):
`call f g h` forks two concurrent async futures (`future_t` and `future_e`) joined at `x`. -/
inductive ParTask (n : ℕ) where
  /-- A completed task holding its canonical BDD edge reference. -/
  | done (ref : CEEdge ℕ)
  /-- A pending `ITE(f, g, h)` task awaiting terminal resolution or parallel fork. -/
  | call (f g h : CEEdge ℕ)
  /-- A fork-join barrier awaiting two concurrent subtasks (`future_t` and `future_e`) at `x`. -/
  | join (x : Fin n) (left right : ParTask n)

/-- Small-step concurrent execution relation for `p_ite()` (`main.tex:135-148`): workers may
arbitrarily interleave steps of `left` (`future_t`) and `right` (`future_e`), synchronizing
solely through atomic `updateUtable` operations on the shared `UniqueTable`. -/
inductive ParStep {n : ℕ} :
    UniqueTable n × ParTask n → UniqueTable n × ParTask n → Prop
  /-- Resolve a terminal `ITE` case without forking. -/
  | terminal {ut : UniqueTable n} {f g h r : CEEdge ℕ} :
      terminalCase? f g h = some r →
      ParStep (ut, .call f g h) (ut, .done r)
  /-- Fork `future_t` and `future_e` on cofactors at `x = top(f, g, h)` (`main.tex:138-142`). -/
  | fork {ut : UniqueTable n} {f g h : CEEdge ℕ} (x : Fin n) :
      x.val = minLevel ut f g h →
      terminalCase? f g h = none →
      ParStep (ut, .call f g h)
        (ut, .join x
          (.call (ut.cofactorRef f x true) (ut.cofactorRef g x true) (ut.cofactorRef h x true))
          (.call (ut.cofactorRef f x false) (ut.cofactorRef g x false) (ut.cofactorRef h x false)))
  /-- A worker thread advances the left (`future_t`) subtask. -/
  | stepLeft {ut ut' : UniqueTable n} {x : Fin n} {l l' r : ParTask n} :
      ParStep (ut, l) (ut', l') →
      ParStep (ut, .join x l r) (ut', .join x l' r)
  /-- A worker thread advances the right (`future_e`) subtask. -/
  | stepRight {ut ut' : UniqueTable n} {x : Fin n} {l r r' : ParTask n} :
      ParStep (ut, r) (ut', r') →
      ParStep (ut, .join x l r) (ut', .join x l r')
  /-- Both futures completed (`Await.result()`); commit the canonical node via `updateUtable`. -/
  | joinDone {ut : UniqueTable n} {x : Fin n} {t e : CEEdge ℕ} :
      ParStep (ut, .join x (.done t) (.done e))
        ((ut.updateUtable x t e).1, .done (ut.updateUtable x t e).2)

/-- Reflexive-transitive closure of `ParStep`, capturing arbitrary multi-core schedules. -/
inductive ParSteps {n : ℕ} :
    UniqueTable n × ParTask n → UniqueTable n × ParTask n → Prop
  /-- Zero steps. -/
  | refl (p : UniqueTable n × ParTask n) : ParSteps p p
  /-- One atomic parallel step followed by zero or more steps. -/
  | tail {p₁ p₂ p₃ : UniqueTable n × ParTask n} :
      ParSteps p₁ p₂ → ParStep p₂ p₃ → ParSteps p₁ p₃

/-- Concatenation of multi-step parallel executions. -/
theorem ParSteps.trans {n : ℕ} {p₁ p₂ p₃ : UniqueTable n × ParTask n}
    (h₁ : ParSteps p₁ p₂) (h₂ : ParSteps p₂ p₃) : ParSteps p₁ p₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact .tail ih hstep

/-- Lift a multi-step execution of the left subtask inside `ParTask.join`. -/
theorem ParSteps.mapLeft {n : ℕ} {ut ut' : UniqueTable n} {x : Fin n} {l l' r : ParTask n}
    (h : ParSteps (ut, l) (ut', l')) : ParSteps (ut, .join x l r) (ut', .join x l' r) := by
  generalize hp₁ : (ut, l) = p₁ at h
  generalize hp₂ : (ut', l') = p₂ at h
  induction h generalizing ut l ut' l' with
  | refl =>
    subst hp₁
    cases hp₂
    exact .refl _
  | @tail q _ _ hstep ih =>
    rcases q with ⟨utMid, lMid⟩
    cases hp₁; cases hp₂
    exact .tail (ih rfl rfl) (.stepLeft hstep)

/-- Lift a multi-step execution of the right subtask inside `ParTask.join`. -/
theorem ParSteps.mapRight {n : ℕ} {ut ut' : UniqueTable n} {x : Fin n} {l r r' : ParTask n}
    (h : ParSteps (ut, r) (ut', r')) : ParSteps (ut, .join x l r) (ut', .join x l r') := by
  generalize hp₁ : (ut, r) = p₁ at h
  generalize hp₂ : (ut', r') = p₂ at h
  induction h generalizing ut r ut' r' with
  | refl =>
    subst hp₁
    cases hp₂
    exact .refl _
  | @tail q _ _ hstep ih =>
    rcases q with ⟨utMid, rMid⟩
    cases hp₁; cases hp₂
    exact .tail (ih rfl rfl) (.stepRight hstep)

/-- Semantic task specification invariant: every active node in a `ParTask` tree computes its
designated Boolean function with all variable levels at least `lv`. -/
def TaskSpec {n : ℕ} (ut : UniqueTable n) : ParTask n → BooleanFunction n → ℕ → Prop
  | .done r, fn, lv =>
    ValidRef ut.nodes.length r ∧ ut.evalTableRef r = fn ∧ lv ≤ ut.refLevel r
  | .call f g h, fn, lv =>
    ValidRef ut.nodes.length f ∧ ValidRef ut.nodes.length g ∧ ValidRef ut.nodes.length h ∧
      iteOp (ut.evalTableRef f) (ut.evalTableRef g) (ut.evalTableRef h) = fn ∧
      lv ≤ minLevel ut f g h
  | .join x l r, fn, lv =>
    ∃ fnL fnR : BooleanFunction n,
      TaskSpec ut l fnL (x.val + 1) ∧ TaskSpec ut r fnR (x.val + 1) ∧
        iteOp (bfVar x) fnL fnR = fn ∧ lv ≤ x.val

/-- Monotone table extensions preserve `TaskSpec`. -/
theorem TaskSpec.of_extends {n : ℕ} {ut ut' : UniqueTable n} (hut : ut.Inv)
    (hext : ut.Extends ut') :
    ∀ {task : ParTask n} {fn : BooleanFunction n} {lv : ℕ},
      TaskSpec ut task fn lv → TaskSpec ut' task fn lv
  | .done r, fn, lv, ⟨hr, heval, hlv⟩ =>
    ⟨hr.mono hext.length_le,
      by rw [UniqueTable.evalTableRef_of_extends hut hext hr]; exact heval,
      by rw [UniqueTable.refLevel_of_extends hext hr]; exact hlv⟩
  | .call f g h, fn, lv, ⟨hf, hg, hh, heval, hlv⟩ =>
    ⟨hf.mono hext.length_le, hg.mono hext.length_le, hh.mono hext.length_le,
      by rw [UniqueTable.evalTableRef_of_extends hut hext hf,
          UniqueTable.evalTableRef_of_extends hut hext hg,
          UniqueTable.evalTableRef_of_extends hut hext hh]; exact heval,
      by rw [minLevel_of_extends hext hf hg hh]; exact hlv⟩
  | .join x l r, fn, lv, ⟨fnL, fnR, hl, hr, heq, hlv⟩ =>
    ⟨fnL, fnR, hl.of_extends hut hext, hr.of_extends hut hext, heq, hlv⟩

/-- Every single concurrent step preserves `UniqueTable.Inv`, extends `ut`, and preserves
`TaskSpec`. -/
theorem parStep_inv {n : ℕ} {ut ut' : UniqueTable n} {task task' : ParTask n}
    (hstep : ParStep (ut, task) (ut', task')) (hut : ut.Inv)
    {fn : BooleanFunction n} {lv : ℕ} (hspec : TaskSpec ut task fn lv) :
    ut'.Inv ∧ ut.Extends ut' ∧ TaskSpec ut' task' fn lv := by
  generalize hp₁ : (ut, task) = p₁ at hstep
  generalize hp₂ : (ut', task') = p₂ at hstep
  induction hstep generalizing ut ut' task task' fn lv with
  | @terminal ut₀ f g h r hterm =>
    cases hp₁; cases hp₂
    rcases hspec with ⟨hf, hg, hh, heval, hlv⟩
    refine ⟨hut, UniqueTable.Extends.refl _, terminalCase_validRef hf hg hh hterm, ?_, ?_⟩
    · rw [terminalCase_eval ut₀ hterm, heval]
    · exact le_trans hlv (minLevel_le_of_terminalCase ut₀ hterm)
  | @fork ut₀ f g h x hx hterm =>
    cases hp₁; cases hp₂
    rcases hspec with ⟨hf, hg, hh, heval, hlv⟩
    have hxf : x.val ≤ ut₀.refLevel f := by
      rw [hx]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    have hxg : x.val ≤ ut₀.refLevel g := by
      rw [hx]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    have hxh : x.val ≤ ut₀.refLevel h := by
      rw [hx]; exact min_le_right _ _
    have hlv' : lv ≤ x.val := by rw [hx]; exact hlv
    refine ⟨hut, UniqueTable.Extends.refl _,
      iteOp (cofactor (ut₀.evalTableRef f) x true) (cofactor (ut₀.evalTableRef g) x true)
        (cofactor (ut₀.evalTableRef h) x true),
      iteOp (cofactor (ut₀.evalTableRef f) x false) (cofactor (ut₀.evalTableRef g) x false)
        (cofactor (ut₀.evalTableRef h) x false),
      ?_, ?_, ?_, hlv'⟩
    · refine ⟨ut₀.validRef_cofactorRef hut hf x true, ut₀.validRef_cofactorRef hut hg x true,
        ut₀.validRef_cofactorRef hut hh x true, ?_, ?_⟩
      · rw [ut₀.evalTableRef_cofactorRef hut hf hxf true,
          ut₀.evalTableRef_cofactorRef hut hg hxg true,
          ut₀.evalTableRef_cofactorRef hut hh hxh true]
      · exact Nat.succ_le_of_lt (lt_min
          (lt_min (ut₀.lt_refLevel_cofactorRef hut hxf true)
            (ut₀.lt_refLevel_cofactorRef hut hxg true))
          (ut₀.lt_refLevel_cofactorRef hut hxh true))
    · refine ⟨ut₀.validRef_cofactorRef hut hf x false, ut₀.validRef_cofactorRef hut hg x false,
        ut₀.validRef_cofactorRef hut hh x false, ?_, ?_⟩
      · rw [ut₀.evalTableRef_cofactorRef hut hf hxf false,
          ut₀.evalTableRef_cofactorRef hut hg hxg false,
          ut₀.evalTableRef_cofactorRef hut hh hxh false]
      · exact Nat.succ_le_of_lt (lt_min
          (lt_min (ut₀.lt_refLevel_cofactorRef hut hxf false)
            (ut₀.lt_refLevel_cofactorRef hut hxg false))
          (ut₀.lt_refLevel_cofactorRef hut hxh false))
    · rw [← iteOp_rec, heval]
  | @stepLeft ut₀ ut₁ x l l' r _ ih =>
    cases hp₁; cases hp₂
    rcases hspec with ⟨fnL, fnR, hl, hr, heq, hlv⟩
    obtain ⟨hut₁, hext, hl'⟩ := ih hut hl rfl rfl
    exact ⟨hut₁, hext, fnL, fnR, hl', hr.of_extends hut hext, heq, hlv⟩
  | @stepRight ut₀ ut₁ x l r r' _ ih =>
    cases hp₁; cases hp₂
    rcases hspec with ⟨fnL, fnR, hl, hr, heq, hlv⟩
    obtain ⟨hut₁, hext, hr'⟩ := ih hut hr rfl rfl
    exact ⟨hut₁, hext, fnL, fnR, hl.of_extends hut hext, hr', heq, hlv⟩
  | @joinDone ut₀ x t e =>
    cases hp₁; cases hp₂
    rcases hspec with ⟨fnL, fnR, ⟨ht_v, ht_ev, ht_lv⟩, ⟨he_v, he_ev, he_lv⟩, heq, hlv⟩
    have ht_lt : x.val < ut₀.refLevel t := Nat.lt_of_succ_le ht_lv
    have he_lt : x.val < ut₀.refLevel e := Nat.lt_of_succ_le he_lv
    refine ⟨ut₀.updateUtable_inv hut x t e ht_v he_v ht_lt he_lt,
      ut₀.updateUtable_extends x t e, ut₀.updateUtable_validRef x t e he_v, ?_, ?_⟩
    · rw [ut₀.updateUtable_eval hut x t e ht_v he_v ht_lt he_lt, ht_ev, he_ev, heq]
    · exact le_trans hlv (ut₀.le_refLevel_updateUtable x t e he_lt)

/-- **Soundness and canonicity of multi-core `p_ite()` under arbitrary interleavings**
(`alg:para_ite`, `main.tex:135-148`): any terminating parallel execution from a valid unique table
preserves Minato-canonicity and computes `ITE(eval f, eval g, eval h)`. -/
theorem parSteps_sound {n : ℕ} {ut ut' : UniqueTable n} {f g h r : CEEdge ℕ}
    (hut : ut.Inv) (hf : ValidRef ut.nodes.length f) (hg : ValidRef ut.nodes.length g)
    (hh : ValidRef ut.nodes.length h)
    (hrun : ParSteps (ut, .call f g h) (ut', .done r)) :
    ut'.Inv ∧ ut.Extends ut' ∧ ValidRef ut'.nodes.length r ∧
      ut'.evalTableRef r =
        iteOp (ut.evalTableRef f) (ut.evalTableRef g) (ut.evalTableRef h) := by
  have hgen : ∀ (p₁ p₂ : UniqueTable n × ParTask n),
      ParSteps p₁ p₂ → p₁.1.Inv →
      ∀ (fn : BooleanFunction n) (lv : ℕ), TaskSpec p₁.1 p₁.2 fn lv →
      p₂.1.Inv ∧ p₁.1.Extends p₂.1 ∧ TaskSpec p₂.1 p₂.2 fn lv := by
    intro p₁ p₂ h
    induction h with
    | refl => intro hp fn lv hsp; exact ⟨hp, UniqueTable.Extends.refl _, hsp⟩
    | tail _ hstep ih =>
      intro hp₁ fn lv hsp₁
      obtain ⟨hp₂, hext₁₂, hsp₂⟩ := ih hp₁ fn lv hsp₁
      obtain ⟨hp₃, hext₂₃, hsp₃⟩ := parStep_inv hstep hp₂ hsp₂
      exact ⟨hp₃, hext₁₂.trans hext₂₃, hsp₃⟩
  have hinit : TaskSpec ut (.call f g h)
      (iteOp (ut.evalTableRef f) (ut.evalTableRef g) (ut.evalTableRef h)) 0 :=
    ⟨hf, hg, hh, rfl, Nat.zero_le _⟩
  obtain ⟨hut', hext, hr, hev, _⟩ := hgen _ _ hrun hut _ 0 hinit
  exact ⟨hut', hext, hr, hev⟩

/-- **Schedule invariance (`p_ite` vs `seq_ite`)**: under any multi-core interleaving schedule,
`p_ite()` computes the exact same Boolean function as sequential `seqIte`. -/
theorem parIte_eval_eq_seqIte {n : ℕ} {st : IteState n} {ut' : UniqueTable n}
    {f g h r : CEEdge ℕ} (hst : st.Inv)
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g)
    (hh : ValidRef st.ut.nodes.length h)
    (hrun : ParSteps (st.ut, .call f g h) (ut', .done r)) :
    ut'.evalTableRef r = (seqIte st f g h).1.ut.evalTableRef (seqIte st f g h).2 := by
  rw [(parSteps_sound hst.ut_inv hf hg hh hrun).2.2.2, seqIte_eval hst hf hg hh]

/-- **Canonical pointer uniqueness across schedules**: if a multi-core `p_ite()` execution and
sequential `seqIte` both embed into a common valid unique table `utCommon`, they return the exact
same canonical edge reference. -/
theorem parIte_ref_eq_seqIte_of_common_extension {n : ℕ} {st : IteState n}
    {ut' utCommon : UniqueTable n} {f g h r : CEEdge ℕ} (hst : st.Inv)
    (hf : ValidRef st.ut.nodes.length f) (hg : ValidRef st.ut.nodes.length g)
    (hh : ValidRef st.ut.nodes.length h)
    (hrun : ParSteps (st.ut, .call f g h) (ut', .done r))
    (hcommon : utCommon.Inv) (hextP : ut'.Extends utCommon)
    (hextS : (seqIte st f g h).1.ut.Extends utCommon) :
    r = (seqIte st f g h).2 := by
  obtain ⟨hut', _, hr, hevP⟩ := parSteps_sound hst.ut_inv hf hg hh hrun
  have hstS := seqIte_inv hst hf hg hh
  have hrS := seqIte_validRef hst hf hg hh
  have hevS := seqIte_eval hst hf hg hh
  apply utCommon.evalTableRef_injective hcommon (hr.mono hextP.length_le)
    (hrS.mono hextS.length_le)
  rw [UniqueTable.evalTableRef_of_extends hut' hextP hr,
    UniqueTable.evalTableRef_of_extends hstS.ut_inv hextS hrS, hevP, hevS]

/-- **Termination / progress of multi-core `p_ite()` under both left-first and right-first
schedules**: parameterized by `rightFirst : Bool`, every valid call terminates in finitely many
parallel steps. -/
theorem exists_parSteps_of_schedule {n : ℕ} (rightFirst : Bool) :
    ∀ (k : ℕ) (ut : UniqueTable n) (f g h : CEEdge ℕ),
      ut.Inv → ValidRef ut.nodes.length f → ValidRef ut.nodes.length g →
      ValidRef ut.nodes.length h → n - minLevel ut f g h ≤ k →
      ∃ ut' r, ParSteps (ut, .call f g h) (ut', .done r) := by
  intro k
  induction k with
  | zero =>
    intro ut f g h _ hf _ _ hk
    cases hterm : terminalCase? f g h with
    | some r => exact ⟨ut, r, .tail (.refl _) (.terminal hterm)⟩
    | none =>
      have hlt := minLevel_lt_of_terminalCase_none hf hterm
      omega
  | succ k ih =>
    intro ut f g h hut hf hg hh hk
    cases hterm : terminalCase? f g h with
    | some r => exact ⟨ut, r, .tail (.refl _) (.terminal hterm)⟩
    | none =>
      have hlt := minLevel_lt_of_terminalCase_none hf hterm
      set x : Fin n := ⟨minLevel ut f g h, hlt⟩
      have hxval : x.val = minLevel ut f g h := rfl
      have hxf : x.val ≤ ut.refLevel f := le_trans (min_le_left _ _) (min_le_left _ _)
      have hxg : x.val ≤ ut.refLevel g := le_trans (min_le_left _ _) (min_le_right _ _)
      have hxh : x.val ≤ ut.refLevel h := min_le_right _ _
      set ft := ut.cofactorRef f x true
      set gt := ut.cofactorRef g x true
      set ht := ut.cofactorRef h x true
      set fe := ut.cofactorRef f x false
      set ge := ut.cofactorRef g x false
      set he := ut.cofactorRef h x false
      have hft_v := ut.validRef_cofactorRef hut hf x true
      have hgt_v := ut.validRef_cofactorRef hut hg x true
      have hht_v := ut.validRef_cofactorRef hut hh x true
      have hfe_v := ut.validRef_cofactorRef hut hf x false
      have hge_v := ut.validRef_cofactorRef hut hg x false
      have hhe_v := ut.validRef_cofactorRef hut hh x false
      have hminT : x.val < minLevel ut ft gt ht :=
        lt_min (lt_min (ut.lt_refLevel_cofactorRef hut hxf true)
          (ut.lt_refLevel_cofactorRef hut hxg true)) (ut.lt_refLevel_cofactorRef hut hxh true)
      have hminE : x.val < minLevel ut fe ge he :=
        lt_min (lt_min (ut.lt_refLevel_cofactorRef hut hxf false)
          (ut.lt_refLevel_cofactorRef hut hxg false)) (ut.lt_refLevel_cofactorRef hut hxh false)
      have hfork : ParStep (ut, .call f g h) (ut, .join x (.call ft gt ht) (.call fe ge he)) :=
        ParStep.fork x hxval hterm
      cases rightFirst
      · obtain ⟨ut₁, t, hrunL⟩ := ih ut ft gt ht hut hft_v hgt_v hht_v (by omega)
        obtain ⟨hut₁, hext₁, _, _⟩ := parSteps_sound hut hft_v hgt_v hht_v hrunL
        have hminE₁ : minLevel ut₁ fe ge he = minLevel ut fe ge he :=
          minLevel_of_extends hext₁ hfe_v hge_v hhe_v
        obtain ⟨ut₂, e, hrunR⟩ := ih ut₁ fe ge he hut₁
          (hfe_v.mono hext₁.length_le) (hge_v.mono hext₁.length_le)
          (hhe_v.mono hext₁.length_le) (by omega)
        refine ⟨(ut₂.updateUtable x t e).1, (ut₂.updateUtable x t e).2, ?_⟩
        exact ((ParSteps.tail (.refl _) hfork).trans hrunL.mapLeft).trans
          (hrunR.mapRight.trans (.tail (.refl _) .joinDone))
      · obtain ⟨ut₁, e, hrunR⟩ := ih ut fe ge he hut hfe_v hge_v hhe_v (by omega)
        obtain ⟨hut₁, hext₁, _, _⟩ := parSteps_sound hut hfe_v hge_v hhe_v hrunR
        have hminT₁ : minLevel ut₁ ft gt ht = minLevel ut ft gt ht :=
          minLevel_of_extends hext₁ hft_v hgt_v hht_v
        obtain ⟨ut₂, t, hrunL⟩ := ih ut₁ ft gt ht hut₁
          (hft_v.mono hext₁.length_le) (hgt_v.mono hext₁.length_le)
          (hht_v.mono hext₁.length_le) (by omega)
        refine ⟨(ut₂.updateUtable x t e).1, (ut₂.updateUtable x t e).2, ?_⟩
        exact ((ParSteps.tail (.refl _) hfork).trans hrunR.mapRight).trans
          (hrunL.mapLeft.trans (.tail (.refl _) .joinDone))

/-- Left-first parallel execution exists for every valid `ITE` call
(Algorithm 1, `main.tex:139-142`). -/
theorem exists_parSteps_leftFirst {n : ℕ} {ut : UniqueTable n} {f g h : CEEdge ℕ}
    (hut : ut.Inv) (hf : ValidRef ut.nodes.length f) (hg : ValidRef ut.nodes.length g)
    (hh : ValidRef ut.nodes.length h) :
    ∃ ut' r, ParSteps (ut, .call f g h) (ut', .done r) :=
  exists_parSteps_of_schedule false n ut f g h hut hf hg hh (Nat.sub_le _ _)

/-- Right-first parallel execution exists for every valid `ITE` call, demonstrating full schedule
independence of `p_ite()`. -/
theorem exists_parSteps_rightFirst {n : ℕ} {ut : UniqueTable n} {f g h : CEEdge ℕ}
    (hut : ut.Inv) (hf : ValidRef ut.nodes.length f) (hg : ValidRef ut.nodes.length g)
    (hh : ValidRef ut.nodes.length h) :
    ∃ ut' r, ParSteps (ut, .call f g h) (ut', .done r) :=
  exists_parSteps_of_schedule true n ut f g h hut hf hg hh (Nat.sub_le _ _)

/-- Concrete non-degenerate witness for Algorithm 4 (`seqIte`) and Algorithm 1 (`p_ite()`):
constructing `x₀ ⊕ x₁` on a 2-variable unique table admits both left-first and right-first
parallel executions producing valid Minato-canonical tables evaluating to
`bfXor (bfVar 0) (bfVar 1)` in agreement with `seqIte`. -/
theorem parIte_xor_witness :
    let s₁ := bddVar (IteState.empty 2) 0
    let s₂ := bddVar s₁.1 1
    let seqRes := bddXor s₂.1 s₁.2 s₂.2
    seqRes.1.Inv ∧
      seqRes.1.ut.evalTableRef seqRes.2 = bfXor (bfVar 0) (bfVar 1) ∧
      ∃ utP rP, ParSteps (s₂.1.ut, .call s₁.2 s₂.2.complement s₂.2) (utP, .done rP) ∧
        utP.Inv ∧ utP.evalTableRef rP = seqRes.1.ut.evalTableRef seqRes.2 := by
  dsimp only
  obtain ⟨hst₁, _, hx0_v, hx0_ev⟩ := bddVar_spec (IteState.inv_empty 2) (0 : Fin 2)
  obtain ⟨hst₂, hext₁₂, hx1_v, hx1_ev⟩ := bddVar_spec hst₁ (1 : Fin 2)
  have hx0_v2 : ValidRef (bddVar (bddVar (IteState.empty 2) 0).1 1).1.ut.nodes.length
      (bddVar (IteState.empty 2) 0).2 := hx0_v.mono hext₁₂.length_le
  obtain ⟨hseq_inv, _, _, hseq_ev⟩ := bddXor_spec hst₂ hx0_v2 hx1_v
  have hseq_fn :
      (bddXor (bddVar (bddVar (IteState.empty 2) 0).1 1).1
        (bddVar (IteState.empty 2) 0).2
        (bddVar (bddVar (IteState.empty 2) 0).1 1).2).1.ut.evalTableRef
      (bddXor (bddVar (bddVar (IteState.empty 2) 0).1 1).1
        (bddVar (IteState.empty 2) 0).2
        (bddVar (bddVar (IteState.empty 2) 0).1 1).2).2 =
      bfXor (bfVar 0) (bfVar 1) := by
    rw [hseq_ev, UniqueTable.evalTableRef_of_extends hst₁.ut_inv hext₁₂ hx0_v, hx0_ev, hx1_ev]
  obtain ⟨utP, rP, hrun⟩ :=
    exists_parSteps_rightFirst hst₂.ut_inv hx0_v2 hx1_v.complement hx1_v
  obtain ⟨hutP, _, _, _⟩ := parSteps_sound hst₂.ut_inv hx0_v2 hx1_v.complement hx1_v hrun
  exact ⟨hseq_inv, hseq_fn, utP, rP, hrun, hutP,
    parIte_eval_eq_seqIte hst₂ hx0_v2 hx1_v.complement hx1_v hrun⟩

end Papers.arxiv_2305_00039
