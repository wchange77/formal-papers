module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.RelClasses
public import Papers.arxiv_2610_12371.ContourTree
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.SimplifiedMergeTree
public import Papers.arxiv_2610_12371.SimulationOfSimplicity

import Mathlib.Tactic.Linarith

/-!
# 0-Dimensional Persistence Diagrams and Elder-Rule Congruence

Formalizes sublevel and superlevel 0-dimensional persistence diagrams `persistenceDiagram0D`
(and tie-breaking `*By` / Simulation of Simplicity `*SOS` variants), proving that the essential
global `(min, max)` pair is emitted once and proving persistence-diagram congruence under
simplified merge/split tree equivalence from Sections 2.2, 3.2, and Appendix A.4.2 of Gorski,
Liang, Guo, and Wang (`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.sublevelPersistencePairs`,
  `Papers.arxiv_2610_12371.sublevelPersistencePairsBy`,
  `Papers.arxiv_2610_12371.superlevelPersistencePairs`,
  `Papers.arxiv_2610_12371.superlevelPersistencePairsBy`: sublevel and non-global superlevel
  0-dimensional persistence pairs.
- `Papers.arxiv_2610_12371.persistenceDiagram0D`,
  `Papers.arxiv_2610_12371.persistenceDiagram0DBy`,
  `Papers.arxiv_2610_12371.persistenceDiagram0DSOS`: combined 0-dimensional persistence
  diagram and Simulation of Simplicity tie-broken variant.
- `Papers.arxiv_2610_12371.elderDeathBy_eq_of_mergeTree_congr`,
  `Papers.arxiv_2610_12371.persistenceDiagram0DBy_congr`,
  `Papers.arxiv_2610_12371.elderDeath_eq_of_mergeTree_congr`,
  `Papers.arxiv_2610_12371.persistenceDiagram0D_congr`: Elder-rule death vertex invariance and
  0-dimensional persistence diagram congruence.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section PersistenceDiagram0D

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private lemma pd_neg_lt_rel_eq (f : V → ℝ) :
    (fun u v : V ↦ f v < f u) = (fun u v : V ↦ (-f u) < (-f v)) :=
  funext₂ fun _ _ ↦ propext neg_lt_neg_iff.symm

omit [DecidableEq V] [Fintype V] in
private lemma pd_lt_extend_iff_of_ne (g : V → ℝ) (r : V → V → Prop) [IsStrictTotalOrder V r]
    (hr : ∀ {u v : V}, g u < g v → r u v) {u v : V} (hne : g u ≠ g v) :
    r u v ↔ g u < g v :=
  ⟨fun huv ↦ (lt_or_gt_of_ne hne).resolve_right fun hgt ↦ asymm_of r huv (hr hgt), hr⟩

private lemma compMinBy_edgePath_pd {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (s w : V) : EdgePathIn K (fun z ↦ lt z s) w (compMinBy K lt s w) :=
  (mem_sublevelCompBy_iff K).mp (compMinBy_mem K lt s w)

private lemma compMinBy_le_f_pd {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) (s w : V) {z : V} (hz : z ∈ sublevelCompBy K lt s w) :
    f (compMinBy K lt s w) ≤ f z := by
  by_contra hnot
  exact compMinBy_not_lt K lt s w hz (hlt (not_le.mp hnot))

omit [DecidableEq V] [Fintype V] in
private lemma lt_of_lt_of_not_lt_pd {lt : V → V → Prop} [IsStrictTotalOrder V lt] (a b c : V)
    (hab : lt a b) (hcb : ¬ lt c b) : lt a c := by
  rcases trichotomous_of lt b c with h | rfl | h
  · exact trans_of lt hab h
  · exact hab
  · exact absurd h hcb

/-- Sublevel 0-dimensional persistence pairs `(birth, death)` under strict total order `lt`. -/
noncomputable def sublevelPersistencePairsBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) : Multiset (ℝ × ℝ) := by
  classical
  exact ((Finset.univ : Finset V).filter (IsSimplifiedMinBy K f lt ε)).val.map fun m ↦
    (f m, f (elderDeathBy K lt m))

/-- Superlevel 0-dimensional persistence pairs `(death, birth)` under strict total order `lt`,
excluding `globalMaxBy lt` so the essential global `(min, max)` pair is emitted only once. -/
noncomputable def superlevelPersistencePairsBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) : Multiset (ℝ × ℝ) := by
  classical
  exact ((Finset.univ : Finset V).filter fun m ↦
      IsSimplifiedMaxBy K f lt ε m ∧ ¬ IsGlobalMaxBy lt m).val.map fun m ↦
    (f (elderDeathBy K (fun u v ↦ lt v u) m), f m)

/-- Combined 0-dimensional persistence diagram `D_ε(f)` under strict total order `lt`. -/
noncomputable def persistenceDiagram0DBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) : Multiset (ℝ × ℝ) :=
  sublevelPersistencePairsBy K f lt ε + superlevelPersistencePairsBy K f lt ε

/-- SOS-tie-broken 0-dimensional persistence diagram. -/
noncomputable def persistenceDiagram0DSOS [Nonempty V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (ε : ℝ) : Multiset (ℝ × ℝ) :=
  persistenceDiagram0DBy K f (sosRel e f) ε

/-- Sublevel 0-dimensional persistence pairs `(birth, death)` of `f` at threshold `ε`:
each surviving local minimum `m` pairs with `elderDeath K f m`. -/
noncomputable def sublevelPersistencePairs [Nonempty V] (f : V → ℝ) (ε : ℝ) :
    Multiset (ℝ × ℝ) := by
  classical
  exact ((Finset.univ : Finset V).filter (IsSimplifiedMin K f ε)).val.map fun m ↦
    (f m, f (elderDeath K f m))

/-- Superlevel 0-dimensional persistence pairs `(death, birth)` of `f` at threshold `ε`:
each non-global surviving local maximum `m` pairs with `elderDeath K (-f) m`. -/
noncomputable def superlevelPersistencePairs [Nonempty V] (f : V → ℝ) (ε : ℝ) :
    Multiset (ℝ × ℝ) := by
  classical
  exact ((Finset.univ : Finset V).filter fun m ↦
      IsSimplifiedMax K f ε m ∧ ¬ IsGlobalMax f m).val.map fun m ↦
    (f (elderDeath K (fun v ↦ -f v) m), f m)

/-- Combined 0-dimensional persistence diagram `D_ε(f)` of sublevel and superlevel pairs. -/
noncomputable def persistenceDiagram0D [Nonempty V] (f : V → ℝ) (ε : ℝ) : Multiset (ℝ × ℝ) :=
  sublevelPersistencePairs K f ε + superlevelPersistencePairs K f ε

/-- Cardinality of `persistenceDiagram0D K f ε` equals the number of surviving sublevel local
minima plus the number of non-global surviving superlevel local maxima. -/
theorem persistenceDiagram0D_card [Nonempty V] (f : V → ℝ) (ε : ℝ) :
    (persistenceDiagram0D K f ε).card =
      Nat.card { m : V // IsSimplifiedMin K f ε m } +
        Nat.card { m : V // IsSimplifiedMax K f ε m ∧ ¬ IsGlobalMax f m } := by
  classical
  simp only [persistenceDiagram0D, sublevelPersistencePairs, superlevelPersistencePairs,
    Multiset.card_add, Multiset.card_map, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_def, Finset.filter_val]

/-- Explicit `Finset` cardinality formula for `persistenceDiagram0D K f ε` given exact finite sets
of surviving sublevel minima `s₁` and non-global surviving superlevel maxima `s₂`. -/
theorem persistenceDiagram0D_card_of_eq [Nonempty V] {f : V → ℝ} {ε : ℝ} {s₁ s₂ : Finset V}
    (h₁ : ∀ m : V, m ∈ s₁ ↔ IsSimplifiedMin K f ε m)
    (h₂ : ∀ m : V, m ∈ s₂ ↔ IsSimplifiedMax K f ε m ∧ ¬ IsGlobalMax f m) :
    (persistenceDiagram0D K f ε).card = s₁.card + s₂.card := by
  classical
  rw [persistenceDiagram0D_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hs₁ : (Finset.univ : Finset V).filter (IsSimplifiedMin K f ε) = s₁ := by
    ext m; simp [h₁ m]
  have hs₂ : (Finset.univ : Finset V).filter
      (fun m ↦ IsSimplifiedMax K f ε m ∧ ¬ IsGlobalMax f m) = s₂ := by
    ext m; simp [h₂ m]
  rw [hs₁, hs₂]

private lemma persistenceDiagram0DBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) :
    persistenceDiagram0DBy K f r₁ ε = persistenceDiagram0DBy K f r₂ ε := by
  subst hr; rfl

/-- When `f` is vertex-injective, `persistenceDiagram0DBy` for `<` coincides with
`persistenceDiagram0D`. -/
theorem persistenceDiagram0DBy_lt_eq_persistenceDiagram0D [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) :
    @persistenceDiagram0DBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε = persistenceDiagram0D K f ε := by
  classical
  have := isStrictTotalOrder_lt_of_injective hinj
  have hsub_f : (Finset.univ : Finset V).filter
      (@IsSimplifiedMinBy V K _ _ _ f (fun u v ↦ f u < f v) _ ε) =
      (Finset.univ : Finset V).filter (IsSimplifiedMin K f ε) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isSimplifiedMinBy_eq_isSimplifiedMin K hinj]
  have hsup_f : (Finset.univ : Finset V).filter (fun m ↦
      @IsSimplifiedMaxBy V K _ _ _ f (fun u v ↦ f u < f v) _ ε m ∧
      ¬ IsGlobalMaxBy (fun u v ↦ f u < f v) m) =
      (Finset.univ : Finset V).filter (fun m ↦ IsSimplifiedMax K f ε m ∧ ¬ IsGlobalMax f m) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isSimplifiedMaxBy_eq_isSimplifiedMax K hinj, isGlobalMax_iff_isGlobalMaxBy]
  have hsub : @sublevelPersistencePairsBy V K _ _ _ f (fun u v ↦ f u < f v) _ ε =
      sublevelPersistencePairs K f ε := by
    simp only [sublevelPersistencePairsBy, sublevelPersistencePairs, hsub_f]
    refine Multiset.map_congr rfl fun m _ ↦ ?_
    rw [elderDeathBy_eq_elderDeath K hinj]
  have hsup : @superlevelPersistencePairsBy V K _ _ _ f (fun u v ↦ f u < f v) _ ε =
      superlevelPersistencePairs K f ε := by
    simp only [superlevelPersistencePairsBy, superlevelPersistencePairs, hsup_f]
    refine Multiset.map_congr rfl fun m _ ↦ ?_
    rw [elderDeathBy_flip_eq_elderDeath_neg K hinj]
  rw [persistenceDiagram0DBy, persistenceDiagram0D, hsub, hsup]

/-- When `f` is vertex-injective, `persistenceDiagram0DSOS` coincides with `persistenceDiagram0D`.
-/
theorem persistenceDiagram0DSOS_eq_persistenceDiagram0D [Nonempty V]
    (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} (hinj : Function.Injective f) (ε : ℝ) :
    persistenceDiagram0DSOS K e f ε = persistenceDiagram0D K f ε := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact (persistenceDiagram0DBy_congr_rel K f (sosRel_eq_lt e hinj) ε).trans
    (persistenceDiagram0DBy_lt_eq_persistenceDiagram0D K hinj ε)

private lemma elderDeathBy_isSimplifiedMergeNodeBy_and_witness [Nonempty V]
    (hconn : IsConnectedComplex K) {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ} {m : V}
    (hm : IsSimplifiedMinBy K f lt ε m) :
    IsSimplifiedMergeNodeBy K f lt ε (elderDeathBy K lt m) ∧
      MergeTreeLeBy K lt m (elderDeathBy K lt m) ∧
      ((¬ ∃ c : V, IsSimplifiedMergeNodeBy K f lt ε c ∧ MergeTreeLeBy K lt m c ∧
          ∃ m' : V, IsSimplifiedMergeNodeBy K f lt ε m' ∧ MergeTreeLeBy K lt m' c ∧ lt m' m) →
        IsGlobalMaxBy lt (elderDeathBy K lt m)) ∧
      ((∃ c : V, IsSimplifiedMergeNodeBy K f lt ε c ∧ MergeTreeLeBy K lt m c ∧
          ∃ m' : V, IsSimplifiedMergeNodeBy K f lt ε m' ∧ MergeTreeLeBy K lt m' c ∧ lt m' m) →
        (∃ m' : V, IsSimplifiedMergeNodeBy K f lt ε m' ∧
          MergeTreeLeBy K lt m' (elderDeathBy K lt m) ∧ lt m' m) ∧
        ∀ c : V, IsSimplifiedMergeNodeBy K f lt ε c → MergeTreeLeBy K lt m c →
          (∃ m' : V, IsSimplifiedMergeNodeBy K f lt ε m' ∧ MergeTreeLeBy K lt m' c ∧ lt m' m) →
          ¬ lt c (elderDeathBy K lt m)) := by
  classical
  set s := elderDeathBy K lt m
  have hms : MergeTreeLeBy K lt m s := elderDeathBy_mergeTreeLeBy K hconn hm.1
  by_cases hcand : (deathCandidatesBy K lt m).Nonempty
  · obtain ⟨hs_mem, hs_min⟩ := elderDeathBy_spec_of_nonempty K hcand
    rw [mem_deathCandidatesBy_iff] at hs_mem
    have hm_le_s : ¬ lt s m := hs_mem.1
    set v := closedCompMinBy K lt s m
    have hv_lt_m : lt v m := (trichotomous_of lt v m).resolve_right
      (Or.rec hs_mem.2 (closedCompMinBy_not_lt K lt s m (self_mem_closedSublevelCompBy K lt s m)))
    have hm_ne_s : m ≠ s := fun heq ↦ hs_mem.2
      ((congrArg (fun u ↦ closedCompMinBy K lt u m) heq.symm).trans
        (closedCompMinBy_self_of_isLocalMinBy K hm.1))
    have hm_le_s_f : f m ≤ f s := le_of_not_lt_extend (lt := lt) (fun {_ _} h ↦ hlt h) hm_le_s
    have hv_le_m_f : f v ≤ f m := le_of_lt_extend (lt := lt) (fun {_ _} h ↦ hlt h) hv_lt_m
    have hpath : EdgePathIn K (fun z ↦ ¬ lt s z) m v :=
      (mem_closedSublevelCompBy_iff K).mp (closedCompMinBy_mem K lt s m)
    rcases edgePathBy_le_split K hm_ne_s hm_le_s hpath with
      ⟨_, hlt_p⟩ | ⟨w₁, hw₁, hmw₁, hvs | ⟨w₂, hw₂, hvw₂⟩⟩
    · exact absurd hlt_p (not_edgePath_lt_of_elderDeathBy K hcand hv_lt_m)
    · exact absurd (hvs ▸ hv_lt_m) hm_le_s
    · have hnotw12 : ¬ EdgePathIn K (fun z ↦ lt z s) w₁ w₂ := fun hw12 ↦
        not_edgePath_lt_of_elderDeathBy K hcand hv_lt_m (hmw₁.trans (hw12.trans hvw₂.symm))
      have hw1_lk := (mem_belowLinkVerticesBy_iff K).mp hw₁
      have hw2_lk := (mem_belowLinkVerticesBy_iff K).mp hw₂
      have hm_le_c1 : f (compMinBy K lt s w₁) ≤ f m :=
        compMinBy_le_f_pd K hlt s w₁ ((mem_sublevelCompBy_iff K).mpr hmw₁.symm)
      have hv_le_c2 : f (compMinBy K lt s w₂) ≤ f v :=
        compMinBy_le_f_pd K hlt s w₂ ((mem_sublevelCompBy_iff K).mpr hvw₂.symm)
      have hpers1 : ε < f s - f (compMinBy K lt s w₁) := by
        have hmp : ε < f s - f m := hm.2; linarith
      have hpers2 : ε < f s - f (compMinBy K lt s w₂) := by
        have hmp : ε < f s - f m := hm.2; linarith
      have hs_node : IsSimplifiedMergeNodeBy K f lt ε s :=
        Or.inr (Or.inl ⟨w₁, hw₁, w₂, hw₂, hnotw12, hpers1, hpers2⟩)
      set m' := compMinBy K lt s w₂
      have hm'_lt_m : lt m' m := by
        have hnot := compMinBy_not_lt K lt s w₂ ((mem_sublevelCompBy_iff K).mpr hvw₂.symm)
        rcases trichotomous_of lt m' v with h | h | h
        · exact trans_of lt h hv_lt_m
        · exact h ▸ hv_lt_m
        · exact absurd h hnot
      have hm'_min : IsLocalMinBy K lt m' := isLocalMinBy_compMinBy K lt hw2_lk.2
      have hm'_pers : ε < minPersistenceBy K f lt m' := by
        change ε < f (elderDeathBy K lt m') - f m'
        have hle : f s ≤ f (elderDeathBy K lt m') :=
          le_of_not_lt_extend (lt := lt) (fun {_ _} h ↦ hlt h) (le_elderDeathBy_compMinBy K lt s w₂)
        have hmp : ε < f s - f m := hm.2; linarith
      have hm'_node : IsSimplifiedMergeNodeBy K f lt ε m' := Or.inl ⟨hm'_min, hm'_pers⟩
      have hm'_mt : MergeTreeLeBy K lt m' s :=
        Or.inr ⟨lt_of_lt_of_not_lt_pd m' m s hm'_lt_m hm_le_s, w₂, hw2_lk.1, hw2_lk.2,
          (compMinBy_edgePath_pd K s w₂).symm⟩
      refine ⟨hs_node, hms, fun hnot ↦ False.elim (hnot ⟨s, hs_node, hms, m', hm'_node, hm'_mt,
          hm'_lt_m⟩), fun _ ↦ ⟨⟨m', hm'_node, hm'_mt, hm'_lt_m⟩,
          fun c _ hmc ⟨m₂, _, hm2c, hm2m⟩ ↦ ?_⟩⟩
      obtain ⟨hm_le_c, hmc_path⟩ := (mergeTreeLeBy_iff_edgePath K m c).mp hmc
      obtain ⟨_, hm2c_path⟩ := (mergeTreeLeBy_iff_edgePath K m₂ c).mp hm2c
      have hm_m2_mem : m₂ ∈ closedSublevelCompBy K lt c m :=
        (mem_closedSublevelCompBy_iff K).mpr (hmc_path.trans hm2c_path.symm)
      have hc_cand : c ∈ deathCandidatesBy K lt m := (mem_deathCandidatesBy_iff K).mpr
        ⟨hm_le_c, fun heq ↦ closedCompMinBy_not_lt K lt c m hm_m2_mem (by rw [heq]; exact hm2m)⟩
      exact hs_min c hc_cand
  · have hdef : s = globalMaxBy lt := elderDeathBy_eq_globalMaxBy K hcand
    refine ⟨hdef ▸ isSimplifiedMergeNodeBy_globalMaxBy K f lt ε, hms,
      fun _ ↦ hdef ▸ isGlobalMaxBy_globalMaxBy lt, ?_⟩
    rintro ⟨c, _, hmc, m', _, hm'c, hm'm⟩
    obtain ⟨hm_le_c, hmc_path⟩ := (mergeTreeLeBy_iff_edgePath K m c).mp hmc
    obtain ⟨_, hm'c_path⟩ := (mergeTreeLeBy_iff_edgePath K m' c).mp hm'c
    have hm_m'_mem : m' ∈ closedSublevelCompBy K lt c m :=
      (mem_closedSublevelCompBy_iff K).mpr (hmc_path.trans hm'c_path.symm)
    exact False.elim (hcand ⟨c, (mem_deathCandidatesBy_iff K).mpr
      ⟨hm_le_c, fun heq ↦ closedCompMinBy_not_lt K lt c m hm_m'_mem (by rw [heq]; exact hm'm)⟩⟩)

/-- Equality of Elder Rule death vertices `elderDeathBy K lt' m = elderDeathBy K lt m` without
requiring injectivity of `f'`. -/
theorem elderDeathBy_eq_of_mergeTree_congr [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt lt' : V → V → Prop}
    [IsStrictTotalOrder V lt] [IsStrictTotalOrder V lt']
    (hlt : ∀ {u v : V}, f u < f v → lt u v) (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {ε ε' : ℝ}
    (hmin_node : ∀ x, IsSimplifiedMinBy K f' lt' ε' x ↔ IsSimplifiedMinBy K f lt ε x)
    (hmerge_node : ∀ x, IsSimplifiedMergeNodeBy K f' lt' ε' x ↔ IsSimplifiedMergeNodeBy K f lt ε x)
    (hmerge_le : ∀ a b, IsSimplifiedMergeNodeBy K f lt ε a →
      IsSimplifiedMergeNodeBy K f lt ε b → (MergeTreeLeBy K lt' a b ↔ MergeTreeLeBy K lt a b))
    (hval : ∀ x, IsSimplifiedMergeNodeBy K f lt ε x → f' x = f x)
    {m : V} (hm : IsSimplifiedMinBy K f lt ε m) :
    elderDeathBy K lt' m = elderDeathBy K lt m := by
  have hm' : IsSimplifiedMinBy K f' lt' ε' m := (hmin_node m).mpr hm
  have hm_node : IsSimplifiedMergeNodeBy K f lt ε m := Or.inl hm
  obtain ⟨hs_node, hms, hglob, hspec⟩ :=
    elderDeathBy_isSimplifiedMergeNodeBy_and_witness K hconn hlt hm
  obtain ⟨hs'_node, hms', hglob', hspec'⟩ :=
    elderDeathBy_isSimplifiedMergeNodeBy_and_witness K hconn hlt' hm'
  set s := elderDeathBy K lt m
  set s' := elderDeathBy K lt' m
  have hs'_node_f : IsSimplifiedMergeNodeBy K f lt ε s' := (hmerge_node s').mp hs'_node
  have hms_f' : MergeTreeLeBy K lt' m s := (hmerge_le m s hm_node hs_node).mpr hms
  have hms'_f : MergeTreeLeBy K lt m s' := (hmerge_le m s' hm_node hs'_node_f).mp hms'
  have hlt_iff : ∀ {u : V}, IsSimplifiedMergeNodeBy K f lt ε u → (lt' u m ↔ lt u m) :=
    fun {u} hu ↦ by
      by_cases heq : u = m
      · subst heq; exact ⟨fun h ↦ absurd h (irrefl_of lt' u), fun h ↦ absurd h (irrefl_of lt u)⟩
      · have hne : f u ≠ f m := fun h ↦ heq (hinj h)
        have hne' : f' u ≠ f' m := by rw [hval u hu, hval m hm_node]; exact hne
        rw [pd_lt_extend_iff_of_ne f' lt' (fun {_ _} h ↦ hlt' h) hne',
          pd_lt_extend_iff_of_ne f lt (fun {_ _} h ↦ hlt h) hne, hval u hu, hval m hm_node]
  by_cases hex : ∃ c : V, IsSimplifiedMergeNodeBy K f lt ε c ∧ MergeTreeLeBy K lt m c ∧
      ∃ m' : V, IsSimplifiedMergeNodeBy K f lt ε m' ∧ MergeTreeLeBy K lt m' c ∧ lt m' m
  · obtain ⟨⟨m₁, hm1_node, hm1_mt, hm1_lt⟩, hmin_s⟩ := hspec hex
    have hex' : ∃ c : V, IsSimplifiedMergeNodeBy K f' lt' ε' c ∧ MergeTreeLeBy K lt' m c ∧
        ∃ m' : V, IsSimplifiedMergeNodeBy K f' lt' ε' m' ∧
          MergeTreeLeBy K lt' m' c ∧ lt' m' m :=
      ⟨s, (hmerge_node s).mpr hs_node, hms_f', m₁, (hmerge_node m₁).mpr hm1_node,
        (hmerge_le m₁ s hm1_node hs_node).mpr hm1_mt, (hlt_iff hm1_node).mpr hm1_lt⟩
    obtain ⟨⟨m₂, hm2_node', hm2_mt', hm2_lt'⟩, hmin_s'⟩ := hspec' hex'
    have hm2_node : IsSimplifiedMergeNodeBy K f lt ε m₂ := (hmerge_node m₂).mp hm2_node'
    have hm2_mt : MergeTreeLeBy K lt m₂ s' := (hmerge_le m₂ s' hm2_node hs'_node_f).mp hm2_mt'
    have hm2_lt : lt m₂ m := (hlt_iff hm2_node).mp hm2_lt'
    have hle1 : f' s' ≤ f' s := le_of_not_lt_extend (lt := lt') (fun {_ _} h ↦ hlt' h) (hmin_s' s
      ((hmerge_node s).mpr hs_node) hms_f' ⟨m₁, (hmerge_node m₁).mpr hm1_node,
        (hmerge_le m₁ s hm1_node hs_node).mpr hm1_mt, (hlt_iff hm1_node).mpr hm1_lt⟩)
    have hle2 : f s ≤ f s' := le_of_not_lt_extend (lt := lt) (fun {_ _} h ↦ hlt h)
      (hmin_s s' hs'_node_f hms'_f ⟨m₂, hm2_node, hm2_mt, hm2_lt⟩)
    rw [hval s' hs'_node_f, hval s hs_node] at hle1
    exact hinj (le_antisymm hle1 hle2)
  · have hnot' : ¬ ∃ c : V, IsSimplifiedMergeNodeBy K f' lt' ε' c ∧ MergeTreeLeBy K lt' m c ∧
        ∃ m' : V, IsSimplifiedMergeNodeBy K f' lt' ε' m' ∧
          MergeTreeLeBy K lt' m' c ∧ lt' m' m := by
      rintro ⟨c, hc', hmc', m₁, hm1', hm1c', hm1m'⟩
      have hc : IsSimplifiedMergeNodeBy K f lt ε c := (hmerge_node c).mp hc'
      have hm1 : IsSimplifiedMergeNodeBy K f lt ε m₁ := (hmerge_node m₁).mp hm1'
      exact hex ⟨c, hc, (hmerge_le m c hm_node hc).mp hmc', m₁, hm1,
        (hmerge_le m₁ c hm1 hc).mp hm1c', (hlt_iff hm1).mp hm1m'⟩
    have hle1 : f s' ≤ f s := le_of_not_lt_extend (lt := lt) (fun {_ _} h ↦ hlt h) (hglob hex s')
    have hle2 : f' s ≤ f' s' :=
      le_of_not_lt_extend (lt := lt') (fun {_ _} h ↦ hlt' h) (hglob' hnot' s)
    rw [hval s hs_node, hval s' hs'_node_f] at hle2
    exact hinj (le_antisymm hle1 hle2)

private lemma isGlobalMaxBy_iff_top_mergeNode [Nonempty V] (hconn : IsConnectedComplex K)
    (f : V → ℝ) (lt : V → V → Prop) [IsStrictTotalOrder V lt] (ε : ℝ) (m : V) :
    IsGlobalMaxBy lt m ↔
      IsSimplifiedMergeNodeBy K f lt ε m ∧
        ∀ c : V, IsSimplifiedMergeNodeBy K f lt ε c → MergeTreeLeBy K lt c m := by
  refine ⟨fun hm ↦ ⟨Or.inr (Or.inr hm), fun c _ ↦ mergeTreeLeBy_globalMax K hconn hm c⟩,
    fun ⟨_, hall⟩ ↦ ?_⟩
  rcases hall (globalMaxBy lt) (isSimplifiedMergeNodeBy_globalMaxBy K f lt ε) with h | h
  · exact h ▸ isGlobalMaxBy_globalMaxBy lt
  · exact absurd h.1 (isGlobalMaxBy_globalMaxBy lt m)

/-- Congruence of `persistenceDiagram0DBy` without requiring injectivity of `f'`. -/
theorem persistenceDiagram0DBy_congr [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt lt' : V → V → Prop}
    [IsStrictTotalOrder V lt] [IsStrictTotalOrder V lt']
    (hlt : ∀ {u v : V}, f u < f v → lt u v) (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {ε ε' : ℝ}
    (hmin_node : ∀ x, IsSimplifiedMinBy K f' lt' ε' x ↔ IsSimplifiedMinBy K f lt ε x)
    (hmax_node : ∀ x, IsSimplifiedMaxBy K f' lt' ε' x ↔ IsSimplifiedMaxBy K f lt ε x)
    (hmerge_node : ∀ x, IsSimplifiedMergeNodeBy K f' lt' ε' x ↔ IsSimplifiedMergeNodeBy K f lt ε x)
    (hsplit_node : ∀ x, IsSimplifiedSplitNodeBy K f' lt' ε' x ↔ IsSimplifiedSplitNodeBy K f lt ε x)
    (hmerge_le : ∀ a b, IsSimplifiedMergeNodeBy K f lt ε a →
      IsSimplifiedMergeNodeBy K f lt ε b → (MergeTreeLeBy K lt' a b ↔ MergeTreeLeBy K lt a b))
    (hsplit_le : ∀ a b, IsSimplifiedSplitNodeBy K f lt ε a →
      IsSimplifiedSplitNodeBy K f lt ε b →
      (MergeTreeLeBy K (fun u v ↦ lt' v u) a b ↔ MergeTreeLeBy K (fun u v ↦ lt v u) a b))
    (hval : ∀ x, IsSimplifiedContourTreeNodeBy K f lt ε x → f' x = f x) :
    persistenceDiagram0DBy K f' lt' ε' = persistenceDiagram0DBy K f lt ε := by
  classical
  have hsub_filter : (Finset.univ : Finset V).filter (IsSimplifiedMinBy K f' lt' ε') =
      (Finset.univ : Finset V).filter (IsSimplifiedMinBy K f lt ε) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmin_node]
  have hglob_max : ∀ m : V, IsGlobalMaxBy lt' m ↔ IsGlobalMaxBy lt m := fun m ↦ by
    rw [isGlobalMaxBy_iff_top_mergeNode K hconn f' lt' ε',
      isGlobalMaxBy_iff_top_mergeNode K hconn f lt ε, hmerge_node m]
    refine and_congr_right fun hm_node ↦ ?_
    exact ⟨fun h c hc ↦ (hmerge_le c m hc hm_node).mp (h c ((hmerge_node c).mpr hc)),
      fun h c hc' ↦ (hmerge_le c m ((hmerge_node c).mp hc') hm_node).mpr
        (h c ((hmerge_node c).mp hc'))⟩
  have hsup_filter : (Finset.univ : Finset V).filter
      (fun m ↦ IsSimplifiedMaxBy K f' lt' ε' m ∧ ¬ IsGlobalMaxBy lt' m) =
      (Finset.univ : Finset V).filter
      (fun m ↦ IsSimplifiedMaxBy K f lt ε m ∧ ¬ IsGlobalMaxBy lt m) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmax_node, hglob_max]
  have hsub : sublevelPersistencePairsBy K f' lt' ε' = sublevelPersistencePairsBy K f lt ε := by
    simp only [sublevelPersistencePairsBy, hsub_filter]
    refine Multiset.map_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_val, Finset.mem_filter] at hm
    have hm_node : IsSimplifiedMergeNodeBy K f lt ε m := Or.inl hm.2
    have hs_node : IsSimplifiedMergeNodeBy K f lt ε (elderDeathBy K lt m) :=
      (elderDeathBy_isSimplifiedMergeNodeBy_and_witness K hconn hlt hm.2).1
    have hdeath := elderDeathBy_eq_of_mergeTree_congr K hconn hinj hlt hlt' hmin_node
      hmerge_node hmerge_le (fun x hx ↦ hval x (Or.inl hx)) hm.2
    rw [hdeath, hval m (Or.inl hm_node), hval (elderDeathBy K lt m) (Or.inl hs_node)]
  have hsup : superlevelPersistencePairsBy K f' lt' ε' =
      superlevelPersistencePairsBy K f lt ε := by
    simp only [superlevelPersistencePairsBy, hsup_filter]
    refine Multiset.map_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_val, Finset.mem_filter] at hm
    have hm_min : IsSimplifiedMinBy K (fun z ↦ -f z) (fun u v ↦ lt v u) ε m := hm.2.1
    have hm_node : IsSimplifiedSplitNodeBy K f lt ε m := Or.inl hm_min
    have hlt_n : ∀ {u v : V}, (-f) u < (-f) v → lt v u := fun h ↦ hlt (neg_lt_neg_iff.mp h)
    have hlt_n' : ∀ {u v : V}, (-f') u < (-f') v → lt' v u := fun h ↦ hlt' (neg_lt_neg_iff.mp h)
    have hs_node : IsSimplifiedSplitNodeBy K f lt ε
        (elderDeathBy K (fun u v ↦ lt v u) m) :=
      (elderDeathBy_isSimplifiedMergeNodeBy_and_witness K hconn hlt_n hm_min).1
    have hdeath := elderDeathBy_eq_of_mergeTree_congr K hconn
      (fun _ _ h ↦ hinj (neg_inj.mp h)) hlt_n hlt_n'
      (fun x ↦ hmax_node x) (fun x ↦ hsplit_node x) hsplit_le
      (fun x hx ↦ by simp [hval x (Or.inr hx)]) hm_min
    rw [hdeath, hval m (Or.inr hm_node),
      hval (elderDeathBy K (fun u v ↦ lt v u) m) (Or.inr hs_node)]
  rw [persistenceDiagram0DBy, persistenceDiagram0DBy, hsub, hsup]

/-- Equality of Elder Rule death vertices `elderDeath K f' m = elderDeath K f m` for surviving
local minima under simplified merge-tree isomorphism. -/
theorem elderDeath_eq_of_mergeTree_congr [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f') {ε ε' : ℝ}
    (hmin_node : ∀ x, IsSimplifiedMin K f' ε' x ↔ IsSimplifiedMin K f ε x)
    (hmerge_node : ∀ x, IsSimplifiedMergeNode K f' ε' x ↔ IsSimplifiedMergeNode K f ε x)
    (hmerge_le : ∀ a b, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLe K f' a b ↔ MergeTreeLe K f a b))
    (hval : ∀ x, IsSimplifiedMergeNode K f ε x → f' x = f x)
    {m : V} (hm : IsSimplifiedMin K f ε m) :
    elderDeath K f' m = elderDeath K f m := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← elderDeathBy_eq_elderDeath K hinj, ← elderDeathBy_eq_elderDeath K hinj']
  exact elderDeathBy_eq_of_mergeTree_congr K hconn hinj (lt := fun u v ↦ f u < f v)
    (lt' := fun u v ↦ f' u < f' v) (fun h ↦ h) (fun h ↦ h)
    (fun x ↦ by simpa only [isSimplifiedMinBy_eq_isSimplifiedMin K hinj',
      isSimplifiedMinBy_eq_isSimplifiedMin K hinj] using hmin_node x)
    (fun x ↦ by simpa only [isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj',
      isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj] using hmerge_node x)
    (fun a b ha hb ↦ hmerge_le a b
      ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε a).mp ha)
      ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε b).mp hb))
    (fun x hx ↦ hval x ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε x).mp hx))
    ((isSimplifiedMinBy_eq_isSimplifiedMin K hinj ε m).mpr hm)

/-- Congruence of `persistenceDiagram0D` when `f` and `f'` induce identical simplified merge and
split trees and agree on contour tree node values. -/
theorem persistenceDiagram0D_congr [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f') {ε ε' : ℝ}
    (hmin_node : ∀ x, IsSimplifiedMin K f' ε' x ↔ IsSimplifiedMin K f ε x)
    (hmax_node : ∀ x, IsSimplifiedMax K f' ε' x ↔ IsSimplifiedMax K f ε x)
    (hmerge_node : ∀ x, IsSimplifiedMergeNode K f' ε' x ↔ IsSimplifiedMergeNode K f ε x)
    (hsplit_node : ∀ x, IsSimplifiedSplitNode K f' ε' x ↔ IsSimplifiedSplitNode K f ε x)
    (hmerge_le : ∀ a b, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLe K f' a b ↔ MergeTreeLe K f a b))
    (hsplit_le : ∀ a b, IsSimplifiedSplitNode K f ε a → IsSimplifiedSplitNode K f ε b →
      (MergeTreeLe K (fun z ↦ -f' z) a b ↔ MergeTreeLe K (fun z ↦ -f z) a b))
    (hval : ∀ x, IsSimplifiedContourTreeNode K f ε x → f' x = f x) :
    persistenceDiagram0D K f' ε' = persistenceDiagram0D K f ε := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← persistenceDiagram0DBy_lt_eq_persistenceDiagram0D K hinj,
    ← persistenceDiagram0DBy_lt_eq_persistenceDiagram0D K hinj']
  exact persistenceDiagram0DBy_congr K hconn hinj (lt := fun u v ↦ f u < f v)
    (lt' := fun u v ↦ f' u < f' v) (fun h ↦ h) (fun h ↦ h)
    (fun x ↦ by simpa only [isSimplifiedMinBy_eq_isSimplifiedMin K hinj',
      isSimplifiedMinBy_eq_isSimplifiedMin K hinj] using hmin_node x)
    (fun x ↦ by simpa only [isSimplifiedMaxBy_eq_isSimplifiedMax K hinj',
      isSimplifiedMaxBy_eq_isSimplifiedMax K hinj] using hmax_node x)
    (fun x ↦ by simpa only [isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj',
      isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj] using hmerge_node x)
    (fun x ↦ by simpa only [isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj',
      isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj] using hsplit_node x)
    (fun a b ha hb ↦ hmerge_le a b
      ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε a).mp ha)
      ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε b).mp hb))
    (fun a b ha hb ↦ by
      simp only [pd_neg_lt_rel_eq f', pd_neg_lt_rel_eq f]
      exact hsplit_le a b
        ((isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε a).mp ha)
        ((isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε b).mp hb))
    (fun x hx ↦ hval x ((isSimplifiedContourTreeNodeBy_eq_isSimplifiedContourTreeNode K hinj ε x).mp
      hx))

end PersistenceDiagram0D

end Papers.arxiv_2610_12371
