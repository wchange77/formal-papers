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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Structural Equivalence Lemmas for Special Classes of MSyDSs

Formalizes the mathematical lemmas underlying Section 5 (`special.tex`) of `arXiv:2503.12684`:

* `Papers.arxiv_2503_12684.nodeEquivalent_iff_forall_profile_eq`: profile characterization of
  `v`-equivalence for symmetric MSyDSs (core of Theorem 5.1, `thm:fixed_number_layers`).
* `Papers.arxiv_2503_12684.inequivalent_iff_exists_witness_hammingWeight_le`: Lemma 5.2
  (`lem:max_threshold`) — two threshold/`OR` MSyDSs with all thresholds `≤ τ` are inequivalent iff
  there is an inequivalence witness with Hamming weight `≤ τ`.
* `Papers.arxiv_2503_12684.inequivalent_iff_exists_witness_zeroWeight_le`: Lemma 5.3
  (`lem:max_negative_threshold`) — two threshold/`AND` MSyDSs with all negative thresholds `≤ ν`
  are inequivalent iff there is an inequivalence witness with at most `ν` zeros.
-/

public section

namespace Papers.arxiv_2503_12684

/-! ### Section 5.1: Anchored layers and `v`-profile characterization for symmetric MSyDSs -/

/-- An anchored layer for a pair of MSyDSs with `k₀` and `k₁` layers (`special.tex:72-76`). -/
abbrev AnchoredLayer (k₀ k₁ : ℕ) : Type := Fin k₀ ⊕ Fin k₁

/-- The neighborhood signature `ξ_v(u)` of node `u` with respect to `v`: the set of anchored layers
in which `u` lies in the closed neighborhood of `v` (`special.tex:84-90`). -/
noncomputable def anchoredSignature {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v u : V) : Finset (AnchoredLayer k₀ k₁) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun a ↦
    match a with
    | Sum.inl l => u ∈ closedNbr (S₀.graph l) v
    | Sum.inr l => u ∈ closedNbr (S₁.graph l) v

/-- The partition block `V_{v, λ}` of nodes whose anchored signature with respect to `v` equals `λ`
(`special.tex:100-105`). -/
noncomputable def anchoredBlock {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) (lam : Finset (AnchoredLayer k₀ k₁)) :
    Finset V :=
  Finset.univ.filter fun u ↦ anchoredSignature S₀ S₁ v u = lam

/-- Unfolding lemma for `anchoredBlock`. -/
theorem anchoredBlock_eq {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) (lam : Finset (AnchoredLayer k₀ k₁)) :
    anchoredBlock S₀ S₁ v lam = Finset.univ.filter fun u ↦ anchoredSignature S₀ S₁ v u = lam := by
  unfold anchoredBlock; rfl

/-- A profile `θ` (assigning a count to each subset `λ` of anchored layers) is a valid `v`-profile
iff `θ λ ≤ |V_{v, λ}|` for every `λ` (`special.tex:107-109`). -/
def IsNodeProfile {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V)
    (θ : Finset (AnchoredLayer k₀ k₁) → ℕ) : Prop :=
  ∀ lam, θ lam ≤ (anchoredBlock S₀ S₁ v lam).card

/-- Characterization of `IsNodeProfile`. -/
theorem isNodeProfile_iff {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    {S₀ : MSyDS V k₀} {S₁ : MSyDS V k₁} {v : V} {θ : Finset (AnchoredLayer k₀ k₁) → ℕ} :
    IsNodeProfile S₀ S₁ v θ ↔ ∀ lam, θ lam ≤ (anchoredBlock S₀ S₁ v lam).card := by
  unfold IsNodeProfile; rfl

/-- The `v`-profile `μ_v(C)` of a configuration `C`: for each anchored-layer subset `λ`, the number
of state-`true` nodes in `V_{v, λ}` (`special.tex:125-129`). -/
noncomputable def configToProfile {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) (C : Config V) :
    Finset (AnchoredLayer k₀ k₁) → ℕ :=
  fun lam ↦ ((anchoredBlock S₀ S₁ v lam).filter fun u ↦ C u = true).card

/-- Every configuration produces a valid `v`-profile. -/
theorem isNodeProfile_configToProfile {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) (C : Config V) :
    IsNodeProfile S₀ S₁ v (configToProfile S₀ S₁ v C) :=
  fun _ ↦ Finset.card_filter_le _ _

/-- The map `μ_v` from configurations to `v`-profiles is surjective (`special.tex:129-135`). -/
theorem configToProfile_surjective {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V)
    {θ : Finset (AnchoredLayer k₀ k₁) → ℕ} (hθ : IsNodeProfile S₀ S₁ v θ) :
    ∃ C : Config V, configToProfile S₀ S₁ v C = θ := by
  classical
  have hex : ∀ lam : Finset (AnchoredLayer k₀ k₁),
      ∃ s : Finset V, s ⊆ anchoredBlock S₀ S₁ v lam ∧ s.card = θ lam :=
    fun lam ↦ Finset.exists_subset_card_eq (hθ lam)
  choose sel hsel_sub hsel_card using hex
  let C : Config V := fun u ↦ decide (u ∈ sel (anchoredSignature S₀ S₁ v u))
  refine ⟨C, funext fun lam ↦ ?_⟩
  unfold configToProfile
  have hfilt : ((anchoredBlock S₀ S₁ v lam).filter fun u ↦ C u = true) = sel lam := by
    ext u
    simp only [Finset.mem_filter, C, decide_eq_true_eq]
    constructor
    · rintro ⟨hblk, hu⟩
      have hsig : anchoredSignature S₀ S₁ v u = lam := (Finset.mem_filter.mp hblk).2
      rwa [hsig] at hu
    · intro hu
      have hblk : u ∈ anchoredBlock S₀ S₁ v lam := hsel_sub lam hu
      have hsig : anchoredSignature S₀ S₁ v u = lam := (Finset.mem_filter.mp hblk).2
      exact ⟨hblk, hsig.symm ▸ hu⟩
  rw [hfilt, hsel_card lam]

/-- The aggregated active count `w_v(θ, a)` of a profile `θ` at anchored layer `a`: the sum of
`θ λ` over all subsets `λ` containing `a` (`special.tex:116-117`). -/
def profileLayerCount {k₀ k₁ : ℕ} (θ : Finset (AnchoredLayer k₀ k₁) → ℕ)
    (a : AnchoredLayer k₀ k₁) : ℕ :=
  ∑ lam ∈ Finset.univ.filter (fun lam : Finset (AnchoredLayer k₀ k₁) ↦ a ∈ lam), θ lam

/-- Unfolding lemma for `profileLayerCount`. -/
theorem profileLayerCount_eq {k₀ k₁ : ℕ} (θ : Finset (AnchoredLayer k₀ k₁) → ℕ)
    (a : AnchoredLayer k₀ k₁) :
    profileLayerCount θ a =
      ∑ lam ∈ Finset.univ.filter (fun lam : Finset (AnchoredLayer k₀ k₁) ↦ a ∈ lam), θ lam := by
  unfold profileLayerCount; rfl

/-- Membership of a left anchored layer in `anchoredSignature`. -/
theorem mem_anchoredSignature_inl {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v u : V) (l : Fin k₀) :
    Sum.inl l ∈ anchoredSignature S₀ S₁ v u ↔ u ∈ closedNbr (S₀.graph l) v := by
  classical
  simp [anchoredSignature]

/-- Membership of a right anchored layer in `anchoredSignature`. -/
theorem mem_anchoredSignature_inr {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v u : V) (l : Fin k₁) :
    Sum.inr l ∈ anchoredSignature S₀ S₁ v u ↔ u ∈ closedNbr (S₁.graph l) v := by
  classical
  simp [anchoredSignature]

private theorem closedNbrCount_eq_profileLayerCount_inl {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) (C : Config V) (l : Fin k₀) :
    closedNbrCount (S₀.graph l) C v =
      profileLayerCount (configToProfile S₀ S₁ v C) (Sum.inl l) := by
  classical
  rw [closedNbrCount_eq_card_filter, profileLayerCount]
  have hpart : ((closedNbr (S₀.graph l) v).filter fun u ↦ C u = true) =
      (Finset.univ.filter fun lam : Finset (AnchoredLayer k₀ k₁) ↦ Sum.inl l ∈ lam).biUnion
        (fun lam ↦ (anchoredBlock S₀ S₁ v lam).filter fun u ↦ C u = true) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, anchoredBlock]
    constructor
    · rintro ⟨hmem, hC⟩
      exact ⟨anchoredSignature S₀ S₁ v u,
        (mem_anchoredSignature_inl S₀ S₁ v u l).mpr hmem, rfl, hC⟩
    · rintro ⟨lam, hlam, hsig, hC⟩
      exact ⟨(mem_anchoredSignature_inl S₀ S₁ v u l).mp (hsig ▸ hlam), hC⟩
  rw [hpart, Finset.card_biUnion]
  · rfl
  · intro lam₁ _ lam₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter, anchoredBlock, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hne (hu₁.1.symm.trans hu₂.1)

private theorem closedNbrCount_eq_profileLayerCount_inr {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) (C : Config V) (l : Fin k₁) :
    closedNbrCount (S₁.graph l) C v =
      profileLayerCount (configToProfile S₀ S₁ v C) (Sum.inr l) := by
  classical
  rw [closedNbrCount_eq_card_filter, profileLayerCount]
  have hpart : ((closedNbr (S₁.graph l) v).filter fun u ↦ C u = true) =
      (Finset.univ.filter fun lam : Finset (AnchoredLayer k₀ k₁) ↦ Sum.inr l ∈ lam).biUnion
        (fun lam ↦ (anchoredBlock S₀ S₁ v lam).filter fun u ↦ C u = true) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, anchoredBlock]
    constructor
    · rintro ⟨hmem, hC⟩
      exact ⟨anchoredSignature S₀ S₁ v u,
        (mem_anchoredSignature_inr S₀ S₁ v u l).mpr hmem, rfl, hC⟩
    · rintro ⟨lam, hlam, hsig, hC⟩
      exact ⟨(mem_anchoredSignature_inr S₀ S₁ v u l).mp (hsig ▸ hlam), hC⟩
  rw [hpart, Finset.card_biUnion]
  · rfl
  · intro lam₁ _ lam₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter, anchoredBlock, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hne (hu₁.1.symm.trans hu₂.1)

/-- Evaluate the next state of `v` in `S₀` from a `v`-profile `θ`, given symmetry tables `tbl₀` for
the local functions of `v` in `S₀` (`special.tex:111-123`). -/
def evalProfileLeft {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (v : V) (tbl₀ : Fin k₀ → ℕ → Bool)
    (θ : Finset (AnchoredLayer k₀ k₁) → ℕ) : Bool :=
  S₀.masterFn v (fun l ↦ tbl₀ l (profileLayerCount θ (Sum.inl l)))

/-- Unfolding lemma for `evalProfileLeft`. -/
theorem evalProfileLeft_eq {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (v : V) (tbl₀ : Fin k₀ → ℕ → Bool)
    (θ : Finset (AnchoredLayer k₀ k₁) → ℕ) :
    evalProfileLeft S₀ v tbl₀ θ =
      S₀.masterFn v (fun l ↦ tbl₀ l (profileLayerCount θ (Sum.inl l))) := by
  unfold evalProfileLeft; rfl

/-- Evaluate the next state of `v` in `S₁` from a `v`-profile `θ`, given symmetry tables `tbl₁` for
the local functions of `v` in `S₁` (`special.tex:111-123`). -/
def evalProfileRight {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₁ : MSyDS V k₁) (v : V) (tbl₁ : Fin k₁ → ℕ → Bool)
    (θ : Finset (AnchoredLayer k₀ k₁) → ℕ) : Bool :=
  S₁.masterFn v (fun l ↦ tbl₁ l (profileLayerCount θ (Sum.inr l)))

/-- Unfolding lemma for `evalProfileRight`. -/
theorem evalProfileRight_eq {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₁ : MSyDS V k₁) (v : V) (tbl₁ : Fin k₁ → ℕ → Bool)
    (θ : Finset (AnchoredLayer k₀ k₁) → ℕ) :
    evalProfileRight S₁ v tbl₁ θ =
      S₁.masterFn v (fun l ↦ tbl₁ l (profileLayerCount θ (Sum.inr l))) := by
  unfold evalProfileRight; rfl

/-- **Profile characterization of node equivalence** (`special.tex:137-142`, core of Theorem 5.1):
Two MSyDSs with symmetric local functions (with symmetry tables `tbl₀`, `tbl₁` at node `v`) are
`v`-equivalent iff `evalProfileLeft` and `evalProfileRight` agree on every valid `v`-profile `θ`. -/
theorem nodeEquivalent_iff_forall_profile_eq {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V)
    (tbl₀ : Fin k₀ → ℕ → Bool)
    (htbl₀ : ∀ l C, S₀.localFn l v C = tbl₀ l (closedNbrCount (S₀.graph l) C v))
    (tbl₁ : Fin k₁ → ℕ → Bool)
    (htbl₁ : ∀ l C, S₁.localFn l v C = tbl₁ l (closedNbrCount (S₁.graph l) C v)) :
    S₀.NodeEquivalent S₁ v ↔
      ∀ θ, IsNodeProfile S₀ S₁ v θ →
        evalProfileLeft S₀ v tbl₀ θ = evalProfileRight S₁ v tbl₁ θ := by
  have hstep₀ : ∀ C, S₀.step C v = evalProfileLeft S₀ v tbl₀ (configToProfile S₀ S₁ v C) := by
    intro C
    rw [MSyDS.step_apply, evalProfileLeft]
    congr 1
    funext l
    rw [htbl₀ l C, closedNbrCount_eq_profileLayerCount_inl]
  have hstep₁ : ∀ C, S₁.step C v = evalProfileRight S₁ v tbl₁ (configToProfile S₀ S₁ v C) := by
    intro C
    rw [MSyDS.step_apply, evalProfileRight]
    congr 1
    funext l
    rw [htbl₁ l C, closedNbrCount_eq_profileLayerCount_inr]
  rw [MSyDS.nodeEquivalent_iff]
  constructor
  · intro h θ hθ
    obtain ⟨C, rfl⟩ := configToProfile_surjective S₀ S₁ v hθ
    rw [← hstep₀ C, ← hstep₁ C]
    exact h C
  · intro h C
    rw [hstep₀ C, hstep₁ C]
    exact h _ (isNodeProfile_configToProfile S₀ S₁ v C)

/-! ### Lemma 5.2: Bounded-weight witnesses for threshold/`OR` MSyDSs -/

private theorem step_thresholdOr_mono {V : Type*} [Fintype V] {k : ℕ}
    {S : MSyDS V k} (hthr : S.AllThresholdLocal) (hor : S.AllOrMaster)
    {C₁ C₂ : Config V} (hC : ∀ u, C₁ u = true → C₂ u = true) (v : V)
    (h1 : S.step C₁ v = true) : S.step C₂ v = true := by
  rw [MSyDS.step_apply, (MSyDS.allOrMaster_iff _).mp hor v, orMaster_eq_true_iff] at h1 ⊢
  rcases h1 with ⟨l, hl⟩
  obtain ⟨t, ht⟩ := isThresholdLocal_iff.mp ((MSyDS.allThresholdLocal_iff _).mp hthr l v)
  refine ⟨l, ?_⟩
  rw [ht, thresholdFn_eq_true_iff] at hl ⊢
  exact hl.trans (closedNbrCount_mono (S.graph l) hC v)

private theorem exists_lowWeight_witness_of_step_lt {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    {S₀ : MSyDS V k₀} {S₁ : MSyDS V k₁}
    (hthr₀ : S₀.AllThresholdLocal) (hor₀ : S₀.AllOrMaster)
    (hor₁ : S₁.AllOrMaster)
    {τ : ℕ}
    (hτ₁ : ∀ l v, ∃ t ≤ τ, S₁.localFn l v = thresholdFn (S₁.graph l) v t)
    {C : Config V} {v : V}
    (h0 : S₀.step C v = false) (h1 : S₁.step C v = true) :
    ∃ C' : Config V, S₀.InequivalenceWitness S₁ C' ∧ hammingWeight C' ≤ τ := by
  classical
  rw [MSyDS.step_apply, (MSyDS.allOrMaster_iff _).mp hor₁ v, orMaster_eq_true_iff] at h1
  rcases h1 with ⟨l, hl⟩
  obtain ⟨t, ht_le, ht_eq⟩ := hτ₁ l v
  rw [ht_eq, thresholdFn_eq_true_iff, closedNbrCount_eq_card_filter] at hl
  obtain ⟨V', hV'_sub, hV'_card⟩ := Finset.exists_subset_card_eq hl
  let C' : Config V := fun u ↦ decide (u ∈ V')
  have hle : ∀ u, C' u = true → C u = true := by
    intro u hu
    simp only [C', decide_eq_true_eq] at hu
    exact (Finset.mem_filter.mp (hV'_sub hu)).2
  have h1' : S₁.step C' v = true := by
    rw [MSyDS.step_apply, (MSyDS.allOrMaster_iff _).mp hor₁ v, orMaster_eq_true_iff]
    refine ⟨l, ?_⟩
    rw [ht_eq, thresholdFn_eq_true_iff, closedNbrCount_eq_card_filter]
    have hsub : V' ⊆ (closedNbr (S₁.graph l) v).filter fun u ↦ C' u = true := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hV'_sub hu)).1, by simp [C', hu]⟩
    calc t = V'.card := hV'_card.symm
      _ ≤ _ := Finset.card_le_card hsub
  have h0' : S₀.step C' v = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    have hCtrue := step_thresholdOr_mono hthr₀ hor₀ hle v htrue
    rw [h0] at hCtrue
    exact Bool.noConfusion hCtrue
  refine ⟨C', ?_, ?_⟩
  · rw [MSyDS.inequivalenceWitness_iff]
    intro heq
    have hv := congrFun heq v
    rw [h0', h1'] at hv
    exact Bool.noConfusion hv
  · rw [hammingWeight_eq_card_filter]
    have hf : (Finset.univ.filter fun u ↦ C' u = true) = V' := by
      ext u
      simp [C']
    rw [hf, hV'_card]
    exact ht_le

/-- **Lemma 5.2** (`lem:max_threshold`, `special.tex:179-186`): Let `S₀` and `S₁` be two MSyDSs
on a common node set `V` whose local functions are threshold functions with thresholds bounded by
`τ` and whose master functions are all `OR`. Then `S₀` and `S₁` are inequivalent iff there exists
an inequivalence witness with Hamming weight at most `τ`. -/
theorem inequivalent_iff_exists_witness_hammingWeight_le {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁)
    (hor₀ : S₀.AllOrMaster) (hor₁ : S₁.AllOrMaster) (τ : ℕ)
    (hτ₀ : ∀ l v, ∃ t ≤ τ, S₀.localFn l v = thresholdFn (S₀.graph l) v t)
    (hτ₁ : ∀ l v, ∃ t ≤ τ, S₁.localFn l v = thresholdFn (S₁.graph l) v t) :
    ¬S₀.Equivalent S₁ ↔
      ∃ C : Config V, S₀.InequivalenceWitness S₁ C ∧ hammingWeight C ≤ τ := by
  have hthr₀ : S₀.AllThresholdLocal :=
    (MSyDS.allThresholdLocal_iff _).mpr fun l v ↦
      let ⟨t, _, ht⟩ := hτ₀ l v; isThresholdLocal_iff.mpr ⟨t, ht⟩
  have hthr₁ : S₁.AllThresholdLocal :=
    (MSyDS.allThresholdLocal_iff _).mpr fun l v ↦
      let ⟨t, _, ht⟩ := hτ₁ l v; isThresholdLocal_iff.mpr ⟨t, ht⟩
  constructor
  · intro hineq
    obtain ⟨C, hC⟩ := (MSyDS.not_equivalent_iff_exists_witness S₀ S₁).mp hineq
    rw [MSyDS.inequivalenceWitness_iff] at hC
    have hex : ∃ v, S₀.step C v ≠ S₁.step C v := by
      by_contra h
      push Not at h
      exact hC (funext h)
    obtain ⟨v, hv⟩ := hex
    cases h0 : S₀.step C v <;> cases h1 : S₁.step C v
    · exact absurd (h0.trans h1.symm) hv
    · exact exists_lowWeight_witness_of_step_lt hthr₀ hor₀ hor₁ hτ₁ h0 h1
    · obtain ⟨C', hC', hw⟩ := exists_lowWeight_witness_of_step_lt hthr₁ hor₁ hor₀ hτ₀ h1 h0
      exact ⟨C', (MSyDS.inequivalenceWitness_iff _ _ _).mpr
        (Ne.symm ((MSyDS.inequivalenceWitness_iff _ _ _).mp hC')), hw⟩
    · exact absurd (h0.trans h1.symm) hv
  · rintro ⟨C, hC, _⟩
    exact (MSyDS.not_equivalent_iff_exists_witness S₀ S₁).mpr ⟨C, hC⟩

/-! ### Lemma 5.3: Bounded-zero-weight witnesses for threshold/`AND` MSyDSs -/

private theorem step_thresholdAnd_mono {V : Type*} [Fintype V] {k : ℕ}
    {S : MSyDS V k} (hthr : S.AllThresholdLocal) (hand : S.AllAndMaster)
    {C₁ C₂ : Config V} (hC : ∀ u, C₁ u = true → C₂ u = true) (v : V)
    (h1 : S.step C₁ v = true) : S.step C₂ v = true := by
  rw [MSyDS.step_apply, (MSyDS.allAndMaster_iff _).mp hand v, andMaster_eq_true_iff] at h1 ⊢
  intro l
  obtain ⟨t, ht⟩ := isThresholdLocal_iff.mp ((MSyDS.allThresholdLocal_iff _).mp hthr l v)
  have hl := h1 l
  rw [ht, thresholdFn_eq_true_iff] at hl ⊢
  exact hl.trans (closedNbrCount_mono (S.graph l) hC v)

private theorem exists_lowZero_witness_of_step_gt {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    {S₀ : MSyDS V k₀} {S₁ : MSyDS V k₁}
    (hthr₀ : S₀.AllThresholdLocal) (hand₀ : S₀.AllAndMaster)
    (hand₁ : S₁.AllAndMaster)
    {ν : ℕ}
    (hν₁ : ∀ l v, ∃ t : ℕ,
      (closedNbr (S₁.graph l) v).card + 1 - t ≤ ν ∧
      S₁.localFn l v = thresholdFn (S₁.graph l) v t)
    {C : Config V} {v : V}
    (h0 : S₀.step C v = true) (h1 : S₁.step C v = false) :
    ∃ C' : Config V, S₀.InequivalenceWitness S₁ C' ∧ zeroWeight C' ≤ ν := by
  classical
  have h1_not : ¬S₁.step C v = true := by rw [h1]; exact Bool.noConfusion
  rw [MSyDS.step_apply, (MSyDS.allAndMaster_iff _).mp hand₁ v, andMaster_eq_true_iff] at h1_not
  push Not at h1_not
  obtain ⟨l, hl⟩ := h1_not
  obtain ⟨t, hneg_le, ht_eq⟩ := hν₁ l v
  have hl_false : S₁.localFn l v C = false := Bool.eq_false_iff.mpr hl
  rw [ht_eq, thresholdFn_eq_false_iff] at hl_false
  have hsum := closedNbrCount_add_zeroCount (S₁.graph l) C v
  have hzero_ge :
      (closedNbr (S₁.graph l) v).card + 1 - t ≤ closedNbrZeroCount (S₁.graph l) C v := by
    omega
  rw [closedNbrZeroCount_eq_card_filter] at hzero_ge
  obtain ⟨V', hV'_sub, hV'_card⟩ := Finset.exists_subset_card_eq hzero_ge
  let C' : Config V := fun u ↦ decide (u ∉ V')
  have hle : ∀ u, C u = true → C' u = true := by
    intro u hu
    simp only [C', decide_eq_true_eq]
    intro huV'
    have hfalse := (Finset.mem_filter.mp (hV'_sub huV')).2
    rw [hu] at hfalse
    exact Bool.noConfusion hfalse
  have h0' : S₀.step C' v = true := step_thresholdAnd_mono hthr₀ hand₀ hle v h0
  have h1' : S₁.step C' v = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    rw [MSyDS.step_apply, (MSyDS.allAndMaster_iff _).mp hand₁ v, andMaster_eq_true_iff] at hall
    have hlt := hall l
    rw [ht_eq, thresholdFn_eq_true_iff] at hlt
    have hsub : V' ⊆ (closedNbr (S₁.graph l) v).filter fun u ↦ C' u = false := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hV'_sub hu)).1, by simp [C', hu]⟩
    have hcard_le : (closedNbr (S₁.graph l) v).card + 1 - t ≤
        closedNbrZeroCount (S₁.graph l) C' v := by
      rw [closedNbrZeroCount_eq_card_filter, ← hV'_card]
      exact Finset.card_le_card hsub
    have hsum' := closedNbrCount_add_zeroCount (S₁.graph l) C' v
    omega
  refine ⟨C', ?_, ?_⟩
  · rw [MSyDS.inequivalenceWitness_iff]
    intro heq
    have hv := congrFun heq v
    rw [h0', h1'] at hv
    exact Bool.noConfusion hv
  · rw [zeroWeight_eq_card_filter]
    have hf : (Finset.univ.filter fun u ↦ C' u = false) = V' := by
      ext u
      simp [C']
    rw [hf, hV'_card]
    exact hneg_le

/-- **Lemma 5.3** (`lem:max_negative_threshold`, `special.tex:226-233`): Let `S₀` and `S₁` be two
MSyDSs on a common node set `V` whose local functions are threshold functions with negative
thresholds `(deg + 2) - t` bounded by `ν` and whose master functions are all `AND`. Then `S₀` and
`S₁` are inequivalent iff there exists an inequivalence witness with at most `ν` zeros. -/
theorem inequivalent_iff_exists_witness_zeroWeight_le {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁)
    [∀ l, DecidableRel (S₀.graph l).Adj] [∀ l, DecidableRel (S₁.graph l).Adj]
    (hand₀ : S₀.AllAndMaster) (hand₁ : S₁.AllAndMaster) (ν : ℕ)
    (hν₀ : ∀ l v, ∃ t : ℕ,
      negativeThreshold ((S₀.graph l).degree v) t ≤ ν ∧
      S₀.localFn l v = thresholdFn (S₀.graph l) v t)
    (hν₁ : ∀ l v, ∃ t : ℕ,
      negativeThreshold ((S₁.graph l).degree v) t ≤ ν ∧
      S₁.localFn l v = thresholdFn (S₁.graph l) v t) :
    ¬S₀.Equivalent S₁ ↔
      ∃ C : Config V, S₀.InequivalenceWitness S₁ C ∧ zeroWeight C ≤ ν := by
  have hthr₀ : S₀.AllThresholdLocal :=
    (MSyDS.allThresholdLocal_iff _).mpr fun l v ↦
      let ⟨t, _, ht⟩ := hν₀ l v; isThresholdLocal_iff.mpr ⟨t, ht⟩
  have hthr₁ : S₁.AllThresholdLocal :=
    (MSyDS.allThresholdLocal_iff _).mpr fun l v ↦
      let ⟨t, _, ht⟩ := hν₁ l v; isThresholdLocal_iff.mpr ⟨t, ht⟩
  have hν₀' : ∀ l v, ∃ t : ℕ,
      (closedNbr (S₀.graph l) v).card + 1 - t ≤ ν ∧
      S₀.localFn l v = thresholdFn (S₀.graph l) v t := by
    intro l v
    obtain ⟨t, hle, ht⟩ := hν₀ l v
    refine ⟨t, ?_, ht⟩
    rw [card_closedNbr]
    rw [negativeThreshold_eq] at hle
    omega
  have hν₁' : ∀ l v, ∃ t : ℕ,
      (closedNbr (S₁.graph l) v).card + 1 - t ≤ ν ∧
      S₁.localFn l v = thresholdFn (S₁.graph l) v t := by
    intro l v
    obtain ⟨t, hle, ht⟩ := hν₁ l v
    refine ⟨t, ?_, ht⟩
    rw [card_closedNbr]
    rw [negativeThreshold_eq] at hle
    omega
  constructor
  · intro hineq
    obtain ⟨C, hC⟩ := (MSyDS.not_equivalent_iff_exists_witness S₀ S₁).mp hineq
    rw [MSyDS.inequivalenceWitness_iff] at hC
    have hex : ∃ v, S₀.step C v ≠ S₁.step C v := by
      by_contra h
      push Not at h
      exact hC (funext h)
    obtain ⟨v, hv⟩ := hex
    cases h0 : S₀.step C v <;> cases h1 : S₁.step C v
    · exact absurd (h0.trans h1.symm) hv
    · obtain ⟨C', hC', hw⟩ := exists_lowZero_witness_of_step_gt hthr₁ hand₁ hand₀ hν₀' h1 h0
      exact ⟨C', (MSyDS.inequivalenceWitness_iff _ _ _).mpr
        (Ne.symm ((MSyDS.inequivalenceWitness_iff _ _ _).mp hC')), hw⟩
    · exact exists_lowZero_witness_of_step_gt hthr₀ hand₀ hand₁ hν₁' h0 h1
    · exact absurd (h0.trans h1.symm) hv
  · rintro ⟨C, hC, _⟩
    exact (MSyDS.not_equivalent_iff_exists_witness S₀ S₁).mpr ⟨C, hC⟩

end Papers.arxiv_2503_12684
