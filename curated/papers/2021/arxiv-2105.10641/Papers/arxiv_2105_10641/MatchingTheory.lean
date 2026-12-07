module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Hamid R. Rabiee, Usman A. Khan, "Analysis of Contractions
   in System Graphs: Application to State Estimation", arXiv:2105.10641 (v1),
   https://arxiv.org/abs/2105.10641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10641.Contractions

/-!
# Alternating-Path Exchange, Augmenting Paths, Berge's Theorem, and Contraction Deficiency

This module develops the matching-exchange, augmenting-path, Algorithm 1 completeness, and
contraction-deficiency theory of Section 2 and Algorithm 1
of Doostmohammadian et al., *Analysis of Contractions in System Graphs: Application to State
Estimation* (`arXiv:2105.10641v1`), under standard Lean axioms:

1. **Alternating-path exchange and contraction invariance**:
   `exists_isSystemMatching_exchange_of_mem_contractionFinset` and
   `exists_isMaxSystemMatching_exchange_of_mem_contractionFinset`.
2. **Augmenting paths, Berge's theorem, and Algorithm 1 completeness**: `HasAugmentingPath`
   (starting in $\delta \mathcal{M} = \mathcal{V}^+ \setminus \partial \mathcal{M}^+$ and ending in
   $\mathcal{V}^- \setminus \partial \mathcal{M}^-$),
   `exists_card_eq_add_one_of_hasAugmentingPath` (with monotone shrinking of `unmatchedPlus` and
   `unmatchedMinus`), `not_hasAugmentingPath_of_isMaxSystemMatching`,
   `isMaxSystemMatching_of_not_hasAugmentingPath`, `isMaxSystemMatching_iff_not_hasAugmentingPath`,
   `exists_isMaxSystemMatching_unmatchedPlus_subset`, and the augmenting-path endpoint disproof
   `not_exists_transGen_in_unmatchedPlus` (documenting Erratum 2 in
   `README.md#formalization-notes`).
3. **Out-neighborhood contraction deficiency and universal matching intersection**:
   `outNeighborhoodOfContraction`, `card_outNeighborhoodOfContraction_add_one`,
   `card_outNeighborhoodOfContraction_lt`,
   `nonempty_contractionFinset_inter_unmatchedPlus_of_isSystemMatching`, and
   `mem_contractionFinset_iff_exists_isMaxSystemMatching_unmatchedPlus_eq`.

## Main declarations

- `Papers.arxiv_2105_10641.exists_isSystemMatching_exchange_of_mem_contractionFinset`,
  `Papers.arxiv_2105_10641.exists_isMaxSystemMatching_exchange_of_mem_contractionFinset`,
  `Papers.arxiv_2105_10641.HasAugmentingPath`,
  `Papers.arxiv_2105_10641.exists_card_eq_add_one_of_hasAugmentingPath`,
  `Papers.arxiv_2105_10641.isMaxSystemMatching_iff_not_hasAugmentingPath`,
  `Papers.arxiv_2105_10641.exists_isMaxSystemMatching_unmatchedPlus_subset`,
  `Papers.arxiv_2105_10641.not_exists_transGen_in_unmatchedPlus`,
  `Papers.arxiv_2105_10641.outNeighborhoodOfContraction`,
  `Papers.arxiv_2105_10641.card_outNeighborhoodOfContraction_add_one`,
  `Papers.arxiv_2105_10641.nonempty_contractionFinset_inter_unmatchedPlus_of_isSystemMatching`,
  `Papers.arxiv_2105_10641.mem_contractionFinset_iff_exists_isMaxSystemMatching_unmatchedPlus_eq`

## Source correspondence

- `Contraction_conf2.tex`: Section 2 (`\label{sec_cont}`, lines
  94–97) and Algorithm 1 (`\label{alg_cont}`, lines 99–119).

## Formalization Notes

See `README.md#formalization-notes` for Erratum 2 (augmenting-path endpoint in
$\mathcal{V}^- \setminus \partial \mathcal{M}^-$ rather than $\delta \mathcal{M}$).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2105_10641

section MatchingExchangeAndAugmentation
variable {V : Type*}

/-! ### 1. Alternating-Path Exchange and Contraction Invariance -/

private inductive ReachableInTwoSteps (D : Digraph V) (M : Finset (V × V)) : ℕ → V → V → Prop
  | refl (u : V) : ReachableInTwoSteps D M 0 u u
  | head {n : ℕ} {a v b w : V} (hadj : D.Adj a v) (hnotMem : (a, v) ∉ M) (hmem : (b, v) ∈ M)
      (hrest : ReachableInTwoSteps D M n b w) : ReachableInTwoSteps D M (n + 1) a w

private lemma ReachableInTwoSteps.trans {D : Digraph V} {M : Finset (V × V)}
    {m n : ℕ} {a b c : V} (h₁ : ReachableInTwoSteps D M m a b)
    (h₂ : ReachableInTwoSteps D M n b c) : ReachableInTwoSteps D M (m + n) a c := by
  induction h₁ with
  | refl => simpa using h₂
  | head hadj hnotMem hmem _ ih =>
    rw [Nat.add_right_comm]; exact .head hadj hnotMem hmem (ih h₂)

private lemma ReachableInTwoSteps.mem_contractionSet {D : Digraph V} {M : Finset (V × V)}
    {n : ℕ} {u w : V} (h : ReachableInTwoSteps D M n u w) : w ∈ contractionSet D M u := by
  induction h with
  | refl => exact .refl
  | @head _ a v b _ hadj hnotMem hmem _ ih =>
    have hstep₁ : (auxBipartiteDigraph D M).Adj (Sum.inl a) (Sum.inr v) := ⟨hadj, hnotMem⟩
    have hstep₂ : (auxBipartiteDigraph D M).Adj (Sum.inr v) (Sum.inl b) := hmem
    exact (ReflTransGen.single hstep₁ |>.tail hstep₂).trans ih

private lemma exists_reachableInTwoSteps_of_reflTransGen {D : Digraph V} {M : Finset (V × V)}
    {u : V} {x : V ⊕ V} (h : ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) x) :
    match x with
    | .inl w => ∃ n, ReachableInTwoSteps D M n u w
    | .inr v => ∃ n z, ReachableInTwoSteps D M n u z ∧ D.Adj z v ∧ (z, v) ∉ M := by
  induction h with
  | refl => exact ⟨0, .refl u⟩
  | @tail y z _ hyz ih =>
    cases y with
    | inl a =>
      cases z with
      | inl b => exact False.elim hyz
      | inr v => obtain ⟨n, hn⟩ := ih; exact ⟨n, a, hn, hyz.1, hyz.2⟩
    | inr v =>
      cases z with
      | inl b =>
        obtain ⟨n, a, hn, hadj, hnotMem⟩ := ih
        exact ⟨n + 1, hn.trans (.head hadj hnotMem hyz (.refl b))⟩
      | inr b => exact False.elim hyz

private lemma mem_contractionSet_iff_exists_reachableInTwoSteps {D : Digraph V}
    {M : Finset (V × V)} {u w : V} :
    w ∈ contractionSet D M u ↔ ∃ n, ReachableInTwoSteps D M n u w :=
  ⟨fun h ↦ exists_reachableInTwoSteps_of_reflTransGen h, fun ⟨_, h⟩ ↦ h.mem_contractionSet⟩

private lemma reachableInTwoSteps_swapMatching_or [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) {v₀ u₀ u₁ : V}
    (hmem₀ : (u₁, v₀) ∈ M) {m : ℕ} {a w : V} (h : ReachableInTwoSteps D M m a w) :
    (∃ k ≤ m, ReachableInTwoSteps D (swapMatching M v₀ u₀ u₁) k a w) ∨
      (∃ k ≤ m, ReachableInTwoSteps D (swapMatching M v₀ u₀ u₁) k u₁ w) := by
  induction h with
  | refl a => exact .inl ⟨0, le_rfl, .refl a⟩
  | @head n a v b w hadj hnotMem hmem _ ih =>
    rcases ih with ⟨k, hk, hkw⟩ | ⟨k, hk, hkw⟩
    · by_cases hv : v = v₀
      · subst hv
        have hb : b = u₁ := hM.fst_eq_of_mem hmem hmem₀
        subst hb; exact .inr ⟨k, Nat.le_succ_of_le hk, hkw⟩
      · have hnotMem' : (a, v) ∉ swapMatching M v₀ u₀ u₁ := by simp [swapMatching_def, hv, hnotMem]
        have hmem' : (b, v) ∈ swapMatching M v₀ u₀ u₁ := by simp [swapMatching_def, hv, hmem]
        exact .inl ⟨k + 1, Nat.add_le_add_right hk 1, .head hadj hnotMem' hmem' hkw⟩
    · exact .inr ⟨k, Nat.le_succ_of_le hk, hkw⟩

private lemma exists_reachableInTwoSteps_swapMatching [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) {v₀ u₀ u₁ w : V}
    (hmem₀ : (u₁, v₀) ∈ M) {m : ℕ} (h : ReachableInTwoSteps D M m u₁ w) :
    ∃ k ≤ m, ReachableInTwoSteps D (swapMatching M v₀ u₀ u₁) k u₁ w :=
  (reachableInTwoSteps_swapMatching_or hM hmem₀ h).elim id id

private lemma exists_exchange_of_reachableInTwoSteps [Fintype V] [DecidableEq V]
    {D : Digraph V} :
    ∀ (n : ℕ) (M : Finset (V × V)), IsSystemMatching D M → ∀ {u w : V},
      u ∈ unmatchedPlus M → ReachableInTwoSteps D M n u w →
      ∃ M' : Finset (V × V),
        IsSystemMatching D M' ∧ M'.card = M.card ∧
        unmatchedMinus M' = unmatchedMinus M ∧
        unmatchedPlus M' = insert w ((unmatchedPlus M).erase u) ∧
        ∀ x : V ⊕ V,
          ReflTransGen (auxBipartiteDigraph D M').Adj (Sum.inl w) x ↔
            ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) x := by
  intro n
  refine Nat.strong_induction_on n fun n ih M hM u w hu hreach ↦ ?_
  cases hreach with
  | refl => refine ⟨M, hM, rfl, rfl, (Finset.insert_erase hu).symm, fun _ ↦ .rfl⟩
  | @head m _ v u₁ _ hadj hnotMem hmem hrest =>
    obtain ⟨k, hkm, hkrest⟩ := exists_reachableInTwoSteps_swapMatching hM hmem hrest
    let M₁ := swapMatching M v u u₁
    have hM₁ : IsSystemMatching D M₁ := isSystemMatching_swapMatching hM hu hadj hmem
    have hplus₁ : unmatchedPlus M₁ = insert u₁ ((unmatchedPlus M).erase u) :=
      unmatchedPlus_swapMatching hM hu hmem
    have hu₁ : u₁ ∈ unmatchedPlus M₁ := hplus₁ ▸ Finset.mem_insert_self u₁ _
    obtain ⟨M', hM', hcard', hminus', hplus', hreach'⟩ :=
      ih k (Nat.lt_succ_of_le hkm) M₁ hM₁ hu₁ hkrest
    have hu₁_notMem : u₁ ∉ (unmatchedPlus M).erase u := fun h ↦
      mem_unmatchedPlus.mp (Finset.mem_of_mem_erase h) (mem_matchedPlus.mpr ⟨v, hmem⟩)
    refine ⟨M', hM', by rw [hcard', card_swapMatching hu hmem],
      by rw [hminus', unmatchedMinus_swapMatching hmem],
      by rw [hplus', hplus₁, Finset.erase_insert hu₁_notMem], fun x ↦ ?_⟩
    rw [hreach' x, reflTransGen_auxBipartiteDigraph_swapMatching_iff hM hu hadj hmem x]

/-- Alternating-path exchange and contraction invariance theorem: for any system matching `M`,
unmatched node $u \in \delta \mathcal{M}$, and $w \in \mathcal{C}_u$, there exists a system matching
`M'` of equal cardinality with `unmatchedMinus M' = unmatchedMinus M`,
`unmatchedPlus M' = insert w ((unmatchedPlus M).erase u)`, and
`contractionFinset D M' w = contractionFinset D M u`. -/
theorem exists_isSystemMatching_exchange_of_mem_contractionFinset [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M) {u w : V}
    (hu : u ∈ unmatchedPlus M) (hw : w ∈ contractionFinset D M u) :
    ∃ M' : Finset (V × V),
      IsSystemMatching D M' ∧ M'.card = M.card ∧
      unmatchedMinus M' = unmatchedMinus M ∧
      unmatchedPlus M' = insert w ((unmatchedPlus M).erase u) ∧
      contractionFinset D M' w = contractionFinset D M u := by
  obtain ⟨n, hn⟩ :=
    mem_contractionSet_iff_exists_reachableInTwoSteps.mp (mem_contractionFinset.mp hw)
  obtain ⟨M', hM', hcard', hminus', hplus', hreach'⟩ :=
    exists_exchange_of_reachableInTwoSteps n M hM hu hn
  refine ⟨M', hM', hcard', hminus', hplus', ?_⟩
  ext z; simp only [mem_contractionFinset, hreach' (Sum.inl z)]

/-- Maximum-matching exchange and contraction invariance theorem: for any maximum system matching
$\mathcal{M}$, $u \in \delta \mathcal{M}$, and $w \in \mathcal{C}_u$, there exists a maximum system
matching $\mathcal{M}'$ with unmatched nodes $(\delta \mathcal{M} \setminus \{u\}) \cup \{w\}$ and
$\mathcal{C}_w^{\mathcal{M}'} = \mathcal{C}_u^{\mathcal{M}}$. -/
theorem exists_isMaxSystemMatching_exchange_of_mem_contractionFinset [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u w : V}
    (hu : u ∈ unmatchedPlus M) (hw : w ∈ contractionFinset D M u) :
    ∃ M' : Finset (V × V),
      IsMaxSystemMatching D M' ∧ unmatchedMinus M' = unmatchedMinus M ∧
      unmatchedPlus M' = insert w ((unmatchedPlus M).erase u) ∧
      contractionFinset D M' w = contractionFinset D M u := by
  obtain ⟨M', hM', hcard', hminus', hplus', hcontr'⟩ :=
    exists_isSystemMatching_exchange_of_mem_contractionFinset hM.1 hu hw
  exact ⟨M', hM.of_isSystemMatching_of_card_eq hM' hcard', hminus', hplus', hcontr'⟩

/-! ### 2. Augmenting Paths, Berge's Theorem, and Algorithm 1 Completeness -/

/-- Existence of an $\underline{\mathcal{M}}$-augmenting path
$\mathcal{P}_{\underline{\mathcal{M}}}$ in $\Gamma^{\underline{\mathcal{M}}}$ from an unmatched node
in $\delta \underline{\mathcal{M}}$ to an unmatched node in
$\mathcal{V}^- \setminus \partial \underline{\mathcal{M}}^-$. -/
def HasAugmentingPath [Fintype V] [DecidableEq V] (D : Digraph V) (M : Finset (V × V)) : Prop :=
  ∃ u ∈ unmatchedPlus M, ∃ v ∈ unmatchedMinus M,
    ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inr v)

/-- Definitional unfolding of `HasAugmentingPath`. -/
lemma hasAugmentingPath_def [Fintype V] [DecidableEq V] (D : Digraph V) (M : Finset (V × V)) :
    HasAugmentingPath D M =
      (∃ u ∈ unmatchedPlus M, ∃ v ∈ unmatchedMinus M,
        ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inr v)) := rfl

/-- Logical equivalence unfolding `HasAugmentingPath`. -/
@[simp, grind =] theorem hasAugmentingPath_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} :
    HasAugmentingPath D M ↔
      ∃ u ∈ unmatchedPlus M, ∃ v ∈ unmatchedMinus M,
        ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inr v) := .rfl

/-- In $\Gamma^{\mathcal{M}}$, no nonempty $\mathcal{M}$-alternating path starting from
$u \in \delta \mathcal{M}$ can end in $\delta \mathcal{M}$; every vertex in $\mathcal{V}^+$
reached by at least one step belongs to $\partial \mathcal{M}^+$. -/
theorem not_exists_transGen_in_unmatchedPlus [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) {u : V} :
    ¬ ∃ w ∈ unmatchedPlus M,
        TransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inl w) := by
  rintro ⟨w, hw, hpath⟩
  cases hpath with
  | single h => exact h
  | @tail y _ _ hyw =>
    cases y with
    | inl _ => exact hyw
    | inr v => exact mem_unmatchedPlus.mp hw (mem_matchedPlus.mpr ⟨v, hyw⟩)

/-- Augmenting a system matching `M` along an augmenting path produces a new system matching
$\underline{\mathcal{M}} \oplus \mathcal{P}_{\underline{\mathcal{M}}}$ with one more edge than
`M` and strictly smaller unmatched sets (`unmatchedPlus` and `unmatchedMinus` lose exactly one
endpoint each). -/
theorem exists_card_eq_add_one_of_hasAugmentingPath [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) (haug : HasAugmentingPath D M) :
    ∃ P : Finset (V × V),
      IsSystemMatching D (xorMatching M P) ∧
      (xorMatching M P).card = M.card + 1 ∧
      unmatchedPlus (xorMatching M P) ⊆ unmatchedPlus M ∧
      unmatchedMinus (xorMatching M P) ⊆ unmatchedMinus M := by
  obtain ⟨u, hu, v, hv, hreach⟩ := haug
  obtain ⟨w, hw, hadj, _⟩ := reflTransGen_auxBipartiteDigraph_inl_inr_iff.mp hreach
  obtain ⟨M', hM', hcard', hminus', hplus', _⟩ :=
    exists_isSystemMatching_exchange_of_mem_contractionFinset hM hu
      (mem_contractionFinset.mpr hw)
  have hw' : w ∈ unmatchedPlus M' := hplus' ▸ Finset.mem_insert_self w _
  have hv' : v ∈ unmatchedMinus M' := hminus' ▸ hv
  obtain ⟨hM'', hcard''⟩ := hM'.insert_of_mem_unmatchedPlus_of_mem_unmatchedMinus hw' hv' hadj
  have hsub_plus : unmatchedPlus (insert (w, v) M') ⊆ unmatchedPlus M := by
    rw [unmatchedPlus_insert, hplus']
    intro x hx
    rw [Finset.mem_erase, Finset.mem_insert] at hx
    rcases hx.2 with rfl | hx_erase
    · exact False.elim (hx.1 rfl)
    · exact Finset.mem_of_mem_erase hx_erase
  have hsub_minus : unmatchedMinus (insert (w, v) M') ⊆ unmatchedMinus M := by
    rw [unmatchedMinus_insert, hminus']
    exact Finset.erase_subset v _
  refine ⟨xorMatching M (insert (w, v) M'), by simpa using hM'', by simp [hcard'', hcard'],
    by simpa using hsub_plus, by simpa using hsub_minus⟩

/-- A maximum system matching admits no augmenting path in $\Gamma^{\mathcal{M}}$. -/
theorem not_hasAugmentingPath_of_isMaxSystemMatching [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) : ¬ HasAugmentingPath D M := by
  intro haug
  obtain ⟨P, hMP, hcard, _, _⟩ := exists_card_eq_add_one_of_hasAugmentingPath hM.1 haug
  exact Nat.not_lt.mpr (hM.2 (xorMatching M P) hMP) (by omega)

/-! ### 3. Out-Neighborhood Contraction Deficiency, Berge's Theorem & Universal Intersection -/

/-- The out-neighborhood of a contraction $\mathcal{C}_u$ in the system digraph `D`: the set of
vertices $v \in V$ that are targets of arcs $w \to v$ from some $w \in \mathcal{C}_u$. -/
noncomputable def outNeighborhoodOfContraction [Fintype V] (D : Digraph V) (M : Finset (V × V))
    (u : V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ∃ w ∈ contractionFinset D M u, D.Adj w v

/-- Definitional unfolding of `outNeighborhoodOfContraction`. -/
lemma outNeighborhoodOfContraction_def [Fintype V] (D : Digraph V) (M : Finset (V × V)) (u : V) :
    outNeighborhoodOfContraction D M u =
      by classical exact Finset.univ.filter fun v ↦ ∃ w ∈ contractionFinset D M u, D.Adj w v := rfl

/-- Membership characterization for `outNeighborhoodOfContraction`. -/
@[simp, grind =] theorem mem_outNeighborhoodOfContraction [Fintype V] {D : Digraph V}
    {M : Finset (V × V)} {u v : V} :
    v ∈ outNeighborhoodOfContraction D M u ↔
      ∃ w ∈ contractionFinset D M u, D.Adj w v := by
  classical simp [outNeighborhoodOfContraction]

/-- If `M` admits no augmenting path and $u \in \delta \mathcal{M}$, every out-neighbor $v$ of
$\mathcal{C}_u$ is matched in $\partial \mathcal{M}^-$. -/
theorem mem_matchedMinus_of_mem_outNeighborhoodOfContraction [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hno : ¬ HasAugmentingPath D M) {u v : V}
    (hu : u ∈ unmatchedPlus M) (hv : v ∈ outNeighborhoodOfContraction D M u) :
    v ∈ matchedMinus M := by
  obtain ⟨w, hw, hadj⟩ := mem_outNeighborhoodOfContraction.mp hv
  by_cases hmem : (w, v) ∈ M
  · exact mem_matchedMinus.mpr ⟨w, hmem⟩
  · by_contra hv_not
    have hv_unm : v ∈ unmatchedMinus M := mem_unmatchedMinus.mpr hv_not
    have hstep : (auxBipartiteDigraph D M).Adj (Sum.inl w) (Sum.inr v) := ⟨hadj, hmem⟩
    have hreach : ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inr v) :=
      (mem_contractionFinset.mp hw).tail hstep
    exact hno ⟨u, hu, v, hv_unm, hreach⟩

/-- For a system matching `M` and $u \in \delta \mathcal{M}$, if $v$ is an out-neighbor of
$\mathcal{C}_u$ and $(z, v) \in M$, then $z \in \mathcal{C}_u \setminus \{u\}$. -/
theorem mem_erase_contractionFinset_of_mem_outNeighborhoodOfContraction [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M) {u v z : V}
    (hu : u ∈ unmatchedPlus M) (hv : v ∈ outNeighborhoodOfContraction D M u)
    (hzv : (z, v) ∈ M) : z ∈ (contractionFinset D M u).erase u := by
  rw [Finset.mem_erase]
  refine ⟨ne_of_mem_unmatchedPlus_of_mem hu hzv |>.symm, ?_⟩
  obtain ⟨w, hw, hadj⟩ := mem_outNeighborhoodOfContraction.mp hv
  by_cases hwv : (w, v) ∈ M
  · exact hM.fst_eq_of_mem hzv hwv ▸ hw
  · have hstep₁ : (auxBipartiteDigraph D M).Adj (Sum.inl w) (Sum.inr v) := ⟨hadj, hwv⟩
    have hstep₂ : (auxBipartiteDigraph D M).Adj (Sum.inr v) (Sum.inl z) := hzv
    exact mem_contractionFinset.mpr (((mem_contractionFinset.mp hw).tail hstep₁).tail hstep₂)

/-- Berge's theorem (converse direction, certifying termination of Algorithm 1): a system matching
`M` with no augmenting path in $\Gamma^{\mathcal{M}}$ is a maximum system matching. -/
theorem isMaxSystemMatching_of_not_hasAugmentingPath [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) (hno : ¬ HasAugmentingPath D M) :
    IsMaxSystemMatching D M := by
  refine ⟨hM, fun M' hM' ↦ ?_⟩
  let X : Finset V := (unmatchedPlus M).biUnion (contractionFinset D M)
  let Y : Finset V := (unmatchedPlus M).biUnion (outNeighborhoodOfContraction D M)
  have hXY : ∀ w ∈ X, ∀ v, D.Adj w v → v ∈ Y := by
    intro w hw v hadj
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨u, hu, mem_outNeighborhoodOfContraction.mpr ⟨w, hwu, hadj⟩⟩
  have hle := hM'.card_le_of_outAdj_mem X Y hXY
  have hunm_sub : unmatchedPlus M ⊆ X := fun u hu ↦
    Finset.mem_biUnion.mpr ⟨u, hu, self_mem_contractionFinset D M u⟩
  let M_X : Finset (V × V) := M.filter fun e ↦ e.1 ∈ X \ unmatchedPlus M
  have hM_X : IsSystemMatching D M_X := hM.subset (Finset.filter_subset _ M)
  have hplus_X : matchedPlus M_X = X \ unmatchedPlus M := by
    ext z; simp only [mem_matchedPlus, M_X, Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨fun ⟨v, _, hz⟩ ↦ hz, fun ⟨hzX, hzunm⟩ ↦ ?_⟩
    obtain ⟨v, hzv⟩ := mem_matchedPlus.mp (not_not.mp (mt mem_unmatchedPlus.mpr hzunm))
    exact ⟨v, hzv, hzX, hzunm⟩
  have hminus_X : matchedMinus M_X = Y := by
    ext v
    simp only [mem_matchedMinus, M_X, X, Y, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨fun ⟨z, hzv, ⟨u, hu, hzu⟩, _⟩ ↦
      ⟨u, hu, mem_outNeighborhoodOfContraction.mpr ⟨z, hzu, hM.adj_of_mem hzv⟩⟩,
      fun ⟨u, hu, hv⟩ ↦ ?_⟩
    obtain ⟨z, hzv⟩ := mem_matchedMinus.mp
      (mem_matchedMinus_of_mem_outNeighborhoodOfContraction hno hu hv)
    have hz_er := mem_erase_contractionFinset_of_mem_outNeighborhoodOfContraction hM hu hv hzv
    exact ⟨z, hzv, ⟨u, hu, Finset.mem_of_mem_erase hz_er⟩,
      fun hzunm ↦ mem_unmatchedPlus.mp hzunm (mem_matchedPlus.mpr ⟨v, hzv⟩)⟩
  have hY_card : Y.card = X.card - (unmatchedPlus M).card := by
    rw [← hminus_X, hM_X.card_matchedMinus, ← hM_X.card_matchedPlus, hplus_X,
      Finset.card_sdiff_of_subset hunm_sub]
  have hX_le : X.card ≤ Fintype.card V := Finset.card_le_univ X
  have hunm_le_X : (unmatchedPlus M).card ≤ X.card := Finset.card_le_card hunm_sub
  have hunm_card : (unmatchedPlus M).card = Fintype.card V - M.card := hM.card_unmatchedPlus
  have hM_le : M.card ≤ Fintype.card V := hM.card_le_card_univ
  have hsdiff : (Finset.univ \ X).card = Fintype.card V - X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  omega

/-- Berge's theorem for bipartite system matchings: `M` is a maximum system matching if and only if
`M` is a system matching admitting no augmenting path in $\Gamma^{\mathcal{M}}$. -/
theorem isMaxSystemMatching_iff_not_hasAugmentingPath [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} :
    IsMaxSystemMatching D M ↔ IsSystemMatching D M ∧ ¬ HasAugmentingPath D M :=
  ⟨fun hM ↦ ⟨hM.1, not_hasAugmentingPath_of_isMaxSystemMatching hM⟩,
   fun ⟨hM, hno⟩ ↦ isMaxSystemMatching_of_not_hasAugmentingPath hM hno⟩

/-- Algorithm 1 monotone augmentation theorem: every system matching `M₀` can be augmented to a
maximum system matching `M` whose unmatched sets satisfy `unmatchedPlus M ⊆ unmatchedPlus M₀` and
`unmatchedMinus M ⊆ unmatchedMinus M₀`. -/
theorem exists_isMaxSystemMatching_unmatchedPlus_subset [Fintype V] [DecidableEq V]
    {D : Digraph V} {M₀ : Finset (V × V)} (hM₀ : IsSystemMatching D M₀) :
    ∃ M : Finset (V × V),
      IsMaxSystemMatching D M ∧
      unmatchedPlus M ⊆ unmatchedPlus M₀ ∧
      unmatchedMinus M ⊆ unmatchedMinus M₀ := by
  suffices ∀ (k : ℕ) (M : Finset (V × V)),
      IsSystemMatching D M → Fintype.card V - M.card ≤ k →
      ∃ M' : Finset (V × V),
        IsMaxSystemMatching D M' ∧
        unmatchedPlus M' ⊆ unmatchedPlus M ∧
        unmatchedMinus M' ⊆ unmatchedMinus M from
    this (Fintype.card V - M₀.card) M₀ hM₀ le_rfl
  intro k
  induction k with
  | zero =>
    intro M hM hk
    have hcard : M.card = Fintype.card V := by
      have hle := hM.card_le_card_univ; omega
    refine ⟨M, ⟨hM, fun M' hM' ↦ hcard ▸ hM'.card_le_card_univ⟩, subset_rfl, subset_rfl⟩
  | succ k ih =>
    intro M hM hk
    by_cases haug : HasAugmentingPath D M
    · obtain ⟨P, hMP, hcardP, hsubP, hsubM⟩ :=
        exists_card_eq_add_one_of_hasAugmentingPath hM haug
      have hk' : Fintype.card V - (xorMatching M P).card ≤ k := by omega
      obtain ⟨M', hM', hsub₁, hsub₂⟩ := ih (xorMatching M P) hMP hk'
      exact ⟨M', hM', hsub₁.trans hsubP, hsub₂.trans hsubM⟩
    · exact ⟨M, isMaxSystemMatching_of_not_hasAugmentingPath hM haug, subset_rfl, subset_rfl⟩

private noncomputable def contractionSubmatching [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) (u : V) : Finset (V × V) :=
  M.filter fun e ↦ e.1 ∈ (contractionFinset D M u).erase u

private lemma isSystemMatching_contractionSubmatching [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) (u : V) :
    IsSystemMatching D (contractionSubmatching D M u) :=
  hM.subset (Finset.filter_subset _ M)

private lemma matchedPlus_contractionSubmatching [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) (u : V) :
    matchedPlus (contractionSubmatching D M u) = (contractionFinset D M u).erase u := by
  ext z; simp only [mem_matchedPlus, contractionSubmatching, Finset.mem_filter]
  refine ⟨fun ⟨v, _, hz⟩ ↦ hz, fun hz ↦ ?_⟩
  have hz_mem : z ∈ matchedPlus M := by
    apply sdiff_singleton_subset_matchedPlus D M u
    rwa [Finset.mem_sdiff, Finset.mem_singleton, and_comm, ← Finset.mem_erase]
  obtain ⟨v, hzv⟩ := mem_matchedPlus.mp hz_mem
  exact ⟨v, hzv, hz⟩

private lemma matchedMinus_contractionSubmatching [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u : V} (hu : u ∈ unmatchedPlus M) :
    matchedMinus (contractionSubmatching D M u) = outNeighborhoodOfContraction D M u := by
  ext v; simp only [mem_matchedMinus, contractionSubmatching, Finset.mem_filter]
  refine ⟨fun ⟨z, hzv, hz⟩ ↦ ?_, fun hv ↦ ?_⟩
  · exact mem_outNeighborhoodOfContraction.mpr
      ⟨z, Finset.mem_of_mem_erase hz, hM.1.adj_of_mem hzv⟩
  · obtain ⟨z, hzv⟩ := mem_matchedMinus.mp
      (mem_matchedMinus_of_mem_outNeighborhoodOfContraction
        (not_hasAugmentingPath_of_isMaxSystemMatching hM) hu hv)
    exact ⟨z, hzv, mem_erase_contractionFinset_of_mem_outNeighborhoodOfContraction hM.1 hu hv hzv⟩

/-- Contraction deficiency theorem (exact form): for any maximum system matching $\mathcal{M}$ and
unmatched node $u \in \delta \mathcal{M}$,
$|\mathrm{outNeighborhood}(\mathcal{C}_u)| + 1 = |\mathcal{C}_u|$. -/
theorem card_outNeighborhoodOfContraction_add_one [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u : V} (hu : u ∈ unmatchedPlus M) :
    (outNeighborhoodOfContraction D M u).card + 1 = (contractionFinset D M u).card := by
  have hsub := isSystemMatching_contractionSubmatching hM.1 u
  rw [← matchedMinus_contractionSubmatching hM hu, hsub.card_matchedMinus,
    ← hsub.card_matchedPlus, matchedPlus_contractionSubmatching,
    Finset.card_erase_add_one (self_mem_contractionFinset D M u)]

/-- Contraction deficiency theorem (strict inequality): for any maximum system matching
$\mathcal{M}$ and $u \in \delta \mathcal{M}$, the contraction $\mathcal{C}_u$ links to a strictly
smaller group of out-neighbors in $\mathcal{V}^-$. -/
theorem card_outNeighborhoodOfContraction_lt [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u : V} (hu : u ∈ unmatchedPlus M) :
    (outNeighborhoodOfContraction D M u).card < (contractionFinset D M u).card := by
  have h := card_outNeighborhoodOfContraction_add_one hM hu; omega

/-- Universal matching intersection theorem: for any maximum system matching $\mathcal{M}$, any
unmatched node $u \in \delta \mathcal{M}$, and *any* system matching `M'` of `D`, the contraction
$\mathcal{C}_u$ contains at least one node in `unmatchedPlus M'`. -/
theorem nonempty_contractionFinset_inter_unmatchedPlus_of_isSystemMatching [Fintype V]
    [DecidableEq V] {D : Digraph V} {M M' : Finset (V × V)} (hM : IsMaxSystemMatching D M)
    {u : V} (hu : u ∈ unmatchedPlus M) (hM' : IsSystemMatching D M') :
    (contractionFinset D M u ∩ unmatchedPlus M').Nonempty := by
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  let M'_u := M'.filter fun e ↦ e.1 ∈ contractionFinset D M u
  have hM'_u : IsSystemMatching D M'_u := hM'.subset (Finset.filter_subset _ M')
  have hplus : matchedPlus M'_u = contractionFinset D M u := by
    ext w; simp only [mem_matchedPlus, M'_u, Finset.mem_filter]
    refine ⟨fun ⟨v, _, hw⟩ ↦ hw, fun hw ↦ ?_⟩
    have hw_not_unm : w ∉ unmatchedPlus M' :=
      fun hw_unm ↦ Finset.notMem_empty w (hnot ▸ Finset.mem_inter.mpr ⟨hw, hw_unm⟩)
    rw [mem_unmatchedPlus, not_not] at hw_not_unm
    obtain ⟨v, hwv⟩ := mem_matchedPlus.mp hw_not_unm
    exact ⟨v, hwv, hw⟩
  have hminus : matchedMinus M'_u ⊆ outNeighborhoodOfContraction D M u := by
    intro v hv; simp only [mem_matchedMinus, M'_u, Finset.mem_filter] at hv
    obtain ⟨w, hwv, hw⟩ := hv
    exact mem_outNeighborhoodOfContraction.mpr ⟨w, hw, hM'.adj_of_mem hwv⟩
  have hle : (contractionFinset D M u).card ≤ (outNeighborhoodOfContraction D M u).card := by
    rw [← hplus, hM'_u.card_matchedPlus, ← hM'_u.card_matchedMinus]
    exact Finset.card_le_card hminus
  exact Nat.not_lt.mpr hle (card_outNeighborhoodOfContraction_lt hM hu)

/-- Characterization of contraction membership via maximum-matching exchange: for a maximum system
matching $\mathcal{M}$ and $u \in \delta \mathcal{M}$, $w \in \mathcal{C}_u$ iff there exists a
maximum system matching $\mathcal{M}'$ with unmatched node set
$(\delta \mathcal{M} \setminus \{u\}) \cup \{w\}$. -/
theorem mem_contractionFinset_iff_exists_isMaxSystemMatching_unmatchedPlus_eq [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M)
    {u w : V} (hu : u ∈ unmatchedPlus M) :
    w ∈ contractionFinset D M u ↔
      ∃ M' : Finset (V × V),
        IsMaxSystemMatching D M' ∧
        unmatchedPlus M' = insert w ((unmatchedPlus M).erase u) := by
  refine ⟨fun hw ↦ ?_, fun ⟨M', hM', hplus'⟩ ↦ ?_⟩
  · obtain ⟨M', hM', _, hplus', _⟩ :=
      exists_isMaxSystemMatching_exchange_of_mem_contractionFinset hM hu hw
    exact ⟨M', hM', hplus'⟩
  · obtain ⟨z, hz⟩ :=
      nonempty_contractionFinset_inter_unmatchedPlus_of_isSystemMatching hM hu hM'.1
    rw [Finset.mem_inter, hplus', Finset.mem_insert] at hz
    rcases hz.2 with rfl | hz_erase
    · exact hz.1
    · exfalso
      have hz_inter : z ∈ contractionFinset D M u ∩ unmatchedPlus M :=
        Finset.mem_inter.mpr ⟨hz.1, Finset.mem_of_mem_erase hz_erase⟩
      rw [contractionFinset_inter_unmatchedPlus D M hu, Finset.mem_singleton] at hz_inter
      exact (Finset.mem_erase.mp hz_erase).1 hz_inter

end MatchingExchangeAndAugmentation

end Papers.arxiv_2105_10641
