module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.ObjectSplicing

/-!
# Consensus Object Lower Bound (Theorem 2, "only if")

Formalizes Appendix B.2 (`main.tex:657-720`) of Ryabinin, Gotsman, and Sutra: any `f`-resilient
partially synchronous consensus object protocol satisfying item 1 of Definition 5
(`IsETwoStepItem1`) over a nontrivial value domain (with `2 ≤ |Π|` and `e ≤ f`) requires
`max (2 * e + f - 1) (2 * f + 1) ≤ |Π|`.

## Main results

* `object_lower_bound_item1`: Theorem 2 ("only if") using only item 1 of Definition 5
  (`main.tex:548`, `657-720`).
* `object_lower_bound`: Theorem 2 ("only if") for `IsETwoStep` consensus object protocols.
-/

public section

namespace Papers.arxiv_2505_03627

/-- **Theorem 2, "only if" (`lower:object`, `main.tex:548`, `657-720`)**: Every `f`-resilient
partially synchronous consensus object protocol satisfying item 1 of Definition 5
(`IsETwoStepItem1`) over a nontrivial value domain (with `2 ≤ |Π|` and `e ≤ f`) requires
`max (2 * e + f - 1) (2 * f + 1) ≤ |Π|`. -/
theorem object_lower_bound_item1 {P V S M : Type*} [Fintype P] [DecidableEq P] [Nontrivial V]
    {π : ObjectProtocol P V S M} {Δ f e : ℕ} (hΔ : 0 < Δ)
    (h2 : 2 ≤ Fintype.card P) (hef : e ≤ f)
    (hres : π.IsFResilient Δ f) (hfast1 : π.IsETwoStepItem1 Δ e) :
    max (2 * e + f - 1) (2 * f + 1) ≤ Fintype.card P := by
  have hdls : 2 * f + 1 ≤ Fintype.card P := object_resilient_card_ge hΔ h2 hres
  rw [max_le_iff]
  refine ⟨?_, hdls⟩
  by_contra hlt
  push Not at hlt
  have he3 : 3 ≤ e := by omega
  let f' : ℕ := Fintype.card P + 2 - 2 * e
  have hf'3 : 3 ≤ f' := by omega
  have hf'f : f' ≤ f := by omega
  have hn : Fintype.card P = 2 * e + f' - 2 := by omega
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  -- Partition `Π = F ⊔ E₀* ⊔ E₁* ⊔ {p, q}` with `|F| = f' - 2 ≥ 1`, `|E₀*| = |E₁*| = e - 1 ≥ 2`.
  obtain ⟨F, _, hFc⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (n := f' - 2)
      (by rw [Finset.card_univ]; omega)
  obtain ⟨E₀Star, hE0S_sub, hE0Sc⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ \ F) (n := e - 1)
      (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hFc]; omega)
  obtain ⟨E₁Star, hE1S_sub, hE1Sc⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ \ F) \ E₀Star) (n := e - 1)
      (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE0S_sub, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ, hFc, hE0Sc]; omega)
  let Rem : Finset P := ((Finset.univ \ F) \ E₀Star) \ E₁Star
  have hRem_card : Rem.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE1S_sub, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hE0S_sub, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, hFc, hE0Sc, hE1Sc]; omega
  obtain ⟨p, q, hpq, hRem_eq⟩ := Finset.card_eq_two.mp hRem_card
  have hpRem : p ∈ Rem := by rw [hRem_eq]; simp
  have hqRem : q ∈ Rem := by rw [hRem_eq]; simp
  have hpRem' : ((p ∉ F ∧ p ∉ E₀Star) ∧ p ∉ E₁Star) := by
    simpa only [Rem, Finset.mem_sdiff, Finset.mem_univ, true_and] using hpRem
  have hqRem' : ((q ∉ F ∧ q ∉ E₀Star) ∧ q ∉ E₁Star) := by
    simpa only [Rem, Finset.mem_sdiff, Finset.mem_univ, true_and] using hqRem
  have hpF : p ∉ F := hpRem'.1.1
  have hpE0 : p ∉ E₀Star := hpRem'.1.2
  have hpE1 : p ∉ E₁Star := hpRem'.2
  have hqF : q ∉ F := hqRem'.1.1
  have hqE0 : q ∉ E₀Star := hqRem'.1.2
  have hqE1 : q ∉ E₁Star := hqRem'.2
  have hFE0 : Disjoint F E₀Star := Finset.disjoint_of_subset_right hE0S_sub Finset.disjoint_sdiff
  have hFE1 : Disjoint F E₁Star :=
    Finset.disjoint_of_subset_right (hE1S_sub.trans Finset.sdiff_subset) Finset.disjoint_sdiff
  have hE01 : Disjoint E₀Star E₁Star :=
    Finset.disjoint_of_subset_right hE1S_sub Finset.disjoint_sdiff
  have hpart : F ∪ E₀Star ∪ E₁Star ∪ {p, q} = Finset.univ := by
    rw [← hRem_eq]
    ext x
    simp only [Finset.mem_univ, iff_true, Rem, Finset.mem_union, Finset.mem_sdiff, true_and]
    by_cases hF : x ∈ F
    · exact Or.inl (Or.inl (Or.inl hF))
    · by_cases h0 : x ∈ E₀Star
      · exact Or.inl (Or.inl (Or.inr h0))
      · by_cases h1 : x ∈ E₁Star
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨⟨hF, h0⟩, h1⟩
  obtain ⟨r_surv, hr_surv⟩ := Finset.card_pos.mp (by omega : 0 < E₀Star.card)
  have hCrash_le : (F ∪ {p, q}).card ≤ f := by
    have hdisj_Fp : Disjoint F {p, q} := by
      rw [Finset.disjoint_right]; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpF
      · exact hqF
    rw [Finset.card_union_of_disjoint hdisj_Fp, Finset.card_pair hpq, hFc]; omega
  -- Construct the two `e`-sized fault sets `univ \ E₀` and `univ \ E₁`.
  let E₀ : Finset P := F ∪ E₀Star ∪ {p}
  let E₁ : Finset P := F ∪ E₁Star ∪ {q}
  have hE0c : E₀.card = Fintype.card P - e := by
    have hdp : p ∉ F ∪ E₀Star := by simp [hpF, hpE0]
    rw [show E₀ = insert p (F ∪ E₀Star) by ext x; simp [E₀],
      Finset.card_insert_of_notMem hdp, Finset.card_union_of_disjoint hFE0, hFc, hE0Sc]; omega
  have hE1c : E₁.card = Fintype.card P - e := by
    have hdq : q ∉ F ∪ E₁Star := by simp [hqF, hqE1]
    rw [show E₁ = insert q (F ∪ E₁Star) by ext x; simp [E₁],
      Finset.card_insert_of_notMem hdq, Finset.card_union_of_disjoint hFE1, hFc, hE1Sc]; omega
  have hcompl0_card : (Finset.univ \ E₀).card = e := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hE0c]; omega
  have hcompl1_card : (Finset.univ \ E₁).card = e := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hE1c]; omega
  obtain ⟨r₀, hr0_sync, hr0_solo, w₀, hw₀⟩ :=
    hfast1 (Finset.univ \ E₀) hcompl0_card v₀ p (by simp [E₀])
  obtain ⟨q₀, hq₀⟩ :=
    (ObjectProtocol.IsFResilient.mono π hres (hcompl0_card.symm ▸ hef)).validity hr0_sync.valid hw₀
  have hw0_eq : w₀ = v₀ :=
    (obj_onlyProposes_proposed_eq hr0_solo (2 * Δ + 1) q₀ w₀ hq₀).2
  rw [hw0_eq] at hw₀
  obtain ⟨r₁, hr1_sync, hr1_solo, w₁, hw₁⟩ :=
    hfast1 (Finset.univ \ E₁) hcompl1_card v₁ q (by simp [E₁])
  obtain ⟨q₁, hq₁⟩ :=
    (ObjectProtocol.IsFResilient.mono π hres (hcompl1_card.symm ▸ hef)).validity hr1_sync.valid hw₁
  have hw1_eq : w₁ = v₁ :=
    (obj_onlyProposes_proposed_eq hr1_solo (2 * Δ + 1) q₁ w₁ hq₁).2
  rw [hw1_eq] at hw₁
  exact object_splice_contradiction hΔ hres hne hpF hpE0 hpE1 hqF hqE0 hqE1 hpq
    hFE0 hFE1 hE01 hpart hr_surv hCrash_le hr0_sync hr0_solo hw₀ hr1_sync hr1_solo hw₁

/-- **Theorem 2, "only if" (`lower:object`, `main.tex:285-288`, `657-720`)**: Every `f`-resilient
`e`-two-step consensus object protocol over a nontrivial value domain (with `2 ≤ |Π|` and `e ≤ f`)
requires `max (2 * e + f - 1) (2 * f + 1) ≤ |Π|`. -/
theorem object_lower_bound {P V S M : Type*} [Fintype P] [DecidableEq P] [Nontrivial V]
    {π : ObjectProtocol P V S M} {Δ f e : ℕ} (hΔ : 0 < Δ)
    (h2 : 2 ≤ Fintype.card P) (hef : e ≤ f)
    (hres : π.IsFResilient Δ f) (hfast : π.IsETwoStep Δ e) :
    max (2 * e + f - 1) (2 * f + 1) ≤ Fintype.card P :=
  object_lower_bound_item1 hΔ h2 hef hres hfast.solo_twoStep

end Papers.arxiv_2505_03627
