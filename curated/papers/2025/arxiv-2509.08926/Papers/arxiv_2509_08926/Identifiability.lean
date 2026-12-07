module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ahmad, Evan Murphy, Vladimir A.
   Krylov, "Similarity-based Outlier Detection for Noisy Object Re-Identification Using Beta
   Mixtures", arXiv:2509.08926 (v1), https://arxiv.org/abs/2509.08926v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2509_08926.GammaMellin

/-!
# Identifiability of Two-Component Beta Distribution Mixtures

Formalizes Theorems 1 and 2 of Section IV (`\label{sec:Beta}`, lines 301–391) of Ahmad, Murphy,
and Krylov, *"Similarity-based Outlier Detection for Noisy Object Re-Identification Using Beta
Mixtures"* (`arXiv:2509.08926v1`), under standard Lean axioms, building on `GammaMellin`:
1. **Theorem 1, non-collapse, and counterexample**: when
   $(a_1, b_1) - (a_2, b_2) \notin \mathbb{Z}^2$ on $\mathbb{R}_{>0}^2$ and $\pi \in (0, 1)$,
   $F(x) = \pi f(x; a_1, b_1) + (1 - \pi) f(x; a_2, b_2)$ is uniquely represented up to swap (via
   Mellin analytic continuation, pole comparison, and Lemma 1 residues), cannot collapse to a
   single Beta density, and fails at $(2, 2), (2, 3)$.
2. **Theorem 2**: countability, measurability, and measure zero of
   `integerShiftSet` and `jointIntegerShiftSet`, Lebesgue a.e. identifiability, and
   probability-$1$ identifiability for atomless, absolutely continuous, product 4D, and 5D
   measures.

## Source correspondence
- `IEEE_Transaction.tex` (`\label{sec:Beta}`, lines 301–391):
  `\label{th:1}` (lines 301–368), counterexample (lines 370–375), `\label{th:2}` (lines 378–388).

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_08926

/-! ### Section IV: Theorem 1 (Mellin-Transform Proof of Identifiability) -/

section Theorem1

private lemma twoBetaMixtureMellin_swap (π a₁ b₁ a₂ b₂ t : ℝ) :
    twoBetaMixtureMellin (1 - π) a₂ b₂ a₁ b₁ t = twoBetaMixtureMellin π a₁ b₁ a₂ b₂ t := by
  simp only [twoBetaMixtureMellin_def, sub_sub_cancel, add_comm]

private lemma notMem_realPoleSet_of_lt {α t₀ : ℝ} (ht : 1 - α < t₀) : t₀ ∉ realPoleSet α := by
  intro h; rcases mem_realPoleSet_iff.mp h with ⟨k, rfl⟩; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma tendsto_sub_mul_twoBetaMixtureMellin_eq_zero_of_lt
    {p c₁ d₁ c₂ d₂ t₀ : ℝ} (hc : c₁ ≤ c₂) (ht₀ : 1 - c₁ < t₀) :
    Tendsto (fun t : ℝ ↦ (t - t₀) * twoBetaMixtureMellin p c₁ d₁ c₂ d₂ t) (𝓝[>] t₀) (𝓝 0) := by
  have h1 := (tendsto_sub_mul_betaMellin_eq_zero_of_notMem (β := d₁)
    (notMem_realPoleSet_of_lt ht₀)).const_mul p
  have h2 := (tendsto_sub_mul_betaMellin_eq_zero_of_notMem (β := d₂)
    (notMem_realPoleSet_of_lt (by linarith : 1 - c₂ < t₀))).const_mul (1 - p)
  simpa only [mul_zero, add_zero] using (h1.add h2).congr fun t ↦ by
    rw [twoBetaMixtureMellin_def]; ring

private lemma tendsto_sub_mul_betaMellin_zero (p a b : ℝ) :
    Tendsto (fun t : ℝ ↦ p * ((t - (1 - a)) * betaMellin a b t))
      (𝓝[>] (1 - a)) (𝓝 (mellinResidueValue p a b 0)) := by
  simpa only [mellinPoleSeq_zero, mellinResidueValue_def, Nat.cast_zero, neg_zero, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_div_assoc', mul_assoc]
    using (tendsto_sub_mul_betaMellin a b 0).const_mul p

private lemma tendsto_sub_mul_twoBetaMixtureMellin_first_pos {p c₁ d₁ c₂ d₂ : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hc : c₁ ≤ c₂) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun t : ℝ ↦
      (t - (1 - c₁)) * twoBetaMixtureMellin p c₁ d₁ c₂ d₂ t) (𝓝[>] (1 - c₁)) (𝓝 L) := by
  have h1 := tendsto_sub_mul_betaMellin_zero p c₁ d₁
  rcases eq_or_lt_of_le hc with rfl | hlt
  · refine ⟨mellinResidueValue p c₁ d₁ 0 + mellinResidueValue (1 - p) c₁ d₂ 0,
      add_pos (mellinResidueValue_zero_pos hp.1 hc₁ hd₁)
        (mellinResidueValue_zero_pos (sub_pos.mpr hp.2) hc₁ hd₂),
      (h1.add (tendsto_sub_mul_betaMellin_zero (1 - p) c₁ d₂)).congr fun t ↦ by
        rw [twoBetaMixtureMellin_def]; ring⟩
  · have h2 := (tendsto_sub_mul_betaMellin_eq_zero_of_notMem (β := d₂)
      (notMem_realPoleSet_of_lt (by linarith : 1 - c₂ < 1 - c₁))).const_mul (1 - p)
    refine ⟨mellinResidueValue p c₁ d₁ 0, mellinResidueValue_zero_pos hp.1 hc₁ hd₁, ?_⟩
    simpa only [mul_zero, add_zero] using (h1.add h2).congr fun t ↦ by
      rw [twoBetaMixtureMellin_def]; ring

private lemma mem_realPoleSet_of_second_pole {p c₁ d₁ c₂ d₂ p' d₁' c₂' d₂' : ℝ}
    (hp : 0 < 1 - p) (hc₂ : 0 < c₂) (hd₂ : 0 < d₂) (hc_rev : ∀ m : ℤ, c₂ - c₁ ≠ (m : ℝ))
    (heq : twoBetaMixtureMellin p c₁ d₁ c₂ d₂ =ᶠ[𝓝[>] (1 - c₂)]
      twoBetaMixtureMellin p' c₁ d₁' c₂' d₂') : 1 - c₂ ∈ realPoleSet c₂' := by
  have hL := (tendsto_sub_mul_twoBetaMixtureMellin (1 - p) c₂ d₂ c₁ d₁ 0 hc_rev).congr
    fun t ↦ by rw [twoBetaMixtureMellin_swap]
  simp only [mellinPoleSeq_zero] at hL
  refine mem_realPoleSet_of_tendsto_sub_mul_ne_zero (β := d₂') fun h0 ↦
    (mellinResidueValue_zero_pos hp hc₂ hd₂).ne' ?_
  have hnot1 : 1 - c₂ ∉ realPoleSet c₁ := by
    rw [← mellinPoleSeq_zero c₂]
    exact mellinPoleSeq_notMem_realPoleSet_of_sub_notMem_int hc_rev 0
  have hR1 := (tendsto_sub_mul_betaMellin_eq_zero_of_notMem (β := d₁') hnot1).const_mul p'
  have hR : Tendsto (fun t ↦ (t - (1 - c₂)) * twoBetaMixtureMellin p' c₁ d₁' c₂' d₂' t)
      (𝓝[>] (1 - c₂)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hR1.add (h0.const_mul (1 - p'))).congr fun t ↦ by
      rw [twoBetaMixtureMellin_def]; ring
  exact tendsto_nhds_unique hL (hR.congr' (heq.mono fun t ht ↦ by dsimp only; rw [← ht]))

private lemma recover_b_pi_of_mellin_eq {p c₁ d₁ c₂ d₂ p' d₁' d₂' : ℝ}
    (hp : 0 < p) (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hp' : 0 < p') (hd₁' : 0 < d₁')
    (hc : ∀ m : ℤ, c₁ - c₂ ≠ (m : ℝ))
    (hM : ∀ n : ℕ, twoBetaMixtureMellin p c₁ d₁ c₂ d₂ =ᶠ[𝓝[>] (mellinPoleSeq c₁ n)]
      twoBetaMixtureMellin p' c₁ d₁' c₂ d₂') : d₁' = d₁ ∧ p' = p := by
  have hres (n : ℕ) : mellinResidueValue p c₁ d₁ n = mellinResidueValue p' c₁ d₁' n := by
    refine tendsto_nhds_unique (tendsto_sub_mul_twoBetaMixtureMellin p c₁ d₁ c₂ d₂ n hc)
      ((tendsto_sub_mul_twoBetaMixtureMellin p' c₁ d₁' c₂ d₂' n hc).congr' ?_)
    filter_upwards [(hM n).symm] with t ht; rw [ht]
  have hd : d₁' = d₁ := by
    rw [← recoverB_from_mellinResidueValue hp.ne' hc₁ hd₁,
      ← recoverB_from_mellinResidueValue hp'.ne' hc₁ hd₁', hres 0, hres 1]
  refine ⟨hd, ?_⟩
  rw [← recoverPi_from_mellinResidueValue (π := p) hc₁ hd₁,
    ← recoverPi_from_mellinResidueValue (π := p') hc₁ hd₁', ← hres 0, hd]

private theorem twoBetaMixture_unique_ordered {π a₁ b₁ a₂ b₂ π' a₁' b₁' a₂' b₂' : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hπ : π ∈ Ioo (0 : ℝ) 1)
    (ha₁' : 0 < a₁') (hb₁' : 0 < b₁') (ha₂' : 0 < a₂') (hb₂' : 0 < b₂')
    (hπ' : π' ∈ Ioo (0 : ℝ) 1) (ha : a₁ ≤ a₂) (ha' : a₁' ≤ a₂')
    (ha_int : ∀ m : ℤ, a₁ - a₂ ≠ (m : ℝ)) (heq : ∀ x ∈ Ioo (0 : ℝ) 1,
      twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture π' a₁' b₁' a₂' b₂' x) :
    π' = π ∧ a₁' = a₁ ∧ b₁' = b₁ ∧ a₂' = a₂ ∧ b₂' = b₂ := by
  have hM := eventuallyEq_twoBetaMixtureMellin_nhdsGT ha₁ hb₁ ha₂ hb₂ ha₁' hb₁' ha₂' hb₂' heq
  have hnot_lt_first : ∀ {p c₁ d₁ c₂ d₂ p' c₁' d₁' c₂' d₂' : ℝ},
      p ∈ Ioo (0 : ℝ) 1 → 0 < c₁ → 0 < d₁ → 0 < d₂ → c₁ ≤ c₂ → c₁' ≤ c₂' →
      twoBetaMixtureMellin p c₁ d₁ c₂ d₂ =ᶠ[𝓝[>] (1 - c₁)]
        twoBetaMixtureMellin p' c₁' d₁' c₂' d₂' → ¬ c₁ < c₁' := by
    intro p c₁ d₁ c₂ d₂ p' c₁' d₁' c₂' d₂' hp hc₁ hd₁ hd₂ hc hc' hEq hlt
    obtain ⟨L, _, hL⟩ := tendsto_sub_mul_twoBetaMixtureMellin_first_pos hp hc₁ hd₁ hd₂ hc
    have hR : Tendsto (fun t : ℝ ↦ (t - (1 - c₁)) * twoBetaMixtureMellin p c₁ d₁ c₂ d₂ t)
        (𝓝[>] (1 - c₁)) (𝓝 0) :=
      (tendsto_sub_mul_twoBetaMixtureMellin_eq_zero_of_lt (p := p') (d₁ := d₁') (d₂ := d₂')
        hc' (by linarith)).congr' (hEq.symm.mono fun t ht ↦ by dsimp only; rw [ht])
    linarith [tendsto_nhds_unique hL hR]
  have ha₁_eq : a₁' = a₁ := le_antisymm
    (not_lt.mp (hnot_lt_first hπ ha₁ hb₁ hb₂ ha ha' (hM (1 - a₁))))
    (not_lt.mp (hnot_lt_first hπ' ha₁' hb₁' hb₂' ha' ha (hM (1 - a₁')).symm))
  have ha_rev : ∀ m : ℤ, a₂ - a₁ ≠ (m : ℝ) := fun m hm ↦ ha_int (-m) (by push_cast; linarith)
  rcases mem_realPoleSet_iff.mp (mem_realPoleSet_of_second_pole (sub_pos.mpr hπ.2) ha₂ hb₂
      ha_rev (by simpa only [ha₁_eq] using hM (1 - a₂))) with ⟨k, hk⟩
  have ha'_rev : ∀ m : ℤ, a₂' - a₁' ≠ (m : ℝ) := fun m hm ↦
    ha_int (-m - k) (by push_cast; linarith)
  rcases mem_realPoleSet_iff.mp (mem_realPoleSet_of_second_pole (sub_pos.mpr hπ'.2) ha₂' hb₂'
      ha'_rev (by simpa only [← ha₁_eq] using (hM (1 - a₂')).symm)) with ⟨k', hk'⟩
  have ha₂_eq : a₂' = a₂ := by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) k']
  obtain ⟨hb₁_eq, hπ_eq⟩ := recover_b_pi_of_mellin_eq hπ.1 ha₁ hb₁ hπ'.1 hb₁' ha_int fun n ↦ by
    simpa only [ha₁_eq, ha₂_eq] using hM (mellinPoleSeq a₁ n)
  obtain ⟨hb₂_eq, _⟩ := recover_b_pi_of_mellin_eq (sub_pos.mpr hπ.2) ha₂ hb₂
    (sub_pos.mpr hπ'.2) hb₂' (d₂ := b₁) (d₂' := b₁') ha_rev fun n ↦ by
      filter_upwards [hM (mellinPoleSeq a₂ n)] with t ht
      rw [twoBetaMixtureMellin_swap π, twoBetaMixtureMellin_swap π', ht, ha₁_eq, ha₂_eq]
  exact ⟨hπ_eq, ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq⟩

private theorem twoBetaMixture_unique_of_first_sub_notMem_int
    {π a₁ b₁ a₂ b₂ π' a₁' b₁' a₂' b₂' : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hπ : π ∈ Ioo (0 : ℝ) 1)
    (ha₁' : 0 < a₁') (hb₁' : 0 < b₁') (ha₂' : 0 < a₂') (hb₂' : 0 < b₂')
    (hπ' : π' ∈ Ioo (0 : ℝ) 1) (ha_int : ∀ m : ℤ, a₁ - a₂ ≠ (m : ℝ))
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1,
      twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture π' a₁' b₁' a₂' b₂' x) :
    (π' = π ∧ a₁' = a₁ ∧ b₁' = b₁ ∧ a₂' = a₂ ∧ b₂' = b₂) ∨
      (π' = 1 - π ∧ a₁' = a₂ ∧ b₁' = b₂ ∧ a₂' = a₁ ∧ b₂' = b₁) := by
  have h1mπ : 1 - π ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hπ.2], by linarith [hπ.1]⟩
  have h1mπ' : 1 - π' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hπ'.2], by linarith [hπ'.1]⟩
  have ha_rev : ∀ m : ℤ, a₂ - a₁ ≠ (m : ℝ) := fun m hm ↦ ha_int (-m) (by push_cast; linarith)
  rcases le_total a₁ a₂ with ha_le | ha_ge <;> rcases le_total a₁' a₂' with ha'_le | ha'_ge
  · exact Or.inl (twoBetaMixture_unique_ordered ha₁ hb₁ ha₂ hb₂ hπ ha₁' hb₁' ha₂' hb₂' hπ'
      ha_le ha'_le ha_int heq)
  · obtain ⟨_, ha2, hb2, ha1, hb1⟩ := twoBetaMixture_unique_ordered ha₁ hb₁ ha₂ hb₂ hπ ha₂'
      hb₂' ha₁' hb₁' h1mπ' ha_le ha'_ge ha_int fun x hx ↦
        (twoBetaMixture_swap π' a₁' b₁' a₂' b₂' x).trans (heq x hx).symm |>.symm
    exact Or.inr ⟨by linarith, ha1, hb1, ha2, hb2⟩
  · obtain ⟨hπ_eq, ha1, hb1, ha2, hb2⟩ := twoBetaMixture_unique_ordered ha₂ hb₂ ha₁ hb₁ h1mπ ha₁'
      hb₁' ha₂' hb₂' hπ' ha_ge ha'_le ha_rev fun x hx ↦
        (twoBetaMixture_swap π a₁ b₁ a₂ b₂ x).trans (heq x hx)
    exact Or.inr ⟨hπ_eq, ha1, hb1, ha2, hb2⟩
  · obtain ⟨_, ha2, hb2, ha1, hb1⟩ := twoBetaMixture_unique_ordered ha₂ hb₂ ha₁ hb₁ h1mπ ha₂'
      hb₂' ha₁' hb₁' h1mπ' ha_ge ha'_ge ha_rev fun x hx ↦ by
        rw [twoBetaMixture_swap, twoBetaMixture_swap]; exact heq x hx
    exact Or.inl ⟨by linarith, ha1, hb1, ha2, hb2⟩

/-- Identifiability predicate for a two-component Beta mixture up to component permutation. -/
def IsIdentifiableTwoBetaMixture (π a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  ∀ ⦃π' a₁' b₁' a₂' b₂' : ℝ⦄, 0 < a₁' → 0 < b₁' → 0 < a₂' → 0 < b₂' → π' ∈ Ioo (0 : ℝ) 1 →
    (∀ x ∈ Ioo (0 : ℝ) 1,
      twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture π' a₁' b₁' a₂' b₂' x) →
    (π' = π ∧ a₁' = a₁ ∧ b₁' = b₁ ∧ a₂' = a₂ ∧ b₂' = b₂) ∨
      (π' = 1 - π ∧ a₁' = a₂ ∧ b₁' = b₂ ∧ a₂' = a₁ ∧ b₂' = b₁)
theorem isIdentifiableTwoBetaMixture_def (π a₁ b₁ a₂ b₂ : ℝ) :
    IsIdentifiableTwoBetaMixture π a₁ b₁ a₂ b₂ ↔
      ∀ ⦃π' a₁' b₁' a₂' b₂' : ℝ⦄, 0 < a₁' → 0 < b₁' → 0 < a₂' → 0 < b₂' → π' ∈ Ioo (0 : ℝ) 1 →
        (∀ x ∈ Ioo (0 : ℝ) 1,
          twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture π' a₁' b₁' a₂' b₂' x) →
        (π' = π ∧ a₁' = a₁ ∧ b₁' = b₁ ∧ a₂' = a₂ ∧ b₂' = b₂) ∨
          (π' = 1 - π ∧ a₁' = a₂ ∧ b₁' = b₂ ∧ a₂' = a₁ ∧ b₂' = b₁) := Iff.rfl

/-- **Theorem 1**: For $(a_1, b_1), (a_2, b_2) \in \mathbb{R}_{>0}^2$ and
$\pi \in (0, 1)$, if $(a_1, b_1) - (a_2, b_2) \notin \mathbb{Z}^2$, then $F$ has a unique
representation as a mixture of two Beta distributions. -/
theorem isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod {π a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hπ : π ∈ Ioo (0 : ℝ) 1)
    (hnot_int : ¬ ((∃ m : ℤ, a₁ - a₂ = (m : ℝ)) ∧ (∃ n : ℤ, b₁ - b₂ = (n : ℝ)))) :
    IsIdentifiableTwoBetaMixture π a₁ b₁ a₂ b₂ := by
  intro π' a₁' b₁' a₂' b₂' ha₁' hb₁' ha₂' hb₂' hπ' heq
  by_cases ha : ∃ m : ℤ, a₁ - a₂ = (m : ℝ)
  · have hb : ∀ n : ℤ, b₁ - b₂ ≠ (n : ℝ) := fun n hn ↦ hnot_int ⟨ha, ⟨n, hn⟩⟩
    rcases twoBetaMixture_unique_of_first_sub_notMem_int hb₁ ha₁ hb₂ ha₂ hπ hb₁' ha₁' hb₂' ha₂'
        hπ' hb (fun x hx ↦ (twoBetaMixture_one_sub π a₁ b₁ a₂ b₂ x).symm.trans
          ((heq (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).trans
            (twoBetaMixture_one_sub π' a₁' b₁' a₂' b₂' x))) with
      ⟨hπ_eq, hb1, ha1, hb2, ha2⟩ | ⟨hπ_eq, hb1, ha1, hb2, ha2⟩
    exacts [Or.inl ⟨hπ_eq, ha1, hb1, ha2, hb2⟩, Or.inr ⟨hπ_eq, ha1, hb1, ha2, hb2⟩]
  · push Not at ha
    exact twoBetaMixture_unique_of_first_sub_notMem_int ha₁ hb₁ ha₂ hb₂ hπ ha₁' hb₁' ha₂' hb₂'
      hπ' ha heq

/-- Pointwise density equivalence formulation of **Theorem 1**. -/
theorem twoBetaMixture_eq_iff {π a₁ b₁ a₂ b₂ π' a₁' b₁' a₂' b₂' : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hπ : π ∈ Ioo (0 : ℝ) 1)
    (ha₁' : 0 < a₁') (hb₁' : 0 < b₁') (ha₂' : 0 < a₂') (hb₂' : 0 < b₂')
    (hπ' : π' ∈ Ioo (0 : ℝ) 1)
    (hnot_int : ¬ ((∃ m : ℤ, a₁ - a₂ = (m : ℝ)) ∧ (∃ n : ℤ, b₁ - b₂ = (n : ℝ)))) :
    twoBetaMixture π a₁ b₁ a₂ b₂ = twoBetaMixture π' a₁' b₁' a₂' b₂' ↔
      (π' = π ∧ a₁' = a₁ ∧ b₁' = b₁ ∧ a₂' = a₂ ∧ b₂' = b₂) ∨
        (π' = 1 - π ∧ a₁' = a₂ ∧ b₁' = b₂ ∧ a₂' = a₁ ∧ b₂' = b₁) := by
  refine ⟨fun h ↦ isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hnot_int
      ha₁' hb₁' ha₂' hb₂' hπ' fun x _ ↦ congrFun h x, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩)
  exacts [rfl, funext fun x ↦ (twoBetaMixture_swap _ _ _ _ _ x).symm]

/-- Measure-theoretic formulation of **Theorem 1**. -/
theorem twoBetaMixtureMeasure_eq_iff {π a₁ b₁ a₂ b₂ π' a₁' b₁' a₂' b₂' : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hπ : π ∈ Ioo (0 : ℝ) 1)
    (ha₁' : 0 < a₁') (hb₁' : 0 < b₁') (ha₂' : 0 < a₂') (hb₂' : 0 < b₂')
    (hπ' : π' ∈ Ioo (0 : ℝ) 1)
    (hnot_int : ¬ ((∃ m : ℤ, a₁ - a₂ = (m : ℝ)) ∧ (∃ n : ℤ, b₁ - b₂ = (n : ℝ)))) :
    twoBetaMixtureMeasure π a₁ b₁ a₂ b₂ = twoBetaMixtureMeasure π' a₁' b₁' a₂' b₂' ↔
      (π' = π ∧ a₁' = a₁ ∧ b₁' = b₁ ∧ a₂' = a₂ ∧ b₂' = b₂) ∨
        (π' = 1 - π ∧ a₁' = a₂ ∧ b₁' = b₂ ∧ a₂' = a₁ ∧ b₂' = b₁) := by
  refine ⟨fun hmeas ↦ ?_, ?_⟩
  · rw [twoBetaMixtureMeasure_eq_withDensity (Ioo_subset_Icc_self hπ) ha₁ hb₁ ha₂ hb₂,
      twoBetaMixtureMeasure_eq_withDensity (Ioo_subset_Icc_self hπ') ha₁' hb₁' ha₂' hb₂'] at hmeas
    have hm_ae (p q1 r1 q2 r2 : ℝ) :
        AEMeasurable (fun x ↦ ENNReal.ofReal (twoBetaMixture p q1 r1 q2 r2 x)) volume := by
      simp only [twoBetaMixture_apply]
      exact ((measurable_betaPDFReal q1 r1).const_mul p |>.add
        ((measurable_betaPDFReal q2 r2).const_mul (1 - p))).ennreal_ofReal.aemeasurable
    have hae : twoBetaMixture π a₁ b₁ a₂ b₂ =ᵐ[volume] twoBetaMixture π' a₁' b₁' a₂' b₂' := by
      filter_upwards [(withDensity_eq_iff_of_sigmaFinite (hm_ae π a₁ b₁ a₂ b₂)
        (hm_ae π' a₁' b₁' a₂' b₂')).mp hmeas] with x hx
      simp_rw [twoBetaMixture_def] at hx ⊢
      exact (ENNReal.ofReal_eq_ofReal_iff
        (betaMixturePDF_nonneg hπ.1.le ha₁ hb₁ (sub_nonneg.mpr hπ.2.le) ha₂ hb₂ x)
        (betaMixturePDF_nonneg hπ'.1.le ha₁' hb₁' (sub_nonneg.mpr hπ'.2.le) ha₂' hb₂' x)).mp hx
    have hcont (p q1 r1 q2 r2 : ℝ) : ContinuousOn (twoBetaMixture p q1 r1 q2 r2) (Ioo 0 1) := by
      have hcp (a b : ℝ) : ContinuousOn (betaPDFReal a b) (Ioo 0 1) :=
        ContinuousOn.congr (f := fun x : ℝ ↦
          (1 / ProbabilityTheory.beta a b) * x ^ (a - 1) * (1 - x) ^ (b - 1))
          ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun _ (hx : _ ∈ Ioo 0 1) ↦ Or.inl hx.1.ne')).mul (ContinuousOn.rpow_const
            (continuousOn_const.sub continuousOn_id) fun _ (hx : _ ∈ Ioo 0 1) ↦
              Or.inl (sub_ne_zero.mpr hx.2.ne')))
          fun x (hx : x ∈ Ioo 0 1) ↦ by
            rw [betaPDFReal, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1, hx.2⟩).elim]
      exact (((hcp q1 r1).const_mul p).add ((hcp q2 r2).const_mul (1 - p))).congr
        fun x _ ↦ twoBetaMixture_apply p q1 r1 q2 r2 x
    have heq_Ioo := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isOpen_Ioo
      (hcont π a₁ b₁ a₂ b₂) (hcont π' a₁' b₁' a₂' b₂')
    exact isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hnot_int
      ha₁' hb₁' ha₂' hb₂' hπ' fun x hx ↦ heq_Ioo hx
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩)
    exacts [rfl, (twoBetaMixtureMeasure_swap _ _ _ _ _).symm]

/-- A two-component Beta mixture with $(a_1, b_1) - (a_2, b_2) \notin \mathbb{Z}^2$ cannot
collapse to a single Beta distribution on $(0, 1)$. -/
theorem not_exists_single_betaPDFReal_eq_twoBetaMixture {π a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hπ : π ∈ Ioo (0 : ℝ) 1)
    (hnot_int : ¬ ((∃ m : ℤ, a₁ - a₂ = (m : ℝ)) ∧ (∃ n : ℤ, b₁ - b₂ = (n : ℝ))))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ¬ (∀ x ∈ Ioo (0 : ℝ) 1, betaPDFReal a b x = twoBetaMixture π a₁ b₁ a₂ b₂ x) := by
  intro heq
  have hmix : ∀ x ∈ Ioo (0 : ℝ) 1,
      twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture (1 / 2) a b a b x := fun x hx ↦ by
    rw [← heq x hx, twoBetaMixture_apply]; ring
  rcases isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hnot_int
      ha hb ha hb ⟨by norm_num, by norm_num⟩ hmix with
    ⟨_, rfl, rfl, ha2, hb2⟩ | ⟨_, rfl, rfl, ha1, hb1⟩
  · exact hnot_int ⟨⟨0, by simp [ha2]⟩, ⟨0, by simp [hb2]⟩⟩
  · exact hnot_int ⟨⟨0, by simp [ha1]⟩, ⟨0, by simp [hb1]⟩⟩

/-- **Non-identifiability counterexample**: $\frac{1}{2} f(x; 2, 2) + \frac{1}{2} f(x; 2, 3)
= \frac{1}{4} f(x; 3, 2) + \frac{3}{4} f(x; 2, 3)$. -/
theorem twoBetaMixture_nonidentifiable_counterexample (x : ℝ) :
    twoBetaMixture (1 / 2) 2 2 2 3 x = twoBetaMixture (1 / 4) 3 2 2 3 x := by
  simp only [twoBetaMixture_apply]
  by_cases hx : 0 < x ∧ x < 1
  · have h22 : ProbabilityTheory.beta 2 2 = 1 / 6 := by
      rw [ProbabilityTheory.beta, show (2 : ℝ) + 2 = (3 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial 3, Real.Gamma_two]; norm_num [Nat.factorial]
    have h23 : ProbabilityTheory.beta 2 3 = 1 / 12 := by
      rw [ProbabilityTheory.beta, show (2 : ℝ) + 3 = (4 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial 4, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial 2, Real.Gamma_two]; norm_num [Nat.factorial]
    simp only [betaPDFReal, ite_eq_left_iff.mpr fun h ↦ (h hx).elim, h22, h23,
      ProbabilityTheory.beta_comm 3 2, show (2 : ℝ) - 1 = 1 by norm_num,
      show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_one, Real.rpow_natCast]; ring
  · simp [betaPDFReal, hx]

/-- Sharpness of Theorem 1: $\frac{1}{2} f(x; 2, 2) + \frac{1}{2} f(x; 2, 3)$ is not
identifiable. -/
theorem not_isIdentifiableTwoBetaMixture_two_two_two_three :
    ¬ IsIdentifiableTwoBetaMixture (1 / 2) 2 2 2 3 := by
  intro h
  rcases h (π' := 1 / 4) (a₁' := 3) (b₁' := 2) (a₂' := 2) (b₂' := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
      (fun x _ ↦ twoBetaMixture_nonidentifiable_counterexample x) with
    ⟨hπ, _⟩ | ⟨hπ, _⟩ <;> norm_num at hπ

end Theorem1

/-! ### Section IV: Theorem 2 (Identifiability with Probability 1) -/

section Theorem2

/-- The integer-translate lattice $\{(a_1 + m, b_1 + n)\}_{m, n \in \mathbb{Z}}$. -/
def integerShiftSet (a₁ b₁ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ m n : ℤ, p = (a₁ + (m : ℝ), b₁ + (n : ℝ))}
theorem integerShiftSet_def (a₁ b₁ : ℝ) :
    integerShiftSet a₁ b₁ = {p : ℝ × ℝ | ∃ m n : ℤ, p = (a₁ + (m : ℝ), b₁ + (n : ℝ))} := by rfl
theorem mem_integerShiftSet_iff {a₁ b₁ : ℝ} {p : ℝ × ℝ} : p ∈ integerShiftSet a₁ b₁ ↔
    (∃ m : ℤ, a₁ - p.1 = (m : ℝ)) ∧ (∃ n : ℤ, b₁ - p.2 = (n : ℝ)) := by
  simp only [integerShiftSet_def, mem_ofPred, Prod.ext_iff]
  exact ⟨fun ⟨m, n, h1, h2⟩ ↦ ⟨⟨-m, by push_cast; linarith⟩, ⟨-n, by push_cast; linarith⟩⟩,
    fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨-m, -n, by push_cast; linarith, by push_cast; linarith⟩⟩
theorem countable_integerShiftSet (a₁ b₁ : ℝ) : (integerShiftSet a₁ b₁).Countable := by
  have himg : integerShiftSet a₁ b₁ =
      Set.range (fun mn : ℤ × ℤ ↦ (a₁ + (mn.1 : ℝ), b₁ + (mn.2 : ℝ))) := by
    ext p; simp [integerShiftSet_def, eq_comm]
  rw [himg]; exact Set.countable_range _
theorem measurableSet_integerShiftSet (a₁ b₁ : ℝ) : MeasurableSet (integerShiftSet a₁ b₁) :=
  (countable_integerShiftSet a₁ b₁).measurableSet
@[simp, grind =]
theorem volume_integerShiftSet (a₁ b₁ : ℝ) : volume (integerShiftSet a₁ b₁) = 0 := by
  rw [← biUnion_of_singleton (integerShiftSet a₁ b₁),
    (measure_biUnion_null_iff (countable_integerShiftSet a₁ b₁)).mpr]
  intro p _; rw [Measure.volume_eq_prod, ← Prod.eta p, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Joint integer-difference exception set
$\{((a_1, b_1), (a_2, b_2)) \mid (a_1, b_1) - (a_2, b_2) \in \mathbb{Z}^2\}$. -/
def jointIntegerShiftSet : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {pq : (ℝ × ℝ) × (ℝ × ℝ) | pq.2 ∈ integerShiftSet pq.1.1 pq.1.2}
theorem jointIntegerShiftSet_def : jointIntegerShiftSet =
    {pq : (ℝ × ℝ) × (ℝ × ℝ) | pq.2 ∈ integerShiftSet pq.1.1 pq.1.2} := by rfl
theorem mem_jointIntegerShiftSet_iff {pq : (ℝ × ℝ) × (ℝ × ℝ)} : pq ∈ jointIntegerShiftSet ↔
    (∃ m : ℤ, pq.1.1 - pq.2.1 = (m : ℝ)) ∧ (∃ n : ℤ, pq.1.2 - pq.2.2 = (n : ℝ)) :=
  mem_integerShiftSet_iff
theorem measurableSet_jointIntegerShiftSet : MeasurableSet jointIntegerShiftSet := by
  have heq : jointIntegerShiftSet =
      (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ (pq.1.1 - pq.2.1, pq.1.2 - pq.2.2)) ⁻¹'
        (Set.range (fun mn : ℤ × ℤ ↦ ((mn.1 : ℝ), (mn.2 : ℝ)))) := by
    ext pq; simp only [mem_jointIntegerShiftSet_iff, mem_preimage, mem_range, Prod.ext_iff,
      Prod.exists]
    exact ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨m, n, hm.symm, hn.symm⟩,
      fun ⟨m, n, hm, hn⟩ ↦ ⟨⟨m, hm.symm⟩, ⟨n, hn.symm⟩⟩⟩
  rw [heq]; exact (Set.countable_range _).measurableSet.preimage
    ((measurable_fst.fst.sub measurable_snd.fst).prodMk
      (measurable_fst.snd.sub measurable_snd.snd))
@[simp, grind =]
theorem volume_jointIntegerShiftSet : volume jointIntegerShiftSet = 0 := by
  rw [Measure.volume_eq_prod]
  exact Measure.measure_prod_null_of_ae_null measurableSet_jointIntegerShiftSet
    (Filter.Eventually.of_forall fun p ↦ volume_integerShiftSet p.1 p.2)

private lemma prob_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (h : ∀ᵐ x ∂μ, x ∈ s) : μ s = 1 := by
  have h1 := measure_union_le (μ := μ) s sᶜ
  rw [union_compl_self, measure_univ, (mem_ae_iff.mp h : μ sᶜ = 0), add_zero] at h1
  exact le_antisymm prob_le_one h1

/-- **Theorem 2, Lebesgue a.e. form**. -/
theorem ae_isIdentifiableTwoBetaMixture {π a₁ b₁ : ℝ}
    (hπ : π ∈ Ioo (0 : ℝ) 1) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 → 0 < p.2 →
      IsIdentifiableTwoBetaMixture π a₁ b₁ p.1 p.2 := by
  filter_upwards [compl_mem_ae_iff.mpr (volume_integerShiftSet a₁ b₁)] with p hp ha₂ hb₂
  rw [mem_compl_iff, mem_integerShiftSet_iff] at hp
  exact isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hp

/-- **Theorem 2, probability-1 form for atomless measures**. -/
theorem prob_isIdentifiableTwoBetaMixture_eq_one {π a₁ b₁ : ℝ}
    (hπ : π ∈ Ioo (0 : ℝ) 1) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsupp : ∀ᵐ p ∂μ, 0 < p.1 ∧ 0 < p.2) :
    μ {p : ℝ × ℝ | IsIdentifiableTwoBetaMixture π a₁ b₁ p.1 p.2} = 1 := by
  refine prob_eq_one_of_ae_mem ?_
  filter_upwards [hsupp, compl_mem_ae_iff.mpr ((countable_integerShiftSet a₁ b₁).measure_zero μ)]
    with p ⟨ha₂, hb₂⟩ hp
  rw [mem_compl_iff, mem_integerShiftSet_iff] at hp
  exact isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hp

/-- **Theorem 2, probability-1 form for absolutely continuous measures**. -/
theorem prob_isIdentifiableTwoBetaMixture_eq_one_of_absolutelyContinuous {π a₁ b₁ : ℝ}
    (hπ : π ∈ Ioo (0 : ℝ) 1) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hsupp : ∀ᵐ p ∂μ, 0 < p.1 ∧ 0 < p.2) :
    μ {p : ℝ × ℝ | IsIdentifiableTwoBetaMixture π a₁ b₁ p.1 p.2} = 1 := by
  refine prob_eq_one_of_ae_mem ?_
  filter_upwards [hsupp, hμ (ae_isIdentifiableTwoBetaMixture hπ ha₁ hb₁)] with p ⟨ha₂, hb₂⟩ hp
  exact hp ha₂ hb₂

/-- **Theorem 2, uniform joint 4D Lebesgue a.e. form**. -/
theorem ae_isIdentifiableTwoBetaMixture_joint_forall :
    ∀ᵐ pq : (ℝ × ℝ) × (ℝ × ℝ) ∂volume,
      0 < pq.1.1 → 0 < pq.1.2 → 0 < pq.2.1 → 0 < pq.2.2 →
      ∀ π ∈ Ioo (0 : ℝ) 1, IsIdentifiableTwoBetaMixture π pq.1.1 pq.1.2 pq.2.1 pq.2.2 := by
  filter_upwards [compl_mem_ae_iff.mpr volume_jointIntegerShiftSet]
    with pq hpq ha₁ hb₁ ha₂ hb₂ π hπ
  rw [mem_compl_iff, mem_jointIntegerShiftSet_iff] at hpq
  exact isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hpq

/-- **Theorem 2, joint 4D Lebesgue a.e. form**. -/
theorem ae_isIdentifiableTwoBetaMixture_joint {π : ℝ} (hπ : π ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ pq : (ℝ × ℝ) × (ℝ × ℝ) ∂volume,
      0 < pq.1.1 → 0 < pq.1.2 → 0 < pq.2.1 → 0 < pq.2.2 →
      IsIdentifiableTwoBetaMixture π pq.1.1 pq.1.2 pq.2.1 pq.2.2 := by
  filter_upwards [ae_isIdentifiableTwoBetaMixture_joint_forall] with pq hpq ha₁ hb₁ ha₂ hb₂
  exact hpq ha₁ hb₁ ha₂ hb₂ π hπ

/-- **Theorem 2, joint 4D probability-1 form (absolutely continuous)**. -/
theorem prob_isIdentifiableTwoBetaMixture_joint_eq_one_of_absolutelyContinuous
    {π : ℝ} (hπ : π ∈ Ioo (0 : ℝ) 1)
    (μ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hsupp : ∀ᵐ pq ∂μ, 0 < pq.1.1 ∧ 0 < pq.1.2 ∧ 0 < pq.2.1 ∧ 0 < pq.2.2) :
    μ {pq : (ℝ × ℝ) × (ℝ × ℝ) |
      IsIdentifiableTwoBetaMixture π pq.1.1 pq.1.2 pq.2.1 pq.2.2} = 1 := by
  refine prob_eq_one_of_ae_mem ?_
  filter_upwards [hsupp, hμ (ae_isIdentifiableTwoBetaMixture_joint hπ)]
    with pq ⟨ha₁, hb₁, ha₂, hb₂⟩ hpq
  exact hpq ha₁ hb₁ ha₂ hb₂

/-- **Theorem 2, joint 4D probability-1 form (product measures)**. -/
theorem prob_isIdentifiableTwoBetaMixture_joint_eq_one_of_prod {π : ℝ} (hπ : π ∈ Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [NullSingletonClass μ₂]
    (hsupp₁ : ∀ᵐ p ∂μ₁, 0 < p.1 ∧ 0 < p.2) (hsupp₂ : ∀ᵐ q ∂μ₂, 0 < q.1 ∧ 0 < q.2) :
    (μ₁.prod μ₂) {pq : (ℝ × ℝ) × (ℝ × ℝ) |
      IsIdentifiableTwoBetaMixture π pq.1.1 pq.1.2 pq.2.1 pq.2.2} = 1 := by
  have hnull : (μ₁.prod μ₂) jointIntegerShiftSet = 0 :=
    Measure.measure_prod_null_of_ae_null measurableSet_jointIntegerShiftSet
      (Filter.Eventually.of_forall fun p ↦ (countable_integerShiftSet p.1 p.2).measure_zero μ₂)
  refine prob_eq_one_of_ae_mem ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae hsupp₁,
      (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae hsupp₂,
      compl_mem_ae_iff.mpr hnull] with pq ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩ hpq
  rw [mem_compl_iff, mem_jointIntegerShiftSet_iff] at hpq
  exact isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hpq

/-- **Theorem 2, joint 5D probability-1 form (absolutely continuous)**. -/
theorem prob_isIdentifiableTwoBetaMixture_joint5_eq_one_of_absolutelyContinuous
    (μ : Measure (ℝ × (ℝ × ℝ) × (ℝ × ℝ))) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hsupp : ∀ᵐ x ∂μ,
      x.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.2.1.1 ∧ 0 < x.2.1.2 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2) :
    μ {x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) |
      IsIdentifiableTwoBetaMixture x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2} = 1 := by
  have hnull : (volume : Measure (ℝ × (ℝ × ℝ) × (ℝ × ℝ)))
      (Prod.snd ⁻¹' jointIntegerShiftSet) = 0 := by
    rw [Measure.volume_eq_prod, show (Prod.snd ⁻¹' jointIntegerShiftSet :
        Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ))) = (univ : Set ℝ) ×ˢ jointIntegerShiftSet by ext x; simp,
      Measure.prod_prod, volume_jointIntegerShiftSet, mul_zero]
  refine prob_eq_one_of_ae_mem ?_
  filter_upwards [hsupp, compl_mem_ae_iff.mpr (hμ hnull)] with x ⟨hπ, ha₁, hb₁, ha₂, hb₂⟩ hx
  rw [mem_compl_iff, mem_preimage, mem_jointIntegerShiftSet_iff] at hx
  exact isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod ha₁ hb₁ ha₂ hb₂ hπ hx

/-- Intended-domain witness: `(1 / 2) Beta(1, 5) + (1 / 2) Beta(9 / 2, 1)` is identifiable. -/
theorem isIdentifiableTwoBetaMixture_witness :
    IsIdentifiableTwoBetaMixture (1 / 2) 1 5 (9 / 2) 1 := by
  refine isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ?_
  rintro ⟨⟨m, hm⟩, _⟩
  have h2 : 2 * m = -7 := by exact_mod_cast (by linarith : (2 : ℝ) * m = -7)
  omega

end Theorem2

end Papers.arxiv_2509_08926
