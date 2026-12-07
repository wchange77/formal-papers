module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Modulo-Hysteresis Fold Chain and Minimum Separation (`arXiv:2208.10234v1`)

This module formalizes the recursive modulo-hysteresis fold-triggering sets, `sInf` attainment,
threshold-crossing jump characterizations, recursive fold chain `moduloFoldChain`, and minimum
fold-separation bound (`lem:separation`, `eq:deltatau`) from Dorian Florescu and Ayush Bhandari,
*Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation*
(`arXiv:2208.10234v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Fold-triggering sets and `sInf` attainment**:
  `Papers.arxiv_2208_10234.firstFoldSet`, `Papers.arxiv_2208_10234.nextFoldSet`,
  `Papers.arxiv_2208_10234.sInf_firstFoldSet_mem`,
  `Papers.arxiv_2208_10234.abs_lt_of_not_mem_firstFoldSet`,
  `Papers.arxiv_2208_10234.abs_lt_of_mem_Ico_sInf_firstFoldSet`,
  `Papers.arxiv_2208_10234.apply_sInf_firstFoldSet_cases`,
  `Papers.arxiv_2208_10234.sInf_nextFoldSet_mem`,
  `Papers.arxiv_2208_10234.abs_shifted_lt_of_not_mem_nextFoldSet`,
  `Papers.arxiv_2208_10234.abs_shifted_lt_of_mem_Ico_sInf_nextFoldSet`,
  `Papers.arxiv_2208_10234.sub_sInf_nextFoldSet_cases`.
- **Recursive fold chain and minimum separation**:
  `Papers.arxiv_2208_10234.moduloFoldChain`,
  `Papers.arxiv_2208_10234.moduloFoldChain_sign_mem`,
  `Papers.arxiv_2208_10234.moduloFoldChain_separation`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section III-B (`subsect:hystmodulo`, `def:cont_modulo`, `lem:separation`, `eq:deltatau`):
  modulo-hysteresis folding recursion and Bernstein minimum fold separation `h^* / (Ω g_∞)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Modulo-Hysteresis Fold Sets and Minimum Attainment -/

/-- Set of candidate times after `τ₀` at which the initial modulo threshold condition
`idealModulo lam (g t + lam) = 0` is triggered. -/
def firstFoldSet (lam : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) : Set ℝ :=
  {t : ℝ | τ₀ < t ∧ idealModulo lam (g t + lam) = 0}

/-- Definitional unfolding of `firstFoldSet`. -/
theorem firstFoldSet_def (lam : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    firstFoldSet lam g τ₀ = {t : ℝ | τ₀ < t ∧ idealModulo lam (g t + lam) = 0} := by rfl

/-- Membership characterization for `firstFoldSet`. -/
@[simp, grind =]
theorem mem_firstFoldSet_iff {lam : ℝ} {g : ℝ → ℝ} {τ₀ t : ℝ} :
    t ∈ firstFoldSet lam g τ₀ ↔ τ₀ < t ∧ idealModulo lam (g t + lam) = 0 := by rfl

/-- Set of candidate times after `τ` at which the recursive modulo-hysteresis fold condition
`idealModulo lam (g t - g τ + h * s) = 0` is triggered. -/
def nextFoldSet (lam h : ℝ) (g : ℝ → ℝ) (τ s : ℝ) : Set ℝ :=
  {t : ℝ | τ < t ∧ idealModulo lam (g t - g τ + h * s) = 0}

/-- Definitional unfolding of `nextFoldSet`. -/
theorem nextFoldSet_def (lam h : ℝ) (g : ℝ → ℝ) (τ s : ℝ) :
    nextFoldSet lam h g τ s =
      {t : ℝ | τ < t ∧ idealModulo lam (g t - g τ + h * s) = 0} := by rfl

/-- Membership characterization for `nextFoldSet`. -/
@[simp, grind =]
theorem mem_nextFoldSet_iff {lam h : ℝ} {g : ℝ → ℝ} {τ s t : ℝ} :
    t ∈ nextFoldSet lam h g τ s ↔ τ < t ∧ idealModulo lam (g t - g τ + h * s) = 0 := by rfl

private lemma int_cases_zero_one {m : ℤ} {c : ℝ} (hc : 0 < c)
    (hlo : (-1 : ℝ) * c < (m : ℝ) * c) (hhi : (m : ℝ) * c < (2 : ℝ) * c) :
    m = 0 ∨ m = 1 := by
  have h1 : (-1 : ℤ) < m := by exact_mod_cast lt_of_mul_lt_mul_right hlo hc.le
  have h2 : m < (2 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hhi hc.le
  omega

private lemma isClosed_idealModulo_zero {lam : ℝ} (hlam : 0 < lam) :
    IsClosed {y : ℝ | idealModulo lam y = 0} := by
  have hpos : 0 < 2 * lam := by positivity
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, idealModulo_eq_zero_iff hlam, not_exists] at hy
  let k : ℤ := ⌊y / (2 * lam)⌋
  have hk_lt : (k : ℝ) < y / (2 * lam) :=
    lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hy k ((div_eq_iff hpos.ne').mp heq.symm)
  refine Filter.mem_of_superset
    (Ioo_mem_nhds ((lt_div_iff₀ hpos).mp hk_lt) ((div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)))
    fun z hz ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, idealModulo_eq_zero_iff hlam, not_exists]
  intro m hm
  have hmz1 : k < m := by
    exact_mod_cast lt_of_mul_lt_mul_right (hm ▸ hz.1 : (k : ℝ) * (2 * lam) < (m : ℝ) * (2 * lam))
      hpos.le
  have hmz2 : m < k + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by push_cast; exact hm ▸ hz.2 : (m : ℝ) * (2 * lam) < ((k + 1 : ℤ) : ℝ) * (2 * lam)) hpos.le
  omega

private lemma sInf_gt_and_mem_of_continuous {φ : ℝ → ℝ} {lam τ : ℝ}
    (hlam : 0 < lam) (hφ_cont : Continuous φ) (hφ_τ : idealModulo lam (φ τ) ≠ 0)
    (hne : {t : ℝ | τ < t ∧ idealModulo lam (φ t) = 0}.Nonempty) :
    sInf {t : ℝ | τ < t ∧ idealModulo lam (φ t) = 0} ∈
      {t : ℝ | τ < t ∧ idealModulo lam (φ t) = 0} ∧
    ∀ t ∈ {t : ℝ | τ < t ∧ idealModulo lam (φ t) = 0},
      sInf {t : ℝ | τ < t ∧ idealModulo lam (φ t) = 0} ≤ t := by
  let A : Set ℝ := {t : ℝ | τ < t ∧ idealModulo lam (φ t) = 0}
  let B : Set ℝ := {t : ℝ | τ ≤ t ∧ idealModulo lam (φ t) = 0}
  have hB_closed : IsClosed B :=
    isClosed_Ici.inter ((isClosed_idealModulo_zero hlam).preimage hφ_cont)
  have hA_bdd : BddBelow A := ⟨τ, fun _ ht ↦ ht.1.le⟩
  have hsub : A ⊆ B := fun _ ht ↦ ⟨ht.1.le, ht.2⟩
  have hmem_B : sInf A ∈ B :=
    hB_closed.closure_subset (closure_mono hsub (csInf_mem_closure hne hA_bdd))
  have hne_τ : sInf A ≠ τ := fun heq ↦ hφ_τ (by rw [← heq]; exact hmem_B.2)
  exact ⟨⟨lt_of_le_of_ne hmem_B.1 hne_τ.symm, hmem_B.2⟩, fun t ht ↦ csInf_le hA_bdd ht⟩

/-- When `0 < lam`, `g` is continuous, `|g τ₀| < lam`, and `firstFoldSet lam g τ₀` is nonempty,
its infimum `τ₁ = sInf (firstFoldSet lam g τ₀)` belongs to `firstFoldSet lam g τ₀` and is the
least element of `firstFoldSet lam g τ₀`. -/
theorem sInf_firstFoldSet_mem {lam : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hlam : 0 < lam) (hg : Continuous g) (hτ₀ : |g τ₀| < lam)
    (hne : (firstFoldSet lam g τ₀).Nonempty) :
    sInf (firstFoldSet lam g τ₀) ∈ firstFoldSet lam g τ₀ ∧
      ∀ t ∈ firstFoldSet lam g τ₀, sInf (firstFoldSet lam g τ₀) ≤ t := by
  have h0 : idealModulo lam (g τ₀ + lam) ≠ 0 := by
    rw [ne_eq, idealModulo_eq_zero_iff hlam]
    rintro ⟨m, hm⟩
    have hlt := abs_lt.mp hτ₀
    have h1 : (0 : ℤ) < m := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (by linarith : (0 : ℝ) * (2 * lam) < (m : ℝ) * (2 * lam)) (by positivity)
    have h2 : m < (1 : ℤ) := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (by linarith : (m : ℝ) * (2 * lam) < (1 : ℝ) * (2 * lam)) (by positivity)
    omega
  exact sInf_gt_and_mem_of_continuous hlam (hg.add continuous_const) h0 hne

/-- If `|g τ₀| < lam` and no element of `(τ₀, t]` lies in `firstFoldSet lam g τ₀`, then
`|g t| < lam`. -/
theorem abs_lt_of_not_mem_firstFoldSet {lam : ℝ} {g : ℝ → ℝ} {τ₀ t : ℝ}
    (hlam : 0 < lam) (hg : Continuous g) (hτ₀ : |g τ₀| < lam) (ht0 : τ₀ ≤ t)
    (hno : ∀ u ∈ Set.Ioc τ₀ t, u ∉ firstFoldSet lam g τ₀) :
    |g t| < lam := by
  rcases eq_or_lt_of_le ht0 with rfl | hgt
  · exact hτ₀
  · by_contra hge
    push Not at hge
    rcases le_or_gt lam (g t) with hup | hlow
    · obtain ⟨u, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc hgt.le hg.continuousOn ⟨(abs_lt.mp hτ₀).2.le, hup⟩
      have hu_gt : τ₀ < u := lt_of_le_of_ne hu_mem.1 fun heq ↦ by
        subst heq; linarith [(abs_lt.mp hτ₀).2]
      exact hno u ⟨hu_gt, hu_mem.2⟩
        ⟨hu_gt, (idealModulo_eq_zero_iff hlam _).mpr ⟨1, by rw [hu_eq]; ring⟩⟩
    · have hneg : g t ≤ -lam := by
        rcases abs_cases (g t) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      obtain ⟨u, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc' hgt.le hg.continuousOn ⟨hneg, (abs_lt.mp hτ₀).1.le⟩
      have hu_gt : τ₀ < u := lt_of_le_of_ne hu_mem.1 fun heq ↦ by
        subst heq; linarith [(abs_lt.mp hτ₀).1]
      exact hno u ⟨hu_gt, hu_mem.2⟩
        ⟨hu_gt, (idealModulo_eq_zero_iff hlam _).mpr ⟨0, by rw [hu_eq]; ring⟩⟩

/-- Before the first fold time `τ₁ = sInf (firstFoldSet lam g τ₀)`, the signal stays strictly
inside `(-lam, lam)` on `Set.Ico τ₀ τ₁`. -/
theorem abs_lt_of_mem_Ico_sInf_firstFoldSet {lam : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hlam : 0 < lam) (hg : Continuous g) (hτ₀ : |g τ₀| < lam)
    (hne : (firstFoldSet lam g τ₀).Nonempty)
    {t : ℝ} (ht : t ∈ Set.Ico τ₀ (sInf (firstFoldSet lam g τ₀))) :
    |g t| < lam :=
  abs_lt_of_not_mem_firstFoldSet hlam hg hτ₀ ht.1 fun u hu hmem ↦
    not_lt.mpr ((sInf_firstFoldSet_mem hlam hg hτ₀ hne).2 u hmem) (hu.2.trans_lt ht.2)

/-- At the first fold time `τ₁ = sInf (firstFoldSet lam g τ₀)`, `g τ₁` equals either `lam` or
`-lam`, its jump sign `s₁ = realSign (g τ₁ - g τ₀)` lies in `{1, -1}`, and `g τ₁ = s₁ * lam`. -/
theorem apply_sInf_firstFoldSet_cases {lam : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hlam : 0 < lam) (hg : Continuous g) (hτ₀ : |g τ₀| < lam)
    (hne : (firstFoldSet lam g τ₀).Nonempty) :
    let τ₁ := sInf (firstFoldSet lam g τ₀)
    let s₁ := realSign (g τ₁ - g τ₀)
    (g τ₁ = lam ∨ g τ₁ = -lam) ∧ s₁ ∈ ({1, -1} : Set ℝ) ∧ g τ₁ = s₁ * lam := by
  intro τ₁ s₁
  have hmem := (sInf_firstFoldSet_mem hlam hg hτ₀ hne).1
  have hle_lam : |g τ₁| ≤ lam := by
    have hcl : τ₁ ∈ closure (Set.Ico τ₀ τ₁) := (closure_Ico hmem.1.ne).symm ▸ ⟨hmem.1.le, le_rfl⟩
    exact (isClosed_le (continuous_abs.comp hg) continuous_const).closure_subset (closure_mono
      (fun u hu ↦ (abs_lt_of_mem_Ico_sInf_firstFoldSet hlam hg hτ₀ hne hu).le) hcl)
  obtain ⟨m, hm⟩ := (idealModulo_eq_zero_iff hlam _).mp hmem.2
  have hbd := abs_le.mp hle_lam
  have hτ₀_bd := abs_lt.mp hτ₀
  rcases int_cases_zero_one (by positivity : 0 < 2 * lam) (by linarith) (by linarith) with
    rfl | rfl
  · have hg1 : g τ₁ = -lam := by simp at hm; linarith
    have hs1 : s₁ = -1 := realSign_of_neg (by linarith)
    exact ⟨Or.inr hg1, by simp [hs1], by rw [hg1, hs1]; ring⟩
  · have hg1 : g τ₁ = lam := by push_cast at hm; linarith
    have hs1 : s₁ = 1 := realSign_of_pos (by linarith)
    exact ⟨Or.inl hg1, by simp [hs1], by rw [hg1, hs1]; ring⟩

/-- When `0 < lam`, `0 < h < lam`, `g` is continuous, `s ∈ {1, -1}`, and `nextFoldSet lam h g τ s`
is nonempty, its infimum `τ' = sInf (nextFoldSet lam h g τ s)` belongs to `nextFoldSet lam h g τ s`
and is its least element. -/
theorem sInf_nextFoldSet_mem {lam h : ℝ} {g : ℝ → ℝ} {τ s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hg : Continuous g)
    (hs : s ∈ ({1, -1} : Set ℝ)) (hne : (nextFoldSet lam h g τ s).Nonempty) :
    sInf (nextFoldSet lam h g τ s) ∈ nextFoldSet lam h g τ s ∧
      ∀ t ∈ nextFoldSet lam h g τ s, sInf (nextFoldSet lam h g τ s) ≤ t := by
  have h0 : idealModulo lam (g τ - g τ + h * s) ≠ 0 := by
    rw [sub_self, zero_add, ne_eq, idealModulo_eq_zero_iff hlam]
    rintro ⟨m, hm⟩
    rcases hs with rfl | rfl
    · have h1 : (0 : ℤ) < m := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (0 : ℝ) * (2 * lam) < (m : ℝ) * (2 * lam)) (by positivity)
      have h2 : m < (1 : ℤ) := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (m : ℝ) * (2 * lam) < (1 : ℝ) * (2 * lam)) (by positivity)
      omega
    · have h1 : (-1 : ℤ) < m := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (-1 : ℝ) * (2 * lam) < (m : ℝ) * (2 * lam)) (by positivity)
      have h2 : m < (0 : ℤ) := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (m : ℝ) * (2 * lam) < (0 : ℝ) * (2 * lam)) (by positivity)
      omega
  exact sInf_gt_and_mem_of_continuous hlam ((hg.sub continuous_const).add continuous_const) h0 hne

/-- If `s ∈ {1, -1}`, `0 < h < lam`, `τ ≤ t`, and no element of `(τ, t]` lies in
`nextFoldSet lam h g τ s`, then `|g t - g τ + h * s - s * lam| < lam`. -/
theorem abs_shifted_lt_of_not_mem_nextFoldSet {lam h : ℝ} {g : ℝ → ℝ} {τ s t : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hg : Continuous g)
    (hs : s ∈ ({1, -1} : Set ℝ)) (ht0 : τ ≤ t)
    (hno : ∀ u ∈ Set.Ioc τ t, u ∉ nextFoldSet lam h g τ s) :
    |g t - g τ + h * s - s * lam| < lam := by
  let ψ : ℝ → ℝ := fun u ↦ g u - g τ + h * s - s * lam
  have hψ_cont : Continuous ψ :=
    ((hg.sub continuous_const).add continuous_const).sub continuous_const
  have hψ_τ : |ψ τ| < lam := by
    dsimp only [ψ]
    rcases hs with rfl | rfl <;>
      [rw [sub_self, zero_add, mul_one, one_mul, abs_lt];
       rw [sub_self, zero_add, mul_neg_one, neg_one_mul, abs_lt]] <;>
      constructor <;> linarith
  rcases eq_or_lt_of_le ht0 with rfl | hgt
  · exact hψ_τ
  · by_contra hge
    push Not at hge
    rcases le_or_gt lam (ψ t) with hup | hlow
    · obtain ⟨u, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc hgt.le hψ_cont.continuousOn ⟨(abs_lt.mp hψ_τ).2.le, hup⟩
      have hu_gt : τ < u := lt_of_le_of_ne hu_mem.1 fun heq ↦ by
        subst heq; linarith [(abs_lt.mp hψ_τ).2]
      refine hno u ⟨hu_gt, hu_mem.2⟩ ⟨hu_gt, (idealModulo_eq_zero_iff hlam _).mpr ?_⟩
      rcases hs with rfl | rfl
      · exact ⟨1, by dsimp only [ψ] at hu_eq; push_cast; linarith⟩
      · exact ⟨0, by dsimp only [ψ] at hu_eq; push_cast; linarith⟩
    · have hneg : ψ t ≤ -lam := by
        rcases abs_cases (ψ t) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      obtain ⟨u, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc' hgt.le hψ_cont.continuousOn ⟨hneg, (abs_lt.mp hψ_τ).1.le⟩
      have hu_gt : τ < u := lt_of_le_of_ne hu_mem.1 fun heq ↦ by
        subst heq; linarith [(abs_lt.mp hψ_τ).1]
      refine hno u ⟨hu_gt, hu_mem.2⟩ ⟨hu_gt, (idealModulo_eq_zero_iff hlam _).mpr ?_⟩
      rcases hs with rfl | rfl
      · exact ⟨0, by dsimp only [ψ] at hu_eq; push_cast; linarith⟩
      · exact ⟨-1, by dsimp only [ψ] at hu_eq; push_cast; linarith⟩

/-- Between `τ` and `τ' = sInf (nextFoldSet lam h g τ s)`, the shifted excursion
`g t - g τ + h * s - s * lam` stays strictly inside `(-lam, lam)`. -/
theorem abs_shifted_lt_of_mem_Ico_sInf_nextFoldSet {lam h : ℝ} {g : ℝ → ℝ} {τ s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hg : Continuous g)
    (hs : s ∈ ({1, -1} : Set ℝ)) (hne : (nextFoldSet lam h g τ s).Nonempty)
    {t : ℝ} (ht : t ∈ Set.Ico τ (sInf (nextFoldSet lam h g τ s))) :
    |g t - g τ + h * s - s * lam| < lam :=
  abs_shifted_lt_of_not_mem_nextFoldSet hlam hh hh_lt hg hs ht.1 fun u hu hmem ↦
    not_lt.mpr ((sInf_nextFoldSet_mem hlam hh hh_lt hg hs hne).2 u hmem) (hu.2.trans_lt ht.2)

/-- At `τ' = sInf (nextFoldSet lam h g τ s)`, either `g τ' - g τ = -s * h` (sign flip
`realSign (g τ' - g τ) = -s`) or `g τ' - g τ = s * (2 * lam - h)` (same sign
`realSign (g τ' - g τ) = s`); in both cases `realSign (g τ' - g τ) ∈ {1, -1}` and
`hStar lam h ≤ |g τ' - g τ|`. -/
theorem sub_sInf_nextFoldSet_cases {lam h : ℝ} {g : ℝ → ℝ} {τ s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hg : Continuous g)
    (hs : s ∈ ({1, -1} : Set ℝ)) (hne : (nextFoldSet lam h g τ s).Nonempty) :
    let τ' := sInf (nextFoldSet lam h g τ s)
    ((g τ' - g τ = -s * h ∧ realSign (g τ' - g τ) = -s) ∨
      (g τ' - g τ = s * (2 * lam - h) ∧ realSign (g τ' - g τ) = s)) ∧
      realSign (g τ' - g τ) ∈ ({1, -1} : Set ℝ) ∧
      hStar lam h ≤ |g τ' - g τ| := by
  intro τ'
  have hmem := (sInf_nextFoldSet_mem hlam hh hh_lt hg hs hne).1
  have hle_lam : |g τ' - g τ + h * s - s * lam| ≤ lam := by
    have hcl : τ' ∈ closure (Set.Ico τ τ') := (closure_Ico hmem.1.ne).symm ▸ ⟨hmem.1.le, le_rfl⟩
    have hclosed : IsClosed {u : ℝ | |g u - g τ + h * s - s * lam| ≤ lam} :=
      isClosed_le (continuous_abs.comp
        (((hg.sub continuous_const).add continuous_const).sub continuous_const)) continuous_const
    exact hclosed.closure_subset (closure_mono
      (fun u hu ↦ (abs_shifted_lt_of_mem_Ico_sInf_nextFoldSet hlam hh hh_lt hg hs hne hu).le) hcl)
  obtain ⟨m, hm⟩ := (idealModulo_eq_zero_iff hlam _).mp hmem.2
  have hbd := abs_le.mp hle_lam
  have hmain :
      (g τ' - g τ = -s * h ∧ realSign (g τ' - g τ) = -s) ∨
        (g τ' - g τ = s * (2 * lam - h) ∧ realSign (g τ' - g τ) = s) := by
    rcases hs with rfl | rfl
    · rcases int_cases_zero_one (by positivity : 0 < 2 * lam) (by linarith) (by linarith) with
        rfl | rfl
      · left
        have hdiff : g τ' - g τ = -(1 : ℝ) * h := by simp at hm; linarith
        exact ⟨hdiff, by rw [hdiff, realSign_of_neg (by linarith)]⟩
      · right
        have hdiff : g τ' - g τ = (1 : ℝ) * (2 * lam - h) := by push_cast at hm; linarith
        exact ⟨hdiff, by rw [hdiff, realSign_of_pos (by linarith)]⟩
    · have hmz1 : (-2 : ℤ) < m := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (-2 : ℝ) * (2 * lam) < (m : ℝ) * (2 * lam)) (by positivity)
      have hmz2 : m < (1 : ℤ) := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (m : ℝ) * (2 * lam) < (1 : ℝ) * (2 * lam)) (by positivity)
      rcases (by omega : m = 0 ∨ m = -1) with rfl | rfl
      · left
        have hdiff : g τ' - g τ = -(-1 : ℝ) * h := by simp at hm; linarith
        exact ⟨hdiff, by rw [hdiff, neg_neg, one_mul, realSign_of_pos hh]⟩
      · right
        have hdiff : g τ' - g τ = (-1 : ℝ) * (2 * lam - h) := by push_cast at hm; linarith
        exact ⟨hdiff, by rw [hdiff, realSign_of_neg (by linarith)]⟩
  refine ⟨hmain, ?_, ?_⟩
  · rcases hmain with ⟨_, hs'⟩ | ⟨_, hs'⟩
    · rw [hs']; rcases hs with rfl | rfl <;> simp
    · rw [hs']; exact hs
  · have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [hStar_eq_min_sub]
    rcases hmain with ⟨hdiff, _⟩ | ⟨hdiff, _⟩
    · rw [hdiff, abs_mul, abs_neg, habs_s, one_mul, abs_of_pos hh]; exact min_le_left _ _
    · rw [hdiff, abs_mul, habs_s, one_mul, abs_of_pos (by linarith)]; exact min_le_right _ _

/-! ### Section 2: Recursive Fold Chain and Minimum Separation (Lemma 1) -/

/-- Recursive sequence of `(τ_r, s_r)` fold-time and sign pairs produced by the modulo-hysteresis
encoder starting after `τ₀` (`0`-indexed: index `0` is `(τ₁, s₁)`). -/
def moduloFoldChain (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) : ℕ → Option (ℝ × ℝ)
  | 0 => by
    classical
    exact if (firstFoldSet lam g τ₀).Nonempty then
      let τ₁ := sInf (firstFoldSet lam g τ₀)
      some (τ₁, realSign (g τ₁ - g τ₀))
    else none
  | r + 1 =>
    match moduloFoldChain lam h g τ₀ r with
    | none => none
    | some (τ, s) => by
      classical
      exact if (nextFoldSet lam h g τ s).Nonempty then
        let τ' := sInf (nextFoldSet lam h g τ s)
        some (τ', realSign (g τ' - g τ))
      else none

/-- Definitional unfolding of `moduloFoldChain`. -/
theorem moduloFoldChain_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) (r : ℕ) :
    moduloFoldChain lam h g τ₀ r =
      match r with
      | 0 => by
        classical
        exact if (firstFoldSet lam g τ₀).Nonempty then
          let τ₁ := sInf (firstFoldSet lam g τ₀)
          some (τ₁, realSign (g τ₁ - g τ₀))
        else none
      | m + 1 =>
        match moduloFoldChain lam h g τ₀ m with
        | none => none
        | some (τ, s) => by
          classical
          exact if (nextFoldSet lam h g τ s).Nonempty then
            let τ' := sInf (nextFoldSet lam h g τ s)
            some (τ', realSign (g τ' - g τ))
          else none := by
  cases r <;> rfl

/-- Base step of `moduloFoldChain` at index `0`. -/
@[simp, grind =]
theorem moduloFoldChain_zero (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldChain lam h g τ₀ 0 =
      by
        classical
        exact if (firstFoldSet lam g τ₀).Nonempty then
          let τ₁ := sInf (firstFoldSet lam g τ₀)
          some (τ₁, realSign (g τ₁ - g τ₀))
        else none := by rfl

/-- Recursive step of `moduloFoldChain` at index `r + 1`. -/
@[simp, grind =]
theorem moduloFoldChain_succ (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) (r : ℕ) :
    moduloFoldChain lam h g τ₀ (r + 1) =
      match moduloFoldChain lam h g τ₀ r with
      | none => none
      | some (τ, s) =>
        by
          classical
          exact if (nextFoldSet lam h g τ s).Nonempty then
            let τ' := sInf (nextFoldSet lam h g τ s)
            some (τ', realSign (g τ' - g τ))
          else none := by rfl

/-- Every realized entry `(τ, s)` of `moduloFoldChain lam h g τ₀` satisfies `τ₀ < τ` and
`s ∈ {1, -1}`. -/
theorem moduloFoldChain_sign_mem {lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hg : Continuous g) (hτ₀ : |g τ₀| < lam) :
    ∀ {r : ℕ} {τ s : ℝ}, moduloFoldChain lam h g τ₀ r = some (τ, s) →
      τ₀ < τ ∧ s ∈ ({1, -1} : Set ℝ)
  | 0, _, _, heq => by
    classical
    rw [moduloFoldChain_zero] at heq
    split_ifs at heq with hne
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨(sInf_firstFoldSet_mem hlam hg hτ₀ hne).1.1,
      (apply_sInf_firstFoldSet_cases hlam hg hτ₀ hne).2.1⟩
  | r + 1, _, _, heq => by
    classical
    rw [moduloFoldChain_succ] at heq
    rcases hr : moduloFoldChain lam h g τ₀ r with _ | ⟨τ, s⟩
    · rw [hr] at heq; simp at heq
    · rw [hr] at heq; dsimp only at heq
      split_ifs at heq with hne
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨hτ_gt, hs_mem⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg hτ₀ hr
      exact ⟨hτ_gt.trans (sInf_nextFoldSet_mem hlam hh hh_lt hg hs_mem hne).1.1,
        (sub_sInf_nextFoldSet_cases hlam hh hh_lt hg hs_mem hne).2.1⟩

/-- **Minimum Separation between Folds** (`lem:separation`, `eq:deltatau`): for any continuous
`Ω`-band-limited signal `g` with `0 < Ω`, `0 < lam`, `0 ≤ h < lam`, and `|g τ₀| < lam`, any two
consecutive fold entries `(τ_r, s_r)` and `(τ_{r+1}, s_{r+1})` in `moduloFoldChain` satisfy
`hStar lam h / (Ω * supNorm g) ≤ τ_{r+1} - τ_r`. -/
theorem moduloFoldChain_separation {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    {r : ℕ} {τ_r s_r τ_next s_next : ℝ}
    (hr : moduloFoldChain lam h g τ₀ r = some (τ_r, s_r))
    (hnext : moduloFoldChain lam h g τ₀ (r + 1) = some (τ_next, s_next)) :
    hStar lam h / (Ω * supNorm g) ≤ τ_next - τ_r := by
  classical
  rw [moduloFoldChain_succ, hr] at hnext
  dsimp only at hnext
  split_ifs at hnext with hne
  simp only [Option.some.injEq, Prod.mk.injEq] at hnext
  rcases hnext with ⟨rfl, rfl⟩
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [hStar_eq_left hlam.le, zero_div]
    linarith [le_csInf hne fun _ ht ↦ ht.1.le]
  · obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh_pos hh_lt hg_cont hτ₀ hr
    have hgt := (sInf_nextFoldSet_mem hlam hh_pos hh_lt hg_cont hs_r hne).1.1
    have hjump := (sub_sInf_nextFoldSet_cases hlam hh_pos hh_lt hg_cont hs_r hne).2.2
    have hhstar_pos : 0 < hStar lam h := hStar_pos hh_pos hh_lt
    have hdiff_ne : g (sInf (nextFoldSet lam h g τ_r s_r)) ≠ g τ_r := fun heq ↦ by
      rw [heq, sub_self, abs_zero] at hjump; linarith
    have hg_ne_zero : ∃ t : ℝ, g t ≠ 0 := by
      by_contra hall; push Not at hall; exact hdiff_ne (by rw [hall, hall])
    have hsup_pos : 0 < supNorm g := supNorm_pos_of_ne_zero hg_cont hg hg_ne_zero
    have hdiff_g : Differentiable ℝ g :=
      (hg.contDiff_of_continuous hg_cont 1).differentiable one_ne_zero
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hgt hg_cont.continuousOn hdiff_g.differentiableOn
    have hbern := abs_deriv_le_mul_supNorm hΩ.le hg_cont hg c
    have hpos_sub : 0 < sInf (nextFoldSet lam h g τ_r s_r) - τ_r := sub_pos.mpr hgt
    have hsl : |g (sInf (nextFoldSet lam h g τ_r s_r)) - g τ_r| ≤
        Ω * supNorm g * (sInf (nextFoldSet lam h g τ_r s_r) - τ_r) := by
      have heq_abs : |g (sInf (nextFoldSet lam h g τ_r s_r)) - g τ_r| =
          |deriv g c| * (sInf (nextFoldSet lam h g τ_r s_r) - τ_r) := by
        rw [hc, abs_div, abs_of_pos hpos_sub, div_mul_cancel₀ _ hpos_sub.ne']
      rw [heq_abs]; exact mul_le_mul_of_nonneg_right hbern hpos_sub.le
    exact (div_le_iff₀ (mul_pos hΩ hsup_pos)).mpr (by linarith [hjump.trans hsl])

end Papers.arxiv_2208_10234
