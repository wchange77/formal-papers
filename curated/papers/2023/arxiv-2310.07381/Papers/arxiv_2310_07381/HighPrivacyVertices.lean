module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07381.HighPrivacyMechanism

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: High-Privacy Extreme-Point Characterization

Rank-nullity active-constraint characterization of extreme points of $\mathcal{M}_N(\varepsilon)$
in the high-privacy regime $0 < \varepsilon < \varepsilon_1(P_X)$ and converse fiber-partition
extremality criterion (supporting Appendix C) for
`arXiv:2310.07381v1` ("Extremal Mechanisms for Pointwise Maximal Leakage", Leonhard Grosse, Sara
Saeidian, Tobias Oechtering, 2023; IEEE TIFS 2024, DOI `10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.extremePoint_unique_nonextremal_per_row`: every extreme point `P` of
  $\mathcal{M}_N(\varepsilon)$ ($0 < \varepsilon < \varepsilon_1(P_X)$) has a unique
  positive-marginal column `c i` per row `i` whose entry is non-extremal.
- `Papers.arxiv_2310_07381.extremePoint_closed_form`: closed-form entry and output-marginal
  formulas for every extreme point `P` in terms of its row-to-column fiber partition
  $\{i \mid c(i) = j\}$.
- `Papers.arxiv_2310_07381.fiberPartition_mem_extremePoints`: converse characterization showing
  that every fiber-partition kernel is an extreme point of $\mathcal{M}_N(\varepsilon)$.

## Source correspondence

From `sections/appendix.tex` (`\label{app:highprivacyproof}`,
`arXiv:2310.07381v1`):

- Active-constraint counting and vertex structure underlying `\label{lem:optimalstructure}`, and
  `\label{lem:mergeexactlyonecolumn}`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07381

open InformationTheory ProbabilityTheory Real

section HighPrivacyVertexStructure

/-- At any extreme point `P` of $\mathcal{M}_N(\varepsilon)$ with
$0 < \varepsilon < \varepsilon_1(P_X)$, every row `i` has a unique positive-marginal column `c i`
whose entry is non-extremal. -/
theorem extremePoint_unique_nonextremal_per_row {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) {P : Fin N → Fin N → ℝ}
    (hP : P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε)) :
    ∃ c : Fin N → Fin N, ∀ i : Fin N,
      0 < outputMarginal pX P (c i) ∧
        ∀ j : Fin N, 0 < outputMarginal pX P j → (¬ IsExtremalEntry pX P ε i j ↔ j = c i) := by
  classical
  have hP_mem : P ∈ feasibleMechanismsN N pX ε := extremePoints_subset hP
  obtain ⟨hPK, hPPML⟩ := mem_feasibleMechanismsN_iff.mp hP_mem
  have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hPK.nonneg hε_pos.le).mp hPPML
  let Pos : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX P j
  have hcol_zero {j : Fin N} (hj : j ∉ Pos) (i : Fin N) : P i j = 0 := by
    have hle : outputMarginal pX P j ≤ 0 :=
      not_lt.mp fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
    have h0 : outputMarginal pX P j = 0 :=
      le_antisymm hle (outputMarginal_nonneg hpX.isProbDist.nonneg hPK.nonneg j)
    rw [outputMarginal_apply] at h0
    have hterm0 : pX i * P i j = 0 :=
      le_antisymm ((Finset.single_le_sum (fun x _ ↦ mul_nonneg (hpX.pos x).le (hPK.nonneg x j))
        (Finset.mem_univ i)).trans_eq h0) (mul_nonneg (hpX.pos i).le (hPK.nonneg i j))
    exact (mul_eq_zero.mp hterm0).resolve_left (hpX.pos i).ne'
  have hcol_pos {j : Fin N} (hj : j ∈ Pos) (i : Fin N) : 0 < P i j :=
    pos_of_outputMarginal_pos_of_lt_threshold1 hN hpX hε_pos.le hε1
      (feasibleMechanismsN_def N pX ε ▸ hP_mem)
      (Finset.mem_filter.mp hj).2 i
  -- Every row has at least one positive-marginal column that is not extremal.
  have hrow_exists_nonext (i : Fin N) :
      ∃ j ∈ Pos, ¬ IsExtremalEntry pX P ε i j := by
    by_contra hall
    push Not at hall
    have hsum_row : ∑ j : Fin N, P i j = Real.exp ε := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ∈ Pos)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∉ Pos), P i j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hcol_zero (Finset.mem_filter.mp hj).2 i
      have hpos_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∈ Pos), P i j =
          Real.exp ε * ∑ j ∈ Pos, outputMarginal pX P j := by
        have hfilt : Finset.univ.filter (fun j : Fin N ↦ j ∈ Pos) = Pos := by ext j; simp
        rw [hfilt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ isExtremalEntry_iff.mp (hall j hj)
      have hmarg_sum : ∑ j ∈ Pos, outputMarginal pX P j = 1 := by
        have hm1 : ∑ j : Fin N, outputMarginal pX P j = 1 :=
          (isProbDist_outputMarginal hpX.isProbDist hPK).sum_eq_one
        rw [← hm1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ∈ Pos)]
        have hmz : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∉ Pos), outputMarginal pX P j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj' : j ∉ Pos := (Finset.mem_filter.mp hj).2
            rw [outputMarginal_apply]
            exact Finset.sum_eq_zero fun x _ ↦ by simp [hcol_zero hj' x]
        have hfilt : Finset.univ.filter (fun j : Fin N ↦ j ∈ Pos) = Pos := by ext j; simp
        rw [hfilt, hmz, add_zero]
      rw [hz, add_zero, hpos_sum, hmarg_sum, mul_one]
    have hexp1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε_pos
    linarith [hPK.sum_eq_one i]
  let S_zero : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 ∉ Pos
  let S_ext : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 ∈ Pos ∧ IsExtremalEntry pX P ε p.1 p.2
  let S_nonext : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 ∈ Pos ∧ ¬ IsExtremalEntry pX P ε p.1 p.2
  -- Active-constraint linear map `L`.
  let L : (Fin N → Fin N → ℝ) →ₗ[ℝ]
      (Fin N → ℝ) × (S_zero → ℝ) × (S_ext → ℝ) :=
    { toFun := fun w ↦
        (fun i ↦ ∑ j : Fin N, w i j,
         fun p ↦ w p.1.1 p.1.2,
         fun p ↦ w p.1.1 p.1.2 - Real.exp ε * outputMarginal pX w p.1.2)
      map_add' := fun w₁ w₂ ↦ by
        ext <;> simp [Pi.add_apply, Finset.sum_add_distrib, outputMarginal_apply, mul_add]; ring
      map_smul' := fun c w ↦ by
        ext
        · simp [Finset.mul_sum]
        · simp
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, outputMarginal_apply,
            RingHom.id_apply, mul_sub]
          congr 1
          rw [← mul_assoc c, Finset.mul_sum (a := c * Real.exp ε),
            Finset.mul_sum (a := Real.exp ε)]
          refine Finset.sum_congr rfl fun x _ ↦ by ring }
  -- `ker L = ⊥` because any nonzero `w ∈ ker L` gives a two-sided feasible perturbation
  -- `P ± t • w`.
  have hker_bot : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hw_ne
    have hw_row (i : Fin N) : ∑ j : Fin N, w i j = 0 := congrFun (congrArg Prod.fst hw) i
    have hw_zero {i j : Fin N} (hj : j ∉ Pos) : w i j = 0 :=
      congrFun (congrArg (fun x ↦ x.2.1) hw) ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hw_ext {i j : Fin N} (hj : j ∈ Pos) (hext : IsExtremalEntry pX P ε i j) :
        w i j - Real.exp ε * outputMarginal pX w j = 0 :=
      congrFun (congrArg (fun x ↦ x.2.2) hw)
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hext⟩⟩
    let term (i j : Fin N) : ℝ := |w i j| + Real.exp ε * |outputMarginal pX w j|
    have hterm_nn (i j : Fin N) : 0 ≤ term i j :=
      add_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos ε).le (abs_nonneg _))
    let M_bound : ℝ := 1 + ∑ i : Fin N, ∑ j : Fin N, term i j
    have hM_pos : 0 < M_bound := by
      have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, term i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j
      linarith
    have hterm_le_sum (i j : Fin N) : term i j ≤ ∑ i' : Fin N, ∑ j' : Fin N, term i' j' :=
      (Finset.single_le_sum (f := fun j' ↦ term i j') (fun j' _ ↦ hterm_nn i j')
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin N, term i' j')
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j') (Finset.mem_univ i))
    have hw_le_M (i j : Fin N) : |w i j| ≤ M_bound := by
      have h1 : |w i j| ≤ term i j :=
        le_add_of_nonneg_right (mul_nonneg (Real.exp_pos ε).le (abs_nonneg _))
      have h2 := hterm_le_sum i j
      linarith
    have hdiff_le_M (i j : Fin N) : |w i j - Real.exp ε * outputMarginal pX w j| ≤ M_bound := by
      have htri : |w i j - Real.exp ε * outputMarginal pX w j| ≤ term i j := by
        calc
          |w i j - Real.exp ε * outputMarginal pX w j|
              ≤ |w i j| + |Real.exp ε * outputMarginal pX w j| := abs_sub _ _
          _ = term i j := by
                dsimp only [term]
                rw [abs_mul, abs_of_pos (Real.exp_pos ε)]
      have h2 := hterm_le_sum i j
      linarith
    let slack : Finset ℝ :=
      insert 1 ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 ∈ Pos).image (fun p ↦ P p.1 p.2) ∪
        S_nonext.image (fun p ↦ Real.exp ε * outputMarginal pX P p.2 - P p.1 p.2))
    have hslack_pos : ∀ s ∈ slack, 0 < s := by
      intro s hs
      simp only [slack, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, S_nonext] at hs
      rcases hs with rfl | ⟨p, hp, rfl⟩ | ⟨p, ⟨hp, hnonext⟩, rfl⟩
      · exact zero_lt_one
      · exact hcol_pos hp p.1
      · have hle : P p.1 p.2 ≤ Real.exp ε * outputMarginal pX P p.2 := hlin p.1 (hpX.pos p.1) p.2
        have hlt : P p.1 p.2 < Real.exp ε * outputMarginal pX P p.2 :=
          lt_of_le_of_ne hle (fun h ↦ hnonext (isExtremalEntry_iff.mpr h))
        linarith
    let δ : ℝ := slack.min' ⟨1, Finset.mem_insert_self 1 _⟩
    have hδ_pos : 0 < δ := hslack_pos δ (Finset.min'_mem _ _)
    let t : ℝ := δ / (2 * M_bound)
    have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
    have hpert_mem (s : ℝ) (hs : |s| ≤ 1) : P + (s * t) • w ∈ feasibleMechanismsN N pX ε := by
      rw [feasibleMechanismsN_eq_setOf_linear hpX hε_pos.le]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
      · have hmarg : (∑ i' : Fin N, pX i' * (P + (s * t) • w) i' j) =
            outputMarginal pX P j + s * t * outputMarginal pX w j := by
          have hterm (i' : Fin N) :
              pX i' * (P + (s * t) • w) i' j = pX i' * P i' j + s * t * (pX i' * w i' j) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, outputMarginal_apply]
        rw [hmarg]
        change P i j + s * t * w i j -
          (outputMarginal pX P j + s * t * outputMarginal pX w j) * Real.exp ε ≤ 0
        by_cases hj : j ∈ Pos
        · by_cases hext : IsExtremalEntry pX P ε i j
          · have h1 := isExtremalEntry_iff.mp hext
            have h2 := hw_ext hj hext
            have hid :
                P i j + s * t * w i j -
                    (outputMarginal pX P j + s * t * outputMarginal pX w j) * Real.exp ε =
                  (P i j - Real.exp ε * outputMarginal pX P j) +
                    s * t * (w i j - Real.exp ε * outputMarginal pX w j) := by ring
            rw [hid, h1, h2]
            simp
          · have hp_mem : (i, j) ∈ S_nonext :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hext⟩
            have hsl : Real.exp ε * outputMarginal pX P j - P i j ∈ slack :=
              Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(i, j), hp_mem, rfl⟩))
            have hδ_le : δ ≤ Real.exp ε * outputMarginal pX P j - P i j := Finset.min'_le _ _ hsl
            have habs : |s * t * (w i j - Real.exp ε * outputMarginal pX w j)| ≤ δ / 2 := by
              rw [abs_mul, abs_mul, abs_of_pos ht_pos]
              have h1 : |s| * t * |w i j - Real.exp ε * outputMarginal pX w j| ≤
                  1 * t * |w i j - Real.exp ε * outputMarginal pX w j| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs ht_pos.le) (abs_nonneg _)
              have h2 : 1 * t * |w i j - Real.exp ε * outputMarginal pX w j| ≤ t * M_bound := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_left (hdiff_le_M i j) ht_pos.le
              have h3 : t * M_bound = δ / 2 := by
                dsimp only [t]; field_simp [hM_pos.ne']
              linarith
            have hle_abs := le_abs_self (s * t * (w i j - Real.exp ε * outputMarginal pX w j))
            linarith
        · simp [hcol_zero hj, hw_zero hj, outputMarginal_apply]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hPK.sum_eq_one i, hw_row i, mul_zero, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ Pos
        · have hsl : P i j ∈ slack :=
            Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩))
          have hδ_le : δ ≤ P i j := Finset.min'_le _ _ hsl
          have habs : |s * t * w i j| ≤ δ / 2 := by
            rw [abs_mul, abs_mul, abs_of_pos ht_pos]
            have h1 : |s| * t * |w i j| ≤ 1 * t * |w i j| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs ht_pos.le) (abs_nonneg _)
            have h2 : 1 * t * |w i j| ≤ t * M_bound := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (hw_le_M i j) ht_pos.le
            have h3 : t * M_bound = δ / 2 := by
              dsimp only [t]; field_simp [hM_pos.ne']
            linarith
          have hneg_abs := neg_abs_le (s * t * w i j)
          linarith
        · simp [hcol_zero hj i, hw_zero hj]
    have hplus : P + t • w ∈ feasibleMechanismsN N pX ε := by
      simpa using hpert_mem 1 (by norm_num)
    have hminus : P - t • w ∈ feasibleMechanismsN N pX ε := by
      have h := hpert_mem (-1) (by norm_num)
      rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg] at h
    have hcomb : (1 / 2 : ℝ) • (P + t • w) + (1 / 2 : ℝ) • (P - t • w) = P := by
      ext i j; simp; ring
    have heq := hP.2 hplus hminus ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcomb⟩
    have htw : t • w = 0 := by
      have : P + t • w - P = 0 := sub_eq_zero.mpr heq
      rwa [add_sub_cancel_left] at this
    exact hw_ne ((smul_eq_zero.mp htw).resolve_left ht_pos.ne')
  -- Rank-nullity gives `N * N ≤ N + S_zero.card + S_ext.card`, forcing `S_nonext.card ≤ N`.
  have hnonext_le_N : S_nonext.card ≤ N := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hker0 : Module.finrank ℝ (LinearMap.ker L) = 0 := by
      rw [hker_bot, finrank_bot]
    have hdom : Module.finrank ℝ (Fin N → Fin N → ℝ) = N * N := by
      have e : (Fin N × Fin N → ℝ) ≃ₗ[ℝ] (Fin N → Fin N → ℝ) :=
        LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)
      rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    have hcod : Module.finrank ℝ ((Fin N → ℝ) × (S_zero → ℝ) × (S_ext → ℝ)) =
        N + (S_zero.card + S_ext.card) := by
      rw [Module.finrank_prod, Module.finrank_prod,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ N + (S_zero.card + S_ext.card) :=
      hcod ▸ Submodule.finrank_le (LinearMap.range L)
    have hpart_col : S_zero.card + (S_ext.card + S_nonext.card) = N * N := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N × Fin N))
        (fun p : Fin N × Fin N ↦ p.2 ∉ Pos) (fun _ ↦ (1 : ℕ))
      have h2 := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 ∈ Pos))
        (fun p : Fin N × Fin N ↦ IsExtremalEntry pX P ε p.1 p.2) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] at h1 h2
      have hsz_eq : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 ∉ Pos) = S_zero := rfl
      have hpos_eq : Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.2 ∉ Pos) =
          Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 ∈ Pos) := by
        ext p; simp
      have hext_eq : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 ∈ Pos)).filter
          (fun p : Fin N × Fin N ↦ IsExtremalEntry pX P ε p.1 p.2) = S_ext := by
        ext p; simp [S_ext]
      have hnonext_eq : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 ∈ Pos)).filter
          (fun p : Fin N × Fin N ↦ ¬ IsExtremalEntry pX P ε p.1 p.2) = S_nonext := by
        ext p; simp [S_nonext]
      rw [hsz_eq, hpos_eq] at h1
      rw [hext_eq, hnonext_eq] at h2
      omega
    omega
  -- Pigeonhole on row fibers of `S_nonext`: every row has at least one and hence a unique element.
  let fiber (i : Fin N) : Finset (Fin N × Fin N) := S_nonext.filter fun p ↦ p.1 = i
  have hfiber_pos (i : Fin N) : 1 ≤ (fiber i).card := by
    obtain ⟨j, hj, hnonext⟩ := hrow_exists_nonext i
    refine Finset.one_le_card.mpr ⟨(i, j), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hnonext⟩, rfl⟩
  have hsum_fibers : ∑ i : Fin N, (fiber i).card = S_nonext.card := by
    have hb := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S_nonext)
      (t := (Finset.univ : Finset (Fin N))) (fun _ _ ↦ Finset.mem_univ _)
    exact hb.symm
  have hfiber_eq_one (i : Fin N) : (fiber i).card = 1 := by
    by_contra hne
    have hgt : 2 ≤ (fiber i).card := by have := hfiber_pos i; omega
    have hsum_ge : N + 1 ≤ ∑ x : Fin N, (fiber x).card := by
      have hrest : ∑ x ∈ Finset.univ.erase i, 1 ≤ ∑ x ∈ Finset.univ.erase i, (fiber x).card :=
        Finset.sum_le_sum fun x _ ↦ hfiber_pos x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrest ⊢
      omega
    omega
  choose c hc_pos hc_nonext using hrow_exists_nonext
  refine ⟨c, fun i ↦ ⟨(Finset.mem_filter.mp (hc_pos i)).2, fun j hj ↦ ?_⟩⟩
  refine ⟨fun hnonext ↦ ?_, fun h ↦ h ▸ hc_nonext i⟩
  have hmem1 : (i, j) ∈ fiber i :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hnonext⟩, rfl⟩
  have hmem2 : (i, c i) ∈ fiber i :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_pos i, hc_nonext i⟩, rfl⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hfiber_eq_one i)
  rw [hp, Finset.mem_singleton] at hmem1 hmem2
  exact congrArg Prod.snd (hmem1.trans hmem2.symm)

/-- Explicit closed-form entry representation of any extreme point `P` of
$\mathcal{M}_N(\varepsilon)$ on $0 < \varepsilon < \varepsilon_1(P_X)$ in terms of its row-to-column
non-extremal assignment `c : Fin N → Fin N`. -/
theorem extremePoint_closed_form {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) {P : Fin N → Fin N → ℝ}
    (hP : P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε)) :
    ∃ c : Fin N → Fin N,
      (∀ j : Fin N, 0 < outputMarginal pX P j ↔ (∃ i : Fin N, c i = j)) ∧
      (∀ j : Fin N, outputMarginal pX P j = ∑ i : Fin N with c i = j, pX i) ∧
      (∀ i j : Fin N, P i j =
        if 0 < outputMarginal pX P j then
          (if c i = j then 1 - Real.exp ε * (1 - outputMarginal pX P j)
           else Real.exp ε * outputMarginal pX P j)
        else 0) := by
  classical
  have hP_mem : P ∈ feasibleMechanismsN N pX ε := extremePoints_subset hP
  obtain ⟨hPK, hPPML⟩ := mem_feasibleMechanismsN_iff.mp hP_mem
  have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hPK.nonneg hε_pos.le).mp hPPML
  obtain ⟨c, hc⟩ := extremePoint_unique_nonextremal_per_row hN hpX hε_pos hε1 hP
  have hcol_zero {j : Fin N} (hj : ¬ 0 < outputMarginal pX P j) (i : Fin N) : P i j = 0 := by
    have h0 : outputMarginal pX P j = 0 :=
      le_antisymm (not_lt.mp hj) (outputMarginal_nonneg hpX.isProbDist.nonneg hPK.nonneg j)
    rw [outputMarginal_apply] at h0
    have hterm0 : pX i * P i j = 0 :=
      le_antisymm ((Finset.single_le_sum (fun x _ ↦ mul_nonneg (hpX.pos x).le (hPK.nonneg x j))
        (Finset.mem_univ i)).trans_eq h0) (mul_nonneg (hpX.pos i).le (hPK.nonneg i j))
    exact (mul_eq_zero.mp hterm0).resolve_left (hpX.pos i).ne'
  have hentry (i j : Fin N) : P i j =
      if 0 < outputMarginal pX P j then
        (if c i = j then 1 - Real.exp ε * (1 - outputMarginal pX P j)
         else Real.exp ε * outputMarginal pX P j)
      else 0 := by
    by_cases hj : 0 < outputMarginal pX P j
    · simp only [hj, ↓reduceIte]
      by_cases hcij : c i = j
      · subst hcij
        have hrow := hPK.sum_eq_one i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i))] at hrow
        have hrest : ∑ j' ∈ Finset.univ.erase (c i), P i j' =
            Real.exp ε * ∑ j' ∈ Finset.univ.erase (c i), outputMarginal pX P j' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' hj' ↦ ?_
          have hne : j' ≠ c i := (Finset.mem_erase.mp hj').1
          by_cases hj'pos : 0 < outputMarginal pX P j'
          · have hext : IsExtremalEntry pX P ε i j' := by
              by_contra hnonext
              exact hne (((hc i).2 j' hj'pos).mp hnonext)
            exact isExtremalEntry_iff.mp hext
          · simp [hcol_zero hj'pos, outputMarginal_apply]
        have hmarg_rest : ∑ j' ∈ Finset.univ.erase (c i), outputMarginal pX P j' =
            1 - outputMarginal pX P (c i) := by
          have hm1 := (isProbDist_outputMarginal hpX.isProbDist hPK).sum_eq_one
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i))] at hm1
          linarith
        rw [hrest, hmarg_rest] at hrow
        simp only [↓reduceIte]
        linarith
      · have hne : j ≠ c i := Ne.symm hcij
        have hext : IsExtremalEntry pX P ε i j := by
          by_contra hnonext
          exact hne (((hc i).2 j hj).mp hnonext)
        simp only [hcij, ↓reduceIte]
        exact isExtremalEntry_iff.mp hext
    · simp [hcol_zero hj, outputMarginal_apply]
  have hmarg_eq (j : Fin N) :
      outputMarginal pX P j = ∑ i : Fin N with c i = j, pX i := by
    by_cases hj : 0 < outputMarginal pX P j
    · have hexp_ne : Real.exp ε - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hε_pos]
      have hcalc : outputMarginal pX P j =
          (∑ i : Fin N with c i = j, pX i) * (1 - Real.exp ε) +
            Real.exp ε * outputMarginal pX P j := by
        have hterm (i : Fin N) :
            pX i * P i j =
              Real.exp ε * outputMarginal pX P j * pX i +
                (if c i = j then pX i * (1 - Real.exp ε) else 0) := by
          rw [hentry i j]
          simp only [hj, ↓reduceIte]
          split_ifs <;> ring
        have hsum_eq : ∑ i : Fin N, pX i * P i j =
            (∑ i : Fin N with c i = j, pX i) * (1 - Real.exp ε) +
              Real.exp ε * outputMarginal pX P j := by
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpX.isProbDist.sum_eq_one,
            mul_one, ← Finset.sum_filter, Finset.sum_mul]
          ring
        rwa [← outputMarginal_apply] at hsum_eq
      have hmul_eq : (Real.exp ε - 1) * outputMarginal pX P j =
          (Real.exp ε - 1) * ∑ i : Fin N with c i = j, pX i := by linarith
      exact mul_left_cancel₀ hexp_ne hmul_eq
    · have h0 : outputMarginal pX P j = 0 :=
        le_antisymm (not_lt.mp hj) (outputMarginal_nonneg hpX.isProbDist.nonneg hPK.nonneg j)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hcij : c i = j := (Finset.mem_filter.mp hi).2
      have hpos : 0 < outputMarginal pX P j := hcij ▸ (hc i).1
      exact False.elim (hj hpos)
  refine ⟨c, fun j ↦ ?_, hmarg_eq, hentry⟩
  rw [hmarg_eq j]
  refine ⟨fun hsum ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · exact Finset.sum_pos (fun x _ ↦ hpX.pos x)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Converse characterization: any kernel `P` constructed from a partition of `Fin N` into nonempty
fibers `{i | c i = j}` ($j \in \mathrm{Pos}$) via the closed-form extremal formula is an extreme
point of $\mathcal{M}_N(\varepsilon)$ when $0 < \varepsilon < \varepsilon_1(P_X)$. -/
theorem fiberPartition_mem_extremePoints {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) (c : Fin N → Fin N) :
    let P : Fin N → Fin N → ℝ := fun i j ↦
      if ∃ i' : Fin N, c i' = j then
        (if c i = j then 1 - Real.exp ε * (1 - ∑ i' : Fin N with c i' = j, pX i')
         else Real.exp ε * ∑ i' : Fin N with c i' = j, pX i')
      else 0
    P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε) := by
  classical
  intro P
  have hexp_ne : Real.exp ε - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hε_pos]
  have hmarg_P (j : Fin N) :
      outputMarginal pX P j = ∑ i' : Fin N with c i' = j, pX i' := by
    by_cases hex : ∃ i' : Fin N, c i' = j
    · have hterm (i : Fin N) :
          pX i * P i j =
            (Real.exp ε * ∑ i' : Fin N with c i' = j, pX i') * pX i +
              (if c i = j then pX i * (1 - Real.exp ε) else 0) := by
        dsimp only [P]
        simp only [hex, ↓reduceIte]
        split_ifs <;> ring
      have hsum_eq : ∑ i : Fin N, pX i * P i j = ∑ i' : Fin N with c i' = j, pX i' := by
        calc
          ∑ i : Fin N, pX i * P i j
              = ∑ i : Fin N, ((Real.exp ε * ∑ i' : Fin N with c i' = j, pX i') * pX i +
                  (if c i = j then pX i * (1 - Real.exp ε) else 0)) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = (Real.exp ε * ∑ i' : Fin N with c i' = j, pX i') * ∑ i : Fin N, pX i +
                ∑ i : Fin N with c i = j, pX i * (1 - Real.exp ε) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
          _ = ∑ i' : Fin N with c i' = j, pX i' := by
                rw [hpX.isProbDist.sum_eq_one, mul_one, ← Finset.sum_mul]
                ring
      rwa [← outputMarginal_apply] at hsum_eq
    · rw [outputMarginal_apply]
      have hzero : ∀ i : Fin N, P i j = 0 := fun i ↦ by dsimp only [P]; simp [hex]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ False.elim (hex ⟨i, (Finset.mem_filter.mp hi).2⟩)
  have hP_nn : ∀ i j : Fin N, 0 ≤ P i j := by
    intro i j
    dsimp only [P]
    split_ifs with hex hcij
    · have hsub : 1 - (∑ i' : Fin N with c i' = j, pX i') ≤
          ∑ x : Fin N with x.val < N - 1, pX x := by
        have hcompl : 1 - (∑ i' : Fin N with c i' = j, pX i') =
            ∑ i' : Fin N with ¬ c i' = j, pX i' := by
          rw [← hpX.isProbDist.sum_eq_one,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' : Fin N ↦ c i' = j)]
          ring
        rw [hcompl]
        have hsub_erase :
            Finset.univ.filter (fun i' : Fin N ↦ ¬ c i' = j) ⊆ Finset.univ.erase i := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_erase.mpr ⟨fun hxi ↦ hx (hxi ▸ hcij), Finset.mem_univ x⟩
        have hle_erase : (∑ i' : Fin N with ¬ c i' = j, pX i') ≤ ∑ x ∈ Finset.univ.erase i, pX x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_erase (fun x _ _ ↦ (hpX.pos x).le)
        let last : Fin N := ⟨N - 1, by omega⟩
        have hlast_val : last.val = N - 1 := rfl
        have herase_last : Finset.univ.filter (fun z : Fin N ↦ z.val < N - 1) =
            Finset.univ.erase last := by
          ext ⟨zval, hzlt⟩
          by_cases h : zval < N - 1 <;> simp [h, Fin.ext_iff] <;> omega
        have hsum_i : (∑ x ∈ Finset.univ.erase i, pX x) + pX i = 1 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hpX.isProbDist.sum_eq_one]
        have hsum_last : (∑ x : Fin N with x.val < N - 1, pX x) + pX last = 1 := by
          rw [herase_last, Finset.sum_erase_add _ _ (Finset.mem_univ last),
            hpX.isProbDist.sum_eq_one]
        have hle_last : pX last ≤ pX i :=
          hpX.antitone (Fin.le_def.mpr (by rw [hlast_val]; exact Nat.le_sub_one_of_lt i.isLt))
        linarith
      have hS_pos : 0 < ∑ x : Fin N with x.val < N - 1, pX x := prefix_sum_pos_of_lt hpX (by omega)
      have hexp_lt : Real.exp ε < (∑ x : Fin N with x.val < N - 1, pX x)⁻¹ := by
        rw [← exp_privacyThreshold hpX (by omega)]
        exact Real.exp_lt_exp.mpr hε1
      have hnonneg_sub : 0 ≤ 1 - ∑ i' : Fin N with c i' = j, pX i' := by
        rw [sub_nonneg]
        exact hpX.isProbDist.sum_finset_le_one _
      have hmul_le : Real.exp ε * (1 - ∑ i' : Fin N with c i' = j, pX i') ≤ 1 := by
        calc
          Real.exp ε * (1 - ∑ i' : Fin N with c i' = j, pX i')
              ≤ (∑ x : Fin N with x.val < N - 1, pX x)⁻¹ *
                  (∑ x : Fin N with x.val < N - 1, pX x) :=
                mul_le_mul hexp_lt.le hsub hnonneg_sub (inv_nonneg.mpr hS_pos.le)
          _ = 1 := inv_mul_cancel₀ hS_pos.ne'
      linarith
    · exact mul_nonneg (Real.exp_pos ε).le
        (Finset.sum_nonneg fun i' _ ↦ (hpX.pos i').le)
    · exact le_rfl
  have hP_mem : P ∈ feasibleMechanismsN N pX ε := by
    rw [feasibleMechanismsN_eq_setOf_linear hpX hε_pos.le]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, hP_nn⟩
    · rw [← outputMarginal_apply, hmarg_P j, sub_nonpos]
      dsimp only [P]
      split_ifs with hex hcij
      · have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε_pos.le
        have hle1 : (∑ i' : Fin N with c i' = j, pX i') ≤ 1 := hpX.isProbDist.sum_finset_le_one _
        nlinarith
      · exact le_of_eq (mul_comm _ _)
      · exact mul_nonneg (Finset.sum_nonneg fun i' _ ↦ (hpX.pos i').le) (Real.exp_pos ε).le
    · have hsum_fibers : ∑ j : Fin N, ∑ i' : Fin N with c i' = j, pX i' = 1 := by
        rw [Finset.sum_fiberwise Finset.univ c pX, hpX.isProbDist.sum_eq_one]
      have hterm (j : Fin N) :
          P i j =
            Real.exp ε * (∑ i' : Fin N with c i' = j, pX i') +
              (if j = c i then 1 - Real.exp ε else 0) := by
        dsimp only [P]
        by_cases hcij : c i = j
        · have hex : ∃ i' : Fin N, c i' = j := ⟨i, hcij⟩
          simp only [hex, hcij, ↓reduceIte]
          ring
        · have hne : j ≠ c i := Ne.symm hcij
          simp only [hcij, hne, ↓reduceIte]
          split_ifs with hex
          · ring
          · have h0 : (∑ i' : Fin N with c i' = j, pX i') = 0 :=
              Finset.sum_eq_zero fun i' hi' ↦ False.elim (hex ⟨i', (Finset.mem_filter.mp hi').2⟩)
            simp [h0]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fibers, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  refine ⟨hP_mem, ?_⟩
  intro Q₁ hQ₁ Q₂ hQ₂ ⟨a, b, ha, hb, hab, hcomb⟩
  rw [feasibleMechanismsN_eq_setOf_linear hpX hε_pos.le] at hQ₁ hQ₂
  obtain ⟨hpml₁, hrow₁, hnn₁⟩ := hQ₁
  obtain ⟨hpml₂, hrow₂, hnn₂⟩ := hQ₂
  have hQ₁_zero {j : Fin N} (hj : ¬ ∃ i' : Fin N, c i' = j) (i : Fin N) : Q₁ i j = 0 := by
    have hP0 : P i j = 0 := by dsimp only [P]; simp [hj]
    have hsum0 : a * Q₁ i j + b * Q₂ i j = 0 := by
      have := congrFun (congrFun hcomb i) j
      simpa [hP0] using this
    have ha0 : a * Q₁ i j = 0 := by
      nlinarith [mul_nonneg ha.le (hnn₁ i j), mul_nonneg hb.le (hnn₂ i j)]
    exact (mul_eq_zero.mp ha0).resolve_left ha.ne'
  have hQ₁_ext {i j : Fin N} (hex : ∃ i' : Fin N, c i' = j) (hne : c i ≠ j) :
      Q₁ i j = Real.exp ε * outputMarginal pX Q₁ j := by
    have hP_val : P i j = Real.exp ε * outputMarginal pX P j := by
      rw [hmarg_P j]
      dsimp only [P]
      simp [hex, hne]
    have hmarg_comb : outputMarginal pX P j =
        a * outputMarginal pX Q₁ j + b * outputMarginal pX Q₂ j := by
      simp only [outputMarginal_apply]
      have hterm (x : Fin N) : pX x * P x j = a * (pX x * Q₁ x j) + b * (pX x * Q₂ x j) := by
        have := congrFun (congrFun hcomb x) j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [← this]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : Q₁ i j ≤ Real.exp ε * outputMarginal pX Q₁ j := by
      rw [outputMarginal_apply, mul_comm]; exact sub_nonpos.mp (hpml₁ i j)
    have h2 : Q₂ i j ≤ Real.exp ε * outputMarginal pX Q₂ j := by
      rw [outputMarginal_apply, mul_comm]; exact sub_nonpos.mp (hpml₂ i j)
    have hcomb_ij : a * Q₁ i j + b * Q₂ i j = P i j := by
      have := congrFun (congrFun hcomb i) j
      simpa using this
    nlinarith [Real.exp_pos ε]
  have hQ₁_diag (i : Fin N) :
      Q₁ i (c i) = 1 - Real.exp ε * (1 - outputMarginal pX Q₁ (c i)) := by
    have hr := hrow₁ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i))] at hr
    have hrest : ∑ j ∈ Finset.univ.erase (c i), Q₁ i j =
        Real.exp ε * ∑ j ∈ Finset.univ.erase (c i), outputMarginal pX Q₁ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : c i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases hex : ∃ i' : Fin N, c i' = j
      · exact hQ₁_ext hex hne
      · simp [hQ₁_zero hex i, outputMarginal_apply, hQ₁_zero hex]
    have hmarg_rest : ∑ j ∈ Finset.univ.erase (c i), outputMarginal pX Q₁ j =
        1 - outputMarginal pX Q₁ (c i) := by
      have hm1 : ∑ j : Fin N, outputMarginal pX Q₁ j = 1 := by
        simp_rw [outputMarginal_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hrow₁, mul_one, hpX.isProbDist.sum_eq_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i))] at hm1
      linarith
    rw [hrest, hmarg_rest] at hr
    linarith
  have hQ₁_marg (j : Fin N) : outputMarginal pX Q₁ j = outputMarginal pX P j := by
    rw [hmarg_P j]
    by_cases hex : ∃ i' : Fin N, c i' = j
    · have hcalc : outputMarginal pX Q₁ j =
          (∑ i : Fin N with c i = j, pX i) * (1 - Real.exp ε) +
            Real.exp ε * outputMarginal pX Q₁ j := by
        have hterm (i : Fin N) :
            pX i * Q₁ i j =
              Real.exp ε * outputMarginal pX Q₁ j * pX i +
                (if c i = j then pX i * (1 - Real.exp ε) else 0) := by
          by_cases hcij : c i = j
          · subst hcij; rw [hQ₁_diag i]; simp; ring
          · rw [hQ₁_ext hex hcij]; simp [hcij]; ring
        have hsum_eq : ∑ i : Fin N, pX i * Q₁ i j =
            (∑ i : Fin N with c i = j, pX i) * (1 - Real.exp ε) +
              Real.exp ε * outputMarginal pX Q₁ j := by
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpX.isProbDist.sum_eq_one,
            mul_one, ← Finset.sum_filter, Finset.sum_mul]
          ring
        rwa [← outputMarginal_apply] at hsum_eq
      have hmul_eq : (Real.exp ε - 1) * outputMarginal pX Q₁ j =
          (Real.exp ε - 1) * ∑ i : Fin N with c i = j, pX i := by linarith
      exact mul_left_cancel₀ hexp_ne hmul_eq
    · rw [outputMarginal_apply]
      have h0 : ∑ i : Fin N, pX i * Q₁ i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hQ₁_zero hex i]
      rw [h0]
      symm
      exact Finset.sum_eq_zero fun i hi ↦ False.elim (hex ⟨i, (Finset.mem_filter.mp hi).2⟩)
  ext i j
  by_cases hex : ∃ i' : Fin N, c i' = j
  · by_cases hcij : c i = j
    · subst hcij
      rw [hQ₁_diag i, hQ₁_marg (c i), hmarg_P (c i)]
      dsimp only [P]
      simp [hex]
    · rw [hQ₁_ext hex hcij, hQ₁_marg j, hmarg_P j]
      dsimp only [P]
      simp [hex, hcij]
  · rw [hQ₁_zero hex i]
    dsimp only [P]
    simp [hex]

end HighPrivacyVertexStructure

end Papers.arxiv_2310_07381

end
