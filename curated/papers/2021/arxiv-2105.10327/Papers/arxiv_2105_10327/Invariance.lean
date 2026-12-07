module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Fruchtman, Yoav Gross, Shmuel T.
   Klein, Dana Shapira, "Weighted Burrows-Wheeler Compression", arXiv:2105.10327,
   https://arxiv.org/abs/2105.10327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2105_10327.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation and Burrows–Wheeler Invariance of Uniform-Weight Arithmetic Coding

This module formalizes Section 3, Lemmas 1–3 (``, ``, ``)
of Fruchtman, Gross, Klein, and Shapira, *Weighted Burrows-Wheeler Compression*
(`arXiv:2105.10327`, `main.tex` lines 357–432), together with their Burrows–Wheeler transform
and iterated-BWT specializations (`main.tex` lines 80, 319, 359, 550, 573) and the order-0
empirical entropy characterization of static arithmetic coding (`main.tex` lines 224, 363).

## Main results

* `Papers.arxiv_2105_10327.staticRange_eq`, `staticSize_perm`, `staticSize_bwtLast`,
  `staticSize_iterBwtLast`: Lemma 1 (``, `main.tex` lines 367–386).
* `Papers.arxiv_2105_10327.empiricalPMF`, `staticSize_eq_length_mul_entropy`,
  `staticSize_div_length_eq_entropy`: static arithmetic coding achieves order-0 empirical Shannon
  entropy (`main.tex` lines 224, 363), reusing `Cslib.Probability.PMF.entropy`.
* `Papers.arxiv_2105_10327.backwardAdaptiveRange_eq`, `backwardAdaptiveSize_perm`,
  `backwardAdaptiveSize_bwtLast`, `backwardAdaptiveSize_iterBwtLast`: Lemma 2 (``,
  `main.tex` lines 390–409).
* `Papers.arxiv_2105_10327.forwardAdaptiveRange_eq`, `forwardAdaptiveSize_perm`,
  `forwardAdaptiveSize_bwtLast`, `forwardAdaptiveSize_iterBwtLast`: Lemma 3 (``,
  `main.tex` lines 413–432).
-/

public section

namespace Papers.arxiv_2105_10327

open scoped BigOperators Nat

section HelperIdentities

private theorem prod_range_add_one_eq_factorial (k : ℕ) :
    ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) = ((k ! : ℕ) : ℝ) := by
  exact_mod_cast Finset.prod_range_add_one_eq_factorial k

private theorem card_filter_eq_occ {α : Type*} [DecidableEq α] (T : List α) (σ : α) :
    (Finset.univ.filter (fun i : Fin T.length ↦ T[i] = σ)).card = occ T σ := by
  have h1 := intervalWeight_const_one_full T σ
  have h2 := intervalWeight_const_one_eq_card T σ 0 T.length
  have hfilt :
      Finset.univ.filter (fun j : Fin T.length ↦ 0 ≤ j.1 ∧ j.1 < T.length ∧ T[j] = σ) =
        Finset.univ.filter (fun j : Fin T.length ↦ T[j] = σ) := by
    ext j
    simp
  rw [hfilt] at h2
  have hEq : ((Finset.univ.filter (fun j : Fin T.length ↦ T[j] = σ)).card : ℝ) = (occ T σ : ℝ) :=
    h2.symm.trans h1
  exact_mod_cast hEq

end HelperIdentities

section StaticInvariance

variable {α : Type*} [DecidableEq α]

/-- Closed-form final interval width of static arithmetic coding over `T.toFinset`
(`main.tex` line 381). -/
theorem staticRange_eq_toFinset (T : List α) :
    staticRange T =
      (1 / (T.length : ℝ) ^ T.length) * ∏ σ ∈ T.toFinset, (occ T σ : ℝ) ^ (occ T σ) := by
  rw [staticRange_eq_prod_occ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin T.length ↦ T[i])
    (t := T.toFinset) (fun i _ ↦ List.mem_toFinset.mpr (List.getElem_mem i.2))]
  apply Finset.prod_congr rfl
  intro σ _
  have hconst :
      ∏ i ∈ Finset.univ.filter (fun i : Fin T.length ↦ T[i] = σ), (occ T T[i] : ℝ) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin T.length ↦ T[i] = σ), (occ T σ : ℝ) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [hconst, Finset.prod_const, card_filter_eq_occ]

/-- Closed-form final interval width of static arithmetic coding over a finite alphabet
(`main.tex` line 381):
`staticRange T = (1 / n ^ n) * ∏ σ, occ(σ) ^ occ(σ)`. -/
theorem staticRange_eq [Fintype α] (T : List α) :
    staticRange T =
      (1 / (T.length : ℝ) ^ T.length) * ∏ σ : α, (occ T σ : ℝ) ^ (occ T σ) := by
  rw [staticRange_eq_toFinset]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ T.toFinset)
  intro σ _ hσ
  have hnot : σ ∉ T := mt List.mem_toFinset.mpr hσ
  have hzero : occ T σ = 0 := occ_eq_zero_of_not_mem hnot
  simp [hzero]

/-- Middle character-grouped product identity in the proof of Lemma 1 (``,
`main.tex` line 381). -/
theorem staticRange_eq_prod_double [Fintype α] (T : List α) :
    staticRange T =
      (1 / (T.length : ℝ) ^ T.length) *
        ∏ σ : α, ∏ _i ∈ Finset.range (occ T σ), (occ T σ : ℝ) := by
  rw [staticRange_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro σ _
  simp

/-- Static arithmetic coding final interval width is invariant under permutations of `T`. -/
theorem staticRange_perm {T₁ T₂ : List α} (h : T₁.Perm T₂) :
    staticRange T₁ = staticRange T₂ := by
  rw [staticRange_eq_toFinset, staticRange_eq_toFinset, h.length_eq]
  have hset : T₁.toFinset = T₂.toFinset := by
    ext σ
    simp [h.mem_iff]
  rw [hset]
  congr 1
  apply Finset.prod_congr rfl
  intro σ _
  rw [occ_eq_of_perm h σ]

/-- **Lemma 1 (``, `main.tex` lines 367–386)**: The compressed file size after static
arithmetic coding is invariant under permutations of the input text. -/
theorem staticSize_perm {T₁ T₂ : List α} (h : T₁.Perm T₂) :
    staticSize T₁ = staticSize T₂ := by
  rw [staticSize_eq_neg_logb, staticSize_eq_neg_logb, staticRange_perm h]

/-- Empirical probability distribution `PMF α` induced by symbol frequencies in a nonempty word `T`
(`main.tex` lines 220–224, 363). -/
noncomputable def empiricalPMF [Fintype α] (T : List α) (hT : T ≠ []) : PMF α :=
  PMF.ofFintype (fun σ ↦ ENNReal.ofReal (staticProb T σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ staticProb_nonneg T σ), sum_staticProb hT,
      ENNReal.ofReal_one])

/-- Evaluating `empiricalPMF T hT` recovers the static step probability `staticProb T σ`. -/
theorem empiricalPMF_apply_toReal [Fintype α] (T : List α) (hT : T ≠ []) (σ : α) :
    ((empiricalPMF T hT) σ).toReal = staticProb T σ := by
  unfold empiricalPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (staticProb_nonneg T σ)]

/-- Static arithmetic coding achieves the order-0 empirical Shannon entropy:
`staticSize T = |T| * H₀(empiricalPMF T)` (`main.tex` lines 224, 363). -/
theorem staticSize_eq_length_mul_entropy [Fintype α] (T : List α) (hT : T ≠ []) :
    staticSize T = (T.length : ℝ) * Cslib.Probability.PMF.entropy (empiricalPMF T hT) := by
  rw [staticSize_eq_sum_infoContent, Cslib.Probability.PMF.entropy_eq_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin T.length ↦ T[i])
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hlen : (T.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hT).ne'
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  have hconst :
      ∑ i ∈ Finset.univ.filter (fun i : Fin T.length ↦ T[i] = σ), -Real.logb 2 (staticProb T T[i]) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin T.length ↦ T[i] = σ), -Real.logb 2 (staticProb T σ)
      := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [hconst, Finset.sum_const, card_filter_eq_occ, nsmul_eq_mul, empiricalPMF_apply_toReal,
    Real.negMulLog, Real.logb]
  have hocc : (occ T σ : ℝ) = (T.length : ℝ) * staticProb T σ := by
    rw [staticProb_eq_occ_div, mul_div_cancel₀ _ hlen]
  rw [hocc]
  ring

/-- Average bits per symbol of static arithmetic coding equals the order-0 empirical entropy
(`main.tex` line 224). -/
theorem staticSize_div_length_eq_entropy [Fintype α] (T : List α) (hT : T ≠ []) :
    staticSize T / (T.length : ℝ) = Cslib.Probability.PMF.entropy (empiricalPMF T hT) := by
  have hlen : (T.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hT).ne'
  rw [staticSize_eq_length_mul_entropy T hT, mul_div_cancel_left₀ _ hlen]

end StaticInvariance

section BackwardAdaptiveInvariance

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Closed-form final interval width of backward adaptive arithmetic coding (`b-adp`, `main.tex`
line 404):
`backwardAdaptiveRange T = ((m - 1)! / (m + n - 1)!) * ∏ σ, occ(σ)!`. -/
theorem backwardAdaptiveRange_eq (T : List α) :
    backwardAdaptiveRange T =
      (((Fintype.card α - 1)! : ℝ) / ((Fintype.card α + T.length - 1)! : ℝ)) *
        ∏ σ : α, (((occ T σ)! : ℕ) : ℝ) := by
  induction T using List.reverseRecOn with
  | nil =>
    have hden : (((Fintype.card α - 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hden]
  | append_singleton tl a ih =>
    have hm : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [backwardAdaptiveRange_snoc, ih]
    have hprod :
        (∏ σ : α, (((occ (tl ++ [a]) σ)! : ℕ) : ℝ)) =
          ((occ tl a + 1 : ℕ) : ℝ) * ∏ σ : α, (((occ tl σ)! : ℕ) : ℝ) := by
      have hfactor : ∀ σ : α,
          (((occ (tl ++ [a]) σ)! : ℕ) : ℝ) =
            (if σ = a then ((occ tl a + 1 : ℕ) : ℝ) else 1) * (((occ tl σ)! : ℕ) : ℝ) := by
        intro σ
        rw [occ_append, occ_singleton]
        by_cases hσ : σ = a
        · subst hσ
          simp only [↓reduceIte, Nat.factorial_succ]
          push_cast
          ring
        · have hne : a ≠ σ := Ne.symm hσ
          simp only [hσ, hne, ↓reduceIte, add_zero, one_mul]
      simp only [hfactor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlen : (tl ++ [a]).length = tl.length + 1 := by simp
    have hidx : Fintype.card α + (tl.length + 1) - 1 = (Fintype.card α + tl.length - 1) + 1 := by
      omega
    have hfac :
        (((Fintype.card α + (tl ++ [a]).length - 1)! : ℕ) : ℝ) =
          ((Fintype.card α + tl.length : ℕ) : ℝ) *
            (((Fintype.card α + tl.length - 1)! : ℕ) : ℝ) := by
      rw [hlen, hidx, Nat.factorial_succ]
      have hsub : (Fintype.card α + tl.length - 1) + 1 = Fintype.card α + tl.length := by omega
      rw [hsub]
      push_cast
      rfl
    have hfac_ne : (((Fintype.card α + tl.length - 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden_ne : ((Fintype.card α + tl.length : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    rw [hprod, hfac]
    field_simp [hfac_ne, hden_ne]

/-- Middle product-factorization identity in the proof of Lemma 2 (``, `main.tex`
line 403). -/
theorem backwardAdaptiveRange_eq_prod_double (T : List α) :
    backwardAdaptiveRange T =
      (∏ i : Fin T.length, (1 : ℝ) / ((Fintype.card α + i.1 : ℕ) : ℝ)) *
        ∏ σ : α, ∏ j ∈ Finset.range (occ T σ), ((j + 1 : ℕ) : ℝ) := by
  rw [backwardAdaptiveRange_eq]
  simp_rw [prod_range_add_one_eq_factorial]
  congr 1
  rcases T with _ | ⟨a, tl⟩
  · have hden : (((Fintype.card α - 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hden]
  · have hm : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    have hprod_den :
        (∏ i : Fin (a :: tl).length, ((Fintype.card α + i.1 : ℕ) : ℝ)) =
          ((Fintype.card α + (a :: tl).length - 1)! : ℝ) / ((Fintype.card α - 1)! : ℝ) := by
      have hnat :
          (Fintype.card α - 1)! * ∏ i ∈ Finset.range (a :: tl).length, (Fintype.card α + i) =
            (Fintype.card α + (a :: tl).length - 1)! := by
        rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_div' _ _ hm]
        exact Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))
      have hfin :
          (∏ i : Fin (a :: tl).length, ((Fintype.card α + i.1 : ℕ) : ℝ)) =
            ((∏ i ∈ Finset.range (a :: tl).length, (Fintype.card α + i) : ℕ) : ℝ) := by
        rw [Fin.prod_univ_eq_prod_range (fun i ↦ ((Fintype.card α + i : ℕ) : ℝ))]
        push_cast
        rfl
      have hcast :
          (((Fintype.card α - 1)! : ℕ) : ℝ) *
              ((∏ i ∈ Finset.range (a :: tl).length, (Fintype.card α + i) : ℕ) : ℝ) =
            (((Fintype.card α + (a :: tl).length - 1)! : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hne : (((Fintype.card α - 1)! : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfin]
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hcast)
    rw [Finset.prod_div_distrib, Finset.prod_const_one, hprod_den, one_div_div]

/-- Backward adaptive arithmetic coding final interval width is invariant under permutations. -/
theorem backwardAdaptiveRange_perm {T₁ T₂ : List α} (h : T₁.Perm T₂) :
    backwardAdaptiveRange T₁ = backwardAdaptiveRange T₂ := by
  rw [backwardAdaptiveRange_eq, backwardAdaptiveRange_eq, h.length_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro σ _
  rw [occ_eq_of_perm h σ]

/-- **Lemma 2 (``, `main.tex` lines 390–409)**: The compressed file size after
traditional backward adaptive arithmetic coding (`b-adp`) is invariant under permutations of the
input text. -/
theorem backwardAdaptiveSize_perm {T₁ T₂ : List α} (h : T₁.Perm T₂) :
    backwardAdaptiveSize T₁ = backwardAdaptiveSize T₂ := by
  rw [backwardAdaptiveSize_eq_neg_logb, backwardAdaptiveSize_eq_neg_logb,
    backwardAdaptiveRange_perm h]

end BackwardAdaptiveInvariance

section ForwardAdaptiveInvariance

variable {α : Type*} [DecidableEq α]

/-- Closed-form final interval width of forward adaptive arithmetic coding (`f-adp`) over
`T.toFinset` (`main.tex` line 430). -/
theorem forwardAdaptiveRange_eq_toFinset (T : List α) :
    forwardAdaptiveRange T =
      (1 / ((T.length ! : ℕ) : ℝ)) * ∏ σ ∈ T.toFinset, (((occ T σ)! : ℕ) : ℝ) := by
  induction T with
  | nil => simp
  | cons a tl ih =>
    rw [forwardAdaptiveRange_cons, ih]
    have hprod :
        (∏ σ ∈ (a :: tl).toFinset, (((occ (a :: tl) σ)! : ℕ) : ℝ)) =
          ((occ tl a + 1 : ℕ) : ℝ) * ∏ σ ∈ tl.toFinset, (((occ tl σ)! : ℕ) : ℝ) := by
      have hsub : (a :: tl).toFinset = insert a tl.toFinset := by
        ext σ
        simp
      rw [hsub]
      by_cases ha : a ∈ tl.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        have hfactor : ∀ σ ∈ tl.toFinset,
            (((occ (a :: tl) σ)! : ℕ) : ℝ) =
              (if σ = a then ((occ tl a + 1 : ℕ) : ℝ) else 1) * (((occ tl σ)! : ℕ) : ℝ) := by
          intro σ _
          rw [occ_cons]
          by_cases hσ : σ = a
          · subst hσ
            simp only [↓reduceIte, Nat.factorial_succ]
            push_cast
            ring
          · have hne : a ≠ σ := Ne.symm hσ
            simp only [hσ, hne, ↓reduceIte, add_zero, one_mul]
        rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp only [ha, ↓reduceIte]
      · rw [Finset.prod_insert ha]
        have ha_not : a ∉ tl := mt List.mem_toFinset.mpr ha
        have hocc_a : occ tl a = 0 := occ_eq_zero_of_not_mem ha_not
        have hocc_cons_a : occ (a :: tl) a = 1 := by simp [occ_cons, hocc_a]
        rw [hocc_a, hocc_cons_a]
        simp only [zero_add, Nat.factorial_one, Nat.cast_one]
        congr 1
        apply Finset.prod_congr rfl
        intro σ hσ
        have hne : a ≠ σ := fun heq ↦ ha (heq ▸ hσ)
        rw [occ_cons]
        simp only [hne, ↓reduceIte, add_zero]
    rw [hprod, List.length_cons, Nat.factorial_succ]
    have hfac_ne : ((tl.length ! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlen_ne : ((tl.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hfac_ne, hlen_ne]

/-- Closed-form final interval width of forward adaptive arithmetic coding (`f-adp`, `main.tex`
line 430):
`forwardAdaptiveRange T = (1 / n!) * ∏ σ, occ(σ)!`. -/
theorem forwardAdaptiveRange_eq [Fintype α] (T : List α) :
    forwardAdaptiveRange T =
      (1 / ((T.length ! : ℕ) : ℝ)) * ∏ σ : α, (((occ T σ)! : ℕ) : ℝ) := by
  rw [forwardAdaptiveRange_eq_toFinset]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ T.toFinset)
  intro σ _ hσ
  have hnot : σ ∉ T := mt List.mem_toFinset.mpr hσ
  have hzero : occ T σ = 0 := occ_eq_zero_of_not_mem hnot
  simp [hzero]

/-- Middle product-factorization identity in the proof of Lemma 3 (``, `main.tex`
line 430). -/
theorem forwardAdaptiveRange_eq_prod_double [Fintype α] (T : List α) :
    forwardAdaptiveRange T =
      (∏ i : Fin T.length, (1 : ℝ) / ((T.length - i.1 : ℕ) : ℝ)) *
        ∏ σ : α, ∏ j ∈ Finset.range (occ T σ), ((j + 1 : ℕ) : ℝ) := by
  rw [forwardAdaptiveRange_eq]
  simp_rw [prod_range_add_one_eq_factorial]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  have hrev : ∀ i : Fin T.length,
      ((T.length - (Fin.revPerm i).1 : ℕ) : ℝ) = ((i.1 + 1 : ℕ) : ℝ) := by
    intro i
    have hval : T.length - (Fin.revPerm i).1 = i.1 + 1 := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hval]
  simp_rw [hrev]
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ ((j + 1 : ℕ) : ℝ)), prod_range_add_one_eq_factorial]

/-- Forward adaptive arithmetic coding final interval width is invariant under permutations. -/
theorem forwardAdaptiveRange_perm {T₁ T₂ : List α} (h : T₁.Perm T₂) :
    forwardAdaptiveRange T₁ = forwardAdaptiveRange T₂ := by
  rw [forwardAdaptiveRange_eq_toFinset, forwardAdaptiveRange_eq_toFinset, h.length_eq]
  have hset : T₁.toFinset = T₂.toFinset := by
    ext σ
    simp [h.mem_iff]
  rw [hset]
  congr 1
  apply Finset.prod_congr rfl
  intro σ _
  rw [occ_eq_of_perm h σ]

/-- **Lemma 3 (``, `main.tex` lines 413–432)**: The compressed file size after forward
adaptive arithmetic coding (`f-adp`) is invariant under permutations of the input text. -/
theorem forwardAdaptiveSize_perm {T₁ T₂ : List α} (h : T₁.Perm T₂) :
    forwardAdaptiveSize T₁ = forwardAdaptiveSize T₂ := by
  rw [forwardAdaptiveSize_eq_neg_logb, forwardAdaptiveSize_eq_neg_logb,
    forwardAdaptiveRange_perm h]

end ForwardAdaptiveInvariance

section BWTInvariance

variable {α : Type*} [LinearOrder α]

/-- Applying `bwtLast` does not change the compressed size of static arithmetic coding
(`main.tex` lines 319, 359, 550). -/
theorem staticSize_bwtLast (T : List α) :
    staticSize (bwtLast T) = staticSize T :=
  staticSize_perm (bwtLast_perm T)

/-- Iterated BWT `BWT^k(T)` does not change the compressed size of static arithmetic coding
(`main.tex` lines 359, 573). -/
theorem staticSize_iterBwtLast (k : ℕ) (T : List α) :
    staticSize (iterBwtLast k T) = staticSize T :=
  staticSize_perm (iterBwtLast_perm k T)

/-- Applying `bwtLast` does not change the compressed size of backward adaptive arithmetic coding
(`b-adp`, `main.tex` lines 319, 359, 550). -/
theorem backwardAdaptiveSize_bwtLast [Fintype α] (T : List α) :
    backwardAdaptiveSize (bwtLast T) = backwardAdaptiveSize T :=
  backwardAdaptiveSize_perm (bwtLast_perm T)

/-- Iterated BWT `BWT^k(T)` does not change the compressed size of backward adaptive arithmetic
coding (`b-adp`, `main.tex` lines 359, 573). -/
theorem backwardAdaptiveSize_iterBwtLast [Fintype α] (k : ℕ) (T : List α) :
    backwardAdaptiveSize (iterBwtLast k T) = backwardAdaptiveSize T :=
  backwardAdaptiveSize_perm (iterBwtLast_perm k T)

/-- Applying `bwtLast` does not change the compressed size of forward adaptive arithmetic coding
(`f-adp`, `main.tex` lines 319, 359, 550). -/
theorem forwardAdaptiveSize_bwtLast (T : List α) :
    forwardAdaptiveSize (bwtLast T) = forwardAdaptiveSize T :=
  forwardAdaptiveSize_perm (bwtLast_perm T)

/-- Iterated BWT `BWT^k(T)` does not change the compressed size of forward adaptive arithmetic
coding (`f-adp`, `main.tex` lines 359, 573). -/
theorem forwardAdaptiveSize_iterBwtLast (k : ℕ) (T : List α) :
    forwardAdaptiveSize (iterBwtLast k T) = forwardAdaptiveSize T :=
  forwardAdaptiveSize_perm (iterBwtLast_perm k T)

end BWTInvariance

end Papers.arxiv_2105_10327
