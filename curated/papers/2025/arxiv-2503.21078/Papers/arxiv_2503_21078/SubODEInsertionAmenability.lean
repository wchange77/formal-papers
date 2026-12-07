module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21078.SubODEInsertion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# HVT Re-Routing, Offset Adjustment, and `S`-Amenability for Vector Sub-ODE Insertion

Formalization of Theorem 3.6(ii) in Section 3.4
of Nedialkov and Pryce, *Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential
Equations* (`arXiv:2503.21078v1`), under standard Lean axioms.

When an `m`-component vector sub-ODE (`κ`) is inserted into an `S`-amenable square DAE `(F, S)`,
differentiating the `m` algebraic rows produces `Σ* = diffMultiSig (subODEIndicator subEq) S`, while
inserting the coupled sub-ODE produces `Σ̄ = insertSubODESig S subEq uIdx vIdx` with extra `0`
entries at off-diagonal positions `(subEq a, vIdx b)` (`a ≠ b`). Re-routing any finite transversal
that uses such an off-diagonal `0` entry shows `sigVal Σ̄ = sigVal Σ* = sigVal Σ + m` and that `Σ̄`,
`Σ*`, and `Σ` share identical highest-value transversals. For `m ≥ 2`, tight offsets `(c*, d*)` of
`Σ*` need not be feasible for `Σ̄`, so we construct explicit adjusted tight offsets
`adjustSubODEOffsets` (`c̄`, `d̄`) and prove Jacobian determinant invariance and unconditional
preservation of `S`-amenability.

## Main declarations

* Combinatorial HVT re-routing & structural value invariance:
  `Papers.arxiv_2503_21078.exists_perm_gt_of_offDiag_insertSubODESig`,
  `Papers.arxiv_2503_21078.sigVal_insertSubODESig`,
  `Papers.arxiv_2503_21078.subEq_eq_uIdx_or_vIdx_of_isHighestValTransversal`,
  `Papers.arxiv_2503_21078.isHighestValTransversal_insertSubODESig_iff`.
* Entrywise Jacobian agreement (scalar & constant-offset cases):
  `Papers.arxiv_2503_21078.systemJacobian_insertSubODEDAE_eq_diffMultiDAE`,
  `Papers.arxiv_2503_21078.systemJacobian_insertSubODEDAE_eq_of_subsingleton`.
* Offset adjustment, determinant invariance & `S`-amenability (Theorem 3.6(ii)):
  `Papers.arxiv_2503_21078.adjustSubODEOffsetsC`,
  `Papers.arxiv_2503_21078.adjustSubODEOffsetsD`,
  `Papers.arxiv_2503_21078.adjustSubODEOffsets`,
  `Papers.arxiv_2503_21078.isTightOffsets_adjustSubODEOffsets_raw`,
  `Papers.arxiv_2503_21078.isTightOffsets_adjustSubODEOffsets`,
  `Papers.arxiv_2503_21078.det_systemJacobian_insertSubODEDAE_eq`,
  `Papers.arxiv_2503_21078.isSAmenableAt_insertSubODEDAE`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* Theorem 3.6(ii) (`\label{thm:insert_sode}`, lines 1229–1236) and proof (lines 1269–1321):
  `sigVal_insertSubODESig`, `isHighestValTransversal_insertSubODESig_iff`, `adjustSubODEOffsets`,
  `isTightOffsets_adjustSubODEOffsets`, `det_systemJacobian_insertSubODEDAE_eq`,
  `isSAmenableAt_insertSubODEDAE`.

## Formalization Notes

* In the proof of Theorem 3.6(ii) (`TaylorSeries.tex`, line 1309, `arXiv:2503.21078v1`), the text
  states that valid offsets `(c*, d*)` of `Σ*` remain valid for `Σ̄`. While Theorem 3.6(ii) itself
  holds unconditionally (`isSAmenableAt_insertSubODEDAE`), for `m ≥ 2` unadjusted tight (and even
  canonical) offsets of `Σ*` can violate feasibility on the off-diagonal `0` entries of `Σ̄`
  (disproved in `SubODEInsertionExamples.not_isFeasibleOffsets_insertSubODESig_of_diffMultiSig` and
  repaired here via `adjustSubODEOffsets`).
-/

public section

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

section SignatureFintype

variable {𝕜 ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Combinatorial HVT re-routing lemma.** For any permutation `σ : Equiv.Perm ι` with
`transversalVal (insertSubODESig S subEq uIdx vIdx) σ ≠ ⊥`, `σ` maps `Set.range subEq` into
`{uIdx} ∪ Set.range vIdx`; if moreover `∃ a, σ (subEq a) ≠ uIdx ∧ σ (subEq a) ≠ vIdx a`, then
re-routing `σ` on `Set.range subEq` (fixing `σ` outside `Set.range subEq`, mapping
`subEq a ↦ vIdx a` when `uIdx ∉ σ '' Set.range subEq`, or mapping `subEq b₀ ↦ uIdx` and
`subEq a ↦ vIdx a` (`a ≠ b₀`) when `uIdx ∈ σ '' Set.range subEq` with missing output `vIdx b₀`)
produces `τ : Equiv.Perm ι` with strictly larger transversal value in `diffMultiSig`:
`transversalVal (insertSubODESig S subEq uIdx vIdx) σ <
  transversalVal (diffMultiSig (subODEIndicator subEq) S) τ`. -/
theorem exists_perm_gt_of_offDiag_insertSubODESig
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    {σ : Equiv.Perm ι} (hfin : transversalVal (insertSubODESig S subEq uIdx vIdx) σ ≠ ⊥)
    (hoff : ∃ a : κ, σ (subEq a) ≠ uIdx ∧ σ (subEq a) ≠ vIdx a) :
    Set.MapsTo σ (Set.range subEq) ({uIdx} ∪ Set.range vIdx) ∧
      ∃ τ : Equiv.Perm ι, (∀ i ∉ Set.range subEq, τ i = σ i) ∧
        (∀ a, τ (subEq a) = uIdx ∨ τ (subEq a) = vIdx a) ∧
        transversalVal (insertSubODESig S subEq uIdx vIdx) σ <
          transversalVal (diffMultiSig (subODEIndicator subEq) S) τ := by
  classical
  have hft : IsFiniteTransversal (insertSubODESig S subEq uIdx vIdx) σ :=
    isFiniteTransversal_iff_transversalVal_ne_bot.mpr hfin
  have hmaps : Set.MapsTo σ (Set.range subEq) ({uIdx} ∪ Set.range vIdx) := by
    rintro _ ⟨a, rfl⟩
    have hne := hft (subEq a)
    rw [insertSubODESig_subEq S hsubEq] at hne
    by_cases h1 : σ (subEq a) = uIdx ∨ vIdx a = σ (subEq a)
    · rcases h1 with hu | hv
      · exact Or.inl hu
      · exact Or.inr ⟨a, hv⟩
    · by_cases h2 : ∃ b, vIdx b = σ (subEq a)
      · exact Or.inr h2
      · exfalso; simp [h1, h2] at hne
  refine ⟨hmaps, ?_⟩
  let E : Finset ι := Finset.univ.image subEq
  let V : Finset ι := Finset.univ.image vIdx
  let Img : Finset ι := E.image σ
  have hcard_E : E.card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ hsubEq, Finset.card_univ]
  have hcard_V : V.card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ hvIdx, Finset.card_univ]
  have hcard_Img : Img.card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ σ.injective, hcard_E]
  have hu_not_V : uIdx ∉ V := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩; exact hvu a ha
  have hImg_sub : Img ⊆ insert uIdx V := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
    rcases hmaps ⟨a, rfl⟩ with hu | ⟨b, hb⟩
    · exact hu ▸ Finset.mem_insert_self uIdx V
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
  have hex_f : ∃ f : κ → ι, Function.Injective f ∧ Finset.univ.image f = Img ∧
      ∀ a, f a = uIdx ∨ f a = vIdx a := by
    by_cases hu : uIdx ∈ Img
    · have hnot_sub : ¬ V ⊆ Img.erase uIdx := by
        intro hsub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu, hcard_Img, hcard_V] at hle
        rcases hoff with ⟨a₀, _⟩
        have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨a₀⟩
        omega
      obtain ⟨y, hyV, hy_not⟩ := Finset.not_subset.mp hnot_sub
      rcases Finset.mem_image.mp hyV with ⟨b₀, _, rfl⟩
      have hb₀_not : vIdx b₀ ∉ Img := fun hm ↦
        hy_not (Finset.mem_erase.mpr ⟨hvu b₀, hm⟩)
      let f : κ → ι := fun a ↦ if a = b₀ then uIdx else vIdx a
      have hf_inj : Function.Injective f := by
        intro a₁ a₂ heq; dsimp only [f] at heq
        by_cases h1 : a₁ = b₀ <;> by_cases h2 : a₂ = b₀ <;> simp only [h1, h2, ↓reduceIte] at heq
        · exact h1.trans h2.symm
        · exact False.elim (hvu a₂ heq.symm)
        · exact False.elim (hvu a₁ heq)
        · exact hvIdx heq
      have hcard_UV : ((insert uIdx V).erase (vIdx b₀)).card = Fintype.card κ := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hyV),
          Finset.card_insert_of_notMem hu_not_V, hcard_V, Nat.add_sub_cancel]
      have hImg_eq : Img = (insert uIdx V).erase (vIdx b₀) :=
        Finset.eq_of_subset_of_card_le
          (fun z hz ↦ Finset.mem_erase.mpr ⟨fun hzv ↦ hb₀_not (hzv ▸ hz), hImg_sub hz⟩)
          (by rw [hcard_UV, hcard_Img])
      have hf_eq : Finset.univ.image f = (insert uIdx V).erase (vIdx b₀) := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
        · rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
          by_cases hab : a = b₀
          · subst hab; simp [f, (hvu a).symm]
          · simp only [f, hab, ↓reduceIte]
            exact Finset.mem_erase.mpr ⟨fun hzv ↦ hab (hvIdx hzv),
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem vIdx (Finset.mem_univ a))⟩
        · rw [hcard_UV, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      exact ⟨f, hf_inj, hf_eq.trans hImg_eq.symm,
        fun a ↦ by by_cases hab : a = b₀ <;> simp [f, hab]⟩
    · have hImg_V : Img ⊆ V := fun z hz ↦ by
        rcases Finset.mem_insert.mp (hImg_sub hz) with rfl | hzV
        · exact False.elim (hu hz)
        · exact hzV
      have hV_eq : Img = V := Finset.eq_of_subset_of_card_le hImg_V (by rw [hcard_V, hcard_Img])
      exact ⟨vIdx, hvIdx, hV_eq.symm, fun _ ↦ Or.inr rfl⟩
  rcases hex_f with ⟨f, hf_inj, hf_img, hf_or⟩
  let τFun : ι → ι := fun i ↦ if hex : ∃ a, subEq a = i then f (Classical.choose hex) else σ i
  have hτ_sub : ∀ a, τFun (subEq a) = f a := fun a ↦ by
    have hex : ∃ b, subEq b = subEq a := ⟨a, rfl⟩
    simp only [τFun, dite_eq_left_of_eq_true (eq_true hex), hsubEq (Classical.choose_spec hex)]
  have hτ_out : ∀ i ∉ Set.range subEq, τFun i = σ i := fun i hi ↦
    dite_eq_right_of_eq_false (eq_false hi)
  have hτ_inj : Function.Injective τFun := by
    intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ Set.range subEq <;> by_cases h2 : i₂ ∈ Set.range subEq
    · rcases h1 with ⟨a₁, rfl⟩; rcases h2 with ⟨a₂, rfl⟩
      rw [hτ_sub, hτ_sub] at heq; exact congrArg subEq (hf_inj heq)
    · rcases h1 with ⟨a₁, rfl⟩
      rw [hτ_sub, hτ_out i₂ h2] at heq
      have hmem : σ i₂ ∈ Img := by
        rw [← hf_img, ← heq]; exact Finset.mem_image_of_mem f (Finset.mem_univ a₁)
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hσk⟩
      rcases Finset.mem_image.mp hk with ⟨b, _, rfl⟩
      exact False.elim (h2 ⟨b, (σ.injective hσk).symm ▸ rfl⟩)
    · rcases h2 with ⟨a₂, rfl⟩
      rw [hτ_out i₁ h1, hτ_sub] at heq
      have hmem : σ i₁ ∈ Img := by
        rw [← hf_img, heq]; exact Finset.mem_image_of_mem f (Finset.mem_univ a₂)
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hσk⟩
      rcases Finset.mem_image.mp hk with ⟨b, _, rfl⟩
      exact False.elim (h1 ⟨b, σ.injective hσk⟩)
    · rw [hτ_out i₁ h1, hτ_out i₂ h2] at heq; exact σ.injective heq
  let τ : Equiv.Perm ι := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨τ, hτ_out, fun a ↦ ?_, ?_⟩
  · change τFun (subEq a) = uIdx ∨ τFun (subEq a) = vIdx a
    rw [hτ_sub]; exact hf_or a
  · let Sbar := insertSubODESig S subEq uIdx vIdx
    let Sstar := diffMultiSig (subODEIndicator subEq) S
    have hval_Sbar : ∀ i, ∃ z : ℤ, (z : WithBot ℤ) = Sbar i (σ i) :=
      fun i ↦ WithBot.ne_bot_iff_exists.mp (hft i)
    choose zSbar hzSbar using hval_Sbar
    have hτ_or : ∀ a, τ (subEq a) = uIdx ∨ vIdx a = τ (subEq a) := fun a ↦ by
      change τFun (subEq a) = uIdx ∨ vIdx a = τFun (subEq a)
      rw [hτ_sub]; exact (hf_or a).imp id Eq.symm
    have hSstar_ne : ∀ i, Sstar i (τ i) ≠ ⊥ := by
      intro i
      by_cases hi : i ∈ Set.range subEq
      · rcases hi with ⟨a, rfl⟩
        have h1 : Sstar (subEq a) (τ (subEq a)) = 1 := by
          dsimp only [Sstar]; rw [diffMultiSig_subEq_apply hS_sub]; simp [hτ_or a]
        rw [h1]; exact WithBot.coe_ne_bot
      · have heq_τ : τ i = σ i := hτ_out i hi
        dsimp only [Sstar]
        rw [heq_τ, diffMultiSig_apply, subODEIndicator_of_notMem_range hi, Nat.cast_zero,
          WithBot.coe_zero, add_zero, ← insertSubODESig_of_notMem_range S uIdx vIdx hi]
        exact hft i
    choose zSstar hzSstar using fun i ↦ WithBot.ne_bot_iff_exists.mp (hSstar_ne i)
    have hsum_eq : ∀ (M : Matrix ι ι (WithBot ℤ)) (π : Equiv.Perm ι) (z : ι → ℤ),
        (∀ i, (z i : WithBot ℤ) = M i (π i)) →
          transversalVal M π = ((∑ i, z i : ℤ) : WithBot ℤ) := by
      intro M π z hz; rw [transversalVal_def]
      have hcoe : ∀ s : Finset ι, ∑ i ∈ s, ((z i : ℤ) : WithBot ℤ) =
          ((∑ i ∈ s, z i : ℤ) : WithBot ℤ) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, WithBot.coe_add]
      rw [← hcoe Finset.univ]; exact Finset.sum_congr rfl fun i _ ↦ (hz i).symm
    rw [hsum_eq Sbar σ zSbar hzSbar, hsum_eq Sstar τ zSstar hzSstar, WithBot.coe_lt_coe]
    rcases hoff with ⟨a₀, ha₀u, ha₀v⟩
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨subEq a₀, Finset.mem_univ _, ?_⟩
    · by_cases hi : i ∈ Set.range subEq
      · rcases hi with ⟨a, rfl⟩
        have h1 : (zSstar (subEq a) : WithBot ℤ) = 1 := by
          rw [hzSstar]; dsimp only [Sstar]; rw [diffMultiSig_subEq_apply hS_sub]; simp [hτ_or a]
        have hle : (zSbar (subEq a) : WithBot ℤ) ≤ 1 := by
          rw [hzSbar]; dsimp only [Sbar]; rw [insertSubODESig_subEq S hsubEq]
          split_ifs <;> simp
        exact WithBot.coe_le_coe.mp (hle.trans_eq h1.symm)
      · have heq_τ : τ i = σ i := hτ_out i hi
        have heq_w : (zSbar i : WithBot ℤ) = (zSstar i : WithBot ℤ) := by
          rw [hzSbar, hzSstar]; dsimp only [Sbar, Sstar]
          rw [heq_τ, diffMultiSig_apply, subODEIndicator_of_notMem_range hi, Nat.cast_zero,
            WithBot.coe_zero, add_zero, insertSubODESig_of_notMem_range S uIdx vIdx hi]
        exact (WithBot.coe_inj.mp heq_w).le
    · have h1 : (zSstar (subEq a₀) : WithBot ℤ) = 1 := by
        rw [hzSstar]; dsimp only [Sstar]; rw [diffMultiSig_subEq_apply hS_sub]; simp [hτ_or a₀]
      have h0 : (zSbar (subEq a₀) : WithBot ℤ) = 0 := by
        have hzb := hzSbar (subEq a₀); dsimp only [Sbar] at hzb
        rw [insertSubODESig_subEq S hsubEq] at hzb
        have hnot1 : ¬ (σ (subEq a₀) = uIdx ∨ vIdx a₀ = σ (subEq a₀)) := by
          rintro (hu | hv) <;> [exact ha₀u hu; exact ha₀v hv.symm]
        rcases hmaps ⟨a₀, rfl⟩ with hu | ⟨b, hb⟩
        · exact False.elim (ha₀u hu)
        · have hex_b : ∃ b, vIdx b = σ (subEq a₀) := ⟨b, hb⟩
          simpa [hnot1, hex_b] using hzb
      have hz1 : zSstar (subEq a₀) = 1 := WithBot.coe_inj.mp h1
      have hz0 : zSbar (subEq a₀) = 0 := WithBot.coe_inj.mp h0
      omega

/-- Structural value identity `sigVal Σ̄ = sigVal Σ* = sigVal Σ + Fintype.card κ`. -/
theorem sigVal_insertSubODESig
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥) :
    sigVal (insertSubODESig S subEq uIdx vIdx) =
      sigVal (diffMultiSig (subODEIndicator subEq) S) ∧
    sigVal (insertSubODESig S subEq uIdx vIdx) =
      sigVal S + ((Fintype.card κ : ℤ) : WithBot ℤ) := by
  have heq : sigVal (insertSubODESig S subEq uIdx vIdx) =
      sigVal (diffMultiSig (subODEIndicator subEq) S) := by
    apply le_antisymm
    · refine Finset.sup_le fun σ _ ↦ ?_
      by_cases hbot : transversalVal (insertSubODESig S subEq uIdx vIdx) σ = ⊥
      · rw [hbot]; exact bot_le
      · by_cases hoff : ∃ a : κ, σ (subEq a) ≠ uIdx ∧ σ (subEq a) ≠ vIdx a
        · obtain ⟨_, τ, _, _, hlt⟩ :=
            exists_perm_gt_of_offDiag_insertSubODESig hsubEq hvIdx hvu hS_sub hbot hoff
          exact hlt.le.trans (transversalVal_le_sigVal _ τ)
        · push Not at hoff
          have htv : transversalVal (insertSubODESig S subEq uIdx vIdx) σ =
              transversalVal (diffMultiSig (subODEIndicator subEq) S) σ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ Set.range subEq
            · rcases hi with ⟨a, rfl⟩
              have hor : σ (subEq a) = uIdx ∨ vIdx a = σ (subEq a) := by
                by_cases hu : σ (subEq a) = uIdx
                · exact Or.inl hu
                · exact Or.inr (hoff a hu).symm
              rw [insertSubODESig_subEq S hsubEq, diffMultiSig_subEq_apply hS_sub]
              simp [hor]
            · rw [insertSubODESig_of_notMem_range S uIdx vIdx hi, diffMultiSig_apply,
                subODEIndicator_of_notMem_range hi, Nat.cast_zero, WithBot.coe_zero, add_zero]
          rw [htv]; exact transversalVal_le_sigVal _ σ
    · refine Finset.sup_le fun σ _ ↦ ?_
      exact (Finset.sum_le_sum fun i _ ↦
        diffMultiSig_le_insertSubODESig hsubEq hS_sub i (σ i)).trans
        (transversalVal_le_sigVal _ σ)
  refine ⟨heq, ?_⟩
  rw [heq, sigVal_diffMultiSig, sum_subODEIndicator hsubEq]

/-- Every HVT `σ` of `insertSubODESig S subEq uIdx vIdx` maps each `subEq a` to `uIdx` or
`vIdx a`. -/
theorem subEq_eq_uIdx_or_vIdx_of_isHighestValTransversal
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    {σ : Equiv.Perm ι} (hσ : IsHighestValTransversal (insertSubODESig S subEq uIdx vIdx) σ)
    (a : κ) : σ (subEq a) = uIdx ∨ σ (subEq a) = vIdx a := by
  by_contra hnot
  push Not at hnot
  obtain ⟨_, τ, _, _, hlt⟩ :=
    exists_perm_gt_of_offDiag_insertSubODESig hsubEq hvIdx hvu hS_sub hσ.1 ⟨a, hnot⟩
  have hle := (hlt.trans_le (transversalVal_le_sigVal _ τ)).trans_eq
    (sigVal_insertSubODESig hsubEq hvIdx hvu hS_sub).1.symm
  exact lt_irrefl _ (hσ.2 ▸ hle)

/-- `Σ̄`, `Σ*`, and `Σ` share the exact same set of highest-value transversals. -/
theorem isHighestValTransversal_insertSubODESig_iff
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    (σ : Equiv.Perm ι) :
    (IsHighestValTransversal (insertSubODESig S subEq uIdx vIdx) σ ↔
      IsHighestValTransversal (diffMultiSig (subODEIndicator subEq) S) σ) ∧
    (IsHighestValTransversal (insertSubODESig S subEq uIdx vIdx) σ ↔
      IsHighestValTransversal S σ) := by
  have hsig := (sigVal_insertSubODESig hsubEq hvIdx hvu hS_sub).1
  have htv_eq_of_on : (∀ a, σ (subEq a) = uIdx ∨ σ (subEq a) = vIdx a) →
      transversalVal (insertSubODESig S subEq uIdx vIdx) σ =
        transversalVal (diffMultiSig (subODEIndicator subEq) S) σ := fun hon ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ Set.range subEq
    · rcases hi with ⟨a, rfl⟩
      have hor : σ (subEq a) = uIdx ∨ vIdx a = σ (subEq a) := (hon a).imp id Eq.symm
      rw [insertSubODESig_subEq S hsubEq, diffMultiSig_subEq_apply hS_sub]
      simp [hor]
    · rw [insertSubODESig_of_notMem_range S uIdx vIdx hi, diffMultiSig_apply,
        subODEIndicator_of_notMem_range hi, Nat.cast_zero, WithBot.coe_zero, add_zero]
  have hiff1 : IsHighestValTransversal (insertSubODESig S subEq uIdx vIdx) σ ↔
      IsHighestValTransversal (diffMultiSig (subODEIndicator subEq) S) σ := by
    constructor
    · intro hσ
      have htv := htv_eq_of_on
        (subEq_eq_uIdx_or_vIdx_of_isHighestValTransversal hsubEq hvIdx hvu hS_sub hσ)
      exact ⟨htv ▸ hσ.1, htv.symm.trans (hσ.2.trans hsig)⟩
    · intro hσ
      have hft := hσ.isFiniteTransversal
      have hon : ∀ a, σ (subEq a) = uIdx ∨ σ (subEq a) = vIdx a := fun a ↦ by
        have hne := hft (subEq a)
        rw [diffMultiSig_subEq_apply hS_sub] at hne
        by_cases hor : σ (subEq a) = uIdx ∨ vIdx a = σ (subEq a)
        · exact hor.imp id Eq.symm
        · exfalso; simp [hor] at hne
      have htv := htv_eq_of_on hon
      exact ⟨htv.symm ▸ hσ.1, htv.trans (hσ.2.trans hsig.symm)⟩
  exact ⟨hiff1, hiff1.trans (isHighestValTransversal_diffMultiSig_iff _ S σ)⟩

/-- Entrywise Jacobian equality between `insertSubODEDAE` and `diffMultiDAE` along any solution
point `(t, X)` whenever `(c*, d*)` is feasible for `insertSubODESig` and satisfies
`∀ a b, a ≠ b → 1 ≤ d* (vIdx b) - c* (subEq a)` (which holds unconditionally when `[Subsingleton κ]`
or when all `c* (subEq a)` are equal). -/
theorem systemJacobian_insertSubODEDAE_eq_diffMultiDAE [NontriviallyNormedField 𝕜]
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} (hF : HasSignatureBound F S)
    {subEq : κ → ι} (hsubEq : Function.Injective subEq) {uIdx : ι} {vIdx : κ → ι}
    (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    {g : κ → 𝕜 → 𝕜} {h : κ → 𝕜 → (κ → 𝕜) → 𝕜} {D : Set 𝕜}
    (hF_sub : ∀ a s Y, F (subEq a) s Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    {cStar dStar : ι → ℤ}
    (hfeas : IsFeasibleOffsets (insertSubODESig S subEq uIdx vIdx) cStar dStar)
    (hoff : ∀ a b, a ≠ b → 1 ≤ dStar (vIdx b) - cStar (subEq a))
    {t : 𝕜} {X : ι → ℕ → 𝕜} (huD : X uIdx 0 ∈ D)
    (hX : ∀ a, X (vIdx a) 0 = g a (X uIdx 0)) :
    systemJacobian (insertSubODEDAE F subEq uIdx vIdx h) cStar dStar t X =
      systemJacobian (diffMultiDAE (subODEIndicator subEq) F) cStar dStar t X := by
  classical
  have hSbar := hasSignatureBound_insertSubODEDAE hF hsubEq uIdx hvIdx hvu h
  have hSstar := hF.diffMultiDAE (subODEIndicator subEq)
  ext i j
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    by_cases hj1 : j = uIdx ∨ vIdx a = j
    · have hle_bar := hfeas.entry_le (subEq a) j
      rw [insertSubODESig_subEq S hsubEq] at hle_bar
      simp only [hj1, ↓reduceIte] at hle_bar
      rcases lt_or_eq_of_le hle_bar with hlt | heq
      · have hlt_bar : insertSubODESig S subEq uIdx vIdx (subEq a) j <
            ((dStar j - cStar (subEq a) : ℤ) : WithBot ℤ) := by
          rw [insertSubODESig_subEq S hsubEq]; simpa [hj1] using hlt
        have hlt_star : diffMultiSig (subODEIndicator subEq) S (subEq a) j <
            ((dStar j - cStar (subEq a) : ℤ) : WithBot ℤ) := by
          rw [diffMultiSig_subEq_apply hS_sub]; simpa [hj1] using hlt
        rw [systemJacobian_eq_zero_of_lt hSbar hlt_bar,
          systemJacobian_eq_zero_of_lt hSstar hlt_star]
      · have heq_z : dStar j - cStar (subEq a) = 1 := WithBot.coe_inj.mp heq.symm
        rw [systemJacobian_apply, systemJacobian_apply, heq_z]
        simp only [zero_le_one, ↓reduceIte, Int.toNat_one,
          diffMultiDAE_subODEIndicator_eq hsubEq hvu hF_sub]
        rcases hj1 with hj | hj <;> subst j
        · have hf1 : (fun w ↦ insertSubODEDAE F subEq uIdx vIdx h (subEq a) t
              (updateJet X uIdx 1 w)) =
              fun w ↦ X (vIdx a) 1 - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * w := by
            ext w; rw [insertSubODEDAE_subEq F hsubEq, updateJet_ne_var (hvu a),
              updateJet_ne_ord zero_ne_one, updateJet_apply_self]
            congr 3; ext b; exact updateJet_ne_var (hvu b) X 1 0 w
          have hf2 : (fun w ↦ diffSubODEDAE F subEq uIdx vIdx g (subEq a) t
              (updateJet X uIdx 1 w)) =
              fun w ↦ X (vIdx a) 1 - deriv (g a) (X uIdx 0) * w := by
            ext w; rw [diffSubODEDAE_subEq F hsubEq, updateJet_ne_var (hvu a),
              updateJet_ne_ord zero_ne_one, updateJet_apply_self]
          have hder_eq : h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) = deriv (g a) (X uIdx 0) := by
            rw [funext hX, (hg a (X uIdx 0) huD).deriv]
          rw [partialJet_def, partialJet_def, hf1, hf2, hder_eq]
        · have hf1 : (fun w ↦ insertSubODEDAE F subEq uIdx vIdx h (subEq a) t
              (updateJet X (vIdx a) 1 w)) =
              fun w ↦ w - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1 := by
            ext w; rw [insertSubODEDAE_subEq F hsubEq, updateJet_apply_self,
              updateJet_ne_var (hvu a).symm, updateJet_ne_var (hvu a).symm]
            congr 3; ext b
            by_cases hb : b = a
            · subst hb; exact updateJet_ne_ord zero_ne_one X _ w
            · exact updateJet_ne_var (fun he ↦ hb (hvIdx he)) X 1 0 w
          have hf2 : (fun w ↦ diffSubODEDAE F subEq uIdx vIdx g (subEq a) t
              (updateJet X (vIdx a) 1 w)) =
              fun w ↦ w - deriv (g a) (X uIdx 0) * X uIdx 1 := by
            ext w; rw [diffSubODEDAE_subEq F hsubEq, updateJet_apply_self,
              updateJet_ne_var (hvu a).symm, updateJet_ne_var (hvu a).symm]
          rw [partialJet_def, partialJet_def, hf1, hf2]
          have hd1 := (hasDerivAt_id' (X (vIdx a) 1)).sub_const
            (h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1)
          have hd2 := (hasDerivAt_id' (X (vIdx a) 1)).sub_const
            (deriv (g a) (X uIdx 0) * X uIdx 1)
          rw [hd1.deriv, hd2.deriv]
    · have hlt_star : diffMultiSig (subODEIndicator subEq) S (subEq a) j <
          ((dStar j - cStar (subEq a) : ℤ) : WithBot ℤ) := by
        rw [diffMultiSig_subEq_apply hS_sub]; simp [hj1]
      have hlt_bar : insertSubODESig S subEq uIdx vIdx (subEq a) j <
          ((dStar j - cStar (subEq a) : ℤ) : WithBot ℤ) := by
        rw [insertSubODESig_subEq S hsubEq]
        by_cases hjb : ∃ b, vIdx b = j
        · rcases hjb with ⟨b, rfl⟩
          have hba : b ≠ a := fun hba ↦ hj1 (Or.inr (congrArg vIdx hba.symm))
          simp only [hj1, ↓reduceIte, exists_apply_eq_apply]
          exact WithBot.coe_lt_coe.mpr (by have := hoff a b hba.symm; omega)
        · simp [hj1, hjb]
      rw [systemJacobian_eq_zero_of_lt hSbar hlt_bar,
        systemJacobian_eq_zero_of_lt hSstar hlt_star]
  · have hrow_eq : insertSubODEDAE F subEq uIdx vIdx h i =
        diffMultiDAE (subODEIndicator subEq) F i := by
      ext s Y
      rw [insertSubODEDAE_of_notMem_range F uIdx vIdx h hi, diffMultiDAE_apply,
        subODEIndicator_of_notMem_range hi, Function.iterate_zero_apply]
    simp only [systemJacobian_apply, hrow_eq]

/-- Unconditional entrywise Jacobian equality in the scalar case `[Subsingleton κ]` (`m = 1`) for
every feasible offset pair `(c*, d*)` of `diffMultiSig`. -/
theorem systemJacobian_insertSubODEDAE_eq_of_subsingleton [NontriviallyNormedField 𝕜]
    [Subsingleton κ] {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    {g : κ → 𝕜 → 𝕜} {h : κ → 𝕜 → (κ → 𝕜) → 𝕜} {D : Set 𝕜}
    (hF_sub : ∀ a s Y, F (subEq a) s Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    {cStar dStar : ι → ℤ}
    (hfeas : IsFeasibleOffsets (diffMultiSig (subODEIndicator subEq) S) cStar dStar)
    {t : 𝕜} {X : ι → ℕ → 𝕜} (huD : X uIdx 0 ∈ D)
    (hX : ∀ a, X (vIdx a) 0 = g a (X uIdx 0)) :
    systemJacobian (insertSubODEDAE F subEq uIdx vIdx h) cStar dStar t X =
      systemJacobian (diffMultiDAE (subODEIndicator subEq) F) cStar dStar t X := by
  rw [← insertSubODESig_eq_diffMultiSig_of_subsingleton hsubEq hS_sub] at hfeas
  exact systemJacobian_insertSubODEDAE_eq_diffMultiDAE hF hsubEq hvIdx hvu hF_sub hS_sub hg hfeas
    (fun a b hab ↦ False.elim (hab (Subsingleton.elim a b))) huD hX

end SignatureFintype

/-! ### Explicit offset adjustment, determinant invariance, and `S`-amenability -/

section OffsetAdjustmentAndAmenability

variable {𝕜 ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Adjusted equation-offset vector `c̃` lifting each `c* (subEq a)` with `τ (subEq a) = vIdx a` to
`max (c* (subEq a)) (d* uIdx - 2)`. -/
def adjustSubODEOffsetsC (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι) (τ : Equiv.Perm ι)
    (cStar dStar : ι → ℤ) (i : ι) : ℤ :=
  if ∃ a, subEq a = i ∧ τ (subEq a) = vIdx a then max (cStar i) (dStar uIdx - 2) else cStar i
theorem adjustSubODEOffsetsC_def (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι) (τ : Equiv.Perm ι)
    (cStar dStar : ι → ℤ) (i : ι) :
    adjustSubODEOffsetsC subEq uIdx vIdx τ cStar dStar i =
      if ∃ a, subEq a = i ∧ τ (subEq a) = vIdx a then max (cStar i) (dStar uIdx - 2)
      else cStar i := by rfl

/-- Adjusted variable-offset vector `d̃` lifting each `d* (vIdx a)` with `τ (subEq a) = vIdx a` to
`max (d* (vIdx a)) (d* uIdx - 1)`. -/
def adjustSubODEOffsetsD (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι) (τ : Equiv.Perm ι)
    (dStar : ι → ℤ) (j : ι) : ℤ :=
  if ∃ a, vIdx a = j ∧ τ (subEq a) = vIdx a then max (dStar j) (dStar uIdx - 1) else dStar j
theorem adjustSubODEOffsetsD_def (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι) (τ : Equiv.Perm ι)
    (dStar : ι → ℤ) (j : ι) :
    adjustSubODEOffsetsD subEq uIdx vIdx τ dStar j =
      if ∃ a, vIdx a = j ∧ τ (subEq a) = vIdx a then max (dStar j) (dStar uIdx - 1)
      else dStar j := by rfl

/-- Normalized adjusted offset pair `(c̄, d̄)` for `insertSubODESig`. -/
def adjustSubODEOffsets [Fintype ι] [Nonempty ι] (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι)
    (τ : Equiv.Perm ι) (cStar dStar : ι → ℤ) : (ι → ℤ) × (ι → ℤ) :=
  normalizeOffsets (adjustSubODEOffsetsC subEq uIdx vIdx τ cStar dStar)
    (adjustSubODEOffsetsD subEq uIdx vIdx τ dStar)
theorem adjustSubODEOffsets_def [Fintype ι] [Nonempty ι] (subEq : κ → ι) (uIdx : ι)
    (vIdx : κ → ι) (τ : Equiv.Perm ι) (cStar dStar : ι → ℤ) :
    adjustSubODEOffsets subEq uIdx vIdx τ cStar dStar =
      normalizeOffsets (adjustSubODEOffsetsC subEq uIdx vIdx τ cStar dStar)
        (adjustSubODEOffsetsD subEq uIdx vIdx τ dStar) := by rfl

variable [Fintype ι]

/-- Given any tight offset pair `(c*, d*)` and HVT `τ` of `diffMultiSig (subODEIndicator subEq) S`,
the adjusted pair `(adjustSubODEOffsetsC ..., adjustSubODEOffsetsD ...)` is tight for
`insertSubODESig S subEq uIdx vIdx`. -/
theorem isTightOffsets_adjustSubODEOffsets_raw
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    {τ : Equiv.Perm ι}
    (hτ : IsHighestValTransversal (diffMultiSig (subODEIndicator subEq) S) τ)
    {cStar dStar : ι → ℤ}
    (ht : IsTightOffsets (diffMultiSig (subODEIndicator subEq) S) cStar dStar) :
    IsTightOffsets (insertSubODESig S subEq uIdx vIdx)
      (adjustSubODEOffsetsC subEq uIdx vIdx τ cStar dStar)
      (adjustSubODEOffsetsD subEq uIdx vIdx τ dStar) := by
  let cT := adjustSubODEOffsetsC subEq uIdx vIdx τ cStar dStar
  let dT := adjustSubODEOffsetsD subEq uIdx vIdx τ dStar
  have hslack := (isTightOffsets_and_isHighestValTransversal_iff ht.1 hτ).mp ht
  have hτ_bar : IsHighestValTransversal (insertSubODESig S subEq uIdx vIdx) τ :=
    (isHighestValTransversal_insertSubODESig_iff hsubEq hvIdx hvu hS_sub τ).1.mpr hτ
  have hτ_or : ∀ a, τ (subEq a) = uIdx ∨ τ (subEq a) = vIdx a :=
    subEq_eq_uIdx_or_vIdx_of_isHighestValTransversal hsubEq hvIdx hvu hS_sub hτ_bar
  have hc_le_d : ∀ j, dStar j ≤ dT j := fun j ↦ by
    dsimp only [dT, adjustSubODEOffsetsD]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have hd_u : dT uIdx = dStar uIdx := by
    dsimp only [dT, adjustSubODEOffsetsD]
    exact ite_eq_right_iff.mpr fun ⟨a, ha, _⟩ ↦ False.elim (hvu a ha)
  have hc_sub_bound : ∀ a, cT (subEq a) ≤ dStar uIdx - 1 := fun a ↦ by
    have hle_u := ht.1.entry_le (subEq a) uIdx
    rw [diffMultiSig_subEq_apply hS_sub] at hle_u
    simp only [true_or, ↓reduceIte] at hle_u
    have hc_u : cStar (subEq a) ≤ dStar uIdx - 1 := by
      have := WithBot.coe_le_coe.mp hle_u; omega
    dsimp only [cT, adjustSubODEOffsetsC]
    split_ifs <;> omega
  have hd_v_bound : ∀ b, dStar uIdx - 1 ≤ dT (vIdx b) := fun b ↦ by
    dsimp only [dT, adjustSubODEOffsetsD]
    by_cases hb : τ (subEq b) = vIdx b
    · have hex : ∃ c, vIdx c = vIdx b ∧ τ (subEq c) = vIdx c := ⟨b, rfl, hb⟩
      simp only [hex, ↓reduceIte]; exact le_max_right _ _
    · have hbu : τ (subEq b) = uIdx := (hτ_or b).resolve_right hb
      have h_eq := hslack (subEq b)
      rw [hbu, diffMultiSig_subEq_apply hS_sub] at h_eq
      simp only [true_or, ↓reduceIte] at h_eq
      have hcu : dStar uIdx - cStar (subEq b) = 1 := WithBot.coe_inj.mp h_eq.symm
      have hvb := ht.1.entry_le (subEq b) (vIdx b)
      rw [diffMultiSig_subEq_apply hS_sub] at hvb
      simp only [or_true, ↓reduceIte] at hvb
      have hvb_z := WithBot.coe_le_coe.mp hvb
      split_ifs <;> omega
  have hfeas : IsFeasibleOffsets (insertSubODESig S subEq uIdx vIdx) cT dT := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [cT, adjustSubODEOffsetsC]
      have h0 := ht.1.nonneg_c i; split_ifs <;> omega
    · by_cases hi : i ∈ Set.range subEq
      · rcases hi with ⟨a, rfl⟩
        rw [insertSubODESig_subEq S hsubEq]
        by_cases hj1 : j = uIdx ∨ vIdx a = j
        · simp only [hj1, ↓reduceIte]
          rcases hj1 with rfl | rfl
          · rw [hd_u]; exact WithBot.coe_le_coe.mpr (by have := hc_sub_bound a; omega)
          · by_cases ha : τ (subEq a) = vIdx a
            · have hex_c : ∃ c, subEq c = subEq a ∧ τ (subEq c) = vIdx c := ⟨a, rfl, ha⟩
              have hex_d : ∃ c, vIdx c = vIdx a ∧ τ (subEq c) = vIdx c := ⟨a, rfl, ha⟩
              have h_eq := hslack (subEq a)
              rw [ha, diffMultiSig_subEq_apply hS_sub] at h_eq
              simp only [or_true, ↓reduceIte] at h_eq
              have hdv : dStar (vIdx a) - cStar (subEq a) = 1 := WithBot.coe_inj.mp h_eq.symm
              dsimp only [cT, dT, adjustSubODEOffsetsC, adjustSubODEOffsetsD]
              simp only [hex_c, hex_d, ↓reduceIte]
              exact WithBot.coe_le_coe.mpr (by omega)
            · have hex_c : ¬ ∃ c, subEq c = subEq a ∧ τ (subEq c) = vIdx c := by
                rintro ⟨c, hc, hτc⟩; exact ha (hsubEq hc ▸ hτc)
              have hc_eq : cT (subEq a) = cStar (subEq a) := by
                dsimp only [cT, adjustSubODEOffsetsC]; simp [hex_c]
              have hle := ht.1.entry_le (subEq a) (vIdx a)
              rw [diffMultiSig_subEq_apply hS_sub] at hle
              simp only [or_true, ↓reduceIte] at hle
              have hle_z := WithBot.coe_le_coe.mp hle
              have hd_ge := hc_le_d (vIdx a)
              exact WithBot.coe_le_coe.mpr (by omega)
        · by_cases hjb : ∃ b, vIdx b = j
          · rcases hjb with ⟨b, rfl⟩
            simp only [hj1, ↓reduceIte, exists_apply_eq_apply]
            exact WithBot.coe_le_coe.mpr
              (by have := hc_sub_bound a; have := hd_v_bound b; omega)
          · simp [hj1, hjb]
      · rw [insertSubODESig_of_notMem_range S uIdx vIdx hi]
        have hc_eq : cT i = cStar i := by
          dsimp only [cT, adjustSubODEOffsetsC]
          exact ite_eq_right_iff.mpr fun ⟨a, ha, _⟩ ↦ False.elim (hi ⟨a, ha⟩)
        have hle := ht.1.entry_le i j
        rw [diffMultiSig_apply, subODEIndicator_of_notMem_range hi, Nat.cast_zero,
          WithBot.coe_zero, add_zero] at hle
        exact hle.trans (WithBot.coe_le_coe.mpr (by have := hc_le_d j; omega))
  refine (isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas (σ := τ) fun i ↦ ?_).2
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    rcases hτ_or a with hau | hav
    · have hex_c : ¬ ∃ c, subEq c = subEq a ∧ τ (subEq c) = vIdx c := by
        rintro ⟨c, hc, hτc⟩; rw [hsubEq hc, hau] at hτc; exact hvu a hτc.symm
      have hc_eq : cT (subEq a) = cStar (subEq a) := by
        dsimp only [cT, adjustSubODEOffsetsC]; simp [hex_c]
      have h_eq := hslack (subEq a)
      rw [hau, diffMultiSig_subEq_apply hS_sub] at h_eq
      simp only [true_or, ↓reduceIte] at h_eq
      rw [hau, insertSubODESig_subEq S hsubEq, hd_u, hc_eq]
      simpa using h_eq
    · have hex_c : ∃ c, subEq c = subEq a ∧ τ (subEq c) = vIdx c := ⟨a, rfl, hav⟩
      have hex_d : ∃ c, vIdx c = vIdx a ∧ τ (subEq c) = vIdx c := ⟨a, rfl, hav⟩
      have h_eq := hslack (subEq a)
      rw [hav, diffMultiSig_subEq_apply hS_sub] at h_eq
      simp only [or_true, ↓reduceIte] at h_eq
      have hdv : dStar (vIdx a) - cStar (subEq a) = 1 := WithBot.coe_inj.mp h_eq.symm
      rw [hav, insertSubODESig_subEq S hsubEq]
      dsimp only [cT, dT, adjustSubODEOffsetsC, adjustSubODEOffsetsD]
      simp only [or_true, ↓reduceIte, hex_c, hex_d]
      rw [← WithBot.coe_one]; exact congrArg _ (by omega)
  · have hc_eq : cT i = cStar i := by
      dsimp only [cT, adjustSubODEOffsetsC]
      exact ite_eq_right_iff.mpr fun ⟨a, ha, _⟩ ↦ False.elim (hi ⟨a, ha⟩)
    have hd_eq : dT (τ i) = dStar (τ i) := by
      dsimp only [dT, adjustSubODEOffsetsD]
      exact ite_eq_right_iff.mpr fun ⟨a, ha, hτa⟩ ↦
        False.elim (hi ⟨a, τ.injective (hτa.trans ha)⟩)
    have h_eq := hslack i
    rw [diffMultiSig_apply, subODEIndicator_of_notMem_range hi, Nat.cast_zero,
      WithBot.coe_zero, add_zero] at h_eq
    rw [insertSubODESig_of_notMem_range S uIdx vIdx hi, hd_eq, hc_eq, h_eq]

/-- When `[Nonempty ι]`, `adjustSubODEOffsets` produces a normalized, tight offset pair `(c̄, d̄)`
for `insertSubODESig S subEq uIdx vIdx`. -/
theorem isTightOffsets_adjustSubODEOffsets [Nonempty ι]
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    {τ : Equiv.Perm ι}
    (hτ : IsHighestValTransversal (diffMultiSig (subODEIndicator subEq) S) τ)
    {cStar dStar : ι → ℤ}
    (ht : IsTightOffsets (diffMultiSig (subODEIndicator subEq) S) cStar dStar) :
    IsNormalizedOffsets (adjustSubODEOffsets subEq uIdx vIdx τ cStar dStar).1 ∧
      IsTightOffsets (insertSubODESig S subEq uIdx vIdx)
        (adjustSubODEOffsets subEq uIdx vIdx τ cStar dStar).1
        (adjustSubODEOffsets subEq uIdx vIdx τ cStar dStar).2 :=
  ⟨isNormalizedOffsets_normalizeOffsets_fst _ _,
    (isTightOffsets_adjustSubODEOffsets_raw hsubEq hvIdx hvu hS_sub hτ ht).normalizeOffsets⟩

private lemma det_eq_sum_row_perm [CommRing 𝕜] (M : Matrix ι ι 𝕜) :
    M.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M i (σ i) := by
  rw [Matrix.det_apply]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))
    fun σ : Equiv.Perm ι ↦ Equiv.Perm.sign σ • ∏ i, M (σ i) i).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change Equiv.Perm.sign σ⁻¹ • ∏ i, M (σ⁻¹ i) i = Equiv.Perm.sign σ • ∏ i, M i (σ i)
  rw [Equiv.Perm.sign_inv]; congr 1
  exact (Equiv.prod_comp σ fun i ↦ M (σ⁻¹ i) i).symm.trans
    (Finset.prod_congr rfl fun _ _ ↦ by simp)

/-- **System Jacobian determinant invariance under vector sub-ODE insertion.** For any tight offset
pair `(c, d)` of `S` and any tight offset pair `(c̄, d̄)` of `insertSubODESig S subEq uIdx vIdx`
(including `adjustSubODEOffsets`), the determinants of `systemJacobian` for `insertSubODEDAE` and
`F` coincide at every solution point `(t, X)` where `X uIdx 0 ∈ D` and
`∀ a, X (vIdx a) 0 = g a (X uIdx 0)`. -/
theorem det_systemJacobian_insertSubODEDAE_eq [NontriviallyNormedField 𝕜]
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} (hF : HasSignatureBound F S)
    {subEq : κ → ι} (hsubEq : Function.Injective subEq) {uIdx : ι} {vIdx : κ → ι}
    (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    {g : κ → 𝕜 → 𝕜} {h : κ → 𝕜 → (κ → 𝕜) → 𝕜} {D : Set 𝕜}
    (hF_sub : ∀ a s Y, F (subEq a) s Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    {c d cBar dBar : ι → ℤ} (ht : IsTightOffsets S c d)
    (htBar : IsTightOffsets (insertSubODESig S subEq uIdx vIdx) cBar dBar)
    {t : 𝕜} {X : ι → ℕ → 𝕜} (huD : X uIdx 0 ∈ D)
    (hX : ∀ a, X (vIdx a) 0 = g a (X uIdx 0)) :
    (systemJacobian (insertSubODEDAE F subEq uIdx vIdx h) cBar dBar t X).det =
      (systemJacobian F c d t X).det := by
  classical
  let k := subODEIndicator subEq
  let cStar : ι → ℤ := fun i ↦ (c i + 1) - (k i : ℤ)
  let dStar : ι → ℤ := fun j ↦ d j + 1
  have hk_le : ∀ i, (k i : ℤ) ≤ c i + 1 := fun i ↦ by
    have h0 := ht.1.nonneg_c i; have h1 := subODEIndicator_le_one subEq i; dsimp only [k]; omega
  have htStar : IsTightOffsets (diffMultiSig k S) cStar dStar :=
    (ht.add_const zero_le_one).diffMultiSig hk_le
  have hjac_star : systemJacobian (diffMultiDAE k F) cStar dStar t X =
      systemJacobian F c d t X :=
    (systemJacobian_diffMultiDAE hF (ht.1.add_const zero_le_one) hk_le t X).trans
      (systemJacobian_add_const F c d 1 t X)
  rw [← hjac_star, det_eq_sum_row_perm, det_eq_sum_row_perm]
  have hSbar := hasSignatureBound_insertSubODEDAE hF hsubEq uIdx hvIdx hvu h
  have hSstar := hF.diffMultiDAE k
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : IsHighestValTransversal (insertSubODESig S subEq uIdx vIdx) σ
  · have hσ_star : IsHighestValTransversal (diffMultiSig k S) σ :=
      (isHighestValTransversal_insertSubODESig_iff hsubEq hvIdx hvu hS_sub σ).1.mp hσ
    have h_eq_bar := (isTightOffsets_and_isHighestValTransversal_iff htBar.1 hσ).mp htBar
    have h_eq_star := (isTightOffsets_and_isHighestValTransversal_iff htStar.1 hσ_star).mp htStar
    have hon := subEq_eq_uIdx_or_vIdx_of_isHighestValTransversal hsubEq hvIdx hvu hS_sub hσ
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [systemJacobian_eq_partialJet_of_eq hSbar (h_eq_bar i),
      systemJacobian_eq_partialJet_of_eq hSstar (h_eq_star i)]
    by_cases hi : i ∈ Set.range subEq
    · rcases hi with ⟨a, rfl⟩
      have hor : σ (subEq a) = uIdx ∨ vIdx a = σ (subEq a) := (hon a).imp id Eq.symm
      have hb1 : dBar (σ (subEq a)) - cBar (subEq a) = 1 := by
        have h1 := h_eq_bar (subEq a)
        rw [insertSubODESig_subEq S hsubEq] at h1
        simp only [hor, ↓reduceIte] at h1
        exact WithBot.coe_inj.mp h1.symm
      have hs1 : dStar (σ (subEq a)) - cStar (subEq a) = 1 := by
        have h1 := h_eq_star (subEq a)
        rw [diffMultiSig_subEq_apply hS_sub] at h1
        simp only [hor, ↓reduceIte] at h1
        exact WithBot.coe_inj.mp h1.symm
      rw [hb1, hs1, Int.toNat_one, show diffMultiDAE k F = diffSubODEDAE F subEq uIdx vIdx g from
        diffMultiDAE_subODEIndicator_eq hsubEq hvu hF_sub]
      rcases hon a with hσu | hσv
      · rw [hσu]
        have hf1 : (fun w ↦ insertSubODEDAE F subEq uIdx vIdx h (subEq a) t
            (updateJet X uIdx 1 w)) =
            fun w ↦ X (vIdx a) 1 - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * w := by
          ext w; rw [insertSubODEDAE_subEq F hsubEq, updateJet_ne_var (hvu a),
            updateJet_ne_ord zero_ne_one, updateJet_apply_self]
          congr 3; ext b; exact updateJet_ne_var (hvu b) X 1 0 w
        have hf2 : (fun w ↦ diffSubODEDAE F subEq uIdx vIdx g (subEq a) t
            (updateJet X uIdx 1 w)) =
            fun w ↦ X (vIdx a) 1 - deriv (g a) (X uIdx 0) * w := by
          ext w; rw [diffSubODEDAE_subEq F hsubEq, updateJet_ne_var (hvu a),
            updateJet_ne_ord zero_ne_one, updateJet_apply_self]
        rw [partialJet_def, partialJet_def, hf1, hf2, funext hX, (hg a (X uIdx 0) huD).deriv]
      · rw [hσv]
        have hf1 : (fun w ↦ insertSubODEDAE F subEq uIdx vIdx h (subEq a) t
            (updateJet X (vIdx a) 1 w)) =
            fun w ↦ w - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1 := by
          ext w; rw [insertSubODEDAE_subEq F hsubEq, updateJet_apply_self,
            updateJet_ne_var (hvu a).symm, updateJet_ne_var (hvu a).symm]
          congr 3; ext b
          by_cases hb : b = a
          · subst hb; exact updateJet_ne_ord zero_ne_one X _ w
          · exact updateJet_ne_var (fun he ↦ hb (hvIdx he)) X 1 0 w
        have hf2 : (fun w ↦ diffSubODEDAE F subEq uIdx vIdx g (subEq a) t
            (updateJet X (vIdx a) 1 w)) =
            fun w ↦ w - deriv (g a) (X uIdx 0) * X uIdx 1 := by
          ext w; rw [diffSubODEDAE_subEq F hsubEq, updateJet_apply_self,
            updateJet_ne_var (hvu a).symm, updateJet_ne_var (hvu a).symm]
        rw [partialJet_def, partialJet_def, hf1, hf2]
        have hd1 := (hasDerivAt_id' (X (vIdx a) 1)).sub_const
          (h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1)
        have hd2 := (hasDerivAt_id' (X (vIdx a) 1)).sub_const
          (deriv (g a) (X uIdx 0) * X uIdx 1)
        rw [hd1.deriv, hd2.deriv]
    · have hS_eq : insertSubODESig S subEq uIdx vIdx i (σ i) = diffMultiSig k S i (σ i) := by
        dsimp only [k]
        rw [insertSubODESig_of_notMem_range S uIdx vIdx hi, diffMultiSig_apply,
          subODEIndicator_of_notMem_range hi, Nat.cast_zero, WithBot.coe_zero, add_zero]
      have hd_eq : dBar (σ i) - cBar i = dStar (σ i) - cStar i :=
        WithBot.coe_inj.mp ((h_eq_bar i).symm.trans (hS_eq.trans (h_eq_star i)))
      have hrow_eq : insertSubODEDAE F subEq uIdx vIdx h i = diffMultiDAE k F i := by
        ext s Y; dsimp only [k]
        rw [insertSubODEDAE_of_notMem_range F uIdx vIdx h hi, diffMultiDAE_apply,
          subODEIndicator_of_notMem_range hi, Function.iterate_zero_apply]
      rw [hd_eq, hrow_eq]
  · have hσ_star : ¬ IsHighestValTransversal (diffMultiSig k S) σ := fun hs ↦
      hσ ((isHighestValTransversal_insertSubODESig_iff hsubEq hvIdx hvu hS_sub σ).1.mpr hs)
    have hnot_bar : ¬ ∀ i, insertSubODESig S subEq uIdx vIdx i (σ i) =
        ((dBar (σ i) - cBar i : ℤ) : WithBot ℤ) := fun hall ↦
      hσ (isHighestValTransversal_and_isTightOffsets_of_forall_eq htBar.1 hall).1
    have hnot_star : ¬ ∀ i, diffMultiSig k S i (σ i) =
        ((dStar (σ i) - cStar i : ℤ) : WithBot ℤ) := fun hall ↦
      hσ_star (isHighestValTransversal_and_isTightOffsets_of_forall_eq htStar.1 hall).1
    push Not at hnot_bar hnot_star
    rcases hnot_bar with ⟨i₁, hi₁⟩
    rcases hnot_star with ⟨i₂, hi₂⟩
    have hz1 : ∏ i, systemJacobian (insertSubODEDAE F subEq uIdx vIdx h) cBar dBar t X i (σ i) =
        0 := Finset.prod_eq_zero (Finset.mem_univ i₁)
      (systemJacobian_eq_zero_of_lt hSbar (lt_of_le_of_ne (htBar.1.entry_le i₁ (σ i₁)) hi₁) t X)
    have hz2 : ∏ i, systemJacobian (diffMultiDAE k F) cStar dStar t X i (σ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₂)
        (systemJacobian_eq_zero_of_lt hSstar
          (lt_of_le_of_ne (htStar.1.entry_le i₂ (σ i₂)) hi₂) t X)
    rw [hz1, hz2]

/-- **Unconditional preservation of `S`-amenability under vector sub-ODE insertion.** For any
finite system index `ι` and finite sub-ODE component index `κ`, if `(F, S)` is `S`-amenable at a
solution point `(t, X)` where `X uIdx 0 ∈ D` and `∀ a, X (vIdx a) 0 = g a (X uIdx 0)` and `g`
generates `h` on `D`, then
`(insertSubODEDAE F subEq uIdx vIdx h, insertSubODESig S subEq uIdx vIdx)` is `S`-amenable at
`(t, X)`. -/
theorem isSAmenableAt_insertSubODEDAE [NontriviallyNormedField 𝕜]
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    {subEq : κ → ι} (hsubEq : Function.Injective subEq) {uIdx : ι} {vIdx : κ → ι}
    (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    {g : κ → 𝕜 → 𝕜} {h : κ → 𝕜 → (κ → 𝕜) → 𝕜} {D : Set 𝕜}
    (hF_sub : ∀ a s Y, F (subEq a) s Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    {t : 𝕜} {X : ι → ℕ → 𝕜} (ham : IsSAmenableAt F S t X)
    (huD : X uIdx 0 ∈ D) (hX : ∀ a, X (vIdx a) 0 = g a (X uIdx 0)) :
    IsSAmenableAt (insertSubODEDAE F subEq uIdx vIdx h)
      (insertSubODESig S subEq uIdx vIdx) t X := by
  rcases ham with ⟨c, d, hF, ht, hdet⟩
  let k := subODEIndicator subEq
  have hk_le : ∀ i, (k i : ℤ) ≤ c i + 1 := fun i ↦ by
    have h0 := ht.1.nonneg_c i; have h1 := subODEIndicator_le_one subEq i; dsimp only [k]; omega
  have htStar : IsTightOffsets (diffMultiSig k S)
      (fun i ↦ (c i + 1) - (k i : ℤ)) (fun j ↦ d j + 1) :=
    (ht.add_const zero_le_one).diffMultiSig hk_le
  obtain ⟨τ, hτ⟩ := exists_isHighestValTransversal_of_sigVal_ne_bot htStar.sigVal_ne_bot
  have htBar := isTightOffsets_adjustSubODEOffsets_raw hsubEq hvIdx hvu hS_sub hτ htStar
  refine ⟨_, _, hasSignatureBound_insertSubODEDAE hF hsubEq uIdx hvIdx hvu h, htBar, ?_⟩
  rwa [det_systemJacobian_insertSubODEDAE_eq hF hsubEq hvIdx hvu hF_sub hS_sub hg ht htBar huD hX]

end OffsetAdjustmentAndAmenability

end Papers.arxiv_2503_21078
