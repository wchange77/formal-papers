module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Towards Weight Distribution-Aware Polar Codes", arXiv:2506.15467 (v1),
   https://arxiv.org/abs/2506.15467. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2506_15467.Weight15BaseCase
public import Papers.arxiv_2506_15467.Weight15Subspaces

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Enumeration of Weight-$1.5\,w_{\min}$ Codewords in Decreasing Monomial Codes

This module formalizes the closed-form enumeration formula `\eqref{eq:formula_15w}` from Section 2.2
of Rowshan and Drăgoi, "Towards Weight Distribution-Aware Polar Codes" (`arXiv:2506.15467v1`),
counting all codewords of Hamming weight $1.5\,w_{\min} = 3 \cdot 2^{m - r - 1}$ in a binary
decreasing monomial code $C(\mathcal{I})$ of maximum degree $r = \max_{f \in \mathcal{I}} |f|$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_15467.DualFlag`, `Papers.arxiv_2506_15467.natCard_dualFlag`,
  `Papers.arxiv_2506_15467.natCard_ltaOrbit_pair`: dual-flag parametrization and orbit sizes.
* `Papers.arxiv_2506_15467.mem_monomialCode_three_halves_iff`,
  `Papers.arxiv_2506_15467.weightDistribution_three_halves_monomialCode`,
  `Papers.arxiv_2506_15467.two_mul_weightDistribution_threeHalves_monomialCode`,
  `Papers.arxiv_2506_15467.weightDistribution_three_halves_eq_zero_of_lt_two`,
  `Papers.arxiv_2506_15467.weightDistribution_three_halves_eq_zero_of_lt_add_two`: main
  weight-$1.5\,w_{\min}$ characterization, unordered `Sym2` and ordered-pair enumeration theorems,
  and zero-weight boundary characterizations.
* `Papers.arxiv_2506_15467.weightDistribution_three_halves_reedMullerCode_two_four`,
  `Papers.arxiv_2506_15467.subcodeFourSet`,
  `Papers.arxiv_2506_15467.weightDistribution_three_halves_subcode_four`: concrete evaluations
  for $\mathcal{R}_2(2, 4)$ (`448`) and a $9$-generator non-Reed–Muller decreasing subcode (`64`).

## Source correspondence

* M. Rowshan and V.-F. Dragoi, "Towards Weight Distribution-Aware Polar Codes",
  `arXiv:2506.15467v1` (2025), Section 2.2, `\eqref{eq:formula_15w}` (`CodeDesign-ISIT2025.tex`,
  lines 473–484), citing Drăgoi–Rowshan–Yuan (2024), Definition 8.

## Formalization Notes

* In Section 2.2, Eq. (2) (`\eqref{eq:formula_15w}`, `CodeDesign-ISIT2025.tex` lines 478–484)
  writes $f, g \in \mathcal{I}_r$ with $h = \gcd(f, g) \in \mathcal{I}_{r-2}$ without specifying
  unordered pairs $\{f, g\}$: unordered pairs give $|W_{1.5 w_{\min}}(\mathcal{I})|$
  (`weightDistribution_three_halves_monomialCode`), while ordered pairs $(f, g)$ give
  $2\,|W_{1.5 w_{\min}}(\mathcal{I})|$ (`two_mul_weightDistribution_threeHalves_monomialCode`,
  e.g., $896 = 2 \cdot 448$ on $\mathcal{R}_2(2, 4)$). In addition, $2 \le r$ and $r + 2 \le m$ are
  required for weight-$1.5 w_{\min}$ codewords to exist, with complementary regimes handled by
  `weightDistribution_three_halves_eq_zero_of_lt_two` and
  `weightDistribution_three_halves_eq_zero_of_lt_add_two`.
-/

@[expose] public section

namespace Papers.arxiv_2506_15467

open Finset InformationTheory Matrix Submodule TauCeti
open AffineSubspace (vadd_mem_iff_mem_direction vsub_mem_direction
  vsub_right_mem_direction_iff_mem direction_mk' mem_mk' self_mem_mk')
open scoped BigOperators

noncomputable section

private abbrev F2Vec (m : ℕ) := Fin m → ZMod 2
private abbrev F2Word (m : ℕ) := F2Vec m → ZMod 2
private abbrev F2Sub (m : ℕ) := Submodule (ZMod 2) (F2Vec m)
private lemma zmod_two_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma dotProduct_vecMul_eq {m n : ℕ} (x : Fin m → ZMod 2)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    (x ᵥ* M) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  simp only [dotProduct, vecMul, mulVec, sum_mul, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-! ### 5. Dual-flag parametrization, normalization, factorization, and orbit size -/

section FlagAndBijection

private lemma agl_mulVecLin_inj {m : ℕ} (σ : affineGeneralLinearGroup m (ZMod 2)) :
    Function.Injective (aglLinearPartHom σ).val.mulVecLin := fun _ _ h ↦ by
  simpa [mulVecLin_apply, mulVec_mulVec] using congrArg ((aglLinearPartHom σ)⁻¹.val *ᵥ ·) h
private lemma map_gl_cancel {m : ℕ} (A : GL (Fin m) (ZMod 2)) (W : F2Sub m) :
    (W.map A.val.mulVecLin).map A⁻¹.val.mulVecLin = W := by
  rw [← Submodule.map_comp, show A⁻¹.val.mulVecLin.comp A.val.mulVecLin = LinearMap.id from
    LinearMap.ext fun _ ↦ by simp [mulVec_mulVec], Submodule.map_id]
private lemma disjoint_image_of_sdiff {m : ℕ} {h U : Finset (Fin m)} {ι : Fin 4 ↪o Fin m}
    (hι : ∀ a, ι a ∈ U \ h) (s : Finset (Fin 4)) : Disjoint h (s.image ι) :=
  disjoint_left.mpr fun _ _ hs ↦
    let ⟨a, _, ha⟩ := mem_image.mp hs; (mem_sdiff.mp (hι a)).2 (ha ▸ ‹_›)
private lemma aglOfBlock_upperTriangular_mem_lta {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (h0 : ∀ i j, j < i → A i j = 0) (h1 : ∀ i, A i i = 1) (ε : F2Vec m) :
    aglOfBlock (upperTriangularGL A h0 h1) ε ∈ lowerTriangularAffineSubgroup m :=
  mem_lowerTriangularAffineSubgroup_iff.mpr ⟨fun i j h ↦ by simp [upperTriangularGL_val, h0 i j h],
    fun i ↦ by simp [upperTriangularGL_val, h1 i]⟩
private noncomputable def pivotVec {m : ℕ} (W : F2Sub m) {c : Fin m}
    (hc : c ∈ trailingPivotFinset W) : F2Vec m :=
  (exists_trailingBasis_of_submodule W).choose ⟨c, hc⟩
private lemma pivotVec_spec {m : ℕ} (W : F2Sub m) {c : Fin m} (hc : c ∈ trailingPivotFinset W) :
    pivotVec W hc ∈ W ∧ (∀ j, c < j → pivotVec W hc j = 0) ∧ pivotVec W hc c = 1 ∧
      (∀ c' ∈ trailingPivotFinset W, c' ≠ c → pivotVec W hc c' = 0) :=
  have hs := (exists_trailingBasis_of_submodule W).choose_spec
  ⟨hs.1 ⟨c, hc⟩, hs.2.1 ⟨c, hc⟩, hs.2.2.1 ⟨c, hc⟩,
    fun c' hc' hne ↦ hs.2.2.2.1 ⟨c, hc⟩ ⟨c', hc'⟩ (mt (congrArg Subtype.val) hne)⟩
private lemma pivotVec_unique {m : ℕ} (W : F2Sub m) {c : Fin m} (hc : c ∈ trailingPivotFinset W)
    {u : F2Vec m} (huW : u ∈ W) (hu1 : ∀ j, c < j → u j = 0) (hu2 : u c = 1)
    (hu3 : ∀ c' ∈ trailingPivotFinset W, c' ≠ c → u c' = 0) : u = pivotVec W hc := by
  have hsp := pivotVec_spec W hc
  refine sub_eq_zero.mp (eq_zero_of_mem_eq_zero_on_pivots (sub_mem huW hsp.1) fun c' hc' ↦ ?_)
  rcases eq_or_ne c' c with rfl | hcc
  · simp [hu2, hsp.2.2.1]
  · simp [hu3 c' hc' hcc, hsp.2.2.2 c' hc' hcc]
private lemma span_pivotVec {m : ℕ} (W : F2Sub m) :
    span (ZMod 2) (Set.range fun c : trailingPivotFinset W ↦ pivotVec W c.2) = W :=
  (exists_trailingBasis_of_submodule W).choose_spec.2.2.2.2
private lemma trailingPivotFinset_sup_span {m : ℕ} {W : F2Sub m} {P S : Finset (Fin m)}
    (hP : trailingPivotFinset W = P) (hdisj : Disjoint P S) (v : S → F2Vec m)
    (hv1 : ∀ s j, s.1 < j → v s j = 0) (hv2 : ∀ s, v s s.1 = 1) :
    trailingPivotFinset (W ⊔ span (ZMod 2) (Set.range v)) = P ∪ S := by
  classical
  have hsub : P ∪ S ⊆ trailingPivotFinset (W ⊔ span (ZMod 2) (Set.range v)) := fun c hc ↦
    mem_trailingPivotFinset_iff.mpr <| (mem_union.mp hc).elim
      (fun hcP ↦ let hcW : c ∈ trailingPivotFinset W := hP ▸ hcP
        ⟨pivotVec W hcW, mem_sup_left (pivotVec_spec W hcW).1, (pivotVec_spec W hcW).2.1,
          by simp [(pivotVec_spec W hcW).2.2.1]⟩)
      (fun hcS ↦ ⟨v ⟨c, hcS⟩, mem_sup_right (subset_span ⟨(⟨c, hcS⟩ : S), rfl⟩),
        hv1 ⟨c, hcS⟩, by simp [hv2 ⟨c, hcS⟩]⟩)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (span (ZMod 2) (Set.range v))
  have h2 : Module.finrank (ZMod 2) (span (ZMod 2) (Set.range v)) ≤ S.card :=
    (finrank_span_le_card (Set.range v)).trans (by
      simpa [Set.toFinset_range] using (card_image_le (f := v) (s := univ)).trans (by simp))
  have hcard : (trailingPivotFinset (W ⊔ span (ZMod 2) (Set.range v))).card ≤ (P ∪ S).card := by
    rw [card_trailingPivotFinset, card_union_of_disjoint hdisj, ← hP, card_trailingPivotFinset]
    change Module.finrank (ZMod 2) ↥(W ⊔ span (ZMod 2) (Set.range v)) ≤
      Module.finrank (ZMod 2) ↥W + S.card; omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
private def bitVec {m : ℕ} (S : Finset (Fin m)) (t : Fin m)
    (β : {s : Fin m // s ∈ Iio t \ S} → ZMod 2) : F2Vec m :=
  fun j ↦ if j = t then 1 else if hj : j ∈ Iio t \ S then β ⟨j, hj⟩ else 0
private lemma bitVec_props {m : ℕ} (S : Finset (Fin m)) (t : Fin m)
    (β : {s : Fin m // s ∈ Iio t \ S} → ZMod 2) :
    (∀ j, t < j → bitVec S t β j = 0) ∧ bitVec S t β t = 1 ∧
      (∀ j ∈ S, j ≠ t → bitVec S t β j = 0) ∧ (∀ s, bitVec S t β s.1 = β s) :=
  ⟨fun _ hj ↦ by simp [bitVec, hj.ne', not_lt_of_gt hj], by simp [bitVec],
    fun _ hj hne ↦ by simp [bitVec, hne, hj],
    fun s ↦ by simp [bitVec, (mem_Iio.mp (mem_sdiff.mp s.2).1).ne, s.2]⟩
private lemma bitVec_eq_pivotVec {m : ℕ} {W : F2Sub m} {S : Finset (Fin m)}
    (hS : trailingPivotFinset W = S) {t : Fin m} (ht : t ∈ trailingPivotFinset W) :
    bitVec S t (fun s ↦ pivotVec W ht s.1) = pivotVec W ht := by
  ext j; rcases lt_trichotomy j t with hlt | rfl | hgt
  · by_cases hj : j ∈ S
    · rw [(bitVec_props S t _).2.2.1 j hj hlt.ne, (pivotVec_spec W ht).2.2.2 j (hS ▸ hj) hlt.ne]
    · simp [bitVec, hlt.ne, hlt, hj]
  · simp [bitVec, (pivotVec_spec W ht).2.2.1]
  · rw [(bitVec_props S t _).1 j hgt, (pivotVec_spec W ht).2.1 j hgt]

/-- Flag `(suppAffineSpan c, bigDual c)` normalized by `trailingPivotFinset` equal to `(h, U)`.
-/
@[ext] structure DualFlag {m : ℕ} (h U : Finset (Fin m)) where
  /-- Affine hull `suppAffineSpan c` of the support. -/
  hull : AffineSubspace (ZMod 2) (Fin m → ZMod 2)
  /-- Larger dual subspace `bigDual c`. -/
  big : Submodule (ZMod 2) (Fin m → ZMod 2)
  /-- Nonemptiness of the affine support hull. -/
  hull_nonempty : (hull : Set (Fin m → ZMod 2)).Nonempty
  /-- Trailing pivot coordinates of `(hull.direction)^⊥` equal `h`. -/
  pivots_small : trailingPivotFinset (Submodule.euclideanDual hull.direction) = h
  /-- Inclusion `(hull.direction)^⊥ ≤ big`. -/
  small_le_big : Submodule.euclideanDual hull.direction ≤ big
  /-- Trailing pivot coordinates of `big` equal `U`. -/
  pivots_big : trailingPivotFinset big = U

private abbrev FreeBitIdx {m : ℕ} (h : Finset (Fin m)) := Σ k : h, {s : Fin m // s ∈ Iio k.1 \ h}
private abbrev ExtBitIdx {m : ℕ} (h U : Finset (Fin m)) :=
  Σ t : (U \ h : Finset (Fin m)), {s : Fin m // s ∈ Iio t.1 \ U}
private def rawPt {m : ℕ} (h : Finset (Fin m)) (β : h → ZMod 2) : F2Vec m :=
  fun j ↦ if hj : j ∈ h then β ⟨j, hj⟩ else 0
private def sVec {m : ℕ} (h : Finset (Fin m)) (α : FreeBitIdx h → ZMod 2) (k : h) : F2Vec m :=
  bitVec h k.1 fun s ↦ α ⟨k, s⟩
private def eVec {m : ℕ} (h U : Finset (Fin m)) (γ : ExtBitIdx h U → ZMod 2)
    (t : (U \ h : Finset (Fin m))) : F2Vec m := bitVec U t.1 fun s ↦ γ ⟨t, s⟩
private def smallOf {m : ℕ} (h : Finset (Fin m)) (α : FreeBitIdx h → ZMod 2) : F2Sub m :=
  span (ZMod 2) (Set.range (sVec h α))
private def bigOf {m : ℕ} (h U : Finset (Fin m)) (α : FreeBitIdx h → ZMod 2)
    (γ : ExtBitIdx h U → ZMod 2) : F2Sub m := smallOf h α ⊔ span (ZMod 2) (Set.range (eVec h U γ))
private lemma smallOf_pivots {m : ℕ} (h : Finset (Fin m)) (α : FreeBitIdx h → ZMod 2) :
    trailingPivotFinset (smallOf h α) = h := by
  have h0 : trailingPivotFinset (⊥ : F2Sub m) = ∅ := by ext c; simp [mem_trailingPivotFinset_iff]
  simpa [smallOf, bot_sup_eq, empty_union] using trailingPivotFinset_sup_span h0
    (disjoint_empty_left _) (sVec h α) (fun k ↦ (bitVec_props h k.1 _).1)
    (fun k ↦ (bitVec_props h k.1 _).2.1)
private lemma bigOf_pivots {m : ℕ} {h U : Finset (Fin m)} (hsub : h ⊆ U)
    (α : FreeBitIdx h → ZMod 2) (γ : ExtBitIdx h U → ZMod 2) :
    trailingPivotFinset (bigOf h U α γ) = U := by
  have hres := trailingPivotFinset_sup_span (smallOf_pivots h α) disjoint_sdiff_self_right
    (eVec h U γ) (fun t ↦ (bitVec_props U t.1 _).1) (fun t ↦ (bitVec_props U t.1 _).2.1)
  rwa [union_sdiff_of_subset hsub] at hres
private lemma sVec_dot_rawPt {m : ℕ} (h : Finset (Fin m)) (α : FreeBitIdx h → ZMod 2)
    (β : h → ZMod 2) (k : h) : sVec h α k ⬝ᵥ rawPt h β = β k := by
  rw [dotProduct, Finset.sum_eq_single k.1 (fun j _ hjk ↦ by
    by_cases hj : j ∈ h <;> simp [sVec, rawPt, hj, (bitVec_props h k.1 _).2.2.1, hjk])
    (fun h1 ↦ absurd (mem_univ k.1) h1)]
  simp [sVec, (bitVec_props h k.1 _).2.1, rawPt, k.2]
private lemma mem_pivots_small {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) {k : Fin m}
    (hk : k ∈ h) : k ∈ trailingPivotFinset (euclideanDual df.hull.direction) :=
  df.pivots_small.symm ▸ hk
private lemma mem_pivots_big {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) {t : Fin m}
    (ht : t ∈ U) : t ∈ trailingPivotFinset df.big := df.pivots_big.symm ▸ ht
private lemma dualFlag_right_inv_aux {m : ℕ} {h U : Finset (Fin m)}
    (df : DualFlag h U) (β : h → ZMod 2) (α : FreeBitIdx h → ZMod 2)
    (γ : ExtBitIdx h U → ZMod 2)
    (hH : df.hull = AffineSubspace.mk' (rawPt h β) (euclideanDual (smallOf h α)))
    (hB : df.big = bigOf h U α γ) :
    (fun k ↦ pivotVec _ (mem_pivots_small df k.2) ⬝ᵥ df.hull_nonempty.some) = β ∧
      (fun p : FreeBitIdx h ↦ pivotVec _ (mem_pivots_small df p.1.2) p.2.1) = α ∧
      (fun p : ExtBitIdx h U ↦
        pivotVec df.big (mem_pivots_big df (mem_sdiff.mp p.1.2).1) p.2.1) = γ := by
  have hs1 : euclideanDual df.hull.direction = smallOf h α := by
    rw [hH, AffineSubspace.direction_mk', euclideanDual_euclideanDual]
  have hpv_w (k : h) : pivotVec _ (mem_pivots_small df k.2) = sVec h α k :=
    (pivotVec_unique _ _ (hs1 ▸ subset_span (Set.mem_range_self k)) (bitVec_props h k.1 _).1
      (bitVec_props h k.1 _).2.1 fun j hj ↦
        (bitVec_props h k.1 _).2.2.1 j (df.pivots_small ▸ hj)).symm
  have hpv_b (t : (U \ h : Finset (Fin m))) :
      pivotVec df.big (mem_pivots_big df (mem_sdiff.mp t.2).1) = eVec h U γ t :=
    (pivotVec_unique _ _ (hB ▸ mem_sup_right (subset_span (Set.mem_range_self t)))
      (bitVec_props U t.1 _).1 (bitVec_props U t.1 _).2.1 fun j hj ↦
        (bitVec_props U t.1 _).2.2.1 j (df.pivots_big ▸ hj)).symm
  refine ⟨funext fun k ↦ ?_, funext fun ⟨k, s⟩ ↦ ?_, funext fun ⟨t, s⟩ ↦ ?_⟩
  · have hx₀ : df.hull_nonempty.some ∈ AffineSubspace.mk' (rawPt h β)
        (Submodule.euclideanDual (smallOf h α)) := by rw [← hH]; exact df.hull_nonempty.some_mem
    rw [AffineSubspace.mem_mk', vsub_eq_sub, mem_euclideanDual] at hx₀
    have hd0 := hx₀ _ (subset_span (Set.mem_range_self k))
    rw [dotProduct_sub, sub_eq_zero, sVec_dot_rawPt] at hd0; rw [hpv_w k, hd0]
  · rw [hpv_w k]; exact (bitVec_props h k.1 _).2.2.2 s
  · rw [hpv_b t]; exact (bitVec_props U t.1 _).2.2.2 s
private noncomputable def dualFlagEquiv {m : ℕ} {h U : Finset (Fin m)} (hsub : h ⊆ U) :
    DualFlag h U ≃ (h → ZMod 2) × (FreeBitIdx h → ZMod 2) × (ExtBitIdx h U → ZMod 2) where
  toFun df :=
    (fun k ↦ pivotVec _ (mem_pivots_small df k.2) ⬝ᵥ df.hull_nonempty.some,
     fun ⟨k, s⟩ ↦ pivotVec _ (mem_pivots_small df k.2) s.1,
     fun ⟨t, s⟩ ↦ pivotVec df.big (mem_pivots_big df (mem_sdiff.mp t.2).1) s.1)
  invFun p :=
    { hull := AffineSubspace.mk' (rawPt h p.1) (Submodule.euclideanDual (smallOf h p.2.1))
      big := bigOf h U p.2.1 p.2.2, hull_nonempty := ⟨rawPt h p.1, AffineSubspace.self_mem_mk' _ _⟩
      pivots_small := by
        rw [AffineSubspace.direction_mk', euclideanDual_euclideanDual]; exact smallOf_pivots h p.2.1
      small_le_big := by
        rw [AffineSubspace.direction_mk', euclideanDual_euclideanDual]; exact le_sup_left
      pivots_big := bigOf_pivots hsub p.2.1 p.2.2 }
  left_inv df := by
    let W := Submodule.euclideanDual df.hull.direction
    let α : FreeBitIdx h → ZMod 2 := fun ⟨k, s⟩ ↦ pivotVec W (mem_pivots_small df k.2) s.1
    let γ : ExtBitIdx h U → ZMod 2 :=
      fun ⟨t, s⟩ ↦ pivotVec df.big (mem_pivots_big df (mem_sdiff.mp t.2).1) s.1
    let β : h → ZMod 2 := fun k ↦ pivotVec W (mem_pivots_small df k.2) ⬝ᵥ df.hull_nonempty.some
    have hs_eq (k : h) : sVec h α k = pivotVec W (mem_pivots_small df k.2) :=
      bitVec_eq_pivotVec df.pivots_small _
    have hW_s : smallOf h α = W := by
      rw [smallOf, show Set.range (sVec h α) =
        Set.range (fun c : trailingPivotFinset W ↦ pivotVec W c.2) from by
        ext v; exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, mem_pivots_small df k.2⟩, (hs_eq k).symm.trans hk⟩,
          fun ⟨k, hk⟩ ↦ ⟨⟨k.1, df.pivots_small ▸ k.2⟩,
            (hs_eq ⟨k.1, df.pivots_small ▸ k.2⟩).trans hk⟩⟩, span_pivotVec W]
    have hW_b : bigOf h U α γ = df.big := Submodule.eq_of_le_of_finrank_eq
      (sup_le (hW_s ▸ df.small_le_big) (span_le.mpr fun _ ⟨t, ht⟩ ↦ by
        dsimp only [eVec, γ] at ht
        rw [← ht, bitVec_eq_pivotVec df.pivots_big (mem_pivots_big df (mem_sdiff.mp t.2).1)]
        exact (pivotVec_spec df.big _).1))
      (by
        rw [← card_trailingPivotFinset, bigOf_pivots hsub, ← card_trailingPivotFinset,
          df.pivots_big])
    have hdir : df.hull.direction = euclideanDual (smallOf h α) := by
      rw [hW_s]; exact (euclideanDual_euclideanDual df.hull.direction).symm
    have hsub_pt : df.hull_nonempty.some - rawPt h β ∈ Submodule.euclideanDual (smallOf h α) := by
      rw [smallOf, mem_euclideanDual_span]; rintro _ ⟨k, rfl⟩
      rw [dotProduct_sub, sVec_dot_rawPt, hs_eq k]; simp [β]
    refine DualFlag.ext (by ext x; rw [AffineSubspace.mem_mk', vsub_eq_sub,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem df.hull_nonempty.some_mem, vsub_eq_sub,
      hdir, ← sub_add_sub_cancel x df.hull_nonempty.some (rawPt h β),
      Submodule.add_mem_iff_left _ hsub_pt]) hW_b
  right_inv p :=
    have h := dualFlag_right_inv_aux _ p.1 p.2.1 p.2.2 rfl rfl; Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- Exact cardinality of `DualFlag h U` for `h ⊆ U`. -/
theorem natCard_dualFlag {m : ℕ} {h U : Finset (Fin m)} (hsub : h ⊆ U) :
    Nat.card (DualFlag h U) =
      2 ^ (h.card + monomialFreedom h + ∑ t ∈ U \ h, (Finset.Iio t \ U).card) := by
  classical rw [Nat.card_congr (dualFlagEquiv hsub), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, Fintype.card_sigma, Fintype.card_sigma]
  simp_rw [Fintype.card_coe, Finset.sum_coe_sort h (fun k ↦ (Iio k \ h).card),
    Finset.sum_coe_sort (U \ h) (fun t ↦ (Iio t \ U).card), ← monomialFreedomAt_def,
    ← monomialFreedom_apply, ← pow_add, add_assoc]

private noncomputable def flagOutMat {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) :
    Matrix (Fin m) (Fin m) (ZMod 2) := by
  classical exact Matrix.of fun i j ↦
    if hj : j ∈ h then pivotVec _ (mem_pivots_small df hj) i
    else if hjU : j ∈ U then pivotVec df.big (mem_pivots_big df hjU) i else if i = j then 1 else 0
private lemma flagOutMat_tri {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) :
    (∀ i j : Fin m, j < i → flagOutMat df i j = 0) ∧ (∀ i : Fin m, flagOutMat df i i = 1) := by
  classical refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩ <;> simp only [flagOutMat, Matrix.of_apply]
  · split_ifs; exacts [(pivotVec_spec _ _).2.1 i hji, (pivotVec_spec _ _).2.1 i hji,
      absurd ‹_› hji.ne', rfl]
  · split_ifs; exacts [(pivotVec_spec _ _).2.2.1, (pivotVec_spec _ _).2.2.1, rfl]
private noncomputable def flagOut {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) :
    affineGeneralLinearGroup m (ZMod 2) :=
  let glB := upperTriangularGL (flagOutMat df) (flagOutMat_tri df).1 (flagOutMat_tri df).2
  aglOfBlock glB fun k ↦ if k ∈ h then (df.hull_nonempty.some ᵥ* glB.val) k + 1 else 0
private lemma flagOut_mem_lta {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) :
    flagOut df ∈ lowerTriangularAffineSubgroup m := aglOfBlock_upperTriangular_mem_lta _ _ _ _
private lemma flagOut_map_coordSpan {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) :
    (coordSpan h).map (aglLinearPartHom (flagOut df)).val.mulVecLin =
        Submodule.euclideanDual df.hull.direction ∧
      (coordSpan U).map (aglLinearPartHom (flagOut df)).val.mulVecLin = df.big := by
  classical let B := (aglLinearPartHom (flagOut df)).val
  have hcol (j : Fin m) : B *ᵥ (Pi.single j 1 : F2Vec m) = fun i ↦ flagOutMat df i j := by
    ext i; simp [B, flagOut, upperTriangularGL_val, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs_map : (coordSpan h).map B.mulVecLin = Submodule.euclideanDual df.hull.direction := by
    rw [← span_pivotVec (Submodule.euclideanDual df.hull.direction), coordSpan_def,
      Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Matrix.mulVecLin_apply, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hv⟩ ↦ ⟨j, mem_pivots_small df (mem_coe.mp hj), by
        rw [← hv, hcol j]; ext i; simp [flagOutMat, mem_coe.mp hj]⟩,
      fun ⟨j, hj, hv⟩ ↦ have hjh : j ∈ h := df.pivots_small ▸ hj
        ⟨Pi.single j 1, ⟨j, hjh, rfl⟩, by rw [← hv, hcol j]; ext i; simp [flagOutMat, hjh]⟩⟩
  have hb_le : (coordSpan U).map B.mulVecLin ≤ df.big := by
    rw [coordSpan_def, Submodule.map_span, span_le]; rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    rw [Matrix.mulVecLin_apply, hcol j]; by_cases hjh : j ∈ h
    · rw [show (fun i ↦ flagOutMat df i j) = pivotVec _ (mem_pivots_small df hjh) from
        funext fun _ ↦ by simp [flagOutMat, hjh]]; exact df.small_le_big (pivotVec_spec _ _).1
    · rw [show (fun i ↦ flagOutMat df i j) = pivotVec df.big (mem_pivots_big df (mem_coe.mp hj))
        from funext fun _ ↦ by simp [flagOutMat, hjh, mem_coe.mp hj]]; exact (pivotVec_spec _ _).1
  have hdim_big := card_trailingPivotFinset df.big; rw [df.pivots_big] at hdim_big
  exact ⟨hs_map, Submodule.eq_of_le_of_finrank_eq hb_le (by
    rw [(Submodule.equivMapOfInjective B.mulVecLin (agl_mulVecLin_inj _)
      (coordSpan U)).symm.finrank_eq, finrank_coordSpan, hdim_big])⟩
private lemma aglActVec_flagOut_mem_coordOneFlat_iff {m : ℕ} {h U : Finset (Fin m)}
    (df : DualFlag h U) (x : F2Vec m) :
    aglActVec (flagOut df) x ∈ coordOneFlat h ↔ x ∈ df.hull := by
  classical
  let glB := upperTriangularGL (flagOutMat df) (flagOutMat_tri df).1 (flagOutMat_tri df).2
  let p_hull := df.hull_nonempty.some
  have hcoord : aglActVec (flagOut df) x ∈ coordOneFlat h ↔
      (x - p_hull) ᵥ* glB.val ∈ (coordOneFlat h).direction := by
    rw [mem_coordOneFlat_iff, ← AffineSubspace.vadd_mem_iff_mem_direction _
      (show (1 : F2Vec m) ∈ coordOneFlat h from fun _ _ ↦ rfl), mem_coordOneFlat_iff]
    simp only [flagOut, aglActVec_ofBlock, glB, p_hull, vadd_eq_add, Pi.add_apply, Pi.one_apply,
      Matrix.sub_vecMul, Pi.sub_apply]
    refine forall₂_congr fun k hk ↦ ?_; simp only [hk, ↓reduceIte]
    rcases zmod_two_eq ((x ᵥ* glB.val) k) with ha | ha <;>
      rcases zmod_two_eq ((p_hull ᵥ* glB.val) k) with hb | hb <;> rw [ha, hb] <;> decide
  rw [hcoord, ← euclideanDual_coordSpan, mem_euclideanDual]
  have hs_map := (flagOut_map_coordSpan df).1
  rw [show (aglLinearPartHom (flagOut df)).val = glB.val by simp [flagOut, glB]] at hs_map
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem df.hull_nonempty.some_mem, vsub_eq_sub,
    ← euclideanDual_euclideanDual df.hull.direction, mem_euclideanDual, ← hs_map]
  simp only [Submodule.mem_map, mulVecLin_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun u _ ↦ by
    rw [dotProduct_comm u, dotProduct_vecMul_eq, dotProduct_comm (x - p_hull)]
private lemma flagOut_spec {m : ℕ} {h U : Finset (Fin m)} (df : DualFlag h U) {c : F2Word m} :
    (suppAffineSpan c = df.hull ∧ bigDual c = df.big) ↔
      (suppAffineSpan (aglFuncRep (ZMod 2) m (flagOut df)⁻¹ c) = coordOneFlat h ∧
        bigDual (aglFuncRep (ZMod 2) m (flagOut df)⁻¹ c) = coordSpan U) := by
  have hb :
      bigDual c = df.big ↔ bigDual (aglFuncRep (ZMod 2) m (flagOut df)⁻¹ c) = coordSpan U := by
    rw [bigDual_aglFuncRep, map_inv]
    refine ⟨fun hc ↦ by rw [hc, ← (flagOut_map_coordSpan df).2, map_gl_cancel], fun hc ↦ ?_⟩
    have h1 := congrArg (Submodule.map (aglLinearPartHom (flagOut df)).val.mulVecLin) hc
    have h2 := map_gl_cancel (aglLinearPartHom (flagOut df))⁻¹ (bigDual c)
    rw [inv_inv] at h2; rwa [h2, (flagOut_map_coordSpan df).2] at h1
  have hs : suppAffineSpan c = df.hull ↔
      suppAffineSpan (aglFuncRep (ZMod 2) m (flagOut df)⁻¹ c) = coordOneFlat h :=
    ⟨fun hc ↦ by ext x; rw [mem_suppAffineSpan_aglFuncRep, hc,
        ← aglActVec_flagOut_mem_coordOneFlat_iff df]; simp,
     fun hc ↦ by ext x; have hx := congrArg (aglActVec (flagOut df) x ∈ ·) hc
                 simp only [eq_iff_iff] at hx; rwa [mem_suppAffineSpan_aglFuncRep,
                   aglActVec_inv_apply, aglActVec_flagOut_mem_coordOneFlat_iff df] at hx⟩
  exact and_congr hs hb
private def embed4 {m : ℕ} (h : Finset (Fin m)) (ι : Fin 4 ↪o Fin m) (y : F2Vec 4) : F2Vec m :=
  fun j ↦ if j ∈ h then 1 else ∑ a : Fin 4, if ι a = j then y a else 0
private def liftWord {m : ℕ} (h : Finset (Fin m)) (ι : Fin 4 ↪o Fin m) (Q : F2Word 4) : F2Word m :=
  fun x ↦ monomialEval h x * Q fun a ↦ x (ι a)
private lemma embed4_eq_sum {m : ℕ} {h U : Finset (Fin m)} {ι : Fin 4 ↪o Fin m}
    (hι : ∀ a, ι a ∈ U \ h) (y : F2Vec 4) :
    embed4 h ι y = (∑ k ∈ h, Pi.single k 1) + ∑ a : Fin 4, y a • Pi.single (ι a) 1 := by
  ext j; simp only [embed4, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Finset.sum_ite_eq]; split_ifs with hj
  · rw [sum_eq_zero fun a _ ↦ by
      split_ifs with ha; exacts [absurd (ha ▸ hj) (mem_sdiff.mp (hι a)).2, mul_zero _], add_zero]
  · rw [zero_add]; exact sum_congr rfl fun a _ ↦ by
      by_cases ha : ι a = j <;> [simp [ha]; simp [ha, Ne.symm ha]]
private lemma embed4_props {m : ℕ} {h U : Finset (Fin m)} (hsub : h ⊆ U) {ι : Fin 4 ↪o Fin m}
    (hι : ∀ a, ι a ∈ U \ h) (y : F2Vec 4) :
    (∀ k ∈ h, embed4 h ι y k = 1) ∧ (∀ a : Fin 4, embed4 h ι y (ι a) = y a) ∧
      (∀ j ∉ U, embed4 h ι y j = 0) :=
  ⟨fun _ hk ↦ by simp [embed4, hk],
   fun a ↦ by simp [embed4, (mem_sdiff.mp (hι a)).2, ι.injective.eq_iff],
   fun j hj ↦ by
     simp only [embed4, show j ∉ h from fun hk ↦ hj (hsub hk), ↓reduceIte]
     exact sum_eq_zero fun a _ ↦ by
       split_ifs with he; exacts [absurd (he ▸ (mem_sdiff.mp (hι a)).1) hj, rfl]⟩
private lemma orderEmb_sdiff_range {m k : ℕ} {h U : Finset (Fin m)} (hk : (U \ h).card = k) :
    Set.range ((U \ h).orderEmbOfFin hk) = (U \ h : Set (Fin m)) :=
  (range_orderEmbOfFin (U \ h) hk).trans (coe_sdiff U h)
private lemma eq_liftWord_of_duals {m : ℕ} {h U : Finset (Fin m)} (hsub : h ⊆ U)
    {ι : Fin 4 ↪o Fin m} (hι : Set.range ι = (U \ h : Set (Fin m))) {c : F2Word m}
    (hs : suppAffineSpan c = coordOneFlat h) (hb : bigDual c = coordSpan U) :
    c = liftWord h ι fun y ↦ c (embed4 h ι y) := by
  ext x; have hι' (a) : ι a ∈ U \ h :=
    let ha : ι a ∈ (U \ h : Set (Fin m)) := hι ▸ Set.mem_range_self a; mem_sdiff.mpr ⟨ha.1, ha.2⟩
  by_cases hx : x ∈ coordOneFlat h
  · have hdiff : x - embed4 h ι (fun a ↦ x (ι a)) ∈ transStabSubmodule c := by
      rw [← euclideanDual_euclideanDual (transStabSubmodule c), ← bigDual_def, hb,
        euclideanDual_coordSpan, ← AffineSubspace.vadd_mem_iff_mem_direction _
          (show (1 : F2Vec m) ∈ coordOneFlat U from fun _ _ ↦ rfl), mem_coordOneFlat_iff]
      intro j hjU; have hp := embed4_props hsub hι' (fun a ↦ x (ι a))
      by_cases hjh : j ∈ h
      · simp [mem_coordOneFlat_iff.mp hx j hjh, hp.1 j hjh]
      · obtain ⟨a, rfl⟩ : j ∈ Set.range ι := by rw [hι]; exact ⟨hjU, hjh⟩
        simp [hp.2.1 a]
    rw [liftWord, monomialEval_apply, prod_eq_one (fun k hk ↦ mem_coordOneFlat_iff.mp hx k hk),
      one_mul]; simpa using mem_transStabSubmodule_iff.mp hdiff (embed4 h ι fun a ↦ x (ι a))
  · rw [liftWord, monomialEval_eq_flatIndicator_coordOneFlat, flatIndicator_of_notMem hx,
      zero_mul]; exact by_contra fun hnz ↦ hx (hs ▸ subset_suppAffineSpan hnz)
private lemma liftWord_eq_sum_monomialEval {m : ℕ} {h U : Finset (Fin m)} {ι : Fin 4 ↪o Fin m}
    (hι : ∀ a, ι a ∈ U \ h) (Q : F2Word 4) :
    liftWord h ι Q = ∑ T : Finset (Fin 4), monomialCoeff Q T • monomialEval (h ∪ T.image ι) := by
  ext x; conv_lhs => rw [liftWord, eq_sum_monomialCoeff_smul Q]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun T _ ↦ by
    simp only [monomialEval_apply, prod_union (disjoint_image_of_sdiff hι T),
      prod_image (fun _ _ _ _ he ↦ ι.injective he)]; ring
private lemma liftWord_mem_reedMuller_iff {m r : ℕ} {h U : Finset (Fin m)} (hh : h.card = r - 2)
    (hr : 2 ≤ r) {ι : Fin 4 ↪o Fin m} (hι : ∀ a, ι a ∈ U \ h) (Q : F2Word 4) :
    liftWord h ι Q ∈ reedMullerCode (ZMod 2) (r : ℤ) m ↔ Q ∈ reedMullerCode (ZMod 2) 2 4 := by
  rw [mem_reedMullerCode_iff_monomialCoeff, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    mem_reedMullerCode_iff_monomialCoeff]
  have hdisj := disjoint_image_of_sdiff hι
  have hcoeff (S : Finset (Fin m)) : monomialCoeff (liftWord h ι Q) S =
      ∑ T : Finset (Fin 4), if h ∪ T.image ι = S then monomialCoeff Q T else 0 := by
    rw [liftWord_eq_sum_monomialEval hι Q, monomialCoeff_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [monomialCoeff_smul, monomialCoeff_monomialEval]; split_ifs <;> simp
  have hinj : Function.Injective (fun T : Finset (Fin 4) ↦ h ∪ T.image ι) := fun T₁ T₂ heq ↦ by
    have hs := congrArg (· \ h) heq
    rw [union_sdiff_cancel_left (hdisj T₁), union_sdiff_cancel_left (hdisj T₂)] at hs
    ext a; simpa [ι.injective.eq_iff] using congrArg (ι a ∈ ·) hs
  refine ⟨fun hrm T hT ↦ ?_, fun hrm S hS ↦ ?_⟩
  · have hc := hrm (h ∪ T.image ι) (by
      rw [hcoeff, sum_eq_single T (fun _ _ hne ↦ by
        split_ifs with he; exacts [absurd (hinj he) hne, rfl]) (by simp)]; simpa using hT)
    rw [card_union_of_disjoint (hdisj T), card_image_of_injective T ι.injective, hh] at hc; omega
  · rw [hcoeff] at hS; obtain ⟨T, -, hTnz⟩ := exists_ne_zero_of_sum_ne_zero hS
    split_ifs at hTnz with heq
    · subst heq; rw [card_union_of_disjoint (hdisj T), card_image_of_injective T ι.injective, hh]
      have := hrm T hTnz; omega
    · exact absurd rfl hTnz
private lemma hammingNorm_liftWord {m : ℕ} {h U : Finset (Fin m)} (hsub : h ⊆ U)
    {ι : Fin 4 ↪o Fin m} (hι : Set.range ι = (U \ h : Set (Fin m))) (Q : F2Word 4) :
    hammingNorm (liftWord h ι Q) = hammingNorm Q * 2 ^ (m - U.card) := by
  have hι' (a) : ι a ∈ U \ h :=
    let ha : ι a ∈ (U \ h : Set (Fin m)) := hι ▸ Set.mem_range_self a; mem_sdiff.mpr ⟨ha.1, ha.2⟩
  let e : {x : F2Vec m // liftWord h ι Q x ≠ 0} ≃
      {y : F2Vec 4 // Q y ≠ 0} × (↥(univ \ U) → ZMod 2) :=
    { toFun := fun ⟨x, hx⟩ ↦
        (⟨fun a ↦ x (ι a), fun h0 ↦ hx (by simp [liftWord, h0])⟩, fun j ↦ x j.1)
      invFun := fun ⟨⟨y, hy⟩, z⟩ ↦
        ⟨fun j ↦ embed4 h ι y j + if hj : j ∉ U then z ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩ else 0,
          by have hp := embed4_props hsub hι' y
             rw [liftWord, monomialEval_apply,
               prod_eq_one (fun k hk ↦ by simp [hp.1 k hk, hsub hk]), one_mul,
               show (fun a ↦ _) = y from funext fun a ↦ by
                 simp [hp.2.1 a, (mem_sdiff.mp (hι' a)).1]]; exact hy⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun j ↦ by
        have hp := embed4_props hsub hι' (fun a ↦ x (ι a))
        by_cases hjh : j ∈ h
        · have hxj := by_contra fun hk0 ↦ hx <| by
            rw [liftWord, monomialEval_apply, prod_eq_zero hjh ((zmod_two_eq _).resolve_right hk0),
              zero_mul]
          simp [hp.1 j hjh, hsub hjh, hxj]
        · by_cases hjU : j ∈ U
          · obtain ⟨a, rfl⟩ : j ∈ Set.range ι := by rw [hι]; exact ⟨hjU, hjh⟩
            simp [hp.2.1 a, hjU]
          · simp [hp.2.2 j hjU, hjU]
      right_inv := fun ⟨⟨y, _⟩, z⟩ ↦ by
        have hp := embed4_props hsub hι' y
        exact Prod.ext (Subtype.ext <| funext fun a ↦ by simp [hp.2.1 a, (mem_sdiff.mp (hι' a)).1])
          (funext fun j ↦ by simp [hp.2.2 j.1 (mem_sdiff.mp j.2).2, (mem_sdiff.mp j.2).2]) }
  rw [hammingNorm, hammingNorm, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    card_sdiff, inter_univ, card_univ, Fintype.card_fin]
private noncomputable def liftRawMat4 {m : ℕ} (ι : Fin 4 ↪o Fin m)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2) := by
  classical exact Matrix.of fun i j ↦
    if hi : ∃ a, ι a = i then if hj : ∃ b, ι b = j then M hi.choose hj.choose else 0
    else if i = j then 1 else 0
private lemma liftRawMat4_tri {m : ℕ} (ι : Fin 4 ↪o Fin m) {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hM0 : ∀ a b : Fin 4, b < a → M a b = 0) (hM1 : ∀ a : Fin 4, M a a = 1) :
    (∀ i j : Fin m, j < i → liftRawMat4 ι M i j = 0) ∧
      (∀ i : Fin m, liftRawMat4 ι M i i = 1) := by
  classical refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩ <;> simp only [liftRawMat4, Matrix.of_apply]
  · split_ifs with hi hj hij
    exacts [hM0 _ _ (ι.lt_iff_lt.mp (hj.choose_spec.symm ▸ hi.choose_spec.symm ▸ hji)),
      rfl, absurd hij hji.ne', rfl]
  · split_ifs with hi; exacts [hM1 hi.choose, rfl]
private lemma liftRawMat4_col_not_range {m : ℕ} (ι : Fin 4 ↪o Fin m)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) {i j : Fin m} (hj : j ∉ Set.range ι) :
    liftRawMat4 ι M i j = if i = j then 1 else 0 := by
  classical have hn : ¬ ∃ b, ι b = j := hj
  by_cases hi : ∃ a, ι a = i <;> by_cases hij : i = j <;> simp [liftRawMat4, hn, hi, hij]
private lemma liftRawMat4_row_not_range {m : ℕ} (ι : Fin 4 ↪o Fin m)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) {i j : Fin m} (hi : i ∉ Set.range ι) :
    liftRawMat4 ι M i j = if i = j then 1 else 0 := by
  classical have hn : ¬ ∃ a, ι a = i := hi; simp [liftRawMat4, hn]
private lemma liftRawMat4_apply_emb {m : ℕ} (ι : Fin 4 ↪o Fin m)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4) : liftRawMat4 ι M (ι a) (ι b) = M a b := by
  classical simp only [liftRawMat4, Matrix.of_apply, show ∃ x, ι x = ι a from ⟨a, rfl⟩,
    show ∃ x, ι x = ι b from ⟨b, rfl⟩, ↓reduceDIte]
  exact congrArg₂ M (ι.injective (Exists.choose_spec (⟨a, rfl⟩ : ∃ x, ι x = ι a)))
    (ι.injective (Exists.choose_spec (⟨b, rfl⟩ : ∃ x, ι x = ι b)))
private noncomputable def liftLTA4 {m : ℕ} (ι : Fin 4 ↪o Fin m)
    {τ : affineGeneralLinearGroup 4 (ZMod 2)} (hτ : τ ∈ lowerTriangularAffineSubgroup 4) :
    affineGeneralLinearGroup m (ZMod 2) :=
  let h := mem_lowerTriangularAffineSubgroup_iff.mp hτ
  let htri := liftRawMat4_tri ι h.1 h.2
  aglOfBlock (upperTriangularGL (liftRawMat4 ι (aglLinearPartHom τ).val) htri.1 htri.2)
    fun j ↦ ∑ b : Fin 4, if j = ι b then aglTranslationVec τ b else 0
private lemma aglActVec_liftLTA4 {m : ℕ} {h U : Finset (Fin m)} {ι : Fin 4 ↪o Fin m}
    (hι : ∀ a, ι a ∈ U \ h) {τ : affineGeneralLinearGroup 4 (ZMod 2)}
    (hτ : τ ∈ lowerTriangularAffineSubgroup 4) (x : F2Vec m) :
    (∀ k ∈ h, aglActVec (liftLTA4 ι hτ) x k = x k) ∧
      (∀ b : Fin 4, aglActVec (liftLTA4 ι hτ) x (ι b) = aglActVec τ (fun a ↦ x (ι a)) b) := by
  refine ⟨fun k hk ↦ ?_, fun b ↦ ?_⟩
  · have hnk : k ∉ Set.range ι := fun ⟨a, ha⟩ ↦ (mem_sdiff.mp (hι a)).2 (ha ▸ hk)
    simp only [aglActVec_def, liftLTA4, aglLinearPartHom_ofBlock, aglTranslationVec_ofBlock,
      upperTriangularGL_val, Pi.add_apply, vecMul, dotProduct, liftRawMat4_col_not_range ι _ hnk,
      show ∀ b : Fin 4, k ≠ ι b from fun b hb ↦ hnk ⟨b, hb.symm⟩, ↓reduceIte, sum_const_zero,
      add_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ]
  · simp only [aglActVec_def, liftLTA4, aglLinearPartHom_ofBlock, aglTranslationVec_ofBlock,
      upperTriangularGL_val, Pi.add_apply, vecMul, dotProduct]
    rw [show (∑ b' : Fin 4, if ι b = ι b' then aglTranslationVec τ b' else 0) =
        aglTranslationVec τ b from by simp [ι.injective.eq_iff],
      ← sum_subset (subset_univ (univ.image ι)) (fun i _ hi ↦ by
        have hnot : i ∉ Set.range ι := fun ⟨a, ha⟩ ↦ hi (ha ▸ mem_image_of_mem ι (mem_univ a))
        simp [liftRawMat4_row_not_range ι _ hnot, show i ≠ ι b from fun he ↦ hnot ⟨b, he.symm⟩]),
      sum_image (fun _ _ _ _ he ↦ ι.injective he)]
    congr 1; exact sum_congr rfl fun a _ ↦ by rw [liftRawMat4_apply_emb]
private lemma aglFuncRep_liftLTA4_liftWord {m : ℕ} {h U : Finset (Fin m)} {ι : Fin 4 ↪o Fin m}
    (hι : ∀ a, ι a ∈ U \ h) {τ : affineGeneralLinearGroup 4 (ZMod 2)}
    (hτ : τ ∈ lowerTriangularAffineSubgroup 4) (Q : F2Word 4) :
    aglFuncRep (ZMod 2) m (liftLTA4 ι hτ) (liftWord h ι Q) =
      liftWord h ι (aglFuncRep (ZMod 2) 4 τ Q) := by
  ext x; simp only [aglFuncRep_apply, liftWord, monomialEval_apply]
  have hact := aglActVec_liftLTA4 hι hτ x; rw [prod_congr rfl fun k hk ↦ hact.1 k hk, funext hact.2]
private lemma liftWord_image_props {m r : ℕ} {h U : Finset (Fin m)} (hh : h.card = r - 2)
    (hr : 2 ≤ r) {ι : Fin 4 ↪o Fin m} (hι : ∀ a, ι a ∈ U \ h) {p' q' : Finset (Fin 4)}
    (hp_c : p'.card = 2) (hq_c : q'.card = 2) (hpq : Disjoint p' q') :
    let f₀ := h ∪ p'.image ι; let g₀ := h ∪ q'.image ι
    f₀.card = r ∧ g₀.card = r ∧ f₀ ∩ g₀ = h ∧ f₀ ≠ g₀ ∧
      liftWord h ι (monomialEval p' + monomialEval q') = monomialEval f₀ + monomialEval g₀ := by
  intro f₀ g₀; have hdh := disjoint_image_of_sdiff hι
  have hint : f₀ ∩ g₀ = h := by
    ext k; simp only [f₀, g₀, mem_inter, mem_union, mem_image]
    refine ⟨?_, fun hk ↦ ⟨Or.inl hk, Or.inl hk⟩⟩
    rintro ⟨hk | ⟨a, ha, rfl⟩, hk' | ⟨b, hb, hba⟩⟩
    exacts [hk, absurd (hba ▸ hk) (disjoint_right.mp (hdh q') (mem_image_of_mem ι hb)),
      absurd hk' (disjoint_right.mp (hdh p') (mem_image_of_mem ι ha)),
      absurd (ι.injective hba ▸ hb) (disjoint_left.mp hpq ha)]
  refine ⟨by rw [card_union_of_disjoint (hdh p'), card_image_of_injective _ ι.injective, hp_c, hh];
              omega,
    by rw [card_union_of_disjoint (hdh q'), card_image_of_injective _ ι.injective, hq_c, hh]; omega,
    hint, (fun he ↦ by
      have h2 := congrArg card (show f₀ = h from by rw [← inter_self f₀]; nth_rw 2 [he]; exact hint)
      rw [card_union_of_disjoint (hdh p'), card_image_of_injective _ ι.injective, hp_c, hh] at h2
      omega),
    funext fun x ↦ by dsimp only [f₀, g₀]; simp only [liftWord, Pi.add_apply, mul_add,
      monomialEval_apply, prod_union (hdh p'), prod_union (hdh q'),
      prod_image (fun _ _ _ _ he ↦ ι.injective he)]⟩
private lemma liftWord_pair_props {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)} (hf : f.card = r)
    (hg : g.card = r) (hint : (f ∩ g).card = r - 2) (hcard4 : ((f ∪ g) \ (f ∩ g)).card = 4) :
    let h := f ∩ g; let U := f ∪ g; let ι := (U \ h).orderEmbOfFin hcard4
    let p' : Finset (Fin 4) := Finset.univ.filter fun a ↦ ι a ∈ f
    let q' : Finset (Fin 4) := Finset.univ.filter fun a ↦ ι a ∈ g
    p'.card = 2 ∧ q'.card = 2 ∧ Disjoint p' q' ∧ h ∪ p'.image ι = f ∧ h ∪ q'.image ι = g ∧
      liftWord h ι (monomialEval p' + monomialEval q') = monomialEval f + monomialEval g := by
  intro h U ι p' q'; have hι' (a) := orderEmbOfFin_mem (U \ h) hcard4 a
  have himg (s : Finset (Fin m)) (hhs : h ⊆ s) (hsU : s ⊆ U) (s' : Finset (Fin 4))
      (hs' : ∀ a, a ∈ s' ↔ ι a ∈ s) : h ∪ s'.image ι = s := by
    ext x; simp only [mem_union, mem_image]
    refine ⟨fun hx ↦ hx.elim (hhs ·) fun ⟨a, ha, hae⟩ ↦ hae ▸ (hs' a).mp ha, fun hxs ↦ ?_⟩
    by_cases hxh : x ∈ h; · exact Or.inl hxh
    · obtain ⟨a, rfl⟩ : x ∈ Set.range ι := by
        rw [range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨hsU hxs, hxh⟩
      exact Or.inr ⟨a, (hs' a).mpr hxs, rfl⟩
  have hfp := himg f inter_subset_left subset_union_left p' fun _ ↦ by simp [p']
  have hgp := himg g inter_subset_right subset_union_right q' fun _ ↦ by simp [q']
  have hdh := disjoint_image_of_sdiff hι'
  have hp_c : p'.card = 2 := by
    have := congrArg card hfp; rw [card_union_of_disjoint (hdh p'),
      card_image_of_injective _ ι.injective, hf] at this; change (f ∩ g).card + p'.card = r at this
    omega
  have hq_c : q'.card = 2 := by
    have := congrArg card hgp; rw [card_union_of_disjoint (hdh q'),
      card_image_of_injective _ ι.injective, hg] at this; change (f ∩ g).card + q'.card = r at this
    omega
  have hpq : Disjoint p' q' := disjoint_left.mpr fun a ha1 ha2 ↦ by
    simp only [p', q', mem_filter, mem_univ, true_and] at ha1 ha2
    exact (mem_sdiff.mp (hι' a)).2 (mem_inter.mpr ⟨ha1, ha2⟩)
  have hlw := (liftWord_image_props hint hr hι' hp_c hq_c hpq).2.2.2.2
  rw [hfp, hgp] at hlw; exact ⟨hp_c, hq_c, hpq, hfp, hgp, hlw⟩
private lemma aglFuncRep_mul_apply {m : ℕ} (σ τ : affineGeneralLinearGroup m (ZMod 2))
    (c : F2Word m) : aglFuncRep (ZMod 2) m (σ * τ) c =
      aglFuncRep (ZMod 2) m σ (aglFuncRep (ZMod 2) m τ c) := by rw [map_mul, mul_apply_eq_comp]
private lemma nonzero_supp_of_hn {m : ℕ} {c : F2Word m} (h : hammingNorm c ≠ 0) :
    c ≠ 0 ∧ (suppAffineSpan c : Set (F2Vec m)).Nonempty := by
  obtain ⟨x, hx⟩ : ∃ x, c x ≠ 0 := by by_contra h0; push Not at h0; simp [hammingNorm, h0] at h
  exact ⟨fun h0 ↦ hx (by simp [h0]), ⟨x, subset_suppAffineSpan hx⟩⟩
private lemma embed4_lta_sub {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2)
    (hcard4 : ((f ∪ g) \ (f ∩ g)).card = 4) {c : F2Word m}
    (hc : c ∈ ltaOrbit (monomialEval f + monomialEval g))
    (df : DualFlag (f ∩ g) (f ∪ g)) (hdf : suppAffineSpan c = df.hull ∧ bigDual c = df.big) :
    let h := f ∩ g; let U := f ∪ g; let ι := (U \ h).orderEmbOfFin hcard4
    let p' : Finset (Fin 4) := Finset.univ.filter fun a ↦ ι a ∈ f
    let q' : Finset (Fin 4) := Finset.univ.filter fun a ↦ ι a ∈ g
    (fun y ↦ aglFuncRep (ZMod 2) m (flagOut df)⁻¹ c (embed4 h ι y)) ∈
      ltaOrbit (monomialEval p' + monomialEval q') := by
  classical intro h U ι p' q'
  have hsub : h ⊆ U := inter_subset_union; have hι' := orderEmbOfFin_mem (U \ h) hcard4
  obtain ⟨_, _, _, _, _, hlift⟩ := liftWord_pair_props hr hf hg hint hcard4
  rcases mem_ltaOrbit_iff.mp hc with ⟨σ, hσ, hc_eq⟩
  let η := (flagOut df)⁻¹ * σ; have hη := mul_mem (inv_mem (flagOut_mem_lta df)) hσ
  have hcn_eq : aglFuncRep (ZMod 2) m (flagOut df)⁻¹ c =
      aglFuncRep (ZMod 2) m η (monomialEval f + monomialEval g) := by
    rw [← hc_eq, ← aglFuncRep_mul_apply]
  obtain ⟨hcn_s, _⟩ := (flagOut_spec df (c := c)).mp hdf
  let B := (aglLinearPartHom η).val; let ε := aglTranslationVec η
  have hB_h0 : ∀ k ∈ h, ∀ i ∉ h, B i k = 0 := fun k hk i hi ↦ by
    have hmap : (coordSpan h).map B.mulVecLin = coordSpan h := by
      nth_rw 1 [← (duals_monomialEval_add hr hf hg hint).1]
      rw [← smallDual_aglFuncRep, ← hcn_eq, smallDual_def, hcn_s, ← euclideanDual_coordSpan,
        euclideanDual_euclideanDual]
    have hsing : (Pi.single k (1 : ZMod 2) : F2Vec m) ∈ coordSpan h :=
      mem_coordSpan_iff.mpr fun j hj ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk hj).symm 1
    have hmem : B.mulVecLin (Pi.single k 1) ∈ coordSpan h :=
      hmap ▸ Submodule.mem_map_of_mem hsing
    simpa [mulVec, dotProduct, Pi.single_apply] using mem_coordSpan_iff.mp hmem i hi
  obtain ⟨hη0, hη1⟩ := mem_lowerTriangularAffineSubgroup_iff.mp hη
  let x₀ : F2Vec m := embed4 h ι 0
  have hx₀_h : ∀ k ∈ h, (x₀ ᵥ* B + ε) k = 1 := fun k hk ↦ by
    have hsupp : suppAffineSpan (monomialEval f + monomialEval g) ≤ coordOneFlat h := by
      rw [suppAffineSpan_le_iff]; intro y hy
      rw [Set.mem_ofPred_eq, Pi.add_apply, monomialEval_eq_flatIndicator_coordOneFlat,
        monomialEval_eq_flatIndicator_coordOneFlat] at hy
      rw [SetLike.mem_coe, mem_coordOneFlat_iff]
      by_cases hyf : y ∈ coordOneFlat f
      · exact fun _ hl ↦ mem_coordOneFlat_iff.mp hyf _ (inter_subset_left hl)
      · have hyg : y ∈ coordOneFlat g := by_contra fun hn ↦ by
          simp [mem_coordOneFlat_iff.not.mp hyf, mem_coordOneFlat_iff.not.mp hn] at hy
        exact fun _ hl ↦ mem_coordOneFlat_iff.mp hyg _ (inter_subset_right hl)
    exact mem_coordOneFlat_iff.mp (aglActVec_def η x₀ ▸ hsupp (by
      rw [← mem_suppAffineSpan_aglFuncRep, ← hcn_eq, hcn_s]
      exact mem_coordOneFlat_iff.mpr (embed4_props hsub hι' 0).1)) k hk
  let A_sub : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun a b ↦ B (ι a) (ι b)
  let τ_sub := aglOfBlock (upperTriangularGL A_sub
    (fun a b hba ↦ hη0 _ _ (ι.lt_iff_lt.mpr hba)) (fun a ↦ hη1 (ι a)))
    fun b ↦ (∑ i ∈ h, B i (ι b)) + ε (ι b)
  refine mem_ltaOrbit_iff.mpr ⟨τ_sub, aglOfBlock_upperTriangular_mem_lta _ _ _ _, funext fun y ↦ ?_⟩
  rw [hcn_eq, aglFuncRep_apply, aglFuncRep_apply, ← hlift, liftWord]
  have hmon : monomialEval h (aglActVec η (embed4 h ι y)) = 1 := prod_eq_one fun k hk ↦ by
    have hvec : (embed4 h ι y ᵥ* B) k = (x₀ ᵥ* B) k := by
      rw [vecMul, dotProduct, vecMul, dotProduct]
      exact sum_congr rfl fun i _ ↦ by
        by_cases hih : i ∈ h
        · simp only [x₀, embed4, hih, ↓reduceIte]
        · rw [hB_h0 k hk i hih, mul_zero, mul_zero]
    rw [aglActVec_def, Pi.add_apply, hvec]; exact hx₀_h k hk
  have hsub_act : (fun b ↦ aglActVec η (embed4 h ι y) (ι b)) = aglActVec τ_sub y := by
    ext b; rw [aglActVec_def, aglActVec_ofBlock]
    change embed4 h ι y ⬝ᵥ (fun i ↦ B i (ι b)) + ε (ι b) =
      y ⬝ᵥ (fun a ↦ A_sub a b) + ((∑ i ∈ h, B i (ι b)) + ε (ι b))
    rw [embed4_eq_sum hι' y, add_dotProduct, sum_dotProduct, sum_dotProduct]
    simp only [A_sub, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  dsimp only [h, U, ι] at hmon hsub_act; simp only [Pi.add_apply]; rw [hmon, one_mul, hsub_act]
private lemma duals_liftWord_mem_ltaOrbit {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2)
    (hcard4 : ((f ∪ g) \ (f ∩ g)).card = 4) {Q : F2Word 4}
    (hQ : Q ∈ ltaOrbit (monomialEval (Finset.univ.filter fun a ↦
        ((f ∪ g) \ (f ∩ g)).orderEmbOfFin hcard4 a ∈ f) +
        monomialEval (Finset.univ.filter fun a ↦
        ((f ∪ g) \ (f ∩ g)).orderEmbOfFin hcard4 a ∈ g))) :
    suppAffineSpan (liftWord (f ∩ g) (((f ∪ g) \ (f ∩ g)).orderEmbOfFin hcard4) Q) =
        coordOneFlat (f ∩ g) ∧
      bigDual (liftWord (f ∩ g) (((f ∪ g) \ (f ∩ g)).orderEmbOfFin hcard4) Q) =
        coordSpan (f ∪ g) := by
  classical let h := f ∩ g; let U := f ∪ g; let ι := (U \ h).orderEmbOfFin hcard4
  have hι := orderEmb_sdiff_range hcard4; have hι' := orderEmbOfFin_mem (U \ h) hcard4
  obtain ⟨hp_c, hq_c, hpq, _, _, hlift⟩ := liftWord_pair_props hr hf hg hint hcard4
  rcases mem_ltaOrbit_iff.mp hQ with ⟨τ, hτ, hQ_eq⟩
  have hc1 : liftWord h ι Q = aglFuncRep (ZMod 2) m (liftLTA4 ι hτ) (monomialEval f +
      monomialEval g) := by rw [← hQ_eq, ← hlift, aglFuncRep_liftLTA4_liftWord hι']
  obtain ⟨hs_ev, hb_ev⟩ := duals_monomialEval_add hr hf hg hint
  let M := (aglLinearPartHom (liftLTA4 ι hτ)).val
  have hM_eq : M = liftRawMat4 ι (aglLinearPartHom τ).val := by
    simp [M, liftLTA4, upperTriangularGL_val]
  have hsmall1 : smallDual (liftWord h ι Q) = coordSpan h := by
    rw [hc1, smallDual_aglFuncRep, hs_ev, coordSpan_def, map_span]
    have hcol (k : Fin m) (hk : k ∈ h) : M *ᵥ (Pi.single k 1 : F2Vec m) = Pi.single k 1 := by
      ext i; rw [hM_eq]; simp [mulVec, dotProduct, Pi.single_apply,
        liftRawMat4_col_not_range ι _ fun ⟨a, ha⟩ ↦ (mem_sdiff.mp (hι' a)).2 (ha ▸ hk)]
    congr 1; ext v; simp only [Set.mem_image, mulVecLin_apply]
    exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hv⟩ ↦ ⟨k, hk, by rw [← hv, hcol k hk]⟩,
      fun ⟨k, hk, hv⟩ ↦ ⟨Pi.single k 1, ⟨k, hk, rfl⟩, by rw [hcol k hk, hv]⟩⟩
  refine ⟨?_, ?_⟩
  · have hle : suppAffineSpan (liftWord h ι Q) ≤ coordOneFlat h := by
      rw [suppAffineSpan_le_iff]; intro x hx; rw [Set.mem_ofPred_eq] at hx
      by_contra hnx; exact hx (by rw [liftWord, monomialEval_eq_flatIndicator_coordOneFlat,
        flatIndicator_of_notMem hnx, zero_mul])
    obtain ⟨_, x₀, hx₀⟩ := nonzero_supp_of_hn (by
      rw [hammingNorm_liftWord inter_subset_union hι, hammingNorm_eq_of_mem_ltaOrbit hQ,
        (pair_four_mem_and_weight hp_c hq_c hpq).2]; positivity)
    have hdir : (suppAffineSpan (liftWord h ι Q)).direction = (coordOneFlat h).direction := by
      rw [← euclideanDual_euclideanDual (suppAffineSpan _).direction, ← smallDual_def, hsmall1,
        euclideanDual_coordSpan]
    ext x; rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub, hdir,
      ← vsub_eq_sub, AffineSubspace.vsub_right_mem_direction_iff_mem (hle hx₀)]
  · rw [hc1, bigDual_aglFuncRep, hb_ev]; refine eq_of_le_of_finrank_eq ?_
      (equivMapOfInjective M.mulVecLin (agl_mulVecLin_inj _) (coordSpan U)).symm.finrank_eq
    rw [coordSpan_def, map_span, span_le]; rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    rw [mulVecLin_apply]; change M *ᵥ Pi.single j 1 ∈ coordSpan U; rw [mem_coordSpan_iff]
    intro i hi; have hni : i ∉ Set.range ι := fun ⟨a, ha⟩ ↦ hi (ha ▸ (mem_sdiff.mp (hι' a)).1)
    rw [hM_eq]; simp [mulVec, dotProduct, Pi.single_apply, liftRawMat4_row_not_range ι _ hni,
      show i ≠ j from fun he ↦ hi (he ▸ hj)]
private noncomputable def ltaOrbitPairEquiv {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2)
    (hcard4 : ((f ∪ g) \ (f ∩ g)).card = 4) :
    let h := f ∩ g; let U := f ∪ g; let ι := (U \ h).orderEmbOfFin hcard4
    let p' : Finset (Fin 4) := Finset.univ.filter fun a ↦ ι a ∈ f
    let q' : Finset (Fin 4) := Finset.univ.filter fun a ↦ ι a ∈ g
    ltaOrbit (monomialEval f + monomialEval g) ≃
      DualFlag h U × ltaOrbit (monomialEval p' + monomialEval q') := by
  classical intro h U ι p' q'
  have hι := orderEmb_sdiff_range hcard4; have hι' := orderEmbOfFin_mem (U \ h) hcard4
  obtain ⟨hp_c, hq_c, hpq, _, _, hlift⟩ := liftWord_pair_props hr hf hg hint hcard4
  have hc_nz {c : F2Word m} (hc : c ∈ ltaOrbit (monomialEval f + monomialEval g)) :=
    nonzero_supp_of_hn (by rw [hammingNorm_eq_of_mem_ltaOrbit hc, ← hlift, hammingNorm_liftWord
      inter_subset_union hι, (pair_four_mem_and_weight hp_c hq_c hpq).2]; positivity)
  let flagOf (c : ltaOrbit (monomialEval f + monomialEval g)) : DualFlag h U :=
    let hpiv := trailingPivotFinset_duals_mem_ltaOrbit hr hf hg hint c.2
    ⟨suppAffineSpan c.1, bigDual c.1, (hc_nz c.2).2, hpiv.1,
      smallDual_le_bigDual (hc_nz c.2).1, hpiv.2⟩
  have hinv_orb (df : DualFlag h U) (Q : ltaOrbit (monomialEval p' + monomialEval q')) :
      aglFuncRep (ZMod 2) m (flagOut df) (liftWord h ι Q.1) ∈
        ltaOrbit (monomialEval f + monomialEval g) := by
    rcases mem_ltaOrbit_iff.mp Q.2 with ⟨τ, hτ, hQ_eq⟩
    refine mem_ltaOrbit_iff.mpr ⟨flagOut df * liftLTA4 ι hτ,
      mul_mem (flagOut_mem_lta df) (aglOfBlock_upperTriangular_mem_lta _ _ _ _), ?_⟩
    rw [aglFuncRep_mul_apply, ← hlift, aglFuncRep_liftLTA4_liftWord hι', hQ_eq]
  exact
    { toFun := fun c ↦
        ⟨flagOf c, ⟨_, embed4_lta_sub hr hf hg hint hcard4 c.2 (flagOf c) ⟨rfl, rfl⟩⟩⟩
      invFun := fun ⟨df, Q⟩ ↦ ⟨_, hinv_orb df Q⟩
      left_inv := fun c ↦ Subtype.ext <| by
        dsimp only; have hlw := (eq_liftWord_of_duals inter_subset_union hι
          (c := aglFuncRep (ZMod 2) m (flagOut (flagOf c))⁻¹ c.1)
          ((flagOut_spec (flagOf c)).mp ⟨rfl, rfl⟩).1
          ((flagOut_spec (flagOf c)).mp ⟨rfl, rfl⟩).2).symm
        rw [hlw, ← aglFuncRep_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
      right_inv := fun ⟨df, Q⟩ ↦ by
        dsimp only; have h1 := (flagOut_spec df
          (c := aglFuncRep (ZMod 2) m (flagOut df) (liftWord h ι Q.1))).mpr
          (by simpa [← aglFuncRep_mul_apply, inv_mul_cancel] using
            duals_liftWord_mem_ltaOrbit hr hf hg hint hcard4 Q.2)
        have hdf : flagOf ⟨_, hinv_orb df Q⟩ = df := DualFlag.ext h1.1 h1.2
        have hQ : (fun y ↦ aglFuncRep (ZMod 2) m (flagOut (flagOf ⟨_, hinv_orb df Q⟩))⁻¹
            (aglFuncRep (ZMod 2) m (flagOut df) (liftWord h ι Q.1)) (embed4 h ι y)) = Q.1 := by
          rw [hdf, ← aglFuncRep_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self]
          ext y; rw [liftWord, monomialEval_apply,
            prod_eq_one (embed4_props inter_subset_union hι' y).1,
            one_mul, show (fun a ↦ embed4 h ι y (ι a)) = y from
              funext fun a ↦ (embed4_props inter_subset_union hι' y).2.1 a]
        exact Prod.ext hdf (Subtype.ext hQ) }

/-- Exact cardinality of `ltaOrbit (monomialEval f + monomialEval g)` for `(f, g)` with
`f.card = r`, `g.card = r`, and `(f ∩ g).card = r - 2`. -/
theorem natCard_ltaOrbit_pair {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2) :
    Nat.card (ltaOrbit (monomialEval f + monomialEval g)) = 2 ^ threeHalvesPairExponent f g := by
  have hcard4 : ((f ∪ g) \ (f ∩ g)).card = 4 := by
    have := card_union_add_card_inter f g
    rw [card_sdiff, inter_eq_left.mpr inter_subset_union]; omega
  obtain ⟨hp_c, hq_c, hpq, _, _, _⟩ := liftWord_pair_props hr hf hg hint hcard4
  rw [Nat.card_congr (ltaOrbitPairEquiv hr hf hg hint hcard4), Nat.card_prod,
    natCard_dualFlag inter_subset_union, natCard_ltaOrbit_four_pair hp_c hq_c hpq,
    ← pow_add, threeHalvesPairExponent_eq_flag_plus_four hr hf hg hint hcard4, hint]

/-- Exact characterization of weight-$1.5\,w_{\min}$ codewords in a binary decreasing monomial
code `monomialCode I` as the union of `LTA(m, 2)` orbits of pairs in
`threeHalvesOrderedPairs I r`. -/
theorem mem_monomialCode_three_halves_iff {m : ℕ} {I : Finset (Finset (Fin m))}
    (hdec : IsDecreasingMonomialSet I) (hr : 2 ≤ I.sup Finset.card)
    (hrm2 : I.sup Finset.card + 2 ≤ m) (c : (Fin m → ZMod 2) → ZMod 2) :
    (c ∈ monomialCode I ∧ hammingNorm c = 3 * 2 ^ (m - I.sup Finset.card - 1)) ↔
      ∃ fg ∈ threeHalvesOrderedPairs I (I.sup Finset.card),
        c ∈ ltaOrbit (monomialEval fg.1 + monomialEval fg.2) := by
  classical let r := I.sup Finset.card
  change (c ∈ monomialCode I ∧ hammingNorm c = 3 * 2 ^ (m - r - 1)) ↔
    ∃ fg ∈ threeHalvesOrderedPairs I r, c ∈ ltaOrbit (monomialEval fg.1 + monomialEval fg.2)
  have hpow : 2 ^ (m - r) = 2 * 2 ^ (m - r - 1) := by
    rw [← pow_succ', show m - r - 1 + 1 = m - r by omega]
  refine ⟨fun ⟨hcI, hw⟩ ↦ ?_, fun ⟨⟨f, g⟩, hfg, hc_orb⟩ ↦ ?_⟩
  · have hc_rm := monomialCode_le_reedMullerCode (fun S hS ↦ Finset.le_sup hS) hcI
    obtain ⟨_, _, L₁, L₂, _, hdim₁, _, hdim₂, hK, hdimK, hc_flat⟩ :=
      (mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff (by omega) (by omega) c).mp
        ⟨hc_rm, by rw [hw, hpow]; ring⟩
    obtain ⟨hc_nz, x_s, hx_s⟩ := nonzero_supp_of_hn (by rw [hw]; positivity)
    let h := trailingPivotFinset (smallDual c); let U := trailingPivotFinset (bigDual c)
    have hsub : h ⊆ U := trailingPivotFinset_mono (smallDual_le_bigDual hc_nz)
    obtain ⟨hs_dim, hb_dim⟩ := finrank_duals_flatPair hrm2 hdim₁ hdim₂ hK hdimK
    have hh_c : h.card = r - 2 := by rw [card_trailingPivotFinset, hc_flat, hs_dim]
    have hU_c : U.card = r + 2 := by rw [card_trailingPivotFinset, hc_flat, hb_dim]
    have hcard4 : (U \ h).card = 4 := by rw [card_sdiff, inter_eq_left.mpr hsub, hU_c, hh_c]; omega
    let df : DualFlag h U := ⟨suppAffineSpan c, bigDual c, ⟨x_s, hx_s⟩, rfl,
      smallDual_le_bigDual hc_nz, rfl⟩
    let σ := flagOut df; let c_norm := aglFuncRep (ZMod 2) m σ⁻¹ c
    obtain ⟨hcn_s, hcn_b⟩ := (flagOut_spec df (c := c)).mp ⟨rfl, rfl⟩
    let ι := (U \ h).orderEmbOfFin hcard4; let Q : F2Word 4 := fun y ↦ c_norm (embed4 h ι y)
    have hι := orderEmb_sdiff_range hcard4; have hι' := orderEmbOfFin_mem (U \ h) hcard4
    have hc_norm_eq : c_norm = liftWord h ι Q := eq_liftWord_of_duals hsub hι hcn_s hcn_b
    have hQ_rm : Q ∈ reedMullerCode (ZMod 2) 2 4 := by
      rw [← liftWord_mem_reedMuller_iff hh_c hr hι' Q, ← hc_norm_eq]
      exact aglFuncRep_mem_reedMullerCode (ZMod 2) σ⁻¹ hc_rm
    have hQ_wt : hammingNorm Q = 6 := by
      have hhn : hammingNorm c_norm = hammingNorm c := hammingNorm_eq_of_mem_ltaOrbit
        (mem_ltaOrbit_iff.mpr ⟨σ⁻¹, inv_mem (flagOut_mem_lta df), rfl⟩)
      rw [hc_norm_eq, hammingNorm_liftWord hsub hι, hU_c, hw, show 2 ^ (m - r - 1) =
        2 * 2 ^ (m - (r + 2)) by rw [← pow_succ', show m - (r + 2) + 1 = m - r - 1 by omega]] at hhn
      exact Nat.mul_right_cancel (by positivity : 0 < 2 ^ (m - (r + 2))) (by linarith)
    obtain ⟨p', q', hp_c, hq_c, hpq, τ, hτ, hQ_eq⟩ : ∃ p' q' : Finset (Fin 4), p'.card = 2 ∧
        q'.card = 2 ∧ Disjoint p' q' ∧ ∃ τ ∈ lowerTriangularAffineSubgroup 4,
          aglFuncRep (ZMod 2) 4 τ (monomialEval p' + monomialEval q') = Q := by
      rcases (mem_reedMullerCode_two_four_hammingNorm_six_iff Q).mp ⟨hQ_rm, hQ_wt⟩ with
        h | h | h <;>
        obtain ⟨τ, hτ, hq⟩ := mem_ltaOrbit_iff.mp h
      exacts [⟨{0, 1}, {2, 3}, by decide, by decide, by decide, τ, hτ, hq⟩,
        ⟨{0, 2}, {1, 3}, by decide, by decide, by decide, τ, hτ, hq⟩,
        ⟨{0, 3}, {1, 2}, by decide, by decide, by decide, τ, hτ, hq⟩]
    let f₀ := h ∪ p'.image ι; let g₀ := h ∪ q'.image ι
    obtain ⟨hf₀_c, hg₀_c, hint₀, hne₀, hlift_fg⟩ := liftWord_image_props hh_c hr hι' hp_c hq_c hpq
    let η := σ * liftLTA4 ι hτ
    have hη : η ∈ lowerTriangularAffineSubgroup m :=
      mul_mem (flagOut_mem_lta df) (aglOfBlock_upperTriangular_mem_lta
        (liftRawMat4 ι (aglLinearPartHom τ).val)
        (liftRawMat4_tri ι (mem_lowerTriangularAffineSubgroup_iff.mp hτ).1
          (mem_lowerTriangularAffineSubgroup_iff.mp hτ).2).1
        (liftRawMat4_tri ι (mem_lowerTriangularAffineSubgroup_iff.mp hτ).1
          (mem_lowerTriangularAffineSubgroup_iff.mp hτ).2).2
        fun j ↦ ∑ b : Fin 4, if j = ι b then aglTranslationVec τ b else 0)
    have hc_eq : aglFuncRep (ZMod 2) m η (monomialEval f₀ + monomialEval g₀) = c := by
      rw [aglFuncRep_mul_apply, ← hlift_fg, aglFuncRep_liftLTA4_liftWord hι', hQ_eq, ← hc_norm_eq]
      dsimp only [c_norm]; rw [← aglFuncRep_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
    have hev : monomialEval f₀ + monomialEval g₀ ∈ monomialCode I := by
      have := aglFuncRep_mem_monomialCode hdec (inv_mem hη) hcI
      rwa [← hc_eq, ← aglFuncRep_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self] at this
    have hf₀_I : f₀ ∈ I := mem_monomialCode_iff_monomialCoeff.mp hev f₀ (by
      rw [monomialCoeff_add, monomialCoeff_monomialEval, monomialCoeff_monomialEval,
        ite_eq_left rfl, ite_eq_right (fun heq ↦ hne₀ heq.symm), add_zero]; decide)
    have hg₀_I : g₀ ∈ I := mem_monomialCode_iff_monomialCoeff.mp hev g₀ (by
      rw [monomialCoeff_add, monomialCoeff_monomialEval, monomialCoeff_monomialEval,
        ite_eq_right hne₀, ite_eq_left rfl, zero_add]; decide)
    have hh_I : h ∈ I := hdec hf₀_I (monomialRelLE_of_subset subset_union_left)
    rcases lt_or_gt_of_ne (fun he ↦ hne₀ ((monomialEquivFin m).injective (Fin.ext he))) with
      hlt | hgt
    · exact ⟨(f₀, g₀), mem_threeHalvesOrderedPairs_iff.mpr
        ⟨hf₀_I, hf₀_c, hg₀_I, hg₀_c, hlt, hint₀ ▸ hh_I, hint₀ ▸ hh_c⟩,
        mem_ltaOrbit_iff.mpr ⟨η, hη, hc_eq⟩⟩
    · exact ⟨(g₀, f₀), mem_threeHalvesOrderedPairs_iff.mpr
        ⟨hg₀_I, hg₀_c, hf₀_I, hf₀_c, hgt, by rw [inter_comm, hint₀]; exact hh_I,
          by rw [inter_comm, hint₀]; exact hh_c⟩,
        mem_ltaOrbit_iff.mpr ⟨η, hη, by rw [add_comm (monomialEval g₀)]; exact hc_eq⟩⟩
  · rcases mem_threeHalvesOrderedPairs_iff.mp hfg with ⟨hf, hfc, hg, hgc, _, _, hint⟩
    rcases mem_ltaOrbit_iff.mp hc_orb with ⟨σ, hσ, rfl⟩
    refine ⟨aglFuncRep_mem_monomialCode hdec hσ (add_mem
      (monomialEval_mem_monomialCode_iff.mpr hf) (monomialEval_mem_monomialCode_iff.mpr hg)), ?_⟩
    rw [hammingNorm_eq_of_mem_ltaOrbit (mem_ltaOrbit_iff.mpr ⟨σ, hσ, rfl⟩)]
    have hwt := (pair_mem_and_two_mul_wt hr hfc hgc hint).2
    dsimp only [r] at hwt; rw [hpow] at hwt
    exact Nat.mul_left_cancel (by decide : 0 < 2) (by linarith)

end FlagAndBijection

/-! ### 6. Main weight-1.5 enumeration theorems and concrete evaluations -/

section MainTheorems

/-- **Main weight-$1.5\,w_{\min}$ enumeration formula (`\eqref{eq:formula_15w}`)**: for any binary
decreasing monomial set `I : Finset (Finset (Fin m))` with `r = I.sup Finset.card`, `2 ≤ r`, and
`r + 2 ≤ m`, the number of codewords in `monomialCode I` of Hamming weight `3 * 2 ^ (m - r - 1)`
equals `∑ s ∈ threeHalvesSymPairs I r, 2 ^ threeHalvesSymPairExponent s`. -/
theorem weightDistribution_three_halves_monomialCode {m : ℕ}
    {I : Finset (Finset (Fin m))} (hdec : IsDecreasingMonomialSet I)
    (hr : 2 ≤ I.sup Finset.card) (hrm2 : I.sup Finset.card + 2 ≤ m) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (3 * 2 ^ (m - I.sup Finset.card - 1)) =
      ∑ s ∈ threeHalvesSymPairs I (I.sup Finset.card), 2 ^ threeHalvesSymPairExponent s := by
  classical let r := I.sup Finset.card
  change (monomialCode I : Set (F2Word m)).weightDistribution (3 * 2 ^ (m - r - 1)) = _
  have hiff := mem_monomialCode_three_halves_iff hdec hr hrm2
  let e : {c : F2Word m // c ∈ (monomialCode I : Set (F2Word m)) ∧
        hammingNorm c = 3 * 2 ^ (m - r - 1)} ≃
      Σ fg : threeHalvesOrderedPairs I r, ltaOrbit (monomialEval fg.1.1 + monomialEval fg.1.2) :=
    { toFun := fun c ↦
        let h := (hiff c.1).mp c.2; ⟨⟨h.choose, h.choose_spec.1⟩, ⟨c.1, h.choose_spec.2⟩⟩
      invFun := fun ⟨fg, c⟩ ↦ ⟨c.1, (hiff c.1).mpr ⟨fg.1, fg.2, c.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨fg, c⟩ ↦ by
        have hs := ((hiff c.1).mp ((hiff c.1).mpr ⟨fg.1, fg.2, c.2⟩)).choose_spec
        rcases mem_threeHalvesOrderedPairs_iff.mp hs.1 with ⟨_, hf₁, _, hg₁, hlt₁, _, hi₁⟩
        rcases mem_threeHalvesOrderedPairs_iff.mp fg.2 with ⟨_, hf₂, _, hg₂, hlt₂, _, hi₂⟩
        have hp := ltaOrbit_pair_disjoint hr hf₁ hg₁ hi₁ hlt₁ hf₂ hg₂ hi₂ hlt₂ ⟨c.1, hs.2, c.2⟩
        exact Sigma.ext (Subtype.ext (Prod.ext hp.1 hp.2))
          ((Subtype.heq_iff_coe_eq fun _ ↦ by rw [hp.1, hp.2]).mpr rfl) }
  rw [Set.weightDistribution_def, Nat.card_congr e, Nat.card_sigma]
  simp_rw [fun fg : threeHalvesOrderedPairs I r ↦
    let ⟨_, hf, _, hg, _, _, hint⟩ := mem_threeHalvesOrderedPairs_iff.mp fg.2
    natCard_ltaOrbit_pair hr hf hg hint]
  rw [sum_coe_sort (threeHalvesOrderedPairs I r) fun fg ↦ 2 ^ threeHalvesPairExponent fg.1 fg.2,
    sum_threeHalvesSymPairs_eq_sum_threeHalvesOrderedPairs]

/-- Ordered-pair corollary: `2 * |W_{1.5 w_min}(I)|` equals the sum over all ordered pairs
`(f, g) ∈ I_r × I_r` with `f ∩ g ∈ I_{r-2}`. -/
theorem two_mul_weightDistribution_threeHalves_monomialCode {m : ℕ}
    {I : Finset (Finset (Fin m))} (hdec : IsDecreasingMonomialSet I)
    (hr : 2 ≤ I.sup Finset.card) (hrm2 : I.sup Finset.card + 2 ≤ m) :
    2 * (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (3 * 2 ^ (m - I.sup Finset.card - 1)) =
      ∑ fg ∈ (I.filter (·.card = I.sup Finset.card) ×ˢ
          I.filter (·.card = I.sup Finset.card)).filter
          (fun fg ↦ (fg.1 ∩ fg.2) ∈ I.filter (·.card = I.sup Finset.card - 2)),
        2 ^ threeHalvesPairExponent fg.1 fg.2 := by
  rw [weightDistribution_three_halves_monomialCode hdec hr hrm2,
    sum_threeHalvesSymPairs_eq_sum_threeHalvesOrderedPairs,
    two_mul_sum_threeHalvesOrderedPairs hr I]

private lemma weightDistribution_three_halves_eq_zero_aux {m : ℕ} {I : Finset (Finset (Fin m))}
    (hnot : ¬ (2 ≤ I.sup Finset.card ∧ I.sup Finset.card + 2 ≤ m))
    (w : ℕ) (hw : 2 * w = 3 * 2 ^ (m - I.sup Finset.card)) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution w = 0 := by
  classical by_contra hnz
  obtain ⟨c, hcI, hcw⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hnz
  let r := I.sup Finset.card
  have hrm : r ≤ m := Finset.sup_le fun S _ ↦ by simpa using card_le_univ S
  have hcrm := monomialCode_le_reedMullerCode (fun S hS ↦ Finset.le_sup hS) hcI
  by_cases hr0 : r = 0
  · have hc0 : c = monomialCoeff c ∅ • monomialEval ∅ := by
      conv_lhs => rw [eq_sum_monomialCoeff_smul c]
      exact Finset.sum_eq_single ∅ (fun S _ hSne ↦ by simp [by_contra fun hnz' ↦ hSne <|
        card_eq_zero.mp <| by
          have := (mem_reedMullerCode_iff_monomialCoeff (r := r)).mp hcrm S hnz'; omega]) (by simp)
    have hpow0 : 0 < 2 ^ m := by positivity
    change 2 * w = 3 * 2 ^ (m - r) at hw; rw [hr0, Nat.sub_zero] at hw
    rcases zmod_two_eq (monomialCoeff c ∅) with h | h
    · have : hammingNorm c = 0 := by rw [hc0, h, zero_smul, hammingNorm_zero]
      omega
    · have : hammingNorm c = 2 ^ m := by
        rw [show c = 1 by rw [hc0, h, one_smul, monomialEval_empty]]; simp [hammingNorm, ZMod.card]
      omega
  · exact hnot (mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff (Nat.pos_of_ne_zero hr0) hrm c
      |>.mp ⟨hcrm, hcw.symm ▸ hw⟩ |>.elim fun h2 ⟨hrm2, _⟩ ↦ ⟨h2, hrm2⟩)

/-- Zero-weight characterization when `I.sup Finset.card < 2`: no codeword has weight `w`
satisfying `2 * w = 3 * 2 ^ (m - I.sup Finset.card)`. -/
theorem weightDistribution_three_halves_eq_zero_of_lt_two {m : ℕ}
    {I : Finset (Finset (Fin m))} (hr2 : I.sup Finset.card < 2)
    (w : ℕ) (hw : 2 * w = 3 * 2 ^ (m - I.sup Finset.card)) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution w = 0 :=
  weightDistribution_three_halves_eq_zero_aux (fun ⟨h, _⟩ ↦ by omega) w hw

/-- Zero-weight characterization when `m < I.sup Finset.card + 2`: no codeword has weight `w`
satisfying `2 * w = 3 * 2 ^ (m - I.sup Finset.card)`. -/
theorem weightDistribution_three_halves_eq_zero_of_lt_add_two {m : ℕ}
    {I : Finset (Finset (Fin m))} (hlt : m < I.sup Finset.card + 2)
    (w : ℕ) (hw : 2 * w = 3 * 2 ^ (m - I.sup Finset.card)) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution w = 0 :=
  weightDistribution_three_halves_eq_zero_aux (fun ⟨_, h⟩ ↦ by omega) w hw

/-- Concrete Reed–Muller evaluation:
`(reedMullerCode (ZMod 2) 2 4 : Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 6 = 448`. -/
theorem weightDistribution_three_halves_reedMullerCode_two_four :
    (reedMullerCode (ZMod 2) 2 4 : Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 6 = 448 := by
  let I : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Finset (Fin 4))).filter (·.card ≤ 2)
  have hmain := weightDistribution_three_halves_monomialCode (I := I) (fun f g hf hgf ↦
    mem_filter.mpr ⟨mem_univ g, (monomialRelLE_card_le hgf).trans (mem_filter.mp hf).2⟩)
    (by decide) (by decide)
  rw [show I.sup Finset.card = 2 from by decide, show 3 * 2 ^ (4 - 2 - 1) = 6 by decide,
    sum_threeHalvesSymPairs_eq_sum_threeHalvesOrderedPairs, show threeHalvesOrderedPairs I 2 =
      {({0, 1}, {2, 3}), ({0, 2}, {1, 3}), ({1, 2}, {0, 3})} from by decide] at hmain
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← monomialCode_filter_card_le_eq_reedMullerCode 4 2]
  exact hmain.trans (by decide)

/-- Proper non-Reed–Muller decreasing monomial set in `m = 4` variables obtained by removing
`{2, 3}` and `{1, 3}` from `RM(2, 4)` (`9` generators). -/
def subcodeFourSet : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Finset (Fin 4))).filter (·.card ≤ 2) \ {{2, 3}, {1, 3}}

/-- Definitional formula for `subcodeFourSet`. -/
theorem subcodeFourSet_def :
    subcodeFourSet =
      (Finset.univ : Finset (Finset (Fin 4))).filter (·.card ≤ 2) \ {{2, 3}, {1, 3}} := (rfl)

/-- Non-RM decreasing subcode evaluation: `subcodeFourSet` has exactly `64` codewords of weight
`1.5 * w_min = 6`. -/
theorem weightDistribution_three_halves_subcode_four :
    (monomialCode subcodeFourSet : Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 6 = 64 := by
  have hdec : IsDecreasingMonomialSet subcodeFourSet := fun f g hf hgf ↦ by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ g,
      (monomialRelLE_card_le hgf).trans (mem_filter.mp (mem_sdiff.mp hf).1).2⟩, fun hbad ↦ ?_⟩
    have hfs := (by decide : ∀ f ∈ subcodeFourSet, ∑ i ∈ f, (i : ℕ) ≤ 3) f hf
    have hf2 : f.card ≤ 2 := (mem_filter.mp (mem_sdiff.mp hf).1).2
    have hgf_c := monomialRelLE_card_le hgf
    have hg24 : g.card = 2 ∧ 4 ≤ ∑ i ∈ g, (i : ℕ) :=
      (mem_insert.mp hbad).elim (· ▸ by decide) (mem_singleton.mp · ▸ by decide)
    have := monomialShiftLE_sum_le
      ((monomialRelLE_iff_monomialShiftLE_of_card_eq (by omega)).mp hgf)
    omega
  have hmain := weightDistribution_three_halves_monomialCode hdec (by decide) (by decide)
  rw [show subcodeFourSet.sup Finset.card = 2 from by decide,
    show 3 * 2 ^ (4 - 2 - 1) = 6 by decide, sum_threeHalvesSymPairs_eq_sum_threeHalvesOrderedPairs,
    show threeHalvesOrderedPairs subcodeFourSet 2 = {({1, 2}, {0, 3})} from by decide] at hmain
  exact hmain.trans (by decide)

end MainTheorems

end

end Papers.arxiv_2506_15467
