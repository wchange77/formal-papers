module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Fatime Rasiti, Patrick
   Schnider, "Computing Enclosing Depth", arXiv:2402.12371, https://arxiv.org/abs/2402.12371.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12371.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Higher-Dimensional Halfspace Duality and Counterexamples (`arXiv:2402.12371`, Section 3)

Dual-cone characterization of `⋂_i H_i = {q}`, Lemma 6 (`lem:union_vs_intersection`,
`main.tex:217-219`), compiling counterexamples to the literal statements of Lemmas 4, 7, and 8,
and sharp repairs of Lemma 7 (`lem:reformulation`, `main.tex:223-232`) and Lemma 8
(`lem:trivial_intersection`, `main.tex:236-242`).
-/

public section

namespace Papers.arxiv_2402_12371

open Function
open scoped BigOperators RealInnerProductSpace

section DualConeEngine

variable {d : ℕ}

/-- Helper: a `d`-element family spanning `ℝ^d` is linearly independent. -/
private theorem linearIndependent_of_span_eq_top_of_card_eq {ι : Type*} [Fintype ι]
    {b : ι → EuclideanSpace ℝ (Fin d)} (hcard : Fintype.card ι = d)
    (htop : Submodule.span ℝ (Set.range b) = ⊤) : LinearIndependent ℝ b := by
  have hker : Module.finrank ℝ (LinearMap.ker (Fintype.linearCombination ℝ b)) = 0 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℝ b)
    rw [Fintype.range_linearCombination, htop, finrank_top, finrank_euclideanSpace_fin,
      Module.finrank_fintype_fun_eq_card, hcard] at hrk
    omega
  exact Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hmem : g ∈ LinearMap.ker (Fintype.linearCombination ℝ b) := by
      simpa [LinearMap.mem_ker, Fintype.linearCombination_apply] using hg
    have hbot : LinearMap.ker (Fintype.linearCombination ℝ b) = ⊥ :=
      Submodule.finrank_eq_zero.mp hker
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrFun hmem

/-- Given a basis `b : ι → ℝ^d` (`Fintype.card ι = d`) and target values `y : ι → ℝ`, there exists
a vector `w : ℝ^d` satisfying `⟪b i, w⟫_ℝ = y i` for all `i`. -/
theorem exists_inner_eq_of_linearIndependent {ι : Type*} [Fintype ι]
    {b : ι → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ b)
    (hcard : Fintype.card ι = d) (y : ι → ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin d), ∀ i, inner ℝ (b i) w = y i := by
  let B : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' b hli (by rw [finrank_euclideanSpace_fin, hcard])
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := B.constr ℝ y
  let fc : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨f, LinearMap.continuous_of_finiteDimensional f⟩
  let w : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm fc
  refine ⟨w, fun i ↦ ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  change f (b i) = y i
  have hBi : B i = b i := by
    change basisOfLinearIndependentOfCardEqFinrank' b hli _ i = b i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rw [← hBi]
  exact B.constr_basis ℝ y i

/-- For `d + 1` closed halfspaces `H` through `q` in `ℝ^d`, `⋂ i, (H i).carrier = {q}` iff their
normals span `ℝ^d` and satisfy a strictly positive linear dependence `∑ i, μ i • (H i).normal = 0`
(`μ i > 0`). -/
theorem iInter_carrier_eq_singleton_iff_exists_pos_linear_dep
    {q : EuclideanSpace ℝ (Fin d)} {H : Fin (d + 1) → ClosedHalfspace d q} :
    (⋂ i, (H i).carrier) = {q} ↔
      Submodule.span ℝ (Set.range (fun i ↦ (H i).normal)) = ⊤ ∧
        ∃ μ : Fin (d + 1) → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i • (H i).normal = 0 := by
  classical
  constructor
  · intro hinter
    -- Step 1: The normals span `ℝ^d`.
    have hspan : Submodule.span ℝ (Set.range (fun i ↦ (H i).normal)) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro v hv
      have hmem : q + v ∈ ⋂ i, (H i).carrier := by
        rw [Set.mem_iInter]
        intro i
        rw [ClosedHalfspace.mem_carrier_iff, add_sub_cancel_left]
        have horth := (Submodule.mem_orthogonal' _ v).mp hv (H i).normal
          (Submodule.subset_span ⟨i, rfl⟩)
        rw [real_inner_comm] at horth
        exact le_of_eq horth.symm
      rw [hinter, Set.mem_singleton_iff] at hmem
      have : v = 0 := by
        have := congrArg (· - q) hmem
        simpa using this
      exact this
    -- Step 2: There is a nontrivial linear dependence among the `d + 1` normals in `ℝ^d`.
    have hnotli : ¬ LinearIndependent ℝ (fun i : Fin (d + 1) ↦ (H i).normal) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
      omega
    rw [Fintype.linearIndependent_iff] at hnotli
    push Not at hnotli
    rcases hnotli with ⟨μ, hμsum, k₀, hμk₀⟩
    -- Step 3: Every `μ k ≠ 0`, and every `d`-subset of normals is linearly independent.
    have hμne : ∀ k : Fin (d + 1), μ k ≠ 0 := by
      intro k hμk
      have hnotli_k : ¬ LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠
        k} ↦ (H i.1).normal) := by
        intro hli_k
        have hsub : ∑ i : {i : Fin (d + 1) // i ≠ k}, μ i.1 • (H i.1).normal = 0 := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
            (fun i ↦ μ i • (H i).normal) (Finset.mem_univ k)
          rw [hμk, zero_smul, zero_add, hμsum] at h1
          rw [← h1]
          refine Finset.sum_bij (fun i _ ↦ i.1)
            (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
            (fun a _ b _ h ↦ Subtype.ext h)
            (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have hall := Fintype.linearIndependent_iff.mp hli_k (fun i ↦ μ i.1) hsub
        have hk₀ne : k₀ ≠ k := fun h ↦ hμk₀ (h ▸ hμk)
        exact hμk₀ (hall ⟨k₀, hk₀ne⟩)
      have hspan_lt : Submodule.span ℝ (Set.range (fun i : {i : Fin (d + 1) // i ≠ k} ↦
          (H i.1).normal)) ≠ ⊤ := by
        intro htop
        apply hnotli_k
        have hcard : Fintype.card {i : Fin (d + 1) // i ≠ k} = d := by
          simp [Fintype.card_subtype_compl]
        exact linearIndependent_of_span_eq_top_of_card_eq hcard htop
      have horth_ne : (Submodule.span ℝ (Set.range (fun i : {i : Fin (d + 1) // i ≠ k} ↦
          (H i.1).normal)))ᗮ ≠ ⊥ :=
        fun hbot ↦ hspan_lt (Submodule.orthogonal_eq_bot_iff.mp hbot)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      let w : EuclideanSpace ℝ (Fin d) := if 0 ≤ inner ℝ (H k).normal v then v else -v
      have hw_ne : w ≠ 0 := by
        dsimp [w]; split_ifs
        · exact hv_ne
        · exact neg_ne_zero.mpr hv_ne
      have hw_in : q + w ∈ ⋂ i, (H i).carrier := by
        rw [Set.mem_iInter]
        intro i
        rw [ClosedHalfspace.mem_carrier_iff, add_sub_cancel_left]
        by_cases hik : i = k
        · subst hik
          dsimp [w]; split_ifs with h
          · exact h
          · rw [inner_neg_right]; linarith
        · have horth := (Submodule.mem_orthogonal' _ v).mp hv_mem (H i).normal
            (Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩)
          rw [real_inner_comm] at horth
          dsimp [w]; split_ifs
          · exact le_of_eq horth.symm
          · rw [inner_neg_right, horth, neg_zero]
      rw [hinter, Set.mem_singleton_iff] at hw_in
      exact hw_ne (by have := congrArg (· - q) hw_in; simpa using this)
    have hli_drop : ∀ k : Fin (d + 1),
        LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ k} ↦ (H i.1).normal) := by
      intro k
      have hspan_k : Submodule.span ℝ
          (Set.range (fun i : {i : Fin (d + 1) // i ≠ k} ↦ (H i.1).normal)) = ⊤ := by
        rw [← hspan]
        apply le_antisymm
        · refine Submodule.span_mono ?_
          rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hik : i = k
          · subst hik
            have hsol : (H i).normal =
                ∑ j ∈ Finset.univ.erase i, (-(μ i)⁻¹ * μ j) • (H j).normal := by
              have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
                (fun j ↦ μ j • (H j).normal) (Finset.mem_univ i)
              rw [hμsum] at h1
              have h2 : μ i • (H i).normal = -(∑ j ∈ Finset.univ.erase i, μ j • (H j).normal) :=
                eq_neg_of_add_eq_zero_left h1
              calc
                (H i).normal = (μ i)⁻¹ • (μ i • (H i).normal) := by
                  rw [inv_smul_smul₀ (hμne i)]
                _ = (μ i)⁻¹ • (-(∑ j ∈ Finset.univ.erase i, μ j • (H j).normal)) := by rw [h2]
                _ = ∑ j ∈ Finset.univ.erase i, (-(μ i)⁻¹ * μ j) • (H j).normal := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [← neg_smul, smul_smul, neg_mul]
            dsimp only
            rw [hsol]
            refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
            exact Submodule.subset_span ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, rfl⟩
          · exact Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩
      have hcard : Fintype.card {i : Fin (d + 1) // i ≠ k} = d := by
        simp [Fintype.card_subtype_compl]
      exact linearIndependent_of_span_eq_top_of_card_eq hcard hspan_k
    -- Step 4: All `μ i` have the same strict sign.
    have hsame_sign : ∀ a b : Fin (d + 1), 0 < μ a * μ b := by
      intro a b
      by_contra hle
      have hneg : μ a * μ b < 0 := lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero (hμne a) (hμne b))
      have hab : a ≠ b := by
        rintro rfl
        linarith [mul_self_pos.mpr (hμne a)]
      have hcard : Fintype.card {i : Fin (d + 1) // i ≠ b} = d := by
        simp [Fintype.card_subtype_compl]
      obtain ⟨w, hw⟩ := exists_inner_eq_of_linearIndependent (hli_drop b) hcard
        (fun i ↦ if i.1 = a then 1 else 0)
      have hsum_w : ∑ i : Fin (d + 1), μ i * inner ℝ (H i).normal w = 0 := by
        have := congrArg (fun u ↦ inner ℝ u w) hμsum
        simpa [sum_inner, inner_smul_left] using this
      have hwb : inner ℝ (H b).normal w = -(μ a / μ b) := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
          (fun i ↦ μ i * inner ℝ (H i).normal w) (Finset.mem_univ b)
        rw [hsum_w] at hsplit
        have herase : ∑ i ∈ Finset.univ.erase b, μ i * inner ℝ (H i).normal w = μ a := by
          rw [Finset.sum_eq_single a]
          · have ha : inner ℝ (H a).normal w = 1 := by simpa using hw ⟨a, hab⟩
            rw [ha, mul_one]
          · intro c hc hca
            have hc' : inner ℝ (H c).normal w = 0 := by
              simpa [hca] using hw ⟨c, (Finset.mem_erase.mp hc).1⟩
            rw [hc', mul_zero]
          · intro ha_not; exact False.elim (ha_not (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩))
        rw [herase] at hsplit
        have hmb : μ b ≠ 0 := hμne b
        field_simp [hmb]
        linarith
      have hwb_pos : 0 < inner ℝ (H b).normal w := by
        rw [hwb, neg_pos, div_neg_iff]
        rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; exact ⟨h1, h2⟩
      have hw_in : q + w ∈ ⋂ i, (H i).carrier := by
        rw [Set.mem_iInter]
        intro i
        rw [ClosedHalfspace.mem_carrier_iff, add_sub_cancel_left]
        by_cases hib : i = b
        · subst hib; exact hwb_pos.le
        · have hi := hw ⟨i, hib⟩
          split_ifs at hi <;> linarith
      rw [hinter, Set.mem_singleton_iff] at hw_in
      have hw0 : w = 0 := by have := congrArg (· - q) hw_in; simpa using this
      have ha1 := hw ⟨a, hab⟩
      simp [hw0] at ha1
    refine ⟨hspan, ?_⟩
    rcases lt_or_gt_of_ne (hμne 0) with h0neg | h0pos
    · refine ⟨fun i ↦ -μ i, fun i ↦ ?_, by simp [Finset.sum_neg_distrib, hμsum]⟩
      have := hsame_sign 0 i
      nlinarith
    · refine ⟨μ, fun i ↦ ?_, hμsum⟩
      have := hsame_sign 0 i
      nlinarith
  · rintro ⟨hspan, μ, hμpos, hμsum⟩
    ext x
    simp only [Set.mem_iInter, ClosedHalfspace.mem_carrier_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hsum0 : ∑ i : Fin (d + 1), μ i * inner ℝ (H i).normal (x - q) = 0 := by
        have := congrArg (fun u ↦ inner ℝ u (x - q)) hμsum
        simpa [sum_inner, inner_smul_left] using this
      have hall0 : ∀ i : Fin (d + 1), inner ℝ (H i).normal (x - q) = 0 := by
        intro i
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
            0 ≤ μ j * inner ℝ (H j).normal (x - q) :=
          fun j _ ↦ mul_nonneg (hμpos j).le (hx j)
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hzero).resolve_left (hμpos i).ne'
      have horth : x - q ∈ (Submodule.span ℝ (Set.range (fun i ↦ (H i).normal)))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨i, rfl⟩; exact hall0 i
        · simp
        · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
      rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
      exact sub_eq_zero.mp horth
    · rintro rfl i
      simp

/-- Any `d + 1` closed halfspaces through `q` with `⋂ i, (H i).carrier = {q}` are automatically in
general position. -/
theorem halfspacesInGeneralPosition_of_iInter_eq_singleton
    {q : EuclideanSpace ℝ (Fin d)} {H : Fin (d + 1) → ClosedHalfspace d q}
    (hinter : (⋂ i, (H i).carrier) = {q}) : HalfspacesInGeneralPosition H := by
  classical
  obtain ⟨hspan, μ, hμpos, hμsum⟩ :=
    iInter_carrier_eq_singleton_iff_exists_pos_linear_dep.mp hinter
  rw [halfspacesInGeneralPosition_iff]
  intro s hs
  have hnotuniv : s ≠ Finset.univ := by
    intro hu; rw [hu, Finset.card_univ, Fintype.card_fin] at hs; omega
  obtain ⟨k, hk⟩ : ∃ k : Fin (d + 1), k ∉ s := by
    by_contra h; push Not at h
    exact hnotuniv (Finset.eq_univ_iff_forall.mpr h)
  have hspan_k : Submodule.span ℝ
      (Set.range (fun i : {i : Fin (d + 1) // i ≠ k} ↦ (H i.1).normal)) = ⊤ := by
    rw [← hspan]
    apply le_antisymm
    · refine Submodule.span_mono ?_; rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hik : i = k
      · subst hik
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
          (fun j ↦ μ j • (H j).normal) (Finset.mem_univ i)
        rw [hμsum] at h1
        have h2 : μ i • (H i).normal = -(∑ j ∈ Finset.univ.erase i, μ j • (H j).normal) :=
          eq_neg_of_add_eq_zero_left h1
        have hsol : (H i).normal =
            ∑ j ∈ Finset.univ.erase i, (-(μ i)⁻¹ * μ j) • (H j).normal := by
          calc
            (H i).normal = (μ i)⁻¹ • (μ i • (H i).normal) := by
              rw [inv_smul_smul₀ (hμpos i).ne']
            _ = (μ i)⁻¹ • (-(∑ j ∈ Finset.univ.erase i, μ j • (H j).normal)) := by rw [h2]
            _ = ∑ j ∈ Finset.univ.erase i, (-(μ i)⁻¹ * μ j) • (H j).normal := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← neg_smul, smul_smul, neg_mul]
        dsimp only
        rw [hsol]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩
  have hli_k : LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ k} ↦ (H i.1).normal) := by
    have hcard : Fintype.card {i : Fin (d + 1) // i ≠ k} = d := by
      simp [Fintype.card_subtype_compl]
    exact linearIndependent_of_span_eq_top_of_card_eq hcard hspan_k
  let e : s ↪ {i : Fin (d + 1) // i ≠ k} :=
    ⟨fun i ↦ ⟨i.1, fun h ↦ hk (h ▸ i.2)⟩,
      fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  exact hli_k.comp e e.injective

/-- **Lemma 6 (`lem:union_vs_intersection`, `main.tex:217-219`)**: Let `H₁, …, H_{d+1}` be `d + 1`
closed halfspaces in `ℝ^d` in general position, all containing `q` on their boundary.
Then `⋃ i, H_i = ℝ^d` if and only if `⋂ i, H_i = {q}`. -/
theorem iUnion_halfspaces_eq_univ_iff_iInter_eq_singleton
    {q : EuclideanSpace ℝ (Fin d)} {H : Fin (d + 1) → ClosedHalfspace d q}
    (hgp : HalfspacesInGeneralPosition H) :
    (⋃ i, (H i).carrier) = Set.univ ↔ (⋂ i, (H i).carrier) = {q} := by
  classical
  -- Step 1: General position gives a nontrivial linear dependence `∑ i, μ i • (H i).normal = 0`
  -- with every `μ i ≠ 0`, and every `d`-subset of normals is a basis of `ℝ^d`.
  have hnotli : ¬ LinearIndependent ℝ (fun i : Fin (d + 1) ↦ (H i).normal) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnotli
  push Not at hnotli
  rcases hnotli with ⟨μ, hμsum, k₀, hμk₀⟩
  have hli_drop : ∀ k : Fin (d + 1),
      LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ k} ↦ (H i.1).normal) := by
    intro k
    let s : Finset (Fin (d + 1)) := Finset.univ.erase k
    have hs : s.card ≤ d := by simp [s]
    have hli_s := halfspacesInGeneralPosition_iff.mp hgp s hs
    let e : {i : Fin (d + 1) // i ≠ k} ↪ s :=
      ⟨fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩,
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    exact hli_s.comp e e.injective
  have hμne : ∀ k : Fin (d + 1), μ k ≠ 0 := by
    intro k hμk
    have hsub : ∑ i : {i : Fin (d + 1) // i ≠ k}, μ i.1 • (H i.1).normal = 0 := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
        (fun i ↦ μ i • (H i).normal) (Finset.mem_univ k)
      rw [hμk, zero_smul, zero_add, hμsum] at h1
      rw [← h1]
      refine Finset.sum_bij (fun i _ ↦ i.1)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hall := Fintype.linearIndependent_iff.mp (hli_drop k) (fun i ↦ μ i.1) hsub
    exact hμk₀ (hall ⟨k₀, fun h ↦ hμk₀ (h ▸ hμk)⟩)
  have hspan : Submodule.span ℝ (Set.range (fun i ↦ (H i).normal)) = ⊤ := by
    have hli0 := hli_drop 0
    have hcard : Fintype.card {i : Fin (d + 1) // i ≠ 0} = d := by
      simp [Fintype.card_subtype_compl]
    have hfr : Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun i : {i : Fin (d + 1) // i ≠ 0} ↦ (H i.1).normal))) = d := by
      rw [finrank_span_eq_card hli0, hcard]
    have htop0 : Submodule.span ℝ
        (Set.range (fun i : {i : Fin (d + 1) // i ≠ 0} ↦ (H i.1).normal)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfr, finrank_euclideanSpace_fin])
    refine top_unique ?_
    rw [← htop0]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩
  -- Step 2: Check both sides according to whether all `μ i` share the same sign.
  constructor
  · intro hunion
    rw [iInter_carrier_eq_singleton_iff_exists_pos_linear_dep]
    refine ⟨hspan, ?_⟩
    by_cases hsame : ∀ a b : Fin (d + 1), 0 < μ a * μ b
    · rcases lt_or_gt_of_ne (hμne 0) with h0neg | h0pos
      · exact ⟨fun i ↦ -μ i, fun i ↦ by have := hsame 0 i; nlinarith,
          by simp [Finset.sum_neg_distrib, hμsum]⟩
      · exact ⟨μ, fun i ↦ by have := hsame 0 i; nlinarith, hμsum⟩
    · exfalso
      push Not at hsame
      rcases hsame with ⟨a, b, hab_le⟩
      have hab_neg : μ a * μ b < 0 := lt_of_le_of_ne hab_le (mul_ne_zero (hμne a) (hμne b))
      -- WLOG `μ a > 0` and `μ b < 0` (swap if `μ a < 0`).
      have hex_opp : ∃ p m : Fin (d + 1), 0 < μ p ∧ μ m < 0 := by
        rcases mul_neg_iff.mp hab_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨a, b, h1, h2⟩
        · exact ⟨b, a, h2, h1⟩
      rcases hex_opp with ⟨p, m, hμp, hμm⟩
      have hpm : p ≠ m := fun h ↦ by linarith [h ▸ hμp]
      let M : ℝ := ∑ i : {i : Fin (d + 1) // i ≠ m}, |μ i.1|
      let y : {i : Fin (d + 1) // i ≠ m} → ℝ :=
        fun i ↦ if i.1 = p then -((1 + M) / μ p) else -1
      have hcard : Fintype.card {i : Fin (d + 1) // i ≠ m} = d := by
        simp [Fintype.card_subtype_compl]
      obtain ⟨u, hu⟩ := exists_inner_eq_of_linearIndependent (hli_drop m) hcard y
      have hu_neg_ne : ∀ i : Fin (d + 1), i ≠ m → inner ℝ (H i).normal u < 0 := by
        intro i him
        rw [hu ⟨i, him⟩]
        dsimp [y]
        split_ifs
        · have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hpos : 0 < (1 + M) / μ p := div_pos (by linarith) hμp
          linarith
        · norm_num
      have hsum_u : ∑ i : Fin (d + 1), μ i * inner ℝ (H i).normal u = 0 := by
        have := congrArg (fun z ↦ inner ℝ z u) hμsum
        simpa [sum_inner, inner_smul_left] using this
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
        (fun i ↦ μ i * inner ℝ (H i).normal u) (Finset.mem_univ m)
      rw [hsum_u] at hsplit
      have herase_neg : ∑ i ∈ Finset.univ.erase m, μ i * inner ℝ (H i).normal u < 0 := by
        have hbij : ∑ i ∈ Finset.univ.erase m, μ i * inner ℝ (H i).normal u =
            ∑ i : {i : Fin (d + 1) // i ≠ m}, μ i.1 * y i := by
          refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
            (fun i hi ↦ by rw [hu ⟨i, (Finset.mem_erase.mp hi).1⟩])
        rw [hbij]
        let pSub : {i : Fin (d + 1) // i ≠ m} := ⟨p, hpm⟩
        have hp_mem : pSub ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hp_mem]
        have hterm_p : μ p * y pSub = -(1 + M) := by
          simp only [pSub, y, ↓reduceIte]
          field_simp [hμp.ne']
        have hrest_le : ∑ i ∈ Finset.univ.erase pSub, μ i.1 * y i ≤ M := by
          calc
            ∑ i ∈ Finset.univ.erase pSub, μ i.1 * y i
              ≤ ∑ i ∈ Finset.univ.erase pSub, |μ i.1| := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hne : i.1 ≠ p := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
                simp only [y, hne, ↓reduceIte, mul_neg, mul_one]
                exact neg_le_abs (μ i.1)
            _ ≤ M := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ abs_nonneg _)
        linarith
      have hum_neg : inner ℝ (H m).normal u < 0 := by nlinarith
      have hmem : q + u ∈ ⋃ i, (H i).carrier := by rw [hunion]; trivial
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      rw [ClosedHalfspace.mem_carrier_iff, add_sub_cancel_left] at hi
      by_cases him : i = m
      · subst him; linarith
      · linarith [hu_neg_ne i him]
  · intro hinter
    obtain ⟨_, ν, hνpos, hνsum⟩ :=
      iInter_carrier_eq_singleton_iff_exists_pos_linear_dep.mp hinter
    ext x
    simp only [Set.mem_iUnion, ClosedHalfspace.mem_carrier_iff, Set.mem_univ, iff_true]
    by_contra hnot
    push Not at hnot
    have hsum0 : ∑ i : Fin (d + 1), ν i * inner ℝ (H i).normal (x - q) = 0 := by
      have := congrArg (fun z ↦ inner ℝ z (x - q)) hνsum
      simpa [sum_inner, inner_smul_left] using this
    have hsum_neg : ∑ i : Fin (d + 1), ν i * inner ℝ (H i).normal (x - q) < 0 := by
      refine Finset.sum_neg (fun i _ ↦ mul_neg_of_pos_of_neg (hνpos i) (hnot i))
        Finset.univ_nonempty
    linarith

end DualConeEngine

section ReformulationAndCounterexamples

/-- Helper: `euc2 a b` constructs the planar point `(a, b) ∈ EuclideanSpace ℝ (Fin 2)`. -/
private def euc2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private lemma euc2_apply_zero (a b : ℝ) : euc2 a b 0 = a := rfl
private lemma euc2_apply_one (a b : ℝ) : euc2 a b 1 = b := rfl

private lemma inner_euc2 (a₁ a₂ b₁ b₂ : ℝ) :
    inner ℝ (euc2 a₁ a₂) (euc2 b₁ b₂) = a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [euc2, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma affineIndependent_euc2_triple {a b c : EuclideanSpace ℝ (Fin 2)}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g ⟨1, by decide⟩ * (b 0 - a 0) + g ⟨2, by decide⟩ * (c 0 - a 0) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hsum :
        (∑ j : {j : Fin 3 // j ≠ 0}, g j • (![a, b, c] j.1 -ᵥ ![a, b, c] 0)) 0 =
        g ⟨1, by decide⟩ * (b 0 - a 0) + g ⟨2, by decide⟩ * (c 0 - a 0) := by
      have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp [vsub_eq_sub]
    rw [hsum, PiLp.zero_apply] at this
    exact this
  have h1 : g ⟨1, by decide⟩ * (b 1 - a 1) + g ⟨2, by decide⟩ * (c 1 - a 1) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    have hsum :
        (∑ j : {j : Fin 3 // j ≠ 0}, g j • (![a, b, c] j.1 -ᵥ ![a, b, c] 0)) 1 =
        g ⟨1, by decide⟩ * (b 1 - a 1) + g ⟨2, by decide⟩ * (c 1 - a 1) := by
      have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp [vsub_eq_sub]
    rw [hsum, PiLp.zero_apply] at this
    exact this
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    have : g ⟨1, by decide⟩ * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      linear_combination (c 1 - a 1) * h0 - (c 0 - a 0) * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have : g ⟨2, by decide⟩ * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      linear_combination -(b 1 - a 1) * h0 + (b 0 - a 0) * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  rcases i with ⟨idx, hidx⟩
  fin_cases idx
  · exact (hidx rfl).elim
  · exact hg1
  · exact hg2

/-- A finite planar point set `A ⊂ ℝ²` is in general position if every three distinct points of
`A` have nonzero signed triangle area. -/
theorem inGeneralPositionSet_of_finset_card_le_three
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → c ≠ a →
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    InGeneralPositionSet (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [inGeneralPositionSet_iff]
  intro T hTA hTcard
  have hTA' : T ⊆ A := Finset.coe_subset.mp hTA
  by_cases h0 : T.card = 0
  · rw [Finset.card_eq_zero] at h0; subst h0
    exact affineIndependent_of_subsingleton ℝ _
  by_cases h1 : T.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
    exact affineIndependent_of_subsingleton ℝ _
  by_cases h2 : T.card = 2
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hpair : AffineIndependent ℝ ![a, b] := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 2)]
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have huniv : (Finset.univ : Finset {j : Fin 2 // j ≠ 0}) = {⟨1, by decide⟩} := by decide
      rw [huniv, Finset.sum_singleton] at hg
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hg1 : g ⟨1, by decide⟩ = 0 :=
        (smul_eq_zero.mp (by simpa [vsub_eq_sub] using hg)).resolve_right hne
      rcases i with ⟨idx, hidx⟩
      fin_cases idx
      · exact (hidx rfl).elim
      · exact hg1
    let e : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ↪ Fin 2 :=
      ⟨fun x ↦ if x.1 = a then 0 else 1, fun x y h ↦ by
        apply Subtype.ext
        have hx := x.2; have hy := y.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          simp [hx, hy, hab.symm] at h ⊢⟩
    convert hpair.comp_embedding e using 1
    funext x
    change (x : EuclideanSpace ℝ (Fin 2)) = ![a, b] (if x.1 = a then 0 else 1)
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · simp [hx]
    · have hx' := Finset.mem_singleton.mp hx
      simp [hx', hab.symm]
  · have h3c : T.card = 3 := by omega
    rcases Finset.card_eq_three.mp h3c with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have htri := affineIndependent_euc2_triple (h3 a (hTA' (by simp)) b (hTA' (by simp))
      c (hTA' (by simp)) hab hbc hac.symm)
    let e : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ↪ Fin 3 :=
      ⟨fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2, fun x y h ↦ by
        apply Subtype.ext
        have hx := x.2; have hy := y.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          simp [hx, hy, hab.symm, hac.symm, hbc.symm] at h ⊢⟩
    convert htri.comp_embedding e using 1
    funext x
    change (x : EuclideanSpace ℝ (Fin 2)) =
      ![a, b, c] (if x.1 = a then 0 else if x.1 = b then 1 else 2)
    have hx := x.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · simp [hx]
    · simp [hx, hab.symm]
    · simp [hx, hac.symm, hbc.symm]

/-- **Counterexample to the literal statement of Lemma 4 (`lem:halfspaces`, `main.tex:197-201`)**:
When `S₁, …, S_{d+1} ⊂ S` is a strict inclusion (`S` contains a point outside `⋃ i, S_i`), no
`d + 1` closed halfspaces can simultaneously satisfy `H⁻_i ∩ S = S_i` for all `i` and
`⋃ i, H⁻_i = ℝ^d`. -/
theorem lem_halfspaces_counterexample :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2))
      (S_part : Fin 3 → Finset (EuclideanSpace ℝ (Fin 2))),
      InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      q ∉ S ∧
      (∀ i, S_part i ⊆ S) ∧
      KEncloses 1 S_part q ∧
      ¬ ∃ H : Fin 3 → ClosedHalfspace 2 q,
          (∀ i, (H i).carrier ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) = (S_part i : Set _)) ∧
          (⋃ i, (H i).carrier) = Set.univ := by
  let q : EuclideanSpace ℝ (Fin 2) := euc2 0 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := euc2 1 0
  let p₂ : EuclideanSpace ℝ (Fin 2) := euc2 (-1) 2
  let p₃ : EuclideanSpace ℝ (Fin 2) := euc2 (-1) (-2)
  let p₄ : EuclideanSpace ℝ (Fin 2) := euc2 2 3
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {p₁, p₂, p₃, p₄}
  let S_part : Fin 3 → Finset (EuclideanSpace ℝ (Fin 2)) := ![{p₁}, {p₂}, {p₃}]
  have hne : ∀ x y : EuclideanSpace ℝ (Fin 2), (x 0 ≠ y 0 ∨ x 1 ≠ y 1) → x ≠ y := by
    intro x y h heq
    rcases h with h | h
    · exact h (congrArg (fun z ↦ z 0) heq)
    · exact h (congrArg (fun z ↦ z 1) heq)
  refine ⟨S, q, S_part, ?_, ?_, ?_, ?_, ?_⟩
  · -- General position of `{q, p₁, p₂, p₃, p₄}`
    have hA : insert q (S : Set (EuclideanSpace ℝ (Fin 2))) =
        (({q, p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
      ext x; simp [S]
    rw [hA]
    refine inGeneralPositionSet_of_finset_card_le_three fun a ha b hb c hc hab hbc hca ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (hab rfl).elim
      | exact (hbc rfl).elim
      | exact (hca rfl).elim
      | norm_num [q, p₁, p₂, p₃, p₄, euc2]
  · intro hqS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with h | h | h | h
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [q, p₁, euc2] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [q, p₂, euc2] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [q, p₃, euc2] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [q, p₄, euc2] at this
  · intro i; fin_cases i <;> simp [S, S_part]
  · rw [kEncloses_iff, encloses_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | (change Disjoint _ _; dsimp [S_part]; rw [Finset.disjoint_singleton]
           apply hne; norm_num [p₁, p₂, p₃, euc2])
    · intro p hp
      have hp0 : p 0 = p₁ := Finset.mem_singleton.mp (hp 0)
      have hp1 : p 1 = p₂ := Finset.mem_singleton.mp (hp 1)
      have hp2 : p 2 = p₃ := Finset.mem_singleton.mp (hp 2)
      rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, ![(1 / 2 : ℝ), 1 / 4, 1 / 4], fun i _ ↦ by fin_cases i <;> norm_num,
        by simp [Fin.sum_univ_three]; norm_num, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        (by simp [Fin.sum_univ_three]; norm_num), Fin.sum_univ_three]
      ext k
      fin_cases k <;> norm_num [hp0, hp1, hp2, q, p₁, p₂, p₃, euc2]
    · intro i; fin_cases i <;> simp [S_part]
  · rintro ⟨H, hcap, hunion⟩
    have hp4_in : p₄ ∈ ⋃ i, (H i).carrier := by rw [hunion]; trivial
    rcases Set.mem_iUnion.mp hp4_in with ⟨i, hi⟩
    have hp4_S : p₄ ∈ (H i).carrier ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      ⟨hi, Finset.mem_coe.mpr (by simp [S])⟩
    rw [hcap i] at hp4_S
    fin_cases i <;>
      (dsimp [S_part] at hp4_S
       have hp4_eq := Finset.mem_singleton.mp (Finset.mem_coe.mp hp4_S)
       have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp4_eq
       norm_num [p₁, p₂, p₃, p₄, euc2] at h0)

/-- **Counterexample to the literal statement of Lemma 7 (`lem:reformulation`,
`main.tex:223-232`)**:
Because `H⁺_i = closure (H⁻_i)ᶜ` shares the boundary hyperplane with `H⁻_i`, a point of `S` lying
on `∂ H⁻_1` satisfies the RHS (`(⋂_{j ≠ i} H⁺_j) ∩ S = S_i` and `⋂_i H⁺_i = {q}`) while failing the
LHS (`H⁻_1 ∩ S ≠ S_1`), even when `S₁, S₂, S₃` are pairwise disjoint nonempty singletons with
`S = S₁ ∪ S₂ ∪ S₃` and `S ∪ {q}` in general position. -/
theorem lem_reformulation_counterexample :
    ∃ (q : EuclideanSpace ℝ (Fin 2)) (S_part : Fin 3 → Finset (EuclideanSpace ℝ (Fin 2)))
      (H : Fin 3 → ClosedHalfspace 2 q),
      let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.biUnion S_part
      InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      q ∉ S ∧
      Pairwise (Disjoint on S_part) ∧
      (∀ i, (S_part i).Nonempty) ∧
      HalfspacesInGeneralPosition H ∧
      ((∀ i, (⋂ j ≠ i, (H j).opposite.carrier) ∩ (S : Set _) = (S_part i : Set _)) ∧
        (⋂ i, (H i).opposite.carrier) = {q}) ∧
      ¬ ((∀ i, (H i).carrier ∩ (S : Set _) = (S_part i : Set _)) ∧
        (⋃ i, (H i).carrier) = Set.univ) := by
  let q : EuclideanSpace ℝ (Fin 2) := euc2 0 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := euc2 (-2) 1
  let p₂ : EuclideanSpace ℝ (Fin 2) := euc2 1 (-2)
  let p₃ : EuclideanSpace ℝ (Fin 2) := euc2 0 1
  let S_part : Fin 3 → Finset (EuclideanSpace ℝ (Fin 2)) := ![{p₁}, {p₂}, {p₃}]
  let H₀ : ClosedHalfspace 2 q := ⟨euc2 (-1) 0, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [euc2] at this⟩
  let H₁ : ClosedHalfspace 2 q := ⟨euc2 0 (-1), fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [euc2] at this⟩
  let H₂ : ClosedHalfspace 2 q := ⟨euc2 1 1, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [euc2] at this⟩
  let H : Fin 3 → ClosedHalfspace 2 q := ![H₀, H₁, H₂]
  have hS_eq : Finset.univ.biUnion S_part = ({p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i <;> simp_all [S_part]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [S_part]⟩
      · exact ⟨1, by simp [S_part]⟩
      · exact ⟨2, by simp [S_part]⟩
  refine ⟨q, S_part, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- General position of `{q, p₁, p₂, p₃}`
    have hA : insert q ((Finset.univ.biUnion S_part : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        (({q, p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
      rw [hS_eq]; ext x; simp
    rw [hA]
    refine inGeneralPositionSet_of_finset_card_le_three fun a ha b hb c hc hab hbc hca ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      first
      | exact (hab rfl).elim
      | exact (hbc rfl).elim
      | exact (hca rfl).elim
      | norm_num [q, p₁, p₂, p₃, euc2]
  · rw [hS_eq]
    intro hqS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with h | h | h
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [q, p₁, euc2] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [q, p₂, euc2] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [q, p₃, euc2] at this
  · intro i j hij
    have hne : ∀ x y : EuclideanSpace ℝ (Fin 2), (x 0 ≠ y 0 ∨ x 1 ≠ y 1) → x ≠ y := by
      intro x y h heq
      rcases h with h | h
      · exact h (congrArg (fun z ↦ z 0) heq)
      · exact h (congrArg (fun z ↦ z 1) heq)
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | (change Disjoint _ _; dsimp [S_part]; rw [Finset.disjoint_singleton]
         apply hne; norm_num [p₁, p₂, p₃, euc2])
  · intro i; fin_cases i <;> simp [S_part]
  · -- `HalfspacesInGeneralPosition H` via `⋂ i, (H i).opposite.carrier = {q}`!
    have hinter : (⋂ i, (H i).opposite.carrier) = {q} := by
      ext x
      simp only [Set.mem_iInter, ClosedHalfspace.mem_opposite_carrier_iff, Set.mem_singleton_iff]
      have hsub : x - q = euc2 (x 0) (x 1) := by
        ext k; fin_cases k <;> simp [q, euc2]
      constructor
      · intro hx
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        dsimp [H, H₀, H₁, H₂] at h0 h1 h2
        rw [hsub, inner_euc2] at h0 h1 h2
        ext k; fin_cases k <;> simp [q, euc2] <;> linarith
      · rintro rfl i; fin_cases i <;> simp [H, H₀, H₁, H₂, q, euc2]
    have hgp_opp := halfspacesInGeneralPosition_of_iInter_eq_singleton hinter
    have hrew : H = fun i ↦ ((H i).opposite).opposite := by funext i; simp
    rw [hrew]
    exact hgp_opp.opposite
  · refine ⟨?_, ?_⟩
    · intro i
      rw [hS_eq]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, ClosedHalfspace.mem_opposite_carrier_iff,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases i
      · dsimp [S_part]
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hmem, rfl | rfl | rfl⟩
          · rfl
          · have h1 := hmem 1 (by decide)
            dsimp [H, H₁, p₂, q] at h1
            have : euc2 1 (-2) - euc2 0 0 = euc2 1 (-2) := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2] at h1; linarith
          · have h2 := hmem 2 (by decide)
            dsimp [H, H₂, p₃, q] at h2
            have : euc2 0 1 - euc2 0 0 = euc2 0 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2] at h2; linarith
        · rintro rfl
          refine ⟨fun j hj ↦ ?_, Or.inl rfl⟩
          fin_cases j
          · exact (hj rfl).elim
          · dsimp [H, H₁, p₁, q]
            have : euc2 (-2) 1 - euc2 0 0 = euc2 (-2) 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2]; norm_num
          · dsimp [H, H₂, p₁, q]
            have : euc2 (-2) 1 - euc2 0 0 = euc2 (-2) 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2]; norm_num
      · dsimp [S_part]
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hmem, rfl | rfl | rfl⟩
          · have h0 := hmem 0 (by decide)
            dsimp [H, H₀, p₁, q] at h0
            have : euc2 (-2) 1 - euc2 0 0 = euc2 (-2) 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2] at h0; linarith
          · rfl
          · have h2 := hmem 2 (by decide)
            dsimp [H, H₂, p₃, q] at h2
            have : euc2 0 1 - euc2 0 0 = euc2 0 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2] at h2; linarith
        · rintro rfl
          refine ⟨fun j hj ↦ ?_, Or.inr (Or.inl rfl)⟩
          fin_cases j
          · dsimp [H, H₀, p₂, q]
            have : euc2 1 (-2) - euc2 0 0 = euc2 1 (-2) := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2]; norm_num
          · exact (hj rfl).elim
          · dsimp [H, H₂, p₂, q]
            have : euc2 1 (-2) - euc2 0 0 = euc2 1 (-2) := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2]; norm_num
      · dsimp [S_part]
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hmem, rfl | rfl | rfl⟩
          · have h0 := hmem 0 (by decide)
            dsimp [H, H₀, p₁, q] at h0
            have : euc2 (-2) 1 - euc2 0 0 = euc2 (-2) 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2] at h0; linarith
          · have h1 := hmem 1 (by decide)
            dsimp [H, H₁, p₂, q] at h1
            have : euc2 1 (-2) - euc2 0 0 = euc2 1 (-2) := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2] at h1; linarith
          · rfl
        · rintro rfl
          refine ⟨fun j hj ↦ ?_, Or.inr (Or.inr rfl)⟩
          fin_cases j
          · dsimp [H, H₀, p₃, q]
            have : euc2 0 1 - euc2 0 0 = euc2 0 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2]; norm_num
          · dsimp [H, H₁, p₃, q]
            have : euc2 0 1 - euc2 0 0 = euc2 0 1 := by ext k; fin_cases k <;> simp [euc2]
            rw [this, inner_euc2]; norm_num
          · exact (hj rfl).elim
    · ext x
      simp only [Set.mem_iInter, ClosedHalfspace.mem_opposite_carrier_iff, Set.mem_singleton_iff]
      have hsub : x - q = euc2 (x 0) (x 1) := by ext k; fin_cases k <;> simp [q, euc2]
      constructor
      · intro hx
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        dsimp [H, H₀, H₁, H₂] at h0 h1 h2
        rw [hsub, inner_euc2] at h0 h1 h2
        ext k; fin_cases k <;> simp [q, euc2] <;> linarith
      · rintro rfl i; fin_cases i <;> simp [H, H₀, H₁, H₂, q, euc2]
  · rintro ⟨hcap, _⟩
    have h0 := hcap 0
    have hp3_mem : p₃ ∈ (H 0).carrier ∩ ((Finset.univ.biUnion S_part : Finset _) : Set _) := by
      refine ⟨?_, ?_⟩
      · rw [ClosedHalfspace.mem_carrier_iff]
        dsimp [H, H₀, p₃, q]
        have : euc2 0 1 - euc2 0 0 = euc2 0 1 := by ext k; fin_cases k <;> simp [euc2]
        rw [this, inner_euc2]; norm_num
      · rw [hS_eq]; simp
    rw [h0] at hp3_mem
    dsimp [S_part] at hp3_mem
    have hp3_eq := Finset.mem_singleton.mp (Finset.mem_coe.mp hp3_mem)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp3_eq
    simp [p₁, p₃, euc2] at this

/-- **Lemma 7 — Sharp Repair (`lem:reformulation`, `main.tex:223-232`)**: Let
`S = S₁ ∪ … ∪ S_{d+1}` be a disjoint union, let `H⁻₁, …, H⁻_{d+1}` be closed halfspaces in general
position through `q` whose bounding hyperplanes avoid `S`, and let `H⁺_i = (H⁻_i).opposite` be the
closures of their complements. Then `(∀ i, H⁻_i ∩ S = S_i) ∧ ⋃ i, H⁻_i = ℝ^d` holds if and only
if `(∀ i, (⋂_{j ≠ i} H⁺_j) ∩ S = S_i) ∧ ⋂ i, H⁺_i = {q}`. -/
theorem halfspaces_reformulation {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    {S_part : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise (Disjoint on S_part))
    {H : Fin (d + 1) → ClosedHalfspace d q} (hgp : HalfspacesInGeneralPosition H)
    (hbdy : ∀ i, ∀ x ∈ Finset.univ.biUnion S_part, x ∉ (H i).boundary) :
    ((∀ i, (H i).carrier ∩ (Finset.univ.biUnion S_part : Set _) = (S_part i : Set _)) ∧
      (⋃ i, (H i).carrier) = Set.univ) ↔
    ((∀ i, (⋂ j ≠ i, (H j).opposite.carrier) ∩ (Finset.univ.biUnion S_part : Set _) =
        (S_part i : Set _)) ∧
      (⋂ i, (H i).opposite.carrier) = {q}) := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.biUnion S_part
  -- Step 1: `⋃ i, H_i = ℝ^d ↔ ⋂ i, H_i.opposite = {q}` (from Lemma 6).
  have hequiv_cov : (⋃ i, (H i).carrier) = Set.univ ↔ (⋂ i, (H i).opposite.carrier) = {q} := by
    rw [iUnion_halfspaces_eq_univ_iff_iInter_eq_singleton hgp,
      iInter_carrier_eq_singleton_iff_exists_pos_linear_dep,
      iInter_carrier_eq_singleton_iff_exists_pos_linear_dep]
    have hspan_eq : Submodule.span ℝ (Set.range (fun i ↦ (H i).opposite.normal)) =
        Submodule.span ℝ (Set.range (fun i ↦ (H i).normal)) := by
      apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
      · dsimp only
        rw [ClosedHalfspace.opposite_normal]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      · have hmem : (H i).opposite.normal ∈
            Submodule.span ℝ (Set.range (fun j ↦ (H j).opposite.normal)) :=
          Submodule.subset_span ⟨i, rfl⟩
        rw [ClosedHalfspace.opposite_normal] at hmem
        simpa using Submodule.neg_mem _ hmem
    rw [hspan_eq]
    constructor
    · rintro ⟨hs, μ, hμ, hsum⟩
      refine ⟨hs, μ, hμ, ?_⟩
      simp [ClosedHalfspace.opposite_normal, smul_neg, Finset.sum_neg_distrib, hsum]
    · rintro ⟨hs, μ, hμ, hsum⟩
      refine ⟨hs, μ, hμ, ?_⟩
      have h1 : -(∑ i, μ i • (H i).normal) = 0 := by
        simpa [ClosedHalfspace.opposite_normal, smul_neg, Finset.sum_neg_distrib] using hsum
      exact neg_eq_zero.mp h1
  -- Step 2: For any `x ∈ S`, `x ∈ H_i.opposite.carrier ↔ x ∉ H_i.carrier` (since `x ∉ ∂ H_i`).
  have hcomp : ∀ i, ∀ x ∈ S, x ∈ (H i).opposite.carrier ↔ x ∉ (H i).carrier := by
    intro i x hx
    have hne : inner ℝ (H i).normal (x - q) ≠ 0 :=
      (ClosedHalfspace.mem_boundary_iff (H i)).not.mp (hbdy i x hx)
    rw [ClosedHalfspace.mem_opposite_carrier_iff, ClosedHalfspace.mem_carrier_iff, not_le]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩
  constructor
  · rintro ⟨hcap, hunion⟩
    refine ⟨fun i ↦ ?_, hequiv_cov.mp hunion⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe]
    constructor
    · rintro ⟨hxH, hxS⟩
      rcases Finset.mem_biUnion.mp hxS with ⟨k, _, hxk⟩
      by_cases hki : k = i
      · exact hki ▸ hxk
      · exfalso
        have hx_in : x ∈ (H k).carrier := by
          have h1 : x ∈ (S_part k : Set _) := Finset.mem_coe.mpr hxk
          rw [← hcap k] at h1
          exact h1.1
        exact (hcomp k x hxS).mp (hxH k hki) hx_in
    · intro hxi
      have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩
      refine ⟨fun j hji ↦ (hcomp j x hxS).mpr fun hxHj ↦ ?_, hxS⟩
      have hxj : x ∈ (S_part j : Set _) := by rw [← hcap j]; exact ⟨hxHj, Finset.mem_coe.mpr hxS⟩
      exact Finset.disjoint_left.mp (hdisj hji) (Finset.mem_coe.mp hxj) hxi
  · rintro ⟨hcap, hinter⟩
    refine ⟨fun i ↦ ?_, hequiv_cov.mpr hinter⟩
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hxH, hxS⟩
      rcases Finset.mem_biUnion.mp hxS with ⟨k, _, hxk⟩
      by_cases hki : k = i
      · exact hki ▸ hxk
      · exfalso
        have hx_opp : x ∈ (H i).opposite.carrier := by
          have h1 : x ∈ (S_part k : Set _) := Finset.mem_coe.mpr hxk
          rw [← hcap k] at h1
          exact Set.mem_iInter.mp (Set.mem_iInter.mp h1.1 i) (Ne.symm hki)
        exact (hcomp i x hxS).mp hx_opp hxH
    · intro hxi
      have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩
      refine ⟨?_, hxS⟩
      by_contra hxnot
      have hx_opp_i : x ∈ (H i).opposite.carrier := (hcomp i x hxS).mpr hxnot
      have h1 : x ∈ (S_part i : Set _) := Finset.mem_coe.mpr hxi
      rw [← hcap i] at h1
      have hxq : x ∈ ⋂ j, (H j).opposite.carrier := by
        rw [Set.mem_iInter]
        intro j
        by_cases hji : j = i
        · exact hji ▸ hx_opp_i
        · exact Set.mem_iInter.mp (Set.mem_iInter.mp h1.1 j) hji
      rw [hinter, Set.mem_singleton_iff] at hxq
      exact hbdy i x hxS (by rw [hxq]; exact (H i).self_mem_boundary)

/-- **Counterexample to the literal statement of Lemma 8 (`lem:trivial_intersection`,
`main.tex:236-242`)**: Without assuming `H⁺₁, …, H⁺_{d+1}` are in general position, `⋂_i H⁺_i` can
contain a ray beyond `{q}` even when `s₁, …, s_{d+1}, q` are in general position,
`q ∈ convexHull {s₁, …, s_{d+1}}`, and `(⋂_{j ≠ i} H⁺_j) ∩ S = {s_i}` for every `i`. -/
theorem lem_trivial_intersection_counterexample :
    ∃ (q : EuclideanSpace ℝ (Fin 2)) (s : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (H : Fin 3 → ClosedHalfspace 2 q),
      let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image s
      Function.Injective s ∧
      InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      q ∉ S ∧
      q ∈ convexHull ℝ (Set.range s) ∧
      (∀ i, (⋂ j ≠ i, (H j).carrier) ∩ (S : Set _) = {s i}) ∧
      (⋂ i, (H i).carrier) ≠ {q} := by
  let q : EuclideanSpace ℝ (Fin 2) := euc2 0 0
  let s : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![euc2 1 0, euc2 (-1) 2, euc2 (-1) (-2)]
  let H₀ : ClosedHalfspace 2 q := ⟨euc2 (-2) (-1), fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [euc2] at this⟩
  let H₁ : ClosedHalfspace 2 q := ⟨euc2 0 (-1), fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [euc2] at this⟩
  let H₂ : ClosedHalfspace 2 q := ⟨euc2 0 1, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [euc2] at this⟩
  let H : Fin 3 → ClosedHalfspace 2 q := ![H₀, H₁, H₂]
  have hS_eq : Finset.univ.image s =
      ({euc2 1 0, euc2 (-1) 2, euc2 (-1) (-2)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [s]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  refine ⟨q, s, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 + 2 * v 1) hij
         norm_num [s, euc2] at h01)
  · have hA : insert q ((Finset.univ.image s : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        (({q, euc2 1 0, euc2 (-1) 2,
          euc2 (-1) (-2)} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
      rw [hS_eq]; ext x; simp
    rw [hA]
    refine inGeneralPositionSet_of_finset_card_le_three fun a ha b hb c hc hab hbc hca ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      first
      | exact (hab rfl).elim
      | exact (hbc rfl).elim
      | exact (hca rfl).elim
      | norm_num [q, euc2]
  · rw [hS_eq]
    intro hqS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with h | h | h <;>
      (have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [q, euc2] at this)
  · rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, ![(1 / 2 : ℝ), 1 / 4, 1 / 4], fun i _ ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      (by simp [Fin.sum_univ_three]; norm_num), Fin.sum_univ_three]
    ext k; fin_cases k <;> norm_num [s, q, euc2]
  · intro i
    rw [hS_eq]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, ClosedHalfspace.mem_carrier_iff,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i
    · dsimp [s]
      constructor
      · rintro ⟨hmem, rfl | rfl | rfl⟩
        · rfl
        · have h1 := hmem 1 (by decide)
          dsimp [H, H₁, q] at h1
          have : euc2 (-1) 2 - euc2 0 0 = euc2 (-1) 2 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2] at h1; linarith
        · have h2 := hmem 2 (by decide)
          dsimp [H, H₂, q] at h2
          have : euc2 (-1) (-2) - euc2 0 0 = euc2 (-1) (-2) := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2] at h2; linarith
      · rintro rfl
        refine ⟨fun j hj ↦ ?_, Or.inl rfl⟩
        fin_cases j
        · exact (hj rfl).elim
        · dsimp [H, H₁, q]
          have : euc2 1 0 - euc2 0 0 = euc2 1 0 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2]; norm_num
        · dsimp [H, H₂, q]
          have : euc2 1 0 - euc2 0 0 = euc2 1 0 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2]; norm_num
    · dsimp [s]
      constructor
      · rintro ⟨hmem, rfl | rfl | rfl⟩
        · have h0 := hmem 0 (by decide)
          dsimp [H, H₀, q] at h0
          have : euc2 1 0 - euc2 0 0 = euc2 1 0 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2] at h0; linarith
        · rfl
        · have h2 := hmem 2 (by decide)
          dsimp [H, H₂, q] at h2
          have : euc2 (-1) (-2) - euc2 0 0 = euc2 (-1) (-2) := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2] at h2; linarith
      · rintro rfl
        refine ⟨fun j hj ↦ ?_, Or.inr (Or.inl rfl)⟩
        fin_cases j
        · dsimp [H, H₀, q]
          have : euc2 (-1) 2 - euc2 0 0 = euc2 (-1) 2 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2]; norm_num
        · exact (hj rfl).elim
        · dsimp [H, H₂, q]
          have : euc2 (-1) 2 - euc2 0 0 = euc2 (-1) 2 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2]; norm_num
    · dsimp [s]
      constructor
      · rintro ⟨hmem, rfl | rfl | rfl⟩
        · have h0 := hmem 0 (by decide)
          dsimp [H, H₀, q] at h0
          have : euc2 1 0 - euc2 0 0 = euc2 1 0 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2] at h0; linarith
        · have h1 := hmem 1 (by decide)
          dsimp [H, H₁, q] at h1
          have : euc2 (-1) 2 - euc2 0 0 = euc2 (-1) 2 := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2] at h1; linarith
        · rfl
      · rintro rfl
        refine ⟨fun j hj ↦ ?_, Or.inr (Or.inr rfl)⟩
        fin_cases j
        · dsimp [H, H₀, q]
          have : euc2 (-1) (-2) - euc2 0 0 = euc2 (-1) (-2) := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2]; norm_num
        · dsimp [H, H₁, q]
          have : euc2 (-1) (-2) - euc2 0 0 = euc2 (-1) (-2) := by ext k; fin_cases k <;> simp [euc2]
          rw [this, inner_euc2]; norm_num
        · exact (hj rfl).elim
  · intro hinter
    have hmem : euc2 (-1) 0 ∈ ⋂ i, (H i).carrier := by
      rw [Set.mem_iInter]
      intro i
      rw [ClosedHalfspace.mem_carrier_iff]
      have hsub : euc2 (-1) 0 - q = euc2 (-1) 0 := by ext k; fin_cases k <;> simp [q, euc2]
      rw [hsub]
      fin_cases i <;> (dsimp [H, H₀, H₁, H₂]; rw [inner_euc2]; norm_num)
    rw [hinter, Set.mem_singleton_iff] at hmem
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
    simp [q, euc2] at this

/-- **Lemma 8 — Sharp Repair (`lem:trivial_intersection`, `main.tex:236-242`)**: Adding the missing
halfspace general-position hypothesis `HalfspacesInGeneralPosition H` (claimed in the source proof),
if `s₀, …, s_d, q` are in general position with `q ∈ convexHull {s₀, …, s_d}` and
`∀ i, (⋂ j ≠ i, (H j).carrier) ∩ S = {s i}`, then `⋂ i, (H i).carrier = {q}`. -/
theorem iInter_halfspaces_eq_singleton_of_simplex {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d)} {s : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective s)
    (hgp : InGeneralPositionSet (insert q (Set.range s)))
    (hq : q ∉ Set.range s)
    (hconv : q ∈ convexHull ℝ (Set.range s))
    {H : Fin (d + 1) → ClosedHalfspace d q}
    (hgpH : HalfspacesInGeneralPosition H)
    (hcap : ∀ i, (⋂ j ≠ i, (H j).carrier) ∩ Set.range s = {s i}) :
    (⋂ i, (H i).carrier) = {q} := by
  classical
  rw [← iUnion_halfspaces_eq_univ_iff_iInter_eq_singleton hgpH]
  obtain ⟨w, hwpos, _, hwsum⟩ :=
    mem_convexHull_pos_weights_of_inGeneralPosition hgp hq (fun i ↦ ⟨i, rfl⟩) hinj hconv
  -- Every `s j` (`j ≠ k`) lies in `(H k).carrier`.
  have hs_in : ∀ k j : Fin (d + 1), j ≠ k → 0 ≤ inner ℝ (H k).normal (s j - q) := by
    intro k j hjk
    have hmem : s j ∈ (⋂ r ≠ j, (H r).carrier) ∩ Set.range s := by
      rw [hcap j]; exact Set.mem_singleton (s j)
    exact (H k).mem_carrier_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hmem.1 k) (Ne.symm hjk))
  -- Express any `x - q` as a nonnegative linear combination of `{s j - q : j ≠ k}` for some `k`.
  have hli0 := linearIndependent_sub_of_inGeneralPosition hgp hq
    (ι := {i : Fin (d + 1) // i ≠ 0}) (by simp [Fintype.card_subtype_compl])
    (p := fun i ↦ s i.1) (fun i ↦ ⟨i.1, rfl⟩) (fun a b h ↦ Subtype.ext (hinj h))
  let B : Module.Basis {i : Fin (d + 1) // i ≠ 0} ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli0
      (by simp [Fintype.card_subtype_compl])
  ext x
  simp only [Set.mem_iUnion, ClosedHalfspace.mem_carrier_iff, Set.mem_univ, iff_true]
  let c : Fin (d + 1) → ℝ := fun i ↦ if hi : i = 0 then 0 else B.repr (x - q) ⟨i, hi⟩
  have hx_eq : x - q = ∑ i : Fin (d + 1), c i • (s i - q) := by
    have hrep := (B.sum_repr (x - q)).symm
    have hBi : ∀ i : {i : Fin (d + 1) // i ≠ 0}, B i = s i.1 - q := fun i ↦ by
      change basisOfLinearIndependentOfCardEqFinrank' _ hli0 _ i = s i.1 - q
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [hrep]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
      (fun i ↦ c i • (s i - q)) (Finset.mem_univ (0 : Fin (d + 1)))
    rw [show c 0 = 0 by simp [c], zero_smul, zero_add] at hsplit
    rw [← hsplit]
    refine Finset.sum_bij (fun i _ ↦ i.1)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [c, i.2, hBi i])
  obtain ⟨k, _, hk_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1))) (fun i ↦ c i / w i)
      Finset.univ_nonempty
  let t : ℝ := c k / w k
  have hx_shift : x - q = ∑ j ∈ Finset.univ.erase k, (c j - t * w j) • (s j - q) := by
    have h0 : t • (∑ j : Fin (d + 1), w j • (s j - q)) = 0 := by rw [hwsum, smul_zero]
    have h1 : x - q = ∑ j : Fin (d + 1), (c j - t * w j) • (s j - q) := by
      calc
        x - q = (∑ j : Fin (d + 1), c j • (s j - q)) -
            t • (∑ j : Fin (d + 1), w j • (s j - q)) := by rw [hx_eq, h0, sub_zero]
        _ = ∑ j : Fin (d + 1), (c j - t * w j) • (s j - q) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, sub_smul]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have htk : c k - t * w k = 0 := by dsimp [t]; field_simp [(hwpos k).ne']; ring
    rw [htk, zero_smul, zero_add]
  refine ⟨k, ?_⟩
  rw [hx_shift, inner_sum]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [inner_smul_right]
  have hcj : 0 ≤ c j - t * w j := by
    have hle : t ≤ c j / w j := hk_min j (Finset.mem_univ j)
    have hmul := mul_le_mul_of_nonneg_right hle (hwpos j).le
    rw [div_mul_cancel₀ _ (hwpos j).ne'] at hmul
    linarith
  exact mul_nonneg hcj (hs_in k j (Finset.mem_erase.mp hj).1)

end ReformulationAndCounterexamples

end Papers.arxiv_2402_12371
