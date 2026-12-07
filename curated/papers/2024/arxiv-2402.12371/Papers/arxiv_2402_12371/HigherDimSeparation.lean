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

public import Papers.arxiv_2402_12371.HigherDimHalfspaces

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Separating Halfspaces for Enclosing Point Sets (`arXiv:2402.12371`, Lemma 4)

Convex-hull stability of enclosing families and the sharp repair of Lemma 4 (`lem:halfspaces`,
`main.tex:197-201`): existence of strictly separating halfspaces in general position covering `ℝ^d`.
-/

public section

namespace Papers.arxiv_2402_12371

open Function
open scoped BigOperators RealInnerProductSpace

section SeparatingAndRotation

variable {d : ℕ}

/-- Key convexity induction for Lemma 4: if `S₀, …, S_d` are nonempty subsets of `S` enclosing `q`
(`q ∉ S`, `insert q S` in general position), then for ANY convex-hull points `x_i ∈ conv(S_i)`,
there exist strictly positive weights `λ_i > 0` with `∑ i, λ_i • (x_i - q) = 0`, and every
`d`-subset of `{x_i - q}` is linearly independent. -/
private theorem enclosing_convexHull_pos_weights
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S)
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, P i ⊆ S) (hne : ∀ i, (P i).Nonempty) (henc : Encloses P q) :
    ∀ x : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, x i ∈ convexHull ℝ (P i : Set (EuclideanSpace ℝ (Fin d)))) →
      (∃ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i • (x i - q) = 0) ∧
      (∀ k : Fin (d + 1), LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠
        k} ↦ x i.1 - q)) := by
  classical
  -- Induction on the number `r` of coordinates allowed to lie in `convexHull ℝ (P i)` rather than
  -- `P i` itself.
  have hind : ∀ r : ℕ, r ≤ d + 1 →
      ∀ x : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin (d + 1), if i.val < r then
          x i ∈ convexHull ℝ (P i : Set (EuclideanSpace ℝ (Fin d))) else x i ∈ P i) →
        (∃ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i • (x i - q) = 0) ∧
        (∀ k : Fin (d + 1),
          LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ k} ↦ x i.1 - q)) := by
    intro r
    induction r with
    | zero =>
      intro _ x hx
      have hxP : ∀ i, x i ∈ P i := fun i ↦ by simpa using hx i
      have hxS : ∀ i, x i ∈ (S : Set (EuclideanSpace ℝ (Fin d))) := fun i ↦
        Finset.mem_coe.mpr (hsub i (hxP i))
      have hinj : Function.Injective x := fun i j hij ↦ by
        by_contra hne_ij
        exact Finset.disjoint_left.mp ((encloses_iff.mp henc).1 hne_ij) (hxP i) (hij ▸ hxP j)
      have hconv := (encloses_iff.mp henc).2 x hxP
      obtain ⟨w, hwpos, _, hwsum⟩ :=
        mem_convexHull_pos_weights_of_inGeneralPosition hgp hq hxS hinj hconv
      refine ⟨⟨w, hwpos, hwsum⟩, fun k ↦ ?_⟩
      exact linearIndependent_sub_of_inGeneralPosition hgp hq
        (by simp [Fintype.card_subtype_compl])
        (p := fun i : {i : Fin (d + 1) // i ≠ k} ↦ x i.1)
        (fun i ↦ hxS i.1) (fun a b h ↦ Subtype.ext (hinj h))
    | succ r ih =>
      intro hr x hx
      let k₀ : Fin (d + 1) := ⟨r, hr⟩
      have hxk₀ : x k₀ ∈ convexHull ℝ (P k₀ : Set (EuclideanSpace ℝ (Fin d))) := by
        simpa [k₀] using hx k₀
      rw [Finset.convexHull_eq] at hxk₀
      rcases hxk₀ with ⟨t, ht0, ht1, htcomb⟩
      -- Pick any `p₀ ∈ P k₀` to get linear independence of `{x i - q : i ≠ k₀}` from IH!
      obtain ⟨p₀, hp₀⟩ := hne k₀
      have hupdate_ok : ∀ p ∈ P k₀,
          ∀ i : Fin (d + 1), if i.val < r then
            Function.update x k₀ p i ∈ convexHull ℝ (P i : Set _) else
            Function.update x k₀ p i ∈ P i := by
        intro p hp i
        by_cases hik : i = k₀
        · subst hik; simp [k₀, hp]
        · rw [Function.update_of_ne hik]
          have hxi := hx i
          have hne_val : i.val ≠ r := fun h ↦ hik (Fin.ext h)
          by_cases hlt : i.val < r
          · simp only [hlt, ↓reduceIte]
            simp only [Nat.lt_succ_of_lt hlt, ↓reduceIte] at hxi
            exact hxi
          · simp only [hlt, ↓reduceIte]
            simp only [show ¬ i.val < r + 1 by omega, ↓reduceIte] at hxi
            exact hxi
      have hli_k₀ : LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ k₀} ↦ x i.1 - q) := by
        have h := (ih (Nat.le_of_succ_le hr) (Function.update x k₀ p₀) (hupdate_ok p₀ hp₀)).2 k₀
        convert h using 1
        funext i; simp [Function.update_of_ne i.2]
      -- For every `p ∈ P k₀`, IH gives strictly positive `w_p` with `p - q = -∑_{j ≠ k₀} (w_p j /
      -- w_p k₀) (x j - q)`.
      have hweights : ∀ p ∈ P k₀,
          ∃ c : Fin (d + 1) → ℝ, (∀ j, j ≠ k₀ → 0 < c j) ∧
            p - q = -(∑ j ∈ Finset.univ.erase k₀, c j • (x j - q)) := by
        intro p hp
        obtain ⟨w, hwpos, hwsum⟩ :=
          (ih (Nat.le_of_succ_le hr) (Function.update x k₀ p) (hupdate_ok p hp)).1
        refine ⟨fun j ↦ w j / w k₀, fun j _ ↦ div_pos (hwpos j) (hwpos k₀), ?_⟩
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
          (fun j ↦ w j • (Function.update x k₀ p j - q)) (Finset.mem_univ k₀)
        rw [hwsum, Function.update_self] at hsplit
        have herase : ∑ j ∈ Finset.univ.erase k₀, w j • (Function.update x k₀ p j - q) =
            ∑ j ∈ Finset.univ.erase k₀, w j • (x j - q) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [herase] at hsplit
        have h1 : w k₀ • (p - q) = -(∑ j ∈ Finset.univ.erase k₀, w j • (x j - q)) :=
          eq_neg_of_add_eq_zero_left hsplit
        calc
          p - q = (w k₀)⁻¹ • (w k₀ • (p - q)) := by rw [inv_smul_smul₀ (hwpos k₀).ne']
          _ = (w k₀)⁻¹ • (-(∑ j ∈ Finset.univ.erase k₀, w j • (x j - q))) := by rw [h1]
          _ = -(∑ j ∈ Finset.univ.erase k₀, (w j / w k₀) • (x j - q)) := by
            rw [smul_neg, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul]
      choose c hcpos hceq using hweights
      -- Combine via the convex weights `t p`!
      let C : Fin (d + 1) → ℝ :=
        fun j ↦ if j = k₀ then 1 else ∑ p ∈ (P k₀).attach, t p.1 * c p.1 p.2 j
      have hCpos : ∀ j : Fin (d + 1), 0 < C j := by
        intro j
        by_cases hjk : j = k₀
        · simp [C, hjk]
        · simp only [C, hjk, ↓reduceIte]
          obtain ⟨p₁, hp₁, htp₁⟩ : ∃ p₁ ∈ P k₀, 0 < t p₁ := by
            by_contra hall
            push Not at hall
            have h0 : ∑ p ∈ P k₀, t p = 0 :=
              Finset.sum_eq_zero fun p hp ↦ le_antisymm (hall p hp) (ht0 p hp)
            linarith
          have hle : t p₁ * c p₁ hp₁ j ≤ ∑ p ∈ (P k₀).attach, t p.1 * c p.1 p.2 j :=
            Finset.single_le_sum (f := fun p : {p // p ∈ P k₀} ↦ t p.1 * c p.1 p.2 j)
              (fun p _ ↦ mul_nonneg (ht0 p.1 p.2) (hcpos p.1 p.2 j hjk).le)
              (Finset.mem_attach _ ⟨p₁, hp₁⟩)
          exact lt_of_lt_of_le (mul_pos htp₁ (hcpos p₁ hp₁ j hjk)) hle
      have hx_comb : x k₀ - q = -(∑ j ∈ Finset.univ.erase k₀, C j • (x j - q)) := by
        have hcm : x k₀ = ∑ p ∈ P k₀, t p • p := by
          rw [← htcomb, Finset.centerMass_eq_of_sum_1 _ _ ht1]; simp
        have hsub_cm : x k₀ - q = ∑ p ∈ (P k₀).attach, t p.1 • (p.1 - q) := by
          calc
            x k₀ - q = (∑ p ∈ P k₀, t p • p) - (∑ p ∈ P k₀, t p) • q := by
              rw [hcm, ht1, one_smul]
            _ = ∑ p ∈ P k₀, t p • (p - q) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ by rw [smul_sub]
            _ = ∑ p ∈ (P k₀).attach, t p.1 • (p.1 - q) := (Finset.sum_attach (P k₀) _).symm
        rw [hsub_cm]
        calc
          ∑ p ∈ (P k₀).attach, t p.1 • (p.1 - q)
            = ∑ p ∈ (P k₀).attach, t p.1 • (-(∑ j ∈ Finset.univ.erase k₀, c p.1 p.2 j • (x j -
              q))) :=
              Finset.sum_congr rfl fun p _ ↦ by rw [hceq p.1 p.2]
          _ = -(∑ p ∈ (P k₀).attach, ∑ j ∈ Finset.univ.erase k₀, (t p.1 * c p.1 p.2 j) • (x j -
            q)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ by
                rw [smul_neg, Finset.smul_sum]; congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
          _ = -(∑ j ∈ Finset.univ.erase k₀, C j • (x j - q)) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjk : j ≠ k₀ := (Finset.mem_erase.mp hj).1
              simp only [C, hjk, ↓reduceIte, Finset.sum_smul]
      have hCsum : ∑ j : Fin (d + 1), C j • (x j - q) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          show C k₀ = 1 by simp [C], one_smul, hx_comb, neg_add_cancel]
      refine ⟨⟨C, hCpos, hCsum⟩, fun k ↦ ?_⟩
      -- Every `d`-subset `{x i - q : i ≠ k}` spans the same space as `{x i - q : i ≠ k₀}` (dim
      -- `d`),
      -- hence is linearly independent!
      have hcard_k₀ : Fintype.card {i : Fin (d + 1) // i ≠ k₀} = d := by
        simp [Fintype.card_subtype_compl]
      have hspan_top : Submodule.span ℝ (Set.range (fun i : Fin (d + 1) ↦ x i - q)) = ⊤ := by
        have htop0 : Submodule.span ℝ (Set.range (fun i : {i : Fin (d + 1) // i ≠
          k₀} ↦ x i.1 - q)) =
            ⊤ := Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hli_k₀, hcard_k₀, finrank_euclideanSpace_fin])
        refine top_unique ?_; rw [← htop0]
        refine Submodule.span_mono ?_; rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩
      have hspan_k : Submodule.span ℝ
          (Set.range (fun i : {i : Fin (d + 1) // i ≠ k} ↦ x i.1 - q)) = ⊤ := by
        rw [← hspan_top]
        apply le_antisymm
        · refine Submodule.span_mono ?_; rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hik : i = k
          · subst hik
            have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
              (fun j ↦ C j • (x j - q)) (Finset.mem_univ i)
            rw [hCsum] at h1
            have h2 : C i • (x i - q) = -(∑ j ∈ Finset.univ.erase i, C j • (x j - q)) :=
              eq_neg_of_add_eq_zero_left h1
            have hsol : x i - q =
                ∑ j ∈ Finset.univ.erase i, (-(C i)⁻¹ * C j) • (x j - q) := by
              calc
                x i - q = (C i)⁻¹ • (C i • (x i - q)) := by rw [inv_smul_smul₀ (hCpos i).ne']
                _ = (C i)⁻¹ • (-(∑ j ∈ Finset.univ.erase i, C j • (x j - q))) := by rw [h2]
                _ = ∑ j ∈ Finset.univ.erase i, (-(C i)⁻¹ * C j) • (x j - q) := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun j _ ↦ by rw [← neg_smul, smul_smul, neg_mul]
            dsimp only
            rw [hsol]
            refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
            exact Submodule.subset_span ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, rfl⟩
          · exact Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩
      have hcard_k : Fintype.card {i : Fin (d + 1) // i ≠ k} = d := by
        simp [Fintype.card_subtype_compl]
      exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_k.ge
        (by rw [hcard_k, finrank_euclideanSpace_fin])
  intro x hx
  exact hind (d + 1) le_rfl x (fun i ↦ by simp only [i.isLt, ↓reduceIte]; exact hx i)

/-- **Lemma 4 — Sharp Repair (`lem:halfspaces`, `main.tex:197-201`)**: For nonempty subsets
`S₀, …, S_d` enclosing `q` with `S = ⋃ i, S_i`, `q ∉ S`, and `S ∪ {q}` in general position, there
exist `d + 1` closed halfspaces `H⁻₀, …, H⁻_d` in general position containing `q` on their boundary
such that `H⁻_i ∩ S = S_i` (in fact strictly separating `S_i` from `⋃_{j ≠ i} S_j`),
`⋃ i, H⁻_i = ℝ^d`, and `⋂ i, (H⁻_i).opposite = {q}`. -/
theorem exists_separating_halfspaces {q : EuclideanSpace ℝ (Fin d)}
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (hgp : InGeneralPositionSet (insert q ((Finset.univ.biUnion P : Finset _) : Set _)))
    (hq : q ∉ Finset.univ.biUnion P)
    (hne : ∀ i, (P i).Nonempty) (henc : Encloses P q) :
    ∃ H : Fin (d + 1) → ClosedHalfspace d q,
      HalfspacesInGeneralPosition H ∧
      (∀ i, ∀ x ∈ P i, x ∈ (H i).openCarrier) ∧
      (∀ i j, i ≠ j → ∀ x ∈ P j, x ∈ (H i).opposite.openCarrier) ∧
      (∀ i, (H i).carrier ∩ ((Finset.univ.biUnion P : Finset _) : Set _) = (P i : Set _)) ∧
      (⋃ i, (H i).carrier) = Set.univ ∧
      (⋂ i, (H i).opposite.carrier) = {q} := by
  classical
  rcases encloses_iff.mp henc with ⟨henc_disj, henc_trans⟩
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.biUnion P
  have hsub : ∀ i, P i ⊆ S := fun i x hx ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  -- Step 1: For each `i`, strictly separate `0` from `conv((q - P i) ∪ ⋃_{j ≠ i} (P j - q))`.
  have hsep : ∀ i : Fin (d + 1), ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧
      (∀ x ∈ P i, 0 < inner ℝ v (x - q)) ∧
      (∀ j, j ≠ i → ∀ x ∈ P j, inner ℝ v (x - q) < 0) := by
    intro i
    let A_pos : Finset (EuclideanSpace ℝ (Fin d)) := (P i).image (fun x ↦ x - q)
    let A_neg : Finset (EuclideanSpace ℝ (Fin d)) :=
      ((Finset.univ.erase i).biUnion P).image (fun x ↦ -(x - q))
    let K : Finset (EuclideanSpace ℝ (Fin d)) := A_pos ∪ A_neg
    have h0not : (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (K : Set _) := by
      intro hmem
      rw [Finset.convexHull_eq] at hmem
      rcases hmem with ⟨w, hw0, hw1, hcomb⟩
      have hsum0 : ∑ z ∈ K, w z • z = 0 := by
        rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]; simp
      -- Group `K` into `A_pos` and `A_neg` (noting `K = A_pos ∪ A_neg`).
      let w_pos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x - q ∈ K then w (x - q) else 0
      -- Simpler: split `∑ z ∈ K` directly via `A_pos` and `K \ A_pos ⊆ A_neg`!
      let K_neg : Finset (EuclideanSpace ℝ (Fin d)) := K \ A_pos
      have hK_split : ∑ z ∈ A_pos, w z • z + ∑ z ∈ K_neg, w z • z = 0 := by
        have hdisj : Disjoint A_pos K_neg := disjoint_sdiff_self_right
        have hun : A_pos ∪ K_neg = K := Finset.union_sdiff_of_subset Finset.subset_union_left
        rw [← Finset.sum_union hdisj, hun, hsum0]
      have htot : ∑ z ∈ A_pos, w z + ∑ z ∈ K_neg, w z = 1 := by
        have hdisj : Disjoint A_pos K_neg := disjoint_sdiff_self_right
        have hun : A_pos ∪ K_neg = K := Finset.union_sdiff_of_subset Finset.subset_union_left
        rw [← Finset.sum_union hdisj, hun, hw1]
      -- Define total mass `α_j ≥ 0` on each `P j`!
      let α_i : ℝ := ∑ z ∈ A_pos, w z
      have hαi_nonneg : 0 ≤ α_i := Finset.sum_nonneg fun z hz ↦ hw0 z (Finset.mem_union_left _ hz)
      -- Map each `z ∈ K_neg ⊆ A_neg` back to its unique `j ≠ i` and `y ∈ P j` with `z = -(y - q)`.
      have hpre_neg : ∀ z ∈ K_neg, ∃ j ≠ i, ∃ y ∈ P j, -(y - q) = z := by
        intro z hz
        have hzA : z ∈ A_neg := by
          have h1 := (Finset.mem_sdiff.mp hz).1
          have h2 := (Finset.mem_sdiff.mp hz).2
          exact (Finset.mem_union.mp h1).resolve_left h2
        rcases Finset.mem_image.mp hzA with ⟨y, hy, rfl⟩
        rcases Finset.mem_biUnion.mp hy with ⟨j, hj, hyj⟩
        exact ⟨j, (Finset.mem_erase.mp hj).1, y, hyj, rfl⟩
      let idxOf : (z : EuclideanSpace ℝ (Fin d)) → z ∈ K_neg → Fin (d + 1) :=
        fun z hz ↦ (hpre_neg z hz).choose
      let ptOf : (z : EuclideanSpace ℝ (Fin d)) → z ∈ K_neg → EuclideanSpace ℝ (Fin d) :=
        fun z hz ↦ (hpre_neg z hz).choose_spec.2.choose
      -- Partition `K_neg` by `j ≠ i`.
      let part (j : Fin (d + 1)) : Finset (EuclideanSpace ℝ (Fin d)) :=
        K_neg.attach.filter (fun z ↦ idxOf z.1 z.2 = j) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩
      let β (j : Fin (d + 1)) : ℝ := ∑ z ∈ part j, w z
      have hβ_nonneg : ∀ j, 0 ≤ β j := fun j ↦
        Finset.sum_nonneg fun z hz ↦ by
          rcases Finset.mem_map.mp hz with ⟨⟨z', hz'⟩, _, rfl⟩
          exact hw0 z' (Finset.mem_sdiff.mp hz').1
      have hβi : β i = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        rcases Finset.mem_map.mp hz with ⟨⟨z', hz'⟩, hflt, rfl⟩
        have heq := (Finset.mem_filter.mp hflt).2
        exact False.elim ((hpre_neg z' hz').choose_spec.1 heq)
      have hpart_disj : Pairwise (Disjoint on part) := by
        intro j₁ j₂ hne_j
        change Disjoint (part j₁) (part j₂)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_map.mp hz1 with ⟨⟨z₁, h1⟩, hf1, rfl⟩
        rcases Finset.mem_map.mp hz2 with ⟨⟨z₂, h2⟩, hf2, hz21⟩
        subst hz21
        have e1 := (Finset.mem_filter.mp hf1).2
        have e2 := (Finset.mem_filter.mp hf2).2
        exact hne_j (e1.symm.trans e2)
      have hpart_union : Finset.univ.biUnion part = K_neg := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_map,
          Finset.mem_filter, Finset.mem_attach, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨⟨z', hz'⟩, _, rfl⟩⟩; exact hz'
        · intro hz; exact ⟨idxOf z hz, ⟨⟨z, hz⟩, rfl, rfl⟩⟩
      have hsum_β : ∑ j : Fin (d + 1), β j = ∑ z ∈ K_neg, w z := by
        rw [← hpart_union, Finset.sum_biUnion (fun a _ b _ hab ↦ hpart_disj hab)]
      -- Build convex hull points `x j ∈ convexHull ℝ (P j)` for EVERY `j`!
      have hex_x : ∀ j : Fin (d + 1), ∃ x ∈ convexHull ℝ (P j : Set _),
          (if j = i then α_i • (x - q) = ∑ z ∈ A_pos, w z • z
           else β j • (x - q) = -(∑ z ∈ part j, w z • z)) := by
        intro j
        by_cases hji : j = i
        · subst hji
          by_cases hα0 : α_i = 0
          · obtain ⟨p₀, hp₀⟩ := hne j
            refine ⟨p₀, subset_convexHull ℝ _ hp₀, ?_⟩
            simp only [↓reduceIte, hα0, zero_smul]
            have hall : ∀ z ∈ A_pos, w z = 0 := fun z hz ↦
              (Finset.sum_eq_zero_iff_of_nonneg (fun u hu ↦ hw0 u (Finset.mem_union_left _ hu))).mp
                hα0 z hz
            exact (Finset.sum_eq_zero fun z hz ↦ by rw [hall z hz, zero_smul]).symm
          · have hαpos : 0 < α_i := lt_of_le_of_ne hαi_nonneg (Ne.symm hα0)
            let x : EuclideanSpace ℝ (Fin d) := q + α_i⁻¹ • (∑ z ∈ A_pos, w z • z)
            have hx_conv : x ∈ convexHull ℝ (P j : Set _) := by
              rw [Finset.convexHull_eq]
              refine ⟨fun y ↦ if y ∈ P j then w (y - q) / α_i else 0,
                fun y hy ↦ by
                  simp only [hy, ↓reduceIte]
                  exact div_nonneg (hw0 (y - q) (Finset.mem_union_left _
                    (Finset.mem_image_of_mem _ hy))) hαpos.le,
                ?_, ?_⟩
              · have hinj : Function.Injective (fun y : EuclideanSpace ℝ (Fin d) ↦ y - q) :=
                  sub_left_injective
                have hsum : ∑ y ∈ P j, w (y - q) = α_i := by
                  dsimp [α_i, A_pos]; rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
                calc
                  ∑ y ∈ P j, (if y ∈ P j then w (y - q) / α_i else 0)
                    = ∑ y ∈ P j, w (y - q) / α_i := Finset.sum_congr rfl fun y hy ↦ by simp [hy]
                  _ = (∑ y ∈ P j, w (y - q)) / α_i := (Finset.sum_div _ _ _).symm
                  _ = 1 := by rw [hsum, div_self hαpos.ne']
              · have hinj : Function.Injective (fun y : EuclideanSpace ℝ (Fin d) ↦ y - q) :=
                  sub_left_injective
                have hsum1 : ∑ y ∈ P j, (if y ∈ P j then w (y - q) / α_i else 0) = 1 := by
                  have hsum : ∑ y ∈ P j, w (y - q) = α_i := by
                    dsimp [α_i, A_pos]; rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
                  calc
                    ∑ y ∈ P j, (if y ∈ P j then w (y - q) / α_i else 0)
                      = (∑ y ∈ P j, w (y - q)) / α_i := by
                        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
                    _ = 1 := by rw [hsum, div_self hαpos.ne']
                rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
                dsimp [x, A_pos]
                rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
                have hq_id : ∑ y ∈ P j, (w (y - q) / α_i) • q = q := by
                  rw [← Finset.sum_smul]
                  have hsum : ∑ y ∈ P j, w (y - q) = α_i := by
                    dsimp [α_i, A_pos]; rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
                  rw [← Finset.sum_div, hsum, div_self hαpos.ne', one_smul]
                calc
                  ∑ y ∈ P j, (if y ∈ P j then w (y - q) / α_i else 0) • y
                    = ∑ y ∈ P j, (w (y - q) / α_i) • y :=
                      Finset.sum_congr rfl fun y hy ↦ by simp [hy]
                  _ = (∑ y ∈ P j, (w (y - q) / α_i) • q) +
                        ∑ y ∈ P j, (w (y - q) / α_i) • (y - q) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun y _ ↦ by rw [← smul_add, add_sub_cancel]
                  _ = q + α_i⁻¹ • ∑ y ∈ P j, w (y - q) • (y - q) := by
                      rw [hq_id, Finset.smul_sum]
                      congr 1
                      refine Finset.sum_congr rfl fun y _ ↦ by
                        rw [div_eq_inv_mul, mul_smul]
            refine ⟨x, hx_conv, ?_⟩
            simp only [↓reduceIte]
            dsimp [x]
            rw [add_sub_cancel_left, smul_inv_smul₀ hαpos.ne']
        · by_cases hβ0 : β j = 0
          · obtain ⟨p₀, hp₀⟩ := hne j
            refine ⟨p₀, subset_convexHull ℝ _ hp₀, ?_⟩
            simp only [hji, ↓reduceIte, hβ0, zero_smul]
            have hall : ∀ z ∈ part j, w z = 0 := fun z hz ↦
              (Finset.sum_eq_zero_iff_of_nonneg (fun u hu ↦ by
                rcases Finset.mem_map.mp hu with ⟨⟨u', hu'⟩, _, rfl⟩
                exact hw0 u' (Finset.mem_sdiff.mp hu').1)).mp hβ0 z hz
            rw [Finset.sum_eq_zero fun z hz ↦ by rw [hall z hz, zero_smul], neg_zero]
          · have hβpos : 0 < β j := lt_of_le_of_ne (hβ_nonneg j) (Ne.symm hβ0)
            let x : EuclideanSpace ℝ (Fin d) := q + (β j)⁻¹ • (-(∑ z ∈ part j, w z • z))
            have hpart_sub : ∀ z ∈ part j, q - z ∈ P j := by
              intro z hz
              rcases Finset.mem_map.mp hz with ⟨⟨z', hz'⟩, hflt, rfl⟩
              have hj_eq : idxOf z' hz' = j := (Finset.mem_filter.mp hflt).2
              have hspec := (hpre_neg z' hz').choose_spec.2.choose_spec
              have hpy : ptOf z' hz' ∈ P j := hj_eq ▸ hspec.1
              have hzeq : -(ptOf z' hz' - q) = z' := hspec.2
              have : q - z' = ptOf z' hz' := by conv_lhs => rw [← hzeq]; abel_nf
              exact this ▸ hpy
            have hx_conv : x ∈ convexHull ℝ (P j : Set _) := by
              rw [Finset.convexHull_eq]
              refine ⟨fun y ↦ if -(y - q) ∈ part j then w (-(y - q)) / β j else 0,
                fun y _ ↦ by
                  dsimp only
                  split_ifs with h
                  · rcases Finset.mem_map.mp h with ⟨⟨z', hz'⟩, _, hzeq⟩
                    exact div_nonneg (hzeq ▸ hw0 z' (Finset.mem_sdiff.mp hz').1) hβpos.le
                  · exact le_rfl,
                ?_, ?_⟩
              · have hbij : ∑ y ∈ P j, (if -(y - q) ∈ part j then w (-(y - q)) / β j else 0) =
                    ∑ z ∈ part j, w z / β j := by
                  rw [← Finset.sum_filter]
                  refine Finset.sum_bij (fun y _ ↦ -(y - q))
                    (fun y hy ↦ (Finset.mem_filter.mp hy).2)
                    (fun a _ b _ h ↦ by
                      have : a - q = b - q := neg_injective h
                      exact sub_left_injective this)
                    (fun z hz ↦ ⟨q - z, Finset.mem_filter.mpr ⟨hpart_sub z hz, by
                      have : -(q - z - q) = z := by abel
                      rwa [this]⟩, by abel⟩)
                    (fun _ _ ↦ rfl)
                rw [hbij, ← Finset.sum_div, div_self hβpos.ne']
              · have hsum1 : ∑ y ∈ P j, (if -(y - q) ∈ part j then w (-(y - q)) / β j else 0) =
                1 := by
                  rw [← Finset.sum_filter]
                  have hbij : ∑ y ∈ (P j).filter (fun y ↦ -(y - q) ∈ part j), w (-(y - q)) / β j =
                      ∑ z ∈ part j, w z / β j :=
                    Finset.sum_bij (fun y _ ↦ -(y - q))
                      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
                      (fun a _ b _ h ↦ sub_left_injective (neg_injective h))
                      (fun z hz ↦ ⟨q - z, Finset.mem_filter.mpr ⟨hpart_sub z hz, by
                        have : -(q - z - q) = z := by abel
                        rwa [this]⟩, by abel⟩)
                      (fun _ _ ↦ rfl)
                  rw [hbij, ← Finset.sum_div, div_self hβpos.ne']
                rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
                dsimp [x]
                simp only [ite_smul, zero_smul]
                rw [← Finset.sum_filter]
                have hbij : ∑ y ∈ (P j).filter (fun y ↦ -(y - q) ∈ part j),
                      (w (-(y - q)) / β j) • y =
                    ∑ z ∈ part j, (w z / β j) • (q - z) :=
                  Finset.sum_bij (fun y _ ↦ -(y - q))
                    (fun y hy ↦ (Finset.mem_filter.mp hy).2)
                    (fun a _ b _ h ↦ sub_left_injective (neg_injective h))
                    (fun z hz ↦ ⟨q - z, Finset.mem_filter.mpr ⟨hpart_sub z hz, by
                      have : -(q - z - q) = z := by abel
                      rwa [this]⟩, by abel⟩)
                    (fun y _ ↦ by congr 1; abel)
                rw [hbij]
                have hq1 : ∑ z ∈ part j, (w z / β j) • q = q := by
                  rw [← Finset.sum_smul, ← Finset.sum_div, div_self hβpos.ne', one_smul]
                calc
                  ∑ z ∈ part j, (w z / β j) • (q - z)
                    = (∑ z ∈ part j, (w z / β j) • q) + ∑ z ∈ part j, (w z / β j) • (-z) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun z _ ↦ by rw [← smul_add, sub_eq_add_neg]
                  _ = q + (β j)⁻¹ • (-(∑ z ∈ part j, w z • z)) := by
                      rw [hq1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                      congr 1
                      refine Finset.sum_congr rfl fun z _ ↦ by
                        rw [div_eq_inv_mul, mul_smul, smul_neg, smul_neg]
            refine ⟨x, hx_conv, ?_⟩
            simp only [hji, ↓reduceIte]
            dsimp [x]
            rw [add_sub_cancel_left, smul_inv_smul₀ hβpos.ne']
      choose x hx_conv hx_eq using hex_x
      -- Obtain `∑ j, c_j • (x j - q) = 0` where `c_i = α_i ≥ 0` and `c_j = -β j ≤ 0` (`j ≠ i`).
      let coef : Fin (d + 1) → ℝ := fun j ↦ if j = i then α_i else -β j
      have hcoef_sum : ∑ j : Fin (d + 1), coef j • (x j - q) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi_term : coef i • (x i - q) = ∑ z ∈ A_pos, w z • z := by
          simpa [coef] using hx_eq i
        have hrest : ∑ j ∈ Finset.univ.erase i, coef j • (x j - q) =
            ∑ z ∈ K_neg, w z • z := by
          have h1 : ∑ j ∈ Finset.univ.erase i, coef j • (x j - q) =
              ∑ j ∈ Finset.univ.erase i, ∑ z ∈ part j, w z • z := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hj_eq := hx_eq j
            simp only [hji, ↓reduceIte] at hj_eq
            simp only [coef, hji, ↓reduceIte, neg_smul, hj_eq, neg_neg]
          rw [h1, ← Finset.sum_biUnion (fun a _ b _ hab ↦ hpart_disj hab)]
          have hbi_eq : (Finset.univ.erase i).biUnion part = K_neg := by
            rw [← hpart_union]
            ext z
            simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            constructor
            · rintro ⟨j, _, hz⟩; exact ⟨j, hz⟩
            · rintro ⟨j, hz⟩
              refine ⟨j, ?_, hz⟩
              intro hji; subst hji
              rcases Finset.mem_map.mp hz with ⟨⟨z', hz'⟩, hflt, _⟩
              exact (hpre_neg z' hz').choose_spec.1 (Finset.mem_filter.mp hflt).2
          rw [hbi_eq]
        rw [hi_term, hrest, hK_split]
      -- By `enclosing_convexHull_pos_weights`, the linear dependency space of `{x j - q}` is
      -- 1-dimensional spanned by a strictly positive vector `lam`!
      obtain ⟨⟨lam, hlam_pos, hlam_sum⟩, hli_drop⟩ :=
        enclosing_convexHull_pos_weights hgp hq hsub hne henc x hx_conv
      -- Express `coef` as `t • lam` using linear independence of `{x j - q : j ≠ i}`!
      let t : ℝ := coef i / lam i
      have hdiff_sum : ∑ j : {j : Fin (d + 1) // j ≠ i},
          (coef j.1 - t * lam j.1) • (x j.1 - q) = 0 := by
        have h1 : ∑ j : Fin (d + 1), (coef j - t * lam j) • (x j - q) = 0 := by
          calc
            ∑ j : Fin (d + 1), (coef j - t * lam j) • (x j - q)
              = (∑ j, coef j • (x j - q)) - t • (∑ j, lam j • (x j - q)) := by
                rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, sub_smul]
            _ = 0 := by rw [hcoef_sum, hlam_sum, smul_zero, sub_zero]
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
          (fun j ↦ (coef j - t * lam j) • (x j - q)) (Finset.mem_univ i)
        have hti : coef i - t * lam i = 0 := by dsimp [t]; field_simp [(hlam_pos i).ne']; ring
        rw [hti, zero_smul, zero_add, h1] at hsplit
        rw [← hsplit]
        refine Finset.sum_bij (fun j _ ↦ j.1)
          (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
          (fun a _ b _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hall := Fintype.linearIndependent_iff.mp (hli_drop i)
        (fun j ↦ coef j.1 - t * lam j.1) hdiff_sum
      -- Since `q ∉ S` and `P 0` is nonempty, `1 ≤ d`, so there exists `j₀ ≠ i`!
      have hd : 1 ≤ d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        subst hd_eq
        obtain ⟨p₀, hp₀⟩ := hne 0
        have hpq : p₀ = q := by ext k; exact k.elim0
        exact hq (hpq ▸ Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hp₀⟩)
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (d + 1), j₀ ≠ i := by
        by_cases hi0 : i = 0
        · exact ⟨⟨1, by omega⟩,
          by intro h; rw [hi0] at h; exact absurd (congrArg Fin.val h) (by simp)⟩
        · exact ⟨0, Ne.symm hi0⟩
      have hj₀_eq : -β j₀ = t * lam j₀ := by
        have h := hall ⟨j₀, hj₀⟩
        simp only [coef, hj₀, ↓reduceIte] at h
        linarith
      -- `t = α_i / lam i ≥ 0`, while `-β j₀ ≤ 0` and `lam j₀ > 0`, forcing `t = 0`, `α_i = 0`,
      -- and `β j = 0` for all `j ≠ i`, contradicting `α_i + ∑ β j = 1`!
      have ht_nonneg : 0 ≤ t := div_nonneg (by simpa [coef] using hαi_nonneg) (hlam_pos i).le
      have ht_le : t ≤ 0 := by
        have h1 : t * lam j₀ ≤ 0 := by linarith [hβ_nonneg j₀]
        exact nonpos_of_mul_nonpos_left h1 (hlam_pos j₀)
      have ht0 : t = 0 := le_antisymm ht_le ht_nonneg
      have hα0 : α_i = 0 := by
        have : coef i / lam i = 0 := ht0
        have hc0 := (div_eq_zero_iff.mp this).resolve_right (hlam_pos i).ne'
        simpa [coef] using hc0
      have hβ0_all : ∀ j : Fin (d + 1), β j = 0 := by
        intro j
        by_cases hji : j = i
        · exact hji ▸ hβi
        · have h := hall ⟨j, hji⟩
          simp only [coef, hji, ↓reduceIte, ht0, zero_mul, sub_zero, neg_eq_zero] at h
          exact h
      have hsumβ0 : ∑ j : Fin (d + 1), β j = 0 := Finset.sum_eq_zero fun j _ ↦ hβ0_all j
      linarith
    -- Apply strict Hahn-Banach separation of `0` from the compact convex set `convexHull ℝ K`.
    have hcomp : IsCompact (convexHull ℝ (K : Set (EuclideanSpace ℝ (Fin d)))) :=
      (Finset.finite_toSet K).isCompact_convexHull ℝ
    obtain ⟨f, u, hfu0, hfuK⟩ :=
      geometric_hahn_banach_point_closed
        (convex_convexHull ℝ (K : Set (EuclideanSpace ℝ (Fin d)))) hcomp.isClosed h0not
    have hu_pos : 0 < u := by simpa using hfu0
    let v : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hv_apply : ∀ z, inner ℝ v z = f z := fun z ↦ by
      rw [InnerProductSpace.toDual_symm_apply]
    have hv_pos : ∀ x ∈ P i, 0 < inner ℝ v (x - q) := fun x hx ↦ by
      rw [hv_apply]
      exact lt_trans hu_pos (hfuK (x - q) (subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))))
    have hv_neg : ∀ j, j ≠ i → ∀ x ∈ P j, inner ℝ v (x - q) < 0 := fun j hji x hx ↦ by
      have hpos := lt_trans hu_pos (hfuK (-(x - q)) (subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hx⟩))))))
      rw [← hv_apply, inner_neg_right] at hpos
      linarith
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨x₀, hx₀⟩ := hne i
      have := hv_pos x₀ hx₀
      rw [hv0, inner_zero_left] at this
      linarith
    exact ⟨v, hv_ne, hv_pos, hv_neg⟩
  choose v hv_ne hv_pos hv_neg using hsep
  let H : Fin (d + 1) → ClosedHalfspace d q := fun i ↦ ⟨v i, hv_ne i⟩
  -- Step 2: Prove `⋂ i, (H i).opposite.carrier = {q}` (and hence `HalfspacesInGeneralPosition H`
  -- and `⋃ i, (H i).carrier = Set.univ`!).
  have hinter_opp : (⋂ i, (H i).opposite.carrier) = {q} := by
    choose s hs using hne
    have hsS : ∀ i, s i ∈ (S : Set _) := fun i ↦ Finset.mem_coe.mpr (hsub i (hs i))
    have hsinj : Function.Injective s := fun i j hij ↦ by
      by_contra hne_ij
      exact Finset.disjoint_left.mp (henc_disj hne_ij) (hs i) (hij ▸ hs j)
    obtain ⟨w, hwpos, _, hwsum⟩ :=
      mem_convexHull_pos_weights_of_inGeneralPosition hgp hq hsS hsinj (henc_trans s hs)
    have hli0 := linearIndependent_sub_of_inGeneralPosition hgp hq
      (ι := {i : Fin (d + 1) // i ≠ 0}) (by simp [Fintype.card_subtype_compl])
      (p := fun i ↦ s i.1) (fun i ↦ hsS i.1) (fun a b h ↦ Subtype.ext (hsinj h))
    let B : Module.Basis {i : Fin (d + 1) // i ≠ 0} ℝ (EuclideanSpace ℝ (Fin d)) :=
      basisOfLinearIndependentOfCardEqFinrank' _ hli0
        (by rw [finrank_euclideanSpace_fin]; simp [Fintype.card_subtype_compl])
    ext x
    simp only [Set.mem_iInter, ClosedHalfspace.mem_opposite_carrier_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxq
      -- Express `-(x - q)` as `∑ j ≠ k, d_j • (s j - q)` with `d_j ≥ 0` and not all `0`!
      let c : Fin (d + 1) → ℝ := fun i ↦ if hi : i = 0 then 0 else B.repr (-(x - q)) ⟨i, hi⟩
      have hneg_eq : -(x - q) = ∑ i : Fin (d + 1), c i • (s i - q) := by
        have hrep := (B.sum_repr (-(x - q))).symm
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
      have hshift : -(x - q) = ∑ j ∈ Finset.univ.erase k, (c j - t * w j) • (s j - q) := by
        have h0 : t • (∑ j : Fin (d + 1), w j • (s j - q)) = 0 := by rw [hwsum, smul_zero]
        have h1 : -(x - q) = ∑ j : Fin (d + 1), (c j - t * w j) • (s j - q) := by
          calc
            -(x - q) = (∑ j : Fin (d + 1), c j • (s j - q)) -
                t • (∑ j : Fin (d + 1), w j • (s j - q)) := by rw [hneg_eq, h0, sub_zero]
            _ = ∑ j : Fin (d + 1), (c j - t * w j) • (s j - q) := by
                rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, sub_smul]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have htk : c k - t * w k = 0 := by dsimp [t]; field_simp [(hwpos k).ne']; ring
        rw [htk, zero_smul, zero_add]
      have hdj_nonneg : ∀ j ∈ Finset.univ.erase k, 0 ≤ c j - t * w j := fun j _ ↦ by
        have hle := mul_le_mul_of_nonneg_right (hk_min j (Finset.mem_univ j)) (hwpos j).le
        rw [div_mul_cancel₀ _ (hwpos j).ne'] at hle; linarith
      have hex_pos : ∃ j ∈ Finset.univ.erase k, 0 < c j - t * w j := by
        by_contra hall
        push Not at hall
        have hzero : -(x - q) = 0 := by
          rw [hshift]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [le_antisymm (hall j hj) (hdj_nonneg j hj), zero_smul]
        exact hxq (sub_eq_zero.mp (neg_eq_zero.mp hzero))
      -- Evaluate `inner ℝ (v k)` on `-(x - q)`: it is `< 0`, so `inner ℝ (v k) (x - q) > 0`!
      have hneg_inner : inner ℝ (v k) (-(x - q)) < 0 := by
        rw [hshift, inner_sum]
        rcases hex_pos with ⟨j₀, hj₀, hpos0⟩
        have hle : ∑ j ∈ Finset.univ.erase k, inner ℝ (v k) ((c j - t * w j) • (s j - q)) ≤
            inner ℝ (v k) ((c j₀ - t * w j₀) • (s j₀ - q)) := by
          rw [← Finset.add_sum_erase _ _ hj₀]
          have hrest : ∑ j ∈ (Finset.univ.erase k).erase j₀,
              inner ℝ (v k) ((c j - t * w j) • (s j - q)) ≤ 0 := by
            refine Finset.sum_nonpos fun j hj ↦ ?_
            have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
            rw [inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos
              (hdj_nonneg j (Finset.mem_of_mem_erase hj)) (hv_neg k j hjk (s j) (hs j)).le
          linarith
        have hstrict : inner ℝ (v k) ((c j₀ - t * w j₀) • (s j₀ - q)) < 0 := by
          rw [inner_smul_right]
          exact mul_neg_of_pos_of_neg hpos0
            (hv_neg k j₀ (Finset.mem_erase.mp hj₀).1 (s j₀) (hs j₀))
        linarith
      rw [inner_neg_right] at hneg_inner
      have hxk := hx k
      dsimp [H] at hxk
      linarith
    · rintro rfl i; simp
  have hgp_opp := halfspacesInGeneralPosition_of_iInter_eq_singleton hinter_opp
  have hgpH : HalfspacesInGeneralPosition H := by
    have hrew : H = fun i ↦ ((H i).opposite).opposite := by funext i; simp
    rw [hrew]; exact hgp_opp.opposite
  have hcap : ∀ i, (H i).carrier ∩ (S : Set _) = (P i : Set _) := by
    intro i; ext x
    simp only [Set.mem_inter_iff, ClosedHalfspace.mem_carrier_iff, Finset.mem_coe, S,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxH, j, hxj⟩
      by_cases hji : j = i
      · exact hji ▸ hxj
      · linarith [hv_neg i j hji x hxj]
    · intro hxi
      exact ⟨(hv_pos i x hxi).le, i, hxi⟩
  have hbdy : ∀ i, ∀ x ∈ S, x ∉ (H i).boundary := by
    intro i x hx hb
    rw [ClosedHalfspace.mem_boundary_iff] at hb
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    by_cases hji : j = i
    · linarith [hv_pos i x (hji ▸ hxj)]
    · linarith [hv_neg i j hji x hxj]
  have hunion : (⋃ i, (H i).carrier) = Set.univ := by
    have h1 := (halfspaces_reformulation henc_disj hgpH hbdy).mpr
      ⟨fun i ↦ by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, ClosedHalfspace.mem_opposite_carrier_iff,
          Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxH, j, hxj⟩
          by_cases hji : j = i
          · exact hji ▸ hxj
          · linarith [hv_pos j x hxj, hxH j hji]
        · intro hxi
          exact ⟨fun j hji ↦ (hv_neg j i (Ne.symm hji) x hxi).le, i, hxi⟩,
       hinter_opp⟩
    exact h1.2
  refine ⟨H, hgpH, fun i x hx ↦ (ClosedHalfspace.mem_openCarrier_iff (H i)).mpr (hv_pos i x hx),
    fun i j hij x hx ↦ ?_, hcap, hunion, hinter_opp⟩
  simp only [ClosedHalfspace.mem_openCarrier_iff, ClosedHalfspace.opposite_normal, inner_neg_left,
    neg_pos, H]
  exact hv_neg i j hij.symm x hx

end SeparatingAndRotation

end Papers.arxiv_2402_12371
