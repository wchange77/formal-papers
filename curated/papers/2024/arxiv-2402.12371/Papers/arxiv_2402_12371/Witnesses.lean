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

public import Papers.arxiv_2402_12371.HigherDimAlgorithm
public import Papers.arxiv_2402_12371.PlanarAlgorithm

import Mathlib.Analysis.Convex.Combination

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2402.12371`)

Concrete, non-degenerate, unconditional joint-hypothesis witnesses inhabiting the planar and
higher-dimensional main theorems of `arXiv:2402.12371`:

- `witness_planar_two_enclosing`: a 6-point planar configuration in general position around
  `q = (0, 0)` with exact enclosing depth `2`, witnessing `enclosingDepth`,
  `planarEnclosingDepthAlg_correct`, and `higherDimEnclosingDepthAlg_correct` in `d = 2`.
- `witness_3d_simplex_enclosing`: a 4-point 3D tetrahedron in general position around
  `q = (0, 0, 0)` with exact enclosing depth `1`, witnessing `exists_separating_halfspaces`,
  `exists_rotated_halfspaces`, `encloses_iff_exists_boundary_halfspaces`, and
  `higherDimEnclosingDepthAlg_correct` in `d = 3`.
-/

public section

namespace Papers.arxiv_2402_12371

open scoped BigOperators

private def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private def pt3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

/-- Non-degenerate planar witness: 6 integer-coordinate points in `ℝ²` in general position with
`q = (0, 0)` whose exact enclosing depth is `2`, simultaneously witnessing both the planar
`O(n log n)` algorithm (Theorem 1) and the general-dimensional `O(n^{d^2})` algorithm (Theorem 2).
-/
theorem witness_planar_two_enclosing :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)),
      S.card = 6 ∧
      InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      q ∉ S ∧
      enclosingDepth S q = 2 ∧
      (planarEnclosingDepthAlg S q).ret = 2 ∧
      (higherDimEnclosingDepthAlg 2 S q).ret = 2 := by
  let q := pt2 0 0
  let a₁ := pt2 3 0
  let a₂ := pt2 3 1
  let b₁ := pt2 (-2) 3
  let b₂ := pt2 (-3) 2
  let c₁ := pt2 (-2) (-3)
  let c₂ := pt2 (-1) (-3)
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂, b₁, b₂, c₁, c₂}
  let P : Fin 3 → Finset (EuclideanSpace ℝ (Fin 2)) := ![{a₁, a₂}, {b₁, b₂}, {c₁, c₂}]
  have hne : ∀ x y : EuclideanSpace ℝ (Fin 2), 10 * x 0 + x 1 ≠ 10 * y 0 + y 1 → x ≠ y := by
    intro x y h heq; exact h (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ 10 * v 0 + v 1) heq)
  have hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hA : insert q (S : Set (EuclideanSpace ℝ (Fin 2))) =
        (({q, a₁, a₂, b₁, b₂, c₁, c₂} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
      ext x; simp [S]
    rw [hA]
    refine inGeneralPositionSet_of_finset_card_le_three fun u hu v hv w hw huv hvw hwu ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (huv rfl).elim
      | exact (hvw rfl).elim
      | exact (hwu rfl).elim
      | norm_num [q, a₁, a₂, b₁, b₂, c₁, c₂, pt2]
  have hq : q ∉ S := by
    intro hqS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with h | h | h | h | h | h <;>
      (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ 10 * v 0 + v 1) h
       norm_num [q, a₁, a₂, b₁, b₂, c₁, c₂, pt2] at h0)
  have hScard : S.card = 6 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat' apply And.intro
      all_goals
        apply hne; norm_num [a₁, a₂, b₁, b₂, c₁, c₂, pt2]
  have hK2 : KEncloses 2 P q := by
    rw [kEncloses_iff, encloses_iff]
    have hdisj_pair : ∀ u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
        u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ →
        Disjoint ({u₁, u₂} : Finset (EuclideanSpace ℝ (Fin 2))) {v₁, v₂} := by
      intro u₁ u₂ v₁ v₂ h11 h12 h21 h22
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> first
        | exact h11 h | exact h12 h | exact h21 h | exact h22 h
    have hd12 : Disjoint ({a₁, a₂} : Finset _) {b₁, b₂} :=
      hdisj_pair _ _ _ _ (hne _ _ (by norm_num [a₁, b₁, pt2]))
        (hne _ _ (by norm_num [a₁, b₂, pt2])) (hne _ _ (by norm_num [a₂, b₁, pt2]))
        (hne _ _ (by norm_num [a₂, b₂, pt2]))
    have hd13 : Disjoint ({a₁, a₂} : Finset _) {c₁, c₂} :=
      hdisj_pair _ _ _ _ (hne _ _ (by norm_num [a₁, c₁, pt2]))
        (hne _ _ (by norm_num [a₁, c₂, pt2])) (hne _ _ (by norm_num [a₂, c₁, pt2]))
        (hne _ _ (by norm_num [a₂, c₂, pt2]))
    have hd23 : Disjoint ({b₁, b₂} : Finset _) {c₁, c₂} :=
      hdisj_pair _ _ _ _ (hne _ _ (by norm_num [b₁, c₁, pt2]))
        (hne _ _ (by norm_num [b₁, c₂, pt2])) (hne _ _ (by norm_num [b₂, c₁, pt2]))
        (hne _ _ (by norm_num [b₂, c₂, pt2]))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact (hij rfl).elim
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm
      · exact (hij rfl).elim
    · intro p hp
      have hp0 : p 0 = a₁ ∨ p 0 = a₂ := by simpa [P] using hp 0
      have hp1 : p 1 = b₁ ∨ p 1 = b₂ := by simpa [P] using hp 1
      have hp2 : p 2 = c₁ ∨ p 2 = c₂ := by simpa [P] using hp 2
      have hrange : Set.range p = ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨r, rfl⟩; fin_cases r <;> simp
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      have hq0 : q = 0 := by ext k; fin_cases k <;> simp [q, pt2]
      rw [hrange, hq0]
      rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;>
        (have hc1 : 0 < cross2D (p 0) (p 1) := by
           rw [h0, h1, cross2D_apply]; norm_num [a₁, a₂, b₁, b₂, c₁, c₂, pt2]
         have hc2 : 0 < cross2D (p 1) (p 2) := by
           rw [h1, h2, cross2D_apply]; norm_num [a₁, a₂, b₁, b₂, c₁, c₂, pt2]
         have hc3 : 0 < cross2D (p 2) (p 0) := by
           rw [h2, h0, cross2D_apply]; norm_num [a₁, a₂, b₁, b₂, c₁, c₂, pt2]
         exact (zero_mem_convexHull_triple_iff_cross2D hc1.ne' hc2.ne' hc3.ne').mpr
           (Or.inl ⟨hc1, hc2, hc3⟩))
    · intro i
      fin_cases i
      · change ({a₁, a₂} : Finset _).card = 2
        rw [Finset.card_pair]; apply hne; norm_num [a₁, a₂, pt2]
      · change ({b₁, b₂} : Finset _).card = 2
        rw [Finset.card_pair]; apply hne; norm_num [b₁, b₂, pt2]
      · change ({c₁, c₂} : Finset _).card = 2
        rw [Finset.card_pair]; apply hne; norm_num [c₁, c₂, pt2]
  have hPsub : ∀ i, P i ⊆ S := by
    intro i; fin_cases i <;> simp [P, S, Finset.insert_subset_iff]
  have hed : enclosingDepth S q = 2 := by
    apply le_antisymm
    · have hmul := mul_enclosingDepth_le_card S q
      omega
    · exact le_enclosingDepth_iff.mpr ⟨P, hPsub, hK2⟩
  refine ⟨S, q, hScard, hgp, hq, hed, ?_, ?_⟩
  · rw [planarEnclosingDepthAlg_correct hgp hq, hed]
  · rw [higherDimEnclosingDepthAlg_correct hgp hq, hed]

/-- Non-degenerate 3D witness: a 4-point tetrahedron in `ℝ³` in general position with `q = (0,0,0)`
whose exact enclosing depth is `1`, witnessing `higherDimEnclosingDepthAlg_correct` in `d = 3`. -/
theorem witness_3d_simplex_enclosing :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 3))) (q : EuclideanSpace ℝ (Fin 3)),
      S.card = 4 ∧
      InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      q ∉ S ∧
      enclosingDepth S q = 1 ∧
      (higherDimEnclosingDepthAlg 3 S q).ret = 1 := by
  let q := pt3 0 0 0
  let p₀ := pt3 1 1 1
  let p₁ := pt3 1 (-1) (-1)
  let p₂ := pt3 (-1) 1 (-1)
  let p₃ := pt3 (-1) (-1) 1
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁, p₂, p₃}
  let P : Fin 4 → Finset (EuclideanSpace ℝ (Fin 3)) := ![{p₀}, {p₁}, {p₂}, {p₃}]
  have hScard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat' apply And.intro
      all_goals
        intro h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ 100 * v 0 + 10 * v 1 + v 2) h
        norm_num [p₀, p₁, p₂, p₃, pt3] at h0
  have hq : q ∉ S := by
    intro hqS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with h | h | h | h <;>
      (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ 100 * v 0 + 10 * v 1 + v 2) h
       norm_num [q, p₀, p₁, p₂, p₃, pt3] at h0)
  -- Helper: any concrete 4-tuple with nonsingular difference matrix is affinely independent!
  have haff4_tuple : ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (∀ a b c : ℝ,
        a * (v 1 0 - v 0 0) + b * (v 2 0 - v 0 0) + c * (v 3 0 - v 0 0) = 0 →
        a * (v 1 1 - v 0 1) + b * (v 2 1 - v 0 1) + c * (v 3 1 - v 0 1) = 0 →
        a * (v 1 2 - v 0 2) + b * (v 2 2 - v 0 2) + c * (v 3 2 - v 0 2) = 0 →
        a = 0 ∧ b = 0 ∧ c = 0) →
      AffineIndependent ℝ v := by
    intro v hsolve
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin 4), Fintype.linearIndependent_iff]
    intro g hg
    have heq_coord : ∀ k : Fin 3,
        g ⟨1, by decide⟩ * (v 1 k - v 0 k) +
        g ⟨2, by decide⟩ * (v 2 k - v 0 k) +
        g ⟨3, by decide⟩ * (v 3 k - v 0 k) = 0 := by
      intro k
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w k) hg
      have huniv : (Finset.univ : Finset {j : Fin 4 // j ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
      simpa [vsub_eq_sub, add_assoc] using h
    have hs := hsolve _ _ _ (heq_coord 0) (heq_coord 1) (heq_coord 2)
    intro i
    rcases i with ⟨idx, hidx⟩
    fin_cases idx
    · exact (hidx rfl).elim
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
  have haff_sub : ∀ (T : Finset (EuclideanSpace ℝ (Fin 3))) (v : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      AffineIndependent ℝ v → (∀ x ∈ T, ∃ i : Fin 4, v i = x) →
      AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3)) := by
    intro T v hv hcov
    choose idx hidx using fun x : T ↦ hcov x.1 x.2
    have hinj : Function.Injective idx := fun a b hab ↦ Subtype.ext (by
      rw [← hidx a, ← hidx b, hab])
    have hcomp := hv.comp_embedding ⟨idx, hinj⟩
    convert hcomp using 1
    funext x; exact (hidx x).symm
  have hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 3)))) := by
    let A : Finset (EuclideanSpace ℝ (Fin 3)) := insert q S
    have hA_coe : insert q (S : Set (EuclideanSpace ℝ (Fin 3))) = (A : Set _) := by
      ext x; simp [A]
    have hAcard : A.card = 5 := by rw [Finset.card_insert_of_notMem hq, hScard]
    rw [hA_coe]
    refine inGeneralPositionSet_of_inAffineGeneralPosition (by omega) ?_
    rw [EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent]
    intro T hTA hTcard
    have hTA' : T ⊆ A := Finset.coe_subset.mp hTA
    have hdiff : (A \ T).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTA', hAcard, hTcard]; omega)
    rcases hdiff with ⟨u, hu⟩
    have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
    have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
    have hT_mem : ∀ x ∈ T, x ≠ u ∧ (x = q ∨ x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃) := fun x hx ↦
      ⟨fun h ↦ huT (h ▸ hx), by
        simpa [A, S, Finset.mem_insert, Finset.mem_singleton] using hTA' hx⟩
    simp only [A, S, Finset.mem_insert, Finset.mem_singleton] at huA
    rcases huA with rfl | rfl | rfl | rfl | rfl
    · refine haff_sub T ![p₀, p₁, p₂, p₃] (haff4_tuple _ fun a b c h0 h1 h2 ↦ ?_) fun x hx ↦ ?_
      · norm_num [p₀, p₁, p₂, p₃, pt3] at h0 h1 h2
        exact ⟨by linarith, by linarith, by linarith⟩
      · rcases hT_mem x hx with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
        · exact (hne rfl).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    · refine haff_sub T ![q, p₁, p₂, p₃] (haff4_tuple _ fun a b c h0 h1 h2 ↦ ?_) fun x hx ↦ ?_
      · norm_num [q, p₁, p₂, p₃, pt3] at h0 h1 h2
        exact ⟨by linarith, by linarith, by linarith⟩
      · rcases hT_mem x hx with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
        · exact ⟨0, rfl⟩
        · exact (hne rfl).elim
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    · refine haff_sub T ![q, p₀, p₂, p₃] (haff4_tuple _ fun a b c h0 h1 h2 ↦ ?_) fun x hx ↦ ?_
      · norm_num [q, p₀, p₂, p₃, pt3] at h0 h1 h2
        exact ⟨by linarith, by linarith, by linarith⟩
      · rcases hT_mem x hx with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact (hne rfl).elim
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    · refine haff_sub T ![q, p₀, p₁, p₃] (haff4_tuple _ fun a b c h0 h1 h2 ↦ ?_) fun x hx ↦ ?_
      · norm_num [q, p₀, p₁, p₃, pt3] at h0 h1 h2
        exact ⟨by linarith, by linarith, by linarith⟩
      · rcases hT_mem x hx with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact (hne rfl).elim
        · exact ⟨3, rfl⟩
    · refine haff_sub T ![q, p₀, p₁, p₂] (haff4_tuple _ fun a b c h0 h1 h2 ↦ ?_) fun x hx ↦ ?_
      · norm_num [q, p₀, p₁, p₂, pt3] at h0 h1 h2
        exact ⟨by linarith, by linarith, by linarith⟩
      · rcases hT_mem x hx with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact (hne rfl).elim
  have hK1 : KEncloses 1 P q := by
    rw [kEncloses_iff, encloses_iff]
    have hdisj_s : ∀ u v : EuclideanSpace ℝ (Fin 3),
        100 * u 0 + 10 * u 1 + u 2 ≠ 100 * v 0 + 10 * v 1 + v 2 →
        Disjoint ({u} : Finset (EuclideanSpace ℝ (Fin 3))) {v} := by
      intro u v hne_uv
      rw [Finset.disjoint_singleton]
      intro h
      exact hne_uv (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ 100 * w 0 + 10 * w 1 + w 2) h)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | (apply hdisj_s; norm_num [p₀, p₁, p₂, p₃, pt3])
    · intro p hp
      have hp0 : p 0 = p₀ := Finset.mem_singleton.mp (hp 0)
      have hp1 : p 1 = p₁ := Finset.mem_singleton.mp (hp 1)
      have hp2 : p 2 = p₂ := Finset.mem_singleton.mp (hp 2)
      have hp3 : p 3 = p₃ := Finset.mem_singleton.mp (hp 3)
      rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, fun _ ↦ (1 / 4 : ℝ), fun _ _ ↦ by norm_num, by simp, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]
      ext k
      fin_cases k <;> simp [Fin.sum_univ_four, hp0, hp1, hp2, hp3, q, p₀, p₁, p₂, p₃, pt3]
    · intro i; fin_cases i <;> simp [P]
  have hPsub : ∀ i, P i ⊆ S := by
    intro i; fin_cases i <;> simp [P, S]
  have hed : enclosingDepth S q = 1 := by
    apply le_antisymm
    · have hmul := mul_enclosingDepth_le_card S q
      omega
    · exact le_enclosingDepth_iff.mpr ⟨P, hPsub, hK1⟩
  refine ⟨S, q, hScard, hgp, hq, hed, ?_⟩
  rw [higherDimEnclosingDepthAlg_correct hgp hq, hed]

end Papers.arxiv_2402_12371
