module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper,
   "Localization from Pseudoranges: Quadrics and Duality", arXiv:2605.28436,
   https://arxiv.org/abs/2605.28436. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28436.QuadricShape
public import Papers.arxiv_2605_28436.DifferentRanks

import Mathlib.Tactic.FinCases

/-!
# General Multi-Satellite Duality and Rank-Reduction Procedure

This module formalizes Section 7 of Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard Lean
axioms.

## Main declarations

* `gpsDual`: the general dual locus `M^*` for arbitrary (possibly infinite) sets
  `M ⊆ ℝ × Eucl n`, together with Galois/closure identities and finite-tuple bridges.
* `genTildeH`, `gpsDual_eq_ite_of_maxRank`, `exists_maxRank_subtuple`: unified residual
  and rank-reduction characterization for arbitrary sets `M`.
* `exists_perm_rank_submatrix_eq`, `procBaseSqSolSet`, `procSqSolSet`,
  `procSqSolSet_eq_gpsSqSolSet`: row-reordering reduction procedure computing `gpsSqSolSet`
  without any rank hypothesis.
* `exists_finite_subset_gpsDual_eq_of_nonempty`, `exists_finite_subset_gpsDual_eq_of_empty`,
  `gpsDual_three_same_pos_eq_empty`, `exists_finite_gpsDual_eq_of_isClosed`,
  `proj_gpsDual_classification`: finite witness bounds and classification of projections of
  closed sets, plus the parabolic witness `exParaS`, `exParaT`.

## Source correspondence

* `\label{sDuality}`, `\label{eqXM}`: `gpsDual`, `gpsDual_range_eq_gpsSqSolSet`.
* `\label{pGPS}`: `exists_perm_rank_submatrix_eq`, `procBaseSqSolSet`, `procSqSolSet`,
  `procSqSolSet_eq_gpsSqSolSet`.
* `\label{pM}`: `genTildeH`, `exists_maxRank_subtuple`, `gpsDual_eq_ite_of_maxRank`.
* `\label{rM}`: `exists_finite_subset_gpsDual_eq_of_nonempty`,
  `exists_finite_subset_gpsDual_eq_of_empty`, `gpsDual_three_same_pos_eq_empty`.
* `\label{rDuality}`: `subset_gpsDual_gpsDual`, `gpsDual_anti`, `gpsDual_gpsDual_gpsDual`,
  `isClosed_gpsDual_iff`, `exists_finite_gpsDual_eq_of_isClosed`,
  `proj_gpsDual_classification`.

## Formalization Notes

* In `\label{rDuality}` (`arXiv:2605.28436`), the summary list of projections of closed subsets
  `M` to `ℝ^n` omits paraboloids of revolution (`e = 1`, `3 ≤ m ≤ n`, `⟨u, v⟩ ≠ α`), which
  genuinely occur (witnessed by `exParaS`, `exParaT`; see `exPara_not_in_remark74_list` and
  the full classification in `proj_gpsDual_classification`).
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## General dual locus and closure properties -/

section DualOperator
variable {n : ℕ}

/-- The general dual locus `M^* ⊆ ℝ × Eucl n` of pairs `(b, x)` satisfying
`‖s - x‖ ^ 2 - (t - b) ^ 2 = 0` for all `(t, s) ∈ M`. -/
@[expose] def gpsDual (M : Set (ℝ × Eucl n)) : Set (ℝ × Eucl n) :=
  {p | ∀ q ∈ M, ‖q.2 - p.2‖ ^ 2 - (q.1 - p.1) ^ 2 = 0}

theorem gpsDual_def (M : Set (ℝ × Eucl n)) :
    gpsDual M = {p | ∀ q ∈ M, ‖q.2 - p.2‖ ^ 2 - (q.1 - p.1) ^ 2 = 0} := rfl

@[simp, grind =]
theorem mem_gpsDual_iff {M : Set (ℝ × Eucl n)} {p : ℝ × Eucl n} :
    p ∈ gpsDual M ↔ ∀ q ∈ M, ‖q.2 - p.2‖ ^ 2 - (q.1 - p.1) ^ 2 = 0 := Iff.rfl

theorem mem_gpsDual_iff_norm_sq_eq {M : Set (ℝ × Eucl n)} {p : ℝ × Eucl n} :
    p ∈ gpsDual M ↔ ∀ q ∈ M, ‖q.2 - p.2‖ ^ 2 = (q.1 - p.1) ^ 2 :=
  forall₂_congr fun _ _ ↦ sub_eq_zero

private theorem norm_sub_sq_sub_sq_comm (p q : ℝ × Eucl n) :
    ‖q.2 - p.2‖ ^ 2 - (q.1 - p.1) ^ 2 = ‖p.2 - q.2‖ ^ 2 - (p.1 - q.1) ^ 2 := by
  rw [norm_sub_rev]; ring

/-- Every set `M ⊆ ℝ × Eucl n` is contained in its bidual `gpsDual (gpsDual M)`. -/
theorem subset_gpsDual_gpsDual (M : Set (ℝ × Eucl n)) : M ⊆ gpsDual (gpsDual M) :=
  fun q hq p hp ↦ by rw [norm_sub_sq_sub_sq_comm]; exact hp q hq

/-- Inclusion-reversing (antitone) property of `gpsDual`. -/
theorem gpsDual_anti {M N : Set (ℝ × Eucl n)} (h : N ⊆ M) : gpsDual M ⊆ gpsDual N :=
  fun _ hp q hq ↦ hp q (h hq)

/-- Triple dual identity `M^{***} = M^*`. -/
theorem gpsDual_gpsDual_gpsDual (M : Set (ℝ × Eucl n)) :
    gpsDual (gpsDual (gpsDual M)) = gpsDual M :=
  Set.Subset.antisymm (gpsDual_anti (subset_gpsDual_gpsDual M)) (subset_gpsDual_gpsDual _)

/-- A set `M` is in the image of `gpsDual` if and only if `gpsDual (gpsDual M) = M`. -/
theorem isClosed_gpsDual_iff {M : Set (ℝ × Eucl n)} :
    (∃ K : Set (ℝ × Eucl n), M = gpsDual K) ↔ gpsDual (gpsDual M) = M :=
  ⟨fun ⟨K, hK⟩ ↦ by rw [hK, gpsDual_gpsDual_gpsDual], fun h ↦ ⟨gpsDual M, h.symm⟩⟩

theorem gpsDual_empty : gpsDual (∅ : Set (ℝ × Eucl n)) = Set.univ := by ext p; simp

theorem gpsDual_univ : gpsDual (Set.univ : Set (ℝ × Eucl n)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro p hp
  have h := hp (p.1 + 1, p.2) (Set.mem_univ _); simp at h

theorem gpsDual_insert (q : ℝ × Eucl n) (M : Set (ℝ × Eucl n)) :
    gpsDual (insert q M) = {p ∈ gpsDual M | ‖q.2 - p.2‖ ^ 2 - (q.1 - p.1) ^ 2 = 0} := by
  ext p; simp [and_comm]

theorem gpsDual_union (M N : Set (ℝ × Eucl n)) :
    gpsDual (M ∪ N) = gpsDual M ∩ gpsDual N := by
  ext p; simp only [mem_gpsDual_iff, Set.mem_union, Set.mem_inter_iff]; aesop

/-- For a finite family `(t i, s i)`, `gpsDual` coincides with `gpsSqSolSet s t`. -/
theorem gpsDual_range_eq_gpsSqSolSet {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsDual (Set.range fun i : Fin m ↦ (t i, s i)) = gpsSqSolSet s t := by
  ext p; simp only [mem_gpsDual_iff_norm_sq_eq, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, mem_gpsSqSolSet_iff]

/-- The dual of `gpsSqSolSet s t` is `satLocus s t`. -/
theorem gpsDual_gpsSqSolSet_eq_satLocus {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsDual (gpsSqSolSet s t) = satLocus s t := by
  ext q; simp only [mem_gpsDual_iff_norm_sq_eq, mem_satLocus_iff]
  exact forall₂_congr fun p _ ↦ by rw [norm_sub_rev, sub_sq_comm]

/-- The bidual of `Set.range (fun i ↦ (t i, s i))` is `satLocus s t`. -/
theorem gpsDual_gpsDual_range_eq_satLocus {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsDual (gpsDual (Set.range fun i : Fin m ↦ (t i, s i))) = satLocus s t := by
  rw [gpsDual_range_eq_gpsSqSolSet, gpsDual_gpsSqSolSet_eq_satLocus]

/-- The dual of `satLocus s t` recovers `gpsSqSolSet s t`. -/
theorem gpsDual_satLocus_eq_gpsSqSolSet {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsDual (satLocus s t) = gpsSqSolSet s t := by
  rw [← gpsDual_gpsSqSolSet_eq_satLocus, ← gpsDual_range_eq_gpsSqSolSet, gpsDual_gpsDual_gpsDual]

end DualOperator

/-! ## Rank reduction, Procedure, and general duality -/

section RankReductionAndDuality
variable {n : ℕ}

/-- Unified residual function evaluating the quadric compatibility condition for an appended
pair `q = (t', s')` in both the full-rank and different-rank regimes. -/
@[expose] def genTildeH {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) (q : ℝ × Eucl n) : ℝ :=
  if (gpsB s).rank = m then tildeH s t q.2
  else (q.1 - diffRankB0 s t) ^ 2 - ‖q.2 - diffRankV s t‖ ^ 2 - diffRankBeta s t +
    ‖diffRankV s t‖ ^ 2

theorem genTildeH_def {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) (q : ℝ × Eucl n) :
    genTildeH s t q =
      if (gpsB s).rank = m then tildeH s t q.2
      else (q.1 - diffRankB0 s t) ^ 2 - ‖q.2 - diffRankV s t‖ ^ 2 - diffRankBeta s t +
        ‖diffRankV s t‖ ^ 2 := rfl

theorem genTildeH_of_rank_eq {m : ℕ} {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (hB : (gpsB s).rank = m) (q : ℝ × Eucl n) : genTildeH s t q = tildeH s t q.2 := by
  rw [genTildeH_def, ite_eq_left hB]

theorem genTildeH_of_rank_lt {m : ℕ} {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (hB : (gpsB s).rank < m) (q : ℝ × Eucl n) :
    genTildeH s t q =
      (q.1 - diffRankB0 s t) ^ 2 - ‖q.2 - diffRankV s t‖ ^ 2 - diffRankBeta s t +
        ‖diffRankV s t‖ ^ 2 := by
  rw [genTildeH_def, ite_eq_right (ne_of_lt hB)]

private theorem gpsA_comp_eq_submatrix {r k : ℕ} (s : Fin r → Eucl n) (t : Fin r → ℝ)
    (f : Fin k → Fin r) : gpsA (s ∘ f) (t ∘ f) = (gpsA s t).submatrix f id := by
  ext i c; rcases c with ⟨⟩ | (j | ⟨⟩) <;> simp

private theorem ker_gpsA_snoc_eq_of_rank {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ)
    (s' : Eucl n) (t' : ℝ) (hA : (gpsA s t).rank = m)
    (hrank : (gpsA (Fin.snoc s s') (Fin.snoc t t')).rank = m) :
    LinearMap.ker (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin =
      LinearMap.ker (gpsA s t).mulVecLin := by
  have hle : LinearMap.ker (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin ≤
      LinearMap.ker (gpsA s t).mulVecLin := fun z hz ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢; ext i
    rw [← gpsA_snoc_mulVec_castSucc s t s' t' z i, hz, Pi.zero_apply, Pi.zero_apply]
  have hsum' := LinearMap.finrank_range_add_finrank_ker
    (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin
  have hsum := LinearMap.finrank_range_add_finrank_ker (gpsA s t).mulVecLin
  change (gpsA (Fin.snoc s s') (Fin.snoc t t')).rank + _ = _ at hsum'
  change (gpsA s t).rank + _ = _ at hsum
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank] at hsum'; rw [hA] at hsum; omega)

/-- When appending a row `(t', s')` preserves the rank `m` of `gpsA s t`, it also preserves the
kernel and rank of `gpsB s`. -/
theorem rank_gpsB_snoc_eq_of_rank_gpsA_snoc {m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) {s' : Eucl n} {t' : ℝ}
    (hrank : (gpsA (Fin.snoc s s') (Fin.snoc t t')).rank = m) :
    (gpsB (Fin.snoc s s')).rank = (gpsB s).rank := by
  have hkerA := ker_gpsA_snoc_eq_of_rank s t s' t' hA hrank
  have hkerB : LinearMap.ker (gpsB (Fin.snoc s s')).mulVecLin =
      LinearMap.ker (gpsB s).mulVecLin := by
    ext z; obtain ⟨v, lam, rfl⟩ := vecPair_surjective z
    simpa [LinearMap.mem_ker, gpsA_mulVec_vecTriple_zero] using
      show (vecTriple 0 v lam ∈ LinearMap.ker (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin) ↔
        (vecTriple 0 v lam ∈ LinearMap.ker (gpsA s t).mulVecLin) by rw [hkerA]
  have hsum' := LinearMap.finrank_range_add_finrank_ker (gpsB (Fin.snoc s s')).mulVecLin
  have hsum := LinearMap.finrank_range_add_finrank_ker (gpsB s).mulVecLin
  change (gpsB (Fin.snoc s s')).rank + Module.finrank ℝ _ = _ at hsum'
  change (gpsB s).rank + Module.finrank ℝ _ = _ at hsum; rw [hkerB] at hsum'; omega

/-- Unified enlargement lemma combining the full-rank and different-rank cases: if appending
`q = (t', s')` preserves the rank `m` of `gpsA s t`, then the enlarged solution set is
`gpsSqSolSet s t` if `genTildeH s t q = 0` and `∅` otherwise. -/
theorem gpsSqSolSet_snoc_eq_ite_genTildeH {m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) {q : ℝ × Eucl n}
    (hrank : (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank = m) :
    gpsSqSolSet (Fin.snoc s q.2) (Fin.snoc t q.1) =
      if genTildeH s t q = 0 then gpsSqSolSet s t else ∅ := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have h1 : (gpsB (Fin.snoc s q.2)).rank = 1 :=
        (rank_gpsB_eq_iff_affineIndependent (Fin.snoc s q.2)).mpr
          (affineIndependent_of_subsingleton ℝ _)
      have hle := rank_gpsB_le_rank_gpsA (Fin.snoc s q.2) (Fin.snoc t q.1); omega
    · exact hpos
  rcases lt_or_eq_of_le ((rank_gpsB_le_rank_gpsA s t).trans hA.le) with hBlt | hBeq
  · have hB' : (gpsB (Fin.snoc s q.2)).rank = m - 1 :=
      (rank_gpsB_snoc_eq_of_rank_gpsA_snoc hA hrank).trans
        (rank_gpsB_eq_sub_one_of_rank_gpsA_eq hA hBlt)
    rw [gpsSqSolSet_snoc_of_rank_gpsB_snoc_eq hA hBlt hB', genTildeH_of_rank_lt t hBlt]
    have heq : ((q.1 - diffRankB0 s t) ^ 2 =
        ‖q.2 - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2) ↔
        (q.1 - diffRankB0 s t) ^ 2 - ‖q.2 - diffRankV s t‖ ^ 2 - diffRankBeta s t +
          ‖diffRankV s t‖ ^ 2 = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp [heq]
  · have hs : AffineIndependent ℝ s := (rank_gpsB_eq_iff_affineIndependent s).mp hBeq
    obtain ⟨hs', ht'⟩ := mem_satAffSubspace_and_eq_of_rank_gpsA_snoc hm hs hrank
    rw [gpsSqSolSet_snoc_eq_ite hm hs hs' ht', genTildeH_of_rank_eq t hBeq]

/-- Every subset `M ⊆ ℝ × Eucl n` admits a finite subtuple `(t, s)` of length `m ≤ n + 2`
having full row rank `m` and maximal among all finite tuples drawn from `M`. -/
theorem exists_maxRank_subtuple (M : Set (ℝ × Eucl n)) :
    ∃ m ≤ n + 2, ∃ (s : Fin m → Eucl n) (t : Fin m → ℝ),
      (∀ i : Fin m, (t i, s i) ∈ M) ∧ (gpsA s t).rank = m ∧
        (∀ q ∈ M, (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank = m) ∧
        (M.Nonempty → 1 ≤ m) := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (s : Fin k → Eucl n) (t : Fin k → ℝ), (∀ i : Fin k, (t i, s i) ∈ M) ∧ (gpsA s t).rank = k
  let S : Finset ℕ := (Finset.range (n + 3)).filter P
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by
      simpa using le_antisymm (Matrix.rank_le_card_height (gpsA (Fin.elim0 : Fin 0 → Eucl n)
        Fin.elim0)) (Nat.zero_le _)⟩⟩⟩
  let m := S.max' hS_ne
  obtain ⟨hm_lt, s, t, hM, hA⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  refine ⟨m, by rw [Finset.mem_range] at hm_lt; omega, s, t, hM, hA, fun q hq ↦ ?_,
    fun ⟨q₀, hq₀⟩ ↦ ?_⟩
  · have hle_snoc : m ≤ (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank := by
      calc m = (gpsA s t).rank := hA.symm
        _ = ((gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).submatrix Fin.castSucc id).rank := by
            rw [gpsA_eq_submatrix_gpsA_snoc]
        _ ≤ _ := Matrix.rank_submatrix_le _ _ _
    have hsnoc_le : (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank ≤ m + 1 := by
      simpa using Matrix.rank_le_card_height (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1))
    by_contra hne
    have htop : (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank = m + 1 := by omega
    have hm1_le : m + 1 ≤ n + 2 := card_le_add_two_of_rank_gpsA_eq htop
    exact absurd (Finset.le_max' S (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨Fin.snoc s q.2, Fin.snoc t q.1, fun i ↦ by
        induction i using Fin.lastCases with | last => simpa using hq | cast j => simpa using hM j,
        htop⟩⟩)) (by omega)
  · exact Finset.le_max' S 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨fun _ ↦ q₀.2, fun _ ↦ q₀.1, fun _ ↦ hq₀,
        rank_gpsA_eq_of_affineIndependent _ (affineIndependent_of_subsingleton ℝ _)⟩⟩)

/-- If `genTildeH s t q = 0` for every remaining element `q ∈ M` outside a maximal-rank
subtuple `(t, s)`, then `gpsDual M = gpsSqSolSet s t`. -/
theorem gpsDual_eq_gpsSqSolSet_of_maxRank {M : Set (ℝ × Eucl n)} {m : ℕ}
    {s : Fin m → Eucl n} {t : Fin m → ℝ} (hM : ∀ i : Fin m, (t i, s i) ∈ M)
    (hA : (gpsA s t).rank = m)
    (hmax : ∀ q ∈ M, (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank = m)
    (hzero : ∀ q ∈ M \ Set.range (fun i : Fin m ↦ (t i, s i)), genTildeH s t q = 0) :
    gpsDual M = gpsSqSolSet s t := by
  have hsub : gpsDual M ⊆ gpsSqSolSet s t := by
    rw [← gpsDual_range_eq_gpsSqSolSet s t]; exact gpsDual_anti (Set.range_subset_iff.mpr hM)
  refine Set.Subset.antisymm hsub fun p hp q hq ↦ ?_
  by_cases hq_ran : q ∈ Set.range (fun i : Fin m ↦ (t i, s i))
  · obtain ⟨i, rfl⟩ := hq_ran; exact sub_eq_zero.mpr ((mem_gpsSqSolSet_iff.mp hp) i)
  · have hsnoc : gpsSqSolSet (Fin.snoc s q.2) (Fin.snoc t q.1) = gpsSqSolSet s t := by
      rw [gpsSqSolSet_snoc_eq_ite_genTildeH hA (hmax q hq), ite_eq_left (hzero q ⟨hq, hq_ran⟩)]
    have hp_snoc : p ∈ gpsSqSolSet (Fin.snoc s q.2) (Fin.snoc t q.1) := hsnoc.symm ▸ hp
    rw [gpsSqSolSet_snoc] at hp_snoc; exact sub_eq_zero.mpr hp_snoc.2

/-- If `genTildeH s t q ≠ 0` for some remaining element `q ∈ M` outside a maximal-rank
subtuple `(t, s)`, then `gpsDual M = ∅`. -/
theorem gpsDual_eq_empty_of_maxRank {M : Set (ℝ × Eucl n)} {m : ℕ}
    {s : Fin m → Eucl n} {t : Fin m → ℝ} (hM : ∀ i : Fin m, (t i, s i) ∈ M)
    (hA : (gpsA s t).rank = m)
    (hmax : ∀ q ∈ M, (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank = m)
    {q : ℝ × Eucl n} (hq : q ∈ M \ Set.range (fun i : Fin m ↦ (t i, s i)))
    (hne : genTildeH s t q ≠ 0) :
    gpsDual M = ∅ := by
  have hsub : gpsDual M ⊆ gpsSqSolSet s t := by
    rw [← gpsDual_range_eq_gpsSqSolSet s t]; exact gpsDual_anti (Set.range_subset_iff.mpr hM)
  rw [Set.eq_empty_iff_forall_notMem]; intro p hp
  have hsnoc : gpsSqSolSet (Fin.snoc s q.2) (Fin.snoc t q.1) = ∅ := by
    rw [gpsSqSolSet_snoc_eq_ite_genTildeH hA (hmax q hq.1), ite_eq_right hne]
  have hp_snoc : p ∈ gpsSqSolSet (Fin.snoc s q.2) (Fin.snoc t q.1) := by
    rw [gpsSqSolSet_snoc]; exact ⟨hsub hp, sub_eq_zero.mp (hp q hq.1)⟩
  rw [hsnoc] at hp_snoc; exact hp_snoc

/-- Dichotomy characterization of `gpsDual M` from any maximal-rank subtuple `(t, s)`:
`gpsDual M` equals `gpsSqSolSet s t` if `genTildeH s t q = 0` on all remaining points `q ∈ M`,
and `∅` otherwise. -/
theorem gpsDual_eq_ite_of_maxRank {M : Set (ℝ × Eucl n)} {m : ℕ} {s : Fin m → Eucl n}
    {t : Fin m → ℝ} (hM : ∀ i : Fin m, (t i, s i) ∈ M) (hA : (gpsA s t).rank = m)
    (hmax : ∀ q ∈ M, (gpsA (Fin.snoc s q.2) (Fin.snoc t q.1)).rank = m)
    [Decidable (∀ q ∈ M \ Set.range (fun i : Fin m ↦ (t i, s i)), genTildeH s t q = 0)] :
    gpsDual M =
      if (∀ q ∈ M \ Set.range (fun i : Fin m ↦ (t i, s i)), genTildeH s t q = 0)
        then gpsSqSolSet s t else ∅ := by
  split_ifs with hzero
  · exact gpsDual_eq_gpsSqSolSet_of_maxRank hM hA hmax hzero
  · push Not at hzero; obtain ⟨q, hq, hne⟩ := hzero
    exact gpsDual_eq_empty_of_maxRank hM hA hmax hq hne

/-! ### Row-reordering procedure for arbitrary finite satellite tuples -/

/-- Any matrix `A : Matrix (Fin r) κ ℝ` of rank `m` admits a row permutation placing `m`
linearly independent rows in the first `m` positions. -/
theorem exists_perm_rank_submatrix_eq {r : ℕ} {κ : Type*} [Fintype κ]
    (A : Matrix (Fin r) κ ℝ) :
    ∃ σ : Equiv.Perm (Fin r),
      (A.submatrix (fun i : Fin A.rank ↦
          σ (Fin.castLE (by simpa using Matrix.rank_le_card_height A) i)) id).rank = A.rank := by
  classical
  let m := A.rank; have hm_le : m ≤ r := by simpa using Matrix.rank_le_card_height A
  obtain ⟨rowEmb, colEmb, hdet⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := A) (p := m)).mp le_rfl
  let S : Finset (Fin r) := Finset.univ.image rowEmb
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ rowEmb.injective, Finset.card_fin]
  let eIn : Fin m ≃ {x : Fin r // x ∈ S} :=
    { toFun := fun i ↦ ⟨rowEmb i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun i ↦ rowEmb.injective (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))).2
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  have hSc_card : Fintype.card {x : Fin r // x ∉ S} = r - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card]
  let eSum : Fin m ⊕ Fin (r - m) ≃ Fin r :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hm_le)).toEquiv
  let σ : Equiv.Perm (Fin r) := eSum.symm.trans
    ((Equiv.sumCongr eIn (Fintype.equivFinOfCardEq hSc_card).symm).trans (Equiv.sumCompl (· ∈ S)))
  have hσ : ∀ i : Fin m, σ (Fin.castLE hm_le i) = rowEmb i := fun i ↦ by
    have hcast : eSum.symm (Fin.castLE hm_le i) = Sum.inl i := by
      rw [Equiv.symm_apply_eq]; ext; simp [eSum]
    simp [σ, hcast, eIn]
  have hle_m : (A.submatrix (fun i : Fin m ↦ σ (Fin.castLE hm_le i)) id).rank ≤ m := by
    simpa using Matrix.rank_le_card_height
      (A.submatrix (fun i : Fin m ↦ σ (Fin.castLE hm_le i)) id)
  refine ⟨σ, le_antisymm hle_m ?_⟩
  have hsub : (A.submatrix (fun i : Fin m ↦ σ (Fin.castLE hm_le i)) id).submatrix id colEmb =
      A.submatrix rowEmb colEmb := by ext i j; simp [hσ i]
  have hdet' : ((A.submatrix (fun i : Fin m ↦ σ (Fin.castLE hm_le i)) id).submatrix id
      colEmb).det ≠ 0 := by rwa [hsub]
  have hle := Matrix.rank_submatrix_le
    (A.submatrix (fun i : Fin m ↦ σ (Fin.castLE hm_le i)) id) id colEmb
  rwa [Matrix.rank_of_det_ne_zero hdet', Fintype.card_fin] at hle

/-- Base squared solution set computed in Steps (2)-(3) of the rank-reduction procedure from an
independent prefix `(t', s')` of length `m`. -/
@[expose] def procBaseSqSolSet {m : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (ℝ × Eucl n) :=
  if m = 0 then Set.univ
  else if (gpsB s).rank = m then
    {p : ℝ × Eucl n | ∃ y ∈ (satDirSubspace s)ᗮ,
      p.2 = gpsV s t + p.1 • gpsU s t + y ∧
        ‖y‖ ^ 2 + (‖gpsU s t‖ ^ 2 - 1) * p.1 ^ 2 +
          2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * p.1 +
          ‖gpsV s t‖ ^ 2 - gpsBeta s t = 0}
  else
    {p : ℝ × Eucl n | p.1 = diffRankB0 s t ∧ ∃ y ∈ (satDirSubspace s)ᗮ,
      p.2 = diffRankV s t + y ∧ ‖y‖ ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2}

/-- Correctness of `procBaseSqSolSet` whenever `(gpsA s t).rank = m`. -/
theorem procBaseSqSolSet_eq_gpsSqSolSet {m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) : procBaseSqSolSet s t = gpsSqSolSet s t := by
  rw [procBaseSqSolSet]; by_cases hm0 : m = 0
  · subst hm0; simp [gpsSqSolSet_def]
  · rw [ite_eq_right hm0]
    rcases lt_or_eq_of_le ((rank_gpsB_le_rank_gpsA s t).trans hA.le) with hBlt | hBeq
    · rw [ite_eq_right (ne_of_lt hBlt), ← gpsSqSolSet_eq_of_diffRank hA hBlt]
    · rw [ite_eq_left hBeq, ← gpsSqSolSet_eq_orth (Nat.pos_of_ne_zero hm0)
        ((rank_gpsB_eq_iff_affineIndependent s).mp hBeq)]

/-- Output set of the general squared-GPS procedure for arbitrary `s : Fin r → Eucl n`,
`t : Fin r → ℝ` using a row permutation `σ` whose first `m = (gpsA s t).rank` rows have rank
`m`. -/
@[expose] def procSqSolSet {r : ℕ} (s : Fin r → Eucl n) (t : Fin r → ℝ)
    (σ : Equiv.Perm (Fin r)) : Set (ℝ × Eucl n) :=
  let m := (gpsA s t).rank
  let s' : Fin m → Eucl n :=
    fun i ↦ s (σ (Fin.castLE (by simpa using Matrix.rank_le_card_height (gpsA s t)) i))
  let t' : Fin m → ℝ :=
    fun i ↦ t (σ (Fin.castLE (by simpa using Matrix.rank_le_card_height (gpsA s t)) i))
  if ∀ (i : Fin r) (hi : m ≤ i.1), genTildeH s' t' (t (σ i), s (σ i)) = 0 then
    procBaseSqSolSet s' t'
  else ∅

/-- `genTildeH` vanishes at every generating satellite-pseudorange pair `(t i, s i)` whenever
`(gpsA s t).rank = m`. -/
theorem genTildeH_sat_eq_zero {m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (i : Fin m) : genTildeH s t (t i, s i) = 0 := by
  rcases lt_or_eq_of_le ((rank_gpsB_le_rank_gpsA s t).trans hA.le) with hBlt | hBeq
  · rw [genTildeH_of_rank_lt t hBlt]
    have hi := (mem_diffRankSatLocusQuad_iff.mp (sat_mem_diffRankSatLocusQuad hA hBlt i)).2
    dsimp only at hi; linarith
  · rw [genTildeH_of_rank_eq t hBeq]
    exact (mem_satLocusQuad_iff.mp (sat_mem_satLocusQuad (Fin.pos i)
      ((rank_gpsB_eq_iff_affineIndependent s).mp hBeq) i)).2.2

/-- Correctness of the general squared-GPS procedure: for any row permutation `σ` making the
first `m = (gpsA s t).rank` rows linearly independent, `procSqSolSet s t σ = gpsSqSolSet s t`. -/
theorem procSqSolSet_eq_gpsSqSolSet {r : ℕ} {s : Fin r → Eucl n} {t : Fin r → ℝ}
    {σ : Equiv.Perm (Fin r)}
    (hσ : ((gpsA s t).submatrix (fun i : Fin (gpsA s t).rank ↦
      σ (Fin.castLE (by simpa using Matrix.rank_le_card_height (gpsA s t)) i)) id).rank =
      (gpsA s t).rank) :
    procSqSolSet s t σ = gpsSqSolSet s t := by
  let m := (gpsA s t).rank
  have hm_le : m ≤ r := by simpa using Matrix.rank_le_card_height (gpsA s t)
  let f : Fin m → Fin r := fun i ↦ σ (Fin.castLE hm_le i)
  let s' : Fin m → Eucl n := s ∘ f; let t' : Fin m → ℝ := t ∘ f
  have hA' : (gpsA s' t').rank = m := by rw [gpsA_comp_eq_submatrix]; exact hσ
  let M : Set (ℝ × Eucl n) := Set.range fun i : Fin r ↦ (t i, s i)
  have hM : ∀ i : Fin m, (t' i, s' i) ∈ M := fun i ↦ ⟨_, rfl⟩
  have hmax : ∀ q ∈ M, (gpsA (Fin.snoc s' q.2) (Fin.snoc t' q.1)).rank = m := by
    rintro q ⟨j, rfl⟩
    have hle : m ≤ (gpsA (Fin.snoc s' (s j)) (Fin.snoc t' (t j))).rank := by
      calc m = (gpsA s' t').rank := hA'.symm
        _ = ((gpsA (Fin.snoc s' (s j)) (Fin.snoc t' (t j))).submatrix Fin.castSucc id).rank := by
            rw [gpsA_eq_submatrix_gpsA_snoc]
        _ ≤ _ := Matrix.rank_submatrix_le _ _ _
    have hsub : gpsA (Fin.snoc s' (s j)) (Fin.snoc t' (t j)) =
        (gpsA s t).submatrix (Fin.snoc f j) id := by
      ext i c; induction i using Fin.lastCases with
      | last => rcases c with ⟨⟩ | (c' | ⟨⟩) <;> simp [Fin.snoc_last]
      | cast k => rcases c with ⟨⟩ | (c' | ⟨⟩) <;> simp [s', t', f, Fin.snoc_castSucc]
    exact le_antisymm (hsub ▸ Matrix.rank_submatrix_le (gpsA s t) (Fin.snoc f j) id) hle
  change (if ∀ (i : Fin r) (hi : m ≤ i.1), genTildeH s' t' (t (σ i), s (σ i)) = 0 then
    procBaseSqSolSet s' t' else ∅) = gpsSqSolSet s t
  rw [← gpsDual_range_eq_gpsSqSolSet s t, procBaseSqSolSet_eq_gpsSqSolSet hA']
  split_ifs with hzero
  · refine (gpsDual_eq_gpsSqSolSet_of_maxRank hM hA' hmax ?_).symm
    rintro q ⟨⟨j, rfl⟩, hnot⟩; let i := σ.symm j; have hi_eq : σ i = j := σ.apply_symm_apply j
    have hge : m ≤ i.1 := by by_contra hlt; exact hnot ⟨⟨i.1, by omega⟩, by simp [s', t', f, hi_eq]⟩
    simpa [hi_eq] using hzero i hge
  · push Not at hzero; obtain ⟨i, hi, hne⟩ := hzero
    by_cases hmem : (t (σ i), s (σ i)) ∈ Set.range (fun k : Fin m ↦ (t' k, s' k))
    · obtain ⟨k, hk⟩ := hmem; exact absurd (hk ▸ genTildeH_sat_eq_zero hA' k) hne
    · exact (gpsDual_eq_empty_of_maxRank hM hA' hmax ⟨⟨σ i, rfl⟩, hmem⟩ hne).symm

private theorem ncard_range_le_card {α β : Type*} [Fintype α] (f : α → β) :
    (Set.range f).ncard ≤ Fintype.card α := by
  rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

/-- If `gpsDual M` is nonempty, then it coincides with `gpsDual M'` for a finite subset
`M' ⊆ M` of cardinality at most `n + 2`. -/
theorem exists_finite_subset_gpsDual_eq_of_nonempty {M : Set (ℝ × Eucl n)}
    (hM : (gpsDual M).Nonempty) :
    ∃ M' ⊆ M, M'.Finite ∧ M'.ncard ≤ n + 2 ∧ gpsDual M = gpsDual M' := by
  obtain ⟨m, hm_le, s, t, hsub, hA, hmax, _⟩ := exists_maxRank_subtuple M
  refine ⟨Set.range fun i : Fin m ↦ (t i, s i), Set.range_subset_iff.mpr hsub,
    Set.finite_range _, (ncard_range_le_card _).trans (by simpa using hm_le), ?_⟩
  rw [gpsDual_range_eq_gpsSqSolSet]
  refine gpsDual_eq_gpsSqSolSet_of_maxRank hsub hA hmax fun q hq ↦ by_contra fun hne ↦ ?_
  rw [gpsDual_eq_empty_of_maxRank hsub hA hmax hq hne] at hM; exact Set.not_nonempty_empty hM

/-- If `gpsDual M = ∅`, then `M` already has a finite subset `M' ⊆ M` of cardinality at most
`n + 3` with `gpsDual M' = ∅`. -/
theorem exists_finite_subset_gpsDual_eq_of_empty {M : Set (ℝ × Eucl n)} (hM : gpsDual M = ∅) :
    ∃ M' ⊆ M, M'.Finite ∧ M'.ncard ≤ n + 3 ∧ gpsDual M' = ∅ := by
  classical
  obtain ⟨m, hm_le, s, t, hsub, hA, hmax, _⟩ := exists_maxRank_subtuple M
  by_cases hzero : ∀ q ∈ M \ Set.range (fun i : Fin m ↦ (t i, s i)), genTildeH s t q = 0
  · refine ⟨Set.range fun i : Fin m ↦ (t i, s i), Set.range_subset_iff.mpr hsub,
      Set.finite_range _, (ncard_range_le_card _).trans (by simpa using by omega), ?_⟩
    rw [gpsDual_range_eq_gpsSqSolSet, ← gpsDual_eq_gpsSqSolSet_of_maxRank hsub hA hmax hzero, hM]
  · push Not at hzero; obtain ⟨q, ⟨hqM, _⟩, hne⟩ := hzero
    let M' : Set (ℝ × Eucl n) := insert q (Set.range fun i : Fin m ↦ (t i, s i))
    have h1 : (Set.range fun i : Fin m ↦ (t i, s i)).ncard ≤ n + 2 :=
      (ncard_range_le_card _).trans (by simpa using hm_le)
    refine ⟨M', Set.insert_subset hqM (Set.range_subset_iff.mpr hsub),
      (Set.finite_range _).insert q,
      (Set.ncard_insert_le q (Set.range fun i : Fin m ↦ (t i, s i))).trans (by omega), ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]; intro p hp
    have hsnoc : gpsSqSolSet (Fin.snoc s q.2) (Fin.snoc t q.1) = ∅ := by
      rw [gpsSqSolSet_snoc_eq_ite_genTildeH hA (hmax q hqM), ite_eq_right hne]
    have hp_sq : p ∈ gpsSqSolSet (Fin.snoc s q.2) (Fin.snoc t q.1) := by
      rw [gpsSqSolSet_snoc, ← gpsDual_range_eq_gpsSqSolSet s t]
      exact ⟨gpsDual_anti (Set.subset_insert q _) hp, sub_eq_zero.mp (hp q (Set.mem_insert q _))⟩
    rw [hsnoc] at hp_sq; exact hp_sq

/-- Three distinct pseudorange values at the same position give an empty dual locus in every
dimension `n`, showing that the cardinality bound `n + 3` can be achieved when `n = 0` or
exceeded only up to `3`. -/
theorem gpsDual_three_same_pos_eq_empty (s₀ : Eucl n) {t₀ t₁ t₂ : ℝ} (h01 : t₀ ≠ t₁)
    (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) :
    gpsDual ({(t₀, s₀), (t₁, s₀), (t₂, s₀)} : Set (ℝ × Eucl n)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨b, x⟩ hp
  have e0 : ‖s₀ - x‖ ^ 2 = (t₀ - b) ^ 2 := sub_eq_zero.mp (hp (t₀, s₀) (by simp))
  have e1 : ‖s₀ - x‖ ^ 2 = (t₁ - b) ^ 2 := sub_eq_zero.mp (hp (t₁, s₀) (by simp))
  have e2 : ‖s₀ - x‖ ^ 2 = (t₂ - b) ^ 2 := sub_eq_zero.mp (hp (t₂, s₀) (by simp))
  have hb1 := (mul_eq_zero.mp (by linarith : (t₀ - t₁) * (t₀ + t₁ - 2 * b) = 0)).resolve_left
    (sub_ne_zero.mpr h01)
  have hb2 := (mul_eq_zero.mp (by linarith : (t₀ - t₂) * (t₀ + t₂ - 2 * b) = 0)).resolve_left
    (sub_ne_zero.mpr h02)
  exact h12 (by linarith)

/-- Every closed subset `M` (satisfying `gpsDual (gpsDual M) = M`) equals `gpsDual M'` for a
finite set `M'` of cardinality at most `n + 2`. -/
theorem exists_finite_gpsDual_eq_of_isClosed {M : Set (ℝ × Eucl n)}
    (hM : gpsDual (gpsDual M) = M) :
    ∃ M' : Set (ℝ × Eucl n), M'.Finite ∧ M'.ncard ≤ n + 2 ∧ M = gpsDual M' := by
  by_cases hne : M.Nonempty
  · obtain ⟨M', _, hfin, hcard, heq⟩ :=
      exists_finite_subset_gpsDual_eq_of_nonempty (by rwa [hM] : (gpsDual (gpsDual M)).Nonempty)
    exact ⟨M', hfin, hcard, by rw [← hM, heq]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨{(0, (0 : Eucl 0)), (1, (0 : Eucl 0))}, (Set.finite_singleton _).insert _,
        (Set.ncard_insert_le _ _).trans (by simp), ?_⟩
      symm; rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨b, x⟩ hp
      have hx0 : x = 0 := Subsingleton.elim x 0
      have e0 := hp (0, (0 : Eucl 0)) (by simp); have e1 := hp (1, (0 : Eucl 0)) (by simp)
      simp only [hx0, sub_self, norm_zero, zero_pow two_ne_zero, zero_sub] at e0 e1
      have hb0 : b = 0 := by nlinarith
      rw [hb0] at e1; norm_num at e1
    · refine ⟨{(0, (0 : Eucl n)), (1, (0 : Eucl n)), (2, (0 : Eucl n))},
        ((Set.finite_singleton _).insert _).insert _, ?_,
        (gpsDual_three_same_pos_eq_empty (0 : Eucl n) (by norm_num) (by norm_num)
          (by norm_num)).symm⟩
      have h1 := Set.ncard_insert_le (0, (0 : Eucl n))
        ({(1, (0 : Eucl n)), (2, (0 : Eucl n))} : Set (ℝ × Eucl n))
      have h2 := Set.ncard_insert_le (1, (0 : Eucl n)) ({(2, (0 : Eucl n))} : Set (ℝ × Eucl n))
      rw [Set.ncard_singleton] at h2; exact (h1.trans (Nat.succ_le_succ h2)).trans (by omega)

private theorem gpsUnitAxis_mem_orth_orth' {m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) : gpsUnitAxis s t ∈ ((satDirSubspace s)ᗮ)ᗮ := by
  rw [Submodule.orthogonal_orthogonal, gpsUnitAxis_def]
  exact (satDirSubspace s).smul_mem _ (gpsU_mem_satDirSubspace hm hs)

private theorem norm_solOpeningDir' {m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (he : gpsEcc s t = 1) : ‖solOpeningDir s t‖ = 1 := by
  rw [solOpeningDir_def]; split_ifs <;> simp [← gpsEcc_def, he]

private theorem solOpeningDir_mem_orth_orth' {m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) : solOpeningDir s t ∈ ((satDirSubspace s)ᗮ)ᗮ := by
  rw [Submodule.orthogonal_orthogonal, solOpeningDir_def]; split_ifs
  · exact (satDirSubspace s).neg_mem (gpsU_mem_satDirSubspace hm hs)
  · exact gpsU_mem_satDirSubspace hm hs

/-- Classification of the spatial projection `Prod.snd '' M` of any closed subset `M`
(satisfying `gpsDual (gpsDual M) = M`), including paraboloids of revolution alongside spheres,
prolate spheroids, two-sheeted hyperboloids, pairs of points, affine subspaces, singletons,
and the empty set. -/
theorem proj_gpsDual_classification {M : Set (ℝ × Eucl n)} (hM : gpsDual (gpsDual M) = M) :
    let S := Prod.snd '' M
    S = ∅ ∨
      (∃ p : Eucl n, S = {p}) ∨
      (∃ p q : Eucl n, p ≠ q ∧ S = {p, q}) ∨
      (∃ A : AffineSubspace ℝ (Eucl n), S = (A : Set (Eucl n))) ∨
      (∃ (A : AffineSubspace ℝ (Eucl n)) (c : Eucl n) (r : ℝ),
        c ∈ A ∧ 0 < Module.finrank ℝ A.direction ∧ 0 < r ∧ S = affineSphere A c r) ∨
      (∃ (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ),
        0 < b ∧ b < a ∧ ‖u₀‖ = 1 ∧ u₀ ∈ Wᗮ ∧ S = prolateSpheroid c u₀ W a b) ∨
      (∃ (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ),
        0 < a ∧ 0 < b ∧ ‖u₀‖ = 1 ∧ u₀ ∈ Wᗮ ∧ S = twoSheetHyperboloid c u₀ W a b) ∨
      (∃ (v₀ u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (p : ℝ),
        0 < p ∧ ‖u₀‖ = 1 ∧ u₀ ∈ Wᗮ ∧ Nontrivial W ∧ S = paraboloidRev v₀ u₀ W p) := by
  intro S
  rcases Set.eq_empty_or_nonempty M with rfl | hM_ne; · exact Or.inl (by simp [S])
  rcases M.subsingleton_or_nontrivial with hss | hM_nt
  · obtain ⟨p, hp⟩ := hM_ne
    exact Or.inr (Or.inl ⟨p.2, by simp [S, Set.Subset.antisymm (fun q hq ↦ hss hq hp)
      (Set.singleton_subset_iff.mpr hp)]⟩)
  · obtain ⟨m, hm_le, s, t, hsub, hA, hmax, hm_pos⟩ := exists_maxRank_subtuple (gpsDual M)
    by_cases hdual_ne : (gpsDual M).Nonempty
    · have hm1 : 1 ≤ m := hm_pos hdual_ne
      have hMeq : M = gpsSqSolSet s t := by
        rw [← hM]; refine gpsDual_eq_gpsSqSolSet_of_maxRank hsub hA hmax fun q hq ↦ ?_
        exact by_contra fun hne ↦
          hM_ne.ne_empty (by rw [← hM]; exact gpsDual_eq_empty_of_maxRank hsub hA hmax hq hne)
      have hX_nt : (gpsSqSolSet s t).Nontrivial := hMeq ▸ hM_nt
      have hSeq : S = solQuadric s t := by ext x; simp [S, hMeq, mem_solQuadric_iff]
      rw [hSeq]; rcases eq_or_lt_of_le hm1 with rfl | hm2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⊤, by simp [solQuadric_of_card_eq_one rfl]⟩)))
      · by_cases hs : AffineIndependent ℝ s
        · by_cases ht : ∀ i j : Fin m, t i = t j
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ,
              (solQuadric_of_rank_gpsA_of_all_eq hA hm2 ht).1⟩)))
          · push Not at ht
            by_cases hnc : 2 < m ∨ ∀ h2 : m = 2,
                |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
                  ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖
            · have hm0 : 0 < m := by omega
              have hpair_ne (hne1 : gpsEcc s t ≠ 1) (hmn : m = n + 1) :
                  ∃ p q : Eucl n, p ≠ q ∧ solQuadric s t = {p, q} := by
                have hvert := solQuadric_eq_vertices_of_card_eq_add_one hm0 hs ht hX_nt hnc hmn
                have hu := gpsU_ne_zero_of_exists_ne hm0 hs ht
                rw [solVertices_eq_pm_majorSemiaxis hne1 hu] at hvert
                have ha := solMajorSemiaxis_pos hm0 hs ht hX_nt hne1
                refine ⟨_, _, fun heq ↦ ?_, hvert⟩
                have h0 : (2 * solMajorSemiaxis s t) • gpsUnitAxis s t = 0 := by
                  have := sub_eq_zero.mpr heq
                  rwa [show gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t -
                    (gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t) =
                    (2 * solMajorSemiaxis s t) • gpsUnitAxis s t by module] at this
                rcases smul_eq_zero.mp h0 with ha0 | hu0
                · linarith
                · have hnorm := norm_gpsUnitAxis hu; rw [hu0, norm_zero] at hnorm; linarith
              rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
              · by_cases hmn : m = n + 1
                · exact Or.inr (Or.inr (Or.inl (hpair_ne hlt.ne hmn)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨gpsCenter s t, gpsUnitAxis s t, (satDirSubspace s)ᗮ, solMajorSemiaxis s t,
                      quadMinorSemiaxis s t, solMajorSemiaxis_pos hm0 hs ht hX_nt hlt.ne,
                      quadMinorSemiaxis_pos hm0 hs ht hX_nt hlt.ne,
                      norm_gpsUnitAxis (gpsU_ne_zero_of_exists_ne hm0 hs ht),
                      gpsUnitAxis_mem_orth_orth' hm0 hs,
                      solQuadric_eq_twoSheetHyperboloid hm0 hs ht hlt⟩))))))
              · have hle := three_le_and_le_of_gpsEcc_eq_one hm0 hs hX_nt he hnc
                have hW_nt : Nontrivial ↥(satDirSubspace s)ᗮ := Module.finrank_pos_iff.mp (by
                  rw [finrank_satDirSubspace_orthogonal hm0 hs]; omega)
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨gpsV s t + gpsLambda1 s t • gpsU s t, solOpeningDir s t, (satDirSubspace s)ᗮ,
                    solSemilatusRectum s t, solSemilatusRectum_pos hm0 hs ht hX_nt hnc,
                    norm_solOpeningDir' he, solOpeningDir_mem_orth_orth' hm0 hs, hW_nt,
                    solQuadric_eq_paraboloidRev hm0 hs hX_nt he hnc⟩))))))
              · by_cases hmn : m = n + 1
                · exact Or.inr (Or.inr (Or.inl (hpair_ne hgt.ne' hmn)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨gpsCenter s t, gpsUnitAxis s t, (satDirSubspace s)ᗮ, solMajorSemiaxis s t,
                      quadMinorSemiaxis s t, quadMinorSemiaxis_pos hm0 hs ht hX_nt hgt.ne',
                      quadMinorSemiaxis_lt_solMajorSemiaxis hm0 hs hX_nt hgt,
                      norm_gpsUnitAxis (gpsU_ne_zero_of_exists_ne hm0 hs ht),
                      gpsUnitAxis_mem_orth_orth' hm0 hs,
                      solQuadric_eq_prolateSpheroid hm0 hs hX_nt hgt⟩)))))
            · push Not at hnc; obtain ⟨-, h2, hcol⟩ := hnc; have hm0 : 0 < m := by omega
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨AffineSubspace.mk' (gpsV s t)
                (Submodule.span ℝ {gpsU s t}), solQuadric_eq_mk'_span_gpsU_of_forall_gpsG0_eq_zero
                hm0 hs ((forall_gpsG0_eq_zero_iff hm0 hs).mpr ⟨h2, hcol⟩)⟩)))
        · obtain ⟨hr, hsol, _, hdim, _, _, _⟩ := solQuadric_of_not_affineIndependent hA hX_nt hs
          have hmn := card_le_add_one_of_rank_gpsA_nontrivial hA hX_nt
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ, diffRankV s t,
              Real.sqrt (diffRankBeta s t - ‖diffRankV s t‖ ^ 2),
              AffineSubspace.self_mem_mk' _ _, by omega, hr, hsol⟩))))
    · rw [Set.not_nonempty_iff_eq_empty] at hdual_ne
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⊤, by
        ext x; simp [S, show M = Set.univ by rw [← hM, hdual_ne, gpsDual_empty]]⟩)))

/-- Three points in `Eucl 3` whose difference vectors have a nonzero `2 × 2` minor on
coordinates `(j₁, j₂)` are affinely independent. -/
theorem affineIndependent_fin3_of_det_ne_zero {s : Fin 3 → Eucl 3} (j₁ j₂ : Fin 3)
    (hdet : (s 1 j₁ - s 0 j₁) * (s 2 j₂ - s 0 j₂) -
      (s 1 j₂ - s 0 j₂) * (s 2 j₁ - s 0 j₁) ≠ 0) : AffineIndependent ℝ s := by
  rw [affineIndependent_iff]; intro S w hwsum hwcomb i hi
  let w' : Fin 3 → ℝ := fun k ↦ if k ∈ S then w k else 0
  have hsum : w' 0 + w' 1 + w' 2 = 0 := by
    have hs1 : ∑ k : Fin 3, w' k = 0 := by simpa [w', Finset.sum_ite_mem] using hwsum
    rw [Fin.sum_univ_three] at hs1; linarith
  have hcomb : w' 0 • s 0 + w' 1 • s 1 + w' 2 • s 2 = 0 := by
    have hc1 : ∑ k : Fin 3, w' k • s k = 0 := by simpa [w', Finset.sum_ite_mem] using hwcomb
    rw [Fin.sum_univ_three] at hc1; simpa [add_assoc] using hc1
  have hcoord (j : Fin 3) : w' 1 * (s 1 j - s 0 j) + w' 2 * (s 2 j - s 0 j) = 0 := by
    have h := congrArg (fun x : Eucl 3 ↦ x j) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
    linear_combination h - s 0 j * hsum
  have hw1 : w' 1 = 0 := (mul_eq_zero.mp (by
    linear_combination (s 2 j₂ - s 0 j₂) * hcoord j₁ - (s 2 j₁ - s 0 j₁) * hcoord j₂ :
      ((s 1 j₁ - s 0 j₁) * (s 2 j₂ - s 0 j₂) -
        (s 1 j₂ - s 0 j₂) * (s 2 j₁ - s 0 j₁)) * w' 1 = 0)).resolve_left hdet
  have hw2 : w' 2 = 0 := (mul_eq_zero.mp (by
    linear_combination -(s 1 j₂ - s 0 j₂) * hcoord j₁ + (s 1 j₁ - s 0 j₁) * hcoord j₂ :
      ((s 1 j₁ - s 0 j₁) * (s 2 j₂ - s 0 j₂) -
        (s 1 j₂ - s 0 j₂) * (s 2 j₁ - s 0 j₁)) * w' 2 = 0)).resolve_left hdet
  have hw0 : w' 0 = 0 := by linarith
  rw [← (by simp [w', hi] : w' i = w i)]; fin_cases i <;> assumption

section ParabolicCounterexample

/-- Satellite positions for the parabolic projection witness: `(0,0,0)`, `(5,0,0)`, `(0,5,0)`. -/
@[expose] def exParaS : Fin 3 → Eucl 3 :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![5, 0, 0], WithLp.toLp 2 ![0, 5, 0]]
/-- Pseudoranges for the parabolic projection witness: `(0, 3, 4)`. -/
@[expose] def exParaT : Fin 3 → ℝ := ![0, 3, 4]
@[simp] theorem exParaS_zero : exParaS 0 = WithLp.toLp 2 ![0, 0, 0] := rfl
@[simp] theorem exParaS_one : exParaS 1 = WithLp.toLp 2 ![5, 0, 0] := rfl
@[simp] theorem exParaS_two : exParaS 2 = WithLp.toLp 2 ![0, 5, 0] := rfl
@[simp] theorem exParaT_zero : exParaT 0 = 0 := rfl
@[simp] theorem exParaT_one : exParaT 1 = 3 := rfl
@[simp] theorem exParaT_two : exParaT 2 = 4 := rfl

theorem affineIndependent_exParaS : AffineIndependent ℝ exParaS :=
  affineIndependent_fin3_of_det_ne_zero 0 1 (by simp)

theorem mem_satDirSubspace_exParaS_iff {x : Eucl 3} : x ∈ satDirSubspace exParaS ↔ x 2 = 0 := by
  rw [satDirSubspace_eq_span_sub exParaS (by decide : 0 < 3)]; refine ⟨fun hx ↦ ?_, fun hx2 ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨i, rfl⟩ := hy; fin_cases i <;> simp
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul _ _ _ h1 => simp [h1]
  · rw [show x = (x 0 / 5) • (exParaS 1 - exParaS 0) + (x 1 / 5) • (exParaS 2 - exParaS 0) by
      ext j; fin_cases j <;> simp [hx2]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

theorem mem_satAffSubspace_exParaS_iff {x : Eucl 3} : x ∈ satAffSubspace exParaS ↔ x 2 = 0 := by
  rw [mem_satAffSubspace_iff_sub_mem (0 : Fin 3), mem_satDirSubspace_exParaS_iff]; simp

private theorem exPara_gpsB :
    (gpsB exParaS).mulVec (vecPair (WithLp.toLp 2 ![8 / 5, 9 / 10, 0]) 0) =
      fun i ↦ ‖exParaS i‖ ^ 2 - exParaT i ^ 2 := by
  ext i; rw [gpsB_mulVec_vecPair, sub_zero]
  fin_cases i <;> simp [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

private theorem exPara_gpsA :
    (gpsA exParaS exParaT).mulVec (vecTriple 1 (WithLp.toLp 2 ![3 / 5, 4 / 5, 0]) (2 * 0)) = 0 := by
  ext i; rw [gpsA_mulVec_vecTriple, mul_one, mul_zero, sub_zero]
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]

theorem gpsV_exPara : gpsV exParaS exParaT = WithLp.toLp 2 ![8 / 5, 9 / 10, 0] :=
  (gpsV_eq_of_spec (by decide : 0 < 3) affineIndependent_exParaS exPara_gpsB
    (mem_satAffSubspace_exParaS_iff.mpr rfl)).symm
theorem gpsBeta_exPara : gpsBeta exParaS exParaT = 0 :=
  (gpsBeta_eq_of_spec (by decide : 0 < 3) affineIndependent_exParaS exPara_gpsB
    (mem_satAffSubspace_exParaS_iff.mpr rfl)).symm
theorem gpsU_exPara : gpsU exParaS exParaT = WithLp.toLp 2 ![3 / 5, 4 / 5, 0] :=
  (gpsU_eq_of_spec (by decide : 0 < 3) affineIndependent_exParaS exPara_gpsA
    (mem_satDirSubspace_exParaS_iff.mpr rfl)).symm
theorem gpsAlpha_exPara : gpsAlpha exParaS exParaT = 0 :=
  (gpsAlpha_eq_of_spec (by decide : 0 < 3) affineIndependent_exParaS exPara_gpsA
    (mem_satDirSubspace_exParaS_iff.mpr rfl)).symm
theorem gpsEcc_exPara : gpsEcc exParaS exParaT = 1 := by
  rw [gpsEcc_def, gpsU_exPara, PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three]; norm_num

theorem gpsSqSolSet_exPara_nontrivial : (gpsSqSolSet exParaS exParaT).Nontrivial := by
  let p₁ : ℝ × Eucl 3 := (-(337 / 336),
    WithLp.toLp 2 ![8 / 5 - (3 / 5) * (337 / 336), 9 / 10 - (4 / 5) * (337 / 336), 0])
  let p₂ : ℝ × Eucl 3 := (-(737 / 336),
    WithLp.toLp 2 ![8 / 5 - (3 / 5) * (737 / 336), 9 / 10 - (4 / 5) * (737 / 336), 2])
  refine ⟨p₁, ?_, p₂, ?_, fun h ↦ by have := congrArg Prod.fst h; dsimp [p₁, p₂] at this; linarith⟩
  · rw [mem_gpsSqSolSet_iff]; intro i
    fin_cases i <;> simp [p₁, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] <;> norm_num
  · rw [mem_gpsSqSolSet_iff]; intro i
    fin_cases i <;> simp [p₂, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] <;> norm_num

/-- The closed set `gpsSqSolSet exParaS exParaT` has spatial projection equal to a parabola
(`paraboloidRev` in a 2D plane inside `Eucl 3`). -/
theorem exPara_proj_eq_paraboloidRev :
    Prod.snd '' gpsSqSolSet exParaS exParaT =
      paraboloidRev (gpsV exParaS exParaT + gpsLambda1 exParaS exParaT • gpsU exParaS exParaT)
        (solOpeningDir exParaS exParaT) (satDirSubspace exParaS)ᗮ
        (solSemilatusRectum exParaS exParaT) := by
  rw [show Prod.snd '' gpsSqSolSet exParaS exParaT = solQuadric exParaS exParaT by
    ext x; simp [mem_solQuadric_iff]]
  exact solQuadric_eq_paraboloidRev (by decide : 0 < 3) affineIndependent_exParaS
    gpsSqSolSet_exPara_nontrivial gpsEcc_exPara (Or.inl (by decide))

private theorem paraboloidRev_exists_inner_gt {v₀ u₀ : Eucl 3}
    {W : Submodule ℝ (Eucl 3)} {p : ℝ} (hp : 0 < p) (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ)
    (hW_nt : Nontrivial W) (B : ℝ) :
    ∃ x ∈ paraboloidRev v₀ u₀ W p, B < inner ℝ u₀ (x - v₀) := by
  obtain ⟨⟨w₁, hw₁⟩, hw₁_ne⟩ := exists_ne (0 : ↥W)
  have hw₁0 : w₁ ≠ 0 := fun h ↦ hw₁_ne (Subtype.ext h)
  let M : ℝ := max (B + 1) 1; let w := (Real.sqrt (2 * p * M) / ‖w₁‖) • w₁
  have hw_sq : ‖w‖ ^ 2 = 2 * p * M := by
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw₁0), Real.sq_sqrt (by positivity)]
  refine ⟨v₀ + M • u₀ + w, ⟨M, w, W.smul_mem _ hw₁, rfl, hw_sq⟩, ?_⟩
  rw [show v₀ + M • u₀ + w - v₀ = M • u₀ + w by module, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hu₀, inner_orth_eq_zero_of_mem_orthogonal hW (W.smul_mem _ hw₁),
    one_pow, mul_one, add_zero]
  linarith [le_max_left (B + 1) 1]

private theorem not_centrally_symmetric_paraboloidRev {v₀ u₀ c' : Eucl 3}
    {W : Submodule ℝ (Eucl 3)} {p : ℝ} (hp : 0 < p) (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ)
    (hW_nt : Nontrivial W)
    (hsym : ∀ x ∈ paraboloidRev v₀ u₀ W p, (2 : ℝ) • c' - x ∈ paraboloidRev v₀ u₀ W p) :
    False := by
  obtain ⟨x, hx_mem, hx_gt⟩ := paraboloidRev_exists_inner_gt hp hu₀ hW hW_nt
    (2 * inner ℝ u₀ (c' - v₀))
  rcases hsym x hx_mem with ⟨ξ, w', hw', heq, heq_p⟩
  have hnonneg : 0 ≤ ξ := by nlinarith [sq_nonneg ‖w'‖]
  have hξ_eq : inner ℝ u₀ ((2 : ℝ) • c' - x - v₀) = ξ := by
    rw [heq, show v₀ + ξ • u₀ + w' - v₀ = ξ • u₀ + w' by module, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hu₀,
      inner_orth_eq_zero_of_mem_orthogonal hW hw']; ring
  have hneg : inner ℝ u₀ ((2 : ℝ) • c' - x - v₀) =
      2 * inner ℝ u₀ (c' - v₀) - inner ℝ u₀ (x - v₀) := by
    rw [show (2 : ℝ) • c' - x - v₀ = (2 : ℝ) • (c' - v₀) - (x - v₀) by module, inner_sub_right,
      inner_smul_right]
  linarith

/-- The parabolic witness `Prod.snd '' gpsSqSolSet exParaS exParaT` is a closed-set projection
not belonging to any of the seven classes listed in the incomplete classification. -/
theorem exPara_not_in_remark74_list :
    let S := Prod.snd '' gpsSqSolSet exParaS exParaT
    (gpsDual (gpsDual (gpsSqSolSet exParaS exParaT)) = gpsSqSolSet exParaS exParaT) ∧
      ¬ (S = ∅ ∨
        (∃ p : Eucl 3, S = {p}) ∨
        (∃ p q : Eucl 3, p ≠ q ∧ S = {p, q}) ∨
        (∃ A : AffineSubspace ℝ (Eucl 3), S = (A : Set (Eucl 3))) ∨
        (∃ (A : AffineSubspace ℝ (Eucl 3)) (c : Eucl 3) (r : ℝ), S = affineSphere A c r) ∨
        (∃ (c u₀ : Eucl 3) (W : Submodule ℝ (Eucl 3)) (a b : ℝ),
          0 < a ∧ 0 < b ∧ ‖u₀‖ = 1 ∧ u₀ ∈ Wᗮ ∧ S = prolateSpheroid c u₀ W a b) ∨
        (∃ (c u₀ : Eucl 3) (W : Submodule ℝ (Eucl 3)) (a b : ℝ),
          0 < a ∧ 0 < b ∧ ‖u₀‖ = 1 ∧ u₀ ∈ Wᗮ ∧ S = twoSheetHyperboloid c u₀ W a b)) := by
  refine ⟨by rw [← gpsDual_range_eq_gpsSqSolSet exParaS exParaT, gpsDual_gpsDual_gpsDual], ?_⟩
  let v₀ := gpsV exParaS exParaT + gpsLambda1 exParaS exParaT • gpsU exParaS exParaT
  let u₀ := solOpeningDir exParaS exParaT; let W := (satDirSubspace exParaS)ᗮ
  let p := solSemilatusRectum exParaS exParaT; have hm : (0 : ℕ) < 3 := by decide
  have hp : 0 < p := solSemilatusRectum_pos hm affineIndependent_exParaS ⟨0, 1, by simp⟩
    gpsSqSolSet_exPara_nontrivial (Or.inl (by decide))
  have hu₀ : ‖u₀‖ = 1 := norm_solOpeningDir' gpsEcc_exPara
  have hW : u₀ ∈ Wᗮ := solOpeningDir_mem_orth_orth' hm affineIndependent_exParaS
  have hW_nt : Nontrivial ↥W := Module.finrank_pos_iff.mp (by
    rw [finrank_satDirSubspace_orthogonal hm affineIndependent_exParaS]; decide)
  have hsym_false : ∀ c' : Eucl 3,
      ¬ (∀ x ∈ paraboloidRev v₀ u₀ W p, (2 : ℝ) • c' - x ∈ paraboloidRev v₀ u₀ W p) :=
    fun c' h ↦ not_centrally_symmetric_paraboloidRev hp hu₀ hW hW_nt h
  intro h; rw [exPara_proj_eq_paraboloidRev] at h
  rcases h with h0 | ⟨q, h1⟩ | ⟨q₁, q₂, _, h2⟩ | ⟨A, hA⟩ | ⟨A, c, r, hsph⟩ |
      ⟨c, u', W', a', b', _, _, _, _, hprol⟩ | ⟨c, u', W', a', b', _, _, _, _, hhyp⟩
  · have hv₀ := vertex_mem_paraboloidRev v₀ u₀ W p; rw [h0] at hv₀; exact hv₀
  · refine hsym_false q fun x hx ↦ ?_; rw [h1] at hx ⊢; rcases hx with rfl; simp [two_smul]
  · refine hsym_false ((1 / 2 : ℝ) • (q₁ + q₂)) fun x hx ↦ ?_
    rw [h2] at hx ⊢; rcases hx with rfl | rfl <;> [right; left] <;> rw [smul_smul] <;> norm_num
  · refine hsym_false v₀ fun x hx ↦ ?_
    have hv₀A : v₀ ∈ A := by
      change v₀ ∈ (A : Set (Eucl 3)); rw [← hA]; exact vertex_mem_paraboloidRev v₀ u₀ W p
    have hxA : x ∈ A := by change x ∈ (A : Set (Eucl 3)); rw [← hA]; exact hx
    have hline := AffineMap.lineMap_mem (2 : ℝ) hxA hv₀A
    rw [AffineMap.lineMap_apply_module,
      show (1 - (2 : ℝ)) • x + (2 : ℝ) • v₀ = (2 : ℝ) • v₀ - x by module] at hline
    change (2 : ℝ) • v₀ - x ∈ (A : Set (Eucl 3)) at hline; rwa [← hA] at hline
  · obtain ⟨x, hxP, hgt⟩ := paraboloidRev_exists_inner_gt hp hu₀ hW hW_nt (‖c - v₀‖ + |r|)
    have hnorm : ‖x - c‖ = r := (mem_affineSphere_iff.mp (hsph ▸ hxP)).2
    have hle : inner ℝ u₀ (x - v₀) ≤ ‖x - c‖ + ‖c - v₀‖ := by
      calc inner ℝ u₀ (x - v₀) ≤ ‖u₀‖ * ‖x - v₀‖ := real_inner_le_norm _ _
        _ = ‖(x - c) + (c - v₀)‖ := by rw [hu₀, one_mul]; congr 1; module
        _ ≤ ‖x - c‖ + ‖c - v₀‖ := norm_add_le _ _
    linarith [le_abs_self r]
  · refine hsym_false c fun x hx ↦ ?_; rw [hprol] at hx ⊢
    rcases hx with ⟨ξ, w, hw, rfl, heq⟩
    exact ⟨-ξ, -w, W'.neg_mem hw, by module, by simpa using heq⟩
  · refine hsym_false c fun x hx ↦ ?_; rw [hhyp] at hx ⊢
    rcases hx with ⟨ξ, w, hw, rfl, heq⟩
    exact ⟨-ξ, -w, W'.neg_mem hw, by module, by simpa using heq⟩

end ParabolicCounterexample

end RankReductionAndDuality

end

end Papers.arxiv_2605_28436
