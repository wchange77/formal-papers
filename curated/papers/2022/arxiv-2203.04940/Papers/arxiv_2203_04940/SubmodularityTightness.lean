module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Suraj Srinivas, Simon
   Lacoste-Julien, "Data-Efficient Structured Pruning via Submodular Optimization",
   arXiv:2203.04940 (v1), https://arxiv.org/abs/2203.04940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import Papers.arxiv_2203_04940.PruningObjectives
public import Papers.arxiv_2203_04940.WeakSubmodularity

/-!
# Tightness of Submodularity Ratio Lower Bounds and Non-Vacuity Witnesses

Sharpness, tightness, non-tightness, and non-vacuity witnesses for the sparse-eigenvalue
submodularity-ratio lower bounds of `arXiv:2203.04940v1` under standard Lean axioms:

* **Unit sparse maximal eigenvalue identity**: when every column of $A$ has equal Euclidean norm
  $c \ge 0$, `sparseMaxEigSq A 1 = c ^ 2`.
* **Sharpness construction**: for any activation matrix $A$ with equal nonzero column norms and
  every $k$ columns linearly independent (`0 < sparseMinEigSq A k`), choosing next-layer weights
  $W$ supported along a sparse minimal singular vector of $A$ achieves exact equality
  `submodularityRatio (pruningObj A W) ∅ k = sparseMinEigSq A k / sparseMaxEigSq A 1`
  (with a channel specialization on singleton blocks via `cnnChannelBlock 1 1`).
* **Boundary, non-tightness, and non-vacuity witnesses**: explicit counterexample showing that
  equal column norms alone are insufficient without linear independence of $k$ columns; a
  full-column-rank diagonal unequal-norm matrix where the sparse-eigenvalue lower bound is
  strictly smaller than the true submodularity ratio; and a non-orthogonal equal-norm $3 \times 3$
  matrix jointly inhabiting strict weak submodularity (`0 < γ < 1`) and tightness.

## Main declarations

* `Papers.arxiv_2203_04940.sparseMaxEigSq_one_eq_sq_of_colVec_norm_eq`
* `Papers.arxiv_2203_04940.exists_weights_submodularityRatio_eq`
* `Papers.arxiv_2203_04940.exists_weights_channelObj_submodularityRatio_eq`
* `Papers.arxiv_2203_04940.counterexample_tightness_rank_deficient`
* `Papers.arxiv_2203_04940.exists_matrix_not_tight_unequal_col_norm`
* `Papers.arxiv_2203_04940.strict_weaklySubmodular_intended_witness`

## Source correspondence

* `appendix-subbounds.tex` (, lines 57–88):
  `exists_weights_submodularityRatio_eq`, `exists_weights_channelObj_submodularityRatio_eq`,
  `exists_matrix_not_tight_unequal_col_norm`, `strict_weaklySubmodular_intended_witness`.

## Formalization Notes

* **Appendix F, Proposition F.1 (`appendix-subbounds.tex`, lines 61–63)**: the proposition claims
  that for *any* matrix $A^\ell$ whose columns have equal norm, there exists $W^{\ell+1}$ with
  $\gamma_{\emptyset, k} = \sigma_{\min, k}^2(A^\ell) / \sigma_{\max, 1}^2(A^\ell)$. Without
  requiring $k$-column linear independence (`0 < sparseMinEigSq A k`), rank-deficient equal-norm
  matrices yield $\sigma_{\min, k}^2(A^\ell) / \sigma_{\max, 1}^2(A^\ell) = 0$ while
  $\gamma_{\emptyset, k} = 1$ for every $W^{\ell+1}$, formalized in
  `counterexample_tightness_rank_deficient`.
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

private theorem norm_matVecLin_single_one {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (A : Matrix N V ℝ) (j : V) :
    ‖matVecLin A (EuclideanSpace.single j (1 : ℝ))‖ = ‖colVec A j‖ := by
  rw [matVecLin_single, one_smul]

/-- When every column of `A` has Euclidean norm `c ≥ 0`, the 1-sparse maximal squared singular
value equals `c ^ 2`. -/
theorem sparseMaxEigSq_one_eq_sq_of_colVec_norm_eq {N V : Type*} [Fintype N] [Fintype V]
    [Nonempty V] (A : Matrix N V ℝ) {c : ℝ} (hc : 0 ≤ c) (hcol : ∀ j : V, ‖colVec A j‖ = c) :
    sparseMaxEigSq A 1 = c ^ 2 := by
  classical
  have _ := hc
  apply le_antisymm
  · obtain ⟨z, hz, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMaxEigSq A (m := 1) le_rfl
    rw [mem_sparseUnitSphere_iff, ← card_vecSupp_eq_l0Norm] at hz
    have hne : (vecSupp z).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hz0 : z = 0 := by
        ext j
        by_contra hzj
        have hj : j ∈ vecSupp z := mem_vecSupp_iff.mpr hzj
        rw [hem] at hj
        exact Finset.notMem_empty j hj
      rw [hz0, norm_zero] at hz
      exact zero_ne_one hz.1
    obtain ⟨j₀, hj₀⟩ := hne
    have hz_zero : ∀ j : V, j ≠ j₀ → z j = 0 := by
      intro j hj
      by_contra hzj
      have hj_mem : j ∈ vecSupp z := mem_vecSupp_iff.mpr hzj
      have hsub2 : ({j, j₀} : Finset V) ⊆ vecSupp z :=
        Finset.insert_subset_iff.mpr ⟨hj_mem, Finset.singleton_subset_iff.mpr hj₀⟩
      have h2 : ({j, j₀} : Finset V).card ≤ (vecSupp z).card := Finset.card_le_card hsub2
      rw [Finset.card_pair hj] at h2
      omega
    have hz_eq : z = z j₀ • EuclideanSpace.single j₀ (1 : ℝ) := by
      ext j
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hz_zero j hj, hj]
    have hnorm_z : |z j₀| = 1 := by
      have hz1 := hz.1
      rw [hz_eq, norm_smul, Real.norm_eq_abs] at hz1
      simpa using hz1
    have hsq : (z j₀) ^ 2 = 1 := by
      rw [← sq_abs, hnorm_z, one_pow]
    rw [← heq, hz_eq, map_smul, norm_smul, Real.norm_eq_abs, norm_matVecLin_single_one,
      hcol j₀, mul_pow, sq_abs, hsq, one_mul]
  · obtain ⟨j₀⟩ := ‹Nonempty V›
    let e := EuclideanSpace.single j₀ (1 : ℝ)
    have he_l0 : e.l0Norm ≤ 1 := by
      rw [EuclideanSpace.l0Norm_single_of_ne_zero j₀ one_ne_zero]
    have hle := norm_sq_le_sparseMaxEigSq_mul_norm_sq A (m := 1) le_rfl he_l0
    have he_norm : ‖e‖ = 1 := by simp [e]
    rw [he_norm, one_pow, mul_one, norm_matVecLin_single_one, hcol j₀] at hle
    exact hle

/-- Every quadratic polynomial `a * t ^ 2 + b * t` that is everywhere nonnegative must have
vanishing linear coefficient `b = 0`. -/
private theorem linear_coeff_eq_zero_of_quad_nonneg {a b : ℝ}
    (hq : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t) : b = 0 := by
  by_contra hb
  have ht := hq (-b / (2 * (|a| + 1)))
  have hden : 0 < |a| + 1 := by positivity
  have h1 : a * (-b / (2 * (|a| + 1))) ^ 2 + b * (-b / (2 * (|a| + 1))) =
      b ^ 2 * (a - 2 * (|a| + 1)) / (4 * (|a| + 1) ^ 2) := by
    field_simp [hden.ne']
    ring
  rw [h1] at ht
  have hneg : a - 2 * (|a| + 1) < 0 := by linarith [le_abs_self a]
  have hnum : b ^ 2 * (a - 2 * (|a| + 1)) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) hneg
  have hdiv : b ^ 2 * (a - 2 * (|a| + 1)) / (4 * (|a| + 1) ^ 2) < 0 :=
    div_neg_of_neg_of_pos hnum (by positivity)
  linarith

/-- If `z ∈ sparseUnitSphere V k` minimizes `‖matVecLin A w‖ ^ 2` on `sparseUnitSphere V k` with
support `S = vecSupp z`, then `⟪colVec A i, matVecLin A z⟫ = sparseMinEigSq A k * z i` for every
`i ∈ S`. -/
private theorem inner_colVec_matVecLin_eq_sparseMinEigSq_mul {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) {k : ℕ} {z : EuclideanSpace ℝ V}
    (hz : z ∈ sparseUnitSphere V k) (hmin : ‖matVecLin A z‖ ^ 2 = sparseMinEigSq A k)
    {i : V} (hi : i ∈ vecSupp z) :
    ⟪colVec A i, matVecLin A z⟫_ℝ = sparseMinEigSq A k * z i := by
  classical
  let S := vecSupp z
  have hz_norm : ‖z‖ = 1 := (mem_sparseUnitSphere_iff.mp hz).1
  have hz_card : S.card ≤ k := by
    rw [card_vecSupp_eq_l0Norm]
    exact (mem_sparseUnitSphere_iff.mp hz).2
  let e := EuclideanSpace.single i (1 : ℝ)
  have hq : ∀ t : ℝ, 0 ≤
      (‖colVec A i‖ ^ 2 - sparseMinEigSq A k) * t ^ 2 +
        (2 * (⟪colVec A i, matVecLin A z⟫_ℝ - sparseMinEigSq A k * z i)) * t := by
    intro t
    let w := z + t • e
    have hw_supp : vecSupp w ⊆ S := by
      rw [vecSupp_subset_iff]
      intro j hj
      have hjz : z j = 0 := by_contra fun hne ↦ hj (mem_vecSupp_iff.mpr hne)
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [w, e, hjz, hji]
    have hw_l0 : w.l0Norm ≤ k := by
      rw [← card_vecSupp_eq_l0Norm]
      exact (Finset.card_le_card hw_supp).trans hz_card
    have hlb := sparseMinEigSq_mul_norm_sq_le A hw_l0
    have hAw : matVecLin A w = matVecLin A z + t • colVec A i := by
      simp [w, e, map_add, map_smul, matVecLin_single]
    have hnorm_w : ‖w‖ ^ 2 = 1 + 2 * t * z i + t ^ 2 := by
      have hze : ⟪z, e⟫_ℝ = z i := by
        simp [e, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have he_norm : ‖e‖ ^ 2 = 1 := by simp [e]
      rw [show w = z + t • e from rfl, norm_add_sq_real, hz_norm, one_pow, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, he_norm, mul_one, real_inner_smul_right, hze]
      ring
    have hnorm_Aw : ‖matVecLin A w‖ ^ 2 =
        sparseMinEigSq A k + 2 * t * ⟪colVec A i, matVecLin A z⟫_ℝ +
          t ^ 2 * ‖colVec A i‖ ^ 2 := by
      rw [hAw, norm_add_sq_real, hmin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm (matVecLin A z)]
      ring
    have hdiff : 0 ≤ ‖matVecLin A w‖ ^ 2 - sparseMinEigSq A k * ‖w‖ ^ 2 := sub_nonneg.mpr hlb
    rw [hnorm_Aw, hnorm_w] at hdiff
    linarith
  have hlin := linear_coeff_eq_zero_of_quad_nonneg hq
  linarith

private theorem colSpanProj_singleton_sq_of_colVec_norm_eq {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) {c : ℝ} (hc : 0 < c) (hcol : ∀ j : V, ‖colVec A j‖ = c)
    (i : V) (y : EuclideanSpace ℝ N) :
    ‖colSpanProj A {i} y‖ ^ 2 = ⟪colVec A i, y⟫_ℝ ^ 2 / c ^ 2 := by
  classical
  let a := colVec A i
  have ha_norm : ‖a‖ = c := hcol i
  let coeff : ℝ := ⟪a, y⟫_ℝ / c ^ 2
  let proj := coeff • a
  have hproj_mem : proj ∈ colSubspace A {i} := by
    rw [mem_colSubspace_iff]
    refine ⟨coeff • EuclideanSpace.single i 1, fun j hj ↦ ?_, ?_⟩
    · have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_singleton_self i)
      simp [hji]
    · simp [proj, a, map_smul, matVecLin_single]
  have hproj_orth : ∀ u ∈ colSubspace A {i}, ⟪y - proj, u⟫_ℝ = 0 := by
    intro u hu
    rcases mem_colSubspace_iff.mp hu with ⟨x, hx, rfl⟩
    have hx_eq : x = x i • EuclideanSpace.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have hnot : j ∉ ({i} : Finset V) := by simpa using hj
        simp [hx j hnot, hj]
    rw [hx_eq, map_smul, matVecLin_single, one_smul, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, show colVec A i = a from rfl]
    have ha_sq : ‖a‖ ^ 2 = c ^ 2 := by rw [ha_norm]
    rw [ha_sq, real_inner_comm a y]
    dsimp [coeff]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc2]
    ring
  have hproj_eq : colSpanProj A {i} y = proj := by
    rw [colSpanProj_def]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hproj_mem hproj_orth
  rw [hproj_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha_norm]
  dsimp [coeff, a]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc2]

/-- Exact tightness of the sparse-eigenvalue submodularity-ratio lower bound for neuron pruning:
for any matrix `A` with equal nonzero column norms and `0 < sparseMinEigSq A k`, there exists
`W` achieving `submodularityRatio (pruningObj A W) ∅ k = sparseMinEigSq A k / sparseMaxEigSq A 1`
and strict weak submodularity (`0 < submodularityRatio`). -/
theorem exists_weights_submodularityRatio_eq {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] [Nonempty M] (A : Matrix N V ℝ) {c : ℝ}
    (hcol : ∀ j : V, ‖colVec A j‖ = c) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < sparseMinEigSq A k) :
    ∃ W : Matrix V M ℝ,
      submodularityRatio (pruningObj A W) ∅ k = sparseMinEigSq A k / sparseMaxEigSq A 1 ∧
        0 < submodularityRatio (pruningObj A W) ∅ k := by
  classical
  have hc_nonneg : 0 ≤ c := by
    obtain ⟨j₀⟩ := ‹Nonempty V›
    rw [← hcol j₀]
    exact norm_nonneg _
  have hc : 0 < c := by
    obtain ⟨j₀⟩ := ‹Nonempty V›
    let e := EuclideanSpace.single j₀ (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have he_l0 : e.l0Norm ≤ k := by
      rw [EuclideanSpace.l0Norm_single_of_ne_zero j₀ one_ne_zero]
      exact hk
    have hle := sparseMinEigSq_mul_norm_sq_le A he_l0
    rw [he_norm, one_pow, mul_one, norm_matVecLin_single_one, hcol j₀] at hle
    have hc2_pos : 0 < c ^ 2 := hpos.trans_le hle
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hc2_pos
      exact lt_irrefl 0 hc2_pos
    exact lt_of_le_of_ne hc_nonneg hc_ne.symm
  obtain ⟨z, hz, hz_min⟩ := exists_mem_sparseUnitSphere_eq_sparseMinEigSq A hk
  obtain ⟨m₀⟩ := ‹Nonempty M›
  let W : Matrix V M ℝ := Matrix.of fun j m ↦ if m = m₀ then z j else 0
  let S := vecSupp z
  have hz1 : ‖z‖ = 1 := (mem_sparseUnitSphere_iff.mp hz).1
  have hSk : S.card ≤ k := by
    rw [card_vecSupp_eq_l0Norm]
    exact (mem_sparseUnitSphere_iff.mp hz).2
  let y := matVecLin A z
  have hy_norm : ‖y‖ ^ 2 = sparseMinEigSq A k := hz_min
  have hy_mem : y ∈ colSubspace A S := by
    rw [mem_colSubspace_iff]
    refine ⟨z, fun j hj ↦ ?_, rfl⟩
    exact by_contra fun hne ↦ hj (mem_vecSupp_iff.mpr hne)
  have hAW_col : ∀ m : M, colVec (A * W) m = if m = m₀ then y else 0 := fun m ↦ by
    rw [colVec_mul]
    by_cases hm : m = m₀
    · subst hm
      simp only [↓reduceIte, y]
      congr 1
      ext j
      simp [W]
    · simp only [hm, ↓reduceIte]
      have hwm : colVec W m = 0 := by ext j; simp [W, hm]
      rw [hwm, map_zero]
  have hFS : pruningObj A W S = sparseMinEigSq A k := by
    rw [pruningObj_eq_sum_proj_sq]
    have hterm : ∀ m : M,
        ‖colSpanProj A S (colVec (A * W) m)‖ ^ 2 = if m = m₀ then sparseMinEigSq A k else 0 := by
      intro m
      rw [hAW_col m]
      by_cases hm : m = m₀
      · subst hm
        simp only [↓reduceIte]
        rw [colSpanProj_eq_self_of_mem hy_mem, hy_norm]
      · simp [hm]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq' Finset.univ m₀]
    simp
  have hcontract : contractSetFn (pruningObj A W) ∅ S = sparseMinEigSq A k := by
    rw [contractSetFn_def, Finset.union_empty, pruningObj_empty, sub_zero, hFS]
  have hFsingle : ∀ i ∈ S, pruningObj A W {i} = (sparseMinEigSq A k) ^ 2 * (z i) ^ 2 / c ^ 2 := by
    intro i hi
    rw [pruningObj_eq_sum_proj_sq]
    have hterm : ∀ m : M, ‖colSpanProj A {i} (colVec (A * W) m)‖ ^ 2 =
        if m = m₀ then (sparseMinEigSq A k) ^ 2 * (z i) ^ 2 / c ^ 2 else 0 := by
      intro m
      rw [hAW_col m]
      by_cases hm : m = m₀
      · subst hm
        simp only [↓reduceIte]
        rw [colSpanProj_singleton_sq_of_colVec_norm_eq A hc hcol i y,
          inner_colVec_matVecLin_eq_sparseMinEigSq_mul A hz hz_min hi]
        ring
      · simp [hm]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq' Finset.univ m₀]
    simp
  have hsum_z : ∑ i ∈ S, (z i) ^ 2 = 1 := by
    have h1 := norm_sq_euclidRestrict S z
    have hres : euclidRestrict S z = z := by
      ext j
      rw [euclidRestrict_apply]
      by_cases hj : j ∈ S
      · simp [hj]
      · have hzj : z j = 0 := by_contra fun hne ↦ hj (mem_vecSupp_iff.mpr hne)
        simp [hj, hzj]
    rw [hres, hz1, one_pow] at h1
    exact h1.symm
  have hsum_marg : ∑ i ∈ S, marginalReturn (pruningObj A W) i ∅ =
      (sparseMinEigSq A k) ^ 2 / c ^ 2 := by
    have hterm : ∀ i ∈ S,
        marginalReturn (pruningObj A W) i ∅ = (sparseMinEigSq A k) ^ 2 * (z i) ^ 2 / c ^ 2 := by
      intro i hi
      rw [marginalReturn_def, pruningObj_empty, sub_zero,
        show insert i (∅ : Finset V) = {i} from rfl, hFsingle i hi]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, hsum_z, mul_one]
  have hmax1 : sparseMaxEigSq A 1 = c ^ 2 := sparseMaxEigSq_one_eq_sq_of_colVec_norm_eq A hc.le hcol
  have hlb : sparseMinEigSq A k / sparseMaxEigSq A 1 ≤ submodularityRatio (pruningObj A W) ∅ k := by
    simpa using submodularityRatio_pruningObj_ge A W ∅ hk
  have hpair : (∅, S) ∈ activeSubmodularPairs (pruningObj A W) ∅ k := by
    rw [mem_activeSubmodularPairs_iff]
    refine ⟨Finset.Subset.rfl, hSk, Finset.disjoint_empty_left S, ?_⟩
    rw [hcontract]
    exact hpos.ne'
  have hub : submodularityRatio (pruningObj A W) ∅ k ≤ sparseMinEigSq A k / sparseMaxEigSq A 1 := by
    refine (submodularityRatio_le_div_of_mem hpair).trans_eq ?_
    rw [hsum_marg, hcontract, hmax1]
    have hpos_ne : sparseMinEigSq A k ≠ 0 := hpos.ne'
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hpos_ne, hc2]
  refine ⟨W, le_antisymm hub hlb, ?_⟩
  rw [le_antisymm hub hlb, hmax1]
  exact div_pos hpos (pow_pos hc 2)

/-- Channel-objective specialization of sharpness on singleton channel blocks `cnnChannelBlock 1 1`
(`V' = V × Fin 1 × Fin 1`). -/
theorem exists_weights_channelObj_submodularityRatio_eq {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] [Nonempty M]
    (A : Matrix N (V × Fin 1 × Fin 1) ℝ) {c : ℝ}
    (hcol : ∀ q : V × Fin 1 × Fin 1, ‖colVec A q‖ = c) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < sparseMinEigSq A k) :
    ∃ W : Matrix (V × Fin 1 × Fin 1) M ℝ,
      submodularityRatio (channelObj A W (cnnChannelBlock 1 1)) ∅ k =
        sparseMinEigSq A k / sparseMaxEigSq A 1 ∧
        0 < submodularityRatio (channelObj A W (cnnChannelBlock 1 1)) ∅ k := by
  obtain ⟨W, hEq, hRatioPos⟩ := exists_weights_submodularityRatio_eq (M := M) A hcol hk hpos
  let e : V ≃ (V × Fin 1 × Fin 1) :=
    { toFun := fun v ↦ (v, 0, 0)
      invFun := fun q ↦ q.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, a, b⟩ ↦ by simp [Fin.eq_zero a, Fin.eq_zero b] }
  let G := channelObj A W (cnnChannelBlock 1 1)
  let F := pruningObj A W
  have hmF : Monotone F := monotone_pruningObj A W
  have hM_eq : ∀ S : Finset V, channelMap (cnnChannelBlock 1 1) S = S.map e.toEmbedding := by
    intro S
    ext ⟨v, a, b⟩
    simp [e, Fin.eq_zero a, Fin.eq_zero b]
  have hGF : ∀ S : Finset V, G S = F (S.map e.toEmbedding) := fun S ↦ by
    dsimp [G, F]
    rw [channelObj_def, hM_eq]
  have hFG : ∀ T : Finset (V × Fin 1 × Fin 1),
      F T = G (T.map e.symm.toEmbedding) := fun T ↦ by
    rw [hGF, Finset.map_map]
    congr 1
    ext ⟨v, a, b⟩
    simp [e, Fin.eq_zero a, Fin.eq_zero b]
  have hF0G0 : F ∅ = G ∅ := by simpa using hFG ∅
  have hG0F0 : G ∅ = F ∅ := by simpa using hGF ∅
  have h_eq_ratio : submodularityRatio G ∅ k = submodularityRatio F ∅ k := by
    by_cases hne : (activeSubmodularPairs F ∅ k).Nonempty
    · refine le_antisymm ?_ ?_
      · rw [le_submodularityRatio_iff_of_nonempty hne]
        intro L' T' hL' hT'k _ hcon'
        have hL_empty : L' = ∅ := Finset.subset_empty.mp hL'
        subst hL_empty
        let T : Finset V := T'.map e.symm.toEmbedding
        have hT_card : T.card ≤ k := by simpa [T] using hT'k
        have hcon_eq : contractSetFn G ∅ T = contractSetFn F ∅ T' := by
          simp only [contractSetFn_def, Finset.union_empty, T]
          rw [← hFG T', ← hF0G0]
        have hGpair : (∅, T) ∈ activeSubmodularPairs G ∅ k := by
          rw [mem_activeSubmodularPairs_iff]
          refine ⟨Finset.Subset.rfl, hT_card, Finset.disjoint_empty_left T, ?_⟩
          rw [hcon_eq]
          exact hcon'
        have hle := submodularityRatio_le_div_of_mem hGpair
        have hsum_eq : ∑ i ∈ T, marginalReturn G i ∅ = ∑ q ∈ T', marginalReturn F q ∅ := by
          simp only [T, Finset.sum_map]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [marginalReturn_def, marginalReturn_def, hF0G0]
          congr 1
          rw [show insert (e.symm.toEmbedding q) ∅ = {e.symm.toEmbedding q} from rfl,
            show insert q ∅ = {q} from rfl, hFG {q}]
          simp
        have hpos_con : 0 < contractSetFn F ∅ T' := by
          refine lt_of_le_of_ne ?_ (Ne.symm hcon')
          rw [contractSetFn_def]
          exact sub_nonneg.mpr (hmF Finset.subset_union_right)
        rw [hcon_eq, hsum_eq, le_div_iff₀ hpos_con] at hle
        exact (le_div_iff₀ hpos_con).mpr hle
      · have hlb := submodularityRatio_cnnChannelObj_ge (by decide : 1 ≤ 1 * 1) A W ∅ hk
        change sparseMinEigSq A (1 * 1 * ((∅ : Finset V).card + k)) /
            sparseMaxEigSq A (1 * 1 * ((∅ : Finset V).card + 1)) ≤
          submodularityRatio G ∅ k at hlb
        have hlb' : sparseMinEigSq A k / sparseMaxEigSq A 1 ≤ submodularityRatio G ∅ k := by
          simpa using hlb
        exact hEq.trans_le hlb'
    · have hneG : ¬ (activeSubmodularPairs G ∅ k).Nonempty := by
        rintro ⟨⟨L, T⟩, hLT⟩
        rw [mem_activeSubmodularPairs_iff] at hLT
        have hL0 : L = ∅ := Finset.subset_empty.mp hLT.1
        subst hL0
        refine hne ⟨(∅, T.map e.toEmbedding), mem_activeSubmodularPairs_iff.mpr ?_⟩
        refine ⟨Finset.Subset.rfl, by simpa using hLT.2.1, Finset.disjoint_empty_left _, ?_⟩
        have hcon_eq : contractSetFn F ∅ (T.map e.toEmbedding) = contractSetFn G ∅ T := by
          simp only [contractSetFn_def, Finset.union_empty]
          rw [← hGF T, ← hG0F0]
        rw [hcon_eq]
        exact hLT.2.2.2
      rw [submodularityRatio_of_active_empty (Finset.not_nonempty_iff_eq_empty.mp hneG),
        submodularityRatio_of_active_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]
  exact ⟨W, h_eq_ratio.trans hEq, h_eq_ratio ▸ hRatioPos⟩

/-- When columns of `A` are pairwise orthogonal, orthogonal projection onto `insert i S` splits as
`colSpanProj A S y + colSpanProj A {i} y` (`i ∉ S`). -/
private theorem colSpanProj_insert_of_pairwise_orth {N V : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] (A : Matrix N V ℝ)
    (horth : ∀ u v : V, u ≠ v → ⟪colVec A u, colVec A v⟫_ℝ = 0)
    {S : Finset V} {i : V} (hi : i ∉ S) (y : EuclideanSpace ℝ N) :
    colSpanProj A (insert i S) y = colSpanProj A S y + colSpanProj A {i} y := by
  have hdisj : Disjoint S {i} := Finset.disjoint_singleton_right.mpr hi
  have horth_sub : ∀ u ∈ colSubspace A S, ∀ v ∈ colSubspace A {i}, ⟪u, v⟫_ℝ = 0 := by
    intro u hu v hv
    rcases mem_colSubspace_iff.mp hu with ⟨x, hx, rfl⟩
    rcases mem_colSubspace_iff.mp hv with ⟨z, hz, rfl⟩
    rw [matVecLin_apply_eq_sum A x, matVecLin_apply_eq_sum A z, sum_inner]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hp : p ∈ S
    · by_cases hq : q ∈ ({i} : Finset V)
      · have hpq : p ≠ q := fun h ↦ Finset.disjoint_left.mp hdisj hp (h ▸ hq)
        rw [real_inner_smul_left, real_inner_smul_right, horth p q hpq, mul_zero, mul_zero]
      · simp [hz q hq]
    · simp [hx p hp]
  have hmem_sum : colSpanProj A S y + colSpanProj A {i} y ∈ colSubspace A (insert i S) := by
    rw [← Finset.union_singleton]
    exact (colSubspace A (S ∪ {i})).add_mem
      (colSubspace_mono A Finset.subset_union_left (colSpanProj_mem A S y))
      (colSubspace_mono A Finset.subset_union_right (colSpanProj_mem A {i} y))
  have horth_sum : ∀ w ∈ colSubspace A (insert i S),
      ⟪y - (colSpanProj A S y + colSpanProj A {i} y), w⟫_ℝ = 0 := by
    intro w hw
    rcases mem_colSubspace_iff.mp hw with ⟨x, hx, rfl⟩
    let xS := euclidRestrict S x
    let xi := euclidRestrict {i} x
    have hx_split : x = xS + xi := by
      ext j
      simp only [PiLp.add_apply, xS, xi, euclidRestrict_apply]
      by_cases hj : j ∈ S
      · have hji : j ∉ ({i} : Finset V) := fun h ↦ hi (Finset.mem_singleton.mp h ▸ hj)
        simp [hj, hji]
      · by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hj, hji, hx j (by simp [hj, hji])]
    have hwS : matVecLin A xS ∈ colSubspace A S :=
      mem_colSubspace_iff.mpr ⟨xS, fun j hj ↦ by simp [xS, hj], rfl⟩
    have hwi : matVecLin A xi ∈ colSubspace A {i} :=
      mem_colSubspace_iff.mpr ⟨xi, fun j hj ↦ by simp [xi, hj], rfl⟩
    have h1 : ⟪y - (colSpanProj A S y + colSpanProj A {i} y), matVecLin A xS⟫_ℝ = 0 := by
      have hrew : y - (colSpanProj A S y + colSpanProj A {i} y) =
          colSpanRes A S y - colSpanProj A {i} y := by
        rw [colSpanRes_def, sub_sub]
      have hres0 : ⟪colSpanRes A S y, matVecLin A xS⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact inner_colSpanRes_eq_zero_of_mem hwS y
      have horth0 : ⟪colSpanProj A {i} y, matVecLin A xS⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact horth_sub _ hwS _ (colSpanProj_mem A {i} y)
      rw [hrew, inner_sub_left, hres0, horth0, sub_zero]
    have h2 : ⟪y - (colSpanProj A S y + colSpanProj A {i} y), matVecLin A xi⟫_ℝ = 0 := by
      have hrew : y - (colSpanProj A S y + colSpanProj A {i} y) =
          colSpanRes A {i} y - colSpanProj A S y := by
        rw [colSpanRes_def, sub_sub, add_comm, ← sub_sub]
      have hres0 : ⟪colSpanRes A {i} y, matVecLin A xi⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact inner_colSpanRes_eq_zero_of_mem hwi y
      have horth0 : ⟪colSpanProj A S y, matVecLin A xi⟫_ℝ = 0 :=
        horth_sub _ (colSpanProj_mem A S y) _ hwi
      rw [hrew, inner_sub_left, hres0, horth0, sub_zero]
    rw [hx_split, map_add, inner_add_right, h1, h2, zero_add]
  rw [colSpanProj_def]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem_sum horth_sum

/-- When columns of `A` are pairwise orthogonal, `pruningObj A W` is modular and has
`submodularityRatio (pruningObj A W) U k = 1` for every `W`, `U`, and `1 ≤ k`. -/
private theorem submodularityRatio_eq_one_of_pairwise_orth {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (horth : ∀ i j : V, i ≠ j → ⟪colVec A i, colVec A j⟫_ℝ = 0) (U : Finset V)
    {k : ℕ} (hk : 1 ≤ k) :
    submodularityRatio (pruningObj A W) U k = 1 := by
  refine (monotone_pruningObj A W).submodularityRatio_eq_one_of_isSubmodular ?_ U hk
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST i hi
  have hiS : i ∉ S := fun h ↦ hi (hST h)
  have hmarg : ∀ L : Finset V, i ∉ L →
      marginalReturn (pruningObj A W) i L = pruningObj A W {i} := fun L hiL ↦ by
    rw [marginalReturn_def, pruningObj_eq_sum_proj_sq, pruningObj_eq_sum_proj_sq,
      pruningObj_eq_sum_proj_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [colSpanProj_insert_of_pairwise_orth A horth hiL]
    have horth_m : ⟪colSpanProj A L (colVec (A * W) m),
        colSpanProj A {i} (colVec (A * W) m)⟫_ℝ = 0 := by
      have hdisj : Disjoint L {i} := Finset.disjoint_singleton_right.mpr hiL
      rcases mem_colSubspace_iff.mp (colSpanProj_mem A L (colVec (A * W) m)) with ⟨x, hx, hx_eq⟩
      rcases mem_colSubspace_iff.mp (colSpanProj_mem A {i} (colVec (A * W) m)) with
        ⟨z, hz, hz_eq⟩
      rw [← hx_eq, ← hz_eq, matVecLin_apply_eq_sum A x, matVecLin_apply_eq_sum A z, sum_inner]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hp : p ∈ L
      · by_cases hq : q ∈ ({i} : Finset V)
        · have hpq : p ≠ q := fun h ↦ Finset.disjoint_left.mp hdisj hp (h ▸ hq)
          rw [real_inner_smul_left, real_inner_smul_right, horth p q hpq, mul_zero, mul_zero]
        · simp [hz q hq]
      · simp [hx p hp]
    rw [norm_add_sq_real, horth_m, mul_zero, add_zero]
    ring
  rw [hmarg S hiS, hmarg T hi]

/-- Rank-deficient equal-column-norm counterexample showing that linear independence of `k`
columns is essential for tightness: the matrix with two identical unit columns `[1, 0]` has
`sparseMinEigSq A 2 / sparseMaxEigSq A 1 = 0`, yet `submodularityRatio (pruningObj A W) ∅ 2 = 1`
for every weight matrix `W`. -/
theorem counterexample_tightness_rank_deficient {M : Type*} [Fintype M] :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    (∀ j : Fin 2, ‖colVec A j‖ = 1) ∧
      sparseMinEigSq A 2 / sparseMaxEigSq A 1 = 0 ∧
        ∀ W : Matrix (Fin 2) M ℝ, submodularityRatio (pruningObj A W) ∅ 2 = 1 := by
  intro A
  have hcol : ∀ j : Fin 2, ‖colVec A j‖ = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ i : Fin 2, ‖colVec A j i‖ ^ 2 = 1 := by
      simp [A]
    rw [hs, Real.sqrt_one]
  have hmax1 : sparseMaxEigSq A 1 = 1 := by
    simpa using sparseMaxEigSq_one_eq_sq_of_colVec_norm_eq A zero_le_one hcol
  have hmin2 : sparseMinEigSq A 2 = 0 := by
    refine le_antisymm ?_ (sparseMinEigSq_nonneg A 2)
    let z : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    have hz_norm : ‖z‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hs : ∑ j : Fin 2, ‖z j‖ ^ 2 = 1 := by
        simp [z, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hs, Real.sqrt_one]
    have hz_l0 : z.l0Norm ≤ 2 := by
      rw [← card_vecSupp_eq_l0Norm]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    have hAz : matVecLin A z = 0 := by
      ext i
      rw [matVecLin_apply_apply, PiLp.zero_apply]
      fin_cases i
      · simp [A, z]
      · simp [A, z]
    have hle := sparseMinEigSq_mul_norm_sq_le A hz_l0
    simpa [hz_norm, hAz] using hle
  refine ⟨hcol, by rw [hmin2, hmax1, zero_div], fun W ↦ ?_⟩
  let F := pruningObj A W
  have hmF : Monotone F := monotone_pruningObj A W
  refine (hmF.submodularityRatio_eq_one_of_isSubmodular ?_ ∅ (by norm_num : 1 ≤ 2)).trans rfl
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST i hi
  have hcol_eq : colVec A 0 = colVec A 1 := by ext n; simp [A]
  have hsub_nonempty : ∀ L : Finset (Fin 2), L.Nonempty → colSubspace A L = colSubspace A {0} := by
    intro L ⟨j, hjL⟩
    apply le_antisymm
    · intro u hu
      rcases mem_colSubspace_iff.mp hu with ⟨x, _, rfl⟩
      rw [matVecLin_apply_eq_sum A x]
      have hsum : ∑ v : Fin 2, x v • colVec A v = (x 0 + x 1) • colVec A 0 := by
        rw [Fin.sum_univ_two, ← hcol_eq, add_smul]
      rw [hsum]
      exact (colSubspace A {0}).smul_mem _ (colVec_mem_colSubspace A (Finset.mem_singleton_self 0))
    · intro u hu
      rcases mem_colSubspace_iff.mp hu with ⟨x, hx, rfl⟩
      rw [matVecLin_apply_eq_sum A x, Fin.sum_univ_two]
      have hx1 : x 1 = 0 := hx 1 (by simp)
      rw [hx1, zero_smul, add_zero]
      have hmemj : colVec A j ∈ colSubspace A L := colVec_mem_colSubspace A hjL
      have h0j : colVec A 0 = colVec A j := by fin_cases j <;> simp [hcol_eq]
      rw [h0j]
      exact (colSubspace A L).smul_mem _ hmemj
  by_cases hT : T = ∅
  · subst hT
    rw [Finset.subset_empty.mp hST]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    have hT_sub : colSubspace A (insert i T) = colSubspace A T := by
      rw [hsub_nonempty (insert i T) ⟨i, Finset.mem_insert_self i T⟩, hsub_nonempty T hTne]
    have hproj_T : ∀ y, colSpanProj A (insert i T) y = colSpanProj A T y := fun y ↦ by
      simp [colSpanProj_def, hT_sub]
    have hF_T : F (insert i T) = F T := by
      simp [F, pruningObj_eq_sum_proj_sq, hproj_T]
    have hle_S : 0 ≤ F (insert i S) - F S :=
      sub_nonneg.mpr (hmF (Finset.subset_insert i S))
    rw [marginalReturn_def, marginalReturn_def, hF_T, sub_self]
    exact hle_S

/-- Unequal-column-norm non-tightness example: for the diagonal matrix `diag(1, 2)`,
`0 < sparseMinEigSq A 2`, `sparseMinEigSq A 2 / sparseMaxEigSq A 1 = 1 / 4`, yet for every
weight matrix `W`, `submodularityRatio (pruningObj A W) ∅ 2 = 1`. -/
theorem exists_matrix_not_tight_unequal_col_norm {M : Type*} [Fintype M] :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun j : Fin 2 ↦ if j = 0 then 1 else 2
    0 < sparseMinEigSq A 2 ∧
      sparseMinEigSq A 2 / sparseMaxEigSq A 1 = 1 / 4 ∧
        ∀ W : Matrix (Fin 2) M ℝ, submodularityRatio (pruningObj A W) ∅ 2 = 1 := by
  intro A
  have hAx : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖matVecLin A z‖ ^ 2 = (z 0) ^ 2 + 4 * (z 1) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    have h0 : matVecLin A z 0 = z 0 := by simp [A, Fin.sum_univ_two]
    have h1 : matVecLin A z 1 = 2 * z 1 := by simp [A, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    ring
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hmin2 : sparseMinEigSq A 2 = 1 := by
    apply le_antisymm
    · let z := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have hz_l0 : z.l0Norm ≤ 2 := by
        rw [EuclideanSpace.l0Norm_single_of_ne_zero 0 one_ne_zero]
        norm_num
      have hz_norm : ‖z‖ = 1 := by simp [z]
      have hle := sparseMinEigSq_mul_norm_sq_le A hz_l0
      have hAz : ‖matVecLin A z‖ ^ 2 = 1 := by rw [hAx]; simp [z]
      simpa [hz_norm, hAz] using hle
    · obtain ⟨z, hz, hz_eq⟩ :=
        exists_mem_sparseUnitSphere_eq_sparseMinEigSq A (m := 2) (by norm_num)
      rw [mem_sparseUnitSphere_iff] at hz
      have h1 : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by rw [← hnorm_sq, hz.1, one_pow]
      rw [← hz_eq, hAx]
      nlinarith [sq_nonneg (z 1)]
  have hmax1 : sparseMaxEigSq A 1 = 4 := by
    apply le_antisymm
    · obtain ⟨z, hz, hz_eq⟩ := exists_mem_sparseUnitSphere_eq_sparseMaxEigSq A (m := 1) le_rfl
      rw [mem_sparseUnitSphere_iff] at hz
      have h1 : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by rw [← hnorm_sq, hz.1, one_pow]
      rw [← hz_eq, hAx]
      nlinarith [sq_nonneg (z 0)]
    · let z := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hz_l0 : z.l0Norm ≤ 1 := by
        rw [EuclideanSpace.l0Norm_single_of_ne_zero 1 one_ne_zero]
      have hz_norm : ‖z‖ = 1 := by simp [z]
      have hle := norm_sq_le_sparseMaxEigSq_mul_norm_sq A (m := 1) le_rfl hz_l0
      have hAz : ‖matVecLin A z‖ ^ 2 = 4 := by rw [hAx]; simp [z]
      simpa [hz_norm, hAz] using hle
  have horth : ∀ i j : Fin 2, i ≠ j → ⟪colVec A i, colVec A j⟫_ℝ = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨by rw [hmin2]; exact zero_lt_one, by rw [hmin2, hmax1], fun W ↦ ?_⟩
  exact submodularityRatio_eq_one_of_pairwise_orth A W horth ∅ (by norm_num)

/-- Joint intended-domain non-vacuity witness: an explicit equal-norm, linearly independent,
non-orthogonal `3 × 3` matrix `A` with `k = 2` and optimal weight matrix `W` simultaneously
inhabiting strict weak submodularity (`0 < submodularityRatio < 1`) and exact tightness
(`submodularityRatio (pruningObj A W) ∅ 2 = sparseMinEigSq A 2 / sparseMaxEigSq A 1`). -/
theorem strict_weaklySubmodular_intended_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 1 else 0)
        else if j = 1 then (if i = 0 then 3 / 5 else if i = 1 then 4 / 5 else 0)
        else if i = 2 then 1 else 0
    (∀ j : Fin 3, ‖colVec A j‖ = 1) ∧
      0 < sparseMinEigSq A 2 ∧
        ∃ W : Matrix (Fin 3) (Fin 1) ℝ,
          submodularityRatio (pruningObj A W) ∅ 2 = sparseMinEigSq A 2 / sparseMaxEigSq A 1 ∧
            0 < submodularityRatio (pruningObj A W) ∅ 2 ∧
              submodularityRatio (pruningObj A W) ∅ 2 ≤ 2 / 5 ∧
                submodularityRatio (pruningObj A W) ∅ 2 < 1 := by
  intro A
  have hcol : ∀ j : Fin 3, ‖colVec A j‖ = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ i : Fin 3, ‖colVec A j i‖ ^ 2 = 1 := by
      fin_cases j <;> simp [Fin.sum_univ_three, A]
      norm_num
    rw [hs, Real.sqrt_one]
  have hli : ∀ S : Finset (Fin 3), S.card ≤ 2 →
      LinearIndependent ℝ (fun j : S ↦ colVec A j.1) := by
    intro S _
    rw [Fintype.linearIndependent_iff]
    intro g hg v
    let c : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun j ↦ if hj : j ∈ S then g ⟨j, hj⟩ else 0
    have hAc : matVecLin A c = 0 := by
      rw [matVecLin_apply_eq_sum, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_attach S (fun j ↦ c j • colVec A j), Finset.attach_eq_univ, ← hg]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [c, j.2]
      · intro j _ hj; simp [c, hj]
    have hc0 : matVecLin A c 0 = 0 := by rw [hAc]; rfl
    have hc1 : matVecLin A c 1 = 0 := by rw [hAc]; rfl
    have hc2 : matVecLin A c 2 = 0 := by rw [hAc]; rfl
    rw [matVecLin_apply_apply, Fin.sum_univ_three] at hc0 hc1 hc2
    simp only [A] at hc0 hc1 hc2
    have hs2 : c 2 = 0 := by simpa using hc2
    have hs1 : c 1 = 0 := by
      have h1 : (4 / 5 : ℝ) * c 1 = 0 := by simpa using hc1
      linarith
    have hs0 : c 0 = 0 := by
      have h0 : c 0 + (3 / 5 : ℝ) * c 1 = 0 := by simpa using hc0
      linarith
    rcases v with ⟨j, hjS⟩
    have hcj : c j = 0 := by fin_cases j <;> simp [hs0, hs1, hs2]
    simpa [c, hjS] using hcj
  have hpos : 0 < sparseMinEigSq A 2 :=
    (sparseMinEigSq_pos_iff_linearIndependent A (m := 2) (by norm_num)).mpr hli
  have hmax1 : sparseMaxEigSq A 1 = 1 := by
    simpa using sparseMaxEigSq_one_eq_sq_of_colVec_norm_eq A zero_le_one hcol
  have hmin_le : sparseMinEigSq A 2 ≤ 2 / 5 := by
    let z : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-(1 / Real.sqrt 2), 1 / Real.sqrt 2, 0]
    have hz_norm : ‖z‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hs : ∑ j : Fin 3, ‖z j‖ ^ 2 = 1 := by
        simp [z, Fin.sum_univ_three, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hs, Real.sqrt_one]
    have hz_l0 : z.l0Norm ≤ 2 := by
      rw [← card_vecSupp_eq_l0Norm]
      have hsub : vecSupp z ⊆ {0, 1} := by
        rw [vecSupp_subset_iff]
        intro j hj
        fin_cases j <;> simp_all [z]
      exact (Finset.card_le_card hsub).trans (by decide)
    have hAz : ‖matVecLin A z‖ ^ 2 = 2 / 5 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      have h0 : matVecLin A z 0 = -(1 / Real.sqrt 2) + (3 / 5) * (1 / Real.sqrt 2) := by
        simp [matVecLin_apply_apply, Fin.sum_univ_three, A, z]
      have h1 : matVecLin A z 1 = (4 / 5) * (1 / Real.sqrt 2) := by
        simp [matVecLin_apply_apply, Fin.sum_univ_three, A, z]
      have h2 : matVecLin A z 2 = 0 := by
        simp [matVecLin_apply_apply, Fin.sum_univ_three, A, z]
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [show (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) by
        rw [inv_pow, hsq2]; norm_num]
      norm_num
    have hle := sparseMinEigSq_mul_norm_sq_le A hz_l0
    simpa [hz_norm, hAz] using hle
  obtain ⟨W, hEq, hRatioPos⟩ :=
    exists_weights_submodularityRatio_eq (M := Fin 1) A hcol (by norm_num) hpos
  have hle_25 : submodularityRatio (pruningObj A W) ∅ 2 ≤ 2 / 5 := by
    rw [hEq, hmax1, div_one]
    exact hmin_le
  exact ⟨hcol, hpos, W, hEq, hRatioPos, hle_25, lt_of_le_of_lt hle_25 (by norm_num)⟩

end Papers.arxiv_2203_04940
