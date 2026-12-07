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

public import Papers.arxiv_2203_04940.ErrorBounds

/-!
# Counterexamples to Unadjusted Multilayer Error Displays

Concrete two-layer full-rank neural network counterexamples refuting the unadjusted sequential and
asymmetric multilayer error displays in `arXiv:2203.04940v1` under standard Lean axioms:

* **Orthogonal activation submodularity**: `colSpanProj_insert_of_orth` and
  `submodularityRatio_eq_one_of_orth` prove that pruning objectives with pairwise orthogonal
  activation columns are submodular (`submodularityRatio = 1`).
* **Sequential multilayer counterexamples**: `counterexample_globalError_seq_cleanAct` and
  `counterexample_globalError_seq` exhibit two-layer networks strictly violating both the literal
  `error-bounds.tex` (`net.cleanAct`) and `appendix-proofs.tex` (`net.seqAct`) sequential
  displays lacking the Cauchy–Schwarz depth factor `L`.
* **Asymmetric multilayer counterexample**: `counterexample_globalError_asym` exhibits a two-layer
  network with suffix Lipschitz constants `K = ![0, 1]` strictly violating the unadjusted asymmetric
  display under suffix Lipschitz hypotheses alone.

## Main declarations

* `Papers.arxiv_2203_04940.counterexample_globalError_seq_cleanAct`
* `Papers.arxiv_2203_04940.counterexample_globalError_seq`
* `Papers.arxiv_2203_04940.counterexample_globalError_asym`

## Source correspondence

* `error-bounds.tex` (, lines 29 and 31) and
  `appendix-proofs.tex` (, lines 266–284).

## Formalization Notes

* **Sequential multilayer bound (`arXiv:2203.04940v1`, `error-bounds.tex` line 29,
  `appendix-proofs.tex` lines 266–270)**: `counterexample_globalError_seq_cleanAct` and
  `counterexample_globalError_seq` demonstrate that omitting the Cauchy–Schwarz depth factor `L`
  renders both the `A^ℓ W^{ℓ+1}` (`error-bounds.tex`) and `B^ℓ W^{ℓ+1}` (`appendix-proofs.tex`)
  displayed inequalities false on `L = 2` networks.
* **Asymmetric multilayer bound (`arXiv:2203.04940v1`, `error-bounds.tex` line 31,
  `appendix-proofs.tex` lines 278–282)**: `counterexample_globalError_asym` demonstrates that
  assuming Lipschitz constants only for each suffix map `H_ℓ` without multiplicative transition
  factorization allows `‖H_0‖_Lip = 0` to drop the layer-`0` error contribution while the layer-`1`
  error remains nonzero.
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

private theorem exp_neg_half_lt : Real.exp (-(1 / 2 : ℝ)) < 11 / 16 := by
  have hexp : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  have h1 : (1 + (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, zero_add, div_one, mul_one] at h
    norm_num at h ⊢
    linarith
  have h2 : (16 / 11 : ℝ) < Real.exp (1 / 2 : ℝ) := by linarith
  rw [hexp, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private theorem sq_frobenius_norm_eq_sum_entries {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) :
    ‖A‖ ^ 2 = ∑ i : M, ∑ j : N, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, Finset.sum_comm]
  have hsq : ∀ j : N, ‖colVec A j‖ ^ 2 = ∑ i : M, ‖A i j‖ ^ 2 := fun j ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [colVec_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hsq]

/-- When columns of `A` are pairwise orthogonal, `colSpanProj A (insert i S) y` splits as
`colSpanProj A S y + colSpanProj A {i} y` for `i ∉ S`. -/
private theorem colSpanProj_insert_of_orth {N V : Type*} [Fintype N] [Fintype V]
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

/-- Submodularity ratio equals `1` whenever all columns of `A` are pairwise orthogonal. -/
private theorem submodularityRatio_eq_one_of_orth {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (horth : ∀ i j : V, i ≠ j → ⟪colVec A i, colVec A j⟫_ℝ = 0)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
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
    rw [colSpanProj_insert_of_orth A horth hiL]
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

private def twoLayerFin2Net (W0 W1 : Matrix (Fin 2) (Fin 2) ℝ)
    (σ0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    FeedforwardNet 2 (Fin 2) (fun _ ↦ Fin 2) ℝ where
  input := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  W := fun ℓ ↦ match ℓ with
    | ⟨0, _⟩ => W0
    | ⟨1, _⟩ => W1
  σ := fun ℓ ↦ match ℓ with
    | ⟨0, _⟩ => σ0
    | ⟨1, _⟩ => id
  head := fun Z ↦ Z 1 1

private theorem lipschitzWith_entry11_add (c : ℝ) :
    LipschitzWith 1 (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ c + Z 1 1) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro Z₁ Z₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)]
  rw [sq_abs, sq_frobenius_norm_eq_sum_entries]
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (Z₁ 0 0 - Z₂ 0 0), sq_nonneg (Z₁ 0 1 - Z₂ 0 1),
    sq_nonneg (Z₁ 1 0 - Z₂ 1 0)]

private theorem diag_greedyPrune_one_eq_zero (d₀ d₁ : ℝ) (hd : |d₁| < |d₀|) :
    greedyPrune (pruningObj (Matrix.diagonal ![d₀, d₁]) (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
      {0} := by
  let D := Matrix.diagonal ![d₀, d₁]
  let F := pruningObj D (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hF_eval : ∀ j : Fin 2, F {j} = if j = 0 then d₀ ^ 2 else d₁ ^ 2 := fun j ↦ by
    have hsingle : ∀ m : Fin 2,
        colSpanProj D {j} (colVec (D * 1) m) = if m = j then colVec D j else 0 := fun m ↦ by
      rw [Matrix.mul_one]
      by_cases hmj : m = j
      · subst hmj
        simp only [↓reduceIte]
        exact colSpanProj_eq_self_of_mem
          (colVec_mem_colSubspace _ (Finset.mem_singleton_self m))
      · simp only [hmj, ↓reduceIte]
        have hmin0 : IsSparseLSMinimizer D {j} (colVec D m) 0 := by
          rw [isSparseLSMinimizer_iff_normal_eq]
          refine ⟨fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
          rw [Finset.mem_singleton.mp hi, map_zero, zero_sub, inner_neg_right,
            PiLp.inner_apply, Fin.sum_univ_two]
          fin_cases j <;> fin_cases m <;> simp_all [D]
        simpa only [map_zero] using ((isSparseLSMinimizer_iff_proj.mp hmin0).2).symm
    rw [show F {j} = pruningObj D 1 {j} from rfl, pruningObj_eq_sum_proj_sq, Fin.sum_univ_two,
      hsingle 0, hsingle 1]
    fin_cases j <;> simp [D, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hlt : F (insert 1 ∅) < F (insert 0 ∅) := by
    change F {1} < F {0}
    rw [show F {0} = d₀ ^ 2 by simpa using hF_eval 0,
      show F {1} = d₁ ^ 2 by simpa using hF_eval 1, ← sq_abs d₀, ← sq_abs d₁]
    exact sq_lt_sq' (by linarith [abs_nonneg d₁]) hd
  have hstep : greedyPrune F 1 = greedyPoolStep (fun x S ↦ F (insert x S)) Finset.univ ∅ := by
    rw [greedyPrune_def, greedyPoolSet_def, greedyPoolSeq_succ, greedyPoolSeq_zero]
  obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep
    (score := fun x S ↦ F (insert x S)) (D := (Finset.univ : Finset (Fin 2))) (S := ∅)
    ⟨0, Finset.mem_univ 0⟩
  have hm0_eq : m = 0 := by
    fin_cases m
    · rfl
    · exact False.elim (lt_irrefl _ (hlt.trans_le (hm_max 0 (Finset.mem_univ 0))))
  rw [hstep, hm_eq, hm0_eq]
  rfl

private theorem diag_optWeights_zero (d₀ d₁ : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₀, d₁]
    colRestrict A {0} * optWeights A (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} =
      Matrix.diagonal ![d₀, 0] := by
  intro A
  have hcol : ∀ m : Fin 2, colSpanProj A {0} (colVec (A * 1) m) =
      if m = 0 then colVec A 0 else 0 := fun m ↦ by
    rw [Matrix.mul_one]
    fin_cases m
    · change colSpanProj A {0} (colVec A 0) = colVec A 0
      exact colSpanProj_eq_self_of_mem (colVec_mem_colSubspace A (Finset.mem_singleton_self 0))
    · change colSpanProj A {0} (colVec A 1) = 0
      have hmin0 : IsSparseLSMinimizer A {0} (colVec A 1) 0 := by
        rw [isSparseLSMinimizer_iff_normal_eq]
        refine ⟨fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
        rw [Finset.mem_singleton.mp hi, map_zero, zero_sub, inner_neg_right,
          PiLp.inner_apply, Fin.sum_univ_two]
        simp [A]
      simpa only [map_zero] using ((isSparseLSMinimizer_iff_proj.mp hmin0).2).symm
  ext i m
  rw [← colVec_apply (colRestrict A {0} * optWeights A 1 {0}) m i,
    colVec_colRestrict_mul_optWeights, hcol m]
  fin_cases i <;> fin_cases m <;> simp [A]

private theorem twoLayerFin2Net_layer0_greedy (d₀ d₁ : ℝ) (hd : |d₁| < |d₀|) (hd1 : d₁ ≠ 0)
    (σ0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (W1 : Matrix (Fin 2) (Fin 2) ℝ) :
    let net := twoLayerFin2Net (Matrix.diagonal ![d₀, d₁]) W1 σ0
    greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1 = {0} := by
  intro net
  have hact0 : net.seqAct ![1, 1] (0 : Fin 2).castSucc = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    FeedforwardNet.seqAct_zero net ![1, 1]
  have hobj_eq : pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0) =
      pruningObj (Matrix.diagonal ![d₀, d₁]) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext S
    rw [pruningObj_eq_sum_proj_sq, pruningObj_eq_sum_proj_sq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsub : colSubspace (net.seqAct ![1, 1] (0 : Fin 2).castSucc) S =
        colSubspace (Matrix.diagonal ![d₀, d₁]) S := by
      rw [hact0]
      apply le_antisymm
      · intro u hu
        rcases mem_colSubspace_iff.mp hu with ⟨x, hx, rfl⟩
        refine mem_colSubspace_iff.mpr
          ⟨WithLp.toLp 2 (fun j ↦ if j = 0 then x 0 / d₀ else x 1 / d₁), fun j hj ↦ ?_, ?_⟩
        · fin_cases j
          · change (if (0 : Fin 2) = 0 then x 0 / d₀ else x 1 / d₁) = 0
            simp only [↓reduceIte]; rw [hx 0 (by simpa using hj), zero_div]
          · change (if (1 : Fin 2) = 0 then x 0 / d₀ else x 1 / d₁) = 0
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hx 1 (by simpa using hj),
              zero_div]
        · have hd0 : d₀ ≠ 0 := by
            intro h0; subst h0; have := lt_of_le_of_lt (abs_nonneg d₁) hd; simp at this
          ext i; fin_cases i
          · simp [matVecLin_apply_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hd0]
          · simp [matVecLin_apply_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hd1]
      · intro u hu
        rcases mem_colSubspace_iff.mp hu with ⟨x, hx, rfl⟩
        refine mem_colSubspace_iff.mpr
          ⟨WithLp.toLp 2 (fun j ↦ if j = 0 then d₀ * x 0 else d₁ * x 1), fun j hj ↦ ?_, ?_⟩
        · fin_cases j
          · change (if (0 : Fin 2) = 0 then d₀ * x 0 else d₁ * x 1) = 0
            simp only [↓reduceIte]; rw [hx 0 (by simpa using hj), mul_zero]
          · change (if (1 : Fin 2) = 0 then d₀ * x 0 else d₁ * x 1) = 0
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hx 1 (by simpa using hj),
              mul_zero]
        · ext i; fin_cases i
          · simp [matVecLin_apply_apply, Fin.sum_univ_two]
          · simp [matVecLin_apply_apply, Fin.sum_univ_two]
    have hcol_eq : colVec (net.seqAct ![1, 1] (0 : Fin 2).castSucc * net.W 0) m =
        colVec (Matrix.diagonal ![d₀, d₁] * 1) m := by
      rw [hact0, Matrix.one_mul, Matrix.mul_one]
      rfl
    rw [colSpanProj_def, colSpanProj_def, hsub, hcol_eq]
  rw [hobj_eq]
  exact diag_greedyPrune_one_eq_zero d₀ d₁ hd

private theorem twoLayerFin2Net_layer0_opt (d₀ d₁ : ℝ) :
    colRestrict (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} *
      optWeights (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.diagonal ![d₀, d₁]) {0} =
        Matrix.diagonal ![d₀, 0] := by
  let W0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₀, d₁]
  have hAw : ∀ m : Fin 2, colVec ((1 : Matrix (Fin 2) (Fin 2) ℝ) * W0) m =
      if m = 0 then d₀ • colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      else d₁ • colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := fun m ↦ by
    ext i; fin_cases i <;> fin_cases m <;> simp [W0]
  have hp1 : colSpanProj (1 : Matrix (Fin 2) (Fin 2) ℝ) {0}
      (colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) = 0 := by
    have hmin0 : IsSparseLSMinimizer (1 : Matrix (Fin 2) (Fin 2) ℝ) {0}
        (colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) 0 := by
      rw [isSparseLSMinimizer_iff_normal_eq]
      refine ⟨fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
      rw [Finset.mem_singleton.mp hi, map_zero, zero_sub, inner_neg_right,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp
    simpa only [map_zero] using ((isSparseLSMinimizer_iff_proj.mp hmin0).2).symm
  ext i m
  rw [← colVec_apply (colRestrict (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} *
    optWeights (1 : Matrix (Fin 2) (Fin 2) ℝ) W0 {0}) m i,
    colVec_colRestrict_mul_optWeights, hAw m]
  fin_cases m
  · change (colSpanProj (1 : Matrix (Fin 2) (Fin 2) ℝ) {0}
        (d₀ • colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)) i =
      Matrix.diagonal ![d₀, 0] i 0
    rw [map_smul,
      colSpanProj_eq_self_of_mem (colVec_mem_colSubspace _ (Finset.mem_singleton_self 0))]
    fin_cases i <;> simp
  · change (colSpanProj (1 : Matrix (Fin 2) (Fin 2) ℝ) {0}
        (d₁ • colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)) i =
      Matrix.diagonal ![d₀, 0] i 1
    rw [map_smul, hp1, smul_zero]
    fin_cases i <;> simp

private theorem twoLayerFin2Net_suffixMap_one (W0 W1 : Matrix (Fin 2) (Fin 2) ℝ)
    (σ0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    LipschitzWith 1 ((twoLayerFin2Net W0 W1 σ0).suffixMap 1) := by
  let net := twoLayerFin2Net W0 W1 σ0
  have hcomp : net.suffixMap 1 = fun Z ↦ 0 + Z 1 1 := by
    ext Z
    rw [FeedforwardNet.suffixMap_def, show (1 : Fin 2).succ = Fin.last 2 from rfl,
      net.postActSuffix_last]
    simp [net, twoLayerFin2Net]
  change LipschitzWith 1 (net.suffixMap 1)
  rw [hcomp]
  exact lipschitzWith_entry11_add 0

/-- Counterexample refuting the literal sequential multilayer display without the Cauchy–Schwarz
depth factor `L` (`arXiv:2203.04940v1`, `error-bounds.tex` L29, written with unpruned activations
`‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2`) on an explicit `L = 2` full-rank linear/affine network
(`W_0 = diag(2, 1)`, `W_1 = I_2`, `σ_0(Z) = diag(1000 * (1 - Z_{1,1}), 100 + Z_{1,1})`,
`head(Z) = Z_{1,1}`) with `k = ![1, 1]` (`1 ≤ k ℓ < 2`) and Lipschitz constants `K = ![1, 1]`. -/
theorem counterexample_globalError_seq_cleanAct :
    ∃ (net : FeedforwardNet 2 (Fin 2) (fun _ ↦ Fin 2) ℝ)
      (k : Fin 2 → ℕ) (K : Fin 2 → NNReal),
      (∀ ℓ : Fin 2, 1 ≤ k ℓ ∧ k ℓ < 2) ∧
      (∀ ℓ : Fin 2, LipschitzWith (K ℓ) (net.suffixMap ℓ)) ∧
      (∑ ℓ : Fin 2,
        Real.exp (-submodularityRatio (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
          (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
          (Fintype.card (Fin 2)) * (k ℓ : ℝ) / (Fintype.card (Fin 2) : ℝ)) *
          (K ℓ : ℝ) ^ 2 * ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2) <
        ‖net.cleanOut - net.seqOut k‖ ^ 2 := by
  let W0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let σ0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Z ↦
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1000 * (1 - Z 1 1)
      else if i = 1 ∧ j = 1 then 100 + Z 1 1
      else 0
  let net := twoLayerFin2Net W0 1 σ0
  refine ⟨net, ![1, 1], ![1, 1], fun ℓ ↦ by fin_cases ℓ <;> decide, ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · have hcomp : net.suffixMap 0 = fun Z ↦ 100 + Z 1 1 := by
        ext Z
        rw [FeedforwardNet.suffixMap_def, show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl,
          net.postActSuffix_castSucc, show (1 : Fin 2).succ = Fin.last 2 from rfl,
          net.postActSuffix_last]
        simp [net, twoLayerFin2Net, σ0]
      change LipschitzWith 1 (net.suffixMap 0)
      rw [hcomp]
      exact lipschitzWith_entry11_add 100
    · exact twoLayerFin2Net_suffixMap_one W0 1 σ0
  · have hS0 : greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1 =
        {0} := twoLayerFin2Net_layer0_greedy 2 1 (by norm_num) one_ne_zero σ0 1
    have hact1_seq : net.seqAct ![1, 1] (1 : Fin 2).castSucc = Matrix.diagonal ![1000, 100] := by
      rw [show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, FeedforwardNet.seqAct_succ]
      change net.σ 0 (colRestrict (net.seqAct ![1, 1] (0 : Fin 2).castSucc)
          (greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1) *
          optWeights (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)
            (greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1)) =
        Matrix.diagonal ![1000, 100]
      rw [hS0, show net.seqAct ![1, 1] (0 : Fin 2).castSucc = 1 from
        FeedforwardNet.seqAct_zero net ![1, 1], show net.W 0 = W0 from rfl,
        twoLayerFin2Net_layer0_opt 2 1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [net, twoLayerFin2Net, σ0]
    have hact0_clean : net.cleanAct (0 : Fin 2).castSucc * net.W 0 =
        Matrix.diagonal ![2, 1] := by
      rw [show (0 : Fin 2).castSucc = 0 from rfl, FeedforwardNet.cleanAct_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [net, twoLayerFin2Net, W0]
    have hact1_clean : net.cleanAct (1 : Fin 2).castSucc * net.W 1 =
        Matrix.diagonal ![0, 101] := by
      rw [show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, FeedforwardNet.cleanAct_succ]
      change σ0 (net.cleanAct 0 * W0) * 1 = Matrix.diagonal ![0, 101]
      rw [FeedforwardNet.cleanAct_zero, show net.input = 1 from rfl, Matrix.one_mul, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ0, W0]; norm_num
    have hS1 : greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1 =
        {0} := by
      rw [hact1_seq]
      exact diag_greedyPrune_one_eq_zero 1000 100 (by norm_num)
    have hclean_out : net.cleanOut = 101 := by
      rw [FeedforwardNet.cleanOut_def, show Fin.last 2 = (1 : Fin 2).succ from rfl,
        FeedforwardNet.cleanAct_succ, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
        FeedforwardNet.cleanAct_succ]
      change net.head (id ((σ0 (net.cleanAct 0 * W0)) * 1)) = 101
      rw [FeedforwardNet.cleanAct_zero, show net.input = 1 from rfl, Matrix.one_mul, Matrix.mul_one]
      simp [net, twoLayerFin2Net, σ0, W0]
      norm_num
    have hseq_out : net.seqOut ![1, 1] = 0 := by
      rw [FeedforwardNet.seqOut_def, show Fin.last 2 = (1 : Fin 2).succ from rfl,
        FeedforwardNet.seqAct_succ]
      change net.head (id (colRestrict (net.seqAct ![1, 1] (1 : Fin 2).castSucc)
        (greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1) *
        optWeights (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)
          (greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1))) = 0
      rw [hS1, hact1_seq]
      change net.head (id (colRestrict (Matrix.diagonal ![1000, 100]) {0} *
        optWeights (Matrix.diagonal ![1000, 100]) 1 {0})) = 0
      rw [diag_optWeights_zero 1000 100]
      simp [net, twoLayerFin2Net]
    have hγ0 : submodularityRatio (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0))
        (greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1) 2 = 1 :=
      submodularityRatio_eq_one_of_orth _ _ (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [FeedforwardNet.seqAct_zero, net, twoLayerFin2Net,
          PiLp.inner_apply, Fin.sum_univ_two]) _ (by norm_num)
    have hγ1 : submodularityRatio (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1))
        (greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1) 2 = 1 :=
      submodularityRatio_eq_one_of_orth _ _ (fun i j hij ↦ by
        rw [hact1_seq]
        fin_cases i <;> fin_cases j <;> simp_all [PiLp.inner_apply, Fin.sum_univ_two]) _
        (by norm_num)
    have hnorm0 : ‖net.cleanAct (0 : Fin 2).castSucc * net.W 0‖ ^ 2 = 5 := by
      rw [hact0_clean, sq_frobenius_norm_eq_sum_entries]
      simp [Fin.sum_univ_two]
      norm_num
    have hnorm1 : ‖net.cleanAct (1 : Fin 2).castSucc * net.W 1‖ ^ 2 = 10201 := by
      rw [hact1_clean, sq_frobenius_norm_eq_sum_entries]
      simp [Fin.sum_univ_two]
      norm_num
    rw [Fin.sum_univ_two, hclean_out, hseq_out, sub_zero, Real.norm_eq_abs, sq_abs]
    simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fintype.card_fin, NNReal.coe_one, one_pow, mul_one]
    rw [hγ0, hγ1, hnorm0, hnorm1]
    have hexp_eq : (-1 * ((1 : ℕ) : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp_eq]
    have hexp_lt := exp_neg_half_lt
    nlinarith

/-- Counterexample refuting the sequential multilayer display from the appendix proof without the
Cauchy–Schwarz depth factor `L` (`arXiv:2203.04940v1`, `appendix-proofs.tex` L269, written with
`‖net.seqAct k ℓ.castSucc * net.W ℓ‖ ^ 2`) on an explicit `L = 2` full-rank linear network
(`W_0 = diag(12, 11)`, `W_1 = I_2`) with `k = ![1, 1]` (`1 ≤ k ℓ < 2`) and Lipschitz constants
`K = ![13, 1]`. -/
theorem counterexample_globalError_seq :
    ∃ (net : FeedforwardNet 2 (Fin 2) (fun _ ↦ Fin 2) ℝ)
      (k : Fin 2 → ℕ) (K : Fin 2 → NNReal),
      (∀ ℓ : Fin 2, 1 ≤ k ℓ ∧ k ℓ < 2) ∧
      (∀ ℓ : Fin 2, LipschitzWith (K ℓ) (net.suffixMap ℓ)) ∧
      (∑ ℓ : Fin 2,
        Real.exp (-submodularityRatio (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
          (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
          (Fintype.card (Fin 2)) * (k ℓ : ℝ) / (Fintype.card (Fin 2) : ℝ)) *
          (K ℓ : ℝ) ^ 2 * ‖net.seqAct k ℓ.castSucc * net.W ℓ‖ ^ 2) <
        ‖net.cleanOut - net.seqOut k‖ ^ 2 := by
  let W0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![12, 11]
  let σ0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Z ↦
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 6 * Z 0 0
      else if i = 1 ∧ j = 1 then 5 * Z 0 0 + 12 * Z 1 1
      else 0
  let net := twoLayerFin2Net W0 1 σ0
  refine ⟨net, ![1, 1], ![13, 1], fun ℓ ↦ by fin_cases ℓ <;> decide, ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · have hcomp : net.suffixMap 0 = fun Z ↦ 5 * Z 0 0 + 12 * Z 1 1 := by
        ext Z
        rw [FeedforwardNet.suffixMap_def, show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl,
          net.postActSuffix_castSucc, show (1 : Fin 2).succ = Fin.last 2 from rfl,
          net.postActSuffix_last]
        simp [net, twoLayerFin2Net, σ0]
      change LipschitzWith 13 (net.suffixMap 0)
      rw [hcomp, lipschitzWith_iff_dist_le_mul]
      intro Z₁ Z₂
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))]
      rw [sq_abs, mul_pow, sq_frobenius_norm_eq_sum_entries]
      simp only [Fin.sum_univ_two, Matrix.sub_apply, Real.norm_eq_abs, sq_abs]
      norm_num
      nlinarith [sq_nonneg (12 * (Z₁ 0 0 - Z₂ 0 0) - 5 * (Z₁ 1 1 - Z₂ 1 1))]
    · exact twoLayerFin2Net_suffixMap_one W0 1 σ0
  · have hS0 : greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1 =
        {0} := twoLayerFin2Net_layer0_greedy 12 11 (by norm_num) (by norm_num) σ0 1
    have hact1_seq : net.seqAct ![1, 1] (1 : Fin 2).castSucc = Matrix.diagonal ![72, 60] := by
      rw [show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, FeedforwardNet.seqAct_succ]
      change net.σ 0 (colRestrict (net.seqAct ![1, 1] (0 : Fin 2).castSucc)
          (greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1) *
          optWeights (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)
            (greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1)) =
        Matrix.diagonal ![72, 60]
      rw [hS0, show net.seqAct ![1, 1] (0 : Fin 2).castSucc = 1 from
        FeedforwardNet.seqAct_zero net ![1, 1], show net.W 0 = W0 from rfl,
        twoLayerFin2Net_layer0_opt 12 11]
      ext i j; fin_cases i <;> fin_cases j <;> simp [net, twoLayerFin2Net, σ0] <;> norm_num
    have hact0_seq : net.seqAct ![1, 1] (0 : Fin 2).castSucc * net.W 0 =
        Matrix.diagonal ![12, 11] := by
      rw [show (0 : Fin 2).castSucc = 0 from rfl, FeedforwardNet.seqAct_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [net, twoLayerFin2Net, W0]
    have hact1_mul : net.seqAct ![1, 1] (1 : Fin 2).castSucc * net.W 1 =
        Matrix.diagonal ![72, 60] := by
      rw [hact1_seq]
      exact Matrix.mul_one _
    have hS1 : greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1 =
        {0} := by
      rw [hact1_seq]
      exact diag_greedyPrune_one_eq_zero 72 60 (by norm_num)
    have hclean_out : net.cleanOut = 192 := by
      rw [FeedforwardNet.cleanOut_def, show Fin.last 2 = (1 : Fin 2).succ from rfl,
        FeedforwardNet.cleanAct_succ, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
        FeedforwardNet.cleanAct_succ]
      change net.head (id ((σ0 (net.cleanAct 0 * W0)) * 1)) = 192
      rw [FeedforwardNet.cleanAct_zero, show net.input = 1 from rfl, Matrix.one_mul, Matrix.mul_one]
      simp [net, twoLayerFin2Net, σ0, W0]
      norm_num
    have hseq_out : net.seqOut ![1, 1] = 0 := by
      rw [FeedforwardNet.seqOut_def, show Fin.last 2 = (1 : Fin 2).succ from rfl,
        FeedforwardNet.seqAct_succ]
      change net.head (id (colRestrict (net.seqAct ![1, 1] (1 : Fin 2).castSucc)
        (greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1) *
        optWeights (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)
          (greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1))) = 0
      rw [hS1, hact1_seq]
      change net.head (id (colRestrict (Matrix.diagonal ![72, 60]) {0} *
        optWeights (Matrix.diagonal ![72, 60]) 1 {0})) = 0
      rw [diag_optWeights_zero 72 60]
      simp [net, twoLayerFin2Net]
    have hγ0 : submodularityRatio (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0))
        (greedyPrune (pruningObj (net.seqAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1) 2 = 1 :=
      submodularityRatio_eq_one_of_orth _ _ (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [FeedforwardNet.seqAct_zero, net, twoLayerFin2Net,
          PiLp.inner_apply, Fin.sum_univ_two]) _ (by norm_num)
    have hγ1 : submodularityRatio (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1))
        (greedyPrune (pruningObj (net.seqAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1) 2 = 1 :=
      submodularityRatio_eq_one_of_orth _ _ (fun i j hij ↦ by
        rw [hact1_seq]
        fin_cases i <;> fin_cases j <;> simp_all [PiLp.inner_apply, Fin.sum_univ_two]) _
        (by norm_num)
    have hnorm0 : ‖net.seqAct ![1, 1] (0 : Fin 2).castSucc * net.W 0‖ ^ 2 = 265 := by
      rw [hact0_seq, sq_frobenius_norm_eq_sum_entries]
      simp [Fin.sum_univ_two]
      norm_num
    have hnorm1 : ‖net.seqAct ![1, 1] (1 : Fin 2).castSucc * net.W 1‖ ^ 2 = 8784 := by
      rw [hact1_mul, sq_frobenius_norm_eq_sum_entries]
      simp [Fin.sum_univ_two]
      norm_num
    rw [Fin.sum_univ_two, hclean_out, hseq_out, sub_zero, Real.norm_eq_abs, sq_abs]
    simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fintype.card_fin, NNReal.coe_ofNat, NNReal.coe_one, one_pow, mul_one]
    rw [hγ0, hγ1, hnorm0, hnorm1]
    have hexp_eq : (-1 * ((1 : ℕ) : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp_eq]
    have hexp_lt := exp_neg_half_lt
    nlinarith

/-- Counterexample refuting the unadjusted asymmetric multilayer display (`arXiv:2203.04940v1`,
`error-bounds.tex` L31) under suffix Lipschitz hypotheses alone when `K 0 = 0 < K 1 * K_step 0`
for an `L = 2` network whose first suffix map `H_0 = H_1 ∘ H_0^1` is constant (`1`). -/
theorem counterexample_globalError_asym :
    ∃ (net : FeedforwardNet 2 (Fin 2) (fun _ ↦ Fin 2) ℝ)
      (k : Fin 2 → ℕ) (K : Fin 2 → NNReal),
      (∀ ℓ : Fin 2, 1 ≤ k ℓ ∧ k ℓ < 2) ∧
      (∀ ℓ : Fin 2, LipschitzWith (K ℓ) (net.suffixMap ℓ)) ∧
      (∑ ℓ : Fin 2,
        (∏ r ∈ (Finset.univ : Finset (Fin 2)).filter (fun r ↦ ℓ < r),
          (1 - asymExpFactor net k r)) *
          asymExpFactor net k ℓ * (K ℓ : ℝ) ^ 2 *
          ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2) <
        ‖net.cleanOut - net.asymOut k‖ ^ 2 := by
  let W0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let W1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let σ0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Z ↦
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 10 * (1 - Z 1 1)
      else if i = 1 ∧ j = 0 then 1
      else 0
  let net := twoLayerFin2Net W0 W1 σ0
  refine ⟨net, ![1, 1], ![0, 1], fun ℓ ↦ by fin_cases ℓ <;> decide, ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · have hconst : net.suffixMap 0 = fun _ ↦ 1 := by
        ext Z
        rw [FeedforwardNet.suffixMap_def, show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl,
          net.postActSuffix_castSucc, show (1 : Fin 2).succ = Fin.last 2 from rfl,
          net.postActSuffix_last]
        simp [net, twoLayerFin2Net, W1, Matrix.mul_apply, σ0]
      change LipschitzWith 0 (net.suffixMap 0)
      rw [hconst]
      exact LipschitzWith.const' 1
    · exact twoLayerFin2Net_suffixMap_one W0 W1 σ0
  · have hclean_out : net.cleanOut = 1 := by
      rw [FeedforwardNet.cleanOut_def, show Fin.last 2 = (1 : Fin 2).succ from rfl,
        FeedforwardNet.cleanAct_succ, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
        FeedforwardNet.cleanAct_succ]
      change net.head (id ((σ0 (net.cleanAct 0 * W0)) * W1)) = 1
      rw [FeedforwardNet.cleanAct_zero, show net.input = 1 from rfl, Matrix.one_mul]
      simp [net, twoLayerFin2Net, W1, Matrix.mul_apply, σ0]
    have hact0_clean : net.cleanAct (0 : Fin 2).castSucc = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      FeedforwardNet.cleanAct_zero net
    have hact0_asym : net.asymAct ![1, 1] (0 : Fin 2).castSucc =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      FeedforwardNet.asymAct_zero net ![1, 1]
    have hS0 : greedyPrune
        (asymPruningObj (net.cleanAct (0 : Fin 2).castSucc)
          (net.asymAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1 = {0} := by
      rw [hact0_clean, hact0_asym, show net.W 0 = W0 from rfl]
      let F := asymPruningObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) W0
      have hF_eval : ∀ j : Fin 2, F {j} = if j = 0 then 4 else 1 := fun j ↦ by
        have hcol : ∀ m : Fin 2, colSpanProj (1 : Matrix (Fin 2) (Fin 2) ℝ) {j}
            (colVec ((1 : Matrix (Fin 2) (Fin 2) ℝ) * W0) m) =
            if m = j then colVec W0 j else 0 := fun m ↦ by
          rw [Matrix.one_mul]
          by_cases hmj : m = j
          · subst hmj
            simp only [↓reduceIte]
            have hmem : colVec W0 m ∈ colSubspace (1 : Matrix (Fin 2) (Fin 2) ℝ) {m} := by
              refine mem_colSubspace_iff.mpr ⟨(W0 m m) • EuclideanSpace.single m 1,
                fun i hi ↦ by simp [Finset.notMem_singleton.mp hi], ?_⟩
              ext r
              rw [map_smul, matVecLin_single, one_smul, PiLp.smul_apply, colVec_apply,
                colVec_apply, smul_eq_mul]
              fin_cases m <;> fin_cases r <;> simp [W0]
            exact colSpanProj_eq_self_of_mem hmem
          · simp only [hmj, ↓reduceIte]
            have hmin0 : IsSparseLSMinimizer (1 : Matrix (Fin 2) (Fin 2) ℝ) {j}
                (colVec W0 m) 0 := by
              rw [isSparseLSMinimizer_iff_normal_eq]
              refine ⟨fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
              rw [Finset.mem_singleton.mp hi, map_zero, zero_sub, inner_neg_right,
                PiLp.inner_apply, Fin.sum_univ_two]
              fin_cases j <;> fin_cases m <;> simp_all [W0]
            simpa only [map_zero] using ((isSparseLSMinimizer_iff_proj.mp hmin0).2).symm
        rw [show F {j} = asymPruningObj _ _ _ {j} from rfl, asymPruningObj_eq_sum_proj_sq,
          Fin.sum_univ_two, hcol 0, hcol 1]
        fin_cases j
        · simp [W0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
        · simp [W0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hlt : F (insert 1 ∅) < F (insert 0 ∅) := by
        change F {1} < F {0}
        rw [hF_eval 0, hF_eval 1]
        norm_num
      have hstep : greedyPrune F 1 =
          greedyPoolStep (fun x S ↦ F (insert x S)) Finset.univ ∅ := by
        rw [greedyPrune_def, greedyPoolSet_def, greedyPoolSeq_succ, greedyPoolSeq_zero]
      obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep
        (score := fun x S ↦ F (insert x S)) (D := (Finset.univ : Finset (Fin 2))) (S := ∅)
        ⟨0, Finset.mem_univ 0⟩
      have hm0 : m = 0 := by
        fin_cases m
        · rfl
        · exact False.elim (lt_irrefl _ (hlt.trans_le (hm_max 0 (Finset.mem_univ 0))))
      rw [hstep, hm_eq, hm0]
      rfl
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let B1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 10 else if i = 1 ∧ j = 0 then 1 else 0
    have hact1_clean : net.cleanAct (1 : Fin 2).castSucc = A1 := by
      have h1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [h1, FeedforwardNet.cleanAct_succ, hact0_clean, show net.W 0 = W0 from rfl,
        Matrix.one_mul]
      change σ0 W0 = A1
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ0, W0, A1]
    have hact1_asym : net.asymAct ![1, 1] (1 : Fin 2).castSucc = B1 := by
      have h1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [h1, FeedforwardNet.asymAct_succ]
      change net.σ 0 (colRestrict (net.asymAct ![1, 1] (0 : Fin 2).castSucc)
          (greedyPrune (asymPruningObj (net.cleanAct (0 : Fin 2).castSucc)
            (net.asymAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1) *
          asymOptWeights (net.cleanAct (0 : Fin 2).castSucc)
            (net.asymAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)
            (greedyPrune (asymPruningObj (net.cleanAct (0 : Fin 2).castSucc)
              (net.asymAct ![1, 1] (0 : Fin 2).castSucc) (net.W 0)) 1)) = B1
      rw [hS0, hact0_clean, hact0_asym, show net.W 0 = W0 from rfl]
      have hopt : colRestrict (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} *
          asymOptWeights (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 W0 {0} = Matrix.diagonal ![2, 0] := by
        have hmem0 : colVec W0 0 ∈ colSubspace (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} := by
          refine mem_colSubspace_iff.mpr ⟨(2 : ℝ) • EuclideanSpace.single 0 1,
            fun r hr ↦ by simp [Finset.notMem_singleton.mp hr], ?_⟩
          ext r; fin_cases r <;> simp [W0, matVecLin_single]
        have hp1 : colSpanProj (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} (colVec W0 1) = 0 := by
          have hmin0 : IsSparseLSMinimizer (1 : Matrix (Fin 2) (Fin 2) ℝ) {0}
              (colVec W0 1) 0 := by
            rw [isSparseLSMinimizer_iff_normal_eq]
            refine ⟨fun _ _ ↦ rfl, fun r hr ↦ ?_⟩
            rw [Finset.mem_singleton.mp hr, map_zero, zero_sub, inner_neg_right,
              PiLp.inner_apply, Fin.sum_univ_two]
            simp [W0]
          simpa only [map_zero] using ((isSparseLSMinimizer_iff_proj.mp hmin0).2).symm
        ext i m
        rw [← colVec_apply (colRestrict (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} *
          asymOptWeights (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 W0 {0}) m i,
          colVec_colRestrict_mul_asymOptWeights, Matrix.one_mul]
        fin_cases m
        · change (colSpanProj (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} (colVec W0 0)) i =
            Matrix.diagonal ![2, 0] i 0
          rw [colSpanProj_eq_self_of_mem hmem0]; fin_cases i <;> simp [W0]
        · change (colSpanProj (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} (colVec W0 1)) i =
            Matrix.diagonal ![2, 0] i 1
          rw [hp1]; fin_cases i <;> simp
      rw [hopt]
      change σ0 (Matrix.diagonal ![2, 0]) = B1
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ0, B1]
    have hA1W1 : A1 * W1 = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A1, W1, Matrix.mul_apply]
    have hproj1 : ∀ S : Finset (Fin 2), 0 ∉ S →
        colSubspace B1 S = ⊥ := fun S h0S ↦ by
      rw [eq_bot_iff]
      intro u hu
      rcases mem_colSubspace_iff.mp hu with ⟨x, hx, rfl⟩
      ext i
      rw [matVecLin_apply_apply, Fin.sum_univ_two, hx 0 h0S]
      fin_cases i <;> simp [B1]
    have hproj0 : colSpanProj B1 {0} (colVec (A1 * W1) 1) = (1 / 101 : ℝ) • colVec B1 0 := by
      have hmin : IsSparseLSMinimizer B1 {0} (colVec (A1 * W1) 1)
          ((1 / 101 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1) := by
        rw [isSparseLSMinimizer_iff_normal_eq]
        refine ⟨fun j (hj : j ∉ ({0} : Finset (Fin 2))) ↦ ?_, fun j hj ↦ ?_⟩
        · fin_cases j
          · exact absurd (Finset.mem_singleton_self 0) hj
          · simp
        · rw [Finset.mem_singleton.mp hj, map_smul, matVecLin_single, PiLp.inner_apply,
            Fin.sum_univ_two, hA1W1]
          simp [B1]
          norm_num
      have hproj := (isSparseLSMinimizer_iff_proj.mp hmin).2.symm
      rwa [map_smul, matVecLin_single, one_smul] at hproj
    have hproj0_0 : colSpanProj B1 {0} (colVec (A1 * W1) 0) = 0 := by
      have hc0 : colVec (A1 * W1) 0 = 0 := by ext i; fin_cases i <;> simp [hA1W1]
      rw [hc0, map_zero]
    have hsub01 : colSubspace B1 {0, 1} = colSubspace B1 {0} := by
      apply le_antisymm
      · intro u hu
        rcases mem_colSubspace_iff.mp hu with ⟨x, _, rfl⟩
        refine mem_colSubspace_iff.mpr ⟨(x 0) • EuclideanSpace.single 0 1,
          fun j hj ↦ by simp [Finset.notMem_singleton.mp hj], ?_⟩
        ext i; fin_cases i <;> simp [matVecLin_apply_apply, B1, mul_comm]
      · exact colSubspace_mono B1 (by decide)
    let F1 := asymPruningObj A1 B1 W1
    have hF1_0 : F1 {0} = 1 / 101 := by
      dsimp only [F1]
      rw [asymPruningObj_eq_sum_proj_sq, Fin.sum_univ_two, hproj0_0, norm_zero,
        zero_pow two_ne_zero, zero_add, hproj0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [B1]
      norm_num
    have hF1_1 : F1 {1} = 0 := by
      dsimp only [F1]
      rw [asymPruningObj_eq_sum_proj_sq]
      simp [colSpanProj_def, hproj1 {1} (by decide)]
    have hF1_01 : F1 {0, 1} = 1 / 101 := by
      dsimp only [F1]
      rw [asymPruningObj_eq_sum_proj_sq, colSpanProj_def, hsub01, ← colSpanProj_def,
        ← asymPruningObj_eq_sum_proj_sq]
      exact hF1_0
    have hF1_sub : TauCeti.IsSubmodular F1 := by
      rw [isSubmodular_iff_marginalReturn_antitone]
      intro S T hST i hi
      fin_cases i
      · have hiT : 0 ∉ T := hi
        have hiS : 0 ∉ S := fun h ↦ hiT (hST h)
        have hFS0 : F1 S = 0 := by
          dsimp only [F1]; rw [asymPruningObj_eq_sum_proj_sq]; simp [colSpanProj_def, hproj1 S hiS]
        have hFT0 : F1 T = 0 := by
          dsimp only [F1]; rw [asymPruningObj_eq_sum_proj_sq]; simp [colSpanProj_def, hproj1 T hiT]
        have hS_cases : insert 0 S = {0} ∨ insert 0 S = {0, 1} := by
          have : S = ∅ ∨ S = {1} := by
            by_cases h1 : (1 : Fin 2) ∈ S
            · right; ext x; fin_cases x <;> simp [hiS, h1]
            · left; ext x; fin_cases x <;> simp [hiS, h1]
          rcases this with rfl | rfl <;> simp
        have hT_cases : insert 0 T = {0} ∨ insert 0 T = {0, 1} := by
          have : T = ∅ ∨ T = {1} := by
            by_cases h1 : (1 : Fin 2) ∈ T
            · right; ext x; fin_cases x <;> simp [hiT, h1]
            · left; ext x; fin_cases x <;> simp [hiT, h1]
          rcases this with rfl | rfl <;> simp
        have hFiS : F1 (insert 0 S) = 1 / 101 := by
          rcases hS_cases with h | h <;> rw [h] <;> assumption
        have hFiT : F1 (insert 0 T) = 1 / 101 := by
          rcases hT_cases with h | h <;> rw [h] <;> assumption
        change marginalReturn F1 0 T ≤ marginalReturn F1 0 S
        rw [marginalReturn_def, marginalReturn_def, hFiS, hFS0, hFiT, hFT0]
      · have hiT : 1 ∉ T := hi
        have hiS : 1 ∉ S := fun h ↦ hiT (hST h)
        have hS_cases : S = ∅ ∨ S = {0} := by
          by_cases h0 : (0 : Fin 2) ∈ S
          · right; ext x; fin_cases x <;> simp [hiS, h0]
          · left; ext x; fin_cases x <;> simp [hiS, h0]
        have hT_cases : T = ∅ ∨ T = {0} := by
          by_cases h0 : (0 : Fin 2) ∈ T
          · right; ext x; fin_cases x <;> simp [hiT, h0]
          · left; ext x; fin_cases x <;> simp [hiT, h0]
        change marginalReturn F1 1 T ≤ marginalReturn F1 1 S
        rcases hS_cases with rfl | rfl <;> rcases hT_cases with rfl | rfl
        · simp [marginalReturn_def]
        · have h10 : insert (1 : Fin 2) {0} = ({0, 1} : Finset (Fin 2)) := by decide
          have h1e : insert (1 : Fin 2) ∅ = ({1} : Finset (Fin 2)) := rfl
          have hF1e : F1 ∅ = 0 := asymPruningObj_empty A1 B1 W1
          rw [marginalReturn_def, marginalReturn_def, h10, hF1_01, hF1_0, sub_self, h1e, hF1_1,
            hF1e, sub_zero]
        · exfalso; exact absurd (hST (Finset.mem_singleton_self 0)) (Finset.notMem_empty 0)
        · simp [marginalReturn_def]
    have hS1 : greedyPrune
        (asymPruningObj (net.cleanAct (1 : Fin 2).castSucc)
          (net.asymAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1 = {0} := by
      rw [hact1_clean, hact1_asym, show net.W 1 = W1 from rfl]
      change greedyPrune F1 1 = {0}
      have hlt : F1 (insert 1 ∅) < F1 (insert 0 ∅) := by
        change F1 {1} < F1 {0}; rw [hF1_0, hF1_1]; norm_num
      have hstep : greedyPrune F1 1 =
          greedyPoolStep (fun x S ↦ F1 (insert x S)) Finset.univ ∅ := by
        rw [greedyPrune_def, greedyPoolSet_def, greedyPoolSeq_succ, greedyPoolSeq_zero]
      obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep
        (score := fun x S ↦ F1 (insert x S)) (D := (Finset.univ : Finset (Fin 2))) (S := ∅)
        ⟨0, Finset.mem_univ 0⟩
      have hm0 : m = 0 := by
        fin_cases m
        · rfl
        · exact False.elim (lt_irrefl _ (hlt.trans_le (hm_max 0 (Finset.mem_univ 0))))
      rw [hstep, hm_eq, hm0]
      rfl
    have hγ1 : submodularityRatio
        (asymPruningObj (net.cleanAct (1 : Fin 2).castSucc)
          (net.asymAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1))
        (greedyPrune
          (asymPruningObj (net.cleanAct (1 : Fin 2).castSucc)
            (net.asymAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1) 2 = 1 := by
      rw [hact1_clean, hact1_asym, show net.W 1 = W1 from rfl]
      exact (monotone_asymPruningObj A1 B1 W1).submodularityRatio_eq_one_of_isSubmodular hF1_sub _
        (by norm_num)
    have hasym_out : net.asymOut ![1, 1] = 1 / 101 := by
      rw [FeedforwardNet.asymOut_def]
      have h2 : Fin.last 2 = (1 : Fin 2).succ := rfl
      rw [h2, FeedforwardNet.asymAct_succ]
      change net.head (id (colRestrict (net.asymAct ![1, 1] (1 : Fin 2).castSucc)
        (greedyPrune (asymPruningObj (net.cleanAct (1 : Fin 2).castSucc)
          (net.asymAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1) *
        asymOptWeights (net.cleanAct (1 : Fin 2).castSucc)
          (net.asymAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)
          (greedyPrune (asymPruningObj (net.cleanAct (1 : Fin 2).castSucc)
            (net.asymAct ![1, 1] (1 : Fin 2).castSucc) (net.W 1)) 1))) = 1 / 101
      rw [hS1, hact1_clean, hact1_asym, show net.W 1 = W1 from rfl]
      have h11 : (colRestrict B1 {0} * asymOptWeights A1 B1 W1 {0}) 1 1 = 1 / 101 := by
        rw [← colVec_apply (colRestrict B1 {0} * asymOptWeights A1 B1 W1 {0}) 1 1,
          colVec_colRestrict_mul_asymOptWeights, hproj0]
        simp [B1]
      simpa [net, twoLayerFin2Net] using h11
    have hnorm1 : ‖net.cleanAct (1 : Fin 2).castSucc * net.W 1‖ ^ 2 = 1 := by
      rw [hact1_clean, show net.W 1 = W1 from rfl, hA1W1, sq_frobenius_norm_eq_sum_entries]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    rw [Fin.sum_univ_two, hclean_out, hasym_out, asymExpFactor_def, asymExpFactor_def]
    simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fintype.card_fin, NNReal.coe_zero, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, one_pow, mul_one, zero_add]
    rw [hγ1, hnorm1, mul_one, Real.norm_eq_abs, sq_abs]
    have hfilter1 : (Finset.univ : Finset (Fin 2)).filter (fun r ↦ (1 : Fin 2) < r) = ∅ := by
      ext r; fin_cases r <;> decide
    have hnot1 : ¬((1 : Fin 2) < (1 : Fin 2)) := lt_irrefl _
    have hcard_one :
        ((Finset.univ : Finset (Fin 2)).filter (fun r ↦ (1 : Fin 2) < r)).card = 0 := by
      rw [hfilter1]; rfl
    rw [hfilter1, Finset.prod_empty, one_mul]
    change Real.exp (-1 * ((1 : ℕ) : ℝ) / (2 : ℝ)) < (1 - 1 / 101 : ℝ) ^ 2
    have hexp_eq : (-1 * ((1 : ℕ) : ℝ) / (2 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp_eq]
    have hexp_lt := exp_neg_half_lt
    nlinarith

end Papers.arxiv_2203_04940
