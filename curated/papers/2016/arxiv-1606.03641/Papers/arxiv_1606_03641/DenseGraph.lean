module

public import Papers.arxiv_1606_03641.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dense Iso-Connectivity Topologies, Fiedler Null-Space Condition, and Planar Arc Realization

This module formalizes Section 4.2 (dense four-agent parametric Laplacians, the shared Fiedler
eigenvector null-space condition, concrete iso-connectivity examples, and the planar equilateral-arc
realization) together with the Section 1 converse disproof (equal algebraic connectivity does not
imply isospectral graphs) of Rajdeep Dutta and Daniel Pack, *"Role of Iso-connectivity Topologies in
Multi-agent Interactions"* (`arXiv:1606.03641v1`).

## Main declarations

- **Shared Fiedler eigenvector and difference-Laplacian kernel**:
  `sub_smul_one_mulVec_eq_zero_iff`,
  `mulVec_sub_eq_zero_of_mulVec_eq`,
  `mulVec_sub_eq_zero_of_sub_smul_one`,
  `lapMatrix_sub_mulVec_eq_zero_of_shared_fiedler`,
  `mulVec_eq_of_sub_mulVec_eq_zero`,
  `algebraicConnectivity_eq_of_sub_mulVec_eq_zero`,
  `algebraicConnectivity_eq_of_sub_mulVec_eq_zero_of_le`,
  `lapMatrix_smul_weight`, `isGraphWeight_smul`,
  `algebraicConnectivity_smul_weight`,
  `ascLapSpectrum_smul_weight`,
  `trace_lapMatrix_eq_sum_ascLapSpectrum`,
  `ascLapSpectrum_eq_of_charpoly_eq`,
  `algebraicConnectivity_eq_of_charpoly_eq`.
- **Parametric four-agent family $L_4(\alpha, \beta)$ and exact spectrum**:
  `denseFourWeight`, `isGraphWeight_denseFourWeight`,
  `supportGraph_denseFourWeight_connected`, `denseFourLapMatrix`,
  `denseFourLapMatrix_eq_matrix`, `denseFour_charpoly`,
  `denseFourRadicand`, `denseFourRadicand_nonneg`,
  `denseFourEigenMinus`, `denseFourEigenPlus`,
  `denseFour_charpoly_factor`, `denseFour_ascLapSpectrum`,
  `denseFour_algebraicConnectivity`, `four_le_denseFourEigenMinus_iff`,
  `denseFour_algebraicConnectivity_eq_four_iff`,
  `denseFour_ascLapSpectrum_of_one_le`, `denseFourFiedlerVec`,
  `denseFourNegFiedlerVec`, `denseFourParamVecAlpha`,
  `denseFourParamVecBeta`, `denseFourLapMatrix_mulVec_one`,
  `denseFourLapMatrix_mulVec_fiedler`,
  `denseFourLapMatrix_mulVec_negFiedler`,
  `denseFourLapMatrix_mulVec_paramAlpha`,
  `denseFourLapMatrix_mulVec_paramBeta`,
  `denseFourEigen_quadratic_eq_zero`.
- **Counterexample for the compiled parameter inequality**:
  `denseFour_paramCond_counterexample`.
- **Concrete $L'_4$, $L''_4$, and Section 1 converse disproof**:
  `denseFourPrimeLapMatrix`, `denseFourDoublePrimeLapMatrix`,
  `denseFourPrimeLapMatrix_eq_ten_smul`,
  `denseFourDoublePrimeLapMatrix_eq_ten_smul`,
  `denseFourPrime_algebraicConnectivity`,
  `denseFourDoublePrime_algebraicConnectivity`,
  `denseFourDoublePrime_sub_prime_mulVec_negFiedler`,
  `denseFourPrime_ascLapSpectrum`,
  `denseFourDoublePrime_ascLapSpectrum`,
  `denseFourPrime_charpoly_ne_doublePrime`,
  `denseFourPrime_ascLapSpectrum_ne_doublePrime`,
  `exists_equal_algebraicConnectivity_not_isospectral`.
- **Planar `EuclideanSpace ℝ (Fin 2)` realization via `expCommWeight`**:
  `planarDenseArcConfig`, `planarDenseAlpha`,
  `planarDenseBeta`, `one_lt_planarDenseAlpha`,
  `one_lt_planarDenseBeta`, `stateAdjMatrix_planarDenseArcConfig`,
  `stateLapMatrix_planarDenseArcConfig`,
  `algebraicConnectivity_planarDenseArcConfig`,
  `stateLapMatrix_planarDenseArcConfig_mulVec_fiedler`,
  `stateLapMatrix_planarDenseArcConfig_sub_mulVec_fiedler`,
  `planarDenseArcConfig_witness_not_isospectral`.

## Source correspondence

Corresponds to `sijdm_rd.tex` (`arXiv:1606.03641v1`):
- Section 1, line 61 (isospectrality implies equal algebraic connectivity, converse fails):
  `algebraicConnectivity_eq_of_charpoly_eq`,
  `exists_equal_algebraicConnectivity_not_isospectral`,
  `planarDenseArcConfig_witness_not_isospectral`.
- Theorem 4.2 (Section 4.2, lines 375–391; Eqs. (27)–(30)):
  `sub_smul_one_mulVec_eq_zero_iff`,
  `mulVec_sub_eq_zero_of_mulVec_eq`,
  `mulVec_sub_eq_zero_of_sub_smul_one`,
  `lapMatrix_sub_mulVec_eq_zero_of_shared_fiedler`,
  `mulVec_eq_of_sub_mulVec_eq_zero`,
  `algebraicConnectivity_eq_of_sub_mulVec_eq_zero`.
- Section 4.2.1 (lines 396–415; Eqs. (31)–(32)):
  `denseFourWeight`, `denseFourLapMatrix`,
  `denseFourLapMatrix_eq_matrix`, `denseFour_charpoly`,
  `denseFourRadicand`, `denseFourEigenMinus`,
  `denseFourEigenPlus`, `denseFour_charpoly_factor`,
  `denseFour_ascLapSpectrum`, `denseFour_algebraicConnectivity`,
  `denseFourLapMatrix_mulVec_one`,
  `denseFourLapMatrix_mulVec_fiedler`,
  `denseFourLapMatrix_mulVec_paramAlpha`,
  `denseFourLapMatrix_mulVec_paramBeta`.
- Section 4.2.1 (lines 416–420; Eq. (33)):
  `four_le_denseFourEigenMinus_iff`,
  `denseFour_algebraicConnectivity_eq_four_iff`,
  `denseFour_paramCond_counterexample`.
- Section 4.2.1 (lines 421–488; $L'_4$, $L''_4$, and Figure 3 caption
  $\overline{31}=\overline{32}=\overline{34'}=\overline{34''}$):
  `denseFourPrimeLapMatrix`, `denseFourDoublePrimeLapMatrix`,
  `denseFourPrimeLapMatrix_eq_ten_smul`,
  `denseFourDoublePrimeLapMatrix_eq_ten_smul`,
  `denseFourPrime_algebraicConnectivity`,
  `denseFourDoublePrime_algebraicConnectivity`,
  `denseFourDoublePrime_sub_prime_mulVec_negFiedler`,
  `denseFourPrime_ascLapSpectrum`,
  `denseFourDoublePrime_ascLapSpectrum`,
  `planarDenseArcConfig`, `stateLapMatrix_planarDenseArcConfig`,
  `algebraicConnectivity_planarDenseArcConfig`,
  `planarDenseArcConfig_witness_not_isospectral`.

## Formalization notes

- In `sijdm_rd.tex` (`arXiv:1606.03641v1`), Eq. (33) (lines 416–420) states
  $2 + \alpha + \beta + \sqrt{1 - \alpha + \alpha^2 - \beta - \alpha\beta + \beta^2} > 4$ as the
  condition ensuring $\lambda_2 = 4$ for $L_4(\alpha, \beta)$. Because this places a plus sign
  before the radical, it constrains the larger quadratic eigenvalue `denseFourEigenPlus α β` rather
  than the smaller quadratic eigenvalue `denseFourEigenMinus α β`. For
  $(\alpha, \beta) = (5/8, 13/8)$ with $\alpha, \beta > 0$, Eq. (33) holds
  ($41/8 > 4$), yet $\lambda_- = 27/8 < 4$ so $\lambda_2 = 27/8 \ne 4$
  (`denseFour_paramCond_counterexample`). The sharp condition for
  $\lambda_2(L_4(\alpha, \beta)) = 4$ (for $\alpha, \beta \ge 0$) is
  $1 \le \alpha \wedge 1 \le \beta$ (`denseFour_algebraicConnectivity_eq_four_iff`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1606_03641

open WeightedGraph

/-! ### 1. Shared Fiedler Vectors, Difference-Laplacian Kernel, and Scaling -/

section SharedFiedler

/-- Equivalence between the shifted-matrix kernel equation `(L - lam • 1) *ᵥ v = 0` and the
eigenvector equation `L *ᵥ v = lam • v`. -/
theorem sub_smul_one_mulVec_eq_zero_iff {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (L : Matrix V V R) (v : V → R) (lam : R) :
    (L - lam • (1 : Matrix V V R)) *ᵥ v = 0 ↔ L *ᵥ v = lam • v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- If `L₁` and `L₂` share an eigenvalue `lam₂` with common eigenvector `vF`, then `vF` lies in
the null space of `L₂ - L₁`. -/
theorem mulVec_sub_eq_zero_of_mulVec_eq {V R : Type*} [Fintype V] [Ring R]
    {L₁ L₂ : Matrix V V R} {vF : V → R} {lam₂ : R}
    (h₁ : L₁ *ᵥ vF = lam₂ • vF) (h₂ : L₂ *ᵥ vF = lam₂ • vF) :
    (L₂ - L₁) *ᵥ vF = 0 := by
  rw [Matrix.sub_mulVec, h₂, h₁, sub_self]

/-- Shifted-kernel form of `mulVec_sub_eq_zero_of_mulVec_eq`: subtracting
`(L₁ - lam₂ • 1) *ᵥ vF = 0` from `(L₂ - lam₂ • 1) *ᵥ vF = 0` yields `(L₂ - L₁) *ᵥ vF = 0`. -/
theorem mulVec_sub_eq_zero_of_sub_smul_one {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {L₁ L₂ : Matrix V V R} {vF : V → R} {lam₂ : R}
    (h₁ : (L₁ - lam₂ • (1 : Matrix V V R)) *ᵥ vF = 0)
    (h₂ : (L₂ - lam₂ • (1 : Matrix V V R)) *ᵥ vF = 0) :
    (L₂ - L₁) *ᵥ vF = 0 :=
  mulVec_sub_eq_zero_of_mulVec_eq
    ((sub_smul_one_mulVec_eq_zero_iff L₁ vF lam₂).mp h₁)
    ((sub_smul_one_mulVec_eq_zero_iff L₂ vF lam₂).mp h₂)

/-- If two weighted graph Laplacians `lapMatrix w₁` and `lapMatrix w₂` share the same algebraic
connectivity and a common Fiedler eigenvector `vF`, then `vF` lies in the kernel of
`lapMatrix w₂ - lapMatrix w₁`. -/
theorem lapMatrix_sub_mulVec_eq_zero_of_shared_fiedler {V : Type*} [Fintype V] [DecidableEq V]
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hcard : 2 ≤ Fintype.card V) {vF : V → ℝ}
    (hlam : algebraicConnectivity w₁ hw₁ hcard = algebraicConnectivity w₂ hw₂ hcard)
    (h₁ : lapMatrix w₁ *ᵥ vF = algebraicConnectivity w₁ hw₁ hcard • vF)
    (h₂ : lapMatrix w₂ *ᵥ vF = algebraicConnectivity w₂ hw₂ hcard • vF) :
    (lapMatrix w₂ - lapMatrix w₁) *ᵥ vF = 0 :=
  mulVec_sub_eq_zero_of_mulVec_eq h₁ (by rw [hlam]; exact h₂)

/-- Converse eigenvector transfer across the difference kernel: if `L₁ *ᵥ vF = lam₂ • vF` and
`(L₂ - L₁) *ᵥ vF = 0`, then `L₂ *ᵥ vF = lam₂ • vF`. -/
theorem mulVec_eq_of_sub_mulVec_eq_zero {V R : Type*} [Fintype V] [Ring R]
    {L₁ L₂ : Matrix V V R} {vF : V → R} {lam₂ : R}
    (h₁ : L₁ *ᵥ vF = lam₂ • vF) (hdiff : (L₂ - L₁) *ᵥ vF = 0) :
    L₂ *ᵥ vF = lam₂ • vF := by
  rw [Matrix.sub_mulVec, sub_eq_zero] at hdiff
  rw [hdiff, h₁]

/-- Rayleigh preservation criterion for the difference-Laplacian kernel: if `vF` is a unit,
mean-zero Fiedler eigenvector of `w₁`, `(lapMatrix w₂ - lapMatrix w₁) *ᵥ vF = 0`, and the
Rayleigh quotient of `lapMatrix w₂` on every unit mean-zero vector is at least
`algebraicConnectivity w₁ hw₁.symm hcard`, then `w₂` has the same algebraic connectivity and
`vF` remains a Fiedler eigenvector of `w₂`. -/
theorem algebraicConnectivity_eq_of_sub_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {w₁ w₂ : V → V → ℝ} (hw₁ : IsGraphWeight w₁) (hw₂ : IsGraphWeight w₂)
    (hcard : 2 ≤ Fintype.card V) {vF : V → ℝ}
    (hv1 : vF ⬝ᵥ vF = 1) (hv0 : ∑ i : V, vF i = 0)
    (hvEig : lapMatrix w₁ *ᵥ vF = algebraicConnectivity w₁ hw₁.symm hcard • vF)
    (hdiff : (lapMatrix w₂ - lapMatrix w₁) *ᵥ vF = 0)
    (hray : ∀ u : V → ℝ, u ⬝ᵥ u = 1 → (∑ i : V, u i = 0) →
      algebraicConnectivity w₁ hw₁.symm hcard ≤ u ⬝ᵥ (lapMatrix w₂ *ᵥ u)) :
    algebraicConnectivity w₂ hw₂.symm hcard = algebraicConnectivity w₁ hw₁.symm hcard ∧
      lapMatrix w₂ *ᵥ vF = algebraicConnectivity w₂ hw₂.symm hcard • vF := by
  have hvEig2 : lapMatrix w₂ *ᵥ vF = algebraicConnectivity w₁ hw₁.symm hcard • vF :=
    mulVec_eq_of_sub_mulVec_eq_zero hvEig hdiff
  have hleast := isLeast_algebraicConnectivity hw₂ hcard
  have hle : algebraicConnectivity w₂ hw₂.symm hcard ≤ algebraicConnectivity w₁ hw₁.symm hcard :=
    hleast.2 ⟨vF, hv1, hv0, by rw [hvEig2, dotProduct_smul, smul_eq_mul, hv1, mul_one]⟩
  have hge : algebraicConnectivity w₁ hw₁.symm hcard ≤ algebraicConnectivity w₂ hw₂.symm hcard := by
    obtain ⟨u, hu1, hu0, hur⟩ := hleast.1
    rw [hur]
    exact hray u hu1 hu0
  have hlam : algebraicConnectivity w₂ hw₂.symm hcard = algebraicConnectivity w₁ hw₁.symm hcard :=
    le_antisymm hle hge
  refine ⟨hlam, ?_⟩
  rw [hlam]
  exact hvEig2

/-- Entrywise edge-weight monotonicity version of
`algebraicConnectivity_eq_of_sub_mulVec_eq_zero`: if `w₁ i j ≤ w₂ i j` pointwise
and `(lapMatrix w₂ - lapMatrix w₁) *ᵥ vF = 0` for a unit mean-zero Fiedler eigenvector `vF` of
`w₁`, then `w₂` preserves algebraic connectivity and shares `vF` as a Fiedler eigenvector. -/
theorem algebraicConnectivity_eq_of_sub_mulVec_eq_zero_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {w₁ w₂ : V → V → ℝ} (hw₁ : IsGraphWeight w₁) (hw₂ : IsGraphWeight w₂)
    (hcard : 2 ≤ Fintype.card V) (hle : ∀ i j, w₁ i j ≤ w₂ i j) {vF : V → ℝ}
    (hv1 : vF ⬝ᵥ vF = 1) (hv0 : ∑ i : V, vF i = 0)
    (hvEig : lapMatrix w₁ *ᵥ vF = algebraicConnectivity w₁ hw₁.symm hcard • vF)
    (hdiff : (lapMatrix w₂ - lapMatrix w₁) *ᵥ vF = 0) :
    algebraicConnectivity w₂ hw₂.symm hcard = algebraicConnectivity w₁ hw₁.symm hcard ∧
      lapMatrix w₂ *ᵥ vF = algebraicConnectivity w₂ hw₂.symm hcard • vF := by
  refine algebraicConnectivity_eq_of_sub_mulVec_eq_zero hw₁ hw₂ hcard hv1 hv0 hvEig hdiff
    fun u hu1 hu0 ↦ ?_
  have h1 : algebraicConnectivity w₁ hw₁.symm hcard ≤ u ⬝ᵥ (lapMatrix w₁ *ᵥ u) := by
    have hmul := algebraicConnectivity_mul_dotProduct_le hw₁ hcard hu0
    rwa [hu1, mul_one] at hmul
  have h12 : u ⬝ᵥ (lapMatrix w₁ *ᵥ u) ≤ u ⬝ᵥ (lapMatrix w₂ *ᵥ u) := by
    rw [dotProduct_lapMatrix_mulVec_eq_half_sum hw₁.symm,
      dotProduct_lapMatrix_mulVec_eq_half_sum hw₂.symm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (by norm_num)
    exact mul_le_mul_of_nonneg_right (hle i j) (sq_nonneg _)
  exact h1.trans h12

/-- Scaling a graph weight by `c : ℝ` scales `lapMatrix` by `c`. -/
theorem lapMatrix_smul_weight {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (w : V → V → ℝ) :
    lapMatrix (fun i j ↦ c * w i j) = c • lapMatrix w := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [lapMatrix_apply_self, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  · simp only [lapMatrix_apply_of_ne _ hij, Matrix.smul_apply, smul_eq_mul, mul_neg]

/-- Nonnegative scalar multiplication preserves `WeightedGraph.IsGraphWeight` on finite vertex sets.
-/
theorem isGraphWeight_smul {V : Type*} [Finite V] {c : ℝ} (hc : 0 ≤ c) {w : V → V → ℝ}
    (hw : IsGraphWeight w) :
    IsGraphWeight (fun i j ↦ c * w i j) := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ mul_nonneg hc (hw.nonneg i j),
    fun i j ↦ by rw [hw.symm i j],
    fun i ↦ by rw [hw.diag i, mul_zero]⟩

/-- Scaling a graph weight by `c ≥ 0` scales `algebraicConnectivity` by `c`. -/
theorem algebraicConnectivity_smul_weight {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 ≤ c) {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity (fun i j ↦ c * w i j)
        (fun i j ↦ by rw [hw.symm i j]) hcard =
      c * algebraicConnectivity w hw.symm hcard := by
  let w' : V → V → ℝ := fun i j ↦ c * w i j
  have hw' : IsGraphWeight w' := isGraphWeight_smul hc hw
  have hleast := isLeast_algebraicConnectivity hw hcard
  have hleast' := isLeast_algebraicConnectivity hw' hcard
  have hL' : lapMatrix w' = c • lapMatrix w := lapMatrix_smul_weight c w
  have hle : algebraicConnectivity w' hw'.symm hcard ≤
      c * algebraicConnectivity w hw.symm hcard := by
    obtain ⟨vF, hv1, hv0, _, hvray⟩ := exists_fiedler_eigenvector hw hcard
    refine hleast'.2 ⟨vF, hv1, hv0, ?_⟩
    rw [hL', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hvray]
  have hge : c * algebraicConnectivity w hw.symm hcard ≤
      algebraicConnectivity w' hw'.symm hcard := by
    obtain ⟨u, hu1, hu0, huray⟩ := hleast'.1
    have hlow : algebraicConnectivity w hw.symm hcard ≤ u ⬝ᵥ (lapMatrix w *ᵥ u) :=
      hleast.2 ⟨u, hu1, hu0, rfl⟩
    rw [huray, hL', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hlow hc
  exact le_antisymm hle hge

/-- Scaling symmetric weights by `c ≥ 0` scales the ascending Laplacian spectrum
`ascLapSpectrum` by `c`. -/
theorem ascLapSpectrum_smul_weight {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 ≤ c) (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (k : Fin (Fintype.card V)) :
    ascLapSpectrum (fun i j ↦ c * w i j) (fun i j ↦ by rw [hw i j]) k =
      c * ascLapSpectrum w hw k := by
  let hA := isHermitian_lapMatrix w hw
  let hB := isHermitian_lapMatrix (fun i j ↦ c * w i j) (fun i j ↦ by rw [hw i j])
  have hLB : lapMatrix (fun i j ↦ c * w i j) = c • lapMatrix w := lapMatrix_smul_weight c w
  have hchar : (lapMatrix (fun i j ↦ c * w i j)).charpoly =
      ∏ j : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (c * hA.eigenvalues₀ j)) := by
    have hsmul : lapMatrix (fun i j ↦ c * w i j) =
        (hA.eigenvectorUnitary : Matrix V V ℝ) *
          Matrix.diagonal (fun j ↦ c * hA.eigenvalues j) *
          star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
      rw [hLB]
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      rfl
    rw [hsmul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.charpoly_diagonal]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    exact Fintype.prod_equiv e.symm _ _ fun j ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
  have hroots : (lapMatrix (fun i j ↦ c * w i j)).charpoly.roots =
      Multiset.map (fun j : Fin (Fintype.card V) ↦ c * hA.eigenvalues₀ j) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (by
      rw [Finset.prod_ne_zero_iff]
      exact fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hanti : Antitone (fun j : Fin (Fintype.card V) ↦ c * hA.eigenvalues₀ j) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc
  have hsort : ((lapMatrix (fun i j ↦ c * w i j)).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn (fun j : Fin (Fintype.card V) ↦ c * hA.eigenvalues₀ j) := by
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      show (RCLike.re : ℝ → ℝ) ∘ (fun j ↦ c * hA.eigenvalues₀ j) =
        fun j ↦ c * hA.eigenvalues₀ j from rfl,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  have heig : hB.eigenvalues₀ = fun j : Fin (Fintype.card V) ↦ c * hA.eigenvalues₀ j :=
    List.ofFn_inj.mp (hB.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  simp only [ascLapSpectrum_apply]
  exact congrFun heig k.rev

/-- The trace of `lapMatrix w` equals the sum of its ascending Laplacian
eigenvalues `ascLapSpectrum w hw`. -/
theorem trace_lapMatrix_eq_sum_ascLapSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    (lapMatrix w).trace = ∑ k : Fin (Fintype.card V), ascLapSpectrum w hw k := by
  let hH := isHermitian_lapMatrix w hw
  rw [hH.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  calc ∑ i : V, hH.eigenvalues i
      = ∑ k : Fin (Fintype.card V), hH.eigenvalues₀ k :=
        (Fintype.sum_equiv e (fun k ↦ hH.eigenvalues₀ k) (fun i ↦ hH.eigenvalues i) fun k ↦ by
          simp [Matrix.IsHermitian.eigenvalues, e]).symm
    _ = ∑ k : Fin (Fintype.card V), ascLapSpectrum w hw k := by
        refine (Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_).symm
        simp [ascLapSpectrum_apply]

/-- Isospectral weighted graphs (sharing the same Laplacian characteristic polynomial) have the
same ascending Laplacian spectrum `ascLapSpectrum`. -/
theorem ascLapSpectrum_eq_of_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hchar : (lapMatrix w₁).charpoly = (lapMatrix w₂).charpoly) :
    ascLapSpectrum w₁ hw₁ = ascLapSpectrum w₂ hw₂ := by
  have heig : (isHermitian_lapMatrix w₁ hw₁).eigenvalues₀ =
      (isHermitian_lapMatrix w₂ hw₂).eigenvalues₀ := by
    apply List.ofFn_inj.mp
    rw [← (isHermitian_lapMatrix w₁ hw₁).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_lapMatrix w₂ hw₂).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  ext k
  simp [ascLapSpectrum_apply, heig]

/-- Isospectral weighted graphs have identical algebraic connectivity. -/
theorem algebraicConnectivity_eq_of_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hcard : 2 ≤ Fintype.card V) (hchar : (lapMatrix w₁).charpoly = (lapMatrix w₂).charpoly) :
    algebraicConnectivity w₁ hw₁ hcard = algebraicConnectivity w₂ hw₂ hcard := by
  rw [algebraicConnectivity_eq_ascLapSpectrum_one, algebraicConnectivity_eq_ascLapSpectrum_one,
    ascLapSpectrum_eq_of_charpoly_eq hw₁ hw₂ hchar]

end SharedFiedler

/-! ### 2. Parametric Four-Agent Family $L_4(\alpha, \beta)$ and Spectral Threshold -/

section DenseFourFamily

/-- Edge weight function for the parametric four-agent dense graph family parameterized by
`α, β : ℝ`: zero on the diagonal, `w(0, 3) = w(3, 0) = α`, `w(1, 3) = w(3, 1) = β`, and `1` on
all other off-diagonal pairs `(0, 1)`, `(0, 2)`, `(1, 2)`, `(2, 3)`. -/
def denseFourWeight (α β : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then α
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then β
  else 1

/-- Definitional unfolding of `denseFourWeight`. -/
lemma denseFourWeight_def (α β : ℝ) :
    denseFourWeight α β = fun i j : Fin 4 ↦
      if i = j then 0
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then α
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then β
      else 1 := rfl

@[simp, grind =] lemma denseFourWeight_self (α β : ℝ) (i : Fin 4) :
    denseFourWeight α β i i = 0 := by
  simp [denseFourWeight]

/-- Symmetry of `denseFourWeight`. -/
theorem denseFourWeight_symm (α β : ℝ) (i j : Fin 4) :
    denseFourWeight α β i j = denseFourWeight α β j i := by
  fin_cases i <;> fin_cases j <;> simp [denseFourWeight]

/-- For `0 ≤ α` and `0 ≤ β`, `denseFourWeight α β` is a valid graph weight. -/
theorem isGraphWeight_denseFourWeight {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsGraphWeight (denseFourWeight α β) := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, denseFourWeight_symm α β, denseFourWeight_self α β⟩
  fin_cases i <;> fin_cases j <;> simp [denseFourWeight, hα, hβ]

/-- For any `0 ≤ α` and `0 ≤ β`, the support graph of `denseFourWeight α β` is
connected (since vertex `2` has weight-`1` edges to `0`, `1`, and `3`). -/
theorem supportGraph_denseFourWeight_connected {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (supportGraph (denseFourWeight α β) (isGraphWeight_denseFourWeight hα hβ)).Connected := by
  have h02 :
      (supportGraph (denseFourWeight α β) (isGraphWeight_denseFourWeight hα hβ)).Adj 0 2 := by
    rw [supportGraph_adj]; simp [denseFourWeight]
  have h12 :
      (supportGraph (denseFourWeight α β) (isGraphWeight_denseFourWeight hα hβ)).Adj 1 2 := by
    rw [supportGraph_adj]; simp [denseFourWeight]
  have h32 :
      (supportGraph (denseFourWeight α β) (isGraphWeight_denseFourWeight hα hβ)).Adj 3 2 := by
    rw [supportGraph_adj]; simp [denseFourWeight]
  have hreach2 : ∀ v : Fin 4,
      (supportGraph (denseFourWeight α β) (isGraphWeight_denseFourWeight hα hβ)).Reachable v 2 := by
    intro v
    fin_cases v
    · exact h02.reachable
    · exact h12.reachable
    · exact SimpleGraph.Reachable.refl 2
    · exact h32.reachable
  exact ⟨fun u v ↦ (hreach2 u).trans (hreach2 v).symm⟩

/-- The parametric four-agent Laplacian matrix $L_4(\alpha, \beta)$. -/
noncomputable def denseFourLapMatrix (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  lapMatrix (denseFourWeight α β)

/-- Definitional unfolding of `denseFourLapMatrix`. -/
lemma denseFourLapMatrix_def (α β : ℝ) :
    denseFourLapMatrix α β = lapMatrix (denseFourWeight α β) := rfl

/-- Entrywise identification of `denseFourLapMatrix α β` with the explicit
$4 \times 4$ matrix in `L₄`. -/
theorem denseFourLapMatrix_eq_matrix (α β : ℝ) :
    denseFourLapMatrix α β =
      Matrix.of fun i j : Fin 4 ↦
        if i = 0 then
          if j = 0 then 2 + α else if j = 1 then -1 else if j = 2 then -1 else -α
        else if i = 1 then
          if j = 0 then -1 else if j = 1 then 2 + β else if j = 2 then -1 else -β
        else if i = 2 then
          if j = 0 then -1 else if j = 1 then -1 else if j = 2 then 3 else -1
        else
          if j = 0 then -α else if j = 1 then -β
          else if j = 2 then -1 else 1 + α + β := by
  ext i j
  rw [denseFourLapMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp [lapMatrix_apply_self, lapMatrix_apply_of_ne, denseFourWeight,
      Fin.sum_univ_four] <;> ring

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [pow_zero, pow_one, show (2 : ℕ) = 1 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl]
  ring

/-- Characteristic polynomial of `denseFourLapMatrix α β`. -/
theorem denseFour_charpoly (α β : ℝ) :
    (denseFourLapMatrix α β).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 4) *
        (Polynomial.X ^ 2 - Polynomial.C (4 + 2 * α + 2 * β) * Polynomial.X +
          Polynomial.C (3 + 5 * α + 5 * β + 3 * α * β)) := by
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Matrix.charmatrix_apply_eq,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, denseFourLapMatrix_eq_matrix]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  simp only [Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h02,
    Matrix.charmatrix_apply_ne _ _ _ h03, Fin.succAbove, Fin.lt_def]
  norm_num [Matrix.of_apply, map_add, map_mul, map_ofNat]
  ring

/-- The quadratic discriminant radicand $1 - \alpha + \alpha^2 - \beta - \alpha\beta + \beta^2$
appearing in the eigenvalues of `denseFourLapMatrix α β`. -/
def denseFourRadicand (α β : ℝ) : ℝ :=
  1 - α + α ^ 2 - β - α * β + β ^ 2

/-- Definitional unfolding of `denseFourRadicand`. -/
lemma denseFourRadicand_def (α β : ℝ) :
    denseFourRadicand α β = 1 - α + α ^ 2 - β - α * β + β ^ 2 := rfl

/-- Nonnegativity of `denseFourRadicand α β` for all `α, β : ℝ`, via the sum of
squares identity `2 * denseFourRadicand α β = (α - β)^2 + (α - 1)^2 + (β - 1)^2`. -/
theorem denseFourRadicand_nonneg (α β : ℝ) : 0 ≤ denseFourRadicand α β := by
  have hid : 2 * denseFourRadicand α β = (α - β) ^ 2 + (α - 1) ^ 2 + (β - 1) ^ 2 := by
    rw [denseFourRadicand_def]; ring
  nlinarith [sq_nonneg (α - β), sq_nonneg (α - 1), sq_nonneg (β - 1)]

/-- Smaller quadratic root $\lambda_-(\alpha, \beta) = 2 + \alpha + \beta -
\sqrt{\mathrm{denseFourRadicand}\ \alpha\ \beta}$ of `denseFourLapMatrix α β`. -/
noncomputable def denseFourEigenMinus (α β : ℝ) : ℝ :=
  2 + α + β - Real.sqrt (denseFourRadicand α β)

/-- Definitional unfolding of `denseFourEigenMinus`. -/
lemma denseFourEigenMinus_def (α β : ℝ) :
    denseFourEigenMinus α β = 2 + α + β - Real.sqrt (denseFourRadicand α β) := rfl

/-- Larger quadratic root $\lambda_+(\alpha, \beta) = 2 + \alpha + \beta +
\sqrt{\mathrm{denseFourRadicand}\ \alpha\ \beta}$ of `denseFourLapMatrix α β`. -/
noncomputable def denseFourEigenPlus (α β : ℝ) : ℝ :=
  2 + α + β + Real.sqrt (denseFourRadicand α β)

/-- Definitional unfolding of `denseFourEigenPlus`. -/
lemma denseFourEigenPlus_def (α β : ℝ) :
    denseFourEigenPlus α β = 2 + α + β + Real.sqrt (denseFourRadicand α β) := rfl

/-- Ordering between the two quadratic roots: `denseFourEigenMinus α β ≤ denseFourEigenPlus α β`. -/
theorem denseFourEigenMinus_le_denseFourEigenPlus (α β : ℝ) :
    denseFourEigenMinus α β ≤ denseFourEigenPlus α β := by
  rw [denseFourEigenMinus_def, denseFourEigenPlus_def]
  linarith [Real.sqrt_nonneg (denseFourRadicand α β)]

/-- For `0 ≤ α` and `0 ≤ β`, the smaller quadratic root `denseFourEigenMinus α β` is strictly
positive. -/
theorem denseFourEigenMinus_pos {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 < denseFourEigenMinus α β := by
  rw [denseFourEigenMinus_def]
  have hsq : Real.sqrt (denseFourRadicand α β) ^ 2 < (2 + α + β) ^ 2 := by
    rw [Real.sq_sqrt (denseFourRadicand_nonneg α β), denseFourRadicand_def]
    nlinarith [mul_nonneg hα hβ]
  have hlt : Real.sqrt (denseFourRadicand α β) < 2 + α + β := by
    nlinarith [Real.sqrt_nonneg (denseFourRadicand α β)]
  linarith

/-- Complete linear factorization of `(denseFourLapMatrix α β).charpoly`. -/
theorem denseFour_charpoly_factor (α β : ℝ) :
    (denseFourLapMatrix α β).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 4) *
        (Polynomial.X - Polynomial.C (denseFourEigenMinus α β)) *
        (Polynomial.X - Polynomial.C (denseFourEigenPlus α β)) := by
  have hsum : denseFourEigenMinus α β + denseFourEigenPlus α β = 4 + 2 * α + 2 * β := by
    rw [denseFourEigenMinus_def, denseFourEigenPlus_def]; ring
  have hprod : denseFourEigenMinus α β * denseFourEigenPlus α β =
      3 + 5 * α + 5 * β + 3 * α * β := by
    rw [denseFourEigenMinus_def, denseFourEigenPlus_def]
    have hsq : Real.sqrt (denseFourRadicand α β) ^ 2 = denseFourRadicand α β :=
      Real.sq_sqrt (denseFourRadicand_nonneg α β)
    calc (2 + α + β - Real.sqrt (denseFourRadicand α β)) *
          (2 + α + β + Real.sqrt (denseFourRadicand α β))
        = (2 + α + β) ^ 2 - Real.sqrt (denseFourRadicand α β) ^ 2 := by ring
      _ = (2 + α + β) ^ 2 - denseFourRadicand α β := by rw [hsq]
      _ = 3 + 5 * α + 5 * β + 3 * α * β := by rw [denseFourRadicand_def]; ring
  have hquad :
      Polynomial.X ^ 2 - Polynomial.C (4 + 2 * α + 2 * β) * Polynomial.X +
          Polynomial.C (3 + 5 * α + 5 * β + 3 * α * β) =
        (Polynomial.X - Polynomial.C (denseFourEigenMinus α β)) *
          (Polynomial.X - Polynomial.C (denseFourEigenPlus α β)) := by
    rw [← hsum, ← hprod]
    simp only [map_add, map_mul]
    ring
  rw [denseFour_charpoly, hquad]
  ring

private lemma denseFour_eigenvalues₀ {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (isHermitian_lapMatrix (denseFourWeight α β) (denseFourWeight_symm α β)).eigenvalues₀ =
      fun k : Fin (Fintype.card (Fin 4)) ↦
        if k.val = 0 then max 4 (denseFourEigenPlus α β)
        else if k.val = 1 then max (denseFourEigenMinus α β) (min 4 (denseFourEigenPlus α β))
        else if k.val = 2 then min 4 (denseFourEigenMinus α β)
        else 0 := by
  let hH := isHermitian_lapMatrix (denseFourWeight α β) (denseFourWeight_symm α β)
  set lamM := denseFourEigenMinus α β
  set lamP := denseFourEigenPlus α β
  have hm_pos : 0 < lamM := denseFourEigenMinus_pos hα hβ
  have hm_le_p : lamM ≤ lamP := denseFourEigenMinus_le_denseFourEigenPlus α β
  let lam : Fin (Fintype.card (Fin 4)) → ℝ := fun k ↦
    if k.val = 0 then max 4 lamP
    else if k.val = 1 then max lamM (min 4 lamP)
    else if k.val = 2 then min 4 lamM
    else 0
  have hlam_anti : Antitone lam := by
    intro i j hij
    have h01 : max lamM (min 4 lamP) ≤ max 4 lamP :=
      max_le (hm_le_p.trans (le_max_right 4 lamP))
        ((min_le_left 4 lamP).trans (le_max_left 4 lamP))
    have h12 : min 4 lamM ≤ max lamM (min 4 lamP) :=
      (min_le_right 4 lamM).trans (le_max_left lamM _)
    have h23 : (0 : ℝ) ≤ min 4 lamM := le_min (by norm_num) hm_pos.le
    have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    have hi4 : i.val < 4 := lt_of_lt_of_eq i.isLt hcard
    have hj4 : j.val < 4 := lt_of_lt_of_eq j.isLt hcard
    have hle : i.val ≤ j.val := hij
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with hi | hi | hi | hi <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with hj | hj | hj | hj <;>
      (try omega) <;>
      (dsimp [lam]; simp only [hi, hj]) <;>
      first
      | exact le_rfl
      | exact h01
      | exact h12
      | exact h23
      | exact h12.trans h01
      | exact h23.trans h12
      | exact h23.trans (h12.trans h01)
  have hroots : (denseFourLapMatrix α β).charpoly.roots =
      {0, 4, lamM, lamP} := by
    rw [denseFour_charpoly_factor]
    change (Polynomial.X * (Polynomial.X - Polynomial.C 4) *
      (Polynomial.X - Polynomial.C lamM) * (Polynomial.X - Polynomial.C lamP)).roots = _
    have hX0 : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
    have h4 : (Polynomial.X - Polynomial.C (4 : ℝ) : Polynomial ℝ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero 4
    have hM : (Polynomial.X - Polynomial.C lamM : Polynomial ℝ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero lamM
    have hP : (Polynomial.X - Polynomial.C lamP : Polynomial ℝ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero lamP
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hX0 h4) hM) hP),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hX0 h4) hM),
      Polynomial.roots_mul (mul_ne_zero hX0 h4),
      Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    rfl
  have hmult : ({0, 4, lamM, lamP} : Multiset ℝ) = Multiset.map lam Finset.univ.val := by
    have huniv : (Finset.univ.val : Multiset (Fin (Fintype.card (Fin 4)))) =
        0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0 := by decide
    have hl0 : lam 0 = max 4 lamP := by dsimp [lam]
    have hl1 : lam 1 = max lamM (min 4 lamP) := by dsimp [lam]
    have hl2 : lam 2 = min 4 lamM := by dsimp [lam]
    have hl3 : lam 3 = 0 := by dsimp [lam]
    rw [huniv, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_zero, hl0, hl1, hl2, hl3]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rcases le_or_gt 4 lamM with h4m | hm4
    · have h4p : 4 ≤ lamP := h4m.trans hm_le_p
      simp only [max_eq_right h4p, min_eq_left h4p, min_eq_left h4m, max_eq_left h4m]
      ac_rfl
    · rcases le_or_gt 4 lamP with h4p | hp4
      · simp only [max_eq_right h4p, min_eq_left h4p, max_eq_right hm4.le, min_eq_right hm4.le]
        ac_rfl
      · simp only [max_eq_left hp4.le, min_eq_right hp4.le, max_eq_right hm_le_p,
          min_eq_right hm4.le]
        ac_rfl
  have hsort : ((denseFourLapMatrix α β).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn lam := by
    rw [hroots, hmult, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      show (RCLike.re : ℝ → ℝ) ∘ lam = lam from rfl, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam_anti.sortedGE_ofFn
  exact List.ofFn_inj.mp (hH.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-- Exact ascending Laplacian spectrum `ascLapSpectrum` of
`denseFourWeight α β` for all `0 ≤ α` and `0 ≤ β`. -/
theorem denseFour_ascLapSpectrum {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (k : Fin 4) :
    ascLapSpectrum (denseFourWeight α β) (denseFourWeight_symm α β) k =
      if k = 0 then 0
      else if k = 1 then min 4 (denseFourEigenMinus α β)
      else if k = 2 then max (denseFourEigenMinus α β) (min 4 (denseFourEigenPlus α β))
      else max 4 (denseFourEigenPlus α β) := by
  have heig := denseFour_eigenvalues₀ hα hβ
  fin_cases k
  · change (isHermitian_lapMatrix (denseFourWeight α β) (denseFourWeight_symm α β)).eigenvalues₀
        (Fin.rev ⟨0, by decide⟩) = 0
    rw [heig]; simp [Fin.rev]
  · change (isHermitian_lapMatrix (denseFourWeight α β) (denseFourWeight_symm α β)).eigenvalues₀
        (Fin.rev ⟨1, by decide⟩) = min 4 (denseFourEigenMinus α β)
    rw [heig]; simp [Fin.rev]
  · change (isHermitian_lapMatrix (denseFourWeight α β) (denseFourWeight_symm α β)).eigenvalues₀
        (Fin.rev ⟨2, by decide⟩) = max (denseFourEigenMinus α β) (min 4 (denseFourEigenPlus α β))
    rw [heig]; simp [Fin.rev]
  · change (isHermitian_lapMatrix (denseFourWeight α β) (denseFourWeight_symm α β)).eigenvalues₀
        (Fin.rev ⟨3, by decide⟩) = max 4 (denseFourEigenPlus α β)
    rw [heig]; simp [Fin.rev]

/-- Exact algebraic connectivity formula for `denseFourWeight α β` when
`0 ≤ α` and `0 ≤ β`: $\lambda_2(L_4(\alpha, \beta)) = \min(4, \lambda_-(\alpha, \beta))$. -/
theorem denseFour_algebraicConnectivity {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    algebraicConnectivity (denseFourWeight α β) (denseFourWeight_symm α β) (by decide) =
      min 4 (denseFourEigenMinus α β) := by
  rw [algebraicConnectivity_eq_ascLapSpectrum_one]
  change ascLapSpectrum (denseFourWeight α β) (denseFourWeight_symm α β) (1 : Fin 4) =
    min 4 (denseFourEigenMinus α β)
  simpa using denseFour_ascLapSpectrum hα hβ 1

/-- Sharp quadratic-root threshold: `4 ≤ denseFourEigenMinus α β ↔ 1 ≤ α ∧ 1 ≤ β`. -/
theorem four_le_denseFourEigenMinus_iff (α β : ℝ) :
    4 ≤ denseFourEigenMinus α β ↔ 1 ≤ α ∧ 1 ≤ β := by
  rw [denseFourEigenMinus_def]
  constructor
  · intro h
    have hsqrt : Real.sqrt (denseFourRadicand α β) ≤ α + β - 2 := by linarith
    have h2 : 2 ≤ α + β := by linarith [Real.sqrt_nonneg (denseFourRadicand α β)]
    have hsq : denseFourRadicand α β ≤ (α + β - 2) ^ 2 := by
      rw [← Real.sqrt_le_left (by linarith)]
      exact hsqrt
    have hprod : 0 ≤ 3 * (α - 1) * (β - 1) := by
      have hid : (α + β - 2) ^ 2 - denseFourRadicand α β = 3 * (α - 1) * (β - 1) := by
        rw [denseFourRadicand_def]; ring
      linarith
    have hα : 1 ≤ α := by
      by_contra! hlt
      have hβle : β ≤ 1 := by nlinarith
      linarith
    have hβ : 1 ≤ β := by
      by_contra! hlt
      have hαle : α ≤ 1 := by nlinarith
      linarith
    exact ⟨hα, hβ⟩
  · rintro ⟨hα, hβ⟩
    have hnonneg : 0 ≤ α + β - 2 := by linarith
    have hsq : denseFourRadicand α β ≤ (α + β - 2) ^ 2 := by
      have hid : (α + β - 2) ^ 2 - denseFourRadicand α β = 3 * (α - 1) * (β - 1) := by
        rw [denseFourRadicand_def]; ring
      nlinarith [sub_nonneg.mpr hα, sub_nonneg.mpr hβ]
    have hsqrt : Real.sqrt (denseFourRadicand α β) ≤ α + β - 2 :=
      (Real.sqrt_le_left hnonneg).mpr hsq
    linarith

/-- Sharp algebraic connectivity characterization for `denseFourWeight α β`:
for `0 ≤ α` and `0 ≤ β`, $\lambda_2(L_4(\alpha, \beta)) = 4$ if and only if
$1 \le \alpha$ and $1 \le \beta$. -/
theorem denseFour_algebraicConnectivity_eq_four_iff {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    algebraicConnectivity (denseFourWeight α β) (denseFourWeight_symm α β) (by decide) = 4 ↔
      1 ≤ α ∧ 1 ≤ β := by
  rw [denseFour_algebraicConnectivity hα hβ, min_eq_left_iff,
    four_le_denseFourEigenMinus_iff]

/-- In the regime `1 ≤ α` and `1 ≤ β`, the ascending spectrum of
`denseFourWeight α β` is `(0, 4, λ₋, λ₊)`. -/
theorem denseFour_ascLapSpectrum_of_one_le {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (k : Fin 4) :
    ascLapSpectrum (denseFourWeight α β) (denseFourWeight_symm α β) k =
      if k = 0 then 0
      else if k = 1 then 4
      else if k = 2 then denseFourEigenMinus α β
      else denseFourEigenPlus α β := by
  have h4m : 4 ≤ denseFourEigenMinus α β := (four_le_denseFourEigenMinus_iff α β).mpr ⟨hα, hβ⟩
  have h4p : 4 ≤ denseFourEigenPlus α β :=
    h4m.trans (denseFourEigenMinus_le_denseFourEigenPlus α β)
  rw [denseFour_ascLapSpectrum (by linarith) (by linarith) k]
  fin_cases k <;> simp [min_eq_left h4m, min_eq_left h4p, max_eq_left h4m, max_eq_right h4p]

/-- Fixed Fiedler eigenvector `[1, 1, -3, 1]` of `denseFourLapMatrix α β`. -/
def denseFourFiedlerVec : Fin 4 → ℝ :=
  ![1, 1, -3, 1]

/-- Negated fixed Fiedler eigenvector `[-1, -1, 3, -1]` of
`denseFourLapMatrix α β`. -/
def denseFourNegFiedlerVec : Fin 4 → ℝ :=
  ![-1, -1, 3, -1]

/-- Parametric eigenvector `[α - 1, lam - 2 - 2 * α, 0, 3 + α - lam]` for quadratic roots `lam`
of `denseFourLapMatrix α β`. -/
def denseFourParamVecAlpha (α lam : ℝ) : Fin 4 → ℝ :=
  ![α - 1, lam - 2 - 2 * α, 0, 3 + α - lam]

/-- Symmetric parametric eigenvector `[lam - 2 - 2 * β, β - 1, 0, 3 + β - lam]` for quadratic
roots `lam` of `denseFourLapMatrix α β`. -/
def denseFourParamVecBeta (β lam : ℝ) : Fin 4 → ℝ :=
  ![lam - 2 - 2 * β, β - 1, 0, 3 + β - lam]

/-- Entry sum of `denseFourFiedlerVec` equals `0`. -/
lemma denseFourFiedlerVec_sum : ∑ i : Fin 4, denseFourFiedlerVec i = 0 := by
  simp [denseFourFiedlerVec, Fin.sum_univ_four]; norm_num

/-- Entry sum of `denseFourNegFiedlerVec` equals `0`. -/
lemma denseFourNegFiedlerVec_sum : ∑ i : Fin 4, denseFourNegFiedlerVec i = 0 := by
  simp [denseFourNegFiedlerVec, Fin.sum_univ_four]; norm_num

/-- Squared Euclidean norm of `denseFourFiedlerVec` equals `12`. -/
lemma denseFourFiedlerVec_dotProduct_self :
    denseFourFiedlerVec ⬝ᵥ denseFourFiedlerVec = 12 := by
  simp [denseFourFiedlerVec, dotProduct, Fin.sum_univ_four]; norm_num

/-- Squared Euclidean norm of `denseFourNegFiedlerVec` equals `12`. -/
lemma denseFourNegFiedlerVec_dotProduct_self :
    denseFourNegFiedlerVec ⬝ᵥ denseFourNegFiedlerVec = 12 := by
  simp [denseFourNegFiedlerVec, dotProduct, Fin.sum_univ_four]; norm_num

/-- The all-ones vector is an eigenvector of `denseFourLapMatrix α β` with
eigenvalue `0`. -/
theorem denseFourLapMatrix_mulVec_one (α β : ℝ) :
    denseFourLapMatrix α β *ᵥ (1 : Fin 4 → ℝ) = 0 :=
  lapMatrix_mulVec_one _

/-- `[1, 1, -3, 1]` is an eigenvector of `denseFourLapMatrix α β` with eigenvalue `4`
for all `α, β : ℝ`. -/
theorem denseFourLapMatrix_mulVec_fiedler (α β : ℝ) :
    denseFourLapMatrix α β *ᵥ denseFourFiedlerVec = (4 : ℝ) • denseFourFiedlerVec := by
  ext i
  rw [denseFourLapMatrix_eq_matrix]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, denseFourFiedlerVec] <;> ring

/-- `[-1, -1, 3, -1]` is an eigenvector of `denseFourLapMatrix α β` with eigenvalue
`4` for all `α, β : ℝ`. -/
theorem denseFourLapMatrix_mulVec_negFiedler (α β : ℝ) :
    denseFourLapMatrix α β *ᵥ denseFourNegFiedlerVec = (4 : ℝ) • denseFourNegFiedlerVec := by
  have heq : denseFourNegFiedlerVec = (-1 : ℝ) • denseFourFiedlerVec := by
    ext i; fin_cases i <;> simp [denseFourNegFiedlerVec, denseFourFiedlerVec]
  rw [heq, Matrix.mulVec_smul, denseFourLapMatrix_mulVec_fiedler, smul_comm]

/-- For every root `lam` of `λ^2 - (4 + 2α + 2β)λ + (3 + 5α + 5β + 3αβ)`,
`denseFourParamVecAlpha α lam` is a `lam`-eigenvector of `denseFourLapMatrix α β`. -/
theorem denseFourLapMatrix_mulVec_paramAlpha (α β lam : ℝ)
    (hroot : lam ^ 2 - (4 + 2 * α + 2 * β) * lam + (3 + 5 * α + 5 * β + 3 * α * β) = 0) :
    denseFourLapMatrix α β *ᵥ denseFourParamVecAlpha α lam =
      lam • denseFourParamVecAlpha α lam := by
  ext i
  rw [denseFourLapMatrix_eq_matrix]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, denseFourParamVecAlpha] <;>
    linarith

/-- Symmetric `β`-parametric eigenvector equation for `denseFourLapMatrix α β`. -/
theorem denseFourLapMatrix_mulVec_paramBeta (α β lam : ℝ)
    (hroot : lam ^ 2 - (4 + 2 * α + 2 * β) * lam + (3 + 5 * α + 5 * β + 3 * α * β) = 0) :
    denseFourLapMatrix α β *ᵥ denseFourParamVecBeta β lam =
      lam • denseFourParamVecBeta β lam := by
  ext i
  rw [denseFourLapMatrix_eq_matrix]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, denseFourParamVecBeta] <;>
    linarith

/-- Both `denseFourEigenMinus α β` and `denseFourEigenPlus α β` satisfy the quadratic factor of
`denseFour_charpoly`. -/
theorem denseFourEigen_quadratic_eq_zero (α β : ℝ) :
    (denseFourEigenMinus α β ^ 2 - (4 + 2 * α + 2 * β) * denseFourEigenMinus α β +
        (3 + 5 * α + 5 * β + 3 * α * β) = 0) ∧
      (denseFourEigenPlus α β ^ 2 - (4 + 2 * α + 2 * β) * denseFourEigenPlus α β +
        (3 + 5 * α + 5 * β + 3 * α * β) = 0) := by
  have hsq : Real.sqrt (denseFourRadicand α β) ^ 2 = denseFourRadicand α β :=
    Real.sq_sqrt (denseFourRadicand_nonneg α β)
  rw [denseFourRadicand_def] at hsq
  rw [denseFourEigenMinus_def, denseFourEigenPlus_def]
  constructor
  · calc (2 + α + β - Real.sqrt (denseFourRadicand α β)) ^ 2 -
          (4 + 2 * α + 2 * β) * (2 + α + β - Real.sqrt (denseFourRadicand α β)) +
          (3 + 5 * α + 5 * β + 3 * α * β)
        = Real.sqrt (denseFourRadicand α β) ^ 2 -
            (1 - α + α ^ 2 - β - α * β + β ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  · calc (2 + α + β + Real.sqrt (denseFourRadicand α β)) ^ 2 -
          (4 + 2 * α + 2 * β) * (2 + α + β + Real.sqrt (denseFourRadicand α β)) +
          (3 + 5 * α + 5 * β + 3 * α * β)
        = Real.sqrt (denseFourRadicand α β) ^ 2 -
            (1 - α + α ^ 2 - β - α * β + β ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr hsq

end DenseFourFamily

/-! ### 3. Counterexample to the Compiled Parameter Inequality -/

section ParamCondCounterexample

/-- Counterexample `(α, β) = (5 / 8, 13 / 8)` to the compiled parameter inequality
$2 + \alpha + \beta + \sqrt{1 - \alpha + \alpha^2 - \beta - \alpha\beta + \beta^2} > 4$:
both parameters are strictly positive, `denseFourWeight (5 / 8) (13 / 8)` is a connected graph
weight, and `denseFourEigenPlus (5 / 8) (13 / 8) = 41 / 8 > 4`, yet
`denseFourEigenMinus (5 / 8) (13 / 8) = 27 / 8 < 4`, so `algebraicConnectivity = 27 / 8 ≠ 4`. -/
theorem denseFour_paramCond_counterexample :
    0 < (5 / 8 : ℝ) ∧ 0 < (13 / 8 : ℝ) ∧
      IsGraphWeight (denseFourWeight (5 / 8) (13 / 8)) ∧
      (supportGraph (denseFourWeight (5 / 8) (13 / 8))
        (isGraphWeight_denseFourWeight (by norm_num) (by norm_num))).Connected ∧
      4 < 2 + (5 / 8 : ℝ) + (13 / 8 : ℝ) + Real.sqrt (denseFourRadicand (5 / 8) (13 / 8)) ∧
      denseFourEigenPlus (5 / 8) (13 / 8) = 41 / 8 ∧
      denseFourEigenMinus (5 / 8) (13 / 8) = 27 / 8 ∧
      algebraicConnectivity (denseFourWeight (5 / 8) (13 / 8))
          (denseFourWeight_symm (5 / 8) (13 / 8)) (by decide) = 27 / 8 ∧
      algebraicConnectivity (denseFourWeight (5 / 8) (13 / 8))
          (denseFourWeight_symm (5 / 8) (13 / 8)) (by decide) ≠ 4 := by
  have hrad : denseFourRadicand (5 / 8) (13 / 8) = (7 / 8) ^ 2 := by
    rw [denseFourRadicand_def]; norm_num
  have hsqrt : Real.sqrt (denseFourRadicand (5 / 8) (13 / 8)) = 7 / 8 := by
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hplus : denseFourEigenPlus (5 / 8) (13 / 8) = 41 / 8 := by
    rw [denseFourEigenPlus_def, hsqrt]; norm_num
  have hminus : denseFourEigenMinus (5 / 8) (13 / 8) = 27 / 8 := by
    rw [denseFourEigenMinus_def, hsqrt]; norm_num
  have halg : algebraicConnectivity (denseFourWeight (5 / 8) (13 / 8))
      (denseFourWeight_symm (5 / 8) (13 / 8)) (by decide) = 27 / 8 := by
    rw [denseFour_algebraicConnectivity (by norm_num) (by norm_num), hminus]
    norm_num
  refine ⟨by norm_num, by norm_num, isGraphWeight_denseFourWeight (by norm_num) (by norm_num),
    supportGraph_denseFourWeight_connected (by norm_num) (by norm_num), ?_, hplus, hminus, halg, ?_⟩
  · rw [hsqrt]; norm_num
  · rw [halg]; norm_num

end ParamCondCounterexample

/-! ### 4. Concrete $L'_4$, $L''_4$, and Section 1 Converse Disproof -/

section ConcreteExamples

/-- Concrete four-agent Laplacian $L'_4 = L_4(2, 3)$. -/
noncomputable def denseFourPrimeLapMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  denseFourLapMatrix 2 3

/-- Definitional unfolding of `denseFourPrimeLapMatrix`. -/
lemma denseFourPrimeLapMatrix_def :
    denseFourPrimeLapMatrix = denseFourLapMatrix 2 3 := rfl

/-- Concrete four-agent Laplacian $L''_4 = L_4(3, 4)$. -/
noncomputable def denseFourDoublePrimeLapMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  denseFourLapMatrix 3 4

/-- Definitional unfolding of `denseFourDoublePrimeLapMatrix`. -/
lemma denseFourDoublePrimeLapMatrix_def :
    denseFourDoublePrimeLapMatrix = denseFourLapMatrix 3 4 := rfl

/-- Rescaled $10 \times (\cdots)$ decompositions of `denseFourPrimeLapMatrix`. -/
theorem denseFourPrimeLapMatrix_eq_ten_smul :
    denseFourPrimeLapMatrix = (10 : ℝ) • ((0.1 : ℝ) • denseFourPrimeLapMatrix) ∧
      denseFourPrimeLapMatrix =
        (10 : ℝ) • Matrix.of fun i j : Fin 4 ↦
          if i = 0 then
            if j = 0 then (0.4 : ℝ) else if j = 1 then -0.1 else if j = 2 then -0.1 else -0.2
          else if i = 1 then
            if j = 0 then -0.1 else if j = 1 then 0.5 else if j = 2 then -0.1 else -0.3
          else if i = 2 then
            if j = 0 then -0.1 else if j = 1 then -0.1 else if j = 2 then 0.3 else -0.1
          else
            if j = 0 then -0.2 else if j = 1 then -0.3 else if j = 2 then -0.1 else 0.6 := by
  constructor
  · rw [smul_smul]; norm_num
  · ext i j
    rw [denseFourPrimeLapMatrix_def, denseFourLapMatrix_eq_matrix]
    fin_cases i <;> fin_cases j <;> norm_num

/-- Rescaled $10 \times (\cdots)$ decompositions of `denseFourDoublePrimeLapMatrix`.
-/
theorem denseFourDoublePrimeLapMatrix_eq_ten_smul :
    denseFourDoublePrimeLapMatrix = (10 : ℝ) • ((0.1 : ℝ) • denseFourDoublePrimeLapMatrix) ∧
      denseFourDoublePrimeLapMatrix =
        (10 : ℝ) • Matrix.of fun i j : Fin 4 ↦
          if i = 0 then
            if j = 0 then (0.5 : ℝ) else if j = 1 then -0.1 else if j = 2 then -0.1 else -0.3
          else if i = 1 then
            if j = 0 then -0.1 else if j = 1 then 0.6 else if j = 2 then -0.1 else -0.4
          else if i = 2 then
            if j = 0 then -0.1 else if j = 1 then -0.1 else if j = 2 then 0.3 else -0.1
          else
            if j = 0 then -0.3 else if j = 1 then -0.4 else if j = 2 then -0.1 else 0.8 := by
  constructor
  · rw [smul_smul]; norm_num
  · ext i j
    rw [denseFourDoublePrimeLapMatrix_def, denseFourLapMatrix_eq_matrix]
    fin_cases i <;> fin_cases j <;> norm_num

/-- Algebraic connectivity of `L'₄` (`α = 2, β = 3`) equals `4`. -/
theorem denseFourPrime_algebraicConnectivity :
    algebraicConnectivity (denseFourWeight 2 3) (denseFourWeight_symm 2 3) (by decide) = 4 :=
  (denseFour_algebraicConnectivity_eq_four_iff (by norm_num) (by norm_num)).mpr
    ⟨by norm_num, by norm_num⟩

/-- Algebraic connectivity of `L''₄` (`α = 3, β = 4`) equals `4`. -/
theorem denseFourDoublePrime_algebraicConnectivity :
    algebraicConnectivity (denseFourWeight 3 4) (denseFourWeight_symm 3 4) (by decide) = 4 :=
  (denseFour_algebraicConnectivity_eq_four_iff (by norm_num) (by norm_num)).mpr
    ⟨by norm_num, by norm_num⟩

/-- The common Fiedler eigenvector `[-1, -1, 3, -1]` lies in the null space of `L''₄ - L'₄`. -/
theorem denseFourDoublePrime_sub_prime_mulVec_negFiedler :
    (denseFourDoublePrimeLapMatrix - denseFourPrimeLapMatrix) *ᵥ denseFourNegFiedlerVec = 0 :=
  mulVec_sub_eq_zero_of_mulVec_eq
    (denseFourLapMatrix_mulVec_negFiedler 2 3)
    (denseFourLapMatrix_mulVec_negFiedler 3 4)

/-- Exact ascending Laplacian spectrum `(0, 4, 7 - √3, 7 + √3)` of `L'₄` (`α = 2, β = 3`). -/
theorem denseFourPrime_ascLapSpectrum (k : Fin 4) :
    ascLapSpectrum (denseFourWeight 2 3) (denseFourWeight_symm 2 3) k =
      if k = 0 then 0
      else if k = 1 then 4
      else if k = 2 then 7 - Real.sqrt 3
      else 7 + Real.sqrt 3 := by
  have hrad : denseFourRadicand 2 3 = 3 := by rw [denseFourRadicand_def]; norm_num
  have hminus : denseFourEigenMinus 2 3 = 7 - Real.sqrt 3 := by
    rw [denseFourEigenMinus_def, hrad]; ring
  have hplus : denseFourEigenPlus 2 3 = 7 + Real.sqrt 3 := by
    rw [denseFourEigenPlus_def, hrad]; ring
  rw [denseFour_ascLapSpectrum_of_one_le (by norm_num) (by norm_num) k, hminus, hplus]

/-- Exact ascending Laplacian spectrum `(0, 4, 9 - √7, 9 + √7)` of `L''₄` (`α = 3, β = 4`). -/
theorem denseFourDoublePrime_ascLapSpectrum (k : Fin 4) :
    ascLapSpectrum (denseFourWeight 3 4) (denseFourWeight_symm 3 4) k =
      if k = 0 then 0
      else if k = 1 then 4
      else if k = 2 then 9 - Real.sqrt 7
      else 9 + Real.sqrt 7 := by
  have hrad : denseFourRadicand 3 4 = 7 := by rw [denseFourRadicand_def]; norm_num
  have hminus : denseFourEigenMinus 3 4 = 9 - Real.sqrt 7 := by
    rw [denseFourEigenMinus_def, hrad]; ring
  have hplus : denseFourEigenPlus 3 4 = 9 + Real.sqrt 7 := by
    rw [denseFourEigenPlus_def, hrad]; ring
  rw [denseFour_ascLapSpectrum_of_one_le (by norm_num) (by norm_num) k, hminus, hplus]

/-- `L'₄` and `L''₄` have distinct characteristic polynomials. -/
theorem denseFourPrime_charpoly_ne_doublePrime :
    denseFourPrimeLapMatrix.charpoly ≠ denseFourDoublePrimeLapMatrix.charpoly := by
  intro h
  have hev := congrArg (Polynomial.eval (1 : ℝ)) h
  rw [denseFourPrimeLapMatrix_def, denseFourDoublePrimeLapMatrix_def,
    denseFour_charpoly, denseFour_charpoly] at hev
  norm_num at hev

/-- `L'₄` and `L''₄` have distinct ascending Laplacian spectra. -/
theorem denseFourPrime_ascLapSpectrum_ne_doublePrime :
    ascLapSpectrum (denseFourWeight 2 3) (denseFourWeight_symm 2 3) ≠
      ascLapSpectrum (denseFourWeight 3 4) (denseFourWeight_symm 3 4) := by
  intro h
  exact denseFourPrime_charpoly_ne_doublePrime (by
    have htr : denseFourPrimeLapMatrix.trace = denseFourDoublePrimeLapMatrix.trace := by
      rw [denseFourPrimeLapMatrix_def, denseFourDoublePrimeLapMatrix_def,
        denseFourLapMatrix_def, denseFourLapMatrix_def,
        trace_lapMatrix_eq_sum_ascLapSpectrum _ (denseFourWeight_symm 2 3),
        trace_lapMatrix_eq_sum_ascLapSpectrum _ (denseFourWeight_symm 3 4), h]
    rw [denseFourPrimeLapMatrix_def, denseFourDoublePrimeLapMatrix_def,
      denseFourLapMatrix_eq_matrix, denseFourLapMatrix_eq_matrix] at htr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at htr
    linarith)

/-- Disproof of the converse to isospectrality preserving algebraic connectivity: there exist
connected four-agent weighted graphs with equal algebraic connectivity (`4`) whose Laplacian
characteristic polynomials and ascending spectra differ. -/
theorem exists_equal_algebraicConnectivity_not_isospectral :
    ∃ (w₁ w₂ : Fin 4 → Fin 4 → ℝ) (hw₁ : IsGraphWeight w₁) (hw₂ : IsGraphWeight w₂),
      (supportGraph w₁ hw₁).Connected ∧ (supportGraph w₂ hw₂).Connected ∧
        algebraicConnectivity w₁ hw₁.symm (by decide) =
          algebraicConnectivity w₂ hw₂.symm (by decide) ∧
        (lapMatrix w₁).charpoly ≠ (lapMatrix w₂).charpoly ∧
        ascLapSpectrum w₁ hw₁.symm ≠ ascLapSpectrum w₂ hw₂.symm :=
  ⟨denseFourWeight 2 3, denseFourWeight 3 4,
    isGraphWeight_denseFourWeight (by norm_num) (by norm_num),
    isGraphWeight_denseFourWeight (by norm_num) (by norm_num),
    supportGraph_denseFourWeight_connected (by norm_num) (by norm_num),
    supportGraph_denseFourWeight_connected (by norm_num) (by norm_num),
    denseFourPrime_algebraicConnectivity.trans denseFourDoublePrime_algebraicConnectivity.symm,
    denseFourPrime_charpoly_ne_doublePrime,
    denseFourPrime_ascLapSpectrum_ne_doublePrime⟩

end ConcreteExamples

/-! ### 5. Planar `EuclideanSpace ℝ (Fin 2)` Realization via `expCommWeight` -/

section PlanarRealization

/-- Planar four-agent configuration placing agents `0, 1, 2` at an equilateral triangle of side
`d₀` (`2 ↦ (0, 0)`, `0 ↦ (d₀, 0)`, `1 ↦ (d₀ / 2, d₀ √3 / 2)`) and mobile agent `3` on the
circle of radius `d₀` centered at agent `2` at angle `θ`: `(d₀ cos θ, d₀ sin θ)`. -/
noncomputable def planarDenseArcConfig (d₀ θ : ℝ) (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then WithLp.toLp 2 ![d₀, 0]
  else if i = 1 then WithLp.toLp 2 ![d₀ / 2, d₀ * Real.sqrt 3 / 2]
  else if i = 2 then 0
  else WithLp.toLp 2 ![d₀ * Real.cos θ, d₀ * Real.sin θ]

/-- Definitional unfolding of `planarDenseArcConfig`. -/
lemma planarDenseArcConfig_def (d₀ θ : ℝ) :
    planarDenseArcConfig d₀ θ = fun i : Fin 4 ↦
      if i = 0 then WithLp.toLp 2 ![d₀, 0]
      else if i = 1 then WithLp.toLp 2 ![d₀ / 2, d₀ * Real.sqrt 3 / 2]
      else if i = 2 then 0
      else WithLp.toLp 2 ![d₀ * Real.cos θ, d₀ * Real.sin θ] := rfl

@[simp, grind =] lemma planarDenseArcConfig_zero (d₀ θ : ℝ) :
    planarDenseArcConfig d₀ θ 0 = WithLp.toLp 2 ![d₀, 0] := by
  simp [planarDenseArcConfig]

@[simp, grind =] lemma planarDenseArcConfig_one (d₀ θ : ℝ) :
    planarDenseArcConfig d₀ θ 1 = WithLp.toLp 2 ![d₀ / 2, d₀ * Real.sqrt 3 / 2] := by
  simp [planarDenseArcConfig]

@[simp, grind =] lemma planarDenseArcConfig_two (d₀ θ : ℝ) :
    planarDenseArcConfig d₀ θ 2 = 0 := by
  simp [planarDenseArcConfig]

@[simp, grind =] lemma planarDenseArcConfig_three (d₀ θ : ℝ) :
    planarDenseArcConfig d₀ θ 3 = WithLp.toLp 2 ![d₀ * Real.cos θ, d₀ * Real.sin θ] := by
  simp [planarDenseArcConfig]

/-- Weight ratio $\alpha(\theta) = \exp((\sigma / R) d_0 (1 - \sqrt{2 - 2\cos\theta}))$ on the
link `(0, 3)` in `planarDenseArcConfig`. -/
noncomputable def planarDenseAlpha (σ R d₀ θ : ℝ) : ℝ :=
  Real.exp ((σ / R) * d₀ * (1 - Real.sqrt (2 - 2 * Real.cos θ)))

/-- Definitional unfolding of `planarDenseAlpha`. -/
lemma planarDenseAlpha_def (σ R d₀ θ : ℝ) :
    planarDenseAlpha σ R d₀ θ =
      Real.exp ((σ / R) * d₀ * (1 - Real.sqrt (2 - 2 * Real.cos θ))) := rfl

/-- Weight ratio $\beta(\theta) = \exp((\sigma / R) d_0 (1 - \sqrt{2 - 2\cos(\pi/3 - \theta)}))$
on the link `(1, 3)` in `planarDenseArcConfig`. -/
noncomputable def planarDenseBeta (σ R d₀ θ : ℝ) : ℝ :=
  Real.exp ((σ / R) * d₀ * (1 - Real.sqrt (2 - 2 * Real.cos (Real.pi / 3 - θ))))

/-- Definitional unfolding of `planarDenseBeta`. -/
lemma planarDenseBeta_def (σ R d₀ θ : ℝ) :
    planarDenseBeta σ R d₀ θ =
      Real.exp ((σ / R) * d₀ * (1 - Real.sqrt (2 - 2 * Real.cos (Real.pi / 3 - θ)))) := rfl

private lemma norm_sub_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (x - y)), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_planarDenseArcConfig_zero_two {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (θ : ℝ) :
    ‖planarDenseArcConfig d₀ θ 0 - planarDenseArcConfig d₀ θ 2‖ = d₀ := by
  rw [norm_sub_fin_two]
  simp only [planarDenseArcConfig_zero, planarDenseArcConfig_two, PiLp.zero_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq hd₀

private lemma norm_planarDenseArcConfig_one_two {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (θ : ℝ) :
    ‖planarDenseArcConfig d₀ θ 1 - planarDenseArcConfig d₀ θ 2‖ = d₀ := by
  rw [norm_sub_fin_two]
  simp only [planarDenseArcConfig_one, planarDenseArcConfig_two, PiLp.zero_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  have hid : (d₀ / 2) ^ 2 + (d₀ * Real.sqrt 3 / 2) ^ 2 = d₀ ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (d₀ / 2) ^ 2 + (d₀ * Real.sqrt 3 / 2) ^ 2
        = d₀ ^ 2 * (1 + Real.sqrt 3 ^ 2) / 4 := by ring
      _ = d₀ ^ 2 := by rw [h3]; ring
  rw [hid]
  exact Real.sqrt_sq hd₀

private lemma norm_planarDenseArcConfig_zero_one {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (θ : ℝ) :
    ‖planarDenseArcConfig d₀ θ 0 - planarDenseArcConfig d₀ θ 1‖ = d₀ := by
  rw [norm_sub_fin_two]
  simp only [planarDenseArcConfig_zero, planarDenseArcConfig_one, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid : (d₀ - d₀ / 2) ^ 2 + (0 - d₀ * Real.sqrt 3 / 2) ^ 2 = d₀ ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (d₀ - d₀ / 2) ^ 2 + (0 - d₀ * Real.sqrt 3 / 2) ^ 2
        = d₀ ^ 2 * (1 + Real.sqrt 3 ^ 2) / 4 := by ring
      _ = d₀ ^ 2 := by rw [h3]; ring
  rw [hid]
  exact Real.sqrt_sq hd₀

private lemma norm_planarDenseArcConfig_two_three {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (θ : ℝ) :
    ‖planarDenseArcConfig d₀ θ 2 - planarDenseArcConfig d₀ θ 3‖ = d₀ := by
  rw [norm_sub_fin_two]
  simp only [planarDenseArcConfig_two, planarDenseArcConfig_three, PiLp.zero_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq]
  have hid : (d₀ * Real.cos θ) ^ 2 + (d₀ * Real.sin θ) ^ 2 = d₀ ^ 2 := by
    calc (d₀ * Real.cos θ) ^ 2 + (d₀ * Real.sin θ) ^ 2
        = d₀ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = d₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hid]
  exact Real.sqrt_sq hd₀

private lemma norm_planarDenseArcConfig_zero_three {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (θ : ℝ) :
    ‖planarDenseArcConfig d₀ θ 0 - planarDenseArcConfig d₀ θ 3‖ =
      d₀ * Real.sqrt (2 - 2 * Real.cos θ) := by
  rw [norm_sub_fin_two]
  simp only [planarDenseArcConfig_zero, planarDenseArcConfig_three, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid : (d₀ - d₀ * Real.cos θ) ^ 2 + (0 - d₀ * Real.sin θ) ^ 2 =
      d₀ ^ 2 * (2 - 2 * Real.cos θ) := by
    calc (d₀ - d₀ * Real.cos θ) ^ 2 + (0 - d₀ * Real.sin θ) ^ 2
        = d₀ ^ 2 * (1 - 2 * Real.cos θ + (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      _ = d₀ ^ 2 * (2 - 2 * Real.cos θ) := by rw [Real.cos_sq_add_sin_sq]; ring
  rw [hid, Real.sqrt_mul (sq_nonneg d₀), Real.sqrt_sq hd₀]

private lemma norm_planarDenseArcConfig_one_three {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (θ : ℝ) :
    ‖planarDenseArcConfig d₀ θ 1 - planarDenseArcConfig d₀ θ 3‖ =
      d₀ * Real.sqrt (2 - 2 * Real.cos (Real.pi / 3 - θ)) := by
  rw [norm_sub_fin_two]
  simp only [planarDenseArcConfig_one, planarDenseArcConfig_three, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcos : Real.cos (Real.pi / 3 - θ) =
      (1 / 2) * Real.cos θ + (Real.sqrt 3 / 2) * Real.sin θ := by
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hid : (d₀ / 2 - d₀ * Real.cos θ) ^ 2 + (d₀ * Real.sqrt 3 / 2 - d₀ * Real.sin θ) ^ 2 =
      d₀ ^ 2 * (2 - 2 * Real.cos (Real.pi / 3 - θ)) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (d₀ / 2 - d₀ * Real.cos θ) ^ 2 + (d₀ * Real.sqrt 3 / 2 - d₀ * Real.sin θ) ^ 2
        = d₀ ^ 2 * ((1 + Real.sqrt 3 ^ 2) / 4 + (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
            (Real.cos θ + Real.sqrt 3 * Real.sin θ)) := by ring
      _ = d₀ ^ 2 * (2 - 2 * ((1 / 2) * Real.cos θ + (Real.sqrt 3 / 2) * Real.sin θ)) := by
          rw [h3, Real.cos_sq_add_sin_sq]; ring
      _ = d₀ ^ 2 * (2 - 2 * Real.cos (Real.pi / 3 - θ)) := by rw [← hcos]
  rw [hid, Real.sqrt_mul (sq_nonneg d₀), Real.sqrt_sq hd₀]

private lemma sqrt_two_sub_two_cos_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 3)) :
    Real.sqrt (2 - 2 * Real.cos t) ∈ Set.Ioo 0 1 := by
  have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_gt : 1 / 2 < Real.cos t := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le.trans hpi⟩
      ⟨(by linarith [Real.pi_pos] : 0 ≤ Real.pi / 3), hpi⟩ ht.2
  have hcos_lt : Real.cos t < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2.le.trans hpi⟩ ht.1
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  rw [Real.sqrt_lt' one_pos]
  linarith

/-- For `0 < σ`, `0 < R`, `0 < d₀`, and `θ ∈ (0, π / 3)`, `1 < planarDenseAlpha σ R d₀ θ`. -/
theorem one_lt_planarDenseAlpha {σ R d₀ θ : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hd₀ : 0 < d₀)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) :
    1 < planarDenseAlpha σ R d₀ θ := by
  rw [planarDenseAlpha_def, Real.one_lt_exp_iff]
  have hlt := (sqrt_two_sub_two_cos_mem_Ioo hθ).2
  exact mul_pos (mul_pos (div_pos hσ hR) hd₀) (sub_pos.mpr hlt)

/-- For `0 < σ`, `0 < R`, `0 < d₀`, and `θ ∈ (0, π / 3)`, `1 < planarDenseBeta σ R d₀ θ`. -/
theorem one_lt_planarDenseBeta {σ R d₀ θ : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hd₀ : 0 < d₀)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) :
    1 < planarDenseBeta σ R d₀ θ := by
  rw [planarDenseBeta_def, Real.one_lt_exp_iff]
  have hθ' : Real.pi / 3 - θ ∈ Set.Ioo 0 (Real.pi / 3) := ⟨sub_pos.mpr hθ.2, by linarith [hθ.1]⟩
  have hlt := (sqrt_two_sub_two_cos_mem_Ioo hθ').2
  exact mul_pos (mul_pos (div_pos hσ hR) hd₀) (sub_pos.mpr hlt)

private lemma fin_four_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Exact entrywise identification of `stateAdjMatrix σ R (planarDenseArcConfig d₀ θ)` as a
scalar multiple of `denseFourWeight (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ)`. -/
theorem stateAdjMatrix_planarDenseArcConfig (σ R : ℝ) {d₀ θ : ℝ} (hd₀ : 0 ≤ d₀) (hdR : d₀ ≤ R)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) (i j : Fin 4) :
    stateAdjMatrix σ R (planarDenseArcConfig d₀ θ) i j =
      expCommWeight σ R d₀ *
        denseFourWeight (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ) i j := by
  have hrad1 := sqrt_two_sub_two_cos_mem_Ioo hθ
  have hθ' : Real.pi / 3 - θ ∈ Set.Ioo 0 (Real.pi / 3) := ⟨sub_pos.mpr hθ.2, by linarith [hθ.1]⟩
  have hrad2 := sqrt_two_sub_two_cos_mem_Ioo hθ'
  have hd03 : d₀ * Real.sqrt (2 - 2 * Real.cos θ) ≤ R :=
    (mul_le_of_le_one_right hd₀ hrad1.2.le).trans hdR
  have hd13 : d₀ * Real.sqrt (2 - 2 * Real.cos (Real.pi / 3 - θ)) ≤ R :=
    (mul_le_of_le_one_right hd₀ hrad2.2.le).trans hdR
  have h03 : expCommWeight σ R (d₀ * Real.sqrt (2 - 2 * Real.cos θ)) =
      expCommWeight σ R d₀ * planarDenseAlpha σ R d₀ θ := by
    rw [expCommWeight_of_le hd03, expCommWeight_of_le hdR, planarDenseAlpha_def, ← Real.exp_add]
    congr 1; ring
  have h13 : expCommWeight σ R (d₀ * Real.sqrt (2 - 2 * Real.cos (Real.pi / 3 - θ))) =
      expCommWeight σ R d₀ * planarDenseBeta σ R d₀ θ := by
    rw [expCommWeight_of_le hd13, expCommWeight_of_le hdR, planarDenseBeta_def, ← Real.exp_add]
    congr 1; ring
  suffices hle : ∀ a b : Fin 4, a ≤ b →
      stateAdjMatrix σ R (planarDenseArcConfig d₀ θ) a b =
        expCommWeight σ R d₀ *
          denseFourWeight (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ) a b by
    rcases le_total i j with hij | hji
    · exact hle i j hij
    · rw [(isGraphWeight_stateAdjMatrix σ R _).symm i j, denseFourWeight_symm]
      exact hle j i hji
  intro a b hab
  induction a using fin_four_cases <;> induction b using fin_four_cases
  · simp [denseFourWeight]
  · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), norm_planarDenseArcConfig_zero_one hd₀ θ]
    simp [denseFourWeight]
  · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), norm_planarDenseArcConfig_zero_two hd₀ θ]
    simp [denseFourWeight]
  · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), norm_planarDenseArcConfig_zero_three hd₀ θ,
      h03]
    simp [denseFourWeight]
  · exfalso; revert hab; decide
  · simp [denseFourWeight]
  · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), norm_planarDenseArcConfig_one_two hd₀ θ]
    simp [denseFourWeight]
  · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), norm_planarDenseArcConfig_one_three hd₀ θ,
      h13]
    simp [denseFourWeight]
  · exfalso; revert hab; decide
  · exfalso; revert hab; decide
  · simp [denseFourWeight]
  · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), norm_planarDenseArcConfig_two_three hd₀ θ]
    simp [denseFourWeight]
  · exfalso; revert hab; decide
  · exfalso; revert hab; decide
  · exfalso; revert hab; decide
  · simp [denseFourWeight]

/-- Matrix identity for the state-dependent exponential Laplacian on the equilateral arc:
`stateLapMatrix σ R (planarDenseArcConfig d₀ θ)` is a scalar multiple of
`denseFourLapMatrix (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ)`. -/
theorem stateLapMatrix_planarDenseArcConfig (σ R : ℝ) {d₀ θ : ℝ} (hd₀ : 0 ≤ d₀) (hdR : d₀ ≤ R)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) :
    stateLapMatrix σ R (planarDenseArcConfig d₀ θ) =
      expCommWeight σ R d₀ •
        denseFourLapMatrix (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ) := by
  rw [stateLapMatrix_def, denseFourLapMatrix_def, ← lapMatrix_smul_weight]
  congr 1
  ext i j
  exact stateAdjMatrix_planarDenseArcConfig σ R hd₀ hdR hθ i j

/-- For every `θ ∈ (0, π / 3)`, the algebraic connectivity of the planar configuration
`planarDenseArcConfig d₀ θ` is constant and equal to `4 * expCommWeight σ R d₀`. -/
theorem algebraicConnectivity_planarDenseArcConfig {σ R d₀ θ : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hd₀ : 0 < d₀) (hdR : d₀ ≤ R)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) :
    algebraicConnectivity (fun i j ↦ stateAdjMatrix σ R (planarDenseArcConfig d₀ θ) i j)
        (isGraphWeight_stateAdjMatrix σ R (planarDenseArcConfig d₀ θ)).symm (by decide) =
      4 * expCommWeight σ R d₀ := by
  have hw_eq : (fun i j ↦ stateAdjMatrix σ R (planarDenseArcConfig d₀ θ) i j) =
      fun i j ↦ expCommWeight σ R d₀ *
        denseFourWeight (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ) i j := by
    ext i j
    exact stateAdjMatrix_planarDenseArcConfig σ R hd₀.le hdR hθ i j
  have hα : 1 ≤ planarDenseAlpha σ R d₀ θ := (one_lt_planarDenseAlpha hσ hR hd₀ hθ).le
  have hβ : 1 ≤ planarDenseBeta σ R d₀ θ := (one_lt_planarDenseBeta hσ hR hd₀ hθ).le
  have hdw : IsGraphWeight (denseFourWeight (planarDenseAlpha σ R d₀ θ)
      (planarDenseBeta σ R d₀ θ)) :=
    isGraphWeight_denseFourWeight (by linarith) (by linarith)
  calc algebraicConnectivity (fun i j ↦ stateAdjMatrix σ R (planarDenseArcConfig d₀ θ) i j)
        (isGraphWeight_stateAdjMatrix σ R (planarDenseArcConfig d₀ θ)).symm (by decide)
      = algebraicConnectivity (fun i j ↦ expCommWeight σ R d₀ *
            denseFourWeight (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ) i j)
          (fun i j ↦ by rw [hdw.symm i j]) (by decide) := by
        simp_rw [hw_eq]
    _ = expCommWeight σ R d₀ * algebraicConnectivity
          (denseFourWeight (planarDenseAlpha σ R d₀ θ) (planarDenseBeta σ R d₀ θ))
          (denseFourWeight_symm _ _) (by decide) :=
        algebraicConnectivity_smul_weight (expCommWeight_nonneg σ R d₀) hdw (by decide)
    _ = expCommWeight σ R d₀ * 4 := by
        rw [(denseFour_algebraicConnectivity_eq_four_iff (by linarith) (by linarith)).mpr
          ⟨hα, hβ⟩]
    _ = 4 * expCommWeight σ R d₀ := mul_comm _ _

/-- `denseFourFiedlerVec` (`[1, 1, -3, 1]`) is a common Fiedler eigenvector of
`stateLapMatrix σ R (planarDenseArcConfig d₀ θ)` with eigenvalue `4 * expCommWeight σ R d₀`
throughout the arc `θ ∈ (0, π / 3)`. -/
theorem stateLapMatrix_planarDenseArcConfig_mulVec_fiedler (σ R : ℝ) {d₀ θ : ℝ}
    (hd₀ : 0 ≤ d₀) (hdR : d₀ ≤ R) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) :
    stateLapMatrix σ R (planarDenseArcConfig d₀ θ) *ᵥ denseFourFiedlerVec =
      (4 * expCommWeight σ R d₀) • denseFourFiedlerVec := by
  rw [stateLapMatrix_planarDenseArcConfig σ R hd₀ hdR hθ, Matrix.smul_mulVec,
    denseFourLapMatrix_mulVec_fiedler, smul_smul, mul_comm 4]

/-- For any two angles `θ₁, θ₂ ∈ (0, π / 3)` on the equilateral arc, `[1, 1, -3, 1]` lies in
the kernel of the difference Laplacian between `θ₂` and `θ₁`. -/
theorem stateLapMatrix_planarDenseArcConfig_sub_mulVec_fiedler (σ R : ℝ) {d₀ θ₁ θ₂ : ℝ}
    (hd₀ : 0 ≤ d₀) (hdR : d₀ ≤ R) (hθ₁ : θ₁ ∈ Set.Ioo 0 (Real.pi / 3))
    (hθ₂ : θ₂ ∈ Set.Ioo 0 (Real.pi / 3)) :
    (stateLapMatrix σ R (planarDenseArcConfig d₀ θ₂) -
        stateLapMatrix σ R (planarDenseArcConfig d₀ θ₁)) *ᵥ denseFourFiedlerVec = 0 :=
  mulVec_sub_eq_zero_of_mulVec_eq
    (stateLapMatrix_planarDenseArcConfig_mulVec_fiedler σ R hd₀ hdR hθ₁)
    (stateLapMatrix_planarDenseArcConfig_mulVec_fiedler σ R hd₀ hdR hθ₂)

/-- Concrete planar multi-agent realization of equal algebraic connectivity without
isospectrality: at `σ = 4, R = 1, d₀ = 1`, `θ₁ = π / 6`, `θ₂ = 1 / 8`, both configurations lie
on the arc `(0, π / 3)`, share algebraic connectivity `4 * exp (-4)` and Fiedler eigenvector
`[1, 1, -3, 1]`, yet have strictly different traces, characteristic polynomials, and ascending
Laplacian spectra. -/
theorem planarDenseArcConfig_witness_not_isospectral :
    let θ₁ : ℝ := Real.pi / 6
    let θ₂ : ℝ := 1 / 8
    θ₁ ∈ Set.Ioo 0 (Real.pi / 3) ∧
      θ₂ ∈ Set.Ioo 0 (Real.pi / 3) ∧
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₁) i j)
          (isGraphWeight_stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₁)).symm (by decide) =
        algebraicConnectivity (fun i j ↦ stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₂) i j)
          (isGraphWeight_stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₂)).symm (by decide) ∧
      (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₂) -
          stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₁)) *ᵥ denseFourFiedlerVec = 0 ∧
      (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₁)).trace <
        (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₂)).trace ∧
      (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₁)).charpoly ≠
        (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₂)).charpoly ∧
      ascLapSpectrum (fun i j ↦ stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₁) i j)
          (isGraphWeight_stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₁)).symm ≠
        ascLapSpectrum (fun i j ↦ stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₂) i j)
          (isGraphWeight_stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₂)).symm := by
  intro θ₁ θ₂
  have hθ₁ : θ₁ ∈ Set.Ioo 0 (Real.pi / 3) :=
    ⟨by positivity, by dsimp [θ₁]; linarith [Real.pi_pos]⟩
  have hθ₂ : θ₂ ∈ Set.Ioo 0 (Real.pi / 3) :=
    ⟨by norm_num, by dsimp [θ₂]; linarith [Real.pi_gt_three]⟩
  have halg₁ := algebraicConnectivity_planarDenseArcConfig (σ := 4) (R := 1) (d₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ₁
  have halg₂ := algebraicConnectivity_planarDenseArcConfig (σ := 4) (R := 1) (d₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ₂
  have hdiff := stateLapMatrix_planarDenseArcConfig_sub_mulVec_fiedler 4 1 (d₀ := 1)
    (by norm_num) (by norm_num) hθ₁ hθ₂
  have htr_formula : ∀ θ : ℝ, θ ∈ Set.Ioo 0 (Real.pi / 3) →
      (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ)).trace =
        expCommWeight 4 1 1 *
          (8 + 2 * planarDenseAlpha 4 1 1 θ + 2 * planarDenseBeta 4 1 1 θ) := by
    intro θ hθ
    rw [stateLapMatrix_planarDenseArcConfig 4 1 (by norm_num) (by norm_num) hθ,
      Matrix.trace_smul, smul_eq_mul, denseFourLapMatrix_eq_matrix]
    congr 1
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
    ring
  have h3_lt : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h16_lt : 1 / 2 < Real.sqrt (2 - Real.sqrt 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hcos16 : Real.sqrt (2 - 2 * Real.cos θ₁) = Real.sqrt (2 - Real.sqrt 3) := by
    have hval : Real.cos θ₁ = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    rw [hval]
    congr 1; ring
  have hcos16' : Real.sqrt (2 - 2 * Real.cos (Real.pi / 3 - θ₁)) =
      Real.sqrt (2 - Real.sqrt 3) := by
    have hsub : Real.pi / 3 - θ₁ = Real.pi / 6 := by dsimp [θ₁]; ring
    rw [hsub, Real.cos_pi_div_six]
    congr 1; ring
  have hα₁_lt : planarDenseAlpha 4 1 1 θ₁ < Real.exp 2 := by
    rw [planarDenseAlpha_def, hcos16, Real.exp_lt_exp]
    linarith
  have hβ₁_lt : planarDenseBeta 4 1 1 θ₁ < Real.exp 2 := by
    rw [planarDenseBeta_def, hcos16', Real.exp_lt_exp]
    linarith
  have hsin_le : Real.sqrt (2 - 2 * Real.cos θ₂) ≤ 1 / 8 := by
    have hcos_sq : 2 - 2 * Real.cos θ₂ = (2 * Real.sin (1 / 16 : ℝ)) ^ 2 := by
      have h2 : θ₂ = 2 * (1 / 16 : ℝ) := by dsimp [θ₂]; norm_num
      rw [h2, Real.cos_two_mul]
      have hcs := Real.cos_sq_add_sin_sq (1 / 16 : ℝ)
      linarith
    have hsin_nn : 0 ≤ Real.sin (1 / 16 : ℝ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hsin_ub : Real.sin (1 / 16 : ℝ) ≤ 1 / 16 := Real.sin_le (by norm_num)
    rw [hcos_sq, Real.sqrt_sq (by linarith)]
    linarith
  have hα₂_ge : Real.exp (7 / 2) ≤ planarDenseAlpha 4 1 1 θ₂ := by
    rw [planarDenseAlpha_def, Real.exp_le_exp]
    linarith
  have hβ₂_pos : 0 < planarDenseBeta 4 1 1 θ₂ := by
    rw [planarDenseBeta_def]
    exact Real.exp_pos _
  have hexp_gap : 2 * Real.exp 2 < Real.exp (7 / 2) := by
    have h32 : 2 < Real.exp (3 / 2 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    have hexp_eq : Real.exp (7 / 2 : ℝ) = Real.exp (3 / 2 : ℝ) * Real.exp 2 := by
      rw [← Real.exp_add]
      congr 1; norm_num
    rw [hexp_eq]
    exact mul_lt_mul_of_pos_right h32 (Real.exp_pos 2)
  have hsum_lt : planarDenseAlpha 4 1 1 θ₁ + planarDenseBeta 4 1 1 θ₁ <
      planarDenseAlpha 4 1 1 θ₂ + planarDenseBeta 4 1 1 θ₂ := by
    linarith
  have hw_pos : 0 < expCommWeight 4 1 1 := expCommWeight_pos_of_le (by norm_num)
  have htrace_lt : (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₁)).trace <
      (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₂)).trace := by
    rw [htr_formula θ₁ hθ₁, htr_formula θ₂ hθ₂]
    exact mul_lt_mul_of_pos_left (by linarith) hw_pos
  have hspec_ne :
      ascLapSpectrum (fun i j ↦ stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₁) i j)
          (isGraphWeight_stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₁)).symm ≠
        ascLapSpectrum (fun i j ↦ stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₂) i j)
          (isGraphWeight_stateAdjMatrix 4 1 (planarDenseArcConfig 1 θ₂)).symm := by
    intro heq
    have htr_eq : (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₁)).trace =
        (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₂)).trace := by
      rw [stateLapMatrix_def, stateLapMatrix_def,
        trace_lapMatrix_eq_sum_ascLapSpectrum _ (isGraphWeight_stateAdjMatrix 4 1 _).symm,
        trace_lapMatrix_eq_sum_ascLapSpectrum _ (isGraphWeight_stateAdjMatrix 4 1 _).symm,
        heq]
    exact htrace_lt.ne htr_eq
  have hchar_ne :
      (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₁)).charpoly ≠
        (stateLapMatrix 4 1 (planarDenseArcConfig 1 θ₂)).charpoly := by
    intro hchar
    exact hspec_ne (ascLapSpectrum_eq_of_charpoly_eq
      (isGraphWeight_stateAdjMatrix 4 1 _).symm
      (isGraphWeight_stateAdjMatrix 4 1 _).symm hchar)
  exact ⟨hθ₁, hθ₂, halg₁.trans halg₂.symm, hdiff, htrace_lt, hchar_ne, hspec_ne⟩

end PlanarRealization

end Papers.arxiv_1606_03641
