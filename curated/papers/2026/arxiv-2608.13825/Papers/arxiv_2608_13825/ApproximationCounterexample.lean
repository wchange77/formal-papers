module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13825.CounterexampleModel

/-!
# Counterexamples to Unconditional Reachable-Set Value-Error Bounds

This module constructs uniform histogram projection schemes and proves counterexamples showing
that the discounted value-error bounds in Section 7.6 of `arXiv:2608.13825v1` fail on the concrete
$[0, 1]$ POMDP from `Papers/arxiv_2608_13825/CounterexampleModel.lean` unless forward invariance of
the comparison domain under the approximate transition kernel $\mathcal{K}_N$ (or exact
forward closure of $\mathcal{R}$) is enforced, working strictly under standard Lean axioms:

1. For uniform $(N + 3)$-cell histogram projections `cexHistScheme` satisfying
   `ReachableProjectionConsistency`, at $N = 0$ ($3$ cells per class) the reachable one-step errors
   $\varepsilon_0^g(\mathcal{R})$, $\varepsilon_0^{\mathcal{K}}(V^*; \mathcal{R})$, and
   $\varepsilon_0^{\mathcal{B}}(V^*; \mathcal{R})$ all vanish while
   $\sup_{I \in \mathcal{R}} |V_0^*(I) - V^*(I)| \ge \alpha^2 / 12 > 0$ for all $\alpha \in (0, 1)$.
2. On the same $[0, 1]$ model—where $g(\cdot, u)$ and $V^*$ are globally classwise total-variation
   Lipschitz on all of $\mathcal{I}$ with $L_g = 1$ and $L_V = 1 / (1 - \alpha)$—for every
   $\alpha \in (0, 1)$ and any global Lipschitz constants $L_g, L_V \ge 0$, `cexPerturbedScheme`
   gives a measurable probability-preserving `ClassProjectionScheme` into uniform histogram families
   satisfying `ReachableProjectionConsistency` with $0 < \varepsilon_0^\Pi(\mathcal{R}) =
   \varepsilon_0^\Phi(\mathcal{R})$ for which $\sup_{I \in \mathcal{R}} |V_0^*(I) - V^*(I)|$
   strictly exceeds both $((L_g + \alpha L_V) / (1 - \alpha)) \varepsilon_0^\Pi(\mathcal{R})$ and
   $(L_g \varepsilon_0^\Pi(\mathcal{R}) + \alpha L_V \varepsilon_0^\Phi(\mathcal{R})) /
   (1 - \alpha)$.

## Main declarations

* `Papers.arxiv_2608_13825.cexHistCell`, `Papers.arxiv_2608_13825.cexHistPartition`,
  `Papers.arxiv_2608_13825.cexHistScheme`,
  `Papers.arxiv_2608_13825.tvProbDist_cexHistScheme_initBelief_le`,
  `Papers.arxiv_2608_13825.reachableProjectionConsistency_cexHistScheme`.
* `Papers.arxiv_2608_13825.cexApproxDP`,
  `Papers.arxiv_2608_13825.counterexample_abstract_value_error_on_reachable`.
* `Papers.arxiv_2608_13825.cexPerturbedScheme`,
  `Papers.arxiv_2608_13825.reachableProjectionConsistency_cexPerturbedScheme`,
  `Papers.arxiv_2608_13825.counterexample_projected_filter_value_error_global_lipschitz`,
  `Papers.arxiv_2608_13825.counterexample_projected_filter_value_error_canonical_constants`.

## Source correspondence

* Section 7.6 (, ,
  `arXiv:2608.13825v1`); accompanies `Papers/arxiv_2608_13825/Approximation.lean` and
  `Papers/arxiv_2608_13825/CounterexampleModel.lean`.

## Formalization Notes

Documents the concrete $[0, 1]$ counterexamples recorded in `README.md#formalization-notes`
for Section 7.6 of `arXiv:2608.13825v1`.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Uniform `(N + 3)`-cell histogram projection scheme and consistency -/

private theorem finset_sum_measure_apply_cex {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

private theorem inter_iUnion_eq_biUnion_univ {ι α : Type*} [Fintype ι] (C : Set α)
    (B : ι → Set α) : C ∩ (⋃ i, B i) = ⋃ i ∈ (Finset.univ : Finset ι), C ∩ B i := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ]
  exact ⟨fun ⟨hC, i, hB⟩ ↦ ⟨i, ⟨⟩, hC, hB⟩, fun ⟨i, _, hC, hB⟩ ↦ ⟨hC, i, hB⟩⟩

/-- Uniform $(N + 3)$-cell partition of $O_1 = [0, 1/2]$ and $O_2 = (1/2, 1]$. -/
def cexHistCell (N : ℕ) (j : NonemptyObsClass cexPartition) (ℓ : Fin (N + 3)) : Set RefState :=
  let M : ℝ := (N + 3 : ℕ)
  if j = cexObs0 then
    if ℓ.1 = 0 then {x : RefState | x.1 ≤ (1 / 2) / M}
    else {x : RefState | ((ℓ.1 : ℝ) / M) * (1 / 2) < x.1 ∧
      x.1 ≤ (((ℓ.1 + 1 : ℕ) : ℝ) / M) * (1 / 2)}
  else {x : RefState | 1 / 2 + ((ℓ.1 : ℝ) / M) * (1 / 2) < x.1 ∧
    x.1 ≤ 1 / 2 + (((ℓ.1 + 1 : ℕ) : ℝ) / M) * (1 / 2)}

private theorem exists_nat_lt_and_le {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ k : Fin M, (k.1 : ℝ) / M < u ∧ u ≤ ((k.1 + 1 : ℕ) : ℝ) / M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let m : ℕ := ⌈u * M⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈u * M⌉₊ := Nat.ceil_pos.mpr (mul_pos hu0 hM_pos)
  have hceil_le : ⌈u * M⌉₊ ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hm_succ : m + 1 = ⌈u * M⌉₊ := by omega
  refine ⟨⟨m, by omega⟩, (div_lt_iff₀ hM_pos).mpr ?_,
    (le_div_iff₀ hM_pos).mpr (hm_succ ▸ Nat.le_ceil _)⟩
  have hcast : (m : ℝ) = (⌈u * M⌉₊ : ℝ) - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) hm_succ; push_cast at this; linarith
  linarith [Nat.ceil_lt_add_one (mul_pos hu0 hM_pos).le]

private theorem cexHistCell_obs0_zero (N : ℕ) : cexHistCell N cexObs0 ⟨0, by omega⟩ =
    {x : RefState | x.1 ≤ (1 / 2 : ℝ) / (N + 3 : ℕ)} := by simp [cexHistCell]
private theorem cexHistCell_obs0_pos (N : ℕ) {ℓ : Fin (N + 3)} (hℓ : ℓ.1 ≠ 0) :
    cexHistCell N cexObs0 ℓ = {x : RefState | ((ℓ.1 : ℝ) / (N + 3 : ℕ)) * (1 / 2) < x.1 ∧
      x.1 ≤ (((ℓ.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ)) * (1 / 2)} := by dsimp [cexHistCell]; simp [hℓ]
private theorem cexHistCell_obs1 (N : ℕ) (ℓ : Fin (N + 3)) : cexHistCell N cexObs1 ℓ =
    {x : RefState | 1 / 2 + ((ℓ.1 : ℝ) / (N + 3 : ℕ)) * (1 / 2) < x.1 ∧
      x.1 ≤ 1 / 2 + (((ℓ.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ)) * (1 / 2)} := by
  dsimp [cexHistCell]; rw [ite_eq_right_iff.mpr fun h ↦ (cexObs1_ne_cexObs0 h).elim]

/-- Exact union cover $\bigcup_\ell C_{N,j,\ell} = O_j$ for `cexHistCell`. -/
theorem iUnion_cexHistCell_eq_obsClass (N : ℕ) (j : NonemptyObsClass cexPartition) :
    (⋃ ℓ : Fin (N + 3), cexHistCell N j ℓ) = cexPartition.obsClass j.1 := by
  have hM_pos : (0 : ℝ) < (N + 3 : ℕ) := by positivity
  rcases cexObs_cases j with rfl | rfl
  · ext x; rw [Set.mem_iUnion, val_cexObs0, cexPartition_obsClass_zero]
    refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ?_, fun hx ↦ ?_⟩
    · by_cases h0 : ℓ.1 = 0
      · rw [show ℓ = ⟨0, by omega⟩ from Fin.ext h0, cexHistCell_obs0_zero] at hℓ
        exact (show x.1 ≤ (1 / 2 : ℝ) / (N + 3 : ℕ) from hℓ).trans
          (div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N + 3)))
      · rw [cexHistCell_obs0_pos N h0] at hℓ
        have h1 : ((ℓ.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ) ≤ 1 :=
          (div_le_one hM_pos).mpr (by exact_mod_cast ℓ.2)
        exact hℓ.2.trans (by nlinarith)
    · change x.1 ≤ 1 / 2 at hx; by_cases hx_low : x.1 ≤ (1 / 2 : ℝ) / (N + 3 : ℕ)
      · exact ⟨⟨0, by omega⟩, by rw [cexHistCell_obs0_zero]; exact hx_low⟩
      · push Not at hx_low
        obtain ⟨k, hk1, hk2⟩ := exists_nat_lt_and_le (by omega : 0 < N + 3)
          (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) / (N + 3 : ℕ) by positivity] : 0 < 2 * x.1)
          (by linarith)
        have hk0 : k.1 ≠ 0 := fun h ↦ by
          have hk2' : 2 * x.1 ≤ 1 / (N + 3 : ℕ) := by simpa [h] using hk2
          linarith [show (1 / 2 : ℝ) / (N + 3 : ℕ) = (1 / (N + 3 : ℕ)) / 2 by ring]
        exact ⟨k, by rw [cexHistCell_obs0_pos N hk0]; exact ⟨by linarith, by linarith⟩⟩
  · ext x; rw [Set.mem_iUnion, val_cexObs1, cexPartition_obsClass_one]
    refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [cexHistCell_obs1] at hℓ
      have h0 : 0 ≤ ((ℓ.1 : ℝ) / (N + 3 : ℕ)) * (1 / 2) := by positivity
      exact lt_of_le_of_lt (by linarith) hℓ.1
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_lt_and_le (by omega : 0 < N + 3)
        (u := 2 * (x.1 - 1 / 2)) (by change (1 : ℝ) / 2 < x.1 at hx; linarith)
        (by linarith [x.2.2])
      exact ⟨k, by rw [cexHistCell_obs1]; exact ⟨by linarith, by linarith⟩⟩

/-- Uniform $(N + 3)$-cell `ClassHistogramPartition` on `cexPartition` with dominating measure
`refLeb`. -/
noncomputable def cexHistPartition (N : ℕ) (j : NonemptyObsClass cexPartition) :
    ClassHistogramPartition cexPartition j refLeb (N + 3) where
  cell := cexHistCell N j
  measurableSet_cell ℓ := by
    dsimp [cexHistCell]; split_ifs
    exacts [measurableSet_le measurable_subtype_coe measurable_const,
      measurableSet_Ioc_ref _ _, measurableSet_Ioc_ref _ _]
  cell_subset_obsClass ℓ _ hx := iUnion_cexHistCell_eq_obsClass N j ▸ Set.mem_iUnion.mpr ⟨ℓ, hx⟩
  pairwiseDisjoint_cell ℓ₁ ℓ₂ hne := by
    have hM_pos : (0 : ℝ) < (N + 3 : ℕ) := by positivity
    wlog hlt : ℓ₁.1 < ℓ₂.1 generalizing ℓ₁ ℓ₂
    · exact (this ℓ₂ ℓ₁ hne.symm
        (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm))).symm
    have hle_div : (((ℓ₁.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ)) * (1 / 2) ≤
        ((ℓ₂.1 : ℝ) / (N + 3 : ℕ)) * (1 / 2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast (hlt : ℓ₁.1 + 1 ≤ ℓ₂.1)) hM_pos.le)
      (by norm_num)
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_; have hℓ₂0 : ℓ₂.1 ≠ 0 := by omega
    rcases cexObs_cases j with rfl | rfl
    · rw [cexHistCell_obs0_pos N hℓ₂0] at hx2; by_cases hℓ₁0 : ℓ₁.1 = 0
      · rw [show ℓ₁ = ⟨0, by omega⟩ from Fin.ext hℓ₁0, cexHistCell_obs0_zero] at hx1
        change x.1 ≤ (1 / 2 : ℝ) / (N + 3 : ℕ) at hx1
        rw [hℓ₁0, show (((0 + 1 : ℕ) : ℝ) / (N + 3 : ℕ)) * (1 / 2) =
          (1 / 2 : ℝ) / (N + 3 : ℕ) by push_cast; ring] at hle_div; linarith [hx2.1]
      · rw [cexHistCell_obs0_pos N hℓ₁0] at hx1; linarith [hx1.2, hx2.1]
    · rw [cexHistCell_obs1] at hx1 hx2; linarith [hx1.2, hx2.1]
  measure_cell_pos ℓ := by
    have hM_pos : (0 : ℝ) < (N + 3 : ℕ) := by positivity
    have hM_ge : (1 : ℝ) ≤ (N + 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 3)
    have hle1 : ((ℓ.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ) ≤ 1 :=
      (div_le_one hM_pos).mpr (by exact_mod_cast ℓ.2)
    have hlt_step : ((ℓ.1 : ℝ) / (N + 3 : ℕ)) < ((ℓ.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ.1) hM_pos
    rcases cexObs_cases j with rfl | rfl
    · by_cases h0 : ℓ.1 = 0
      · rw [show ℓ = ⟨0, by omega⟩ from Fin.ext h0, cexHistCell_obs0_zero,
          refLeb_Iic_eq (le_trans (div_le_self (by norm_num) hM_ge) (by norm_num))]
        exact ENNReal.ofReal_pos.mpr (by positivity)
      · rw [cexHistCell_obs0_pos N h0, refLeb_Ioc_eq (by positivity) (by nlinarith)]
        exact ENNReal.ofReal_pos.mpr (by nlinarith)
    · rw [cexHistCell_obs1, refLeb_Ioc_eq (by positivity) (by nlinarith)]
      exact ENNReal.ofReal_pos.mpr (by nlinarith)
  measure_cell_lt_top _ := measure_lt_top refLeb _
  ae_cover_obsClass := by rw [iUnion_cexHistCell_eq_obsClass, Set.sdiff_self, measure_empty]

/-- Uniform $(N + 3)$-cell histogram `ClassProjectionScheme` on `cexPartition`. -/
noncomputable def cexHistScheme : ClassProjectionScheme cexPartition :=
  histClassProjectionScheme (fun _ ↦ refLeb) cexHistPartition (fun N _ ↦ by omega)

private theorem cexHistScheme_proj_obs0_toMeasure {N : ℕ} {μ : ProbabilityMeasure RefState}
    (hμ0 : (μ : Measure RefState) (cexPartition.obsClass 0) = 1) :
    (cexHistScheme.proj N cexObs0 μ : Measure RefState) =
      ∑ ℓ : Fin (N + 3), (μ : Measure RefState) ((cexHistPartition N cexObs0).cell ℓ) •
        (normHistCellMeasure (cexHistPartition N cexObs0) ℓ : Measure RefState) :=
  histProjection_toMeasure_of_exact_cover (cexHistPartition N cexObs0) (Nat.succ_pos _)
    (iUnion_cexHistCell_eq_obsClass N cexObs0) hμ0

private theorem refLeb_cell_obs0 (N : ℕ) (ℓ : Fin (N + 3)) :
    refLeb ((cexHistPartition N cexObs0).cell ℓ) =
      ENNReal.ofReal ((1 / 2 : ℝ) / (N + 3 : ℕ)) := by
  have hM_pos : (0 : ℝ) < (N + 3 : ℕ) := by positivity
  have hM_ge : (1 : ℝ) ≤ (N + 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 3)
  have hle1 : ((ℓ.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ) ≤ 1 :=
    (div_le_one hM_pos).mpr (by exact_mod_cast ℓ.2)
  change refLeb (cexHistCell N cexObs0 ℓ) = _; by_cases h0 : ℓ.1 = 0
  · rw [show ℓ = ⟨0, by omega⟩ from Fin.ext h0, cexHistCell_obs0_zero,
      refLeb_Iic_eq (le_trans (div_le_self (by norm_num) hM_ge) (by norm_num))]
  · rw [cexHistCell_obs0_pos N h0, refLeb_Ioc_eq (by positivity) (by nlinarith)]
    congr 1; push_cast; ring

private theorem cexHistCell_obs0_le_bound {N : ℕ} {ℓ : Fin (N + 3)} {q : ℝ}
    (hq : (((ℓ.1 + 1 : ℕ) : ℝ) / (N + 3 : ℕ)) * (1 / 2) ≤ q) {x : RefState}
    (hx : x ∈ (cexHistPartition N cexObs0).cell ℓ) : x.1 ≤ q := by
  change x ∈ cexHistCell N cexObs0 ℓ at hx; by_cases h0 : ℓ.1 = 0
  · rw [show ℓ = ⟨0, by omega⟩ from Fin.ext h0, cexHistCell_obs0_zero] at hx
    rw [h0, show (((0 + 1 : ℕ) : ℝ) / (N + 3 : ℕ)) * (1 / 2) =
      (1 / 2 : ℝ) / (N + 3 : ℕ) by push_cast; ring] at hq; exact hx.trans hq
  · rw [cexHistCell_obs0_pos N h0] at hx; exact hx.2.trans hq

/-- Total-variation error bound $d_{\mathrm{TV}}(\Pi_{N,1}^{\mathrm{hist}} \mu_0, \mu_0) \le
2 / (N + 3)$ for $\mu_0 = \mathrm{Unif}[0, 1/4]$ under $(N + 3)$ uniform cells on $[0, 1/2]$. -/
theorem tvProbDist_cexHistScheme_initBelief_le (N : ℕ) :
    tvProbDist (cexHistScheme.proj N cexObs0 cexInitBelief) cexInitBelief ≤
      2 / (N + 3 : ℝ) := by
  let M : ℕ := N + 3; have hM_pos : (0 : ℝ) < M := by positivity
  let H := cexHistPartition N cexObs0
  have h4_eq : (ENNReal.ofReal (1 / 4))⁻¹ = 4 := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [tvProbDist_eq_iSup_abs_sub]; refine ciSup_le fun C ↦ ?_
  by_cases hC : MeasurableSet C
  · refine @ciSup_le ℝ (MeasurableSet C) _ ⟨hC⟩ _ _ fun _ ↦ ?_
    have hsum_init : (cexInitBelief : Measure RefState).real C =
        ∑ ℓ : Fin M, (cexInitBelief : Measure RefState).real (C ∩ H.cell ℓ) := by
      have h3 : (cexInitBelief : Measure RefState) C =
          ∑ ℓ : Fin M, (cexInitBelief : Measure RefState) (C ∩ H.cell ℓ) := by
        rw [← cexMeasure_inter_obsClass_zero_eq cexInitBelief_obsClass_zero hC, ← val_cexObs0,
          ← iUnion_cexHistCell_eq_obsClass N cexObs0]
        change (cexInitBelief : Measure RefState) (C ∩ ⋃ ℓ : Fin M, H.cell ℓ) = _
        rw [inter_iUnion_eq_biUnion_univ, measure_biUnion_finset (fun _ _ _ _ hne ↦
            (H.pairwiseDisjoint_cell hne).mono inter_subset_right inter_subset_right)
            (fun ℓ _ ↦ hC.inter (H.measurableSet_cell ℓ))]
      simp only [Measure.real, h3, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hsum_proj : (cexHistScheme.proj N cexObs0 cexInitBelief : Measure RefState).real C =
        ∑ ℓ : Fin M, (cexInitBelief : Measure RefState).real (H.cell ℓ) *
          (normHistCellMeasure H ℓ : Measure RefState).real C := by
      simp only [Measure.real, cexHistScheme_proj_obs0_toMeasure cexInitBelief_obsClass_zero,
        finset_sum_measure_apply_cex, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_sum
        (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
      exact Finset.sum_congr rfl fun ℓ _ ↦ ENNReal.toReal_mul
    rw [hsum_proj, hsum_init, ← Finset.sum_sub_distrib]
    have hterm : ∀ ℓ : Fin M, |(cexInitBelief : Measure RefState).real (H.cell ℓ) *
            (normHistCellMeasure H ℓ : Measure RefState).real C -
          (cexInitBelief : Measure RefState).real (C ∩ H.cell ℓ)| ≤
        if 2 * ℓ.1 < M ∧ M < 2 * (ℓ.1 + 1) then 2 / (M : ℝ) else 0 := fun ℓ ↦ by
      by_cases hlow : 2 * (ℓ.1 + 1) ≤ M
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        have hbound : (((ℓ.1 + 1 : ℕ) : ℝ) / (M : ℝ)) * (1 / 2) ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          linarith [show (2 : ℝ) * (ℓ.1 + 1 : ℕ) ≤ M by exact_mod_cast hlow]
        have hμ_eq : ∀ S : Set RefState, MeasurableSet S → S ⊆ H.cell ℓ →
            (cexInitBelief : Measure RefState) S = 4 * refLeb S := fun S hSm hSsub ↦ by
          rw [cexInitBelief_apply hSm, h4_eq]; congr 1
          refine le_antisymm (measure_mono Set.inter_subset_left) ((measure_mono (fun x hxS ↦ by
            classical exact if hx0 : x = refZero then Or.inr hx0 else Or.inl ⟨hxS,
              lt_of_le_of_ne x.2.1 fun h ↦ hx0 (Subtype.ext h.symm),
              cexHistCell_obs0_le_bound hbound (hSsub hxS)⟩ :
              S ⊆ (S ∩ {y : RefState | (0 : ℝ) < y.1 ∧ y.1 ≤ 1 / 4}) ∪ {refZero})).trans
            ((measure_union_le _ _).trans_eq (by rw [refLeb_singleton_eq_zero, add_zero])))
        have hpos_cell : (refLeb (H.cell ℓ)).toReal ≠ 0 := by
          rw [refLeb_cell_obs0 N ℓ, ENNReal.toReal_ofReal (by positivity)]; positivity
        rw [show (normHistCellMeasure H ℓ : Measure RefState).real C =
          (refLeb (C ∩ H.cell ℓ)).toReal / (refLeb (H.cell ℓ)).toReal by
            rw [Measure.real, normHistCellMeasure_toMeasure_apply H ℓ hC, ENNReal.toReal_div]]
        simp only [Measure.real, hμ_eq (H.cell ℓ) (H.measurableSet_cell ℓ) Subset.rfl,
          hμ_eq (C ∩ H.cell ℓ) (hC.inter (H.measurableSet_cell ℓ)) Set.inter_subset_right,
          ENNReal.toReal_mul, ENNReal.toReal_ofNat]
        rw [show 4 * (refLeb (H.cell ℓ)).toReal * ((refLeb (C ∩ H.cell ℓ)).toReal /
          (refLeb (H.cell ℓ)).toReal) = 4 * (refLeb (C ∩ H.cell ℓ)).toReal by
            field_simp [hpos_cell], sub_self, abs_zero]
      · by_cases hhigh : M ≤ 2 * ℓ.1
        · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
          have h0_cell : (cexInitBelief : Measure RefState) (H.cell ℓ) = 0 := by
            have hℓ0 : ℓ.1 ≠ 0 := by omega
            rw [cexInitBelief_apply (H.measurableSet_cell ℓ), cexInter_eq_empty_of_disj fun x hx1
              hx2 ↦ by
                change x ∈ cexHistCell N cexObs0 ℓ at hx1; rw [cexHistCell_obs0_pos N hℓ0] at hx1
                have hge : (1 / 4 : ℝ) ≤ ((ℓ.1 : ℝ) / (M : ℝ)) * (1 / 2) := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]
                  linarith [show (M : ℝ) ≤ 2 * (ℓ.1 : ℝ) by exact_mod_cast hhigh]
                linarith [hx1.1, hx2.2], measure_empty, mul_zero]
          simp [Measure.real, h0_cell, measure_mono_null Set.inter_subset_right h0_cell]
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn ⟨by omega, by omega⟩).elim]
          have hle_c := measureReal_mono (μ := (cexInitBelief : Measure RefState))
            (Set.inter_subset_right (s := C) (t := H.cell ℓ)) (measure_ne_top _ _)
          have hle_p : (cexInitBelief : Measure RefState).real (H.cell ℓ) *
              (normHistCellMeasure H ℓ : Measure RefState).real C ≤
              (cexInitBelief : Measure RefState).real (H.cell ℓ) := mul_le_of_le_one_right
            measureReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
          have hnn_p : 0 ≤ (cexInitBelief : Measure RefState).real (H.cell ℓ) *
              (normHistCellMeasure H ℓ : Measure RefState).real C :=
            mul_nonneg measureReal_nonneg measureReal_nonneg
          have hnn_c : 0 ≤ (cexInitBelief : Measure RefState).real (C ∩ H.cell ℓ) :=
            measureReal_nonneg
          have hreal_le : (cexInitBelief : Measure RefState).real (H.cell ℓ) ≤
              4 * (refLeb (H.cell ℓ)).toReal := by
            have hle_enn : (cexInitBelief : Measure RefState) (H.cell ℓ) ≤
                4 * refLeb (H.cell ℓ) := by
              rw [cexInitBelief_apply (H.measurableSet_cell ℓ), h4_eq]
              exact mul_le_mul_right (measure_mono Set.inter_subset_left) 4
            simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
              ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hle_enn
          rw [refLeb_cell_obs0 N ℓ, ENNReal.toReal_ofReal (by positivity)] at hreal_le
          refine (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hreal_le.trans_eq ?_)
          have : ((N + 3 : ℕ) : ℝ) = (N : ℝ) + 3 := by push_cast; rfl
          dsimp [M] at *; rw [this]; ring
    have hM_eq : (M : ℝ) = (N : ℝ) + 3 := by dsimp [M]; push_cast; rfl
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ)).trans ?_
    rw [← hM_eq]; by_cases hex : ∃ ℓ₀ : Fin M, 2 * ℓ₀.1 < M ∧ M < 2 * (ℓ₀.1 + 1)
    · obtain ⟨ℓ₀, hℓ₀⟩ := hex
      rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne ↦ ite_eq_right_iff.mpr fun hℓ ↦
          (hne (Fin.ext (by omega))).elim) (fun hmem ↦ (hmem (Finset.mem_univ ℓ₀)).elim),
        ite_eq_left_iff.mpr fun hn ↦ (hn hℓ₀).elim]
    · push Not at hex; rw [Finset.sum_eq_zero fun ℓ _ ↦
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (not_le.mpr h2 (hex ℓ h1)).elim]; positivity
  · have : IsEmpty (MeasurableSet C) := ⟨hC⟩; rw [Real.iSup_of_isEmpty]; positivity

private theorem classProjError_cexReachable_zero (P_scheme : ClassProjectionScheme cexPartition)
    (N : ℕ) : classProjError P_scheme cexReachable N cexObs0 =
      tvProbDist (P_scheme.proj N cexObs0 cexInitBelief) cexInitBelief := by
  refine le_antisymm ?_ (tvProbDist_proj_le_classProjError P_scheme cexReachable N
    (by rw [cexReachable_eq cexObs0]; exact Set.mem_singleton _))
  change sSup ((fun μ ↦ tvProbDist (P_scheme.proj N cexObs0 μ) μ) '' cexReachable cexObs0) ≤ _
  rw [cexReachable_eq cexObs0, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Set.image_singleton,
    csSup_singleton]

private theorem classProjError_cexReachable_one (P_scheme : ClassProjectionScheme cexPartition)
    (N : ℕ) : classProjError P_scheme cexReachable N cexObs1 = 0 := by
  refine le_antisymm ?_ (classProjError_nonneg P_scheme cexReachable N cexObs1)
  have hempty : cexReachable cexObs1 = ∅ := by
    rw [cexReachable_eq cexObs1, ite_eq_right_iff.mpr fun h ↦ (cexObs1_ne_cexObs0 h).elim]
  exact Real.sSup_nonpos fun r ⟨μ, hμ, _⟩ ↦ (hempty ▸ hμ).elim

/-- `cexHistScheme` satisfies `ReachableProjectionConsistency` on `cexReachable`. -/
theorem reachableProjectionConsistency_cexHistScheme :
    ReachableProjectionConsistency cexHistScheme cexReachable := by
  intro j; rcases cexObs_cases j with rfl | rfl
  · have htend : Tendsto (fun N : ℕ ↦ (2 : ℝ) / ((N : ℝ) + 3)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))).const_mul 2
    exact squeeze_zero (fun N ↦ classProjError_nonneg _ _ N _) (fun N ↦ by
      simpa [Nat.cast_add, classProjError_cexReachable_zero] using
        tvProbDist_cexHistScheme_initBelief_le N) htend
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦
      (classProjError_cexReachable_one cexHistScheme N).symm)

/-! ### Level `N = 0` (`3` uniform cells per class) calculations and first counterexample -/

/-- Approximate measurable dynamic-programming model at level $N$ for any `ClassProjectionScheme`
on `cexPartition`. -/
noncomputable def cexApproxDP (P_scheme : ClassProjectionScheme cexPartition) (N : ℕ) (α : ℝ) :
    MeasurableDPModel cexPartition (projectedStageCost cexStageCost P_scheme N)
      (approxInfoKernel cexPartition cexKernel cexZeroMassRef P_scheme N) α :=
  approxMeasurableDPModel_of_countable_action cexPartition cexKernel cexZeroMassRef P_scheme N
    cexBoundedStageCost α

private theorem cexCell0_zero : (cexHistPartition 0 cexObs0).cell 0 =
    {x : RefState | x.1 ≤ 1 / 6} := by ext x; simp [cexHistPartition, cexHistCell]; norm_num
private theorem cexCell0_one : (cexHistPartition 0 cexObs0).cell 1 =
    {x : RefState | (1 : ℝ) / 6 < x.1 ∧ x.1 ≤ 1 / 3} := by
  ext x; simp [cexHistPartition, cexHistCell]; norm_num
private theorem cexCell0_two : (cexHistPartition 0 cexObs0).cell 2 =
    {x : RefState | (1 : ℝ) / 3 < x.1 ∧ x.1 ≤ 1 / 2} := by
  ext x; simp [cexHistPartition, cexHistCell]; norm_num

private theorem cexInitBelief_cexCostSet_eq_zero :
    (cexInitBelief : Measure RefState).real cexCostSet = 0 := by
  rw [Measure.real, cexInitBelief_apply measurableSet_cexCostSet,
    cexInter_eq_empty_of_disj fun y (hy1 : (5 : ℝ) / 12 < y.1) hy2 ↦ by linarith [hy2.2],
    measure_empty, mul_zero, ENNReal.toReal_zero]

private theorem cexInitBelief_subinterval {S : Set RefState} (hS : MeasurableSet S)
    {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1 / 4)
    (hinter : S ∩ {y : RefState | (0 : ℝ) < y.1 ∧ y.1 ≤ 1 / 4} =
      {y : RefState | a < y.1 ∧ y.1 ≤ b}) :
    (cexInitBelief : Measure RefState) S = ENNReal.ofReal (4 * (b - a)) := by
  rw [cexInitBelief_apply hS, hinter, refLeb_Ioc_eq ha (hb.trans (by norm_num)),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num

private theorem cexHistProj0_initBelief_cell_weights :
    (cexInitBelief : Measure RefState) ((cexHistPartition 0 cexObs0).cell 0) =
        ENNReal.ofReal (2 / 3) ∧
      (cexInitBelief : Measure RefState) ((cexHistPartition 0 cexObs0).cell 1) =
        ENNReal.ofReal (1 / 3) ∧
      (cexInitBelief : Measure RefState) ((cexHistPartition 0 cexObs0).cell 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cexCell0_zero]
    exact (cexInitBelief_subinterval (a := 0) (b := 1 / 6)
      (measurableSet_le measurable_subtype_coe measurable_const) le_rfl (by norm_num) (by norm_num)
      (by ext y; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩)).trans
      (by norm_num)
  · rw [cexCell0_one]
    exact (cexInitBelief_subinterval (a := 1 / 6) (b := 1 / 4)
      (measurableSet_Ioc_ref (1 / 6) (1 / 3)) (by norm_num) (by norm_num) le_rfl
      (by ext y; exact ⟨fun ⟨⟨h1, _⟩, _, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, by linarith, h2⟩⟩)).trans
      (by norm_num)
  · rw [cexCell0_two, cexInitBelief_apply (measurableSet_Ioc_ref (1 / 3) (1 / 2)),
      cexInter_eq_empty_of_disj fun y hy1 hy2 ↦ by linarith [hy1.1, hy2.2], measure_empty, mul_zero]

private theorem normHistCellMeasure_cex0_two_cexCostSet :
    (normHistCellMeasure (cexHistPartition 0 cexObs0) 2 : Measure RefState).real cexCostSet =
      1 / 2 := by
  rw [Measure.real, normHistCellMeasure_toMeasure_apply _ 2 measurableSet_cexCostSet,
    cexCell0_two, show cexCostSet ∩ {x : RefState | (1 : ℝ) / 3 < x.1 ∧ x.1 ≤ 1 / 2} =
      {x : RefState | (5 : ℝ) / 12 < x.1 ∧ x.1 ≤ 1 / 2} by
        ext y; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by change (5 : ℝ) / 12 < y.1 at h1; linarith, h2⟩⟩,
    refLeb_Ioc_eq (by norm_num) (by norm_num), refLeb_Ioc_eq (by norm_num) (by norm_num),
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem cexHistProj0_cexCostSet_eq {μ : ProbabilityMeasure RefState}
    (hμ0 : (μ : Measure RefState) (cexPartition.obsClass 0) = 1) :
    (cexHistScheme.proj 0 cexObs0 μ : Measure RefState).real cexCostSet =
      (μ : Measure RefState).real ((cexHistPartition 0 cexObs0).cell 2) * (1 / 2) := by
  have h0c : (normHistCellMeasure (cexHistPartition 0 cexObs0) 0 : Measure RefState) cexCostSet =
      0 := by
    rw [normHistCellMeasure_toMeasure_apply _ 0 measurableSet_cexCostSet, cexCell0_zero,
      cexInter_eq_empty_of_disj fun y (h1 : (5 : ℝ) / 12 < y.1) (h2 : y.1 ≤ 1 / 6) ↦ by linarith,
      measure_empty, ENNReal.zero_div]
  have h1c : (normHistCellMeasure (cexHistPartition 0 cexObs0) 1 : Measure RefState) cexCostSet =
      0 := by
    rw [normHistCellMeasure_toMeasure_apply _ 1 measurableSet_cexCostSet, cexCell0_one,
      cexInter_eq_empty_of_disj fun y (h1 : (5 : ℝ) / 12 < y.1) h2 ↦ by linarith [h2.2],
      measure_empty, ENNReal.zero_div]
  rw [Measure.real, cexHistScheme_proj_obs0_toMeasure hμ0, finset_sum_measure_apply_cex,
    Fin.sum_univ_three]
  simp only [smul_apply, smul_eq_mul, h0c, h1c, mul_zero, add_zero, zero_add]
  rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, normHistCellMeasure_cex0_two_cexCostSet]

private theorem integral_approxInfoKernel_cex_eq_obs0
    (P_scheme : ClassProjectionScheme cexPartition) (N : ℕ) (I : InfoSpace cexPartition)
    (u : Unit) (v : InfoSpace cexPartition → ℝ) :
    ∫ I', v I' ∂approxInfoKernel cexPartition cexKernel cexZeroMassRef P_scheme N (I, u) =
      v (approxInfoUpdate cexPartition cexKernel cexZeroMassRef P_scheme N I u cexObs0) := by
  rw [integral_approxInfoKernel, Finset.sum_eq_single cexObs0]
  · rw [show infoObsProb cexPartition cexKernel I u cexObs0 = 1 from
      classProb_cexKernel_zero I.belief u, one_mul]
  · intro k _ hk; rcases cexObs_cases k with rfl | rfl
    · exact (hk rfl).elim
    · rw [show infoObsProb cexPartition cexKernel I u cexObs1 = 0 from
        classProb_cexKernel_one I.belief u, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem approxFixedPoint_nonneg_and_step
    (P_scheme : ClassProjectionScheme cexPartition) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (∀ I : InfoSpace cexPartition,
        0 ≤ approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀ hα₁ I) ∧
      ∀ I : InfoSpace cexPartition,
        approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀ hα₁ I =
          projectedStageCost cexStageCost P_scheme 0 I () + α * approxBellmanFixedPoint
            (cexApproxDP P_scheme 0 α) hα₀ hα₁
            (approxInfoUpdate cexPartition cexKernel cexZeroMassRef P_scheme 0 I () cexObs0) := by
  let dp0 := cexApproxDP P_scheme 0 α; refine ⟨fun I ↦ ?_, fun I ↦ ?_⟩
  · change 0 ≤ bellmanFixedPoint dp0 hα₀ hα₁ I
    rw [bellmanFixedPoint_eq_optimalDiscountedValue dp0 hα₀ hα₁ I]; refine le_ciInf fun γ ↦ ?_
    rw [policyDiscountedCost_eq_tsum dp0.measurable_g dp0.abs_g_le _ hα₀ hα₁ γ I]
    refine tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hα₀ t) (integral_nonneg fun ω ↦ ?_)
    rw [projectedStageCost_apply]; exact integral_nonneg fun x ↦ cexStageCost_nonneg (x, _)
  · have hfix := congrArg (· I) (approxBellmanOp_approxBellmanFixedPoint dp0 hα₀ hα₁).symm
    rw [approxBellmanOp_apply] at hfix
    change _ = ⨅ u : Unit, (projectedStageCost cexStageCost P_scheme 0 I u + α *
      ∫ I', approxBellmanFixedPoint dp0 hα₀ hα₁ I'
        ∂approxInfoKernel cexPartition cexKernel cexZeroMassRef P_scheme 0 (I, u)) at hfix
    rwa [ciInf_unique, PUnit.default_eq_unit, integral_approxInfoKernel_cex_eq_obs0] at hfix

private theorem cexExactValue_init_eq_zero {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    bellmanFixedPoint (cexExactDP α) hα₀ hα₁ cexInitInfoState = 0 := by
  rw [← cexExactValueFn_eq_bellmanFixedPoint hα₀ hα₁, cexExactValueFn_apply]
  change (cexInitBelief : Measure RefState).real cexCostSet / (1 - α) = 0
  rw [cexInitBelief_cexCostSet_eq_zero, zero_div]

private theorem ge_supNormOn_init_of_nonneg {V0 : BoundedInfoFn cexPartition} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {c : ℝ} (hc : 0 ≤ c) (hV0 : c ≤ V0 cexInitInfoState) :
    c ≤ supNormOn (ReachableInfoSet cexPartition cexReachable)
      (fun I ↦ V0 I - bellmanFixedPoint (cexExactDP α) hα₀ hα₁ I) := by
  let Vstar := bellmanFixedPoint (cexExactDP α) hα₀ hα₁
  have hbdd : BddAbove ((fun I ↦ |V0 I - Vstar I|) ''
      ReachableInfoSet cexPartition cexReachable) := ⟨‖V0 - Vstar‖, by
    rintro _ ⟨I, _, rfl⟩; dsimp only
    rw [← BoundedBorelMap.sub_apply, ← Real.norm_eq_abs]; exact (V0 - Vstar).norm_coe_le_norm I⟩
  have habs := abs_apply_le_supNormOn hbdd
    (reachableInfoSet_cexReachable_eq ▸ Set.mem_singleton cexInitInfoState)
  change |V0 cexInitInfoState - Vstar cexInitInfoState| ≤ _ at habs
  rw [show Vstar cexInitInfoState = 0 from cexExactValue_init_eq_zero hα₀ hα₁,
    sub_zero, abs_of_nonneg (hc.trans hV0)] at habs
  exact hV0.trans habs

private theorem projectedStageCost_nonneg (P_scheme : ClassProjectionScheme cexPartition)
    (I : InfoSpace cexPartition) : 0 ≤ projectedStageCost cexStageCost P_scheme 0 I () := by
  rw [projectedStageCost_apply]; exact integral_nonneg fun x ↦ cexStageCost_nonneg (x, ())

private theorem approxValue_cexHistScheme_zero_ge {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    α ^ 2 / 12 ≤ approxBellmanFixedPoint (cexApproxDP cexHistScheme 0 α) hα₀ hα₁
      cexInitInfoState := by
  let V0 := approxBellmanFixedPoint (cexApproxDP cexHistScheme 0 α) hα₀ hα₁
  obtain ⟨hV0_nonneg, hfix⟩ := approxFixedPoint_nonneg_and_step cexHistScheme hα₀ hα₁
  let I1 := approxInfoUpdate cexPartition cexKernel cexZeroMassRef cexHistScheme 0
    cexInitInfoState () cexObs0
  let I2 := approxInfoUpdate cexPartition cexKernel cexZeroMassRef cexHistScheme 0 I1 () cexObs0
  have hI1_belief : I1.belief = cexHistScheme.proj 0 cexObs0 cexInitBelief := by
    change cexHistScheme.proj 0 cexObs0
      (filterUpdate cexPartition cexKernel cexZeroMassRef 0 cexObs0.2 cexInitBelief ()) = _
    rw [filterUpdate_cexInitBelief_zero]
  have hI2_cost : 1 / 12 ≤ projectedStageCost cexStageCost cexHistScheme 0 I2 () := by
    let H0 := cexHistPartition 0 cexObs0
    let ν := filterUpdate cexPartition cexKernel cexZeroMassRef 0 cexObs0.2 I1.belief ()
    have hI2_cell2 : (I2.belief : Measure RefState) (H0.cell 2) =
        (ν : Measure RefState) (H0.cell 2) := by
      change (cexHistScheme.proj 0 cexObs0 ν : Measure RefState) (H0.cell 2) = _
      rw [cexHistScheme_proj_obs0_toMeasure
          (filterUpdate_obsClass_eq_one _ _ _ 0 cexObs0.2 I1.belief ()),
        finset_sum_measure_apply_cex, Finset.sum_eq_single (2 : Fin 3) (fun ℓ _ hne ↦ by
          rw [smul_apply, smul_eq_mul,
            normHistCellMeasure_toMeasure_apply H0 ℓ (H0.measurableSet_cell 2),
            (H0.pairwiseDisjoint_cell hne.symm).inter_eq, measure_empty, ENNReal.zero_div,
            mul_zero]) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim), smul_apply, smul_eq_mul,
        normHistCellMeasure_toMeasure_apply H0 2 (H0.measurableSet_cell 2), Set.inter_self,
        ENNReal.div_self (H0.measure_cell_pos 2).ne' (H0.measure_cell_lt_top 2).ne, mul_one]
    rw [projectedStageCost_apply, integral_cexStageCost, show (cexHistScheme.proj 0 I2.obsLabel
        I2.belief : Measure RefState).real cexCostSet = (cexHistScheme.proj 0 cexObs0
        I2.belief : Measure RefState).real cexCostSet from rfl, cexHistProj0_cexCostSet_eq
        I2.belief_obsClass_eq_one, Measure.real, hI2_cell2, ← Measure.real]
    suffices hν2 : 1 / 6 ≤ (ν : Measure RefState).real (H0.cell 2) by linarith
    have hν_cell2 : (ν : Measure RefState) (H0.cell 2) =
        (predictiveOp cexKernel () I1.belief : Measure RefState) (H0.cell 2) := by
      dsimp [ν]; rw [filterUpdate_of_pos _ _ _ 0 cexObs0.2
          (by rw [classProb_cexKernel_zero]; exact zero_lt_one),
        condProbMeasure_toMeasure_apply _ _ _ (H0.measurableSet_cell 2),
        predictiveOp_cexKernel_obsClass_zero, div_one, Set.inter_eq_self_of_subset_left
          (by simpa only [val_cexObs0] using H0.cell_subset_obsClass 2)]
    let B_mid : Set RefState := {x : RefState | (1 : ℝ) / 4 < x.1 ∧ x.1 ≤ 1 / 3}
    have hB_meas : MeasurableSet B_mid := measurableSet_Ioc_ref (1 / 4) (1 / 3)
    have hge_B : (I1.belief : Measure RefState) B_mid ≤
        (predictiveOp cexKernel () I1.belief : Measure RefState) (H0.cell 2) := by
      rw [predictiveOp_toMeasure_apply _ () _ (H0.measurableSet_cell 2)]
      refine (by simp : (I1.belief : Measure RefState) B_mid =
          ∫⁻ _ in B_mid, (1 : ℝ≥0∞) ∂(I1.belief : Measure RefState)).trans_le
        ((setLIntegral_congr_fun hB_meas fun x ⟨hx1, hx2⟩ ↦ ?_).trans_le
          (setLIntegral_le_lintegral _ _))
      rw [cexKernel_of_mem_mid hx1 (by linarith) (), show H0.cell 2 = _ from cexCell0_two]
      exact (smul_refLeb_Ioc_apply_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (measurableSet_Ioc_ref (1 / 3) (1 / 2))
        fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩).symm
    have hI1_B : (I1.belief : Measure RefState) B_mid = ENNReal.ofReal (1 / 6) := by
      rw [hI1_belief, cexHistScheme_proj_obs0_toMeasure cexInitBelief_obsClass_zero,
        finset_sum_measure_apply_cex, Fin.sum_univ_three]
      obtain ⟨_, hw1, hw2⟩ := cexHistProj0_initBelief_cell_weights
      have hc0 : (normHistCellMeasure H0 0 : Measure RefState) B_mid = 0 := by
        rw [normHistCellMeasure_toMeasure_apply _ 0 hB_meas, cexCell0_zero,
          cexInter_eq_empty_of_disj fun y (hy1 : (1 : ℝ) / 4 < y.1 ∧ y.1 ≤ 1 / 3)
            (hy2 : y.1 ≤ 1 / 6) ↦ by linarith [hy1.1], measure_empty, ENNReal.zero_div]
      have hc1 : (normHistCellMeasure H0 1 : Measure RefState) B_mid =
          ENNReal.ofReal (1 / 2) := by
        rw [normHistCellMeasure_toMeasure_apply _ 1 hB_meas, cexCell0_one,
          Set.inter_eq_self_of_subset_left (show B_mid ⊆ {x : RefState | (1 : ℝ) / 6 < x.1 ∧
              x.1 ≤ 1 / 3} from fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩),
          refLeb_Ioc_eq (by norm_num) (by norm_num), refLeb_Ioc_eq (by norm_num) (by norm_num),
          ← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      simp only [H0, smul_apply, smul_eq_mul, hc0, hc1, hw1, hw2, mul_zero, zero_mul, zero_add,
        add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hreal_ge := ENNReal.toReal_mono (measure_ne_top _ _) (hI1_B ▸ hge_B)
    rw [ENNReal.toReal_ofReal (by norm_num)] at hreal_ge
    rw [Measure.real, hν_cell2]; exact hreal_ge
  have hV_I2 : 1 / 12 ≤ V0 I2 := by
    linarith [hfix I2, hI2_cost, mul_nonneg hα₀ (hV0_nonneg
      (approxInfoUpdate cexPartition cexKernel cexZeroMassRef cexHistScheme 0 I2 () cexObs0))]
  have hV_I1 : α * (1 / 12) ≤ V0 I1 := by
    linarith [hfix I1, projectedStageCost_nonneg cexHistScheme I1,
      mul_le_mul_of_nonneg_left hV_I2 hα₀]
  linarith [hfix cexInitInfoState, projectedStageCost_nonneg cexHistScheme cexInitInfoState,
    mul_le_mul_of_nonneg_left hV_I1 hα₀, show α * (α * (1 / 12)) = α ^ 2 / 12 by ring]

/-- On $\mathcal{X} = [0, 1]$ under `BasicModelAssumptions`, `BoundedStageCost`,
`IsForwardClosedBeliefFamily`, and `ReachableProjectionConsistency` for uniform $(N + 3)$-cell
histogram projections, at resolution $N = 0$ the reachable stage-cost error
$\varepsilon_0^g(\mathcal{R})$, reachable kernel value error
$\varepsilon_0^{\mathcal{K}}(V^*; \mathcal{R})$, and reachable Bellman perturbation error
$\varepsilon_0^{\mathcal{B}}(V^*; \mathcal{R})$ all vanish, yet
$\sup_{I \in \mathcal{R}} |V_0^*(I) - V^*(I)| \ge \alpha^2 / 12 > 0$ for every
$\alpha \in (0, 1)$. -/
theorem counterexample_abstract_value_error_on_reachable {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsForwardClosedBeliefFamily cexPartition cexKernel cexZeroMassRef cexReachable ∧
      ReachableProjectionConsistency cexHistScheme cexReachable ∧
      stageCostApproxError (filteredCost cexStageCost)
        (projectedStageCost cexStageCost cexHistScheme 0)
        (ReachableInfoSet cexPartition cexReachable) = 0 ∧
      valueKernelError (infoKernel cexPartition cexKernel cexZeroMassRef)
        (approxInfoKernel cexPartition cexKernel cexZeroMassRef cexHistScheme 0)
        (ReachableInfoSet cexPartition cexReachable)
        (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁) = 0 ∧
      bellmanPerturbationError (cexExactDP α) (cexApproxDP cexHistScheme 0 α)
        (ReachableInfoSet cexPartition cexReachable)
        (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁) = 0 ∧
      α ^ 2 / 12 ≤ supNormOn (ReachableInfoSet cexPartition cexReachable)
        (fun I ↦ approxBellmanFixedPoint (cexApproxDP cexHistScheme 0 α) hα₀.le hα₁ I -
          bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) ∧
      supNormOn (ReachableInfoSet cexPartition cexReachable)
          (fun I ↦ approxBellmanFixedPoint (cexApproxDP cexHistScheme 0 α) hα₀.le hα₁ I -
            bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) >
        bellmanPerturbationError (cexExactDP α) (cexApproxDP cexHistScheme 0 α)
          (ReachableInfoSet cexPartition cexReachable)
          (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁) / (1 - α) ∧
      supNormOn (ReachableInfoSet cexPartition cexReachable)
          (fun I ↦ approxBellmanFixedPoint (cexApproxDP cexHistScheme 0 α) hα₀.le hα₁ I -
            bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) >
        (stageCostApproxError (filteredCost cexStageCost)
            (projectedStageCost cexStageCost cexHistScheme 0)
            (ReachableInfoSet cexPartition cexReachable) +
          α * valueKernelError (infoKernel cexPartition cexKernel cexZeroMassRef)
            (approxInfoKernel cexPartition cexKernel cexZeroMassRef cexHistScheme 0)
            (ReachableInfoSet cexPartition cexReachable)
            (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁)) / (1 - α) := by
  have h0_proj :
      (cexHistScheme.proj 0 cexObs0 cexInitBelief : Measure RefState).real cexCostSet = 0 := by
    rw [cexHistProj0_cexCostSet_eq cexInitBelief_obsClass_zero, Measure.real,
      cexHistProj0_initBelief_cell_weights.2.2, ENNReal.toReal_zero, zero_mul]
  have hcost_err : stageCostApproxError (filteredCost cexStageCost)
      (projectedStageCost cexStageCost cexHistScheme 0)
      (ReachableInfoSet cexPartition cexReachable) = 0 := by
    refine le_antisymm (stageCostApproxError_le le_rfl fun I hI u ↦ ?_)
      (stageCostApproxError_nonneg _ _ _)
    rw [reachableInfoSet_cexReachable_eq, Set.mem_singleton_iff] at hI; subst hI; cases u
    rw [projectedStageCost_apply, integral_cexStageCost, filteredCost_cexStageCost_eq,
      show cexInitInfoState.obsLabel = cexObs0 from rfl,
      show cexInitInfoState.belief = cexInitBelief from rfl, h0_proj,
      cexInitBelief_cexCostSet_eq_zero, sub_self, abs_zero]
  have hker_err : valueKernelError (infoKernel cexPartition cexKernel cexZeroMassRef)
      (approxInfoKernel cexPartition cexKernel cexZeroMassRef cexHistScheme 0)
      (ReachableInfoSet cexPartition cexReachable)
      (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁) = 0 := by
    refine le_antisymm (valueKernelError_le le_rfl fun I hI u ↦ ?_)
      (valueKernelError_nonneg _ _ _ _)
    rw [reachableInfoSet_cexReachable_eq, Set.mem_singleton_iff] at hI; subst hI; cases u
    rw [← cexExactValueFn_eq_bellmanFixedPoint hα₀.le hα₁, integral_infoKernel_cexExactValueFn,
      show (cexInitInfoState.belief : Measure RefState).real cexCostSet = 0 from
        cexInitBelief_cexCostSet_eq_zero, zero_div, integral_approxInfoKernel_cex_eq_obs0,
      cexExactValueFn_apply, approxInfoUpdate_belief, approxFilterUpdate_apply,
      show filterUpdate cexPartition cexKernel cexZeroMassRef cexObs0.1 cexObs0.2
          cexInitInfoState.belief PUnit.unit = cexInitBelief from
        filterUpdate_cexInitBelief_zero (), h0_proj, zero_div, sub_zero, abs_zero]
  have hbell_err : bellmanPerturbationError (cexExactDP α) (cexApproxDP cexHistScheme 0 α)
      (ReachableInfoSet cexPartition cexReachable)
      (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁) = 0 :=
    le_antisymm ((bellmanPerturbationError_le_cost_add_kernel (cexExactDP α)
        (cexApproxDP cexHistScheme 0 α) hα₀.le _ _).trans_eq
      (by rw [hcost_err, hker_err, mul_zero, add_zero])) (bellmanPerturbationError_nonneg _ _ _ _)
  have hsup_ge := ge_supNormOn_init_of_nonneg hα₀.le hα₁ (by positivity)
    (approxValue_cexHistScheme_zero_ge hα₀.le hα₁)
  refine ⟨isForwardClosedBeliefFamily_cexReachable, reachableProjectionConsistency_cexHistScheme,
    hcost_err, hker_err, hbell_err, hsup_ge,
    by rw [hbell_err, zero_div]; exact lt_of_lt_of_le (by positivity) hsup_ge,
    by rw [hcost_err, hker_err, mul_zero, add_zero, zero_div]
       exact lt_of_lt_of_le (by positivity) hsup_ge⟩

/-! ### Global-Lipschitz `ClassProjectionScheme` counterexample -/

/-- Third cell $\mathrm{Unif}(1/3, 1/2]$ of the $3$-cell histogram belongs to the `3 K`-cell
uniform `histogramFamily` on $O_1 = [0, 1/2]$ for every $K \ge 1$. -/
private theorem cell2_mem_fine_histogramFamily (K : ℕ) (hK : 0 < K) :
    normHistCellMeasure (cexHistPartition 0 cexObs0) 2 ∈
      histogramFamily (cexHistPartition (3 * K - 3) cexObs0) := by
  let N_f := 3 * K - 3; let H_f := cexHistPartition N_f cexObs0
  let μ_target := normHistCellMeasure (cexHistPartition 0 cexObs0) 2
  have hMK_real : ((N_f + 3 : ℕ) : ℝ) = 3 * (K : ℝ) := by
    exact_mod_cast (by omega : N_f + 3 = 3 * K)
  have heq : histProjection H_f (Nat.succ_pos _) μ_target = μ_target := by
    have hμ_obs := normHistCellMeasure_mem_classSupportedProb (cexHistPartition 0 cexObs0) 2
    ext S hS; rw [histProjection_toMeasure_of_exact_cover H_f (Nat.succ_pos _)
      (iUnion_cexHistCell_eq_obsClass N_f cexObs0) hμ_obs, finset_sum_measure_apply_cex]
    have hcell_f : ∀ ℓ : Fin (N_f + 3), (μ_target : Measure RefState) (H_f.cell ℓ) *
            (normHistCellMeasure H_f ℓ : Measure RefState) S =
          (μ_target : Measure RefState) (S ∩ H_f.cell ℓ) := fun ℓ ↦ by
      have hMK_pos : (0 : ℝ) < (N_f + 3 : ℕ) := by positivity
      by_cases hlow : ℓ.1 < 2 * K
      · have h0_m : (μ_target : Measure RefState) (H_f.cell ℓ) = 0 := by
          rw [normHistCellMeasure_toMeasure_apply _ 2 (H_f.measurableSet_cell ℓ), cexCell0_two,
            cexInter_eq_empty_of_disj fun x hx1 (hx2 : (1 : ℝ) / 3 < x.1 ∧ x.1 ≤ 1 / 2) ↦ by
              have hbound : (((ℓ.1 + 1 : ℕ) : ℝ) / (N_f + 3 : ℕ)) * (1 / 2) ≤ 1 / 3 := by
                rw [hMK_real, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                linarith [show ((ℓ.1 + 1 : ℕ) : ℝ) ≤ 2 * K by exact_mod_cast hlow]
              exact not_lt_of_ge (cexHistCell_obs0_le_bound hbound hx1) hx2.1,
            measure_empty, ENNReal.zero_div]
        rw [h0_m, measure_mono_null Set.inter_subset_right h0_m, zero_mul]
      · push Not at hlow; have hℓ0 : ℓ.1 ≠ 0 := by omega
        have hsub2 : H_f.cell ℓ ⊆ (cexHistPartition 0 cexObs0).cell 2 := fun x hx ↦ by
          rw [cexCell0_two]; change x ∈ cexHistCell N_f cexObs0 ℓ at hx
          rw [cexHistCell_obs0_pos N_f hℓ0] at hx
          have hge : (1 / 3 : ℝ) ≤ ((ℓ.1 : ℝ) / (N_f + 3 : ℕ)) * (1 / 2) := by
            rw [hMK_real, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith [show 2 * (K : ℝ) ≤ ℓ.1 by exact_mod_cast hlow]
          have hle_top : (((ℓ.1 + 1 : ℕ) : ℝ) / (N_f + 3 : ℕ)) * (1 / 2) ≤ 1 / 2 := by
            nlinarith [(div_le_one hMK_pos).mpr
              (by exact_mod_cast ℓ.2 : ((ℓ.1 + 1 : ℕ) : ℝ) ≤ (N_f + 3 : ℕ))]
          exact ⟨lt_of_le_of_lt hge hx.1, hx.2.trans hle_top⟩
        rw [normHistCellMeasure_toMeasure_apply _ 2 (H_f.measurableSet_cell ℓ),
          normHistCellMeasure_toMeasure_apply H_f ℓ hS,
          normHistCellMeasure_toMeasure_apply _ 2 (hS.inter (H_f.measurableSet_cell ℓ)),
          Set.inter_eq_self_of_subset_left hsub2,
          Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hsub2),
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          mul_assoc (refLeb ((cexHistPartition 0 cexObs0).cell 2))⁻¹,
          ← mul_assoc (refLeb (H_f.cell ℓ)), ENNReal.mul_inv_cancel (H_f.measure_cell_pos ℓ).ne'
            (H_f.measure_cell_lt_top ℓ).ne, one_mul]
    simp only [smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hcell_f ℓ, ← measure_biUnion_finset
        (fun _ _ _ _ hne ↦ (H_f.pairwiseDisjoint_cell hne).mono inter_subset_right
          inter_subset_right) (fun ℓ _ ↦ hS.inter (H_f.measurableSet_cell ℓ)),
      ← inter_iUnion_eq_biUnion_univ]
    change (μ_target : Measure RefState) (S ∩ ⋃ i, cexHistCell N_f cexObs0 i) = _
    rw [iUnion_cexHistCell_eq_obsClass N_f cexObs0, val_cexObs0,
      cexMeasure_inter_obsClass_zero_eq hμ_obs hS]
  have hmem := histProjection_mem_histogramFamily H_f (Nat.succ_pos _) μ_target; rwa [heq] at hmem

/-- Odd multiplier $K_\delta = 2 \lceil 2 / \delta \rceil + 3$ so that $3 K_\delta$ is odd and
$2 / (3 K_\delta) < \delta$ for $\delta > 0$. -/
noncomputable def cexOddMult (δ : ℝ) : ℕ := 2 * ⌈2 / δ⌉₊ + 3

/-- Level-$0$ projection on $O_1$ mapping $\mu_0$ to the fine histogram projection and all other
beliefs to $\mathrm{Unif}(1/3, 1/2]$. -/
noncomputable def cexPerturbedProj0 (N0 : ℕ) (μ : ProbabilityMeasure RefState) :
    ProbabilityMeasure RefState := by
  classical exact if μ = cexInitBelief then cexHistScheme.proj N0 cexObs0 μ
    else normHistCellMeasure (cexHistPartition 0 cexObs0) 2

private theorem cexPerturbedProj0_init (N0 : ℕ) :
    cexPerturbedProj0 N0 cexInitBelief = cexHistScheme.proj N0 cexObs0 cexInitBelief := by
  classical rw [cexPerturbedProj0, ite_eq_left_iff]; exact fun h ↦ (h rfl).elim

private theorem cexPerturbedProj0_of_ne (N0 : ℕ) {μ : ProbabilityMeasure RefState}
    (hμ : μ ≠ cexInitBelief) :
    cexPerturbedProj0 N0 μ = normHistCellMeasure (cexHistPartition 0 cexObs0) 2 := by
  classical rw [cexPerturbedProj0, ite_eq_right_iff]; exact fun h ↦ (hμ h).elim

private theorem measurable_cexPerturbedProj0 (N0 : ℕ) : Measurable (cexPerturbedProj0 N0) := by
  classical
  have _ := standardBorelSpace_probabilityMeasure RefState
  have heq : cexPerturbedProj0 N0 =
      ({cexInitBelief} : Set (ProbabilityMeasure RefState)).piecewise
        (cexHistScheme.proj N0 cexObs0)
        (fun _ ↦ normHistCellMeasure (cexHistPartition 0 cexObs0) 2) := by
    ext μ; by_cases h : μ = cexInitBelief
    · rw [h, Set.piecewise_eq_of_mem _ _ _ (Set.mem_singleton _), cexPerturbedProj0_init]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (Set.mem_singleton_iff.not.mpr h),
        cexPerturbedProj0_of_ne N0 h]
  rw [heq]; exact Measurable.piecewise (measurableSet_singleton cexInitBelief)
    (cexHistScheme.measurable_proj N0 cexObs0) measurable_const

/-- Measurable probability-preserving `ClassProjectionScheme` into uniform histogram families on
`[0, 1]` with level-$0$ reachable projection error in $(0, \delta)$, sending non-$\mu_0$ beliefs
at level $0$ on $O_1$ to the uniform histogram cell $\mathrm{Unif}(1/3, 1/2]$. -/
noncomputable def cexPerturbedScheme (δ : ℝ) : ClassProjectionScheme cexPartition where
  family N j := if N = 0 then histogramFamily (cexHistPartition (3 * cexOddMult δ - 3) j)
    else histogramFamily (cexHistPartition N j)
  family_subset N _ := by cases N <;> exact histogramFamily_subset_classSupportedProb _
  proj N j μ := if N = 0 then (if j = cexObs0 then cexPerturbedProj0 (3 * cexOddMult δ - 3) μ
      else cexHistScheme.proj (3 * cexOddMult δ - 3) j μ)
    else cexHistScheme.proj N j μ
  measurable_proj N j := by
    cases N with
    | zero =>
      by_cases hj : j = cexObs0
      · subst hj; simpa only [↓reduceIte] using measurable_cexPerturbedProj0 _
      · simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
        exact cexHistScheme.measurable_proj _ j
    | succ n => exact cexHistScheme.measurable_proj (n + 1) j
  proj_mem_family N j μ := by
    cases N with
    | zero =>
      simp only [↓reduceIte]; by_cases hj : j = cexObs0
      · subst hj; simp only [↓reduceIte]; by_cases hμ : μ = cexInitBelief
        · subst hμ; rw [cexPerturbedProj0_init]; exact cexHistScheme.proj_mem_family _ _ _
        · rw [cexPerturbedProj0_of_ne _ hμ]
          exact cell2_mem_fine_histogramFamily (cexOddMult δ) (by dsimp [cexOddMult]; omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; exact cexHistScheme.proj_mem_family _ j μ
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact cexHistScheme.proj_mem_family (n + 1) j μ

private theorem cexPerturbedScheme_proj_zero_init (δ : ℝ) :
    (cexPerturbedScheme δ).proj 0 cexObs0 cexInitBelief =
      cexHistScheme.proj (3 * cexOddMult δ - 3) cexObs0 cexInitBelief := cexPerturbedProj0_init _

private theorem cexPerturbedScheme_proj_zero_of_ne (δ : ℝ) {μ : ProbabilityMeasure RefState}
    (hμ : μ ≠ cexInitBelief) : (cexPerturbedScheme δ).proj 0 cexObs0 μ =
      normHistCellMeasure (cexHistPartition 0 cexObs0) 2 := cexPerturbedProj0_of_ne _ hμ

theorem reachableProjectionConsistency_cexPerturbedScheme (δ : ℝ) :
    ReachableProjectionConsistency (cexPerturbedScheme δ) cexReachable := by
  intro j; refine (reachableProjectionConsistency_cexHistScheme j).congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with N hN
  have heq : (cexPerturbedScheme δ).proj N j = cexHistScheme.proj N j := by
    ext1 μ; change (if N = 0 then _ else _) = _; rw [ite_eq_right_iff.mpr fun h ↦ (hN h).elim]
  rcases cexObs_cases j with rfl | rfl
  · rw [classProjError_cexReachable_zero, classProjError_cexReachable_zero, heq]
  · rw [classProjError_cexReachable_one, classProjError_cexReachable_one]

private theorem cexPerturbedScheme_proj_initBelief_pos (δ : ℝ) :
    0 < tvProbDist ((cexPerturbedScheme δ).proj 0 cexObs0 cexInitBelief) cexInitBelief := by
  let m : ℕ := ⌈2 / δ⌉₊; let N0 : ℕ := 3 * cexOddMult δ - 3
  change 0 < tvProbDist _ cexInitBelief; rw [cexPerturbedScheme_proj_zero_init]
  let S_hi : Set RefState := {x : RefState | (1 : ℝ) / 4 < x.1}
  have hS_meas : MeasurableSet S_hi := measurableSet_lt measurable_const measurable_subtype_coe
  have hinit_zero : (cexInitBelief : Measure RefState).real S_hi = 0 := by
    rw [Measure.real, cexInitBelief_apply hS_meas,
      cexInter_eq_empty_of_disj fun x (hx1 : (1 : ℝ) / 4 < x.1)
        (hx2 : (0 : ℝ) < x.1 ∧ x.1 ≤ 1 / 4) ↦ not_lt_of_ge hx2.2 hx1,
      measure_empty, mul_zero, ENNReal.toReal_zero]
  have hproj_pos : 0 < (cexHistScheme.proj N0 cexObs0 cexInitBelief : Measure RefState) S_hi := by
    let H := cexHistPartition N0 cexObs0
    have hM_real : ((N0 + 3 : ℕ) : ℝ) = 6 * (m : ℝ) + 9 := by
      exact_mod_cast (by dsimp [N0, cexOddMult, m]; omega : N0 + 3 = 6 * m + 9)
    have hM_pos : (0 : ℝ) < (N0 + 3 : ℕ) := by positivity
    let ℓ_mid : Fin (N0 + 3) := ⟨3 * m + 4, by dsimp [N0, cexOddMult, m]; omega⟩
    rw [cexHistScheme_proj_obs0_toMeasure cexInitBelief_obsClass_zero,
      finset_sum_measure_apply_cex]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun ℓ ↦
      ((cexInitBelief : Measure RefState) (H.cell ℓ) •
        (normHistCellMeasure H ℓ : Measure RefState)) S_hi) (fun _ _ ↦ bot_le)
      (Finset.mem_univ ℓ_mid))
    rw [smul_apply, smul_eq_mul]
    let a0 : ℝ := ((ℓ_mid.1 : ℝ) / (N0 + 3 : ℕ)) * (1 / 2)
    let b0 : ℝ := (((ℓ_mid.1 + 1 : ℕ) : ℝ) / (N0 + 3 : ℕ)) * (1 / 2)
    have hlow_lt : a0 < 1 / 4 := by
      dsimp [a0]; rw [hM_real, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      dsimp [ℓ_mid]; push_cast; linarith
    have h14_lt : (1 : ℝ) / 4 < b0 := by
      dsimp [b0]; rw [hM_real, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      dsimp [ℓ_mid]; push_cast; linarith
    have hcell_eq : H.cell ℓ_mid = {x : RefState | a0 < x.1 ∧ x.1 ≤ b0} :=
      show cexHistCell N0 cexObs0 ℓ_mid = _ from
        cexHistCell_obs0_pos N0 (ℓ := ℓ_mid) (by dsimp [ℓ_mid]; omega)
    refine ENNReal.mul_pos ?_ ?_
    · rw [hcell_eq, cexInitBelief_apply (measurableSet_Ioc_ref a0 b0)]
      have hsub1 : {x : RefState | a0 < x.1 ∧ x.1 ≤ 1 / 4} ⊆
          {x : RefState | a0 < x.1 ∧ x.1 ≤ b0} ∩ {y : RefState | (0 : ℝ) < y.1 ∧ y.1 ≤ 1 / 4} :=
        fun x ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hx2.trans h14_lt.le⟩, lt_of_le_of_lt (by positivity) hx1, hx2⟩
      refine (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_)
        (mul_le_mul_right (measure_mono hsub1) _)).ne'
      rw [refLeb_Ioc_eq (by positivity) (by norm_num)]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlow_lt)).ne'
    · rw [normHistCellMeasure_toMeasure_apply H ℓ_mid hS_meas, ENNReal.div_eq_inv_mul]
      refine (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (H.measure_cell_lt_top ℓ_mid).ne) ?_).ne'
      have hle_half : b0 ≤ 1 / 2 := by
        dsimp [b0]; nlinarith [(div_le_one hM_pos).mpr
          (by exact_mod_cast ℓ_mid.2 : ((ℓ_mid.1 + 1 : ℕ) : ℝ) ≤ (N0 + 3 : ℕ))]
      have hsub2 : {x : RefState | (1 : ℝ) / 4 < x.1 ∧ x.1 ≤ b0} ⊆ S_hi ∩ H.cell ℓ_mid :=
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, hcell_eq ▸ ⟨hlow_lt.trans hx1, hx2⟩⟩
      refine (lt_of_lt_of_le ?_ (measure_mono hsub2)).ne'
      rw [refLeb_Ioc_eq (by norm_num) (hle_half.trans (by norm_num))]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h14_lt)
  have hreal_pos :
      0 < (cexHistScheme.proj N0 cexObs0 cexInitBelief : Measure RefState).real S_hi :=
    ENNReal.toReal_pos hproj_pos.ne' (measure_ne_top _ _)
  have htv := abs_measureReal_sub_le_tvProbDist (cexHistScheme.proj N0 cexObs0 cexInitBelief)
    cexInitBelief hS_meas
  rw [hinit_zero, sub_zero, abs_of_pos hreal_pos] at htv; exact lt_of_lt_of_le hreal_pos htv

private theorem cexPerturbedScheme_proj_initBelief_ne (δ : ℝ) :
    (cexPerturbedScheme δ).proj 0 cexObs0 cexInitBelief ≠ cexInitBelief := fun heq ↦ by
  have hpos := cexPerturbedScheme_proj_initBelief_pos δ
  rw [heq, tvProbDist_self] at hpos; exact lt_irrefl 0 hpos

/-- Even when both $g(\cdot, u)$ and $V^*$ are globally classwise total-variation Lipschitz on all
of $\mathcal{I}$, for every $\alpha \in (0, 1)$ and any global Lipschitz constants
$L_g, L_V \ge 0$, there exists a valid measurable probability-preserving `ClassProjectionScheme`
into uniform histogram families on $[0, 1]$ satisfying `ReachableProjectionConsistency` with
$0 < \varepsilon_0^\Pi(\mathcal{R}) = \varepsilon_0^\Phi(\mathcal{R})$ such that
$\sup_{I \in \mathcal{R}} |V_0^*(I) - V^*(I)|$ strictly exceeds both
$((L_g + \alpha L_V) / (1 - \alpha)) \varepsilon_0^\Pi(\mathcal{R})$ and
$(L_g \varepsilon_0^\Pi(\mathcal{R}) + \alpha L_V \varepsilon_0^\Phi(\mathcal{R})) /
(1 - \alpha)$. -/
theorem counterexample_projected_filter_value_error_global_lipschitz {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) {L_g L_V : ℝ}
    (hg_lip : ∀ u : Unit,
      IsClasswiseTVLipschitz L_g (fun I : InfoSpace cexPartition ↦ filteredCost cexStageCost I u))
    (hV_lip : IsClasswiseTVLipschitz L_V (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁)) :
    ∃ P_scheme : ClassProjectionScheme cexPartition,
      ReachableProjectionConsistency P_scheme cexReachable ∧
      0 < globalProjError P_scheme cexReachable 0 ∧
      reachableFilterError cexPartition cexKernel cexZeroMassRef P_scheme cexReachable 0 =
        globalProjError P_scheme cexReachable 0 ∧
      supNormOn (ReachableInfoSet cexPartition cexReachable)
          (fun I ↦ approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀.le hα₁ I -
            bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) >
        ((L_g + α * L_V) / (1 - α)) * globalProjError P_scheme cexReachable 0 ∧
      supNormOn (ReachableInfoSet cexPartition cexReachable)
          (fun I ↦ approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀.le hα₁ I -
            bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) >
        (L_g * globalProjError P_scheme cexReachable 0 +
            α * L_V * reachableFilterError cexPartition cexKernel cexZeroMassRef P_scheme
              cexReachable 0) /
          (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hLg_nn : 0 ≤ L_g := (hg_lip ()).1; have hLV_nn : 0 ≤ L_V := hV_lip.1
  let C_lip : ℝ := (L_g + α * L_V) / (1 - α) + 1; have hC_pos : 0 < C_lip := by positivity
  let δ : ℝ := (α / 4) / C_lip; have hδ_pos : 0 < δ := by positivity
  let P_scheme := cexPerturbedScheme δ
  have hgpe_eq : globalProjError P_scheme cexReachable 0 =
      tvProbDist (P_scheme.proj 0 cexObs0 cexInitBelief) cexInitBelief := by
    refine le_antisymm ?_ (classProjError_cexReachable_zero P_scheme 0 ▸
      classProjError_le_globalProjError P_scheme cexReachable 0 cexObs0)
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨j, rfl⟩
    rcases cexObs_cases j with rfl | rfl
    · exact (classProjError_cexReachable_zero P_scheme 0).le
    · rw [classProjError_cexReachable_one]; exact tvProbDist_nonneg _ _
  have hgpe_pos : 0 < globalProjError P_scheme cexReachable 0 :=
    hgpe_eq ▸ cexPerturbedScheme_proj_initBelief_pos δ
  have hrfe_eq : reachableFilterError cexPartition cexKernel cexZeroMassRef P_scheme
      cexReachable 0 = globalProjError P_scheme cexReachable 0 := by
    refine le_antisymm (reachableFilterError_le_globalProjError _ _ _ P_scheme _
      isForwardClosedBeliefFamily_cexReachable 0) ?_
    have hmem : cexInitInfoState ∈ ReachableInfoSet cexPartition cexReachable :=
      reachableInfoSet_cexReachable_eq ▸ Set.mem_singleton _
    have hpos0 : 0 < infoObsProb cexPartition cexKernel cexInitInfoState () cexObs0 := by
      rw [infoObsProb_eq_classProb, show cexInitInfoState.belief = cexInitBelief from rfl,
        show cexObs0.1 = 0 from rfl, classProb_cexKernel_zero]; exact zero_lt_one
    have hle := tvProbDist_approxFilterUpdate_le_reachableFilterError cexPartition cexKernel
      cexZeroMassRef P_scheme cexReachable 0 hmem hpos0
    rw [approxFilterUpdate_apply, show filterUpdate cexPartition cexKernel cexZeroMassRef
        cexObs0.1 cexObs0.2 cexInitInfoState.belief () = cexInitBelief from
      filterUpdate_cexInitBelief_zero ()] at hle
    exact hgpe_eq ▸ hle
  have hgpe_lt_δ : globalProjError P_scheme cexReachable 0 < δ := by
    let N0 : ℕ := 3 * cexOddMult δ - 3; rw [hgpe_eq, cexPerturbedScheme_proj_zero_init]
    refine (tvProbDist_cexHistScheme_initBelief_le N0).trans_lt ?_
    have hN0 : (N0 : ℝ) + 3 = 3 * (2 * (⌈2 / δ⌉₊ : ℝ) + 3) := by
      exact_mod_cast (by dsimp [N0, cexOddMult]; omega : N0 + 3 = 3 * (2 * ⌈2 / δ⌉₊ + 3))
    rw [hN0, div_lt_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 / δ)) hδ_pos.le
    rw [div_mul_cancel₀ 2 hδ_pos.ne'] at hmul; nlinarith
  have hsup_ge : α / 2 ≤ supNormOn (ReachableInfoSet cexPartition cexReachable)
      (fun I ↦ approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀.le hα₁ I -
        bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) := by
    obtain ⟨hV0_nn, hfix⟩ := approxFixedPoint_nonneg_and_step P_scheme hα₀.le hα₁
    let V0 := approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀.le hα₁
    let I1 := approxInfoUpdate cexPartition cexKernel cexZeroMassRef P_scheme 0
      cexInitInfoState () cexObs0
    have hI1_ne : I1.belief ≠ cexInitBelief := by
      change P_scheme.proj 0 cexObs0
        (filterUpdate cexPartition cexKernel cexZeroMassRef 0 cexObs0.2 cexInitBelief ()) ≠ _
      rw [filterUpdate_cexInitBelief_zero]; exact cexPerturbedScheme_proj_initBelief_ne δ
    have hI1_cost : projectedStageCost cexStageCost P_scheme 0 I1 () = 1 / 2 := by
      rw [projectedStageCost_apply, show P_scheme.proj 0 I1.obsLabel I1.belief =
          P_scheme.proj 0 cexObs0 I1.belief from rfl, integral_cexStageCost,
        cexPerturbedScheme_proj_zero_of_ne δ hI1_ne]
      exact normHistCellMeasure_cex0_two_cexCostSet
    have hV_I1 : 1 / 2 ≤ V0 I1 := by
      linarith [hfix I1, hI1_cost, mul_nonneg hα₀.le (hV0_nn
        (approxInfoUpdate cexPartition cexKernel cexZeroMassRef P_scheme 0 I1 () cexObs0))]
    exact ge_supNormOn_init_of_nonneg hα₀.le hα₁ (by positivity) (by
      linarith [hfix cexInitInfoState, projectedStageCost_nonneg P_scheme cexInitInfoState,
        mul_le_mul_of_nonneg_left hV_I1 hα₀.le])
  have hbound_lt : ((L_g + α * L_V) / (1 - α)) * globalProjError P_scheme cexReachable 0 <
      α / 2 := by
    have h1 : ((L_g + α * L_V) / (1 - α)) * globalProjError P_scheme cexReachable 0 ≤ C_lip * δ :=
      (mul_le_mul_of_nonneg_left hgpe_lt_δ.le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) hδ_pos.le)
    linarith [mul_div_cancel₀ (α / 4) hC_pos.ne']
  have hcomb_eq : (L_g * globalProjError P_scheme cexReachable 0 +
        α * L_V * reachableFilterError cexPartition cexKernel cexZeroMassRef P_scheme
          cexReachable 0) / (1 - α) =
      ((L_g + α * L_V) / (1 - α)) * globalProjError P_scheme cexReachable 0 := by
    rw [hrfe_eq]; ring
  exact ⟨P_scheme, reachableProjectionConsistency_cexPerturbedScheme δ, hgpe_pos, hrfe_eq,
    lt_of_lt_of_le hbound_lt hsup_ge, hcomb_eq.symm ▸ lt_of_lt_of_le hbound_lt hsup_ge⟩

/-- Unconditional specialization of `counterexample_projected_filter_value_error_global_lipschitz`
at the canonical global Lipschitz constants $L_g = 1$ and $L_V = 1 / (1 - \alpha)$ of the
concrete $[0, 1]$ POMDP. -/
theorem counterexample_projected_filter_value_error_canonical_constants {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∀ u : Unit,
      IsClasswiseTVLipschitz 1 (fun I : InfoSpace cexPartition ↦ filteredCost cexStageCost I u)) ∧
    IsClasswiseTVLipschitz (1 / (1 - α)) (bellmanFixedPoint (cexExactDP α) hα₀.le hα₁) ∧
    ∃ P_scheme : ClassProjectionScheme cexPartition,
      ReachableProjectionConsistency P_scheme cexReachable ∧
      0 < globalProjError P_scheme cexReachable 0 ∧
      reachableFilterError cexPartition cexKernel cexZeroMassRef P_scheme cexReachable 0 =
        globalProjError P_scheme cexReachable 0 ∧
      supNormOn (ReachableInfoSet cexPartition cexReachable)
          (fun I ↦ approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀.le hα₁ I -
            bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) >
        ((1 + α * (1 / (1 - α))) / (1 - α)) * globalProjError P_scheme cexReachable 0 ∧
      supNormOn (ReachableInfoSet cexPartition cexReachable)
          (fun I ↦ approxBellmanFixedPoint (cexApproxDP P_scheme 0 α) hα₀.le hα₁ I -
            bellmanFixedPoint (cexExactDP α) hα₀.le hα₁ I) >
        (1 * globalProjError P_scheme cexReachable 0 +
            α * (1 / (1 - α)) * reachableFilterError cexPartition cexKernel cexZeroMassRef
              P_scheme cexReachable 0) /
          (1 - α) :=
  ⟨isClasswiseTVLipschitz_cexFilteredCost, isClasswiseTVLipschitz_cexExactValueFn hα₀.le hα₁,
    counterexample_projected_filter_value_error_global_lipschitz hα₀ hα₁
      isClasswiseTVLipschitz_cexFilteredCost (isClasswiseTVLipschitz_cexExactValueFn hα₀.le hα₁)⟩

end Papers.arxiv_2608_13825
