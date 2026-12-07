module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10018.PEMICore

/-!
# Computationally Efficient PEMI for Covariate-Dependent and Conformal Selection

Formalizes Section 3.1 (covariate-dependent selection rules), Section 3.2 (conformal $p$-value and
$e$-LOND selection rules), Sections 4.1–4.2 (concrete selection mechanisms), and Appendix A.1–A.2,
B.5–B.7 of `arXiv:2602.10018v1`:

1. **Covariate-dependent selection rules (§3.1, Appendix A.1, B.5)**:
   `IsCovariateDependent`, $y$-invariant reference/informative permutation sets (`covRefSet`,
   `covInfSet`), Proposition 1 (`prop_covariate`), Algorithm 1 (`alg1CovariatePEMI`) with
   selection-conditional coverage (`alg1_covariate_pemi_scc`), repaired Proposition 4(b)
   (`mem_pemiRandSetMC_covariate_iff` and `not_mem_pemiRandSetMC_of_orderStatistic_lt`), and the
   four concrete rules (`decisionDrivenSel`, `weightedQuantile` + `weightedQuantileCovSel`,
   `weightedAverageCovSel`, `uncertaintyOptCovSel`).
2. **Conformal selection (§3.2, Appendix A.2, B.6–B.7)**:
   `weightedConformalPValue` and equal-weight finite-sample validity
   (`weightedConformalPValue_valid_equal_weights`), causal adaptive threshold evaluation
   (`evalAdaptiveThreshold`, `evalAdaptiveThreshold_congr`) with explicit LOND, SAFFRON, and ADDIS
   rules, Proposition 2 (`prop_pvalue_threshold`), e-LOND on `Fin n_off ⊕ Fin (n + 1)` with
   Proposition 5 (`prop_elond_threshold`), and Algorithm 2 (`alg2ConformalPEMI`) with
   selection-conditional coverage.

## Main declarations

- `Papers.arxiv_2602_10018.IsCovariateDependent`, `Papers.arxiv_2602_10018.covRefSet`,
  `Papers.arxiv_2602_10018.covInfSet`, `Papers.arxiv_2602_10018.covDetSet`
- `Papers.arxiv_2602_10018.prop_covariate`, `Papers.arxiv_2602_10018.alg1CovariatePEMI`,
  `Papers.arxiv_2602_10018.alg1_covariate_pemi_scc`
- `Papers.arxiv_2602_10018.mem_pemiRandSetMC_covariate_iff`,
  `Papers.arxiv_2602_10018.not_mem_pemiRandSetMC_of_orderStatistic_lt`
- `Papers.arxiv_2602_10018.decisionDrivenSel`, `Papers.arxiv_2602_10018.weightedQuantile`,
  `Papers.arxiv_2602_10018.weightedQuantile_le_iff`,
  `Papers.arxiv_2602_10018.ge_weightedQuantile_iff`,
  `Papers.arxiv_2602_10018.weightedQuantileCovSel`,
  `Papers.arxiv_2602_10018.weightedAverageCovSel`,
  `Papers.arxiv_2602_10018.uncertaintyOptCovSel`
- `Papers.arxiv_2602_10018.weightedConformalPValue`,
  `Papers.arxiv_2602_10018.weightedConformalPValue_valid_equal_weights`
- `Papers.arxiv_2602_10018.evalAdaptiveThreshold`,
  `Papers.arxiv_2602_10018.londThresholdRule`,
  `Papers.arxiv_2602_10018.saffronThresholdRule`,
  `Papers.arxiv_2602_10018.addisThresholdRule`,
  `Papers.arxiv_2602_10018.prop_pvalue_threshold`
- `Papers.arxiv_2602_10018.elondSel`, `Papers.arxiv_2602_10018.prop_elond_threshold`,
  `Papers.arxiv_2602_10018.alg2ConformalPEMI`,
  `Papers.arxiv_2602_10018.alg2_conformal_pvalue_scc`,
  `Papers.arxiv_2602_10018.alg2_conformal_elond_scc`

## Source correspondence

- `instantiation.tex` §§3.1–3.2 (`prop: covariate`, Algorithm 1, `eq: selection pvalue`,
  `prop: pvalue threshold`, Algorithm 2, e-LOND).
- `real.tex` §§4.1–4.2 (decision-driven, weighted quantile/average, uncertainty optimization).
- `appendix.tex` §§A.1–A.2, B.5–B.7 (`prop: covariate_full`, `prop: elond threshold`).

## Formalization Notes

- Proposition 4(b) (`prop: covariate_full` (b), `appendix.tex:24–41, 578–641`) defines $e_R^*$
  using unknown $Y_{\pi(t)}$ and claims a two-point random threshold
  $q \in \{v_{(r^*-1)}, v_{(r^*)}\}$ matches $\{y : p_t^{\mathrm{rand}}(y) > \alpha\}$; this
  module establishes the exact pointwise randomized membership characterization and the
  upper-quantile exclusion bound.
- Weighted conformal $p$-value validity (`instantiation.tex:81–85`) is stated for general weights
  $w_i \ge 0$, which fails for unequal weights; `weightedConformalPValue_valid_equal_weights`
  formalizes the valid equal-weight case.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Shared finite-reference quantile inversion and SCC pullback helpers -/

section SharedHelpers

private noncomputable def infPermSub {ι : Type*} [DecidableEq ι] {M : ℕ}
    (R : Finset (Option (Fin M))) (πs : Fin M → Equiv.Perm ι) (i₀ : ι) : Finset (Fin M) :=
  Finset.univ.filter fun m : Fin M ↦ some m ∈ R ∧ πs m i₀ ≠ i₀

private lemma infPermSub_card_le {ι : Type*} [DecidableEq ι] {M : ℕ}
    {R : Finset (Option (Fin M))} (hnone : none ∈ R)
    (πs : Fin M → Equiv.Perm ι) (i₀ : ι) :
    (infPermSub R πs i₀).card + 1 ≤ R.card := by
  have hsub : insert none ((infPermSub R πs i₀).map ⟨some, Option.some_injective _⟩) ⊆ R := by
    intro o ho
    rcases Finset.mem_insert.1 ho with rfl | hm
    · exact hnone
    · rcases Finset.mem_map.1 hm with ⟨m, hmB, rfl⟩
      exact (Finset.mem_filter.1 hmB).2.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at hcard
  omega

private lemma card_filter_optPermAct {𝒳 𝒴 ι : Type*} [DecidableEq ι] {M : ℕ}
    (R : Finset (Option (Fin M))) (hnone : none ∈ R) (πs : Fin M → Equiv.Perm ι)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (P : 𝒳 × 𝒴 → Prop) [DecidablePred P]
    (hself : P ((z i₀).1, y)) :
    (R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)).card =
      (R.card - (infPermSub R πs i₀).card) +
        ((infPermSub R πs i₀).filter fun m ↦ P (z (πs m i₀))).card := by
  classical
  let B := infPermSub R πs i₀
  let Q : Option (Fin M) → Prop := fun o ↦ ∃ m ∈ B, o = some m
  have hQ_eq : R.filter Q = B.map ⟨some, Option.some_injective _⟩ := by
    ext (_ | m)
    · simp [Q]
    · simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
        Option.some.injEq, Q, B, infPermSub, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, m', hm', heq⟩ ↦ ⟨m', hm', heq.symm⟩,
        fun ⟨m', hm', heq⟩ ↦ ⟨heq ▸ hm'.1, m', hm', heq.symm⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := R) Q
  rw [hQ_eq, Finset.card_map] at hpart
  have hnotQ_fix : ∀ o ∈ R.filter (fun o ↦ ¬ Q o),
      pemiPermute i₀ z y (optPermAct πs o) i₀ = ((z i₀).1, y) := by
    intro o ho
    rcases Finset.mem_filter.1 ho with ⟨hoR, hnotQ⟩
    rcases o with _ | m
    · simp
    · have hfix : πs m i₀ = i₀ := by
        by_contra hne
        exact hnotQ ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, ⟨hoR, hne⟩⟩, rfl⟩
      simp [pemiPermute_apply, hfix]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)) Q
  have hnotQ_eq : (R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)).filter
      (fun o ↦ ¬ Q o) = R.filter (fun o ↦ ¬ Q o) := by
    ext o
    simp only [Finset.mem_filter]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [hnotQ_fix o (Finset.mem_filter.2 h)]
    exact hself
  have hQ_sub : (R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)).filter Q =
      (B.filter fun m ↦ P (z (πs m i₀))).map ⟨some, Option.some_injective _⟩ := by
    ext (_ | m)
    · simp [Q]
    · simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
        Option.some.injEq, Q, B, infPermSub, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hP⟩, m', hm', heq⟩
        subst heq
        simp only [pemiPermute_apply, optPermAct_some, replaceAt_of_ne _ _ _ hm'.2] at hP
        exact ⟨m, ⟨hm', hP⟩, rfl⟩
      · rintro ⟨m', ⟨hm', hP⟩, heq⟩
        subst heq
        refine ⟨⟨hm'.1, ?_⟩, m', hm', rfl⟩
        simpa [pemiPermute_apply, optPermAct_some, replaceAt_of_ne _ _ _ hm'.2] using hP
  rw [hQ_sub, hnotQ_eq, Finset.card_map] at hsplit
  have hB_le : B.card ≤ R.card := Nat.le_of_succ_le (infPermSub_card_le hnone πs i₀)
  dsimp only [B] at hpart hsplit
  omega

private lemma mem_pemiDetSetMC_iff_of_ref_eq {𝒳 𝒴 ι : Type*} [DecidableEq ι] {M : ℕ}
    {sel : (ι → 𝒳 × 𝒴) → Bool} (v : 𝒳 × 𝒴 → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {y : 𝒴} {R : Finset (Option (Fin M))} (hnone : none ∈ R)
    (hR_eq : pemiRefOpt sel i₀ z y πs = R) :
    y ∈ pemiDetSetMC sel (fun w ↦ v (w i₀)) i₀ z πs α ↔
      let B := infPermSub R πs i₀
      let β : ℝ≥0∞ := (Nat.ceil ((1 - α) * (R.card : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞)
      (v ((z i₀).1, y) : EReal) ≤ conformalQuantile β fun m : B ↦ v (z (πs m.1 i₀)) := by
  classical
  simp only [mem_pemiDetSetMC_iff, pemiPValueMC_def]
  rw [hR_eq]
  let B := infPermSub R πs i₀
  have hR1 : 1 ≤ R.card := Finset.one_le_card.2 ⟨none, hnone⟩
  have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 hR1
  have hBR : Fintype.card B ≤ R.card := by
    simpa [Fintype.card_coe] using Nat.le_of_succ_le (infPermSub_card_le hnone πs i₀)
  have h1 : v (pemiPermute i₀ z y 1 i₀) = v ((z i₀).1, y) := by simp [pemiPermute_apply]
  have hnat := card_filter_optPermAct R hnone πs i₀ z y
    (fun p ↦ v ((z i₀).1, y) ≤ v p) le_rfl
  have hsub : ((B.filter fun m ↦ v ((z i₀).1, y) ≤ v (z (πs m i₀))).card : ℝ) =
      ((Finset.univ.filter fun m : B ↦ v ((z i₀).1, y) ≤ v (z (πs m.1 i₀))).card : ℝ) := by
    congr 1
    refine Finset.card_bij (fun m hm ↦ ⟨m, (Finset.mem_filter.1 hm).1⟩)
      (fun _ hm ↦ by simp [(Finset.mem_filter.1 hm).2])
      (fun _ _ _ _ h ↦ Subtype.mk.inj h) ?_
    intro ⟨m, hmB⟩ hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨m, Finset.mem_filter.2 ⟨hmB, hm⟩, rfl⟩
  have hBcoe : (B.card : ℝ) = Fintype.card B := by exact_mod_cast (Fintype.card_coe B).symm
  simp only [h1]
  rw [lt_div_iff₀ hRpos, hnat, Nat.cast_add,
    Nat.cast_sub (Nat.le_of_succ_le (infPermSub_card_le hnone πs i₀)), hsub, hBcoe,
    ← le_conformalQuantile_div_iff (fun m : B ↦ v (z (πs m.1 i₀))) hα0 hα1 hR1 hBR
      (v ((z i₀).1, y))]
  simp only [Fintype.card_coe]
  rfl

private lemma pemiDetSetMC_scc_pullback {Ω 𝒳 𝒴 ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite ι] [DecidableEq ι]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Obs : Ω → (ι → 𝒳 × 𝒴)} (hObs_meas : Measurable Obs)
    (hObs_inv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm ι)) (μ.map Obs))
    {sel : (ι → 𝒳 × 𝒴) → Bool} (hsel_meas : Measurable sel)
    {v : 𝒳 × 𝒴 → ℝ} (hv_meas : Measurable v) (i₀ : ι)
    {α : ℝ} (hα0 : 0 ≤ α) {M : ℕ}
    {predSet : (ι → 𝒳 × 𝒴) → (Fin M → Equiv.Perm ι) → Set 𝒴}
    (hpred_eq : ∀ z πs,
      pemiDetSetMC sel (fun w ↦ v (w i₀)) i₀ z πs α = predSet z πs)
    (hpos : μ {ω : Ω | sel (Obs ω) = true} ≠ 0) :
    let Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm ι))
    ((μ.prod Q)[|{p : Ω × (Fin M → Equiv.Perm ι) | sel (Obs p.1) = true}]).real
      {p : Ω × (Fin M → Equiv.Perm ι) | (Obs p.1 i₀).2 ∈ predSet (Obs p.1) p.2} ≥
      1 - α := by
  have : Fintype ι := Fintype.ofFinite ι
  let _ : MeasurableSpace (DomMulAct (Equiv.Perm ι)) := ⊤
  have _ : MeasurableSingletonClass (DomMulAct (Equiv.Perm ι)) := ⟨fun _ ↦ trivial⟩
  let Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm ι))
  let Q_G := Measure.pi fun _ : Fin M ↦
    uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm ι)))
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm ι))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm ι)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  let P := μ.map Obs
  have hP_pos : P {z | sel z = true} ≠ 0 := by
    change (μ.map Obs) (sel ⁻¹' {true}) ≠ 0
    rw [Measure.map_apply hObs_meas (hsel_meas (measurableSet_singleton true))]
    exact hpos
  have hV_meas : Measurable fun z : ι → 𝒳 × 𝒴 ↦ v (z i₀) :=
    hv_meas.comp (measurable_pi_apply i₀)
  have hmc := cond_measureReal_prod_selMCPValue_le (M := M) hObs_inv hsel_meas hV_meas hα0 hP_pos
  have hmk_single : Measurable (DomMulAct.mk : Equiv.Perm ι → DomMulAct (Equiv.Perm ι)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmk_meas : Measurable (fun πs : Fin M → Equiv.Perm ι ↦ fun m ↦ DomMulAct.mk (πs m)) :=
    measurable_pi_iff.2 fun m ↦ hmk_single.comp (measurable_pi_apply m)
  have hQ_map : Q.map (fun πs m ↦ DomMulAct.mk (πs m)) = Q_G := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hmk_meas (MeasurableSet.univ_pi hs)]
    have hpre_pi : (fun πs : Fin M → Equiv.Perm ι ↦ fun m ↦ DomMulAct.mk (πs m)) ⁻¹'
        Set.univ.pi s = Set.univ.pi fun m ↦ DomMulAct.mk ⁻¹' s m := by
      ext πs; simp
    rw [hpre_pi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← DomMulAct.mk.bijective.bijOn_univ.map_uniformOn,
      Measure.map_apply hmk_single (hs m)]
  let Φ : Ω × (Fin M → Equiv.Perm ι) → (ι → 𝒳 × 𝒴) × (Fin M → DomMulAct (Equiv.Perm ι)) :=
    Prod.map Obs (fun πs m ↦ DomMulAct.mk (πs m))
  have hΦ : Measurable Φ := hObs_meas.prodMap hmk_meas
  have hprod_map : (μ.prod Q).map Φ = P.prod Q_G := by
    rw [← Measure.map_prod_map μ Q hObs_meas hmk_meas, hQ_map]
  let S₀ : Set (ι → 𝒳 × 𝒴) := {z | sel z = true}
  let S : Set ((ι → 𝒳 × 𝒴) × (Fin M → DomMulAct (Equiv.Perm ι))) := {q | sel q.1 = true}
  let E : Set ((ι → 𝒳 × 𝒴) × (Fin M → DomMulAct (Equiv.Perm ι))) :=
    {q | selMCPValue sel (fun w ↦ v (w i₀)) q.1 q.2 ≤ α}
  have hS₀_meas : MeasurableSet S₀ := hsel_meas (measurableSet_singleton true)
  have hS_meas : MeasurableSet S := hS₀_meas.preimage measurable_fst
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_selMCPValue hsel_meas hV_meas) measurable_const
  have hcond_eq :
      ((μ.prod Q)[|Φ ⁻¹' S]).real (Φ ⁻¹' E) = ((P.prod Q_G)[|S]).real E := by
    rw [Measure.real, Measure.real, ProbabilityTheory.cond_apply (hS_meas.preimage hΦ),
      ProbabilityTheory.cond_apply hS_meas, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ← Set.preimage_inter,
      ← Measure.map_apply hΦ (hS_meas.inter hE_meas), ← Measure.map_apply hΦ hS_meas, hprod_map]
  have hcompl :
      ((μ.prod Q)[|Φ ⁻¹' S]).real (Φ ⁻¹' E) +
        ((μ.prod Q)[|Φ ⁻¹' S]).real (Φ ⁻¹' E)ᶜ = 1 := by
    have : IsProbabilityMeasure ((μ.prod Q)[|Φ ⁻¹' S]) :=
      ProbabilityTheory.cond_isProbabilityMeasure (by
        rw [← Measure.map_apply hΦ hS_meas, hprod_map]
        have hS_prod : S = S₀ ×ˢ Set.univ := by ext ⟨z, gs⟩; simp [S, S₀]
        rw [hS_prod, Measure.prod_prod, measure_univ, mul_one]
        exact hP_pos)
    exact probReal_add_probReal_compl (hE_meas.preimage hΦ)
  have hcov_sub : (Φ ⁻¹' E)ᶜ ⊆
      {p : Ω × (Fin M → Equiv.Perm ι) | (Obs p.1 i₀).2 ∈ predSet (Obs p.1) p.2} := by
    intro ⟨ω, πs⟩ hp
    simp only [Set.mem_compl_iff, Set.mem_preimage, Φ, Prod.map_apply, E,
      Set.mem_ofPred_eq, not_le] at hp
    change (Obs ω i₀).2 ∈ predSet (Obs ω) πs
    rw [← hpred_eq (Obs ω) πs, mem_pemiDetSetMC_true_label]
    exact hp
  have hmono := measureReal_mono hcov_sub (measure_ne_top ((μ.prod Q)[|Φ ⁻¹' S]) _)
  rw [hcond_eq] at hcompl
  change 1 - α ≤ ((μ.prod Q)[|Φ ⁻¹' S]).real _
  linarith

end SharedHelpers

/-! ### Section 3.1: Covariate-dependent selection rules -/

section CovariateDependent

variable {𝒳 𝒴 ι : Type*}

/-- A selection rule is *covariate-dependent* if its decision depends only on the covariate
sequence `i ↦ (z i).1` and not on the response values `i ↦ (z i).2`. -/
def IsCovariateDependent (sel : (ι → 𝒳 × 𝒴) → Bool) : Prop :=
  ∃ selX : (ι → 𝒳) → Bool, ∀ z : ι → 𝒳 × 𝒴, sel z = selX (fun i ↦ (z i).1)

/-- Definitional equation for `IsCovariateDependent`. -/
theorem isCovariateDependent_def (sel : (ι → 𝒳 × 𝒴) → Bool) :
    IsCovariateDependent sel =
      ∃ selX : (ι → 𝒳) → Bool, ∀ z : ι → 𝒳 × 𝒴, sel z = selX (fun i ↦ (z i).1) := by
  rfl

/-- Characterization of `IsCovariateDependent`. -/
@[simp, grind =]
theorem isCovariateDependent_iff (sel : (ι → 𝒳 × 𝒴) → Bool) :
    IsCovariateDependent sel ↔
      ∃ selX : (ι → 𝒳) → Bool, ∀ z : ι → 𝒳 × 𝒴, sel z = selX (fun i ↦ (z i).1) := by
  exact Iff.rfl

/-- Under `IsCovariateDependent sel`, permuting the label-imputed sequence `replaceAt i₀ z y` by
`π` yields the exact same selection outcome as permuting `z` directly. -/
theorem IsCovariateDependent.sel_pemiPermute [DecidableEq ι] {sel : (ι → 𝒳 × 𝒴) → Bool}
    (hsel : IsCovariateDependent sel) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (π : Equiv.Perm ι) :
    sel (pemiPermute i₀ z y π) = sel (DomMulAct.mk π • z) := by
  rcases hsel with ⟨selX, hselX⟩
  rw [hselX, hselX]
  congr 1
  ext i
  simp [pemiPermute_apply, replaceAt_fst, DomMulAct.smul_apply]

/-- The $y$-independent Monte Carlo reference index set `\widehat{R}_t \subseteq Option (Fin M)`
for covariate-dependent selection rules (`eq: AtBt_main`). -/
noncomputable def covRefSet {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) : Finset (Option (Fin M)) := by
  classical
  exact Finset.univ.filter fun o : Option (Fin M) ↦
    o = none ∨ sel (DomMulAct.mk (optPermAct πs o) • z) = true

/-- The informative Monte Carlo permutation subset `B_t = {m : Fin M | S_t(π_m) = 1 ∧ π_m(i₀) ≠ i₀}`
for covariate-dependent selection rules (`eq: AtBt_main`). -/
noncomputable def covInfSet [DecidableEq ι] {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι)
    (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) : Finset (Fin M) :=
  Finset.univ.filter fun m : Fin M ↦ sel (DomMulAct.mk (πs m) • z) = true ∧ πs m i₀ ≠ i₀

/-- Membership characterization for `covRefSet`. -/
@[simp] theorem mem_covRefSet_iff {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (o : Option (Fin M)) :
    o ∈ covRefSet sel z πs ↔ o = none ∨ sel (DomMulAct.mk (optPermAct πs o) • z) = true := by
  classical simp [covRefSet]

/-- Membership characterization for `covInfSet`. -/
@[simp] theorem mem_covInfSet_iff [DecidableEq ι] {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι)
    (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) (m : Fin M) :
    m ∈ covInfSet sel i₀ z πs ↔ sel (DomMulAct.mk (πs m) • z) = true ∧ πs m i₀ ≠ i₀ := by
  simp [covInfSet]

/-- For any covariate-dependent selection rule, `pemiRefOpt` is independent of the imputed label
`y` and equals `covRefSet`. -/
theorem pemiRefOpt_eq_covRefSet [DecidableEq ι] {M : ℕ} {sel : (ι → 𝒳 × 𝒴) → Bool}
    (hsel : IsCovariateDependent sel) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴)
    (πs : Fin M → Equiv.Perm ι) :
    pemiRefOpt sel i₀ z y πs = covRefSet sel z πs := by
  classical
  ext o
  simp [mem_pemiRefOpt_iff, covRefSet, hsel.sel_pemiPermute]

/-- Closed-form deterministic PEMI prediction set for covariate-dependent selection rules
(`prop: covariate`, `instantiation.tex:40-41`). -/
noncomputable def covDetSet [DecidableEq ι] {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (v : 𝒳 × 𝒴 → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) (α : ℝ) : Set 𝒴 :=
  let R := covRefSet sel z πs
  let B := covInfSet sel i₀ z πs
  let β : ℝ≥0∞ := (Nat.ceil ((1 - α) * (R.card : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞)
  {y : 𝒴 | (v ((z i₀).1, y) : EReal) ≤ conformalQuantile β fun m : B ↦ v (z (πs m.1 i₀))}

private lemma covInfSet_eq_infPermSub [DecidableEq ι] {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) :
    covInfSet sel i₀ z πs = infPermSub (covRefSet sel z πs) πs i₀ := by
  classical
  ext m
  simp [covInfSet, infPermSub, covRefSet]

/-- **Proposition 1 (`prop: covariate`, `instantiation.tex:29–42`)**: for any covariate-dependent
selection rule `sel`, confidence level `0 ≤ α < 1`, and last-point score `v : 𝒳 × 𝒴 → ℝ`,
`pemiDetSetMC` coincides with the closed-form quantile set `covDetSet`. -/
theorem prop_covariate [DecidableEq ι] {M : ℕ} {sel : (ι → 𝒳 × 𝒴) → Bool}
    (hsel : IsCovariateDependent sel) (v : 𝒳 × 𝒴 → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    pemiDetSetMC sel (fun w ↦ v (w i₀)) i₀ z πs α = covDetSet sel v i₀ z πs α := by
  ext y
  have hnone : none ∈ covRefSet sel z πs := by classical simp [covRefSet]
  rw [mem_pemiDetSetMC_iff_of_ref_eq v i₀ z πs hα0 hα1 hnone
    (pemiRefOpt_eq_covRefSet hsel i₀ z y πs), covDetSet, Set.mem_ofPred_eq,
    ← covInfSet_eq_infPermSub]

/-- **Algorithm 1 (`alg: covariate dependent jomi online`, `instantiation.tex:47–67`)**:
computes the closed-form deterministic PEMI prediction set for covariate-dependent selection. -/
noncomputable def alg1CovariatePEMI [DecidableEq ι] {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (v : 𝒳 × 𝒴 → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) (α : ℝ) : Set 𝒴 :=
  covDetSet sel v i₀ z πs α

/-- **Selection-conditional coverage of Algorithm 1**: under an exchangeable process `Z` and a
covariate-dependent selection rule `sel`, `alg1CovariatePEMI` achieves selection-conditional
coverage at least `1 - α` for `0 ≤ α < 1`. -/
theorem alg1_covariate_pemi_scc {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → 𝒳 × 𝒴}
    {n M : ℕ} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool} (hsel_cov : IsCovariateDependent sel)
    (hsel_meas : Measurable sel) {v : 𝒳 × 𝒴 → ℝ} (hv_meas : Measurable v)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpos : μ {ω : Ω | sel (obsPrefix Z n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    let Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
    ((μ.prod Q)[|{p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        sel (obsPrefix Z n p.1) = true}]).real
      {p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        (Z n p.1).2 ∈ alg1CovariatePEMI sel v (Fin.last n) (obsPrefix Z n p.1) p.2 α} ≥
      1 - α := by
  let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hP_inv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1))))
      (μ.map (obsPrefix Z n)) := by
    rw [map_obsPrefix_eq_prefixLaw]
    exact isGroupInvariantLaw_domMulAct_prefixLaw hexch fun i ↦ (hZ i).aemeasurable
  simpa [alg1CovariatePEMI, obsPrefix_apply] using
    pemiDetSetMC_scc_pullback (measurable_obsPrefix hZ) hP_inv hsel_meas hv_meas
      (Fin.last n) hα0
      (fun z πs ↦ prop_covariate hsel_cov v (Fin.last n) z πs hα0 hα1) hpos

/-! ### Repaired Proposition 4(b): Randomized covariate-dependent PEMI characterization -/

/-- **Exact pointwise characterization of randomized covariate-dependent PEMI** (repaired
Proposition `prop: covariate_full` (b), `appendix.tex:24–41`): for any `y : 𝒴` and `u : ℝ`,
`y ∈ pemiRandSetMC` iff
`α * |R_t| < n_{>}(v(X_t, y)) + u * ((|R_t| - |B_t|) + n_{=}(v(X_t, y)))`. -/
theorem mem_pemiRandSetMC_covariate_iff [DecidableEq ι] {M : ℕ} {sel : (ι → 𝒳 × 𝒴) → Bool}
    (hsel : IsCovariateDependent sel) (v : 𝒳 × 𝒴 → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (u α : ℝ) (y : 𝒴) :
    y ∈ pemiRandSetMC sel (fun w ↦ v (w i₀)) i₀ z πs u α ↔
      let R := covRefSet sel z πs
      let B := covInfSet sel i₀ z πs
      let s := v ((z i₀).1, y)
      let nGt := ((B.filter fun m ↦ s < v (z (πs m i₀))).card : ℝ)
      let nEqB := ((B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℝ)
      α * (R.card : ℝ) < nGt + u * (((R.card : ℝ) - (B.card : ℝ)) + nEqB) := by
  classical
  simp only [mem_pemiRandSetMC_iff, pemiRandPValueMC_def]
  rw [pemiRefOpt_eq_covRefSet hsel]
  let R := covRefSet sel z πs
  let B := covInfSet sel i₀ z πs
  let s := v ((z i₀).1, y)
  have hnone : none ∈ R := by simp [R, covRefSet]
  have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.one_le_card.2 ⟨none, hnone⟩)
  rw [lt_div_iff₀ hRpos]
  have hB_eq : B = infPermSub R πs i₀ := covInfSet_eq_infPermSub sel i₀ z πs
  have hB_le : B.card ≤ R.card := by
    rw [hB_eq]; exact Nat.le_of_succ_le (infPermSub_card_le hnone πs i₀)
  have hGt_eq : (R.filter fun o ↦
      v (pemiPermute i₀ z y 1 i₀) < v (pemiPermute i₀ z y (optPermAct πs o) i₀)).card =
      (B.filter fun m ↦ s < v (z (πs m i₀))).card := by
    symm
    refine Finset.card_bij (fun m _ ↦ some m) ?_ (fun _ _ _ _ h ↦ Option.some_injective _ h) ?_
    · intro m hm
      rcases Finset.mem_filter.1 hm with ⟨hmB, hlt⟩
      rcases Finset.mem_filter.1 hmB with ⟨_, hselm, hne⟩
      refine Finset.mem_filter.2 ⟨by simp [R, covRefSet, hselm], ?_⟩
      simpa [pemiPermute_apply, replaceAt_of_ne _ _ _ hne, s] using hlt
    · intro o ho
      rcases Finset.mem_filter.1 ho with ⟨hoR, hlt⟩
      rcases o with _ | m
      · exfalso; simp at hlt
      · by_cases hfix : πs m i₀ = i₀
        · exfalso; simp [pemiPermute_apply, hfix] at hlt
        · simp only [R, covRefSet, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq,
            false_or, optPermAct_some] at hoR
          simp only [pemiPermute_apply, Equiv.Perm.coe_one, id_eq, replaceAt_self,
            optPermAct_some, replaceAt_of_ne _ _ _ hfix] at hlt
          exact ⟨m, Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ m, ⟨hoR, hfix⟩⟩, hlt⟩, rfl⟩
  have h1 : v (pemiPermute i₀ z y 1 i₀) = s := by simp [pemiPermute_apply, s]
  have hEq_nat : (R.filter fun o ↦
      v (pemiPermute i₀ z y (optPermAct πs o) i₀) = v (pemiPermute i₀ z y 1 i₀)).card =
      (R.card - B.card) + (B.filter fun m ↦ v (z (πs m i₀)) = s).card := by
    simp only [h1]
    simpa [hB_eq] using card_filter_optPermAct R hnone πs i₀ z y (fun p ↦ v p = s) rfl
  rw [hGt_eq, hEq_nat, Nat.cast_add, Nat.cast_sub hB_le]

/-- **Upper-quantile exclusion for randomized covariate-dependent PEMI**: whenever
`1 ≤ k = ⌈(1 - α) |R_t|⌉₊ ≤ |B_t|` and `v(X_t, y)` strictly exceeds the `(k - 1)`-th order
statistic of `{v(X_{π_m(i₀)}, Y_{π_m(i₀)})}_{m ∈ B_t}`, `y` is excluded from `pemiRandSetMC` for
every tie-breaker `u ≤ 1`. -/
theorem not_mem_pemiRandSetMC_of_orderStatistic_lt [DecidableEq ι] {M : ℕ}
    {sel : (ι → 𝒳 × 𝒴) → Bool} (hsel : IsCovariateDependent sel) (v : 𝒳 × 𝒴 → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) {α u : ℝ}
    (hα1 : α < 1) (hu1 : u ≤ 1)
    (hk_le : Nat.ceil ((1 - α) * ((covRefSet sel z πs).card : ℝ)) ≤
      (covInfSet sel i₀ z πs).card)
    {y : 𝒴}
    (hlt : Fintype.orderStatistic
        ⟨Nat.ceil ((1 - α) * ((covRefSet sel z πs).card : ℝ)) - 1, by
          have hpos : 0 < (1 - α) * ((covRefSet sel z πs).card : ℝ) := by
            have hR1 : 1 ≤ (covRefSet sel z πs).card :=
              Finset.one_le_card.2 ⟨none, by classical simp [covRefSet]⟩
            exact mul_pos (sub_pos.2 hα1) (Nat.cast_pos.2 hR1)
          simp only [Fintype.card_coe]
          exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.ceil_pos.2 hpos) Nat.one_pos) hk_le⟩
        (fun m : covInfSet sel i₀ z πs ↦ v (z (πs m.1 i₀))) < v ((z i₀).1, y)) :
    y ∉ pemiRandSetMC sel (fun w ↦ v (w i₀)) i₀ z πs u α := by
  classical
  rw [mem_pemiRandSetMC_covariate_iff hsel]
  dsimp only
  let R := covRefSet sel z πs
  let B := covInfSet sel i₀ z πs
  let s := v ((z i₀).1, y)
  let k := Nat.ceil ((1 - α) * (R.card : ℝ))
  have hR1 : 1 ≤ R.card := Finset.one_le_card.2 ⟨none, by simp [R, covRefSet]⟩
  have hk_pos : 1 ≤ k := Nat.ceil_pos.2 (mul_pos (sub_pos.2 hα1) (Nat.cast_pos.2 hR1))
  have hB_le : B.card ≤ R.card := by
    have hsub : B = infPermSub R πs i₀ := covInfSet_eq_infPermSub sel i₀ z πs
    rw [hsub]
    exact Nat.le_of_succ_le (infPermSub_card_le (by simp [R, covRefSet]) πs i₀)
  have hord := (Fintype.orderStatistic_lt_iff _ (fun m : B ↦ v (z (πs m.1 i₀))) s).1 hlt
  have hlt_sub : (Finset.univ.filter fun m : B ↦ v (z (πs m.1 i₀)) < s).card =
      (B.filter fun m ↦ v (z (πs m i₀)) < s).card := by
    refine Finset.card_bij (fun m _ ↦ m.1)
      (fun m hm ↦ Finset.mem_filter.2 ⟨m.2, (Finset.mem_filter.1 hm).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    intro m hm
    rcases Finset.mem_filter.1 hm with ⟨hmB, hlt'⟩
    exact ⟨⟨m, hmB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩, rfl⟩
  have hpartB := Finset.card_filter_add_card_filter_not (s := B) (fun m ↦ v (z (πs m i₀)) < s)
  have hge_eq : B.filter (fun m ↦ ¬ v (z (πs m i₀)) < s) =
      B.filter (fun m ↦ s < v (z (πs m i₀))) ∪ B.filter (fun m ↦ v (z (πs m i₀)) = s) := by
    ext m
    simp only [Finset.mem_filter, not_lt, Finset.mem_union]
    exact ⟨fun ⟨hmB, hle⟩ ↦ hle.lt_or_eq.imp (fun h ↦ ⟨hmB, h⟩) (fun h ↦ ⟨hmB, h.symm⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.le⟩) (fun h2 ↦ ⟨h2.1, h2.2.ge⟩)⟩
  have hdisj : Disjoint (B.filter fun m ↦ s < v (z (πs m i₀)))
      (B.filter fun m ↦ v (z (πs m i₀)) = s) := by
    rw [Finset.disjoint_filter]
    exact fun _ _ h1 h2 ↦ h1.ne h2.symm
  rw [hge_eq, Finset.card_union_of_disjoint hdisj] at hpartB
  have hsum_le : (B.filter fun m ↦ s < v (z (πs m i₀))).card +
      (B.filter fun m ↦ v (z (πs m i₀)) = s).card ≤ B.card - k := by
    have : k - 1 < (B.filter fun m ↦ v (z (πs m i₀)) < s).card := hlt_sub ▸ hord
    omega
  have hle_ceil : (1 - α) * (R.card : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hsum_real : ((B.filter fun m ↦ s < v (z (πs m i₀))).card : ℝ) +
      ((B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℝ) ≤ (B.card : ℝ) - (k : ℝ) := by
    have h1 : (((B.filter fun m ↦ s < v (z (πs m i₀))).card +
        (B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℕ) : ℝ) ≤ ((B.card - k : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    rw [Nat.cast_add, Nat.cast_sub hk_le] at h1
    exact h1
  have hnonneg : (0 : ℝ) ≤ ((R.card : ℝ) - (B.card : ℝ)) +
      ((B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℝ) := by
    have : (B.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hB_le
    linarith [show (0 : ℝ) ≤ ((B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℝ) by positivity]
  have hmul_u : u * (((R.card : ℝ) - (B.card : ℝ)) +
      ((B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℝ)) ≤
      1 * (((R.card : ℝ) - (B.card : ℝ)) +
        ((B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℝ)) :=
    mul_le_mul_of_nonneg_right hu1 hnonneg
  have hα_split : (1 - α) * (R.card : ℝ) = (R.card : ℝ) - α * (R.card : ℝ) := by ring
  intro hlt_bad
  change α * (R.card : ℝ) < ((B.filter fun m ↦ s < v (z (πs m i₀))).card : ℝ) +
    u * (((R.card : ℝ) - (B.card : ℝ)) +
      ((B.filter fun m ↦ v (z (πs m i₀)) = s).card : ℝ)) at hlt_bad
  linarith

/-! ### Four concrete covariate-dependent selection rules (§3.1 & §4.1) -/

/-- Recursive step function for the decision-driven selection rule
`S_k = 𝟙{μ̂(x_k) ≥ τ₁ + (1/τ₀) ∑_{i < k} S_i}` (`real.tex:43`). -/
noncomputable def decisionDrivenStep (μhat : 𝒳 → ℝ) (τ₀ τ₁ : ℝ) (x : ℕ → 𝒳) (k : ℕ) : Bool :=
  let past := ∑ i : Fin k, if decisionDrivenStep μhat τ₀ τ₁ x i.val then (1 : ℝ) else 0
  decide (μhat (x k) ≥ τ₁ + (1 / τ₀) * past)
termination_by k
decreasing_by exact i.isLt

/-- Decision-driven selection rule at time `t = n + 1` (`real.tex:43`). -/
noncomputable def decisionDrivenSel {n : ℕ} (μhat : 𝒳 → ℝ) (τ₀ τ₁ : ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) : Bool :=
  decisionDrivenStep μhat τ₀ τ₁
    (fun i ↦ if h : i < n + 1 then (z ⟨i, h⟩).1 else (z (Fin.last n)).1) n

/-- `decisionDrivenSel` is covariate-dependent. -/
theorem isCovariateDependent_decisionDrivenSel {n : ℕ} (μhat : 𝒳 → ℝ) (τ₀ τ₁ : ℝ) :
    IsCovariateDependent (decisionDrivenSel (n := n) (𝒴 := 𝒴) μhat τ₀ τ₁) :=
  ⟨fun x ↦ decisionDrivenStep μhat τ₀ τ₁
    (fun i ↦ if h : i < n + 1 then x ⟨i, h⟩ else x (Fin.last n)) n, fun _ ↦ rfl⟩

/-- Weighted empirical quantile `wQ(β; w, v) := sInf {z : ℝ | β * ∑ w_i ≤ ∑ w_i 𝟙{v_i ≤ z}}`
(`instantiation.tex:18, 236`). -/
noncomputable def weightedQuantile {κ : Type*} [Fintype κ] (β : ℝ) (w v : κ → ℝ) : ℝ :=
  sInf {z : ℝ | β * (∑ i : κ, w i) ≤ ∑ i : κ, if v i ≤ z then w i else 0}

private lemma weightedQuantile_set_bddBelow {κ : Type*} [Fintype κ] {β : ℝ} {w v : κ → ℝ}
    (_hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) (hβ0 : 0 < β) :
    BddBelow {z : ℝ | β * (∑ i : κ, w i) ≤ ∑ i : κ, if v i ≤ z then w i else 0} := by
  have hne : (Finset.univ : Finset κ).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hw_pos
  refine ⟨Finset.univ.inf' hne v, fun z hz ↦ ?_⟩
  change β * (∑ i : κ, w i) ≤ _ at hz
  by_contra hlt
  push Not at hlt
  have hsum0 : (∑ i : κ, if v i ≤ z then w i else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    simp [not_le.2 (lt_of_lt_of_le hlt (Finset.inf'_le v (Finset.mem_univ i)))]
  rw [hsum0] at hz; linarith [mul_pos hβ0 hw_pos]

private lemma weightedQuantile_set_nonempty {κ : Type*} [Fintype κ] {β : ℝ} {w v : κ → ℝ}
    (_hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) (hβ1 : β ≤ 1) :
    {z : ℝ | β * (∑ i : κ, w i) ≤ ∑ i : κ, if v i ≤ z then w i else 0}.Nonempty := by
  have hne : (Finset.univ : Finset κ).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hw_pos
  refine ⟨Finset.univ.sup' hne v, ?_⟩
  change β * (∑ i : κ, w i) ≤ _
  have hsum : (∑ i : κ, if v i ≤ Finset.univ.sup' hne v then w i else 0) = ∑ i : κ, w i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Finset.le_sup' v (Finset.mem_univ i)]
  rw [hsum]; nlinarith

private lemma weightedQuantile_mem {κ : Type*} [Fintype κ] {β : ℝ} {w v : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    weightedQuantile β w v ∈
      {z : ℝ | β * (∑ i : κ, w i) ≤ ∑ i : κ, if v i ≤ z then w i else 0} := by
  classical
  let A := {z : ℝ | β * (∑ i : κ, w i) ≤ ∑ i : κ, if v i ≤ z then w i else 0}
  let S := (Finset.univ.image v).filter fun x ↦ x ∈ A
  have hex_rep : ∀ z ∈ A, ∃ zstar ∈ S, zstar ≤ z := by
    intro z hz
    change β * (∑ i : κ, w i) ≤ _ at hz
    let Sz := (Finset.univ.image v).filter fun x ↦ x ≤ z
    have hSz_ne : Sz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (∑ i : κ, if v i ≤ z then w i else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hnot : ¬ v i ≤ z := fun hle ↦ by
          have : v i ∈ Sz :=
            Finset.mem_filter.2 ⟨Finset.mem_image_of_mem v (Finset.mem_univ i), hle⟩
          simp [hempty] at this
        simp [hnot]
      rw [h0] at hz; linarith [mul_pos hβ0 hw_pos]
    let zstar := Sz.max' hSz_ne
    have hzstar_mem : zstar ∈ Sz := Finset.max'_mem Sz hSz_ne
    refine ⟨zstar, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hzstar_mem).1, ?_⟩,
      (Finset.mem_filter.1 hzstar_mem).2⟩
    change β * (∑ i : κ, w i) ≤ _
    have hsum_eq : (∑ i : κ, if v i ≤ zstar then w i else 0) =
        ∑ i : κ, if v i ≤ z then w i else 0 := Finset.sum_congr rfl fun i _ ↦ by
      have hiff : v i ≤ zstar ↔ v i ≤ z :=
        ⟨fun h ↦ h.trans (Finset.mem_filter.1 hzstar_mem).2,
         fun h ↦ Finset.le_max' Sz (v i)
           (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem v (Finset.mem_univ i), h⟩)⟩
      simp [hiff]
    rw [hsum_eq]; exact hz
  have hS_ne : S.Nonempty := by
    rcases weightedQuantile_set_nonempty (v := v) hw hw_pos hβ1 with ⟨z₀, hz₀⟩
    rcases hex_rep z₀ hz₀ with ⟨zstar, hzstar, _⟩
    exact ⟨zstar, hzstar⟩
  let q := S.min' hS_ne
  have hqA : q ∈ A := (Finset.mem_filter.1 (Finset.min'_mem S hS_ne)).2
  have hq_le : q ≤ sInf A := by
    refine le_csInf (weightedQuantile_set_nonempty (v := v) hw hw_pos hβ1) fun z hz ↦ ?_
    rcases hex_rep z hz with ⟨zstar, hzstar, hle⟩
    exact (Finset.min'_le S zstar hzstar).trans hle
  have heq : weightedQuantile β w v = q :=
    le_antisymm (csInf_le (weightedQuantile_set_bddBelow (v := v) hw hw_pos hβ0) hqA) hq_le
  rwa [heq]

/-- **Weighted quantile upper-level characterization**: for nonnegative weights with positive sum
and `0 < β ≤ 1`, `weightedQuantile β w v ≤ x` iff `β * ∑ w_i ≤ ∑ w_i 𝟙{v_i ≤ x}`. -/
theorem weightedQuantile_le_iff {κ : Type*} [Fintype κ] {β : ℝ} {w v : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : ℝ) :
    weightedQuantile β w v ≤ x ↔
      β * (∑ i : κ, w i) ≤ ∑ i : κ, if v i ≤ x then w i else 0 := by
  constructor
  · intro hle
    have hq := weightedQuantile_mem (v := v) hw hw_pos hβ0 hβ1
    change β * (∑ i : κ, w i) ≤ _ at hq
    refine hq.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans hle) h2
    · exact hw i
    · exact le_rfl
  · intro hx
    exact csInf_le (weightedQuantile_set_bddBelow (v := v) hw hw_pos hβ0) hx

/-- **Weighted quantile tail characterization** (for §3.3 earlier-outcome selection):
for `0 ≤ γ < 1`, `weightedQuantile (1 - γ) w v ≤ x` iff
`(∑ i, if x < v i then w i else 0) / (∑ i, w i) ≤ γ`. -/
theorem ge_weightedQuantile_iff {κ : Type*} [Fintype κ] {γ : ℝ} {w v : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : ℝ) :
    weightedQuantile (1 - γ) w v ≤ x ↔
      (∑ i : κ, if x < v i then w i else 0) / (∑ i : κ, w i) ≤ γ := by
  rw [weightedQuantile_le_iff hw hw_pos (sub_pos.2 hγ1) (by linarith) x, div_le_iff₀ hw_pos]
  have hpart : (∑ i : κ, if v i ≤ x then w i else 0) +
      (∑ i : κ, if x < v i then w i else 0) = ∑ i : κ, w i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : v i ≤ x
    · simp [hle, not_lt.2 hle]
    · simp [hle, lt_of_not_ge hle]
  constructor <;> intro h <;> linarith

/-- Selection rule based on the weighted quantile of earlier predicted affinities
(`real.tex:71`). -/
noncomputable def weightedQuantileCovSel {n : ℕ} (μhat : 𝒳 → ℝ) (w : Fin n → ℝ) (qSel : ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) : Bool :=
  decide (weightedQuantile (1 - qSel) w (fun i : Fin n ↦ μhat (z i.castSucc).1) <
    μhat (z (Fin.last n)).1)

/-- `weightedQuantileCovSel` is covariate-dependent. -/
theorem isCovariateDependent_weightedQuantileCovSel {n : ℕ} (μhat : 𝒳 → ℝ) (w : Fin n → ℝ)
    (qSel : ℝ) :
    IsCovariateDependent (weightedQuantileCovSel (n := n) (𝒴 := 𝒴) μhat w qSel) :=
  ⟨fun x ↦ decide (weightedQuantile (1 - qSel) w (fun i : Fin n ↦ μhat (x i.castSucc)) <
    μhat (x (Fin.last n))), fun _ ↦ rfl⟩

/-- Selection rule based on the weighted average of earlier predicted affinities
(`real.tex:71`). -/
noncomputable def weightedAverageCovSel {n : ℕ} (μhat : 𝒳 → ℝ) (w : Fin n → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) : Bool :=
  decide ((∑ i : Fin n, w i * μhat (z i.castSucc).1) / (∑ i : Fin n, w i) <
    μhat (z (Fin.last n)).1)

/-- `weightedAverageCovSel` is covariate-dependent. -/
theorem isCovariateDependent_weightedAverageCovSel {n : ℕ} (μhat : 𝒳 → ℝ) (w : Fin n → ℝ) :
    IsCovariateDependent (weightedAverageCovSel (n := n) (𝒴 := 𝒴) μhat w) :=
  ⟨fun x ↦ decide ((∑ i : Fin n, w i * μhat (x i.castSucc)) / (∑ i : Fin n, w i) <
    μhat (x (Fin.last n))), fun _ ↦ rfl⟩

/-- Empirical variance across a `K`-model ensemble `f : Fin K → 𝒳 → ℝ` (`real.tex:99`). -/
noncomputable def ensembleVariance {K : ℕ} (f : Fin K → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  let mean := (∑ j : Fin K, f j x) / (K : ℝ)
  (∑ j : Fin K, (f j x - mean) ^ 2) / (K : ℝ)

private def geOptThreshold (val : ℝ) : Option ℝ → Prop
  | none => False
  | some τ => τ ≤ val

/-- Covariate-only helper for online throughput-constrained uncertainty maximization
(`real.tex:99`). -/
noncomputable def uncertaintyOptCovSelX {n : ℕ} (s : 𝒳 → ℝ) (γ : ℝ)
    (x : Fin (n + 1) → 𝒳) : Bool := by
  classical
  let cands : Finset (Option ℝ) :=
    insert none (Finset.univ.image fun i : Fin n ↦ some (s (x i.castSucc)))
  let obj (τ : Option ℝ) : ℝ :=
    ∑ i : Fin n, if geOptThreshold (s (x i.castSucc)) τ then s (x i.castSucc) else 0
  let feas (τ : Option ℝ) : Prop :=
    ((Finset.univ.filter fun i : Fin n ↦ geOptThreshold (s (x i.castSucc)) τ).card : ℝ) /
      (n : ℝ) ≤ γ
  exact decide (∃ τ ∈ cands, feas τ ∧ geOptThreshold (s (x (Fin.last n))) τ ∧
    ∀ τ' ∈ cands, feas τ' → obj τ' ≤ obj τ)

/-- Online throughput-constrained uncertainty maximization selection rule (`real.tex:99`):
selects `X_t` iff there exists an optimal threshold `τ` in `{s_i}_{i < t} ∪ {+∞}` maximizing
`∑_{i < t} s_i 𝟙{s_i ≥ τ}` subject to `(1/(t-1)) ∑_{i < t} 𝟙{s_i ≥ τ} ≤ γ` with `s_t ≥ τ`. -/
noncomputable def uncertaintyOptCovSel {n : ℕ} (s : 𝒳 → ℝ) (γ : ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) : Bool :=
  uncertaintyOptCovSelX s γ (fun i ↦ (z i).1)

/-- `uncertaintyOptCovSel` is covariate-dependent. -/
theorem isCovariateDependent_uncertaintyOptCovSel {n : ℕ} (s : 𝒳 → ℝ) (γ : ℝ) :
    IsCovariateDependent (uncertaintyOptCovSel (n := n) (𝒴 := 𝒴) s γ) :=
  ⟨uncertaintyOptCovSelX s γ, fun _ ↦ rfl⟩

end CovariateDependent

/-! ### Section 3.2: Conformal selection (`p`-value and `e`-LOND rules) -/

section WeightedConformalPValue

/-- Weighted conformal $p$-value `p_t^w` (`eq: selection pvalue`, `instantiation.tex:81`) for
triples `(X_i, c_i, Y_i) : (𝒳 × ℝ) × ℝ` and score `F : 𝒳 → ℝ → ℝ`. -/
noncomputable def weightedConformalPValue {𝒳 ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : 𝒳 → ℝ → ℝ) (w : ι → ℝ) (i₀ : ι) (z : ι → (𝒳 × ℝ) × ℝ) : ℝ := by
  classical
  exact (w i₀ + ∑ i ∈ Finset.univ.erase i₀,
      if F (z i).1.1 (z i).1.2 ≥ F (z i₀).1.1 (z i₀).1.2 ∧ (z i).2 ≤ (z i).1.2 then
        w i
      else 0) / (∑ i : ι, w i)

/-- Definitional equation for `weightedConformalPValue`. -/
theorem weightedConformalPValue_def {𝒳 ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : 𝒳 → ℝ → ℝ) (w : ι → ℝ) (i₀ : ι) (z : ι → (𝒳 × ℝ) × ℝ) :
    weightedConformalPValue F w i₀ z = (by classical
      exact (w i₀ + ∑ i ∈ Finset.univ.erase i₀,
        if F (z i).1.1 (z i).1.2 ≥ F (z i₀).1.1 (z i₀).1.2 ∧ (z i).2 ≤ (z i).1.2 then
          w i
        else 0) / (∑ i : ι, w i)) := by rfl

private lemma weightedConformalPValue_equal_weights_le_iff {𝒳 : Type*} {n : ℕ}
    (F : 𝒳 → ℝ → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (j : Fin (n + 1))
    (d : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α : ℝ) :
    (weightedConformalPValue F (fun _ ↦ c₀) (Fin.last n)
        (DomMulAct.mk (Equiv.swap (Fin.last n) j) • d) ≤ α ∧
      ((DomMulAct.mk (Equiv.swap (Fin.last n) j) • d) (Fin.last n)).2 ≤
        ((DomMulAct.mk (Equiv.swap (Fin.last n) j) • d) (Fin.last n)).1.2) ↔
      (by classical
        let S := Finset.univ.filter fun i : Fin (n + 1) ↦ (d i).2 ≤ (d i).1.2
        exact j ∈ S ∧ ((S.filter fun i ↦
          F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2).card : ℝ) ≤ α * ((n + 1 : ℕ) : ℝ)) := by
  classical
  let σ := Equiv.swap (Fin.last n) j
  let d' := DomMulAct.mk σ • d
  have hden : (∑ _ : Fin (n + 1), c₀) = ((n + 1 : ℕ) : ℝ) * c₀ := by simp [nsmul_eq_mul]
  have hden_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * c₀ := by positivity
  simp only [weightedConformalPValue, hden, div_le_iff₀ hden_pos]
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦ (d i).2 ≤ (d i).1.2
  have h1 : (∑ i ∈ Finset.univ.erase (Fin.last n),
      if F (d' i).1.1 (d' i).1.2 ≥ F (d' (Fin.last n)).1.1 (d' (Fin.last n)).1.2 ∧
        (d' i).2 ≤ (d' i).1.2 then c₀ else 0) =
      c₀ * (((Finset.univ.erase j).filter fun i ↦
        F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2 ∧ (d i).2 ≤ (d i).1.2).card : ℝ) := by
    have hbij : (∑ i ∈ Finset.univ.erase (Fin.last n),
        if F (d' i).1.1 (d' i).1.2 ≥ F (d' (Fin.last n)).1.1 (d' (Fin.last n)).1.2 ∧
          (d' i).2 ≤ (d' i).1.2 then c₀ else 0) =
        ∑ k ∈ Finset.univ.erase j,
          if F (d j).1.1 (d j).1.2 ≤ F (d k).1.1 (d k).1.2 ∧ (d k).2 ≤ (d k).1.2 then c₀
          else 0 := by
      refine Finset.sum_bij (fun i _ ↦ σ i)
        (fun i hi ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          exact fun h ↦ hi (σ.injective (by simpa [σ] using h)))
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun k hk ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          exact ⟨σ k, Finset.mem_erase.2 ⟨fun h ↦ hk (by simpa [σ] using congrArg σ h),
            Finset.mem_univ _⟩, by simp [σ]⟩)
        (fun i _ ↦ by simp [d', DomMulAct.smul_apply, σ, ge_iff_le])
    rw [hbij]
    have hmul : (∑ k ∈ Finset.univ.erase j,
        if F (d j).1.1 (d j).1.2 ≤ F (d k).1.1 (d k).1.2 ∧ (d k).2 ≤ (d k).1.2 then c₀ else 0) =
        c₀ * ∑ k ∈ Finset.univ.erase j,
          if F (d j).1.1 (d j).1.2 ≤ F (d k).1.1 (d k).1.2 ∧ (d k).2 ≤ (d k).1.2 then (1 : ℝ)
          else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
    rw [hmul, Finset.sum_boole]
  change (c₀ + ∑ i ∈ Finset.univ.erase (Fin.last n),
      if F (d' i).1.1 (d' i).1.2 ≥ F (d' (Fin.last n)).1.1 (d' (Fin.last n)).1.2 ∧
        (d' i).2 ≤ (d' i).1.2 then c₀ else 0) ≤ α * (((n + 1 : ℕ) : ℝ) * c₀) ∧
    (d' (Fin.last n)).2 ≤ (d' (Fin.last n)).1.2 ↔ _
  have hd'_last : d' (Fin.last n) = d j := by simp [d', DomMulAct.smul_apply, σ]
  rw [h1, hd'_last]
  have hcard_split : ∀ (hjS : j ∈ S),
      (S.filter fun i ↦ F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2).card =
      1 + ((Finset.univ.erase j).filter fun i ↦
        F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2 ∧ (d i).2 ≤ (d i).1.2).card := by
    intro hjS
    have hset : S.filter (fun i ↦ F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2) =
        insert j ((Finset.univ.erase j).filter fun i ↦
          F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2 ∧ (d i).2 ≤ (d i).1.2) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [hjS]
      · simp [S, hij, and_comm]
    rw [hset, Finset.card_insert_of_notMem (by simp), add_comm]
  constructor
  · rintro ⟨hle, hyc⟩
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hyc⟩
    refine ⟨hjS, ?_⟩
    rw [hcard_split hjS, Nat.cast_add, Nat.cast_one]
    have hmul : c₀ * (1 + (((Finset.univ.erase j).filter fun i ↦
        F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2 ∧ (d i).2 ≤ (d i).1.2).card : ℝ)) ≤
        c₀ * (α * ((n + 1 : ℕ) : ℝ)) := by linarith
    exact le_of_mul_le_mul_left hmul hc₀
  · rintro ⟨hjS, hle⟩
    have hyc : (d j).2 ≤ (d j).1.2 := (Finset.mem_filter.1 hjS).2
    rw [hcard_split hjS, Nat.cast_add, Nat.cast_one] at hle
    refine ⟨?_, hyc⟩
    have hmul := mul_le_mul_of_nonneg_left hle hc₀.le
    linarith

/-- **Finite-sample validity of the equal-weight conformal selection $p$-value**
(`instantiation.tex:84–85`): when `{(X_i, c_i, Y_i)}_{i=1}^{n+1}` are exchangeable and all weights
equal a positive constant `c₀ > 0`, `P(p_t^w ≤ α ∧ Y_t ≤ c_t) ≤ α` for all `α ≥ 0`. -/
theorem weightedConformalPValue_valid_equal_weights {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → (𝒳 × ℝ) × ℝ} {n : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {F : 𝒳 → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α) :
    μ.real {ω : Ω |
      weightedConformalPValue F (fun _ ↦ c₀) (Fin.last n) (obsPrefix Z n ω) ≤ α ∧
        (Z n ω).2 ≤ (Z n ω).1.2} ≤ α := by
  classical
  let P := TauCeti.Probability.prefixLaw μ Z (n + 1)
  have hP_inv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1)))) P :=
    isGroupInvariantLaw_domMulAct_prefixLaw hexch fun i ↦ (hZ i).aemeasurable
  have hmap : μ.map (obsPrefix Z n) = P := map_obsPrefix_eq_prefixLaw μ Z n
  let E : Set (Fin (n + 1) → (𝒳 × ℝ) × ℝ) :=
    {d | weightedConformalPValue F (fun _ ↦ c₀) (Fin.last n) d ≤ α ∧
      (d (Fin.last n)).2 ≤ (d (Fin.last n)).1.2}
  have hp_meas : Measurable (weightedConformalPValue F (fun _ ↦ c₀) (Fin.last n)) := by
    have hfun : weightedConformalPValue F (fun _ ↦ c₀) (Fin.last n) = fun d ↦
        (c₀ + ∑ i ∈ Finset.univ.erase (Fin.last n),
          if F (d i).1.1 (d i).1.2 ≥ F (d (Fin.last n)).1.1 (d (Fin.last n)).1.2 ∧
            (d i).2 ≤ (d i).1.2 then c₀ else 0) / (∑ _ : Fin (n + 1), c₀) := rfl
    rw [hfun]
    refine (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_)).div_const _
    refine Measurable.ite ?_ measurable_const measurable_const
    have hFi : Measurable fun d : Fin (n + 1) → (𝒳 × ℝ) × ℝ ↦ F (d i).1.1 (d i).1.2 :=
      hF.comp (measurable_fst.comp (measurable_pi_apply i))
    have hFlast : Measurable fun d : Fin (n + 1) → (𝒳 × ℝ) × ℝ ↦
        F (d (Fin.last n)).1.1 (d (Fin.last n)).1.2 :=
      hF.comp (measurable_fst.comp (measurable_pi_apply (Fin.last n)))
    exact (measurableSet_le hFlast hFi).inter
      (measurableSet_le (measurable_snd.comp (measurable_pi_apply i))
        (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))))
  have hE_meas : MeasurableSet E :=
    (measurableSet_le hp_meas measurable_const).inter
      (measurableSet_le (measurable_snd.comp (measurable_pi_apply (Fin.last n)))
        (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply (Fin.last n)))))
  have hpre : obsPrefix Z n ⁻¹' E = {ω : Ω |
      weightedConformalPValue F (fun _ ↦ c₀) (Fin.last n) (obsPrefix Z n ω) ≤ α ∧
        (Z n ω).2 ≤ (Z n ω).1.2} := by
    ext ω; simp [E, obsPrefix_apply]
  rw [← hpre, Measure.real, ← Measure.map_apply (measurable_obsPrefix hZ) hE_meas, hmap,
    ← Measure.real]
  let Φ : Fin (n + 1) → (Fin (n + 1) → (𝒳 × ℝ) × ℝ) → (Fin (n + 1) → (𝒳 × ℝ) × ℝ) :=
    fun j d ↦ DomMulAct.mk (Equiv.swap (Fin.last n) j) • d
  have hΦ_meas : ∀ j, Measurable (Φ j) := fun j ↦ measurable_const_smul _
  have hΦ_map : ∀ j, P.map (Φ j) = P := fun j ↦ hP_inv _
  let oneFn : (Fin (n + 1) → (𝒳 × ℝ) × ℝ) → ℝ := 1
  have hint : ∀ j : Fin (n + 1), Integrable ((Φ j ⁻¹' E).indicator oneFn) P :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (hE_meas.preimage (hΦ_meas j))
  have hsum : ((n + 1 : ℕ) : ℝ) * P.real E =
      ∫ d, (∑ j : Fin (n + 1), (Φ j ⁻¹' E).indicator oneFn d) ∂P := by
    have hreal : ∀ j, P.real (Φ j ⁻¹' E) = P.real E := fun j ↦ by
      rw [Measure.real, ← Measure.map_apply (hΦ_meas j) hE_meas, hΦ_map j, ← Measure.real]
    rw [show ((n + 1 : ℕ) : ℝ) * P.real E = ∑ j : Fin (n + 1), P.real (Φ j ⁻¹' E) by
          simp [hreal],
      Finset.sum_congr rfl fun j _ ↦ (integral_indicator_one (hE_meas.preimage (hΦ_meas j))).symm,
      ← integral_finsetSum Finset.univ fun j _ ↦ hint j]
  have hpt : ∀ d, (∑ j : Fin (n + 1), (Φ j ⁻¹' E).indicator oneFn d) ≤
      α * ((n + 1 : ℕ) : ℝ) := fun d ↦ by
    simp only [Set.indicator_apply, oneFn, Pi.one_apply, Set.mem_preimage, Finset.sum_boole]
    let S := Finset.univ.filter fun i : Fin (n + 1) ↦ (d i).2 ≤ (d i).1.2
    have hcard_le : (Finset.univ.filter fun j : Fin (n + 1) ↦ Φ j d ∈ E).card ≤
        (S.filter fun j ↦ ((S.filter fun i ↦
          F (d j).1.1 (d j).1.2 ≤ F (d i).1.1 (d i).1.2).card : ℝ) ≤
            α * ((n + 1 : ℕ) : ℝ)).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, Set.mem_ofPred_eq, Φ] at hj ⊢
      exact (weightedConformalPValue_equal_weights_le_iff F hc₀ j d α).1 hj
    exact (Nat.cast_le.2 hcard_le).trans
      (card_subset_self_rank_le S (fun i ↦ F (d i).1.1 (d i).1.2) (by positivity))
  have hint_le : ∫ d, (∑ j : Fin (n + 1), (Φ j ⁻¹' E).indicator oneFn d) ∂P ≤
      α * ((n + 1 : ℕ) : ℝ) := by
    have : IsProbabilityMeasure P := ⟨by
      rw [← hmap, Measure.map_apply (measurable_obsPrefix hZ) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    simpa using integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hint j)
      (integrable_const _) hpt
  rw [← hsum, mul_comm] at hint_le
  have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).2 hint_le
  rwa [mul_div_cancel_right₀ α (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)] at hdiv

end WeightedConformalPValue

/-! ### Adaptive threshold procedures and Proposition 2 (`prop: pvalue threshold`) -/

section AdaptivePValueSelection

/-- Recursively evaluates any causal online threshold rule `G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ`
on a $p$-value stream `p : ℕ → ℝ`, passing `(p_i, α_i)_{i < j}` at step `j`
(`instantiation.tex:107`). -/
noncomputable def evalAdaptiveThreshold (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  G j fun i : Fin j ↦ (p i.val, evalAdaptiveThreshold G p i.val)
termination_by j
decreasing_by exact i.isLt

/-- **Causality of `evalAdaptiveThreshold`**: the threshold at step `j` depends only on the
strictly preceding $p$-values `p i` for `i < j`. -/
theorem evalAdaptiveThreshold_congr (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    {p₁ p₂ : ℕ → ℝ} {j : ℕ} (h : ∀ i < j, p₁ i = p₂ i) :
    evalAdaptiveThreshold G p₁ j = evalAdaptiveThreshold G p₂ j := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  rw [evalAdaptiveThreshold, evalAdaptiveThreshold]
  congr 1
  ext i
  · exact h i.val i.isLt
  · exact ih i.val i.isLt fun k hk ↦ h k (lt_trans hk i.isLt)

/-- Fixed-threshold rule `α_j = q` (`instantiation.tex:101`). -/
def fixedThresholdRule (q : ℝ) : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ :=
  fun _ _ ↦ q

/-- LOND adaptive threshold rule `α_j = α * γ_j * (|R_{j-1}| + 1)`
(Javanmard–Montanari 2015, `instantiation.tex:105, 209`). -/
noncomputable def londThresholdRule (α : ℝ) (γ : ℕ → ℝ) : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ :=
  fun j hist ↦ by
    classical
    exact α * γ j * (((Finset.univ.filter fun i : Fin j ↦ (hist i).1 ≤ (hist i).2).card : ℝ) + 1)

/-- SAFFRON adaptive threshold rule (Ramdas et al. 2018, `instantiation.tex:105`). -/
noncomputable def saffronThresholdRule (α W₀ lam : ℝ) (γ : ℕ → ℝ) :
    (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ :=
  fun j hist ↦ by
    classical
    let cands : Finset (Fin j) := Finset.univ.filter fun i ↦ (hist i).1 ≤ lam
    let rejs : Finset (Fin j) := Finset.univ.filter fun i ↦ (hist i).1 ≤ (hist i).2
    let wealth : ℝ := W₀ * γ (j - cands.card) +
      ∑ r ∈ rejs, (if (rejs.filter fun i ↦ i < r).card = 0 then α - W₀ else α) *
        γ (j - r.val - 1 - (cands.filter fun i ↦ r < i).card)
    exact min lam ((1 - lam) * wealth)

/-- ADDIS adaptive threshold rule (Tian–Ramdas 2019, `instantiation.tex:105`). -/
noncomputable def addisThresholdRule (α W₀ lam tau : ℝ) (γ : ℕ → ℝ) :
    (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ :=
  fun j hist ↦ by
    classical
    let nondisc : Finset (Fin j) := Finset.univ.filter fun i ↦ (hist i).1 ≤ tau
    let cands : Finset (Fin j) := Finset.univ.filter fun i ↦ (hist i).1 ≤ lam
    let rejs : Finset (Fin j) := Finset.univ.filter fun i ↦ (hist i).1 ≤ (hist i).2
    let wealth : ℝ := W₀ * γ (nondisc.card - cands.card) +
      ∑ r ∈ rejs, (if (rejs.filter fun i ↦ i < r).card = 0 then α - W₀ else α) *
        γ ((nondisc \ cands).filter (fun i ↦ r < i)).card
    exact min lam ((tau - lam) * wealth)

/-- Realized prefix conformal $p$-value `p_j^w` at step `j : Fin (n + 1)`. -/
noncomputable def prefixConformalPValue {𝒳 : Type*} {n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (j : Fin (n + 1)) : ℝ :=
  weightedConformalPValue F
    (fun i : Fin (j.val + 1) ↦ w ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩)
    (Fin.last j.val)
    (fun i : Fin (j.val + 1) ↦ z ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩)

/-- Conformal $p$-value selection rule at time `t = n + 1` with causal threshold rule `G`. -/
noncomputable def conformalPValSel {𝒳 : Type*} {n : ℕ} (F : 𝒳 → ℝ → ℝ) (w : Fin (n + 1) → ℝ)
    (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ) (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) : Bool :=
  decide (prefixConformalPValue F w z (Fin.last n) ≤
    evalAdaptiveThreshold G
      (fun k ↦ if hk : k < n + 1 then prefixConformalPValue F w z ⟨k, hk⟩ else 0) n)

/-- Permuted conformal $p$-value `p_{j,π}^{w,k}` (`prop: pvalue threshold`,
`instantiation.tex:126`), where `k = false` (`0`) corresponds to `y > c_t` and `k = true` (`1`)
corresponds to `y ≤ c_t`. -/
noncomputable def permutedConformalPValue {𝒳 : Type*} {n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (π : Equiv.Perm (Fin (n + 1))) (k : Bool) (j : Fin (n + 1)) : ℝ := by
  classical
  let wj (i : Fin (j.val + 1)) : ℝ :=
    w ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩
  let idx (i : Fin (j.val + 1)) : Fin (n + 1) :=
    ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩
  exact (wj (Fin.last j.val) + ∑ i ∈ Finset.univ.erase (Fin.last j.val),
      if F (z (π (idx i))).1.1 (z (π (idx i))).1.2 ≥ F (z (π j)).1.1 (z (π j)).1.2 ∧
        (if π (idx i) = Fin.last n then k
         else decide ((z (π (idx i))).2 ≤ (z (π (idx i))).1.2)) = true
      then wj i else 0) / (∑ i : Fin (j.val + 1), wj i)

private lemma prefixConformalPValue_pemiPermute_eq {𝒳 : Type*} {n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (y : ℝ)
    (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    prefixConformalPValue F w (pemiPermute (Fin.last n) z y π) j =
      permutedConformalPValue F w z π (decide (y ≤ (z (Fin.last n)).1.2)) j := by
  classical
  simp only [prefixConformalPValue, weightedConformalPValue, permutedConformalPValue,
    pemiPermute_apply, replaceAt_fst]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlast : π ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩ = Fin.last n <;>
    simp [hlast]

/-- Regime-specific reference set `\widehat{R}_t^k` (`eq:pvalue reference set`,
`instantiation.tex:142`) for `k ∈ {false, true}` (`{0, 1}`). -/
noncomputable def conformalPValRefSet {𝒳 : Type*} {n M : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (πs : Fin M → Equiv.Perm (Fin (n + 1)))
    (k : Bool) : Finset (Option (Fin M)) := by
  classical
  exact Finset.univ.filter fun o : Option (Fin M) ↦
    o = none ∨ permutedConformalPValue F w z (optPermAct πs o) k (Fin.last n) ≤
      evalAdaptiveThreshold G (fun m ↦
        if hm : m < n + 1 then permutedConformalPValue F w z (optPermAct πs o) k ⟨m, hm⟩
        else 0) n

/-- Regime-specific informative permutation subset `B_t^k` (`eq:pvalue reference set`). -/
noncomputable def conformalPValInfSet {𝒳 : Type*} {n M : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (πs : Fin M → Equiv.Perm (Fin (n + 1)))
    (k : Bool) : Finset (Fin M) :=
  infPermSub (conformalPValRefSet F w G z πs k) πs (Fin.last n)

/-- Closed-form two-regime PEMI prediction set for $p$-value-based conformal selection
(`eq: pvalue prediction set`, `instantiation.tex:146–155`). -/
noncomputable def conformalPValPredSet {𝒳 : Type*} {n M : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    (v : (𝒳 × ℝ) × ℝ → ℝ) (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Set ℝ :=
  let c_t := (z (Fin.last n)).1.2
  let q (k : Bool) : EReal :=
    let R := conformalPValRefSet F w G z πs k
    let B := conformalPValInfSet F w G z πs k
    let β : ℝ≥0∞ := (Nat.ceil ((1 - α) * (R.card : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞)
    conformalQuantile β fun m : B ↦ v (z (πs m.1 (Fin.last n)))
  {y : ℝ | c_t < y ∧ (v ((z (Fin.last n)).1, y) : EReal) ≤ q false} ∪
    {y : ℝ | y ≤ c_t ∧ (v ((z (Fin.last n)).1, y) : EReal) ≤ q true}

private lemma pemiRefOpt_conformalPVal_eq {𝒳 : Type*} {n M : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (y : ℝ) (πs : Fin M → Equiv.Perm (Fin (n + 1))) :
    pemiRefOpt (conformalPValSel F w G) (Fin.last n) z y πs =
      conformalPValRefSet F w G z πs (decide (y ≤ (z (Fin.last n)).1.2)) := by
  classical
  ext o
  simp only [mem_pemiRefOpt_iff, conformalPValRefSet, Finset.mem_filter, Finset.mem_univ, true_and,
    conformalPValSel, decide_eq_true_eq]
  refine or_congr_right ?_
  rw [prefixConformalPValue_pemiPermute_eq]
  have heval := evalAdaptiveThreshold_congr G (j := n)
    (p₁ := fun k ↦ if hk : k < n + 1 then
      prefixConformalPValue F w (pemiPermute (Fin.last n) z y (optPermAct πs o)) ⟨k, hk⟩ else 0)
    (p₂ := fun m ↦ if hm : m < n + 1 then
      permutedConformalPValue F w z (optPermAct πs o) (decide (y ≤ (z (Fin.last n)).1.2)) ⟨m, hm⟩
      else 0)
    fun i hi ↦ by
      have hi' : i < n + 1 := Nat.lt_succ_of_lt hi
      rw [dite_eq_left hi', dite_eq_left hi']
      exact prefixConformalPValue_pemiPermute_eq F w z y (optPermAct πs o) ⟨i, hi'⟩
  rw [heval]

/-- **Proposition 2 (`prop: pvalue threshold`, `instantiation.tex:121–156`)**: under $p$-value-based
conformal selection with any causal adaptive threshold rule `G` and `0 ≤ α < 1`, the PEMI
reference set depends on `y` only through `y ≤ c_t`, and `pemiDetSetMC` coincides with
`conformalPValPredSet`. -/
theorem prop_pvalue_threshold {𝒳 : Type*} {n M : ℕ} (F : 𝒳 → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    (v : (𝒳 × ℝ) × ℝ → ℝ) (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∀ y : ℝ, pemiRefOpt (conformalPValSel F w G) (Fin.last n) z y πs =
      conformalPValRefSet F w G z πs (decide (y ≤ (z (Fin.last n)).1.2))) ∧
    pemiDetSetMC (conformalPValSel F w G) (fun d ↦ v (d (Fin.last n))) (Fin.last n) z πs α =
      conformalPValPredSet F w G v z πs α := by
  refine ⟨fun y ↦ pemiRefOpt_conformalPVal_eq F w G z y πs, ?_⟩
  ext y
  have hnone : none ∈ conformalPValRefSet F w G z πs (decide (y ≤ (z (Fin.last n)).1.2)) := by
    classical simp [conformalPValRefSet]
  rw [mem_pemiDetSetMC_iff_of_ref_eq v (Fin.last n) z πs hα0 hα1 hnone
    (pemiRefOpt_conformalPVal_eq F w G z y πs)]
  simp only [conformalPValPredSet, conformalPValInfSet, Set.mem_union, Set.mem_ofPred_eq]
  by_cases hyc : y ≤ (z (Fin.last n)).1.2
  · rw [decide_eq_true hyc]; simp [hyc, not_lt.2 hyc]; rfl
  · have hcy : (z (Fin.last n)).1.2 < y := lt_of_not_ge hyc
    rw [decide_eq_false hyc]; simp [hyc, hcy]; rfl

end AdaptivePValueSelection

/-! ### e-LOND conformal selection, Proposition 5, and Algorithm 2 (`instantiation.tex` §3.2) -/

section ELondConformalSelection

/-- Leave-one-out lower conformal $p$-value `p_j^-` (`instantiation.tex:197`) using offline
calibration indices `Sum.inl i` (`i : Fin n_off`) and online index `Sum.inr j`. -/
noncomputable def elondPMinus {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (j : Fin (n + 1)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin n_off ↦
      F (z (Sum.inl i)).1.1 (z (Sum.inl i)).1.2 ≥ F (z (Sum.inr j)).1.1 (z (Sum.inr j)).1.2 ∧
        (z (Sum.inl i)).2 ≤ (z (Sum.inl i)).1.2).card : ℝ) / ((n_off : ℝ) + 1)

/-- Leave-one-out upper conformal $p$-value `p_j^+` (`instantiation.tex:201`). -/
noncomputable def elondPPlus {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (j : Fin (n + 1)) : ℝ :=
  (1 / ((n_off : ℝ) + 1)) + elondPMinus F z j

/-- LOND rejection set `\widehat{\mathfrak{R}}_{j-1}` (`instantiation.tex:206`). -/
noncomputable def londSet (p : ℕ → ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ) (j : ℕ) : Finset (Fin j) := by
  classical
  exact Finset.univ.filter fun i : Fin j ↦
    p i.val ≤ evalAdaptiveThreshold (londThresholdRule α_fdr γ) p i.val

/-- LOND level `\widehat{\alpha}_j^{\mathrm{LOND},-}` (`instantiation.tex:208`). -/
noncomputable def elondAlphaMinus {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ) (j : ℕ) : ℝ :=
  evalAdaptiveThreshold (londThresholdRule α_fdr γ)
    (fun k ↦ if hk : k < n + 1 then elondPMinus F z ⟨k, hk⟩ else 0) j

/-- LOND level `\widehat{\alpha}_j^{\mathrm{LOND},+}` (`instantiation.tex:211`). -/
noncomputable def elondAlphaPlus {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ) (j : ℕ) : ℝ :=
  evalAdaptiveThreshold (londThresholdRule α_fdr γ)
    (fun k ↦ if hk : k < n + 1 then elondPPlus F z ⟨k, hk⟩ else 0) j

/-- Conformal e-LOND e-value `E_j^{\mathrm{e-LOND}}` (`instantiation.tex:216`). -/
noncomputable def elondEValue {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ) (j : Fin (n + 1)) : ℝ :=
  (if elondPPlus F z j ≤ elondAlphaPlus F z α_fdr γ j.val then (1 : ℝ) else 0) /
    elondAlphaMinus F z α_fdr γ j.val

/-- Sequential e-LOND selection trajectory on online steps `0, ..., n` (`instantiation.tex:224`). -/
noncomputable def elondSelectedStep {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ) (j : ℕ) : Bool :=
  let prev := ∑ i : Fin j, if elondSelectedStep F z α_fdr γ i.val = true then (1 : ℕ) else 0
  let thresh := α_fdr * γ j * ((prev : ℝ) + 1)
  if hj : j < n + 1 then decide (1 / thresh ≤ elondEValue F z α_fdr γ ⟨j, hj⟩) else false
termination_by j
decreasing_by exact i.isLt

/-- Adaptive e-LOND threshold `\alpha_j^{\mathrm{e-LOND}}` (`instantiation.tex:224`). -/
noncomputable def elondThresholds {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := by
  classical
  exact α_fdr * γ j * (((Finset.univ.filter fun i : Fin j ↦
    elondSelectedStep F z α_fdr γ i.val = true).card : ℝ) + 1)

/-- e-LOND selection rule at time `t = n + 1` (`Sum.inr (Fin.last n)`). -/
noncomputable def elondSel {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) : Bool :=
  elondSelectedStep F z α_fdr γ n

/-- Permuted leave-one-out lower $p$-value `p_{j,\pi}^{k,-}` (`appendix.tex:59`). -/
noncomputable def elondPermPMinus {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (k : Bool) (j : Fin (n + 1)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin n_off ↦
      F (z (π (Sum.inl i))).1.1 (z (π (Sum.inl i))).1.2 ≥
        F (z (π (Sum.inr j))).1.1 (z (π (Sum.inr j))).1.2 ∧
      (if π (Sum.inl i) = Sum.inr (Fin.last n) then k
       else decide ((z (π (Sum.inl i))).2 ≤ (z (π (Sum.inl i))).1.2)) = true).card : ℝ) /
    ((n_off : ℝ) + 1)

/-- Permuted leave-one-out upper $p$-value `p_{j,\pi}^{k,+}` (`appendix.tex:70`). -/
noncomputable def elondPermPPlus {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (k : Bool) (j : Fin (n + 1)) : ℝ :=
  (1 / ((n_off : ℝ) + 1)) + elondPermPMinus F z π k j

/-- Permuted e-LOND e-value `E_{j,\pi}^k` (`appendix.tex:84`). -/
noncomputable def elondPermEValue {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ)
    (π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (k : Bool) (j : Fin (n + 1)) : ℝ :=
  let αMinus := evalAdaptiveThreshold (londThresholdRule α_fdr γ)
    (fun m ↦ if hm : m < n + 1 then elondPermPMinus F z π k ⟨m, hm⟩ else 0) j.val
  let αPlus := evalAdaptiveThreshold (londThresholdRule α_fdr γ)
    (fun m ↦ if hm : m < n + 1 then elondPermPPlus F z π k ⟨m, hm⟩ else 0) j.val
  (if elondPermPPlus F z π k j ≤ αPlus then (1 : ℝ) else 0) / αMinus

/-- Permuted sequential e-LOND selection step (`appendix.tex:87`). -/
noncomputable def elondPermSelectedStep {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ)
    (π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (k : Bool) (j : ℕ) : Bool :=
  let prev := ∑ i : Fin j,
    if elondPermSelectedStep F z α_fdr γ π k i.val = true then (1 : ℕ) else 0
  let thresh := α_fdr * γ j * ((prev : ℝ) + 1)
  if hj : j < n + 1 then
    decide (1 / thresh ≤ elondPermEValue F z α_fdr γ π k ⟨j, hj⟩)
  else false
termination_by j
decreasing_by exact i.isLt

private lemma elondPMinus_pemiPermute_eq {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (y : ℝ)
    (π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (j : Fin (n + 1)) :
    elondPMinus F (pemiPermute (Sum.inr (Fin.last n)) z y π) j =
      elondPermPMinus F z π (decide (y ≤ (z (Sum.inr (Fin.last n))).1.2)) j := by
  classical
  simp only [elondPMinus, elondPermPMinus, pemiPermute_apply, replaceAt_fst]
  congr 3; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hlast : π (Sum.inl i) = Sum.inr (Fin.last n) <;> simp [hlast]

private lemma elondSelectedStep_pemiPermute_eq {𝒳 : Type*} {n_off n : ℕ} (F : 𝒳 → ℝ → ℝ)
    (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (y : ℝ) (α_fdr : ℝ) (γ : ℕ → ℝ)
    (π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (j : ℕ) :
    elondSelectedStep F (pemiPermute (Sum.inr (Fin.last n)) z y π) α_fdr γ j =
      elondPermSelectedStep F z α_fdr γ π (decide (y ≤ (z (Sum.inr (Fin.last n))).1.2)) j := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  rw [elondSelectedStep, elondPermSelectedStep]
  have hprev :
      (∑ i : Fin j,
        if elondSelectedStep F (pemiPermute (Sum.inr (Fin.last n)) z y π) α_fdr γ i.val =
          true then (1 : ℕ) else 0) =
      (∑ i : Fin j,
        if elondPermSelectedStep F z α_fdr γ π
          (decide (y ≤ (z (Sum.inr (Fin.last n))).1.2)) i.val = true then (1 : ℕ) else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [ih i.val i.isLt]
  simp only [hprev]
  split_ifs with hj
  · simp only [elondEValue, elondPermEValue, elondAlphaMinus, elondAlphaPlus,
      elondPPlus, elondPermPPlus, elondPMinus_pemiPermute_eq]
    rfl
  · rfl

/-- Regime-specific reference set `\widehat{R}_t^k` for e-LOND (`eq: evalue reference set`,
`appendix.tex:90`). -/
noncomputable def elondRefSet {𝒳 : Type*} {n_off n M : ℕ} (F : 𝒳 → ℝ → ℝ) (α_fdr : ℝ)
    (γ : ℕ → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1)))
    (k : Bool) : Finset (Option (Fin M)) := by
  classical
  exact Finset.univ.filter fun o : Option (Fin M) ↦
    o = none ∨ elondPermSelectedStep F z α_fdr γ (optPermAct πs o) k n = true

/-- Regime-specific informative permutation subset `B_t^k` for e-LOND
(`eq: evalue reference set`). -/
noncomputable def elondInfSet {𝒳 : Type*} {n_off n M : ℕ} (F : 𝒳 → ℝ → ℝ) (α_fdr : ℝ)
    (γ : ℕ → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1)))
    (k : Bool) : Finset (Fin M) :=
  infPermSub (elondRefSet F α_fdr γ z πs k) πs (Sum.inr (Fin.last n))

/-- Closed-form two-regime PEMI prediction set for e-LOND selection
(`eq: evalue prediction set`, `appendix.tex:94–103`). -/
noncomputable def elondPredSet {𝒳 : Type*} {n_off n M : ℕ} (F : 𝒳 → ℝ → ℝ) (α_fdr : ℝ)
    (γ : ℕ → ℝ) (v : (𝒳 × ℝ) × ℝ → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (α : ℝ) : Set ℝ :=
  let c_t := (z (Sum.inr (Fin.last n))).1.2
  let q (k : Bool) : EReal :=
    let R := elondRefSet F α_fdr γ z πs k
    let B := elondInfSet F α_fdr γ z πs k
    let β : ℝ≥0∞ := (Nat.ceil ((1 - α) * (R.card : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞)
    conformalQuantile β fun m : B ↦ v (z (πs m.1 (Sum.inr (Fin.last n))))
  {y : ℝ | c_t < y ∧ (v ((z (Sum.inr (Fin.last n))).1, y) : EReal) ≤ q false} ∪
    {y : ℝ | y ≤ c_t ∧ (v ((z (Sum.inr (Fin.last n))).1, y) : EReal) ≤ q true}

private lemma pemiRefOpt_elond_eq {𝒳 : Type*} {n_off n M : ℕ} (F : 𝒳 → ℝ → ℝ) (α_fdr : ℝ)
    (γ : ℕ → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) (y : ℝ)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) :
    pemiRefOpt (elondSel F α_fdr γ) (Sum.inr (Fin.last n)) z y πs =
      elondRefSet F α_fdr γ z πs (decide (y ≤ (z (Sum.inr (Fin.last n))).1.2)) := by
  classical
  ext o
  simp only [mem_pemiRefOpt_iff, elondRefSet, Finset.mem_filter, Finset.mem_univ, true_and,
    elondSel]
  refine or_congr_right ?_
  rw [elondSelectedStep_pemiPermute_eq]

/-- **Proposition 5 (`prop: elond threshold`, `appendix.tex:55–104`)**: under e-LOND conformal
selection on `Fin n_off ⊕ Fin (n + 1)` and `0 ≤ α < 1`, the PEMI reference set depends on `y`
only through `y ≤ c_t`, and `pemiDetSetMC` coincides with the two-threshold quantile set
`elondPredSet`. -/
theorem prop_elond_threshold {𝒳 : Type*} {n_off n M : ℕ} (F : 𝒳 → ℝ → ℝ) (α_fdr : ℝ)
    (γ : ℕ → ℝ) (v : (𝒳 × ℝ) × ℝ → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∀ y : ℝ, pemiRefOpt (elondSel F α_fdr γ) (Sum.inr (Fin.last n)) z y πs =
      elondRefSet F α_fdr γ z πs (decide (y ≤ (z (Sum.inr (Fin.last n))).1.2))) ∧
    pemiDetSetMC (elondSel F α_fdr γ) (fun d ↦ v (d (Sum.inr (Fin.last n))))
      (Sum.inr (Fin.last n)) z πs α =
      elondPredSet F α_fdr γ v z πs α := by
  refine ⟨fun y ↦ pemiRefOpt_elond_eq F α_fdr γ z y πs, ?_⟩
  ext y
  have hnone : none ∈ elondRefSet F α_fdr γ z πs (decide (y ≤ (z (Sum.inr (Fin.last n))).1.2)) := by
    classical simp [elondRefSet]
  rw [mem_pemiDetSetMC_iff_of_ref_eq v (Sum.inr (Fin.last n)) z πs hα0 hα1 hnone
    (pemiRefOpt_elond_eq F α_fdr γ z y πs)]
  simp only [elondPredSet, elondInfSet, Set.mem_union, Set.mem_ofPred_eq]
  by_cases hyc : y ≤ (z (Sum.inr (Fin.last n))).1.2
  · rw [decide_eq_true hyc]; simp [hyc, not_lt.2 hyc]; rfl
  · have hcy : (z (Sum.inr (Fin.last n))).1.2 < y := lt_of_not_ge hyc
    rw [decide_eq_false hyc]; simp [hyc, hcy]; rfl

/-- **Algorithm 2 (`alg: conformal p-value jomi online`, `instantiation.tex:158–183`)**:
dispatches between the conformal $p$-value prediction set (`useELond = false`) and the e-LOND
prediction set (`useELond = true`). -/
noncomputable def alg2ConformalPEMI {𝒳 : Type*} {n_off n M : ℕ} (useELond : Bool)
    (F : 𝒳 → ℝ → ℝ) (w : Fin (n + 1) → ℝ) (G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ)
    (α_fdr : ℝ) (γ : ℕ → ℝ) (v : (𝒳 × ℝ) × ℝ → ℝ)
    (z_on : Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (z_off_on : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ)
    (πs_on : Fin M → Equiv.Perm (Fin (n + 1)))
    (πs_off_on : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1)))
    (α : ℝ) : Set ℝ :=
  if useELond then elondPredSet F α_fdr γ v z_off_on πs_off_on α
  else conformalPValPredSet F w G v z_on πs_on α

/-- **Selection-conditional coverage of Algorithm 2 ($p$-value mode)**: under an exchangeable
process `Z` and measurable selection rule `conformalPValSel F w G`, `conformalPValPredSet` achieves
selection-conditional coverage at least `1 - α` for `0 ≤ α < 1`. -/
theorem alg2_conformal_pvalue_scc {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → (𝒳 × ℝ) × ℝ} {n M : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {F : 𝒳 → ℝ → ℝ} {w : Fin (n + 1) → ℝ} {G : (j : ℕ) → (Fin j → ℝ × ℝ) → ℝ}
    (hsel_meas : Measurable (conformalPValSel F w G))
    {v : (𝒳 × ℝ) × ℝ → ℝ} (hv_meas : Measurable v)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpos : μ {ω : Ω | conformalPValSel F w G (obsPrefix Z n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    let Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
    ((μ.prod Q)[|{p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        conformalPValSel F w G (obsPrefix Z n p.1) = true}]).real
      {p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        (Z n p.1).2 ∈ conformalPValPredSet F w G v (obsPrefix Z n p.1) p.2 α} ≥
      1 - α := by
  let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hP_inv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1))))
      (μ.map (obsPrefix Z n)) := by
    rw [map_obsPrefix_eq_prefixLaw]
    exact isGroupInvariantLaw_domMulAct_prefixLaw hexch fun i ↦ (hZ i).aemeasurable
  simpa [obsPrefix_apply] using
    pemiDetSetMC_scc_pullback (measurable_obsPrefix hZ) hP_inv hsel_meas hv_meas
      (Fin.last n) hα0
      (fun z πs ↦ (prop_pvalue_threshold F w G v z πs hα0 hα1).2) hpos

/-- Joint offline-online data map `(Z_0, ..., Z_{n_off-1}, Z_{n_off}, ..., Z_{n_off+n})` indexed
by `Fin n_off ⊕ Fin (n + 1)` (`instantiation.tex:194`). -/
def elondJointData {𝒳 Ω : Type*} (Z : ℕ → Ω → (𝒳 × ℝ) × ℝ)
    (n_off n : ℕ) (ω : Ω) : Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ :=
  Sum.elim (fun i : Fin n_off ↦ Z i.val ω) (fun j : Fin (n + 1) ↦ Z (n_off + j.val) ω)

private lemma isGroupInvariantLaw_elondJointData {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} {Z : ℕ → Ω → (𝒳 × ℝ) × ℝ} {n_off n : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt μ Z (n_off + (n + 1)))
    (hZ : ∀ i : Fin (n_off + (n + 1)), Measurable (Z i.val)) :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))))
      (μ.map (elondJointData Z n_off n)) := by
  let e : Fin n_off ⊕ Fin (n + 1) ≃ Fin (n_off + (n + 1)) := finSumFinEquiv
  have hmeas_obs : Measurable (obsPrefix Z (n_off + n)) :=
    measurable_obsPrefix fun i ↦ hZ ⟨i.val, by omega⟩
  have hP_inv := isGroupInvariantLaw_domMulAct_prefixLaw hexch fun i ↦ (hZ i).aemeasurable
  have hmap_obs : μ.map (obsPrefix Z (n_off + n)) =
      TauCeti.Probability.prefixLaw μ Z (n_off + (n + 1)) :=
    map_obsPrefix_eq_prefixLaw μ Z (n_off + n)
  let ψ : (Fin (n_off + (n + 1)) → (𝒳 × ℝ) × ℝ) →
      (Fin n_off ⊕ Fin (n + 1) → (𝒳 × ℝ) × ℝ) := fun w idx ↦ w (e idx)
  have hψ_meas : Measurable ψ := measurable_pi_iff.2 fun idx ↦ measurable_pi_apply (e idx)
  have hcomp_eq : ψ ∘ obsPrefix Z (n_off + n) = elondJointData Z n_off n := by
    funext ω idx
    rcases idx with i | j
    · simp [ψ, elondJointData, obsPrefix_apply, e]
    · simp [ψ, elondJointData, obsPrefix_apply, e]
  have hmap_joint : μ.map (elondJointData Z n_off n) =
      (TauCeti.Probability.prefixLaw μ Z (n_off + (n + 1))).map ψ := by
    rw [← hcomp_eq, ← Measure.map_map hψ_meas hmeas_obs, hmap_obs]
  intro g
  let π := DomMulAct.mk.symm g
  let σ : Equiv.Perm (Fin (n_off + (n + 1))) := e.symm.trans (π.trans e)
  rw [hmap_joint, Measure.map_map (measurable_const_smul g) hψ_meas]
  have hcomm : (fun x ↦ g • x) ∘ ψ = ψ ∘ (fun w ↦ DomMulAct.mk σ • w) := by
    funext w idx
    simp [ψ, DomMulAct.smul_apply, σ, π]
  rw [hcomm, ← Measure.map_map hψ_meas (measurable_const_smul (DomMulAct.mk σ)), hP_inv]

/-- **Selection-conditional coverage of Algorithm 2 (e-LOND mode)**: under joint exchangeability
of the `n_off` offline and `n + 1` online triples, `elondPredSet` achieves selection-conditional
coverage at least `1 - α` for `0 ≤ α < 1`. -/
theorem alg2_conformal_elond_scc {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → (𝒳 × ℝ) × ℝ} {n_off n M : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt μ Z (n_off + (n + 1)))
    (hZ : ∀ i : Fin (n_off + (n + 1)), Measurable (Z i.val))
    {F : 𝒳 → ℝ → ℝ} {α_fdr : ℝ} {γ : ℕ → ℝ}
    (hsel_meas : Measurable (elondSel (n_off := n_off) (n := n) F α_fdr γ))
    {v : (𝒳 × ℝ) × ℝ → ℝ} (hv_meas : Measurable v)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpos : μ {ω : Ω | elondSel F α_fdr γ (elondJointData Z n_off n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) := ⊤
    let Q := Measure.pi fun _ : Fin M ↦
      uniformOn (Set.univ : Set (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))))
    ((μ.prod Q)[|{p : Ω × (Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) |
        elondSel F α_fdr γ (elondJointData Z n_off n p.1) = true}]).real
      {p : Ω × (Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) |
        (Z (n_off + n) p.1).2 ∈
          elondPredSet F α_fdr γ v (elondJointData Z n_off n p.1) p.2 α} ≥
      1 - α := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hjoint_meas : Measurable (elondJointData Z n_off n) := by
    refine measurable_pi_iff.2 fun idx ↦ ?_
    rcases idx with i | j
    · exact hZ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    · exact hZ ⟨n_off + j.val, Nat.add_lt_add_left j.isLt n_off⟩
  simpa [elondJointData] using
    pemiDetSetMC_scc_pullback hjoint_meas (isGroupInvariantLaw_elondJointData hexch hZ)
      hsel_meas hv_meas (Sum.inr (Fin.last n)) hα0
      (fun z πs ↦ (prop_elond_threshold F α_fdr γ v z πs hα0 hα1).2) hpos

end ELondConformalSelection

end Papers.arxiv_2602_10018
