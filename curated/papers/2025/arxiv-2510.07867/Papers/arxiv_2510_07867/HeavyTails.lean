module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier de Juan, Santiago Mazuelas, "On the
   Optimality of the Median-of-Means Estimator under Adversarial Contamination",
   arXiv:2510.07867 (v1), https://arxiv.org/abs/2510.07867, DOI:
   https://doi.org/10.52202/085713-1138. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_07867.Defs

import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Affine

/-!
# Heavy-Tail and Symmetric Median-of-Means Upper Bounds

This module formalizes the empirical quantile concentration inequalities, the quantile master bound
for the Median-of-Means (MoM) estimator under adversarial $\alpha$-contamination, and the
minimax-optimal high-probability upper bounds over finite-variance ($\mathcal{P}_2$),
infinite-variance ($\mathcal{P}_{1+r}$, $r \in (0, 1)$), and symmetric linear-quantile
($\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$) distributions from Xabier de Juan and Santiago
Mazuelas, *"On the Optimality of the Median-of-Means Estimator under Adversarial Contamination"*
(`arXiv:2510.07867v1`, NeurIPS 2025).

## Main declarations

- `Papers.«arxiv-2510.07867».orderStatistic_le_quantile_prob`,
  `Papers.«arxiv-2510.07867».quantile_le_orderStatistic_prob`: empirical order-statistic bounds.
- `Papers.«arxiv-2510.07867».mom_error_le_quantile_prob`,
  `Papers.«arxiv-2510.07867».mom_error_le_quantile_prob_of_dvd`: general MoM quantile master bound.
- `Papers.«arxiv-2510.07867».heavyTailBlockCount`, `Papers.«arxiv-2510.07867».finiteVarMomConst`,
  `Papers.«arxiv-2510.07867».isTheta_finiteVarMomConst`,
  `Papers.«arxiv-2510.07867».mom_finite_variance_upper_bound`: $\mathcal{P}_2$ upper bound.
- `Papers.«arxiv-2510.07867».centeredMeanLaw_abs_rpow_le`,
  `Papers.«arxiv-2510.07867».infiniteVarMomConst`,
  `Papers.«arxiv-2510.07867».isTheta_infiniteVarMomConst`,
  `Papers.«arxiv-2510.07867».mom_infinite_variance_upper_bound`: $\mathcal{P}_{1+r}$ upper bound.
- `Papers.«arxiv-2510.07867».centeredMeanLaw_map_neg_eq`,
  `Papers.«arxiv-2510.07867».neg_centeredMeanQuantile_le_of_memLinearQuantileSymmetricClass`,
  `Papers.«arxiv-2510.07867».memLinearQuantileSymmetricClass_gaussianReal`,
  `Papers.«arxiv-2510.07867».symMomConst`,
  `Papers.«arxiv-2510.07867».mom_symmetric_upper_bound`:
  $\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$ Gaussian inhabitation and
  $O(\sqrt{\log(2/\delta)/n} + \alpha)$ upper bound.

## Source correspondence

- Lemma A.1 (`\label{lemma:quantil}`, `apendice.tex:13-66`) ->
  `orderStatistic_le_quantile_prob`, `quantile_le_orderStatistic_prob`
- Theorem 3.1 (`\label{thm:mom}`, `paper.tex:174-185`, `apendice.tex:71-108`) ->
  `mom_error_le_quantile_prob`, `mom_error_le_quantile_prob_of_dvd`
- Theorem 3.2 (`\label{thm:optim_mom}`, `paper.tex:221-233`, `apendice.tex:111-170`) ->
  `heavyTailBlockCount`, `finiteVarMomConst`, `isTheta_finiteVarMomConst`,
  `mom_finite_variance_upper_bound`
- Theorem 3.3 (`\label{thm:optim_mom_inf}`, `paper.tex:282-294`, `apendice.tex:173-219`) ->
  `centeredMeanLaw_abs_rpow_le`, `infiniteVarMomConst`, `isTheta_infiniteVarMomConst`,
  `mom_infinite_variance_upper_bound`
- Section 5 & Theorem 5.1 (`\label{thm:optim_mom_sym}`, `paper.tex:480-504`) ->
  `memLinearQuantileSymmetricClass_gaussianReal`, `symMomConst`, `mom_symmetric_upper_bound`

## Formalization notes

- In Theorem 3.1 (`paper.tex:177-184`), when $k \nmid n$ so $k \lfloor n / k \rfloor < n$, up to
  $\lfloor \alpha n \rfloor$ contaminated blocks shift the block-mean rank by $\alpha n / k$ rather
  than $\alpha m$ (matching whenever $k \mid n$); both forms are formalized below.
-/

public section

namespace Papers.arxiv_2510_07867

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Arithmetic, Outer-Measure, and Hoeffding Helpers -/

private lemma half_sub_inv_pos {γ : ℝ} (hγ : 2 < γ) : 0 < 1 / 2 - 1 / γ :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hγ)

private lemma two_mul_exp_neg_lt_iff {A δ : ℝ} (hδ0 : 0 < δ) :
    2 * Real.exp (-A) < δ ↔ Real.log (2 / δ) < A := by
  constructor
  · intro h
    have hexp : 2 / δ < Real.exp A := by
      rw [div_lt_iff₀ hδ0]
      calc (2 : ℝ) = 2 * Real.exp (-A) * Real.exp A := by rw [mul_assoc, ← Real.exp_add]; simp
        _ < δ * Real.exp A := mul_lt_mul_of_pos_right h (Real.exp_pos A)
        _ = Real.exp A * δ := mul_comm _ _
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) hexp
  · intro h
    have hexp : 2 / δ < Real.exp A := by
      rw [← Real.exp_log (div_pos zero_lt_two hδ0)]; exact Real.exp_lt_exp.mpr h
    rw [div_lt_iff₀ hδ0] at hexp
    calc 2 * Real.exp (-A) < Real.exp A * δ * Real.exp (-A) :=
          mul_lt_mul_of_pos_right hexp (Real.exp_pos (-A))
      _ = δ * (Real.exp A * Real.exp (-A)) := by ring
      _ = δ := by rw [← Real.exp_add]; simp

private lemma exp_neg_two_mul_sq_sqrt_log {a b N : ℝ} (hb : 0 < b) (hba : b ≤ a) (hN : 0 < N) :
    Real.exp (-2 * N * Real.sqrt (Real.log (a / b) / (2 * N)) ^ 2) = b / a := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hsq : Real.sqrt (Real.log (a / b) / (2 * N)) ^ 2 = Real.log (a / b) / (2 * N) :=
    Real.sq_sqrt (div_nonneg (Real.log_nonneg ((one_le_div hb).mpr hba)) (by positivity))
  have hinv : Real.log (b / a) = -Real.log (a / b) := by rw [← Real.log_inv, inv_div]
  have harg : -2 * N * (Real.log (a / b) / (2 * N)) = Real.log (b / a) := by
    rw [hinv]; field_simp [hN.ne']
  rw [hsq, harg, Real.exp_log (div_pos hb ha)]

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) : 1 - P.real Aᶜ ≤ P.real A := by
  have huniv : (1 : ℝ) = P.real univ := probReal_univ.symm
  have hsub : P.real (A ∪ Aᶜ) ≤ P.real A + P.real Aᶜ := measureReal_union_le A Aᶜ
  rw [union_compl_self] at hsub; linarith

private lemma one_sub_add_le_measureReal_inter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω) : 1 - P.real Aᶜ - P.real Bᶜ ≤ P.real (A ∩ B) := by
  have hunion : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
    rw [compl_inter]; exact measureReal_union_le Aᶜ Bᶜ
  linarith [one_sub_measureReal_compl_le P (A ∩ B)]

private lemma iid_card_mem_ge_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Z : Fin N → Ω → ℝ} {ν : Measure ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i : Fin N, HasLaw (Z i) ν P)
    {pred : ℝ → Prop} [DecidablePred pred] (hs : MeasurableSet {x : ℝ | pred x})
    {θ η : ℝ} (hη : 0 ≤ η) (hνs : ν.real {x : ℝ | pred x} ≤ θ - η) :
    P.real {ω | (N : ℝ) * θ ≤ ((Finset.univ.filter fun i : Fin N ↦ pred (Z i ω)).card : ℝ)} ≤
      Real.exp (-2 * (N : ℝ) * η ^ 2) := by
  let s : Set ℝ := {x : ℝ | pred x}
  let g : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hs
  let W : Fin N → Ω → ℝ := fun i ω ↦ g (Z i ω) - ν.real s
  have hindW : iIndepFun W P :=
    hindep.comp (fun _ x ↦ g x - ν.real s) (fun _ ↦ hg.sub_const _)
  have hsubW : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasSubgaussianMGF (W i) (1 / 4 : ℝ≥0) P := by
    intro i _
    have hm : AEMeasurable (g ∘ Z i) P := hg.comp_aemeasurable (hlaw i).aemeasurable
    have hb : ∀ᵐ ω ∂P, (g ∘ Z i) ω ∈ Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun ω ↦ by by_cases h : pred (Z i ω) <;> simp [g, s, h]
    have hexp : P[g ∘ Z i] = ν.real s := by
      rw [(hlaw i).integral_comp hg.aestronglyMeasurable]
      dsimp [g]; rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    have hsub := hasSubgaussianMGF_of_mem_Icc hm hb
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
    rwa [hc, hexp] at hsub
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindW hsubW
    (ε := (N : ℝ) * η) (by positivity)
  have hsub_set :
      {ω | (N : ℝ) * θ ≤ ((Finset.univ.filter fun i : Fin N ↦ pred (Z i ω)).card : ℝ)} ⊆
        {ω | (N : ℝ) * η ≤ ∑ i : Fin N, W i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum : ∑ i : Fin N, g (Z i ω) =
        ((Finset.univ.filter fun i : Fin N ↦ pred (Z i ω)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : pred (Z i ω) <;> simp [g, s, h]
    have hWsum : ∑ i : Fin N, W i ω = (∑ i : Fin N, g (Z i ω)) - (N : ℝ) * ν.real s := by
      simp [W, Finset.sum_sub_distrib]
    linarith [mul_le_mul_of_nonneg_left hνs (Nat.cast_nonneg N)]
  refine (measureReal_mono (μ := P) hsub_set).trans (hhoeff.trans_eq ?_)
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
    push_cast; field_simp [hNpos.ne']; ring

private lemma iid_card_le_le_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Z : Fin N → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun Z P) (hlaw : ∀ i : Fin N, HasLaw (Z i) ν P)
    {q ε η : ℝ} (hη : 0 ≤ η) (hνs : ε + η ≤ cdf ν q) :
    P.real {ω | ((Finset.univ.filter fun i : Fin N ↦ Z i ω ≤ q).card : ℝ) ≤ (N : ℝ) * ε} ≤
      Real.exp (-2 * (N : ℝ) * η ^ 2) := by
  have hIoi : ν.real {x : ℝ | q < x} ≤ (1 - ε) - η := by
    change ν.real (Ioi q) ≤ (1 - ε) - η
    linarith [Measure.measureReal_Ioi_eq_one_sub_cdf ν q]
  refine (measureReal_mono (μ := P) fun ω hω ↦ ?_).trans
    (iid_card_mem_ge_prob_le hindep hlaw (pred := fun x ↦ q < x) measurableSet_Ioi hη hIoi)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hpart : ((Finset.univ.filter fun i : Fin N ↦ Z i ω ≤ q).card : ℝ) +
      ((Finset.univ.filter fun i : Fin N ↦ q < Z i ω).card : ℝ) = (N : ℝ) := by
    exact_mod_cast (by simpa [not_le] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin N ↦ Z i ω ≤ q))
  linarith

/-! ### Empirical Order-Statistic Concentration (Lemma A.1) -/

/-- For $n$ i.i.d. real random variables $X_1, \ldots, X_n$ with common law $\mathrm{p}$, rank
$r \in \{1, \ldots, n\}$, and $\delta \in (0, 1]$, if
$r / n + \sqrt{\log(1 / \delta) / (2 n)} \in (0, 1)$, then the $r$-th empirical order statistic is
at most $\mathrm{p}.\mathrm{quantile}(r / n + \sqrt{\log(1 / \delta) / (2 n)})$ with probability at
least $1 - \delta$. -/
theorem orderStatistic_le_quantile_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {p : Measure ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j : Fin n, HasLaw (X j) p P)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht : (r : ℝ) / n + Real.sqrt (Real.log (1 / δ) / (2 * n)) ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | TauCeti.orderStatistic ⟨r - 1, by omega⟩ (X · ω) ≤
      p.quantile ((r : ℝ) / n + Real.sqrt (Real.log (1 / δ) / (2 * n)))} := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hr1.trans hrn)
  have _ : IsProbabilityMeasure p := (hlaw ⟨0, by omega⟩).isProbabilityMeasure_iff.mp inferInstance
  let ε : ℝ := (r : ℝ) / n
  let η : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * n))
  let q : ℝ := p.quantile (ε + η)
  have htail := iid_card_le_le_prob_le hindep hlaw (Real.sqrt_nonneg _)
    (Measure.le_cdf_quantile p ht.2)
  have hsub : {ω | TauCeti.orderStatistic ⟨r - 1, by omega⟩ (X · ω) ≤ q}ᶜ ⊆
      {ω | ((Finset.univ.filter fun j : Fin n ↦ X j ω ≤ q).card : ℝ) ≤ (n : ℝ) * ε} := by
    intro ω hω
    simp only [mem_compl_iff, Set.mem_ofPred_eq, TauCeti.orderStatistic_le_iff, not_lt] at hω ⊢
    have hle : ((Finset.univ.filter fun j : Fin n ↦ X j ω ≤ q).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show _ ≤ r by omega)
    have hne : (n : ℝ) * ε = (r : ℝ) := by dsimp [ε]; field_simp [hn0.ne']
    linarith
  have hexp : Real.exp (-2 * (n : ℝ) * η ^ 2) = δ := by
    simpa [η] using exp_neg_two_mul_sq_sqrt_log hδ0 hδ1 hn0
  linarith [(measureReal_mono (μ := P) hsub).trans (htail.trans_eq hexp),
    one_sub_measureReal_compl_le P {ω | TauCeti.orderStatistic ⟨r - 1, by omega⟩ (X · ω) ≤ q}]

/-- For $n$ i.i.d. real random variables $X_1, \ldots, X_n$ with common law $\mathrm{p}$, rank
$r \in \{1, \ldots, n\}$, and $\delta \in (0, 1]$, if
$r / n - \sqrt{\log(1 / \delta) / (2 n)} \in (0, 1)$, then the $r$-th empirical order statistic is
at least $\mathrm{p}.\mathrm{quantile}(r / n - \sqrt{\log(1 / \delta) / (2 n)})$ with probability at
least $1 - \delta$. -/
theorem quantile_le_orderStatistic_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {p : Measure ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j : Fin n, HasLaw (X j) p P)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht : (r : ℝ) / n - Real.sqrt (Real.log (1 / δ) / (2 * n)) ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω |
      p.quantile ((r : ℝ) / n - Real.sqrt (Real.log (1 / δ) / (2 * n))) ≤
        TauCeti.orderStatistic ⟨r - 1, by omega⟩ (X · ω)} := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hr1.trans hrn)
  have _ : IsProbabilityMeasure p := (hlaw ⟨0, by omega⟩).isProbabilityMeasure_iff.mp inferInstance
  let ε : ℝ := (r : ℝ) / n
  let η : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * n))
  let q : ℝ := p.quantile (ε - η)
  have htail := iid_card_mem_ge_prob_le hindep hlaw (pred := fun x ↦ x < q) measurableSet_Iio
    (Real.sqrt_nonneg _) (Measure.measureReal_Iio_quantile_le p ht.1)
  have hsub : {ω | q ≤ TauCeti.orderStatistic ⟨r - 1, by omega⟩ (X · ω)}ᶜ ⊆
      {ω | (n : ℝ) * ε ≤ ((Finset.univ.filter fun j : Fin n ↦ X j ω < q).card : ℝ)} := by
    intro ω hω
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le, TauCeti.orderStatistic_lt_iff] at hω ⊢
    have hge : (r : ℝ) ≤ ((Finset.univ.filter fun j : Fin n ↦ X j ω < q).card : ℝ) := by
      exact_mod_cast (show r ≤ _ by omega)
    have hne : (n : ℝ) * ε = (r : ℝ) := by dsimp [ε]; field_simp [hn0.ne']
    linarith
  have hexp : Real.exp (-2 * (n : ℝ) * η ^ 2) = δ := by
    simpa [η] using exp_neg_two_mul_sq_sqrt_log hδ0 hδ1 hn0
  linarith [(measureReal_mono (μ := P) hsub).trans (htail.trans_eq hexp),
    one_sub_measureReal_compl_le P {ω | q ≤ TauCeti.orderStatistic ⟨r - 1, by omega⟩ (X · ω)}]

/-! ### Disjoint Block Independence, Perturbation, and Theorem 3.1 -/

private lemma iIndepFun_disjoint_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} {Z : Fin n → Ω → ℝ}
    (hZ : ∀ j : Fin n, AEMeasurable (Z j) P) (hindep : iIndepFun Z P)
    {blocks : Fin k → Finset (Fin n)} (hdisj : Pairwise (Disjoint on blocks)) :
    iIndepFun (fun (i : Fin k) ω (j : blocks i) ↦ Z j.1 ω) P := by
  classical
  let W (i : Fin k) (ω : Ω) (j : blocks i) : ℝ := (hZ j.1).mk (Z j.1) ω
  have hZW (i : Fin k) : (fun ω (j : blocks i) ↦ Z j.1 ω) =ᵐ[P] W i :=
    (Filter.eventually_all.2 fun j : blocks i ↦ (hZ j.1).ae_eq_mk).mono fun _ hω ↦ funext hω
  have hindep' := hindep.congr fun j ↦ (hZ j).ae_eq_mk
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun F sets hsets ↦ ?_).congr
    fun i ↦ (hZW i).symm
  induction F using Finset.induction with
  | empty => simp
  | insert i₀ F' hi₀ ih =>
    have hdu : Disjoint (blocks i₀) (F'.biUnion blocks) :=
      (Finset.disjoint_biUnion_right (blocks i₀) F' blocks).2 fun i hi ↦ hdisj fun h ↦ hi₀ (h ▸ hi)
    have hind2 := hindep'.indepFun_finset (blocks i₀) (F'.biUnion blocks) hdu
      fun j ↦ (hZ j).measurable_mk
    let Φ : (F'.biUnion blocks → ℝ) → ((i : F') → blocks i.1 → ℝ) :=
      fun u i j ↦ u ⟨j.1, Finset.mem_biUnion.2 ⟨i.1, i.2, j.2⟩⟩
    have hΦ : Measurable Φ :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    let E : Set ((i : F') → blocks i.1 → ℝ) := Set.univ.pi fun i : F' ↦ sets i.1
    have hmul := (hind2.comp measurable_id hΦ).measure_inter_preimage_eq_mul (sets i₀) E
      (hsets i₀ (Finset.mem_insert_self i₀ F'))
      (.univ_pi fun i ↦ hsets i.1 (Finset.mem_insert_of_mem i.2))
    have hpre : (Φ ∘ fun ω (j : F'.biUnion blocks) ↦ (hZ j.1).mk (Z j.1) ω) ⁻¹' E =
        ⋂ i ∈ F', W i ⁻¹' sets i := by ext ω; simp [E, Φ, W]
    rw [Function.id_comp, hpre] at hmul
    rw [Finset.set_biInter_insert, Finset.prod_insert hi₀, hmul,
      ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]

private lemma iIndepFun_and_hasLaw_centeredCleanBlocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} {Xstar : Fin n → Ω → ℝ} {p : Measure ℝ}
    (hindep : iIndepFun Xstar P) (hlaw : ∀ j : Fin n, HasLaw (Xstar j) p P)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks) :
    iIndepFun (fun (i : Fin k) ω ↦ blockSampleMean (blocks i) (Xstar · ω) - distMean p) P ∧
      ∀ i : Fin k, HasLaw (fun ω ↦ blockSampleMean (blocks i) (Xstar · ω) - distMean p)
        (centeredMeanLaw p (n / k)) P := by
  let m := n / k
  let e (i : Fin k) : Fin m ≃ blocks i := ((blocks i).orderIsoOfFin (hblocks.card_eq i)).toEquiv
  let φ (i : Fin k) (u : blocks i → ℝ) : ℝ :=
    centeredBlockAvg m (distMean p) (fun l : Fin m ↦ u (e i l))
  have hφ (i : Fin k) : Measurable (φ i) :=
    (measurable_centeredBlockAvg m (distMean p)).comp
      (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (e i l))
  have heq (i : Fin k) (ω : Ω) :
      φ i (fun j : blocks i ↦ Xstar j.1 ω) =
        blockSampleMean (blocks i) (Xstar · ω) - distMean p := by
    dsimp [φ]; rw [centeredBlockAvg_def, blockSampleMean_def, hblocks.card_eq i]
    rw [Fintype.sum_equiv (e i) (fun l ↦ Xstar (e i l).1 ω) (fun j ↦ Xstar j.1 ω) (fun _ ↦ rfl),
      Finset.sum_coe_sort (blocks i) (fun j ↦ Xstar j ω)]
  refine ⟨((iIndepFun_disjoint_blocks (fun j ↦ (hlaw j).aemeasurable) hindep
      hblocks.pairwise_disjoint).comp φ hφ).congr fun i ↦ Eventually.of_forall (heq i), fun i ↦ ?_⟩
  have hpi : HasLaw (fun ω (l : Fin m) ↦ Xstar (e i l).1 ω) (Measure.pi fun _ : Fin m ↦ p) P :=
    (hindep.precomp (Subtype.val_injective.comp (e i).injective)).hasLaw_pi fun l ↦ hlaw (e i l).1
  have hmap : HasLaw (centeredBlockAvg m (distMean p))
      (centeredMeanLaw p m) (Measure.pi fun _ : Fin m ↦ p) := by
    rw [centeredMeanLaw_def]
    exact hasLaw_map (measurable_centeredBlockAvg m (distMean p)).aemeasurable
  exact ProbabilityTheory.HasLaw.congr (hmap.fun_comp hpi)
    (Eventually.of_forall fun ω ↦ (heq i ω).symm)

private lemma orderStatistic_le_add_of_card_ne_le {k : ℕ} {u v : Fin k → ℝ} (a : ℕ) {s : ℕ}
    (ha : a < k) (has : a + s < k)
    (hcard : (Finset.univ.filter fun i : Fin k ↦ u i ≠ v i).card ≤ s) :
    TauCeti.orderStatistic ⟨a, ha⟩ u ≤ TauCeti.orderStatistic ⟨a + s, has⟩ v := by
  classical
  let T := TauCeti.orderStatistic ⟨a + s, has⟩ v
  change TauCeti.orderStatistic ⟨a, ha⟩ u ≤ T
  rw [TauCeti.orderStatistic_le_iff]
  have hvT : a + s < (Finset.univ.filter fun i : Fin k ↦ v i ≤ T).card := by
    simpa using (TauCeti.orderStatistic_le_iff ⟨a + s, has⟩ v T).mp le_rfl
  have hsub : Finset.univ.filter (fun i : Fin k ↦ v i ≤ T) \
      Finset.univ.filter (fun i : Fin k ↦ u i ≠ v i) ⊆
      Finset.univ.filter (fun i : Fin k ↦ u i ≤ T) := fun i hi ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hi ⊢
    linarith
  have hcu := (Finset.le_card_sdiff (Finset.univ.filter fun i : Fin k ↦ u i ≠ v i)
    (Finset.univ.filter fun i : Fin k ↦ v i ≤ T)).trans (Finset.card_le_card hsub)
  change a < _; omega

private lemma card_contaminated_blocks_le {n k : ℕ} {blocks : Fin k → Finset (Fin n)}
    (hblocks : IsDisjointBlockFamily blocks) {α : ℝ} {xstar x : Fin n → ℝ}
    (hcont : IsSampleAlphaContaminated α xstar x) :
    (Finset.univ.filter fun i : Fin k ↦
      blockSampleMean (blocks i) x ≠ blockSampleMean (blocks i) xstar).card ≤ ⌊α * (n : ℝ)⌋₊ := by
  classical
  let D := Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j
  let Bbad := Finset.univ.filter fun i : Fin k ↦
    blockSampleMean (blocks i) x ≠ blockSampleMean (blocks i) xstar
  have hne : ∀ i ∈ Bbad, 1 ≤ (blocks i ∩ D).card := fun i hi ↦ Finset.one_le_card.mpr <| by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine (Finset.mem_filter.mp hi).2 ?_
    rw [blockSampleMean_def, blockSampleMean_def]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by_contra fun hjne ↦ Finset.notMem_empty j
      (hemp ▸ Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩⟩)
  have hdisj : (Bbad : Set (Fin k)).PairwiseDisjoint (fun i ↦ blocks i ∩ D) := fun _ _ _ _ h ↦
    (hblocks.pairwise_disjoint h).mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard : Bbad.card ≤ (Bbad.biUnion fun i ↦ blocks i ∩ D).card := by
    rw [Finset.card_biUnion hdisj]; simpa using Finset.sum_le_sum hne
  have hsub : (Bbad.biUnion fun i ↦ blocks i ∩ D) ⊆ D := fun j hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨_, _, hji⟩; exact (Finset.mem_inter.mp hji).2
  exact (hcard.trans (Finset.card_le_card hsub)).trans
    (Nat.le_floor (isSampleAlphaContaminated_iff_card_ne_le.mp hcont))

/-- For $1 \le k \le n$ disjoint blocks of size $m = \lfloor n / k \rfloor$ and any
$\alpha$-contaminated sample with $0 \le \alpha$ and $2 \alpha n < k$, for every confidence
parameter $\delta \in (2 \exp(-2 k (1 / 2 - \alpha n / k)^2), 1]$, the estimation error of the
Median-of-Means estimator around $\mu_{\mathrm{p}}$ is bounded with probability at least
$1 - \delta$ by the maximum of the upper and negated lower centered block-average quantiles at
levels $1 / 2 \pm (\sqrt{\log(2 / \delta) / (2 k)} + \alpha n / k)$. -/
theorem mom_error_le_quantile_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hkn : k ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hαk : 2 * α * (n : ℝ) < (k : ℝ))
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hint : Integrable (id : ℝ → ℝ) p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P)
    {δ : ℝ} (hδ : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      max (centeredMeanQuantile p (n / k)
          (1 / 2 + Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k))
        (-centeredMeanQuantile p (n / k)
          (1 / 2 - Real.sqrt (Real.log (2 / δ) / (2 * k)) - α * (n : ℝ) / k))} := by
  classical
  have _ := hint
  have hk1 : 1 ≤ k := NeZero.one_le
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have _ : IsProbabilityMeasure p :=
    (hcont.hasLaw_clean ⟨0, by omega⟩).isProbabilityMeasure_iff.mp inferInstance
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  let m := n / k
  let s := ⌊α * (n : ℝ)⌋₊
  have hs_real : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have h2s_lt : 2 * s < k := by exact_mod_cast (show (2 * (s : ℝ)) < (k : ℝ) by linarith)
  have hmed_add_lt : (k - 1) / 2 + s < k := by omega
  let η : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * k))
  let εpos : ℝ := 1 / 2 + α * (n : ℝ) / k
  let εneg : ℝ := 1 / 2 - α * (n : ℝ) / k
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hεneg_pos : 0 < εneg := by
    have : α * (n : ℝ) / k < 1 / 2 := (div_lt_iff₀ hk0).mpr (by linarith)
    dsimp [εneg]; linarith
  have hlog_lt : Real.log (2 / δ) < 2 * (k : ℝ) * εneg ^ 2 :=
    (two_mul_exp_neg_lt_iff hδ0).mp (by simpa [εneg, neg_mul] using hδ)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hlog_pos (by positivity))
  have hη_lt : η < εneg := by
    rw [← Real.sqrt_sq hεneg_pos.le]
    exact Real.sqrt_lt_sqrt (div_nonneg hlog_pos.le (by positivity))
      ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hα_nn : 0 ≤ α * (n : ℝ) / k := div_nonneg (by positivity) hk0.le
  have htpos : εpos + η ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [εpos]; linarith, ?_⟩; dsimp [εpos, εneg] at *; linarith
  have htneg : εneg - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by dsimp [εneg] at *; linarith⟩
  obtain ⟨hindB, hlawB⟩ :=
    iIndepFun_and_hasLaw_centeredCleanBlocks hcont.indep_clean hcont.hasLaw_clean hblocks
  let B : Fin k → Ω → ℝ := fun i ω ↦ blockSampleMean (blocks i) (Xstar · ω) - distMean p
  let u : ℝ := centeredMeanQuantile p m (1 / 2 + η + α * (n : ℝ) / k)
  let l : ℝ := centeredMeanQuantile p m (1 / 2 - η - α * (n : ℝ) / k)
  have hu_eq : u = (centeredMeanLaw p m).quantile (εpos + η) := by
    dsimp only [u]; rw [centeredMeanQuantile_def]; congr 1; dsimp [εpos]; ring
  have hl_eq : l = (centeredMeanLaw p m).quantile (εneg - η) := by
    dsimp only [l]; rw [centeredMeanQuantile_def]; congr 1; dsimp [εneg]; ring
  have hexp_half : Real.exp (-2 * (k : ℝ) * η ^ 2) = δ / 2 := by
    simpa [η] using exp_neg_two_mul_sq_sqrt_log hδ0 (by linarith : δ ≤ 2) hk0
  let Aup : Set Ω := {ω | TauCeti.orderStatistic ⟨(k - 1) / 2 + s, hmed_add_lt⟩ (B · ω) ≤ u}
  let Alo : Set Ω := {ω | l ≤ TauCeti.orderStatistic ⟨(k - 1) / 2 - s, by omega⟩ (B · ω)}
  have hAup_compl : P.real Aupᶜ ≤ δ / 2 := by
    have hcdf : εpos + η ≤ cdf (centeredMeanLaw p m) u := by
      rw [hu_eq]; exact Measure.le_cdf_quantile (centeredMeanLaw p m) htpos.2
    refine (measureReal_mono (μ := P) fun ω hω ↦ ?_).trans
      ((iid_card_le_le_prob_le hindB hlawB hη_pos.le hcdf).trans_eq hexp_half)
    simp only [Aup, mem_compl_iff, Set.mem_ofPred_eq, TauCeti.orderStatistic_le_iff,
      not_lt] at hω ⊢
    have h2m : 2 * ((k - 1) / 2) < k := by omega
    have hmed_r : (2 : ℝ) * (((k - 1) / 2 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast h2m
    have hcr : ((Finset.univ.filter fun i : Fin k ↦ B i ω ≤ u).card : ℝ) ≤
        (((k - 1) / 2 : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast hω
    have hkε : (k : ℝ) * εpos = (k : ℝ) / 2 + α * (n : ℝ) := by
      dsimp [εpos]; field_simp [hk0.ne']
    linarith
  have hAlo_compl : P.real Aloᶜ ≤ δ / 2 := by
    have hIio : (centeredMeanLaw p m).real {x : ℝ | x < l} ≤ εneg - η := by
      rw [hl_eq]; exact Measure.measureReal_Iio_quantile_le (centeredMeanLaw p m) htneg.1
    refine (measureReal_mono (μ := P) fun ω hω ↦ ?_).trans
      ((iid_card_mem_ge_prob_le hindB hlawB (pred := fun x ↦ x < l) measurableSet_Iio
        hη_pos.le hIio).trans_eq hexp_half)
    simp only [Alo, mem_compl_iff, Set.mem_ofPred_eq, not_le,
      TauCeti.orderStatistic_lt_iff] at hω ⊢
    have h2m : k ≤ 2 * (((k - 1) / 2) + 1) := by omega
    have hmed_r : (k : ℝ) ≤ (2 : ℝ) * ((((k - 1) / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast h2m
    have hsc : (((k - 1) / 2 - s + 1 : ℕ) : ℝ) = ((((k - 1) / 2 + 1) : ℕ) : ℝ) - (s : ℝ) := by
      rw [(by omega : (k - 1) / 2 - s + 1 = ((k - 1) / 2 + 1) - s), Nat.cast_sub (by omega)]
    have hcr : (((k - 1) / 2 - s + 1 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k ↦ B i ω < l).card : ℝ) := by
      exact_mod_cast (show (k - 1) / 2 - s + 1 ≤ _ by omega)
    have hkε : (k : ℝ) * εneg = (k : ℝ) / 2 - α * (n : ℝ) := by
      dsimp [εneg]; field_simp [hk0.ne']
    linarith
  have hinter_sub : Aup ∩ Alo ⊆
      {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ max u (-l)} := by
    intro ω ⟨hω_up, hω_lo⟩
    simp only [Aup, Alo, Set.mem_ofPred_eq] at hω_up hω_lo ⊢
    let Bcont : Fin k → ℝ := fun i ↦ blockSampleMean (blocks i) (X · ω) - distMean p
    have hshift : medianOfMeans blocks (X · ω) - distMean p =
        TauCeti.orderStatistic (momMedianIndex k) Bcont := by
      rw [medianOfMeans_def]
      exact (TauCeti.orderStatistic_comp_of_monotone (fun t : ℝ ↦ t - distMean p)
        (fun _ _ hab ↦ sub_le_sub_right hab _) (momMedianIndex k)
        (fun i ↦ blockSampleMean (blocks i) (X · ω))).symm
    have hne1 : (Finset.univ.filter fun i : Fin k ↦ Bcont i ≠ B i ω).card ≤ s := by
      convert card_contaminated_blocks_le hblocks (hcont.contaminated_bound ω) using 2
      ext i; simp [Bcont, B]
    have hne2 : (Finset.univ.filter fun i : Fin k ↦ B i ω ≠ Bcont i).card ≤ s := by
      convert hne1 using 2; ext i; simp [ne_comm]
    have hle : TauCeti.orderStatistic (momMedianIndex k) Bcont ≤
        TauCeti.orderStatistic ⟨(k - 1) / 2 + s, hmed_add_lt⟩ (B · ω) := by
      have h := orderStatistic_le_add_of_card_ne_le ((k - 1) / 2) (by omega) hmed_add_lt hne1
      have hmed_eq : (⟨(k - 1) / 2, by omega⟩ : Fin k) = momMedianIndex k := by
        ext; simp [val_momMedianIndex]
      rwa [hmed_eq] at h
    have hge : TauCeti.orderStatistic ⟨(k - 1) / 2 - s, by omega⟩ (B · ω) ≤
        TauCeti.orderStatistic (momMedianIndex k) Bcont := by
      have h := orderStatistic_le_add_of_card_ne_le ((k - 1) / 2 - s) (by omega) (by omega) hne2
      have hidx : (⟨(k - 1) / 2 - s + s, by omega⟩ : Fin k) = momMedianIndex k := by
        ext; simp [val_momMedianIndex]; omega
      rwa [hidx] at h
    rw [hshift, abs_le]
    exact ⟨by linarith [le_max_right u (-l)], by linarith [le_max_left u (-l)]⟩
  linarith [one_sub_add_le_measureReal_inter P Aup Alo, measureReal_mono (μ := P) hinter_sub]

/-- Specialization of `mom_error_le_quantile_prob` to $k \mid n$, where
$\alpha n / k = \alpha m$. -/
theorem mom_error_le_quantile_prob_of_dvd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hkn : k ≤ n) (hdvd : k ∣ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hαk : 2 * α * (n : ℝ) < (k : ℝ))
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hint : Integrable (id : ℝ → ℝ) p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P)
    {δ : ℝ} (hδ : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n / k : ℕ)) ^ 2) < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      max (centeredMeanQuantile p (n / k)
          (1 / 2 + Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n / k : ℕ)))
        (-centeredMeanQuantile p (n / k)
          (1 / 2 - Real.sqrt (Real.log (2 / δ) / (2 * k)) - α * (n / k : ℕ)))} := by
  have hdiv : α * ((n / k : ℕ) : ℝ) = α * (n : ℝ) / k := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (NeZero.ne k))]; ring
  rw [hdiv] at hδ ⊢
  exact mom_error_le_quantile_prob hkn hα0 hαk hblocks hint hcont hδ hδ1

private lemma mom_error_le_of_quantile_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hkn : k ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hαk : 2 * α * (n : ℝ) < (k : ℝ))
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hint : Integrable (id : ℝ → ℝ) p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P)
    {δ B : ℝ} (hδ : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ)
    (hδ1 : δ ≤ 1)
    (hB : max (centeredMeanQuantile p (n / k)
          (1 / 2 + (Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k)))
        (-centeredMeanQuantile p (n / k)
          (1 / 2 - (Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k))) ≤ B) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ B} := by
  refine (mom_error_le_quantile_prob hkn hα0 hαk hblocks hint hcont hδ hδ1).trans
    (measureReal_mono (μ := P) fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [show 1 / 2 + Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k =
      1 / 2 + (Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k) by ring,
    show 1 / 2 - Real.sqrt (Real.log (2 / δ) / (2 * k)) - α * (n : ℝ) / k =
      1 / 2 - (Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k) by ring] at hω
  exact hω.trans hB

/-! ### Moment and Markov Quantile Bounds for Centered Block Averages -/

private lemma abs_add_rpow_le_two_rpow_mul (a b : ℝ) {s : ℝ} (hs0 : 0 ≤ s) :
    |a + b| ^ s ≤ (2 : ℝ) ^ s * (|a| ^ s + |b| ^ s) := by
  have hab : |a + b| ≤ 2 * max |a| |b| := by
    linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]
  refine (Real.rpow_le_rpow (abs_nonneg _) hab hs0).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

private lemma centeredMeanLaw_abs_rpow_le_general {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    {p : Measure ℝ} (hp : MemFiniteMomentClass s p) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun z : ℝ ↦ |z| ^ s) (centeredMeanLaw p m) ∧
      (∫ z : ℝ, |z| ^ s ∂centeredMeanLaw p m) ≤
        (2 : ℝ) ^ (2 - s) * (m : ℝ) ^ (1 - s) * absCentralMoment p s := by
  have _ : IsProbabilityMeasure p := hp.isProb
  have hs0 : 0 ≤ s := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let μ_pi : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ p
  let Z : Fin m → (Fin m → ℝ) → ℝ := fun l y ↦ y l - distMean p
  have hindZ : iIndepFun Z μ_pi :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ p) fun _ ↦ aemeasurable_id).comp
      (fun _ x ↦ x - distMean p) (fun _ ↦ measurable_id.sub_const _)
  have hlaw_eval (l : Fin m) : HasLaw (fun y : Fin m → ℝ ↦ y l) p μ_pi :=
    (measurePreserving_eval (fun _ : Fin m ↦ p) l).hasLaw
  have hint_sub : Integrable (fun x : ℝ ↦ |x - distMean p| ^ s) p := by
    refine Integrable.mono'
      ((hp.integrable_abs_rpow.add (integrable_const (|-distMean p| ^ s))).const_mul ((2 : ℝ) ^ s))
      (((continuous_abs.measurable.comp (measurable_id.sub_const (distMean p))).pow_const
        s).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s), sub_eq_add_neg]
    exact abs_add_rpow_le_two_rpow_mul x (-distMean p) hs0
  have hintZ (l : Fin m) : Integrable (fun y ↦ |Z l y| ^ s) μ_pi :=
    (hlaw_eval l).integrable_comp (f := fun x : ℝ ↦ |x - distMean p| ^ s) hint_sub
  have hmeanZ (l : Fin m) : ∫ y, Z l y ∂μ_pi = 0 := by
    have hcomp := (hlaw_eval l).integral_comp (f := fun x : ℝ ↦ x - distMean p)
      (measurable_id.sub_const _).aestronglyMeasurable
    change (∫ y, ((fun x : ℝ ↦ x - distMean p) ∘ fun y : Fin m → ℝ ↦ y l) y ∂μ_pi) = 0
    rw [hcomp, integral_sub (show Integrable (fun x : ℝ ↦ x) p from hp.integrable_id)
      (integrable_const _), ← distMean_def]; simp
  have hmomZ (l : Fin m) : ∫ y, |Z l y| ^ s ∂μ_pi = absCentralMoment p s := by
    change (∫ y, ((fun x : ℝ ↦ |x - distMean p| ^ s) ∘ fun y : Fin m → ℝ ↦ y l) y ∂μ_pi) = _
    rw [(hlaw_eval l).integral_comp hint_sub.aestronglyMeasurable, ← absCentralMoment_def]
  have hint_sum (F : Finset (Fin m)) : Integrable (fun y ↦ |∑ l ∈ F, Z l y| ^ s) μ_pi := by
    induction F using Finset.induction with
    | empty => simp [Real.zero_rpow (by linarith : s ≠ 0)]
    | insert l₀ F' hl₀ ih =>
      refine Integrable.mono' (((hintZ l₀).add ih).const_mul ((2 : ℝ) ^ s))
        (((continuous_abs.measurable.comp
          (Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).sub_const _)).pow_const
            s).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s), Finset.sum_insert hl₀]
      exact abs_add_rpow_le_two_rpow_mul (Z l₀ y) (∑ l ∈ F', Z l y) hs0
  have havg_eq (y : Fin m → ℝ) :
      |centeredBlockAvg m (distMean p) y| ^ s = (m : ℝ) ^ (-s) * |∑ l : Fin m, Z l y| ^ s := by
    have hlin : centeredBlockAvg m (distMean p) y = (m : ℝ)⁻¹ * ∑ l : Fin m, Z l y := by
      rw [centeredBlockAvg_def]
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hm0.ne']
    rw [hlin, abs_mul, abs_of_pos (inv_pos.mpr hm0), Real.mul_rpow (by positivity) (abs_nonneg _),
      Real.inv_rpow hm0.le, ← Real.rpow_neg hm0.le]
  let φ : ℝ → ℝ := fun z ↦ |z| ^ s
  have hφ_meas : Measurable φ := continuous_abs.measurable.pow_const s
  have hint_comp : Integrable (φ ∘ centeredBlockAvg m (distMean p)) μ_pi :=
    ((hint_sum Finset.univ).const_mul ((m : ℝ) ^ (-s))).congr
      (Eventually.of_forall fun y ↦ (havg_eq y).symm)
  have hint_law : Integrable φ (centeredMeanLaw p m) := by
    rw [centeredMeanLaw_def]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable
      (measurable_centeredBlockAvg m (distMean p)).aemeasurable).mpr hint_comp
  refine ⟨hint_law, ?_⟩
  have hint_eq : (∫ z : ℝ, φ z ∂centeredMeanLaw p m) =
      (m : ℝ) ^ (-s) * ∫ y, |∑ l : Fin m, Z l y| ^ s ∂μ_pi := by
    rw [centeredMeanLaw_def, integral_map (measurable_centeredBlockAvg m (distMean p)).aemeasurable
      hφ_meas.aestronglyMeasurable, integral_congr_ae (Eventually.of_forall havg_eq),
      integral_const_mul]
  have hvbe := hindZ.integral_abs_sum_rpow_le (s := Finset.univ) hs1 hs2
    (fun l _ ↦ ((measurable_pi_apply l).sub_const _).aemeasurable)
    (fun l _ ↦ hintZ l) (fun l _ ↦ hmeanZ l)
  simp only [hmomZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvbe
  rw [show (∫ z : ℝ, |z| ^ s ∂centeredMeanLaw p m) = ∫ z : ℝ, φ z ∂centeredMeanLaw p m from rfl,
    hint_eq]
  calc (m : ℝ) ^ (-s) * ∫ y, |∑ l : Fin m, Z l y| ^ s ∂μ_pi
      ≤ (m : ℝ) ^ (-s) * ((2 : ℝ) ^ (2 - s) * ((m : ℝ) * absCentralMoment p s)) :=
        mul_le_mul_of_nonneg_left hvbe (Real.rpow_nonneg hm0.le _)
    _ = (2 : ℝ) ^ (2 - s) * ((m : ℝ) ^ (-s) * (m : ℝ) ^ (1 : ℝ)) * absCentralMoment p s := by
        rw [Real.rpow_one]; ring
    _ = (2 : ℝ) ^ (2 - s) * (m : ℝ) ^ (1 - s) * absCentralMoment p s := by
        rw [← Real.rpow_add hm0]; ring_nf

/-- Von Bahr–Esseen moment bound for centered i.i.d. block averages: for $r \in (0, 1)$, any
$\mathrm{p} \in \mathcal{P}_{1+r}$, and $m \ge 1$,
$\mathbb{E}[|B_m|^{1+r}] \le 2 m^{-r} v_r$. -/
theorem centeredMeanLaw_abs_rpow_le {p : Measure ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : MemFiniteMomentClass (1 + r) p) {m : ℕ} (hm : 1 ≤ m) :
    (∫ z : ℝ, |z| ^ (1 + r) ∂centeredMeanLaw p m) ≤
      2 * (m : ℝ) ^ (-r) * absCentralMoment p (1 + r) := by
  have hgen := (centeredMeanLaw_abs_rpow_le_general (by linarith) (by linarith) hp hm).2
  have h2 : (2 : ℝ) ^ (2 - (1 + r)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
  rw [show 1 - (1 + r) = -r by ring] at hgen
  nlinarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) (-r))
    (absCentralMoment_nonneg p (1 + r))]

private lemma max_centeredMeanQuantile_le_of_moment_bound {p : Measure ℝ} [IsProbabilityMeasure p]
    {m : ℕ} {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hint : Integrable (fun z : ℝ ↦ |z| ^ s) (centeredMeanLaw p m))
    (hmom : (∫ z : ℝ, |z| ^ s ∂centeredMeanLaw p m) ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    max (centeredMeanQuantile p m (1 / 2 + ε)) (-centeredMeanQuantile p m (1 / 2 - ε)) ≤
      (M / (1 / 2 - ε)) ^ (1 / s) := by
  let ν := centeredMeanLaw p m
  let Bval : ℝ := (M / (1 / 2 - ε)) ^ (1 / s)
  have hhalf : 0 < 1 / 2 - ε := by linarith
  have hBnn : 0 ≤ Bval := Real.rpow_nonneg (div_nonneg hM hhalf.le) _
  refine le_of_forall_pos_lt_add fun δ' hδ' ↦ max_lt ?_ ?_
  · let t : ℝ := Bval + δ' / 2
    have hBt : Bval < t := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_of_le_of_lt hBnn hBt
    have hM_lt : M < (1 / 2 - ε) * t ^ s := by
      rcases eq_or_lt_of_le hM with rfl | hMpos
      · positivity
      · have hBpow : Bval ^ s = M / (1 / 2 - ε) := by
          dsimp [Bval]; rw [← Real.rpow_mul (div_nonneg hMpos.le hhalf.le),
            one_div_mul_cancel hs.ne', Real.rpow_one]
        have hlt := Real.rpow_lt_rpow hBnn hBt hs
        rw [hBpow, div_lt_iff₀ hhalf] at hlt; linarith
    have hmarkov : t ^ s * ν.real (Ioi t) ≤ M :=
      calc t ^ s * ν.real (Ioi t) = ∫ _ in Ioi t, t ^ s ∂ν := by simp [mul_comm]
        _ ≤ ∫ z in Ioi t, |z| ^ s ∂ν :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                hint.integrableOn measurableSet_Ioi fun z hz ↦
                  Real.rpow_le_rpow ht_pos.le ((le_of_lt hz).trans (le_abs_self z)) hs.le
        _ ≤ ∫ z : ℝ, |z| ^ s ∂ν :=
              setIntegral_le_integral hint (Eventually.of_forall fun z ↦ by positivity)
        _ ≤ M := hmom
    have hIoi : ν.real (Ioi t) ≤ 1 / 2 - ε := (lt_of_mul_lt_mul_left
      (by linarith : t ^ s * ν.real (Ioi t) < t ^ s * (1 / 2 - ε)) (by positivity)).le
    have hqt : centeredMeanQuantile p m (1 / 2 + ε) ≤ t := by
      rw [centeredMeanQuantile_def, Measure.quantile_le_iff ν (by linarith) (by linarith)]
      linarith [Measure.measureReal_Ioi_eq_one_sub_cdf ν t]
    dsimp [t] at hqt; linarith
  · let t : ℝ := Bval + δ' / 2
    have hBt : Bval < t := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_of_le_of_lt hBnn hBt
    have hM_lt : M < (1 / 2 - ε) * t ^ s := by
      rcases eq_or_lt_of_le hM with rfl | hMpos
      · positivity
      · have hBpow : Bval ^ s = M / (1 / 2 - ε) := by
          dsimp [Bval]; rw [← Real.rpow_mul (div_nonneg hMpos.le hhalf.le),
            one_div_mul_cancel hs.ne', Real.rpow_one]
        have hlt := Real.rpow_lt_rpow hBnn hBt hs
        rw [hBpow, div_lt_iff₀ hhalf] at hlt; linarith
    have hmarkov : t ^ s * cdf ν (-t) ≤ M := by
      rw [cdf_eq_real]
      calc t ^ s * ν.real (Iic (-t)) = ∫ _ in Iic (-t), t ^ s ∂ν := by simp [mul_comm]
        _ ≤ ∫ z in Iic (-t), |z| ^ s ∂ν :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                hint.integrableOn measurableSet_Iic fun z hz ↦ by
                  simp only [mem_Iic] at hz
                  exact Real.rpow_le_rpow ht_pos.le
                    (by rw [abs_of_neg (by linarith : z < 0)]; linarith) hs.le
        _ ≤ ∫ z : ℝ, |z| ^ s ∂ν :=
              setIntegral_le_integral hint (Eventually.of_forall fun z ↦ by positivity)
        _ ≤ M := hmom
    have hcdf_lt : cdf ν (-t) < 1 / 2 - ε := lt_of_mul_lt_mul_left
      (by linarith : t ^ s * cdf ν (-t) < t ^ s * (1 / 2 - ε)) (by positivity)
    have hlt_q : -t < centeredMeanQuantile p m (1 / 2 - ε) := by
      rw [centeredMeanQuantile_def]
      exact (Measure.lt_quantile_iff ν (by linarith) (by linarith)).mpr hcdf_lt
    dsimp [t] at hlt_q; linarith

/-! ### Heavy-Tail Block Parameters and Unified Algebra -/

/-- Number of blocks $k = \max\{\lceil \log(2 / \delta) / (1 / 2 - 1 / \gamma)^2 \rceil,
\lceil \gamma \alpha n \rceil\}$ for heavy-tailed Median-of-Means estimation. -/
noncomputable def heavyTailBlockCount (n : ℕ) (α δ γ : ℝ) : ℕ :=
  max ⌈Real.log (2 / δ) / (1 / 2 - 1 / γ) ^ 2⌉₊ ⌈γ * α * (n : ℝ)⌉₊

lemma heavyTailBlockCount_def (n : ℕ) (α δ γ : ℝ) :
    heavyTailBlockCount n α δ γ =
      max ⌈Real.log (2 / δ) / (1 / 2 - 1 / γ) ^ 2⌉₊ ⌈γ * α * (n : ℝ)⌉₊ := by
  rfl

/-- Whenever $\delta \in (0, 2)$ and $\gamma > 2$, `heavyTailBlockCount n α δ γ` is positive. -/
lemma heavyTailBlockCount_pos (n : ℕ) (α : ℝ) {δ γ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hγ : 2 < γ) : 0 < heavyTailBlockCount n α δ γ := by
  rw [heavyTailBlockCount_def]
  exact lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos (Real.log_pos ((one_lt_div hδ0).mpr hδ2))
    (sq_pos_of_pos (half_sub_inv_pos hγ)))) (le_max_left _ _)

private lemma inv_nat_div_le_two_mul_div {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    1 / ((n / k : ℕ) : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := by
  have hm1 : 1 ≤ n / k := Nat.div_pos hkn hk1
  have hm0 : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk1.trans hkn)
  have hdiv_mod := Nat.div_add_mod n k
  have hmod_lt : n % k < k := Nat.mod_lt n (by omega)
  have hkm : k ≤ k * (n / k) := by simpa using Nat.mul_le_mul_left k hm1
  have hn_lt : n < 2 * (k * (n / k)) := by omega
  have hn_le : (n : ℝ) < 2 * ((k : ℝ) * ((n / k : ℕ) : ℝ)) := by exact_mod_cast hn_lt
  rw [div_le_div_iff₀ hm0 hn0]; linarith

private lemma heavyTailBlockCount_properties {n k : ℕ} (hn : 1 ≤ n)
    {α δ γ : ℝ} (hγ2 : 2 < γ) (hγ5 : γ ≤ 5 / 2) (hα0 : 0 ≤ α) (hα4 : α ≤ 2 / 5)
    (hδ : 2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * (n : ℝ)) < δ) (hδ1 : δ ≤ 1)
    (hk : k = heavyTailBlockCount n α δ γ) :
    1 ≤ k ∧ k ≤ n ∧ 2 * α * (n : ℝ) < (k : ℝ) ∧
      2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ ∧
      0 < 1 / 2 - (Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k) ∧
      1 / (1 / 2 - (Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k)) ≤
        (2 + Real.sqrt 2) / (1 / 2 - 1 / γ) ∧
      1 / ((n / k : ℕ) : ℝ) ≤
        4 * max (Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ))) (γ * α) := by
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hγ0 : 0 < γ := by linarith
  have hu_pos : 0 < 1 / 2 - 1 / γ := half_sub_inv_pos hγ2
  have hc_pos : 0 < (1 / 2 - 1 / γ) ^ 2 := sq_pos_of_pos hu_pos
  have hk1 : 1 ≤ k := hk ▸ heavyTailBlockCount_pos n α hδ0 (by linarith) hγ2
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog_lt_cn : Real.log (2 / δ) < (1 / 2 - 1 / γ) ^ 2 * (n : ℝ) :=
    (two_mul_exp_neg_lt_iff hδ0).mp (by simpa [neg_mul] using hδ)
  have hkn : k ≤ n := by
    rw [hk, heavyTailBlockCount_def]
    have hγα : γ * α ≤ 1 := by nlinarith
    exact max_le (Nat.ceil_le.mpr (((div_lt_iff₀ hc_pos).mpr (by linarith)).le))
      (Nat.ceil_le.mpr (by nlinarith))
  have hk_ge_log : Real.log (2 / δ) / (1 / 2 - 1 / γ) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by rw [hk, heavyTailBlockCount_def]; exact_mod_cast le_max_left _ _)
  have hk_ge_γα : γ * α * (n : ℝ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by rw [hk, heavyTailBlockCount_def]; exact_mod_cast le_max_right _ _)
  have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · simp [hk0]
    · linarith [mul_lt_mul_of_pos_right hγ2 (mul_pos hα_pos hn0)]
  have hlog_ge_half : 1 / 2 ≤ Real.log (2 / δ) := by
    have hexp_lt : Real.exp (1 / 2) < 2 := by
      have h1 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
    have hexp_le : Real.exp (1 / 2) ≤ 2 / δ :=
      hexp_lt.le.trans ((le_div_iff₀ hδ0).mpr (by linarith))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  let η : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * k))
  let ε : ℝ := η + α * (n : ℝ) / k
  have hη_le : η ≤ (1 / 2 - 1 / γ) / Real.sqrt 2 := by
    rw [← Real.sqrt_sq (div_nonneg hu_pos.le (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_le_iff₀ hc_pos).mp hk_ge_log]
  have hαk_le : α * (n : ℝ) / k ≤ 1 / γ := (div_le_div_iff₀ hk0 hγ0).mpr (by linarith)
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h1_sub_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    linarith [(div_lt_one (by positivity)).mpr hsqrt2_gt]
  have hgap_ge : (1 / 2 - 1 / γ) * (1 - 1 / Real.sqrt 2) ≤ 1 / 2 - ε := by
    have : (1 / 2 - 1 / γ) / Real.sqrt 2 = (1 / 2 - 1 / γ) * (1 / Real.sqrt 2) :=
      div_eq_mul_one_div _ _
    dsimp [ε]; linarith
  have hgap_pos : 0 < 1 / 2 - ε := lt_of_lt_of_le (mul_pos hu_pos h1_sub_pos) hgap_ge
  have hδ_mom : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ := by
    rw [show -2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2 =
      -(2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) by ring, two_mul_exp_neg_lt_iff hδ0]
    have hη_lt : η < 1 / 2 - α * (n : ℝ) / k := by linarith [div_lt_self hu_pos hsqrt2_gt]
    have hsq_η : η ^ 2 = Real.log (2 / δ) / (2 * k) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    have hsq_lt : Real.log (2 / δ) / (2 * k) < (1 / 2 - α * (n : ℝ) / k) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (Real.log (2 / δ) / (2 * k))]
    rw [div_lt_iff₀ (by positivity)] at hsq_lt; linarith
  have hinv_gap : 1 / (1 / 2 - ε) ≤ (2 + Real.sqrt 2) / (1 / 2 - 1 / γ) := by
    refine (one_div_le_one_div_of_le (mul_pos hu_pos h1_sub_pos) hgap_ge).trans_eq ?_
    have h2ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    field_simp [hu_pos.ne', h1_sub_pos.ne', h2ne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm_inv : 1 / ((n / k : ℕ) : ℝ) ≤
      4 * max (Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ))) (γ * α) := by
    let x₁ : ℝ := Real.log (2 / δ) / (1 / 2 - 1 / γ) ^ 2
    let x₂ : ℝ := γ * α * (n : ℝ)
    have hc_le : (1 / 2 - 1 / γ) ^ 2 ≤ 1 / 100 := by
      have : 2 / 5 ≤ 1 / γ := (div_le_div_iff₀ (by norm_num) hγ0).mpr (by linarith)
      nlinarith
    have hx₁_ge : 1 ≤ x₁ := (one_le_div hc_pos).mpr (by linarith)
    have hk_le : (k : ℝ) ≤ 2 * max x₁ x₂ := by
      rw [hk, heavyTailBlockCount_def, Nat.cast_max]
      refine max_le ?_ ?_
      · linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x₁), le_max_left x₁ x₂]
      by_cases hx₂ : x₂ ≤ 1
      · have hc2 : (⌈x₂⌉₊ : ℝ) ≤ 1 := by exact_mod_cast Nat.ceil_le.mpr (by simpa using hx₂)
        linarith [le_max_left x₁ x₂]
      · push Not at hx₂
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x₂), le_max_right x₁ x₂]
    have hstep2 : 2 * (k : ℝ) / (n : ℝ) ≤ 4 * (max x₁ x₂ / (n : ℝ)) :=
      calc 2 * (k : ℝ) / (n : ℝ) ≤ (4 * max x₁ x₂) / (n : ℝ) :=
            (div_le_div_iff_of_pos_right hn0).mpr (by linarith)
        _ = 4 * (max x₁ x₂ / (n : ℝ)) := by ring
    have hmax_div : max x₁ x₂ / (n : ℝ) =
        max (Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ))) (γ * α) := by
      rw [← max_div_div_right hn0.le]; congr 1
      · dsimp [x₁]; rw [div_div]
      · dsimp [x₂]; field_simp [hn0.ne']
    linarith [inv_nat_div_le_two_mul_div hk1 hkn]
  exact ⟨hk1, hkn, h2αn, hδ_mom, hgap_pos, hinv_gap, hm_inv⟩

private lemma heavyTail_rpow_bound {r γ δ α c₀ V ε : ℝ} {n m : ℕ}
    (hr0 : 0 < r) (hγ2 : 2 < γ) (hα0 : 0 ≤ α) (hn0 : 0 < (n : ℝ)) (hm0 : 0 < (m : ℝ))
    (hlog : 0 < Real.log (2 / δ)) (hc₀ : 0 ≤ c₀) (hV : 0 ≤ V) (hhalf : 0 < 1 / 2 - ε)
    (hgap : 1 / (1 / 2 - ε) ≤ (2 + Real.sqrt 2) / (1 / 2 - 1 / γ))
    (hm_inv : 1 / (m : ℝ) ≤ 4 * max (Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ))) (γ * α)) :
    (c₀ * (m : ℝ) ^ (-r) * V / (1 / 2 - ε)) ^ (1 / (1 + r)) ≤
      (c₀ * (2 + Real.sqrt 2)) ^ (1 / (1 + r)) * (4 : ℝ) ^ (r / (1 + r)) *
        (1 / (1 / 2 - 1 / γ) ^ ((2 * r + 1) / (1 + r)) +
          γ ^ (r / (1 + r)) / (1 / 2 - 1 / γ) ^ (1 / (1 + r))) *
        V ^ (1 / (1 + r)) *
        ((Real.log (2 / δ) / n) ^ (r / (1 + r)) + α ^ (r / (1 + r))) := by
  let q₁ : ℝ := 1 / (1 + r)
  let q₂ : ℝ := r / (1 + r)
  have hq₁ : 0 < q₁ := by positivity
  have hq₂ : 0 < q₂ := by positivity
  have hu_pos : 0 < 1 / 2 - 1 / γ := half_sub_inv_pos hγ2
  have hγ0 : 0 < γ := by linarith
  have hm_p : ((m : ℝ) ^ (-r)) ^ q₁ = (1 / (m : ℝ)) ^ q₂ := by
    rw [one_div, Real.inv_rpow hm0.le, ← Real.rpow_neg hm0.le, ← Real.rpow_mul hm0.le]
    congr 1; dsimp [q₁, q₂]; ring
  have hsplit : (c₀ * (m : ℝ) ^ (-r) * V / (1 / 2 - ε)) ^ q₁ =
      V ^ q₁ * ((c₀ * (1 / (1 / 2 - ε))) ^ q₁ * (1 / (m : ℝ)) ^ q₂) := by
    rw [show c₀ * (m : ℝ) ^ (-r) * V / (1 / 2 - ε) =
        V * ((c₀ * (1 / (1 / 2 - ε))) * (m : ℝ) ^ (-r)) by ring,
      Real.mul_rpow hV (by positivity), Real.mul_rpow (by positivity) (by positivity), hm_p]
  have hgap_pow : (c₀ * (1 / (1 / 2 - ε))) ^ q₁ ≤
      (c₀ * (2 + Real.sqrt 2)) ^ q₁ / (1 / 2 - 1 / γ) ^ q₁ := by
    have h1 : c₀ * (1 / (1 / 2 - ε)) ≤ c₀ * (2 + Real.sqrt 2) / (1 / 2 - 1 / γ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hgap hc₀
    exact (Real.rpow_le_rpow (by positivity) h1 hq₁.le).trans_eq
      (Real.div_rpow (by positivity) hu_pos.le q₁)
  have hm_pow : (1 / (m : ℝ)) ^ q₂ ≤
      (4 : ℝ) ^ q₂ *
        ((Real.log (2 / δ) / n) ^ q₂ / (1 / 2 - 1 / γ) ^ (2 * q₂) + γ ^ q₂ * α ^ q₂) := by
    have h1 := (Real.rpow_le_rpow (by positivity) hm_inv hq₂.le).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hmax_p :
        (max (Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ))) (γ * α)) ^ q₂ ≤
          (Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ))) ^ q₂ + (γ * α) ^ q₂ := by
      rcases le_total (Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ))) (γ * α) with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    refine hmax_p.trans_eq ?_
    have hrew : Real.log (2 / δ) / ((1 / 2 - 1 / γ) ^ 2 * (n : ℝ)) =
        (Real.log (2 / δ) / (n : ℝ)) / (1 / 2 - 1 / γ) ^ 2 := by rw [mul_comm, ← div_div]
    have hsq_p : ((1 / 2 - 1 / γ) ^ 2) ^ q₂ = (1 / 2 - 1 / γ) ^ (2 * q₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; push_cast; rfl
    rw [hrew, Real.div_rpow (by positivity) (sq_nonneg _) q₂, hsq_p, Real.mul_rpow hγ0.le hα0]
  have hprod := mul_le_mul hgap_pow hm_pow (by positivity) (by positivity)
  have hcomb : (1 / 2 - 1 / γ) ^ q₁ * (1 / 2 - 1 / γ) ^ (2 * q₂) =
      (1 / 2 - 1 / γ) ^ ((2 * r + 1) / (1 + r)) := by
    rw [← Real.rpow_add hu_pos]; congr 1; dsimp [q₁, q₂]; ring
  let A := 1 / (1 / 2 - 1 / γ) ^ ((2 * r + 1) / (1 + r))
  let B := γ ^ q₂ / (1 / 2 - 1 / γ) ^ q₁
  let U := (Real.log (2 / δ) / n) ^ q₂
  let W := α ^ q₂
  have hexpand : ((c₀ * (2 + Real.sqrt 2)) ^ q₁ / (1 / 2 - 1 / γ) ^ q₁) *
      ((4 : ℝ) ^ q₂ * (U / (1 / 2 - 1 / γ) ^ (2 * q₂) + γ ^ q₂ * W)) =
      (c₀ * (2 + Real.sqrt 2)) ^ q₁ * (4 : ℝ) ^ q₂ * (A * U + B * W) := by
    dsimp [A, B]; rw [← hcomb]
    field_simp [(Real.rpow_pos_of_pos hu_pos q₁).ne', (Real.rpow_pos_of_pos hu_pos (2 * q₂)).ne']
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hU : 0 ≤ U := by positivity
  have hW : 0 ≤ W := by positivity
  have hfinal : (c₀ * (1 / (1 / 2 - ε))) ^ q₁ * (1 / (m : ℝ)) ^ q₂ ≤
      (c₀ * (2 + Real.sqrt 2)) ^ q₁ * (4 : ℝ) ^ q₂ * (A + B) * (U + W) := by
    refine hprod.trans ?_
    rw [hexpand, mul_assoc ((c₀ * (2 + Real.sqrt 2)) ^ q₁ * (4 : ℝ) ^ q₂)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [show 1 / (1 + r) = q₁ from rfl, show r / (1 + r) = q₂ from rfl, hsplit]
  calc V ^ q₁ * ((c₀ * (1 / (1 / 2 - ε))) ^ q₁ * (1 / (m : ℝ)) ^ q₂)
      ≤ V ^ q₁ * ((c₀ * (2 + Real.sqrt 2)) ^ q₁ * (4 : ℝ) ^ q₂ * (A + B) * (U + W)) :=
        mul_le_mul_of_nonneg_left hfinal (Real.rpow_nonneg hV q₁)
    _ = (c₀ * (2 + Real.sqrt 2)) ^ q₁ * (4 : ℝ) ^ q₂ * (A + B) * V ^ q₁ * (U + W) := by ring

private lemma isTheta_inv_rpow_add {K₀ a b M : ℝ} {φ : ℝ → ℝ}
    (hK₀ : 0 < K₀) (hab : b ≤ a) (hM : 0 ≤ M)
    (hφ : ∀ γ ∈ Ioc (2 : ℝ) (5 / 2), 0 ≤ φ γ ∧ φ γ ≤ M) :
    (fun γ : ℝ ↦ K₀ * (1 / (1 / 2 - 1 / γ) ^ a + φ γ / (1 / 2 - 1 / γ) ^ b)) =Θ[𝓟 (Ioc 2 (5 / 2))]
      fun γ : ℝ ↦ (1 / 2 - 1 / γ) ^ (-a) := by
  refine IsBigO.antisymm ?_ ?_
  · refine IsBigO.of_bound (K₀ * (1 + M)) ?_
    rw [eventually_principal]; intro γ hγ
    have hγ0 : 0 < γ := lt_trans zero_lt_two hγ.1
    have hu : 0 < 1 / 2 - 1 / γ := half_sub_inv_pos hγ.1
    have hu1 : 1 / 2 - 1 / γ ≤ 1 := by
      have : 0 ≤ 1 / γ := by positivity
      linarith
    obtain ⟨hφ0, hφM⟩ := hφ γ hγ
    have hmain : 1 / (1 / 2 - 1 / γ) ^ a = (1 / 2 - 1 / γ) ^ (-a) := by
      rw [Real.rpow_neg hu.le, inv_eq_one_div]
    have hsub : 1 / (1 / 2 - 1 / γ) ^ b ≤ (1 / 2 - 1 / γ) ^ (-a) := by
      rw [← hmain]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu a)
        (Real.rpow_le_rpow_of_exponent_ge hu hu1 hab)
    have hg_pos : 0 < (1 / 2 - 1 / γ) ^ (-a) := Real.rpow_pos_of_pos hu _
    have hf_nn : 0 ≤ K₀ * (1 / (1 / 2 - 1 / γ) ^ a + φ γ / (1 / 2 - 1 / γ) ^ b) := by positivity
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg hg_pos.le, hmain, div_eq_mul_one_div (φ γ)]
    nlinarith [mul_le_mul hφM hsub (by positivity) hM]
  · refine IsBigO.of_bound (1 / K₀) ?_
    rw [eventually_principal]; intro γ hγ
    have hu : 0 < 1 / 2 - 1 / γ := half_sub_inv_pos hγ.1
    obtain ⟨hφ0, _⟩ := hφ γ hγ
    have hmain : (1 / 2 - 1 / γ) ^ (-a) = 1 / (1 / 2 - 1 / γ) ^ a := by
      rw [Real.rpow_neg hu.le, inv_eq_one_div]
    have hg_pos : 0 < (1 / 2 - 1 / γ) ^ (-a) := Real.rpow_pos_of_pos hu _
    have hf_nn : 0 ≤ K₀ * (1 / (1 / 2 - 1 / γ) ^ a + φ γ / (1 / 2 - 1 / γ) ^ b) := by positivity
    have hextra : 0 ≤ φ γ / (1 / 2 - 1 / γ) ^ b := by positivity
    rw [Real.norm_of_nonneg hg_pos.le, Real.norm_of_nonneg hf_nn, ← mul_assoc,
      one_div_mul_cancel hK₀.ne', one_mul, hmain]
    linarith

/-! ### Finite-Variance and Infinite-Variance Upper Bounds (Theorems 3.2 & 3.3) -/

/-- Explicit leading constant $C(\gamma) = 2 \sqrt{2 + \sqrt{2}} \bigl((1 / 2 - 1 / \gamma)^{-3/2}
+ \sqrt{\gamma} (1 / 2 - 1 / \gamma)^{-1/2}\bigr)$ in Theorem 3.2. -/
noncomputable def finiteVarMomConst (γ : ℝ) : ℝ :=
  2 * Real.sqrt (2 + Real.sqrt 2) *
    (1 / (1 / 2 - 1 / γ) ^ (3 / 2 : ℝ) + Real.sqrt γ / (1 / 2 - 1 / γ) ^ (1 / 2 : ℝ))

lemma finiteVarMomConst_def (γ : ℝ) :
    finiteVarMomConst γ =
      2 * Real.sqrt (2 + Real.sqrt 2) *
        (1 / (1 / 2 - 1 / γ) ^ (3 / 2 : ℝ) + Real.sqrt γ / (1 / 2 - 1 / γ) ^ (1 / 2 : ℝ)) := by
  rfl

/-- For every $\gamma > 2$, `finiteVarMomConst γ` is strictly positive. -/
lemma finiteVarMomConst_pos {γ : ℝ} (hγ : 2 < γ) : 0 < finiteVarMomConst γ := by
  rw [finiteVarMomConst_def]; have := half_sub_inv_pos hγ; positivity

/-- Over $\gamma \in (2, 5 / 2]$, `finiteVarMomConst γ` scales as
$\Theta((1 / 2 - 1 / \gamma)^{-3/2})$. -/
theorem isTheta_finiteVarMomConst :
    finiteVarMomConst =Θ[𝓟 (Ioc (2 : ℝ) (5 / 2))]
      fun γ : ℝ ↦ (1 / 2 - 1 / γ) ^ (-(3 / 2 : ℝ)) :=
  isTheta_inv_rpow_add (by positivity) (by norm_num) (Real.sqrt_nonneg (5 / 2))
    fun γ ⟨_, hγ5⟩ ↦ ⟨Real.sqrt_nonneg γ, Real.sqrt_le_sqrt hγ5⟩

/-- Minimax-optimal finite-variance Median-of-Means upper bound over $\mathcal{P}_2$. -/
theorem mom_finite_variance_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    {α δ γ : ℝ} (hγ2 : 2 < γ) (hγ5 : γ ≤ 5 / 2) (hα0 : 0 ≤ α) (hα4 : α ≤ 2 / 5)
    (hδ : 2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * (n : ℝ)) < δ) (hδ1 : δ ≤ 1)
    (hk : k = heavyTailBlockCount n α δ γ)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hp : MemFiniteMomentClass 2 p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      finiteVarMomConst γ * distStdDev p * (Real.sqrt (Real.log (2 / δ) / n) + Real.sqrt α)} := by
  have _ : IsProbabilityMeasure p := hp.isProb
  obtain ⟨hk1, hkn, h2αn, hδ_mom, hhalf_pos, hinv_gap, hm_inv⟩ :=
    heavyTailBlockCount_properties hn hγ2 hγ5 hα0 hα4 hδ hδ1 hk
  have hm1 : 1 ≤ n / k := Nat.div_pos hkn hk1
  have hm0 : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  let ε : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k
  have hε0 : 0 ≤ ε := add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) (by positivity))
  obtain ⟨hint2, hmom2⟩ := centeredMeanLaw_abs_rpow_le_general (by norm_num) le_rfl hp hm1
  have habs2 : absCentralMoment p 2 = distStdDev p ^ 2 := by
    rw [absCentralMoment_def, sq_distStdDev, variance_eq_integral aemeasurable_id]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [id_eq, ← distMean_def]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hM2 : (∫ z : ℝ, |z| ^ (2 : ℝ) ∂centeredMeanLaw p (n / k)) ≤
      1 * ((n / k : ℕ) : ℝ) ^ (-(1 : ℝ)) * distStdDev p ^ 2 := by
    refine hmom2.trans_eq ?_
    rw [habs2, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero,
      show (1 : ℝ) - 2 = -1 by norm_num]
  have hquant := max_centeredMeanQuantile_le_of_moment_bound (m := n / k) (s := 2) (by norm_num)
    (by positivity) hint2 hM2 hε0 (by linarith)
  have halg := heavyTail_rpow_bound (r := 1) (c₀ := 1) (V := distStdDev p ^ 2) zero_lt_one hγ2
    hα0 hn0 hm0 hlog_pos zero_le_one (sq_nonneg _) hhalf_pos hinv_gap hm_inv
  have hquant' :
      max (centeredMeanQuantile p (n / k) (1 / 2 + ε))
          (-centeredMeanQuantile p (n / k) (1 / 2 - ε)) ≤
        (1 * ((n / k : ℕ) : ℝ) ^ (-(1 : ℝ)) * distStdDev p ^ 2 / (1 / 2 - ε)) ^
          (1 / (1 + (1 : ℝ))) := by
    simpa only [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hquant
  refine mom_error_le_of_quantile_bound hkn hα0 h2αn hblocks hp.integrable_id hcont hδ_mom hδ1
    (hquant'.trans ?_)
  dsimp only [ε]
  refine halg.trans_eq ?_
  have hc4 : (1 * (2 + Real.sqrt 2)) ^ (1 / (1 + (1 : ℝ))) * (4 : ℝ) ^ ((1 : ℝ) / (1 + 1)) =
      2 * Real.sqrt (2 + Real.sqrt 2) := by
    rw [one_mul, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, mul_comm]
  rw [hc4, show (2 * (1 : ℝ) + 1) / (1 + 1) = 3 / 2 by norm_num,
    show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow γ,
    ← Real.sqrt_eq_rpow (distStdDev p ^ 2), Real.sqrt_sq (distStdDev_nonneg p),
    ← Real.sqrt_eq_rpow (Real.log (2 / δ) / n), ← Real.sqrt_eq_rpow α, finiteVarMomConst_def]

/-- Explicit leading constant $C(r, \gamma)$ in Theorem 3.3 over $\mathcal{P}_{1+r}$. -/
noncomputable def infiniteVarMomConst (r γ : ℝ) : ℝ :=
  (2 * (2 + Real.sqrt 2)) ^ (1 / (1 + r)) * (4 : ℝ) ^ (r / (1 + r)) *
    (1 / (1 / 2 - 1 / γ) ^ ((2 * r + 1) / (1 + r)) +
      γ ^ (r / (1 + r)) / (1 / 2 - 1 / γ) ^ (1 / (1 + r)))

lemma infiniteVarMomConst_def (r γ : ℝ) :
    infiniteVarMomConst r γ =
      (2 * (2 + Real.sqrt 2)) ^ (1 / (1 + r)) * (4 : ℝ) ^ (r / (1 + r)) *
        (1 / (1 / 2 - 1 / γ) ^ ((2 * r + 1) / (1 + r)) +
          γ ^ (r / (1 + r)) / (1 / 2 - 1 / γ) ^ (1 / (1 + r))) := by
  rfl

/-- For every $r \in \mathbb{R}$ and $\gamma > 2$, `infiniteVarMomConst r γ` is positive. -/
lemma infiniteVarMomConst_pos (r : ℝ) {γ : ℝ} (hγ2 : 2 < γ) :
    0 < infiniteVarMomConst r γ := by
  rw [infiniteVarMomConst_def]
  have := half_sub_inv_pos hγ2
  have : 0 < γ := by linarith
  positivity

/-- Over $\gamma \in (2, 5 / 2]$ for fixed $r \in (0, 1)$, `infiniteVarMomConst r γ` scales as
$\Theta((1 / 2 - 1 / \gamma)^{-(2 r + 1) / (1 + r)})$. -/
theorem isTheta_infiniteVarMomConst {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (fun γ : ℝ ↦ infiniteVarMomConst r γ) =Θ[𝓟 (Ioc (2 : ℝ) (5 / 2))]
      fun γ : ℝ ↦ (1 / 2 - 1 / γ) ^ (-(2 * r + 1) / (1 + r)) := by
  have _ := hr1
  simp_rw [neg_div]
  exact isTheta_inv_rpow_add (by positivity)
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    fun γ ⟨hγ2, hγ5⟩ ↦ ⟨Real.rpow_nonneg (by linarith) _,
      Real.rpow_le_rpow (by linarith) hγ5 (by positivity)⟩

/-- Minimax-optimal infinite-variance Median-of-Means upper bound over $\mathcal{P}_{1+r}$
for $r \in (0, 1)$. -/
theorem mom_infinite_variance_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    {r α δ γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hγ2 : 2 < γ) (hγ5 : γ ≤ 5 / 2)
    (hα0 : 0 ≤ α) (hα4 : α ≤ 2 / 5)
    (hδ : 2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * (n : ℝ)) < δ) (hδ1 : δ ≤ 1)
    (hk : k = heavyTailBlockCount n α δ γ)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hp : MemFiniteMomentClass (1 + r) p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      infiniteVarMomConst r γ * (absCentralMoment p (1 + r)) ^ (1 / (1 + r)) *
        ((Real.log (2 / δ) / n) ^ (r / (1 + r)) + α ^ (r / (1 + r)))} := by
  have _ : IsProbabilityMeasure p := hp.isProb
  obtain ⟨hk1, hkn, h2αn, hδ_mom, hhalf_pos, hinv_gap, hm_inv⟩ :=
    heavyTailBlockCount_properties hn hγ2 hγ5 hα0 hα4 hδ hδ1 hk
  have hm1 : 1 ≤ n / k := Nat.div_pos hkn hk1
  have hm0 : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  let ε : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k
  have hε0 : 0 ≤ ε := add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) (by positivity))
  have hint_r := (centeredMeanLaw_abs_rpow_le_general (by linarith) (by linarith) hp hm1).1
  have hmom_r := centeredMeanLaw_abs_rpow_le hr0 hr1 hp hm1
  have hquant := max_centeredMeanQuantile_le_of_moment_bound (m := n / k) (s := 1 + r) (by linarith)
    (mul_nonneg (by positivity) (absCentralMoment_nonneg p (1 + r))) hint_r hmom_r hε0 (by linarith)
  have halg := heavyTail_rpow_bound (c₀ := 2) (V := absCentralMoment p (1 + r)) hr0 hγ2 hα0 hn0
    hm0 hlog_pos zero_le_two (absCentralMoment_nonneg p (1 + r)) hhalf_pos hinv_gap hm_inv
  refine mom_error_le_of_quantile_bound hkn hα0 h2αn hblocks hp.integrable_id hcont hδ_mom hδ1
    (hquant.trans (halg.trans_eq ?_))
  rw [infiniteVarMomConst_def]

/-! ### Symmetric Linear-Quantile Class, Gaussian Inhabitation, and Theorem 5.1 -/

/-- If $\mathrm{p}$ is symmetric around its mean (`IsMeanSymmetric p`), then for every $m \ge 1$
the centered block-average law `centeredMeanLaw p m` is negation-invariant. -/
theorem centeredMeanLaw_map_neg_eq {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : IsMeanSymmetric p) {m : ℕ} (hm : 1 ≤ m) :
    (centeredMeanLaw p m).map Neg.neg = centeredMeanLaw p m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let μ₀ := distMean p
  let ν := p.map (fun x : ℝ ↦ x - μ₀)
  have hsub_meas : Measurable (fun x : ℝ ↦ x - μ₀) := by fun_prop
  have hν_neg : ν.map Neg.neg = ν := by
    have hsym := hp; rw [isMeanSymmetric_def] at hsym
    dsimp [ν]; rw [Measure.map_map measurable_neg hsub_meas]; exact hsym.symm
  let avg0 : (Fin m → ℝ) → ℝ := fun z ↦ (m : ℝ)⁻¹ * ∑ l : Fin m, z l
  let shiftPi : (Fin m → ℝ) → (Fin m → ℝ) := fun y l ↦ y l - μ₀
  let negPi : (Fin m → ℝ) → (Fin m → ℝ) := fun z l ↦ -z l
  have havg0_meas : Measurable avg0 := by dsimp [avg0]; fun_prop
  have hshift_meas : Measurable shiftPi := by dsimp [shiftPi]; fun_prop
  have hneg_meas : Measurable negPi := by dsimp [negPi]; fun_prop
  have hshift_eq : centeredBlockAvg m μ₀ = avg0 ∘ shiftPi := by
    ext y; rw [centeredBlockAvg_def]; dsimp [avg0, shiftPi]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm0.ne']
  have hpi_shift : (Measure.pi fun _ : Fin m ↦ p).map shiftPi = Measure.pi fun _ : Fin m ↦ ν :=
    Measure.pi_map_pi fun _ ↦ hsub_meas.aemeasurable
  have hpi_neg : (Measure.pi fun _ : Fin m ↦ ν).map negPi = Measure.pi fun _ : Fin m ↦ ν := by
    simpa [negPi, hν_neg] using
      (Measure.pi_map_pi (μ := fun _ : Fin m ↦ ν) (f := fun _ x ↦ -x)
        fun _ ↦ measurable_neg.aemeasurable)
  have hlaw_avg0 : centeredMeanLaw p m = (Measure.pi fun _ : Fin m ↦ ν).map avg0 := by
    rw [centeredMeanLaw_def, hshift_eq, ← Measure.map_map havg0_meas hshift_meas, hpi_shift]
  have hneg_comm : Neg.neg ∘ avg0 = avg0 ∘ negPi := by
    ext z; dsimp [avg0, negPi]; simp [Finset.sum_neg_distrib]
  rw [hlaw_avg0, Measure.map_map measurable_neg havg0_meas, hneg_comm,
    ← Measure.map_map havg0_meas hneg_meas, hpi_neg]

/-- Lower-tail linear quantile bound for $\mathrm{p} \in
\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$: for $m \ge 1$ and
$\varepsilon \in [0, \varepsilon_0)$,
$-Q_m(1 / 2 - \varepsilon) \le c (\sigma_{\mathrm{p}} / \sqrt{m}) \varepsilon$. -/
theorem neg_centeredMeanQuantile_le_of_memLinearQuantileSymmetricClass {ε₀ c : ℝ} {p : Measure ℝ}
    (hp : MemLinearQuantileSymmetricClass ε₀ c p) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < ε₀) :
    -centeredMeanQuantile p m (1 / 2 - ε) ≤ c * (distStdDev p / Real.sqrt m) * ε := by
  have _ : IsProbabilityMeasure p := hp.memFiniteTwo.isProb
  let ν := centeredMeanLaw p m
  have hsym : ν.map (fun x : ℝ ↦ (0 : ℝ) + (-1 : ℝ) * x) = ν := by
    rw [show (fun x : ℝ ↦ (0 : ℝ) + (-1 : ℝ) * x) = Neg.neg by ext x; ring]
    exact centeredMeanLaw_map_neg_eq hp.isSymmetric hm
  have hε_lt_third : ε < 1 / 3 := hε.trans hp.eps_lt_one_third
  have hquant_neg : centeredMeanQuantile p m (1 / 2 - ε) = -ν.upperQuantile (1 / 2 + ε) := by
    rw [centeredMeanQuantile_def]
    change ν.quantile (1 / 2 - ε) = -ν.upperQuantile (1 / 2 + ε)
    conv_lhs => rw [← hsym]
    rw [TauCeti.Probability.quantile_map_affine_neg (by norm_num : (-1 : ℝ) < 0)
      (by linarith) (by linarith)]
    ring_nf
  rw [hquant_neg, neg_neg]
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  let K : ℝ := c * (distStdDev p / Real.sqrt m)
  have hK_nn : 0 ≤ K := mul_nonneg (by linarith [hp.five_lt_const])
    (div_nonneg (distStdDev_nonneg p) (Real.sqrt_nonneg m))
  let δ' : ℝ := min ((ε₀ - ε) / 2) (η / (K + 1))
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (div_pos hη (by positivity))
  let ε' : ℝ := ε + δ'
  have hε'_le : ε' ≤ ε₀ := by dsimp [ε']; linarith [min_le_left ((ε₀ - ε) / 2) (η / (K + 1))]
  have hε'_lt : ε' < 1 / 3 := lt_of_le_of_lt hε'_le hp.eps_lt_one_third
  have hup_le : ν.upperQuantile (1 / 2 + ε) ≤ centeredMeanQuantile p m (1 / 2 + ε') := by
    rw [centeredMeanQuantile_def]
    exact Measure.upperQuantile_le_quantile ν (by linarith) (by dsimp [ε']; linarith) (by linarith)
  have hlin := hp.quantile_linear_bound m hm ε' (by dsimp [ε']; positivity) hε'_le
  have hKδ' : K * δ' < η := by
    have hmul : K * δ' ≤ K * (η / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
    have hlt : K * (η / (K + 1)) < η := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
    linarith
  linarith [hup_le.trans hlin, show K * ε' = K * ε + K * δ' by dsimp [ε']; ring]

private lemma stdNormal_cdf_three_halves_ge : 5 / 6 ≤ cdf (gaussianReal 0 1) (3 / 2) := by
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) < 51 / 20 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hinv_2pi : 20 / 51 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show (20 / 51 : ℝ) = (51 / 20)⁻¹ by norm_num]
    exact inv_anti₀ (Real.sqrt_pos.mpr Real.two_pi_pos) hsqrt_2pi.le
  have hexp_18 : Real.exp (1 / 8) < 8 / 7 := by
    have hpow : (Real.exp (1 / 8)) ^ 8 < (8 / 7 : ℝ) ^ 8 := by
      rw [show (Real.exp (1 / 8)) ^ 8 = Real.exp 1 by rw [← Real.exp_nat_mul]; norm_num]
      linarith [Real.exp_one_lt_d9]
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 7) hge 8]
  have hexp_12 : Real.exp (1 / 2) < 5 / 3 := by
    have hpow : (Real.exp (1 / 2)) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [show (Real.exp (1 / 2)) ^ 2 = Real.exp 1 by rw [← Real.exp_nat_mul]; norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_98 : Real.exp (9 / 8) < 24 / 7 := by
    rw [show Real.exp (9 / 8) = Real.exp 1 * Real.exp (1 / 8) by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 8)]
  have hpdf_lb : ∀ {x c_exp : ℝ}, Real.exp (x ^ 2 / 2) ≤ c_exp →
      (20 / 51) * c_exp⁻¹ ≤ gaussianPDFReal 0 1 x := by
    intro x c_exp hle
    have hdef := congrFun (gaussianPDFReal_def 0 1) x
    simp only [NNReal.coe_one, mul_one, sub_zero] at hdef
    rw [hdef, show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg]
    exact mul_le_mul hinv_2pi (inv_anti₀ (Real.exp_pos _) hle) (inv_nonneg.mpr
      ((Real.exp_pos _).le.trans hle)) (by positivity)
  have hmvt : ∀ {a b L : ℝ}, a < b → (∀ x ∈ Ioo a b, L ≤ gaussianPDFReal 0 1 x) →
      L * (b - a) ≤ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := fun hab hL ↦ by
    have hderiv (x : ℝ) := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1) hab (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv x)
    exact (le_div_iff₀ (sub_pos.mpr hab)).mp (hslope ▸ hL ξ hξ)
  have h1 : (35 / 102 : ℝ) * (1 / 2 - 0) ≤
      cdf (gaussianReal 0 1) (1 / 2) - cdf (gaussianReal 0 1) 0 :=
    hmvt (by norm_num) fun x hx ↦ by
      linarith [hpdf_lb ((Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2] : x ^ 2 / 2 ≤ 1 / 8)).trans
        hexp_18.le)]
  have h2 : (4 / 17 : ℝ) * (1 - 1 / 2) ≤
      cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 2) :=
    hmvt (by norm_num) fun x hx ↦ by
      linarith [hpdf_lb ((Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2] : x ^ 2 / 2 ≤ 1 / 2)).trans
        hexp_12.le)]
  have h3 : (35 / 306 : ℝ) * (3 / 2 - 1) ≤
      cdf (gaussianReal 0 1) (3 / 2) - cdf (gaussianReal 0 1) 1 :=
    hmvt (by norm_num) fun x hx ↦ by
      linarith [hpdf_lb ((Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2] : x ^ 2 / 2 ≤ 9 / 8)).trans
        hexp_98.le)]
  linarith [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

private lemma stdNormalQuantile_one_half_add_le_five_mul {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 3) : (gaussianReal 0 1).quantile (1 / 2 + ε) ≤ 5 * ε := by
  rw [Measure.quantile_le_iff (gaussianReal 0 1) (by linarith) (by linarith)]
  suffices h92 : 1 / 2 + ε ≤ cdf (gaussianReal 0 1) ((9 / 2) * ε) by
    exact h92.trans (monotone_cdf (gaussianReal 0 1) (by linarith))
  let g : ℝ → ℝ := fun z ↦ cdf (gaussianReal 0 1) ((9 / 2) * z) - (1 / 2 + z)
  let g' : ℝ → ℝ := fun z ↦ (9 / 2) * gaussianPDFReal 0 1 ((9 / 2) * z) - 1
  have hg_deriv (z : ℝ) : HasDerivAt g (g' z) z := by
    have hlin : HasDerivAt (fun w : ℝ ↦ (9 / 2) * w) (9 / 2) z := by
      simpa using (hasDerivAt_id z).const_mul (9 / 2)
    have h1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((9 / 2) * z)).comp
      z hlin
    have h2 : HasDerivAt (fun w : ℝ ↦ 1 / 2 + w) 1 z := (hasDerivAt_id z).const_add (1 / 2)
    have hsub : HasDerivAt g (gaussianPDFReal 0 1 ((9 / 2) * z) * (9 / 2) - 1) z := h1.sub h2
    rwa [mul_comm (gaussianPDFReal 0 1 _)] at hsub
  have hg0 : g 0 = 0 := by simp [g, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hg_third : 0 ≤ g (1 / 3) := by
    dsimp [g]; rw [show (9 / 2 : ℝ) * (1 / 3) = 3 / 2 by norm_num]
    linarith [stdNormal_cdf_three_halves_ge]
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · dsimp [g] at hg_third; linarith
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g g' hε_pos
    (fun z _ ↦ (hg_deriv z).continuousAt.continuousWithinAt) (fun z _ ↦ hg_deriv z)
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g g' hε_lt
    (fun z _ ↦ (hg_deriv z).continuousAt.continuousWithinAt) (fun z _ ↦ hg_deriv z)
  have hg'_anti : g' ξ₂ ≤ g' ξ₁ := by
    dsimp [g']
    have hd1 := congrFun (gaussianPDFReal_def 0 1) ((9 / 2) * ξ₁)
    have hd2 := congrFun (gaussianPDFReal_def 0 1) ((9 / 2) * ξ₂)
    simp only [NNReal.coe_one, mul_one, sub_zero] at hd1 hd2
    have hsq : -(((9 / 2) * ξ₂) ^ 2) / 2 ≤ -(((9 / 2) * ξ₁) ^ 2) / 2 := by
      nlinarith [hξ₁.1, hξ₁.2.trans hξ₂.1]
    have hpdf : gaussianPDFReal 0 1 ((9 / 2) * ξ₂) ≤ gaussianPDFReal 0 1 ((9 / 2) * ξ₁) := by
      rw [hd1, hd2]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
    linarith
  rw [hsl₁, hsl₂, hg0, sub_zero, sub_zero, div_le_div_iff₀ (sub_pos.mpr hε_lt) hε_pos] at hg'_anti
  have : 0 ≤ g ε := by nlinarith
  dsimp [g] at this; linarith

private lemma centeredMeanLaw_gaussianReal (μ : ℝ) (v : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) :
    centeredMeanLaw (gaussianReal μ v) m = gaussianReal 0 (v / (m : ℝ≥0)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨_, hmean, _⟩ := memFiniteMomentClass_two_gaussianReal μ v
  let μ_pi : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal μ v
  let Z : Fin m → (Fin m → ℝ) → ℝ := fun l y ↦ y l - μ
  have hZ_meas (l : Fin m) : Measurable (Z l) := by dsimp [Z]; fun_prop
  have hindZ : iIndepFun Z μ_pi :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ gaussianReal μ v) fun _ ↦ aemeasurable_id).comp
      (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hlawZ (l : Fin m) : HasLaw (Z l) (gaussianReal 0 v) μ_pi := by
    have hsub : HasLaw (fun x : ℝ ↦ x - μ) (gaussianReal 0 v) (gaussianReal μ v) :=
      ⟨(measurable_id.sub_const μ).aemeasurable,
        by simpa using gaussianReal_map_sub_const (μ := μ) (v := v) μ⟩
    exact hsub.fun_comp (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal μ v) l).hasLaw
  have hsum_law (F : Finset (Fin m)) :
      HasLaw (fun y : Fin m → ℝ ↦ ∑ l ∈ F, Z l y) (gaussianReal 0 ((F.card : ℝ≥0) * v)) μ_pi := by
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Eventually.of_forall fun _ ↦ rfl)
    | insert l₀ F' hl₀ ih =>
      have hind_pair : IndepFun (Z l₀) (fun y : Fin m → ℝ ↦ ∑ l ∈ F', Z l y) μ_pi :=
        (hindZ.indepFun_finsetSum_of_notMem hZ_meas hl₀).symm.congr EventuallyEq.rfl
          (Eventually.of_forall fun y ↦ Finset.sum_apply y F' Z)
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_pair (hlawZ l₀) ih
      have hlaw_add : HasLaw (Z l₀ + fun y : Fin m → ℝ ↦ ∑ l ∈ F', Z l y)
          (gaussianReal 0 (((insert l₀ F').card : ℝ≥0) * v)) μ_pi :=
        ⟨((hZ_meas l₀).add (Finset.measurable_sum F' fun l _ ↦ hZ_meas l)).aemeasurable, by
          simpa [Finset.card_insert_of_notMem hl₀, add_mul, add_comm v] using hadd⟩
      exact ProbabilityTheory.HasLaw.congr hlaw_add
        (Eventually.of_forall fun y ↦ Finset.sum_insert hl₀)
  have huniv_law := hsum_law Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at huniv_law
  have hscale : HasLaw (fun x : ℝ ↦ (m : ℝ)⁻¹ * x)
      (gaussianReal 0 (v / (m : ℝ≥0))) (gaussianReal 0 ((m : ℝ≥0) * v)) := by
    refine ⟨(measurable_id.const_mul _).aemeasurable, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_natCast]
    field_simp [hm0.ne']
  have hfun : centeredBlockAvg m μ = fun y : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ l : Fin m, Z l y := by
    ext y; rw [centeredBlockAvg_def]; dsimp [Z]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm0.ne']
  rw [centeredMeanLaw_def, hmean, hfun]
  exact (hscale.fun_comp huniv_law).map_eq

/-- Every Gaussian distribution $\mathcal{N}(\mu, v)$ belongs to
$\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$ for any $\varepsilon_0 \in (0, 1 / 3)$ and
$c > 5$. -/
theorem memLinearQuantileSymmetricClass_gaussianReal (μ : ℝ) (v : ℝ≥0) {ε₀ c : ℝ}
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 3) (hc : 5 < c) :
    MemLinearQuantileSymmetricClass ε₀ c (gaussianReal μ v) := by
  obtain ⟨hmem2, hmean, hstd⟩ := memFiniteMomentClass_two_gaussianReal μ v
  refine ⟨hε₀0, hε₀1, hc, hmem2, ?_, ?_⟩
  · rw [isMeanSymmetric_def, hmean, show (fun x : ℝ ↦ -(x - μ)) = fun x ↦ μ - x by ext x; ring,
      gaussianReal_map_sub_const, gaussianReal_map_const_sub, sub_self]
  · intro m hm ε hε0 hεle
    have hε_lt : ε < 1 / 3 := lt_of_le_of_lt hεle hε₀1
    rw [centeredMeanQuantile_def, centeredMeanLaw_gaussianReal μ v hm,
      TauCeti.Probability.quantile_gaussianReal_eq_add_mul 0 (v / (m : ℝ≥0))
        ⟨by linarith, by linarith⟩,
      zero_add, NNReal.coe_div, NNReal.coe_natCast, Real.sqrt_div v.coe_nonneg, ← hstd]
    have hq := (stdNormalQuantile_one_half_add_le_five_mul hε0 hε_lt.le).trans
      (mul_le_mul_of_nonneg_right hc.le hε0)
    calc (distStdDev (gaussianReal μ v) / Real.sqrt m) * (gaussianReal 0 1).quantile (1 / 2 + ε)
        ≤ (distStdDev (gaussianReal μ v) / Real.sqrt m) * (c * ε) :=
          mul_le_mul_of_nonneg_left hq (div_nonneg (distStdDev_nonneg _) (Real.sqrt_nonneg m))
      _ = c * (distStdDev (gaussianReal μ v) / Real.sqrt m) * ε := by ring

/-- Explicit leading constant $C(c, \beta) = c \sqrt{2 / \beta}$ in Theorem 5.1. -/
noncomputable def symMomConst (c β : ℝ) : ℝ := c * Real.sqrt (2 / β)

lemma symMomConst_def (c β : ℝ) : symMomConst c β = c * Real.sqrt (2 / β) := by rfl

/-- For every $c > 0$ and $\beta > 0$, `symMomConst c β` is strictly positive. -/
lemma symMomConst_pos {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) : 0 < symMomConst c β := by
  rw [symMomConst_def]; positivity

/-- Whenever $n \ge 1$ and $\beta > 0$, the block count $\lceil \beta n \rceil$ is positive. -/
lemma ceil_mul_pos {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) : 0 < ⌈β * (n : ℝ)⌉₊ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact Nat.ceil_pos.mpr (by positivity)

/-- Minimax-optimal Median-of-Means upper bound over the symmetric linear-quantile class
$\mathcal{P}_{\mathrm{sym}}^{\varepsilon_0, c}$. -/
theorem mom_symmetric_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    {ε₀ c β α δ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α) (hα : α < β * ε₀ / 2)
    (hδ : 2 * Real.exp (-β * ε₀ ^ 2 * (n : ℝ) / 4) < δ) (hδ1 : δ ≤ 1)
    (hk : k = ⌈β * (n : ℝ)⌉₊)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hp : MemLinearQuantileSymmetricClass ε₀ c p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      symMomConst c β * distStdDev p * (Real.sqrt (Real.log (2 / δ) / n) + α)} := by
  have _ : IsProbabilityMeasure p := hp.memFiniteTwo.isProb
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε₀0 : 0 < ε₀ := hp.eps_pos
  have hε₀1 : ε₀ < 1 / 3 := hp.eps_lt_one_third
  have hc_pos : 0 < c := by linarith [hp.five_lt_const]
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  have hk1 : 1 ≤ k := NeZero.one_le
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkn : k ≤ n := hk ▸ Nat.ceil_le.mpr (by nlinarith)
  have hm1 : 1 ≤ n / k := Nat.div_pos hkn hk1
  have hk_ge_βn : β * (n : ℝ) ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by
    have h1 : 2 * α * (n : ℝ) < β * ε₀ * (n : ℝ) := by
      simpa [mul_assoc] using mul_lt_mul_of_pos_right (by linarith : 2 * α < β * ε₀) hn0
    linarith [mul_lt_mul_of_pos_right (by nlinarith : β * ε₀ < β) hn0]
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hlog_lt : Real.log (2 / δ) < β * ε₀ ^ 2 * (n : ℝ) / 4 :=
    (two_mul_exp_neg_lt_iff hδ0).mp (by simpa [neg_div, neg_mul] using hδ)
  let η : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * k))
  let ε : ℝ := η + α * (n : ℝ) / k
  have hη_lt : η < ε₀ / 2 := by
    have hdiv_lt : Real.log (2 / δ) / (2 * k) < (ε₀ / 2) ^ 2 := by
      have h1 : Real.log (2 / δ) / (2 * k) ≤ Real.log (2 / δ) / (2 * β * (n : ℝ)) :=
        div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by linarith)
      have h2 : Real.log (2 / δ) / (2 * β * (n : ℝ)) < ε₀ ^ 2 / 8 :=
        (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      nlinarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε₀ / 2)]
    exact Real.sqrt_lt_sqrt (div_nonneg hlog_pos.le (by positivity)) hdiv_lt
  have hαk_le : α * (n : ℝ) / k ≤ ε₀ / 2 := by
    rw [div_le_iff₀ hk0]; nlinarith [mul_le_mul_of_nonneg_right hα.le hn0.le]
  have hε0 : 0 ≤ ε := add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) hk0.le)
  have hε_lt : ε < ε₀ := by dsimp [ε]; linarith
  have hδ_mom : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ := by
    rw [show -2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2 =
      -(2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) by ring, two_mul_exp_neg_lt_iff hδ0]
    have hη_gap : η < 1 / 2 - α * (n : ℝ) / k := by dsimp [ε] at hε_lt; linarith
    have hsq_η : η ^ 2 = Real.log (2 / δ) / (2 * k) :=
      Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
    have hsq_lt : Real.log (2 / δ) / (2 * k) < (1 / 2 - α * (n : ℝ) / k) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (Real.log (2 / δ) / (2 * k))]
    rw [div_lt_iff₀ (by positivity)] at hsq_lt; linarith
  let m := n / k
  refine mom_error_le_of_quantile_bound hkn hα0 h2αn hblocks hp.memFiniteTwo.integrable_id
    hcont hδ_mom hδ1 ((max_le (hp.quantile_linear_bound m hm1 ε hε0 hε_lt.le)
      (neg_centeredMeanQuantile_le_of_memLinearQuantileSymmetricClass hp hm1 hε0 hε_lt)).trans ?_)
  have hm_sqrt : 1 / Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (k : ℝ) / (n : ℝ)) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt (inv_nat_div_le_two_mul_div hk1 hkn)
  have hterm1 : (1 / Real.sqrt (m : ℝ)) * η ≤
      Real.sqrt (2 / β) * Real.sqrt (Real.log (2 / δ) / n) := by
    have h1 : (1 / Real.sqrt (m : ℝ)) * η ≤ Real.sqrt (Real.log (2 / δ) / n) := by
      refine (mul_le_mul_of_nonneg_right hm_sqrt (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hk0.ne', hn0.ne']
    have h2β : (1 : ℝ) ≤ Real.sqrt (2 / β) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hβ0).mpr (by linarith))
    exact h1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h2β)
  have hterm2 : (1 / Real.sqrt (m : ℝ)) * (α * (n : ℝ) / k) ≤ Real.sqrt (2 / β) * α := by
    have hnk : (1 / Real.sqrt (m : ℝ)) * ((n : ℝ) / k) ≤ Real.sqrt (2 / β) := by
      refine (mul_le_mul_of_nonneg_right hm_sqrt (by positivity)).trans ?_
      have hsq_eq : Real.sqrt (2 * (k : ℝ) / (n : ℝ)) * ((n : ℝ) / k) =
          Real.sqrt (2 * (n : ℝ) / k) := by
        rw [← Real.sqrt_sq (div_nonneg hn0.le hk0.le), ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hk0.ne', hn0.ne']
      rw [hsq_eq]; exact Real.sqrt_le_sqrt ((div_le_div_iff₀ hk0 hβ0).mpr (by linarith))
    calc (1 / Real.sqrt (m : ℝ)) * (α * (n : ℝ) / k)
        = ((1 / Real.sqrt (m : ℝ)) * ((n : ℝ) / k)) * α := by ring
      _ ≤ Real.sqrt (2 / β) * α := mul_le_mul_of_nonneg_right hnk hα0
  rw [symMomConst_def]
  calc c * (distStdDev p / Real.sqrt m) * ε
      = c * distStdDev p * ((1 / Real.sqrt (m : ℝ)) * η +
          (1 / Real.sqrt (m : ℝ)) * (α * (n : ℝ) / k)) := by dsimp [ε]; ring
    _ ≤ c * distStdDev p *
          (Real.sqrt (2 / β) * Real.sqrt (Real.log (2 / δ) / n) + Real.sqrt (2 / β) * α) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
            (mul_nonneg hc_pos.le (distStdDev_nonneg p))
    _ = c * Real.sqrt (2 / β) * distStdDev p * (Real.sqrt (Real.log (2 / δ) / n) + α) := by ring

end Papers.arxiv_2510_07867
