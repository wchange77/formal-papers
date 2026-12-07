module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Parastoo Sadeghi, Mikael
   Skoglund, "Residual-Information Generalization Bounds Under Selective Privacy: Extended
   Version", arXiv:2610.15847 (v1), https://arxiv.org/abs/2610.15847v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15847.Generalization
import Mathlib.Analysis.PSeries

/-!
# Fixed-Horizon Adaptive Ledger, Synergy Diagnostics, and Update Schedules

This module formalizes the fixed-horizon adaptive information ledger (Corollary 3), XOR synergy
composition diagnostic, constant/geometric/harmonic/$p$-series/polynomial-horizon update schedules,
and full-sample conditional ledger generalization bound for general standard Borel transcript and
hypothesis spaces from Sections VIII–IX and Appendices I and N of Amirreza Zamani, Parastoo
Sadeghi, and Mikael Skoglund, *"Residual-Information Generalization Bounds Under Selective Privacy:
Extended Version"* (`arXiv:2610.15847v1`), under standard Lean axioms.

## Main declarations

- `transcriptPrefix`, `toReal_mutualInfoRV_transcript_eq_sum`,
  `toReal_mutualInfoRV_transcript_le_sum`, `condMutualInfoRV_postprocess_seed_eq_zero`,
  `toReal_mutualInfoRV_postprocess_seed_le`, `cor_adaptive_privacy_gen_le`,
  `cor_adaptive_combined_gen_le`: prefix transcript $\Pi_{k-1} = (V_1, \ldots, V_{k-1})$,
  standard-Borel multi-round mutual-information chain rule, explicit random-seed post-processing
  inequality, and fixed-horizon adaptive generalization bounds.
- `synergyMeasure`, `synergy_marginal_first_eq_zero`, `synergy_marginal_second_eq_zero`,
  `synergy_joint_eq_shannonEntropy`, `synergy_cond_eq_shannonEntropy`: one-time-pad XOR synergy
  diagnostic showing that zero marginal per-round leakages can coexist with full joint and
  conditional leakage $H(B) = \log 2$.
- `cor_adaptive_deterministic_gen_le`, `sum_constant_schedule`, `sum_geometric_schedule_eq`,
  `sum_geometric_schedule_le`, `sum_harmonic_schedule_le`, `summable_pSeries_schedule`,
  `sum_pSeries_schedule_le`, `adaptive_poly_horizon_gen_le`, `condMutualInfoRV_le_prod_right_fst`,
  `condMutualInfoRV_le_prod_right_snd`, `full_ledger_min_eq`, `cor_adaptive_full_ledger_gen_le`:
  deterministic-task adaptive bound, constant, geometric, harmonic, $p$-series, and
  polynomial-horizon update schedules, conditional full-sample data-processing projections, and
  full-sample conditional ledger generalization bound.

## Source correspondence

- `\label{eq:ledger-x}`, `\label{eq:app-postprocess-x}`:
  `transcriptPrefix`, `toReal_mutualInfoRV_transcript_eq_sum`,
  `toReal_mutualInfoRV_transcript_le_sum`, `condMutualInfoRV_postprocess_seed_eq_zero`,
  `toReal_mutualInfoRV_postprocess_seed_le`, `cor_adaptive_privacy_gen_le`,
  `cor_adaptive_combined_gen_le`.
- `\label{eq:synergy-marginal}`, `\label{eq:app-synergy}`:
  `synergyMeasure`, `synergy_marginal_first_eq_zero`, `synergy_marginal_second_eq_zero`,
  `synergy_joint_eq_shannonEntropy`, `synergy_cond_eq_shannonEntropy`.
- `\label{eq:adaptive-deterministic}`,
  `\label{eq:app-update-rate}`: `cor_adaptive_deterministic_gen_le`, `sum_constant_schedule`,
  `sum_geometric_schedule_eq`, `sum_geometric_schedule_le`, `sum_harmonic_schedule_le`,
  `summable_pSeries_schedule`, `sum_pSeries_schedule_le`, `adaptive_poly_horizon_gen_le`,
  `condMutualInfoRV_le_prod_right_fst`, `condMutualInfoRV_le_prod_right_snd`, `full_ledger_min_eq`,
  `cor_adaptive_full_ledger_gen_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_15847

section AdaptiveLedger
variable {Ω W X Y B V_type Pi_type R0_type : Type*}

/-- Prefix transcript $\Pi_{k-1} = (V_1, \ldots, V_{k-1})$ prior to round $k : \mathrm{Fin}\; K$ of
a $K$-round adaptive transcript $V_{\mathrm{seq}} : \mathrm{Fin}\; K \to \Omega \to \mathcal{V}$. -/
def transcriptPrefix {K : ℕ} (V_seq : Fin K → Ω → V_type) (k : Fin K) (ω : Ω) :
    Fin k.val → V_type :=
  fun j ↦ V_seq ⟨j.val, j.isLt.trans k.isLt⟩ ω

/-- Definitional unfolding of `transcriptPrefix`. -/
theorem transcriptPrefix_def {K : ℕ} (V_seq : Fin K → Ω → V_type) (k : Fin K) (ω : Ω) :
    transcriptPrefix V_seq k ω = fun j ↦ V_seq ⟨j.val, j.isLt.trans k.isLt⟩ ω := by
  unfold transcriptPrefix; rfl

/-- Pointwise evaluation of `transcriptPrefix`. -/
@[simp, grind =]
theorem transcriptPrefix_apply {K : ℕ} (V_seq : Fin K → Ω → V_type) (k : Fin K) (ω : Ω)
    (j : Fin k.val) :
    transcriptPrefix V_seq k ω j = V_seq ⟨j.val, j.isLt.trans k.isLt⟩ ω := by
  rw [transcriptPrefix_def]

variable [MeasurableSpace Ω]

private lemma nonempty_of_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P] :
    Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma aemeasurable_transcriptPrefix [MeasurableSpace V_type] {K : ℕ}
    {V_seq : Fin K → Ω → V_type} {P : Measure Ω}
    (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P) (k : Fin K) :
    AEMeasurable (transcriptPrefix V_seq k) P :=
  AEMeasurable.of_eval fun j : Fin k.val ↦ hV ⟨j.val, j.isLt.trans k.isLt⟩

/-- Extended-real multi-round mutual-information chain rule for a $K$-round standard-Borel adaptive
transcript: $I(\Pi_K; B) = \sum_{k=1}^K I(V_k; B \mid \Pi_{k-1})$. -/
private theorem mutualInfoRV_transcript_eq_sum
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] :
    ∀ {K : ℕ} {V_seq : Fin K → Ω → V_type} {B_rv : Ω → B} {P : Measure Ω}
      [IsProbabilityMeasure P],
      (∀ k : Fin K, AEMeasurable (V_seq k) P) → AEMeasurable B_rv P →
      mutualInfoRV (fun ω k ↦ V_seq k ω) B_rv P =
        ∑ k : Fin K, condMutualInfoRV (V_seq k) B_rv (transcriptPrefix V_seq k) P
  | 0, V_seq, B_rv, P, _, _, hB => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : (fun ω (k : Fin 0) ↦ V_seq k ω) = fun _ : Ω ↦ (default : Fin 0 → V_type) := by
      funext ω; exact Unique.eq_default _
    rw [hconst]
    have hind : (fun _ : Ω ↦ (default : Fin 0 → V_type)) ⟂ᵢ[P] B_rv := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      by_cases hd : (default : Fin 0 → V_type) ∈ s
      · have hs : (fun _ : Ω ↦ (default : Fin 0 → V_type)) ⁻¹' s = Set.univ := by
          ext ω; simp [hd]
        simp [hs]
      · have hs : (fun _ : Ω ↦ (default : Fin 0 → V_type)) ⁻¹' s = ∅ := by
          ext ω; simp [hd]
        simp [hs]
    exact (mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable hB).2 hind
  | m + 1, V_seq, B_rv, P, _, hV, hB => by
    have hhead_meas : ∀ j : Fin m, AEMeasurable (V_seq j.castSucc) P := fun j ↦ hV j.castSucc
    have hhead_ae : AEMeasurable (fun ω (j : Fin m) ↦ V_seq j.castSucc ω) P :=
      AEMeasurable.of_eval hhead_meas
    have hlast_ae : AEMeasurable (V_seq (Fin.last m)) P := hV (Fin.last m)
    have hsnoc_eq : mutualInfoRV (fun ω (k : Fin (m + 1)) ↦ V_seq k ω) B_rv P =
        mutualInfoRV (fun ω ↦ (V_seq (Fin.last m) ω, fun j : Fin m ↦ V_seq j.castSucc ω))
          B_rv P := by
      let f : (Fin (m + 1) → V_type) → V_type × (Fin m → V_type) :=
        fun g ↦ (g (Fin.last m), fun j ↦ g j.castSucc)
      let g : V_type × (Fin m → V_type) → (Fin (m + 1) → V_type) :=
        fun p ↦ Fin.snoc p.2 p.1
      have hf : Measurable f :=
        (measurable_pi_apply (Fin.last m)).prodMk
          (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)
      have hg : Measurable g := Measurable.of_eval fun k ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simpa [g] using measurable_fst
        · simpa [g, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
      have hgf : ∀ ω, g (V_seq (Fin.last m) ω, fun j ↦ V_seq j.castSucc ω) =
          fun k ↦ V_seq k ω := fun ω ↦ by
        funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [g]
      refine le_antisymm ?_ ?_
      · have h := mutualInfoRV_comp_le (hlast_ae.prodMk hhead_ae) hB hg measurable_id
        simpa [Function.comp_def, hgf] using h
      · exact mutualInfoRV_comp_le (AEMeasurable.of_eval hV) hB hf measurable_id
    rw [hsnoc_eq, mutualInfoRV_prod_left_eq_add hlast_ae hB hhead_ae,
      mutualInfoRV_transcript_eq_sum hhead_meas hB, Fin.sum_univ_castSucc]
    rfl

/-- Multi-round mutual-information chain rule for a $K$-round standard-Borel adaptive transcript:
$I(\Pi_K; B) = \sum_{k=1}^K I(V_k; B \mid \Pi_{k-1})$. -/
theorem toReal_mutualInfoRV_transcript_eq_sum
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [StandardBorelSpace B] [Nonempty B]
    {K : ℕ} {V_seq : Fin K → Ω → V_type} {B_rv : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P) (hB : AEMeasurable B_rv P) :
    (mutualInfoRV (fun ω k ↦ V_seq k ω) B_rv P).toReal =
      ∑ k : Fin K, (condMutualInfoRV (V_seq k) B_rv (transcriptPrefix V_seq k) P).toReal := by
  have hsum := mutualInfoRV_transcript_eq_sum hV hB
  have hfin : mutualInfoRV (fun ω k ↦ V_seq k ω) B_rv P ≠ ∞ :=
    mutualInfoRV_ne_top_of_finite_right (AEMeasurable.of_eval hV) hB
  have hfin_each : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      condMutualInfoRV (V_seq k) B_rv (transcriptPrefix V_seq k) P ≠ ∞ := fun k hk ↦
    ne_top_of_le_ne_top hfin
      (hsum ▸ Finset.single_le_sum
        (f := fun j ↦ condMutualInfoRV (V_seq j) B_rv (transcriptPrefix V_seq j) P)
        (fun _ _ ↦ zero_le) hk)
  rw [hsum, ENNReal.toReal_sum hfin_each]

/-- Cumulative ledger mutual-information bound: if $I(V_k; B \mid \Pi_{k-1}) \le e_k$ for every
round $k : \mathrm{Fin}\; K$, then $I(\Pi_K; B) \le \sum_{k=1}^K e_k$. -/
theorem toReal_mutualInfoRV_transcript_le_sum
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [StandardBorelSpace B] [Nonempty B]
    {K : ℕ} {V_seq : Fin K → Ω → V_type} {B_rv : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Fin K → ℝ} (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P) (hB : AEMeasurable B_rv P)
    (he : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k) B_rv (transcriptPrefix V_seq k) P).toReal ≤ e k) :
    (mutualInfoRV (fun ω k ↦ V_seq k ω) B_rv P).toReal ≤ ∑ k : Fin K, e k := by
  rw [toReal_mutualInfoRV_transcript_eq_sum hV hB]
  exact Finset.sum_le_sum fun k _ ↦ he k

/-- If a fresh random seed $R_0$ satisfies $I(R_0; B \mid \Pi_K) = 0$ and
$W_K = \psi(\Pi_K, R_0)$ is generated measurably from $(\Pi_K, R_0)$ without additional data
access, then $I(W_K; B \mid \Pi_K) = 0$. -/
theorem condMutualInfoRV_postprocess_seed_eq_zero
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace Pi_type]
    [MeasurableSpace R0_type] [StandardBorelSpace R0_type] [Nonempty R0_type]
    {Pi_rv : Ω → Pi_type} {R0_rv : Ω → R0_type} {B_rv : Ω → B} {P : Measure Ω}
    [IsFiniteMeasure P] (ψ : Pi_type → R0_type → W)
    (hψ : Measurable fun p : Pi_type × R0_type ↦ ψ p.1 p.2)
    (hPi : AEMeasurable Pi_rv P) (hR0 : AEMeasurable R0_rv P) (hB : AEMeasurable B_rv P)
    (hseed : condMutualInfoRV R0_rv B_rv Pi_rv P = 0) :
    condMutualInfoRV (fun ω ↦ ψ (Pi_rv ω) (R0_rv ω)) B_rv Pi_rv P = 0 := by
  have hle : condMutualInfoRV (fun ω ↦ ψ (Pi_rv ω) (R0_rv ω)) B_rv Pi_rv P ≤
      condMutualInfoRV R0_rv B_rv Pi_rv P :=
    condMutualInfoRV_comp_left_le hR0 hB hPi (hψ.comp measurable_swap)
  rw [hseed] at hle
  exact le_antisymm hle zero_le

/-- Explicit random-seed post-processing data-processing inequality for standard Borel spaces: if
$I(R_0; B \mid \Pi_K) = 0$ and $W_K = \psi(\Pi_K, R_0)$ is measurable, then
$I(W_K; B \mid \Pi_K) = 0$ and $I(W_K; B) \le I(\Pi_K; B)$. -/
theorem toReal_mutualInfoRV_postprocess_seed_le
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace Pi_type] [StandardBorelSpace Pi_type]
    [MeasurableSpace R0_type] [StandardBorelSpace R0_type] [Nonempty R0_type]
    {Pi_rv : Ω → Pi_type} {R0_rv : Ω → R0_type} {B_rv : Ω → B} {P : Measure Ω}
    [IsProbabilityMeasure P] (ψ : Pi_type → R0_type → W)
    (hψ : Measurable fun p : Pi_type × R0_type ↦ ψ p.1 p.2)
    (hPi : AEMeasurable Pi_rv P) (hR0 : AEMeasurable R0_rv P) (hB : AEMeasurable B_rv P)
    (hseed : condMutualInfoRV R0_rv B_rv Pi_rv P = 0) :
    condMutualInfoRV (fun ω ↦ ψ (Pi_rv ω) (R0_rv ω)) B_rv Pi_rv P = 0 ∧
      (mutualInfoRV (fun ω ↦ ψ (Pi_rv ω) (R0_rv ω)) B_rv P).toReal ≤
        (mutualInfoRV Pi_rv B_rv P).toReal := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty Pi_type := ⟨Pi_rv (Classical.arbitrary Ω)⟩
  have h0 := condMutualInfoRV_postprocess_seed_eq_zero ψ hψ hPi hR0 hB hseed
  have hW : AEMeasurable (fun ω ↦ ψ (Pi_rv ω) (R0_rv ω)) P :=
    hψ.comp_aemeasurable (hPi.prodMk hR0)
  exact ⟨h0, toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero hPi hW hB h0⟩

/-- Fixed-horizon adaptive selective-privacy generalization bound (Corollary 3): under i.i.d. pairs
$(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$, standard Borel transcript and hypothesis spaces,
roundwise conditional private leakage $I(V_k; X^n \mid \Pi_{k-1}) \le e_{n,k}$ for all
$k : \mathrm{Fin}\; K$, post-processing $I(W_K; X^n \mid \Pi_K) = 0$, and a measurable
$\sigma^2$-sub-Gaussian loss $\ell$ on $Y$,
$|\mathbb{E}[\mathrm{gen}(W_K, Y^n)]| \le
\sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + (\sum_{k=1}^K e_{n,k}) / n\}}$. -/
theorem cor_adaptive_privacy_gen_le
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n K : ℕ} (hn : 0 < n) {W_rv : Ω → W} {V_seq : Fin K → Ω → V_type}
    {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {e : Fin K → ℝ}
    (hW : AEMeasurable W_rv P) (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hledger_X : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k) (fun ω i ↦ X_seq i ω)
        (transcriptPrefix V_seq k) P).toReal ≤ e k)
    (hpost_X : condMutualInfoRV W_rv (fun ω i ↦ X_seq i ω) (fun ω k ↦ V_seq k ω) P = 0)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + (∑ k : Fin K, e k) / (n : ℝ))) := by
  have hX_block : AEMeasurable (fun ω i ↦ X_seq i ω) P := AEMeasurable.of_eval hX
  have hPi : AEMeasurable (fun ω k ↦ V_seq k ω) P := AEMeasurable.of_eval hV
  have hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P (∑ k : Fin K, e k) :=
    isSelectivelyPrivate_of_finite_right hW hX_block <|
      (toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero hPi hW hX_block hpost_X).trans
        (toReal_mutualInfoRV_transcript_le_sum hV hX_block hledger_X)
  exact thm_main_gen_le hn hW hX hY hXY hpriv hℓ hsubG

/-- Combined fixed-horizon adaptive private and task-ledger generalization bound: when both the
conditional private ledger $I(V_k; X^n \mid \Pi_{k-1}) \le e_{n,k}$ and the conditional task ledger
$I(V_k; Y^n \mid \Pi_{k-1}) \le r_{n,k}$ hold together with post-processing
$I(W_K; X^n \mid \Pi_K) = 0$ and $I(W_K; Y^n \mid \Pi_K) = 0$,
$|\mathbb{E}[\mathrm{gen}(W_K, Y^n)]| \le
\sqrt{2\sigma^2 \min\{R_{n,K} / n, \min\{H(Y), H(Y \mid X) + E_{n,K} / n\}\}}$. -/
theorem cor_adaptive_combined_gen_le
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {n K : ℕ} (hn : 0 < n) {W_rv : Ω → W} {V_seq : Fin K → Ω → V_type}
    {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {e r : Fin K → ℝ}
    (hW : AEMeasurable W_rv P) (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hledger_X : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k) (fun ω i ↦ X_seq i ω)
        (transcriptPrefix V_seq k) P).toReal ≤ e k)
    (hledger_Y : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k) (fun ω i ↦ Y_seq i ω)
        (transcriptPrefix V_seq k) P).toReal ≤ r k)
    (hpost_X : condMutualInfoRV W_rv (fun ω i ↦ X_seq i ω) (fun ω k ↦ V_seq k ω) P = 0)
    (hpost_Y : condMutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) (fun ω k ↦ V_seq k ω) P = 0)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min ((∑ k : Fin K, r k) / (n : ℝ))
          (min (shannonEntropyReal P_XY.snd)
            (condEntropyReal (P_XY.map Prod.swap) + (∑ k : Fin K, e k) / (n : ℝ)))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hX_block : AEMeasurable (fun ω i ↦ X_seq i ω) P := AEMeasurable.of_eval hX
  have hY_block : AEMeasurable (fun ω i ↦ Y_seq i ω) P := AEMeasurable.of_eval hY
  have hPi : AEMeasurable (fun ω k ↦ V_seq k ω) P := AEMeasurable.of_eval hV
  have hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P (∑ k : Fin K, e k) :=
    isSelectivelyPrivate_of_finite_right hW hX_block <|
      (toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero hPi hW hX_block hpost_X).trans
        (toReal_mutualInfoRV_transcript_le_sum hV hX_block hledger_X)
  have htask : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ ∑ k : Fin K, r k :=
    (toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero hPi hW hY_block hpost_Y).trans
      (toReal_mutualInfoRV_transcript_le_sum hV hY_block hledger_Y)
  refine (thm_compression_gen_le hn hW hX hY hXY hpriv htask hℓ hsubG).trans_eq ?_
  have h1 : (n : ℝ)⁻¹ * ((n : ℝ) * shannonEntropyReal P_XY.snd) =
      shannonEntropyReal P_XY.snd := inv_mul_cancel_left₀ hn' _
  have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ∑ k : Fin K, e k) =
      condEntropyReal (P_XY.map Prod.swap) + (∑ k : Fin K, e k) / (n : ℝ) := by field_simp
  have hmin : (n : ℝ)⁻¹ *
      min (∑ k : Fin K, r k)
        (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
          ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ∑ k : Fin K, e k)) =
    min ((∑ k : Fin K, r k) / (n : ℝ))
      (min (shannonEntropyReal P_XY.snd)
        (condEntropyReal (P_XY.map Prod.swap) + (∑ k : Fin K, e k) / (n : ℝ))) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), h1, h2]
    simp only [div_eq_inv_mul]
  congr 1
  rw [show (2 * (σSq : ℝ) / (n : ℝ)) *
        min (∑ k : Fin K, r k)
          (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
            ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ∑ k : Fin K, e k)) =
      2 * (σSq : ℝ) * ((n : ℝ)⁻¹ *
        min (∑ k : Fin K, r k)
          (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
            ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ∑ k : Fin K, e k))) by ring,
    hmin]

end AdaptiveLedger

section CompositionAndSchedules
variable {Ω W X Y V_type Pi_type : Type*} [MeasurableSpace Ω]

private lemma shannonEntropyReal_uniformBoolMeasure :
    shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
  have h := (shannonEntropyReal_eq_log_card_iff uniformBoolMeasure).2 fun b ↦ by
    rw [uniformBoolMeasure_singleton, Fintype.card_bool, Nat.cast_ofNat]
  rwa [Fintype.card_bool, Nat.cast_ofNat] at h

/-- Product probability measure on `Bool × Bool` modeling an independent uniform protected bit
$B(\omega) = \omega.1$ and uniform random key $R(\omega) = \omega.2$. -/
def synergyMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

/-- Definitional unfolding of `synergyMeasure`. -/
theorem synergyMeasure_def :
    synergyMeasure = uniformBoolMeasure.prod uniformBoolMeasure := by
  unfold synergyMeasure; rfl

/-- `synergyMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureSynergyMeasure : IsProbabilityMeasure synergyMeasure := by
  rw [synergyMeasure_def]; infer_instance

private lemma shannonEntropyRVReal_fst_synergyMeasure :
    shannonEntropyRVReal Prod.fst synergyMeasure = Real.log 2 := by
  rw [shannonEntropyRVReal_def, ← Measure.fst, synergyMeasure_def, Measure.fst_prod,
    shannonEntropyReal_uniformBoolMeasure]

/-- First marginal release of the XOR synergy diagnostic: $I(V_1; B) = 0$ where $V_1 = R$ and
$B$ is the protected bit. -/
theorem synergy_marginal_first_eq_zero :
    (mutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.fst synergyMeasure).toReal = 0 := by
  have hind : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[synergyMeasure] Prod.snd :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).2 (by
        rw [show synergyMeasure.map (fun z : Bool × Bool ↦ (z.1, z.2)) = synergyMeasure from
          Measure.map_id, ← Measure.fst, ← Measure.snd, synergyMeasure_def,
          Measure.fst_prod, Measure.snd_prod])
  rw [(mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
    measurable_fst.aemeasurable).2 hind.symm, ENNReal.toReal_zero]

private def xorSwapEquiv : Bool × Bool ≃ᵐ Bool × Bool :=
  ⟨{ toFun := fun ω ↦ (bne ω.1 ω.2, ω.1)
     invFun := fun p ↦ (p.2, bne p.2 p.1)
     left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
     right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl },
   Measurable.of_discrete, Measurable.of_discrete⟩

/-- Second marginal release of the XOR synergy diagnostic: $I(V_2; B) = 0$ where
$V_2 = B \oplus R$. -/
theorem synergy_marginal_second_eq_zero :
    (mutualInfoRV (fun ω : Bool × Bool ↦ bne ω.1 ω.2) Prod.fst synergyMeasure).toReal = 0 := by
  let V₂ : Bool × Bool → Bool := fun ω ↦ bne ω.1 ω.2
  have hV₂ : Measurable V₂ := Measurable.of_discrete
  have hjoint : shannonEntropyRVReal (fun ω : Bool × Bool ↦ (V₂ ω, ω.1)) synergyMeasure =
      Real.log 2 + Real.log 2 := by
    have heq : shannonEntropyRVReal (fun ω : Bool × Bool ↦ (V₂ ω, ω.1)) synergyMeasure =
        shannonEntropyReal synergyMeasure :=
      shannonEntropyReal_map_equiv xorSwapEquiv synergyMeasure
    rw [heq, synergyMeasure_def, shannonEntropyReal_eq_snd_add_condEntropyReal,
      Measure.snd_prod, condEntropyReal_prod, shannonEntropyReal_uniformBoolMeasure]
  have hchain := shannonEntropyRVReal_prod_eq_right (P := synergyMeasure)
    hV₂.aemeasurable measurable_fst.aemeasurable
  rw [hjoint, shannonEntropyRVReal_fst_synergyMeasure] at hchain
  have hcond : condEntropyRVReal V₂ Prod.fst synergyMeasure = Real.log 2 := by linarith
  have hle1 : condEntropyRVReal V₂ Prod.fst synergyMeasure ≤
      shannonEntropyRVReal V₂ synergyMeasure :=
    condEntropyRVReal_le_shannonEntropyRVReal hV₂.aemeasurable measurable_fst.aemeasurable
  have hle2 : shannonEntropyRVReal V₂ synergyMeasure ≤ Real.log 2 := by
    simpa [shannonEntropyRVReal_def, Fintype.card_bool] using
      shannonEntropyReal_le_log_card (synergyMeasure.map V₂)
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV₂.aemeasurable measurable_fst.aemeasurable]
  linarith

/-- Joint transcript leakage in the XOR synergy diagnostic:
$I((V_1, V_2); B) = H(B) = \log 2$. -/
theorem synergy_joint_eq_shannonEntropy :
    (mutualInfoRV (fun ω : Bool × Bool ↦ (ω.2, bne ω.1 ω.2)) Prod.fst synergyMeasure).toReal =
        shannonEntropyRVReal Prod.fst synergyMeasure ∧
      shannonEntropyRVReal Prod.fst synergyMeasure = Real.log 2 := by
  let V12 : Bool × Bool → Bool × Bool := fun ω ↦ (ω.2, bne ω.1 ω.2)
  have hV12 : Measurable V12 := Measurable.of_discrete
  have hdet : condEntropyRVReal Prod.fst V12 synergyMeasure = 0 := by
    have heq : (Prod.fst : Bool × Bool → Bool) = (fun p : Bool × Bool ↦ bne p.1 p.2) ∘ V12 := by
      funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
    rw [heq]
    exact condEntropyRVReal_comp_self Measurable.of_discrete hV12.aemeasurable
  refine ⟨?_, shannonEntropyRVReal_fst_synergyMeasure⟩
  rw [mutualInfoRV_comm hV12.aemeasurable measurable_fst.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable hV12.aemeasurable,
    hdet, sub_zero]

/-- Conditional round-2 leakage in the XOR synergy diagnostic:
$I(V_2; B \mid V_1) = H(B) = \log 2$. -/
theorem synergy_cond_eq_shannonEntropy :
    (condMutualInfoRV (fun ω : Bool × Bool ↦ bne ω.1 ω.2) Prod.fst Prod.snd
        synergyMeasure).toReal = shannonEntropyRVReal Prod.fst synergyMeasure ∧
      shannonEntropyRVReal Prod.fst synergyMeasure = Real.log 2 := by
  have hV₂ : Measurable (fun ω : Bool × Bool ↦ bne ω.1 ω.2) := Measurable.of_discrete
  have hchain := toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV
    (U_rv := Prod.fst) (X_rv := Prod.snd) (Y_rv := fun ω : Bool × Bool ↦ bne ω.1 ω.2)
    (P := synergyMeasure) measurable_fst.aemeasurable measurable_snd.aemeasurable hV₂.aemeasurable
  rw [mutualInfoRV_comm measurable_fst.aemeasurable
      (measurable_snd.prodMk hV₂).aemeasurable,
    mutualInfoRV_comm measurable_fst.aemeasurable measurable_snd.aemeasurable,
    condMutualInfoRV_comm measurable_fst.aemeasurable hV₂.aemeasurable
      measurable_snd.aemeasurable,
    synergy_joint_eq_shannonEntropy.1, synergy_marginal_first_eq_zero, zero_add] at hchain
  exact ⟨hchain.symm, shannonEntropyRVReal_fst_synergyMeasure⟩

/-- Deterministic-task fixed-horizon adaptive generalization bound: when $H(Y \mid X) = 0$,
$|\mathbb{E}[\mathrm{gen}(W_K, Y^n)]| \le \sqrt{2\sigma^2 E_{n,K} / n}$. -/
theorem cor_adaptive_deterministic_gen_le
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n K : ℕ} (hn : 0 < n) {W_rv : Ω → W} {V_seq : Fin K → Ω → V_type}
    {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {e : Fin K → ℝ}
    (hW : AEMeasurable W_rv P) (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hdet : condEntropyReal (P_XY.map Prod.swap) = 0)
    (hledger_X : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k) (fun ω i ↦ X_seq i ω)
        (transcriptPrefix V_seq k) P).toReal ≤ e k)
    (hpost_X : condMutualInfoRV W_rv (fun ω i ↦ X_seq i ω) (fun ω k ↦ V_seq k ω) P = 0)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) * ((∑ k : Fin K, e k) / (n : ℝ))) := by
  refine (cor_adaptive_privacy_gen_le hn hW hV hX hY hXY hledger_X hpost_X hℓ hsubG).trans ?_
  rw [hdet, zero_add]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

/-- Cumulative leakage under a constant per-round schedule $e_{n,k} = e_0$:
$\sum_{k : \mathrm{Fin}\; K} e_0 = e_0 K$. -/
theorem sum_constant_schedule (K : ℕ) (e₀ : ℝ) :
    (∑ _k : Fin K, e₀) = e₀ * (K : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Exact cumulative leakage under a geometric per-round schedule
$e_{n,k} = e_0 \beta^{k.\mathrm{val}}$ for $\beta \ne 1$. -/
theorem sum_geometric_schedule_eq (K : ℕ) (e₀ : ℝ) {β : ℝ} (hβ : β ≠ 1) :
    (∑ k : Fin K, e₀ * β ^ k.val) = e₀ * ((1 - β ^ K) / (1 - β)) := by
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ β ^ i), geom_sum_eq hβ,
    ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Horizon-uniform upper bound for a geometric per-round schedule with $e_0 \ge 0$ and
$0 \le \beta < 1$:
$\sum_{k : \mathrm{Fin}\; K} e_0 \beta^{k.\mathrm{val}} \le e_0 / (1 - \beta)$. -/
theorem sum_geometric_schedule_le (K : ℕ) {e₀ β : ℝ} (he₀ : 0 ≤ e₀) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) :
    (∑ k : Fin K, e₀ * β ^ k.val) ≤ e₀ / (1 - β) := by
  rw [sum_geometric_schedule_eq K e₀ hβ₁.ne, mul_div_assoc']
  have hpos : 0 < 1 - β := sub_pos.2 hβ₁
  have hpow : 0 ≤ β ^ K := pow_nonneg hβ₀ K
  exact div_le_div_of_nonneg_right (by nlinarith) hpos.le

private lemma harmonic_sum_fin_le_one_add_log :
    ∀ {K : ℕ} (_hK : 1 ≤ K), (∑ k : Fin K, (1 : ℝ) / ((k.val : ℝ) + 1)) ≤ 1 + Real.log (K : ℝ)
  | 0, hK => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    rw [Fin.sum_univ_castSucc]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne',
      show ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -(1 / ((m : ℝ) + 2)) by
        have := hm1_pos.ne'; field_simp; ring] at hlog
    have ih := harmonic_sum_fin_le_one_add_log (K := m + 1) (by omega)
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at ih ⊢
    rw [show ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 by ring]
    linarith

/-- Logarithmic upper bound for a harmonic per-round schedule $e_{n,k} = e_0 / (k + 1)$ with
$e_0 \ge 0$ and $K \ge 1$:
$\sum_{k : \mathrm{Fin}\; K} \frac{e_0}{k.\mathrm{val} + 1} \le e_0 (1 + \log K)$. -/
theorem sum_harmonic_schedule_le {K : ℕ} (hK : 1 ≤ K) {e₀ : ℝ} (he₀ : 0 ≤ e₀) :
    (∑ k : Fin K, e₀ / ((k.val : ℝ) + 1)) ≤ e₀ * (1 + Real.log (K : ℝ)) := by
  simp_rw [div_eq_mul_one_div e₀, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_sum_fin_le_one_add_log hK) he₀

/-- Summability of a $p$-series per-round schedule $e_{n,k} = e_0 (k + 1)^{-p}$ for $p > 1$. -/
theorem summable_pSeries_schedule (e₀ : ℝ) {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ e₀ * ((k : ℝ) + 1) ^ (-p)) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p) :=
    Real.summable_one_div_nat_rpow.2 hp
  have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ p) :=
    (summable_nat_add_iff 1).2 h1
  have h3 : (fun k : ℕ ↦ e₀ * ((k : ℝ) + 1) ^ (-p)) =
      fun k : ℕ ↦ e₀ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ p) := by
    funext k
    rw [Real.rpow_neg (by positivity), one_div, Nat.cast_add, Nat.cast_one]
  rw [h3]
  exact h2.mul_left e₀

/-- Horizon-uniform upper bound for a $p$-series per-round schedule $e_{n,k} = e_0 (k + 1)^{-p}$
with $e_0 \ge 0$ and $p > 1$:
$\sum_{k : \mathrm{Fin}\; K} e_0 (k.\mathrm{val} + 1)^{-p} \le
\sum_{k=0}^{\infty} e_0 (k + 1)^{-p}$. -/
theorem sum_pSeries_schedule_le (K : ℕ) {e₀ p : ℝ} (he₀ : 0 ≤ e₀) (hp : 1 < p) :
    (∑ k : Fin K, e₀ * ((k.val : ℝ) + 1) ^ (-p)) ≤
      ∑' k : ℕ, e₀ * ((k : ℝ) + 1) ^ (-p) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ e₀ * ((k : ℝ) + 1) ^ (-p))]
  exact (summable_pSeries_schedule e₀ hp).sum_le_tsum (Finset.range K) fun k _ ↦
    mul_nonneg he₀ (Real.rpow_nonneg (by positivity) _)

/-- Polynomial-horizon adaptive generalization rate: for a deterministic task $H(Y \mid X) = 0$,
constant per-round conditional private cost $e_0 \ge 0$, and horizon $(K : \mathbb{R}) = n^\kappa$
($n > 0$), $|\mathbb{E}[\mathrm{gen}(W_K, Y^n)]| \le \sqrt{2\sigma^2 e_0}\, n^{(\kappa - 1)/2}$. -/
theorem adaptive_poly_horizon_gen_le
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n K : ℕ} (hn : 0 < n) {W_rv : Ω → W} {V_seq : Fin K → Ω → V_type}
    {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {e₀ κ : ℝ} (he₀ : 0 ≤ e₀)
    (hK : (K : ℝ) = (n : ℝ) ^ κ)
    (hW : AEMeasurable W_rv P) (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hdet : condEntropyReal (P_XY.map Prod.swap) = 0)
    (hledger_X : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k) (fun ω i ↦ X_seq i ω)
        (transcriptPrefix V_seq k) P).toReal ≤ e₀)
    (hpost_X : condMutualInfoRV W_rv (fun ω i ↦ X_seq i ω) (fun ω k ↦ V_seq k ω) P = 0)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) * e₀) * (n : ℝ) ^ ((κ - 1) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  refine (cor_adaptive_deterministic_gen_le hn hW hV hX hY hXY hdet hledger_X hpost_X
    hℓ hsubG).trans_eq ?_
  rw [sum_constant_schedule, hK]
  have hrpow : (n : ℝ) ^ κ / (n : ℝ) = ((n : ℝ) ^ ((κ - 1) / 2)) ^ 2 := by
    rw [show (n : ℝ) ^ κ / (n : ℝ) = (n : ℝ) ^ κ / (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hn_pos, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  rw [mul_div_assoc, hrpow, ← mul_assoc,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * (σSq : ℝ) * e₀),
    Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]

/-- Conditional data-processing projection onto the first coordinate for general standard Borel
spaces: $I(V; X \mid \Pi) \le I(V; (X, Y) \mid \Pi)$. -/
theorem condMutualInfoRV_le_prod_right_fst
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Pi_type]
    {V_rv : Ω → V_type} {X_rv : Ω → X} {Y_rv : Ω → Y} {Pi_rv : Ω → Pi_type} {P : Measure Ω}
    [IsFiniteMeasure P] (hV : AEMeasurable V_rv P) (hX : AEMeasurable X_rv P)
    (hY : AEMeasurable Y_rv P) (hPi : AEMeasurable Pi_rv P) :
    condMutualInfoRV V_rv X_rv Pi_rv P ≤
      condMutualInfoRV V_rv (fun ω ↦ (X_rv ω, Y_rv ω)) Pi_rv P :=
  condMutualInfoRV_comp_right_le hV (hX.prodMk hY) hPi (measurable_fst.comp measurable_fst)

/-- Conditional data-processing projection onto the second coordinate for general standard Borel
spaces: $I(V; Y \mid \Pi) \le I(V; (X, Y) \mid \Pi)$. -/
theorem condMutualInfoRV_le_prod_right_snd
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Pi_type]
    {V_rv : Ω → V_type} {X_rv : Ω → X} {Y_rv : Ω → Y} {Pi_rv : Ω → Pi_type} {P : Measure Ω}
    [IsFiniteMeasure P] (hV : AEMeasurable V_rv P) (hX : AEMeasurable X_rv P)
    (hY : AEMeasurable Y_rv P) (hPi : AEMeasurable Pi_rv P) :
    condMutualInfoRV V_rv Y_rv Pi_rv P ≤
      condMutualInfoRV V_rv (fun ω ↦ (X_rv ω, Y_rv ω)) Pi_rv P :=
  condMutualInfoRV_comp_right_le hV (hX.prodMk hY) hPi (measurable_snd.comp measurable_fst)

/-- Under a full-sample conditional ledger $C$, the direct task branch $C / n$ dominates the
residual privacy branch $H(Y \mid X) + C / n$:
$\min\{H(Y), \min\{H(Y \mid X) + C / n, C / n\}\} = \min\{H(Y), C / n\}$. -/
theorem full_ledger_min_eq
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY] (C : ℝ) (n : ℕ) :
    min (shannonEntropyReal P_XY.snd)
        (min (condEntropyReal (P_XY.map Prod.swap) + C / (n : ℝ)) (C / (n : ℝ))) =
      min (shannonEntropyReal P_XY.snd) (C / (n : ℝ)) := by
  have hnn : 0 ≤ condEntropyReal (P_XY.map Prod.swap) := condEntropyReal_nonneg _
  have hmin : min (condEntropyReal (P_XY.map Prod.swap) + C / (n : ℝ)) (C / (n : ℝ)) =
      C / (n : ℝ) := min_eq_right (by linarith)
  rw [hmin]

/-- Full-sample conditional ledger adaptive generalization bound for standard Borel transcript and
hypothesis spaces: if $I(V_k; (X^n, Y^n) \mid \Pi_{k-1}) \le c_{n,k}$ for all $k : \mathrm{Fin}\; K$
and $I(W_K; Y^n \mid \Pi_K) = 0$, then with $C_{n,K} = \sum_{k=1}^K c_{n,k}$,
$|\mathbb{E}[\mathrm{gen}(W_K, Y^n)]| \le \sqrt{2\sigma^2 \min\{H(Y), C_{n,K} / n\}}$. -/
theorem cor_adaptive_full_ledger_gen_le
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace V_type] [StandardBorelSpace V_type] [Nonempty V_type]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {n K : ℕ} (hn : 0 < n) {W_rv : Ω → W} {V_seq : Fin K → Ω → V_type}
    {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {c : Fin K → ℝ}
    (hW : AEMeasurable W_rv P) (hV : ∀ k : Fin K, AEMeasurable (V_seq k) P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hledger : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k)
        (fun ω ↦ (fun i ↦ X_seq i ω, fun i ↦ Y_seq i ω))
        (transcriptPrefix V_seq k) P).toReal ≤ c k)
    (hpost_Y : condMutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) (fun ω k ↦ V_seq k ω) P = 0)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd) ((∑ k : Fin K, c k) / (n : ℝ))) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hX_block : AEMeasurable (fun ω i ↦ X_seq i ω) P := AEMeasurable.of_eval hX
  have hY_block : AEMeasurable (fun ω i ↦ Y_seq i ω) P := AEMeasurable.of_eval hY
  have hPi : AEMeasurable (fun ω k ↦ V_seq k ω) P := AEMeasurable.of_eval hV
  have hledger_Y : ∀ k : Fin K,
      (condMutualInfoRV (V_seq k) (fun ω i ↦ Y_seq i ω)
        (transcriptPrefix V_seq k) P).toReal ≤ c k := fun k ↦ by
    have hpref := aemeasurable_transcriptPrefix hV k
    have hfin : condMutualInfoRV (V_seq k) (fun ω ↦ (fun i ↦ X_seq i ω, fun i ↦ Y_seq i ω))
        (transcriptPrefix V_seq k) P ≠ ∞ := by
      rw [condMutualInfoRV_comm (hV k) (hX_block.prodMk hY_block) hpref]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (condMutualInfoRV_le_ofReal_shannonEntropyRVReal (hX_block.prodMk hY_block) (hV k) hpref)
    exact (ENNReal.toReal_mono hfin
      (condMutualInfoRV_le_prod_right_snd (hV k) hX_block hY_block hpref)).trans (hledger k)
  have hI_Y : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ ∑ k : Fin K, c k :=
    (toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero hPi hW hY_block hpost_Y).trans
      (toReal_mutualInfoRV_transcript_le_sum hV hY_block hledger_Y)
  have hI_cap : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤
      (n : ℝ) * shannonEntropyReal P_XY.snd := by
    rw [← shannonEntropyRVReal_iid_eq hX hY hXY]
    exact toReal_mutualInfoRV_le_shannonEntropyRVReal_right hW hY_block
  have hY_iid : IsIIDSample Y_seq P P_XY.snd := hXY.snd fun i ↦ (hX i).prodMk (hY i)
  refine (abs_integral_genError_le_sqrt_mutualInfoRV hn hW hY hY_iid hℓ hsubG).trans ?_
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_min hI_cap hI_Y)
    (by positivity))).trans_eq ?_
  have hmin : (n : ℝ)⁻¹ * min ((n : ℝ) * shannonEntropyReal P_XY.snd) (∑ k : Fin K, c k) =
      min (shannonEntropyReal P_XY.snd) ((∑ k : Fin K, c k) / (n : ℝ)) := by
    rw [mul_min_of_nonneg _ _ (by positivity), inv_mul_cancel_left₀ hn', div_eq_inv_mul]
  congr 1
  rw [show (2 * (σSq : ℝ) / (n : ℝ)) *
        min ((n : ℝ) * shannonEntropyReal P_XY.snd) (∑ k : Fin K, c k) =
      2 * (σSq : ℝ) * ((n : ℝ)⁻¹ *
        min ((n : ℝ) * shannonEntropyReal P_XY.snd) (∑ k : Fin K, c k)) by ring,
    hmin]

end CompositionAndSchedules

end Papers.arxiv_2610_15847

end
