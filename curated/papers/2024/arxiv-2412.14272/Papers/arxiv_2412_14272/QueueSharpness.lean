module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Split Learning in
   Computer Vision for Semantic Segmentation Delay Minimization", arXiv:2412.14272 (v1),
   https://arxiv.org/abs/2412.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14272.SerialHeuristic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shannon-Rate Sharpness and Counterexamples for Serial Queueing (`arXiv:2412.14272`)

Genuine balanced-CNN `EdgeDevice` counterexamples under the Shannon-rate wireless channel (`Table
II`, `Table IV`) for `Lemma 2`, `Appendix A`
(`\label{eq:infInequalityM1}`–`\label{eq:infInequalityM}`), and `Algorithm 1` / `Section IV-C` /
`Table III` of Nikos G. Evgenidis, Nikos A. Mitsiou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis,
and George K. Karagiannidis, *"Split Learning in Computer Vision for Semantic Segmentation Delay
Minimization"* (`arXiv:2412.14272v1`).

Every witness instantiates `unitSNRDevice` on a balanced 2-BM downsampling/upsampling CNN whose
module workloads equal exact `Table II` `branchFlops > 0`, with positive pooling-index bits across
cut `0` and `Table IV` wireless parameters (`pathLossExp = 2.4`).

## Main declarations

- **Lemma 2 & Appendix A Counterexamples (`\label{lem:broken}`, `Eqs. (A.1)–(A.2)`)**:
  `erratum_lem2_shannon_fourth_outcome`, `erratum_lem2_shannon_cascade_no_strict`,
  `erratum_lem2_shannon_boundary_and_eqA1`, and `erratum_appendixA_eqA1_on_C`.
- **Algorithm 1 Iteration & Queue-Order Counterexamples (`Section IV-C`, `Table III`)**:
  `erratum_alg1_exceeds_K_iterations` and `erratum_alg1_order_reversal`.
-/

public section

namespace Papers.arxiv_2412_14272

open Set Real

/-! ### Normalized Service-Time Equivalence and `unitSNRDevice` Helpers -/

section Helpers

private lemma serialCompletion_eq_div_one {K : ℕ} (C Fdev F : Fin K → ℝ) (fMax : ℝ)
    (hF : ∀ k, Fdev k / fMax = F k) :
    ∀ k, serialCompletion C Fdev fMax k = serialCompletion C F 1 k := by
  intro k; rcases K with _ | n
  · exact k.elim0
  · induction k using Fin.induction with
    | zero => rw [serialCompletion_zero, serialCompletion_zero, hF 0, div_one]
    | succ j ih => rw [serialCompletion_succ, serialCompletion_succ, ih, hF j.succ, div_one]

private lemma isQueueBreak_iff_div_one {K : ℕ} (C Fdev F : Fin K → ℝ) (fMax : ℝ)
    (hF : ∀ k, Fdev k / fMax = F k) (k : Fin K) :
    IsQueueBreak C Fdev fMax k ↔ IsQueueBreak C F 1 k := by
  rw [isQueueBreak_def, isQueueBreak_def]
  exact exists_congr fun hk ↦ by
    rw [serialCompletion_eq_div_one C Fdev F fMax hF ⟨k.val - 1, by omega⟩]

private lemma breakSet_eq_div_one {K : ℕ} (C Fdev F : Fin K → ℝ) (fMax : ℝ)
    (hF : ∀ k, Fdev k / fMax = F k) : breakSet C Fdev fMax = breakSet C F 1 := by
  ext k; simp [isQueueBreak_iff_div_one C Fdev F fMax hF k]

/-- Predicate bundling all Table II / Table IV standing properties verified on a balanced-CNN
witness device `dev` at cut `0`: balanced downsampling/upsampling, Table II `branchFlops` matching
positive `workload`, positive pooling-index side-channel bits across cut `0`, `pathLossExp = 2.4`,
`localTxDelay dev 0 1 = d`, and positive `serverWorkload` with `serverWorkload dev 0 / fMax = F`. -/
def IsBalancedUnitDevice {L : ℕ} [NeZero L] (dev : EdgeDevice L) (fMax d F : ℝ) : Prop :=
  dev.arch.hasBalancedSampling ∧
    (∀ l, (dev.arch.modules l).workload = ((dev.arch.modules l).branchFlops : ℝ) ∧
      0 < (dev.arch.modules l).workload) ∧
    0 < dev.arch.indexDataBits dev.pairedUpsample 0 ∧
    dev.wireless.pathLossExp = 2.4 ∧ localTxDelay dev 0 1 = d ∧
    serverWorkload dev 0 / fMax = F ∧ 0 < serverWorkload dev 0

@[simp, grind =] lemma isBalancedUnitDevice_iff {L : ℕ} [NeZero L] (dev : EdgeDevice L)
    (fMax d F : ℝ) :
    IsBalancedUnitDevice dev fMax d F ↔
      dev.arch.hasBalancedSampling ∧
      (∀ l, (dev.arch.modules l).workload = ((dev.arch.modules l).branchFlops : ℝ) ∧
        0 < (dev.arch.modules l).workload) ∧
      0 < dev.arch.indexDataBits dev.pairedUpsample 0 ∧
      dev.wireless.pathLossExp = 2.4 ∧ localTxDelay dev 0 1 = d ∧
      serverWorkload dev 0 / fMax = F ∧ 0 < serverWorkload dev 0 := by rfl

private lemma unitSNRDevice_witness_props {d fMax : ℝ} {m : ℕ} (hd : 1 / 500 ≤ d) (hm : 0 < m)
    {f : ℝ} (hf : 128 * (m : ℝ) / fMax = f) :
    IsBalancedUnitDevice (unitSNRDevice d m hd) fMax d f := by
  have hs := unitSNRDevice_standing_assumptions d hd hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact ⟨hs.1, fun l ↦ ⟨(hs.2.1 l).1, (hs.2.1 l).2.1⟩, hs.2.2.1, hs.2.2.2.1,
    unitSNRDevice_localTxDelay_one d m hd, by rw [unitSNRDevice_serverWorkload]; exact hf,
    by rw [unitSNRDevice_serverWorkload]; positivity⟩

private lemma shannonRate_one_two_lt : shannonRate 1 2 < 5 / 4 := by
  rw [shannonRate_eq_div_log_two, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hlog := Real.log_lt_log (by positivity)
    (by norm_num : (3 / 2 : ℝ) ^ (8 : ℕ) < (2 : ℝ) ^ (5 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [show (1 + 1 / (2 : ℝ)) = 3 / 2 by norm_num]; linarith

private lemma unitSNR_delay_bounds_Ioo_one_two {d b : ℝ} {m : ℕ} (hd : 1 / 500 ≤ d)
    (hb : b ∈ Set.Ioo (1 : ℝ) 2) :
    4 * d / 5 < localTxDelay (unitSNRDevice d m hd) 0 b ∧
      localTxDelay (unitSNRDevice d m hd) 0 b < d := by
  have hpos := unitSNRDevice_txDataBits_pos d m hd
  have hb_pos : (0 : ℝ) < b := by linarith [hb.1]
  have h1 : localTxDelay (unitSNRDevice d m hd) 0 b <
      localTxDelay (unitSNRDevice d m hd) 0 1 :=
    strictAntiOn_localTxDelay _ 0 hpos (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hb_pos) hb.1
  rw [unitSNRDevice_localTxDelay_one] at h1
  have h2 : localTxDelay (unitSNRDevice d m hd) 0 2 <
      localTxDelay (unitSNRDevice d m hd) 0 b :=
    strictAntiOn_localTxDelay _ 0 hpos (Set.mem_Ioi.mpr hb_pos) (Set.mem_Ioi.mpr two_pos) hb.2
  rw [unitSNRDevice_localTxDelay] at h2
  have hdiv : (d - 1 / 1000) / (5 / 4 : ℝ) < (d - 1 / 1000) / shannonRate 1 2 :=
    div_lt_div_of_pos_left (by linarith) (shannonRate_pos zero_lt_one (by norm_num))
      shannonRate_one_two_lt
  exact ⟨by linarith, h1⟩

private lemma unitSNR_heurStep_fMax {n : ℕ} {D F : Fin (n + 1) → ℝ} {M : Fin (n + 1) → ℕ}
    {fMax : ℝ} (hD : ∀ k, 1 / 500 ≤ D k) (hF : ∀ k, 128 * (M k : ℝ) / fMax = F k)
    {S : Finset (Fin (n + 1))} (hS : breakSet D F 1 = S) (hcard : 1 < S.card)
    {p mMin mMax : Fin (n + 1)} (hmMin_mem : mMin ∈ S) (hmMin_le : ∀ x ∈ S, mMin ≤ x)
    (hmMax_mem : mMax ∈ S) (hmMax_ge : ∀ x ∈ S, x ≤ mMax) (hp : p.val + 1 = mMin.val) :
    let devs : Fin (n + 1) → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
    ∃ B' : Fin (n + 1) → ℝ,
      HeurStep devs (fun _ ↦ 0) fMax 1 (fun _ ↦ 1) B' ∧
      B' p ∈ Set.Ioo (0 : ℝ) 1 ∧ B' mMax = 2 - B' p ∧ B' mMax ∈ Set.Ioo (1 : ℝ) 2 ∧
      localTxDelay (devs p) 0 (B' p) = D mMin - F p ∧
      ∀ k, k ≠ p → k ≠ mMax → localTxDelay (devs k) 0 (B' k) = D k := by
  intro devs
  have hC0 : (fun k ↦ localTxDelay (devs k) 0 1) = D :=
    funext fun k ↦ unitSNRDevice_localTxDelay_one _ _ _
  have hFdiv : ∀ k, serverWorkload (devs k) 0 / fMax = F k := fun k ↦ by
    dsimp [devs]; rw [unitSNRDevice_serverWorkload]; exact hF k
  have hBS : breakSet (fun k ↦ localTxDelay (devs k) 0 1)
      (fun k ↦ serverWorkload (devs k) 0) fMax = S := by
    rw [breakSet_eq_div_one _ _ F fMax hFdiv, hC0, hS]
  have hgt : 1 < (breakSet (fun k ↦ localTxDelay (devs k) 0 1)
      (fun k ↦ serverWorkload (devs k) 0) fMax).card := by rwa [hBS]
  obtain ⟨B', hstep⟩ := heurStep_exists devs (fun _ ↦ 0) fMax le_rfl
    (fun k ↦ unitSNRDevice_txDataBits_pos (D k) (M k) (hD k)) (fun _ ↦ zero_lt_one) hgt
  have hstep' := hstep; rw [heurStep_def] at hstep'; dsimp only at hstep'
  rcases hstep' with ⟨_, _, _, hne, p', hp', hBp', hCp', hBmMax', hBother'⟩
  have hmin_eq : (breakSet (fun k ↦ localTxDelay (devs k) 0 1)
      (fun k ↦ serverWorkload (devs k) 0) fMax).min' hne = mMin :=
    le_antisymm (Finset.min'_le _ mMin (by rwa [hBS]))
      (Finset.le_min' _ _ _ fun x hx ↦ hmMin_le x (by rwa [hBS] at hx))
  have hmax_eq : (breakSet (fun k ↦ localTxDelay (devs k) 0 1)
      (fun k ↦ serverWorkload (devs k) 0) fMax).max' hne = mMax :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ hmMax_ge x (by rwa [hBS] at hx))
      (Finset.le_max' _ mMax (by rwa [hBS]))
  have hp_eq : p' = p := Fin.ext (by rw [hmin_eq] at hp'; omega)
  subst p'; rw [hmin_eq] at hCp'; rw [hmax_eq] at hBmMax' hBother'
  refine ⟨B', hstep, hBp', by linarith, ⟨by linarith [hBp'.2], by linarith [hBp'.1]⟩,
    ?_, fun k hk1 hk2 ↦ ?_⟩
  · rw [hCp', congrFun hC0 mMin, hFdiv p]
  · rw [hBother' k hk1 hk2, congrFun hC0 k]

private lemma unitSNR_heurStep_setup {n : ℕ} {D F : Fin (n + 1) → ℝ} (M : Fin (n + 1) → ℕ)
    (fMax : ℝ) (hD : ∀ k, 1 / 500 ≤ D k) (hM : ∀ k, 0 < M k)
    (hFM : ∀ k, 128 * (M k : ℝ) / fMax = F k) (hStrict : ∀ i : Fin n, D i.castSucc < D i.succ)
    {S : Finset (Fin (n + 1))} (hS : breakSet D F 1 = S) (hcard : 1 < S.card)
    {p mMin mMax : Fin (n + 1)} (hmMin_mem : mMin ∈ S) (hmMin_le : ∀ x ∈ S, mMin ≤ x)
    (hmMax_mem : mMax ∈ S) (hmMax_ge : ∀ x ∈ S, x ≤ mMax) (hp : p.val + 1 = mMin.val) :
    let devs : Fin (n + 1) → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
    ∃ B' : Fin (n + 1) → ℝ,
      let C₀ := fun k ↦ localTxDelay (devs k) 0 1
      let Fdev := fun k ↦ serverWorkload (devs k) 0
      (∀ k, IsBalancedUnitDevice (devs k) fMax (D k) (F k)) ∧
      C₀ = D ∧ (∀ k, Fdev k / fMax = F k) ∧ StrictMono C₀ ∧
      IsBrokenQueue C₀ Fdev fMax (S.card + 1) S ∧
      HeurStep devs (fun _ ↦ 0) fMax 1 (fun _ ↦ 1) B' ∧
      B' p ∈ Set.Ioo (0 : ℝ) 1 ∧ B' mMax = 2 - B' p ∧ B' mMax ∈ Set.Ioo (1 : ℝ) 2 ∧
      localTxDelay (devs p) 0 (B' p) = D mMin - F p ∧
      ∀ k, k ≠ p → k ≠ mMax → localTxDelay (devs k) 0 (B' k) = D k := by
  intro devs
  have hC0 : (fun k ↦ localTxDelay (devs k) 0 1) = D :=
    funext fun k ↦ unitSNRDevice_localTxDelay_one _ _ _
  have hFdiv : ∀ k, serverWorkload (devs k) 0 / fMax = F k := fun k ↦ by
    dsimp [devs]; rw [unitSNRDevice_serverWorkload]; exact hFM k
  obtain ⟨B', hstep, hBp, hBmMax, hBmMaxIoo, hCp, hCoth⟩ := unitSNR_heurStep_fMax hD hFM hS hcard
    hmMin_mem hmMin_le hmMax_mem hmMax_ge hp
  refine ⟨B', fun k ↦ unitSNRDevice_witness_props (hD k) (hM k) (hFM k), hC0, hFdiv, ?_, ?_,
    hstep, hBp, hBmMax, hBmMaxIoo, hCp, hCoth⟩
  · rw [hC0]; exact Fin.strictMono_iff_lt_succ.mpr hStrict
  · rw [isBrokenQueue_iff, breakSet_eq_div_one _ _ F fMax hFdiv, hC0, hS]; exact ⟨rfl, rfl⟩

end Helpers

/-! ### Lemma 2 and Appendix A Counterexamples (`\label{lem:broken}`, `Eqs. (A.1)–(A.2)`) -/

section Lemma2AndAppendixACounterexamples

/-- **Fourth-Outcome & Cardinality Counterexample**: on `K = 6` balanced-CNN
`EdgeDevice`s (`D = ![1/2, 1, 3/2, 4, 20, 41/2]`, `F / fMax = ![1, 1, 1, 1, 5, 1]`, `fMax = 128`,
`B₀ = 1`) satisfying `StrictMono C₀`, `IsBrokenQueue C₀ Fdev 128 3 {3, 4}`, and Appendix A's
explicit inequality `C₀ 5 < serialCompletion C₀ Fdev 128 4`, a Shannon-rate `HeurStep` achieves
`I'_5 < I_5` yet lands in `breakSet C' Fdev 128 = {2, 4} = reallocatedM4 {3, 4} 2 3 ∉ {ℳ₁, ℳ₂, ℳ₃}`,
while `|ℳ₁| = 1 ≠ 3 - 3`. -/
theorem erratum_lem2_shannon_fourth_outcome :
    let D : Fin 6 → ℝ := ![1 / 2, 1, 3 / 2, 4, 20, 41 / 2]
    let F : Fin 6 → ℝ := ![1, 1, 1, 1, 5, 1]
    ∃ (devs : Fin 6 → EdgeDevice 2) (B' : Fin 6 → ℝ),
      let C₀ := fun k ↦ localTxDelay (devs k) 0 1
      let C' := fun k ↦ localTxDelay (devs k) 0 (B' k)
      let Fdev := fun k ↦ serverWorkload (devs k) 0
      (∀ k, IsBalancedUnitDevice (devs k) 128 (D k) (F k)) ∧
      StrictMono C₀ ∧ IsBrokenQueue C₀ Fdev 128 3 {3, 4} ∧
      C₀ 5 < serialCompletion C₀ Fdev 128 4 ∧
      HeurStep devs (fun _ ↦ 0) 128 1 (fun _ ↦ 1) B' ∧
      serialCompletion C' Fdev 128 5 < serialCompletion C₀ Fdev 128 5 ∧
      breakSet C' Fdev 128 = reallocatedM4 {3, 4} 2 3 ∧
      breakSet C' Fdev 128 ∉ ({reallocatedM1 {3, 4} 2 3 4, reallocatedM2 {3, 4} 2 3 4 5,
        reallocatedM3 {3, 4} 2 3 5} : Set (Finset (Fin 6))) ∧
      (reallocatedM1 ({3, 4} : Finset (Fin 6)) 2 3 4).card = 1 ∧
      (reallocatedM1 ({3, 4} : Finset (Fin 6)) 2 3 4).card ≠ 3 - 3 := by
  intro D F
  let M : Fin 6 → ℕ := ![1, 1, 1, 1, 5, 1]
  have hD : ∀ k, 1 / 500 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hS : breakSet D F 1 = {3, 4} := by
    rw [Finset.ext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, mem_breakSet,
      isQueueBreak_zero, isQueueBreak_succ_iff, Fin.castSucc_succ, Fin.castSucc_zero,
      serialCompletion_succ, serialCompletion_zero, Finset.mem_insert, Finset.mem_singleton]
    norm_num [D, F]
  obtain ⟨B', hprops, hC0, hFdiv, hStrict, hBroken, hstep, _, _, hB'4, hC'2, hC'oth⟩ :=
    unitSNR_heurStep_setup M 128 hD (fun k ↦ by fin_cases k <;> decide)
      (fun k ↦ by fin_cases k <;> norm_num [M, F])
      (fun i ↦ by fin_cases i <;> norm_num [D]) hS (by decide)
      (p := 2) (mMin := 3) (mMax := 4) (by decide) (by decide) (by decide) (by decide) rfl
  obtain ⟨hC'4_gt0, hC'4_lt0⟩ := unitSNR_delay_bounds_Ioo_one_two (m := M 4) (hD 4) hB'4
  have hD4 : D 4 = 20 := by norm_num [D]
  let devs : Fin 6 → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  let C' := fun k ↦ localTxDelay (devs k) 0 (B' k)
  have hC'4_gt : 16 < C' 4 := by dsimp [C', devs]; linarith
  have hC'4_lt : C' 4 < 20 := by dsimp [C', devs]; linarith
  have hC'0 : C' 0 = 1 / 2 := by dsimp [C']; rw [hC'oth 0 (by decide) (by decide)]; rfl
  have hC'1 : C' 1 = 1 := by dsimp [C']; rw [hC'oth 1 (by decide) (by decide)]; rfl
  have hC'2_val : C' 2 = 3 := by dsimp [C']; rw [hC'2]; norm_num [D, F]
  have hC'3 : C' 3 = 4 := by dsimp [C']; rw [hC'oth 3 (by decide) (by decide)]; rfl
  have hC'5 : C' 5 = 41 / 2 := by dsimp [C']; rw [hC'oth 5 (by decide) (by decide)]; rfl
  have hI0_4 : serialCompletion D F 1 4 = 25 := by
    rw [show (4 : Fin 6) = (0 : Fin 2).succ.succ.succ.succ from rfl]
    simp only [serialCompletion_succ, Fin.castSucc_succ, Fin.castSucc_zero, serialCompletion_zero]
    norm_num [D, F]
  have hI0_5 : serialCompletion D F 1 5 = 26 := by
    rw [show (5 : Fin 6) = (4 : Fin 5).succ from rfl, serialCompletion_succ,
      show (4 : Fin 5).castSucc = (4 : Fin 6) from rfl, hI0_4]
    norm_num [D, F]
  have hI'0 : serialCompletion C' F 1 0 = 3 / 2 := by
    rw [serialCompletion_zero, hC'0]; norm_num [F]
  have hI'1 : serialCompletion C' F 1 1 = 5 / 2 := by
    rw [show (1 : Fin 6) = (0 : Fin 5).succ from rfl, serialCompletion_succ, Fin.castSucc_zero,
      hI'0, show (0 : Fin 5).succ = (1 : Fin 6) from rfl, hC'1]; norm_num [F]
  have hI'2 : serialCompletion C' F 1 2 = 4 := by
    rw [show (2 : Fin 6) = (1 : Fin 5).succ from rfl, serialCompletion_succ,
      show (1 : Fin 5).castSucc = (1 : Fin 6) from rfl, hI'1,
      show (1 : Fin 5).succ = (2 : Fin 6) from rfl, hC'2_val]; norm_num [F]
  have hI'3 : serialCompletion C' F 1 3 = 5 := by
    rw [show (3 : Fin 6) = (2 : Fin 5).succ from rfl, serialCompletion_succ,
      show (2 : Fin 5).castSucc = (2 : Fin 6) from rfl, hI'2,
      show (2 : Fin 5).succ = (3 : Fin 6) from rfl, hC'3]; norm_num [F]
  have hI'4 : serialCompletion C' F 1 4 = C' 4 + 5 := by
    rw [show (4 : Fin 6) = (3 : Fin 5).succ from rfl, serialCompletion_succ,
      show (3 : Fin 5).castSucc = (3 : Fin 6) from rfl, hI'3,
      show (3 : Fin 5).succ = (4 : Fin 6) from rfl, max_eq_right (by linarith)]; norm_num [F]
  have hI'5 : serialCompletion C' F 1 5 = C' 4 + 6 := by
    rw [show (5 : Fin 6) = (4 : Fin 5).succ from rfl, serialCompletion_succ,
      show (4 : Fin 5).castSucc = (4 : Fin 6) from rfl, hI'4,
      show (4 : Fin 5).succ = (5 : Fin 6) from rfl, hC'5, max_eq_left (by linarith)]
    norm_num [F]; ring
  have hℳ' : breakSet C' F 1 = {2, 4} := by
    ext k; rw [mem_breakSet, isQueueBreak_def, Finset.mem_insert, Finset.mem_singleton]
    fin_cases k
    · exact ⟨fun ⟨h, _⟩ ↦ absurd h (by decide), fun h ↦ by simp at h⟩
    · refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun h ↦ by simp at h⟩
      change serialCompletion C' F 1 0 < C' 1 at hlt; rw [hI'0, hC'1] at hlt; linarith
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, by
        change serialCompletion C' F 1 1 < C' 2; rw [hI'1, hC'2_val]; norm_num⟩⟩
    · refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun h ↦ by simp at h⟩
      change serialCompletion C' F 1 2 < C' 3 at hlt; rw [hI'2, hC'3] at hlt; linarith
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨by decide, by
        change serialCompletion C' F 1 3 < C' 4; rw [hI'3]; linarith⟩⟩
    · refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun h ↦ by simp at h⟩
      change serialCompletion C' F 1 4 < C' 5 at hlt; rw [hI'4, hC'5] at hlt; linarith
  have hcard1 : (reallocatedM1 ({3, 4} : Finset (Fin 6)) 2 3 4).card = 1 := by
    rw [reallocatedM1_def]; decide
  refine ⟨devs, B', hprops, hStrict, hBroken, ?_, hstep, ?_, ?_, ?_, hcard1, by omega⟩
  · rw [serialCompletion_eq_div_one _ _ F 128 hFdiv, hC0, hI0_4]; norm_num [D]
  · rw [serialCompletion_eq_div_one _ _ F 128 hFdiv,
      serialCompletion_eq_div_one _ _ F 128 hFdiv, hC0, hI'5, hI0_5]
    linarith
  · rw [breakSet_eq_div_one _ _ F 128 hFdiv, hℳ', reallocatedM4_def]; decide
  · rw [breakSet_eq_div_one _ _ F 128 hFdiv, hℳ']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reallocatedM1_def,
      reallocatedM2_def, reallocatedM3_def]; decide

/-- **Cascading-Break & No-Strict-Improvement Counterexample (`\label{lem:broken}`, `Eq. (A.2)`)**:
on `K = 6` balanced-CNN `EdgeDevice`s (`D = ![1/2, 1, 4, 10, 14, 16]`,
`F / fMax = ![1, 1, 1, 5, 1, 1]`, `fMax = 128`, `B₀ = 1`) satisfying `StrictMono C₀`,
`IsBrokenQueue C₀ Fdev 128 3 {2, 3}`, and Appendix A's explicit inequality
`C₀ 4 < serialCompletion C₀ Fdev 128 3`, a Shannon-rate `HeurStep` spawns a cascading break at
`5 = max ℳ + 2` and leaves total delay unchanged (`I'_5 = 17 = I_5`). -/
theorem erratum_lem2_shannon_cascade_no_strict :
    let D : Fin 6 → ℝ := ![1 / 2, 1, 4, 10, 14, 16]
    let F : Fin 6 → ℝ := ![1, 1, 1, 5, 1, 1]
    ∃ (devs : Fin 6 → EdgeDevice 2) (B' : Fin 6 → ℝ),
      let C₀ := fun k ↦ localTxDelay (devs k) 0 1
      let C' := fun k ↦ localTxDelay (devs k) 0 (B' k)
      let Fdev := fun k ↦ serverWorkload (devs k) 0
      (∀ k, IsBalancedUnitDevice (devs k) 128 (D k) (F k)) ∧
      StrictMono C₀ ∧ IsBrokenQueue C₀ Fdev 128 3 {2, 3} ∧
      C₀ 4 < serialCompletion C₀ Fdev 128 3 ∧
      HeurStep devs (fun _ ↦ 0) 128 1 (fun _ ↦ 1) B' ∧
      (5 : Fin 6) ∈ breakSet C' Fdev 128 ∧
      serialCompletion C' Fdev 128 5 = serialCompletion C₀ Fdev 128 5 := by
  intro D F
  let M : Fin 6 → ℕ := ![1, 1, 1, 5, 1, 1]
  have hD : ∀ k, 1 / 500 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hS : breakSet D F 1 = {2, 3} := by
    rw [Finset.ext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, mem_breakSet,
      isQueueBreak_zero, isQueueBreak_succ_iff, Fin.castSucc_succ, Fin.castSucc_zero,
      serialCompletion_succ, serialCompletion_zero, Finset.mem_insert, Finset.mem_singleton]
    norm_num [D, F]
  obtain ⟨B', hprops, hC0, hFdiv, hStrict, hBroken, hstep, _, _, hB'3, hC'1, hC'oth⟩ :=
    unitSNR_heurStep_setup M 128 hD (fun k ↦ by fin_cases k <;> decide)
      (fun k ↦ by fin_cases k <;> norm_num [M, F])
      (fun i ↦ by fin_cases i <;> norm_num [D]) hS (by decide)
      (p := 1) (mMin := 2) (mMax := 3) (by decide) (by decide) (by decide) (by decide) rfl
  obtain ⟨hC'3_gt0, hC'3_lt0⟩ := unitSNR_delay_bounds_Ioo_one_two (m := M 3) (hD 3) hB'3
  have hD3 : D 3 = 10 := by norm_num [D]
  let devs : Fin 6 → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  let C' := fun k ↦ localTxDelay (devs k) 0 (B' k)
  have hC'3_gt : 8 < C' 3 := by dsimp [C', devs]; linarith
  have hC'3_lt : C' 3 < 10 := by dsimp [C', devs]; linarith
  have hC'0 : C' 0 = 1 / 2 := by dsimp [C']; rw [hC'oth 0 (by decide) (by decide)]; rfl
  have hC'1_val : C' 1 = 3 := by dsimp [C']; rw [hC'1]; norm_num [D, F]
  have hC'2 : C' 2 = 4 := by dsimp [C']; rw [hC'oth 2 (by decide) (by decide)]; rfl
  have hC'4 : C' 4 = 14 := by dsimp [C']; rw [hC'oth 4 (by decide) (by decide)]; rfl
  have hC'5 : C' 5 = 16 := by dsimp [C']; rw [hC'oth 5 (by decide) (by decide)]; rfl
  have hI'0 : serialCompletion C' F 1 0 = 3 / 2 := by
    rw [serialCompletion_zero, hC'0]; norm_num [F]
  have hI'1 : serialCompletion C' F 1 1 = 4 := by
    rw [show (1 : Fin 6) = (0 : Fin 5).succ from rfl, serialCompletion_succ, Fin.castSucc_zero,
      hI'0, show (0 : Fin 5).succ = (1 : Fin 6) from rfl, hC'1_val]; norm_num [F]
  have hI'2 : serialCompletion C' F 1 2 = 5 := by
    rw [show (2 : Fin 6) = (1 : Fin 5).succ from rfl, serialCompletion_succ,
      show (1 : Fin 5).castSucc = (1 : Fin 6) from rfl, hI'1,
      show (1 : Fin 5).succ = (2 : Fin 6) from rfl, hC'2]; norm_num [F]
  have hI'3 : serialCompletion C' F 1 3 = C' 3 + 5 := by
    rw [show (3 : Fin 6) = (2 : Fin 5).succ from rfl, serialCompletion_succ,
      show (2 : Fin 5).castSucc = (2 : Fin 6) from rfl, hI'2,
      show (2 : Fin 5).succ = (3 : Fin 6) from rfl, max_eq_right (by linarith)]; norm_num [F]
  have hI'4_lt : serialCompletion C' F 1 4 < 16 := by
    rw [show (4 : Fin 6) = (3 : Fin 5).succ from rfl, serialCompletion_succ,
      show (3 : Fin 5).castSucc = (3 : Fin 6) from rfl, hI'3,
      show (3 : Fin 5).succ = (4 : Fin 6) from rfl, hC'4]
    have hm : max (C' 3 + 5) 14 < 15 := max_lt (by linarith) (by norm_num)
    norm_num [F]; linarith
  have hI'5 : serialCompletion C' F 1 5 = 17 := by
    rw [show (5 : Fin 6) = (4 : Fin 5).succ from rfl, serialCompletion_succ,
      show (4 : Fin 5).castSucc = (4 : Fin 6) from rfl,
      show (4 : Fin 5).succ = (5 : Fin 6) from rfl, hC'5, max_eq_right hI'4_lt.le]
    norm_num [F]
  have hI0_3 : serialCompletion D F 1 3 = 15 := by
    rw [show (3 : Fin 6) = (0 : Fin 3).succ.succ.succ from rfl]
    simp only [serialCompletion_succ, Fin.castSucc_succ, Fin.castSucc_zero, serialCompletion_zero]
    norm_num [D, F]
  have hI0_5 : serialCompletion D F 1 5 = 17 := by
    rw [show (5 : Fin 6) = (0 : Fin 1).succ.succ.succ.succ.succ from rfl]
    simp only [serialCompletion_succ, Fin.castSucc_succ, Fin.castSucc_zero, serialCompletion_zero]
    norm_num [D, F]
  refine ⟨devs, B', hprops, hStrict, hBroken, ?_, hstep, ?_, ?_⟩
  · rw [serialCompletion_eq_div_one _ _ F 128 hFdiv, hC0, hI0_3]; norm_num [D]
  · rw [breakSet_eq_div_one _ _ F 128 hFdiv, show (5 : Fin 6) = (4 : Fin 5).succ from rfl,
      mem_breakSet, isQueueBreak_succ_iff, show (4 : Fin 5).castSucc = (4 : Fin 6) from rfl,
      show (4 : Fin 5).succ = (5 : Fin 6) from rfl]
    change serialCompletion C' F 1 4 < C' 5; rw [hC'5]; exact hI'4_lt
  · rw [serialCompletion_eq_div_one _ _ F 128 hFdiv,
      serialCompletion_eq_div_one _ _ F 128 hFdiv, hC0, hI'5, hI0_5]

/-- **Boundary-Index Discrepancy**: on `K = 3` balanced-CNN `EdgeDevice`s
(`D = ![1/2, 2, 4]`, `F / fMax = ![1, 1, 1]`, `fMax = 128`, `B₀ = 1`) with `StrictMono C₀` and
`IsBrokenQueue C₀ Fdev 128 3 {1, 2}`, `min ℳ = 1` (`p = 0 ∉ breakSet C' Fdev 128`) and
`max ℳ = Fin.last 2` (`max ℳ + 1` out of bounds), yet `HeurStep` achieves `I'_2 < I_2`. -/
theorem erratum_lem2_shannon_boundary_and_eqA1 :
    let D : Fin 3 → ℝ := ![1 / 2, 2, 4]
    let F : Fin 3 → ℝ := ![1, 1, 1]
    ∃ (devs : Fin 3 → EdgeDevice 2) (B' : Fin 3 → ℝ),
      let C₀ := fun k ↦ localTxDelay (devs k) 0 1
      let C' := fun k ↦ localTxDelay (devs k) 0 (B' k)
      let Fdev := fun k ↦ serverWorkload (devs k) 0
      (∀ k, IsBalancedUnitDevice (devs k) 128 (D k) (F k)) ∧
      StrictMono C₀ ∧ IsBrokenQueue C₀ Fdev 128 3 {1, 2} ∧
      (∃ hne : (breakSet C₀ Fdev 128).Nonempty,
        (breakSet C₀ Fdev 128).min' hne = 1 ∧ (breakSet C₀ Fdev 128).max' hne = Fin.last 2 ∧
        ¬ ∃ k : Fin 3, k.val = ((breakSet C₀ Fdev 128).max' hne).val + 1) ∧
      HeurStep devs (fun _ ↦ 0) 128 1 (fun _ ↦ 1) B' ∧
      (0 : Fin 3) ∉ breakSet C' Fdev 128 ∧
      serialCompletion C' Fdev 128 2 < serialCompletion C₀ Fdev 128 2 := by
  intro D F
  let M : Fin 3 → ℕ := ![1, 1, 1]
  have hD : ∀ k, 1 / 500 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hS : breakSet D F 1 = {1, 2} := by
    rw [Finset.ext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, mem_breakSet,
      isQueueBreak_zero, isQueueBreak_succ_iff, Fin.castSucc_succ, Fin.castSucc_zero,
      serialCompletion_succ, serialCompletion_zero, Finset.mem_insert, Finset.mem_singleton]
    norm_num [D, F]
  obtain ⟨B', hprops, hC0, hFdiv, hStrict, hBroken, hstep, _, _, hB'2, hC'0, hC'oth⟩ :=
    unitSNR_heurStep_setup M 128 hD (fun k ↦ by fin_cases k <;> decide)
      (fun k ↦ by fin_cases k <;> norm_num [M, F])
      (fun i ↦ by fin_cases i <;> norm_num [D]) hS (by decide)
      (p := 0) (mMin := 1) (mMax := 2) (by decide) (by decide) (by decide) (by decide) rfl
  obtain ⟨_, hC'2_lt0⟩ := unitSNR_delay_bounds_Ioo_one_two (m := M 2) (hD 2) hB'2
  have hD2 : D 2 = 4 := by norm_num [D]
  let devs : Fin 3 → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  let C'b := fun k ↦ localTxDelay (devs k) 0 (B' k)
  have hC'2_lt : C'b 2 < 4 := by dsimp [C'b, devs]; linarith
  have hC'0_val : C'b 0 = 1 := by dsimp [C'b]; rw [hC'0]; norm_num [D, F]
  have hC'1_val : C'b 1 = 2 := by dsimp [C'b]; rw [hC'oth 1 (by decide) (by decide)]; rfl
  have hbI0 : serialCompletion C'b F 1 0 = 2 := by
    rw [serialCompletion_zero, hC'0_val]; norm_num [F]
  have hbI1 : serialCompletion C'b F 1 1 = 3 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, serialCompletion_succ, Fin.castSucc_zero,
      hbI0, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hC'1_val]; norm_num [F]
  have hbI2 : serialCompletion C'b F 1 2 < 5 := by
    have hF2 : F 2 / 1 = 1 := by norm_num [F]
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, serialCompletion_succ,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hbI1,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl, hF2]
    linarith [max_lt (by norm_num : (3 : ℝ) < 4) hC'2_lt]
  have hbI0_2 : serialCompletion D F 1 2 = 5 := by
    rw [show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl]
    simp only [serialCompletion_succ, Fin.castSucc_succ, Fin.castSucc_zero, serialCompletion_zero]
    norm_num [D, F]
  have hBS : breakSet (fun k ↦ localTxDelay (devs k) 0 1)
      (fun k ↦ serverWorkload (devs k) 0) 128 = breakSet D F 1 := by
    rw [breakSet_eq_div_one _ _ F 128 hFdiv, hC0]
  have hne : (breakSet D F 1).Nonempty := by rw [hS]; decide
  have hmin : (breakSet D F 1).min' hne = 1 :=
    le_antisymm (Finset.min'_le _ 1 (by rw [hS]; decide))
      (Finset.le_min' _ _ _ fun x hx ↦ by rw [hS] at hx; fin_cases x <;> simp_all)
  have hmax : (breakSet D F 1).max' hne = Fin.last 2 :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ 2 (by rw [hS]; decide))
  refine ⟨devs, B', hprops, hStrict, hBroken, ?_, hstep, zero_notMem_breakSet _ _ _, ?_⟩
  · rw [hBS]; exact ⟨hne, hmin, hmax, fun ⟨k, hk⟩ ↦ by
      rw [hmax, Fin.val_last] at hk; have := k.isLt; omega⟩
  · rw [serialCompletion_eq_div_one _ _ F 128 hFdiv,
      serialCompletion_eq_div_one _ _ F 128 hFdiv, hC0, hbI0_2]
    exact hbI2

/-- **Discrepancy in Step 3 of Appendix A**: on `K = 5` balanced-CNN
`EdgeDevice`s (`D = ![1/2, 1, 4, 6, 13/2]`, `F / fMax = ![1, 1, 1, 1, 1]`, `fMax = 128`, `B₀ = 1`)
with `StrictMono C₀` and `ℳ = {2, 3}` (`max ℳ₁ = p = 1`), the third equality in `(A.1)` fails on
the original arrival vector `C₀` (`C₀ 1 + ∑_{k ≥ 1} F_k / fMax = 5 ≠ 7`) and holds instead on the
reallocated arrival vector `C'` (`C' 1 + ∑_{k ≥ 1} F_k / fMax = 7`). -/
theorem erratum_appendixA_eqA1_on_C :
    let D : Fin 5 → ℝ := ![1 / 2, 1, 4, 6, 13 / 2]
    let F : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
    ∃ (devs : Fin 5 → EdgeDevice 2) (B' : Fin 5 → ℝ),
      let C₀ := fun k ↦ localTxDelay (devs k) 0 1
      let C' := fun k ↦ localTxDelay (devs k) 0 (B' k)
      let Fdev := fun k ↦ serverWorkload (devs k) 0
      (∀ k, IsBalancedUnitDevice (devs k) 128 (D k) (F k)) ∧
      StrictMono C₀ ∧ IsBrokenQueue C₀ Fdev 128 3 {2, 3} ∧
      HeurStep devs (fun _ ↦ 0) 128 1 (fun _ ↦ 1) B' ∧
      C₀ 1 + ∑ k ∈ Finset.Ici (1 : Fin 5), Fdev k / 128 ≠
        serialCompletion C₀ Fdev 128 2 + ∑ k ∈ Finset.Ici (3 : Fin 5), Fdev k / 128 ∧
      C' 1 + ∑ k ∈ Finset.Ici (1 : Fin 5), Fdev k / 128 =
        serialCompletion C₀ Fdev 128 2 + ∑ k ∈ Finset.Ici (3 : Fin 5), Fdev k / 128 := by
  intro D F
  let M : Fin 5 → ℕ := ![1, 1, 1, 1, 1]
  have hD : ∀ k, 1 / 500 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hS : breakSet D F 1 = {2, 3} := by
    rw [Finset.ext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, mem_breakSet,
      isQueueBreak_zero, isQueueBreak_succ_iff, Fin.castSucc_succ, Fin.castSucc_zero,
      serialCompletion_succ, serialCompletion_zero, Finset.mem_insert, Finset.mem_singleton]
    norm_num [D, F]
  obtain ⟨B', hprops, hC0, hFdiv, hStrict, hBroken, hstep, _, _, _, hC'1, _⟩ :=
    unitSNR_heurStep_setup M 128 hD (fun k ↦ by fin_cases k <;> decide)
      (fun k ↦ by fin_cases k <;> norm_num [M, F])
      (fun i ↦ by fin_cases i <;> norm_num [D]) hS (by decide)
      (p := 1) (mMin := 2) (mMax := 3) (by decide) (by decide) (by decide) (by decide) rfl
  have hI0_2 : serialCompletion D F 1 2 = 5 := by
    rw [show (2 : Fin 5) = (0 : Fin 3).succ.succ from rfl]
    simp only [serialCompletion_succ, Fin.castSucc_succ, Fin.castSucc_zero, serialCompletion_zero]
    norm_num [D, F]
  have hsum1 : ∑ k ∈ Finset.Ici (1 : Fin 5), serverWorkload (unitSNRDevice (D k) (M k) (hD k)) 0 /
      128 = 4 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hFdiv k,
      show Finset.Ici (1 : Fin 5) = {1, 2, 3, 4} by decide]
    norm_num [F]
  have hsum3 : ∑ k ∈ Finset.Ici (3 : Fin 5), serverWorkload (unitSNRDevice (D k) (M k) (hD k)) 0 /
      128 = 2 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hFdiv k, show Finset.Ici (3 : Fin 5) = {3, 4} by decide]
    norm_num [F]
  refine ⟨fun k ↦ unitSNRDevice (D k) (M k) (hD k), B', hprops, hStrict, hBroken, hstep, ?_, ?_⟩
  · rw [serialCompletion_eq_div_one _ _ F 128 hFdiv, hC0, hI0_2, hsum1, hsum3]; norm_num [D]
  · rw [serialCompletion_eq_div_one _ _ F 128 hFdiv, hC0, hI0_2, hsum1, hsum3]
    dsimp only at hC'1 ⊢; rw [hC'1]; norm_num [D, F]

end Lemma2AndAppendixACounterexamples

/-! ### Algorithm 1 Iteration and Queue-Order Counterexamples (`Section IV-C`, `Table III`) -/

section Alg1Counterexamples

private lemma shannonRate_one_lt_inv_log_two {B : ℝ} (hB : 0 < B) :
    shannonRate 1 B < (Real.log 2)⁻¹ := by
  rw [shannonRate_eq_div_log_two, div_lt_iff₀ (Real.log_pos (by norm_num)),
    inv_mul_cancel₀ (Real.log_pos (by norm_num)).ne']
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / B) (by simp [hB.ne'])
  have hmul := mul_lt_mul_of_pos_left hlog hB
  have hrhs : B * (1 + 1 / B - 1) = 1 := by field_simp [hB.ne']; ring
  linarith

private lemma cex7_breakSet_eq {D F : Fin 7 → ℝ} {M : Fin 7 → ℕ}
    (hD : ∀ k, 1 / 500 ≤ D k) (hFM : ∀ k, 128 * (M k : ℝ) / 512 = F k)
    (hD6 : D 6 = 26) {B C : Fin 7 → ℝ} (hB6 : 0 < B 6)
    (hC : ∀ k : Fin 7, k ≠ 6 → localTxDelay (unitSNRDevice (D k) (M k) (hD k)) 0 (B k) = C k)
    (hI5 : serialCompletion C F 1 5 < 18) {S : Finset (Fin 7)}
    (hS : ∀ k : Fin 7, k ≠ 6 → (IsQueueBreak C F 1 k ↔ k ∈ S)) (h6 : 6 ∈ S) :
    breakSet (fun k ↦ localTxDelay (unitSNRDevice (D k) (M k) (hD k)) 0 (B k))
      (fun k ↦ serverWorkload (unitSNRDevice (D k) (M k) (hD k)) 0) 512 = S := by
  let devs := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  let CB := fun k ↦ localTxDelay (devs k) 0 (B k)
  have hFdiv : ∀ k, serverWorkload (devs k) 0 / 512 = F k := fun k ↦ by
    dsimp [devs]; rw [unitSNRDevice_serverWorkload]; exact hFM k
  rw [breakSet_eq_div_one CB _ F 512 hFdiv]
  have hC6_gt : 18 < CB 6 := by
    dsimp only [CB, devs]; rw [unitSNRDevice_localTxDelay, hD6]
    have hlt_div : 18 < (26 - 1 / 1000) / shannonRate 1 (B 6) := by
      rw [lt_div_iff₀ (shannonRate_pos zero_lt_one hB6)]
      have hmul := mul_lt_mul_of_pos_left (shannonRate_one_lt_inv_log_two hB6)
        (by norm_num : (0 : ℝ) < 18)
      have hinv : 18 * (Real.log 2)⁻¹ < 26 - 1 / 1000 := by
        rw [mul_inv_lt_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9]
      linarith
    linarith
  have hI_eq : ∀ k ≤ (5 : Fin 7), serialCompletion CB F 1 k = serialCompletion C F 1 k :=
    serialCompletion_eq_of_eq_le (fun i hi ↦ hC i (by omega)) (fun _ _ ↦ rfl)
  ext k; rw [mem_breakSet]
  by_cases hk6 : k = 6
  · subst hk6; simp only [h6, iff_true, isQueueBreak_def]
    refine ⟨by decide, ?_⟩
    change serialCompletion CB F 1 5 < CB 6; rw [hI_eq 5 le_rfl]; exact hI5.trans hC6_gt
  · rw [← hS k hk6, isQueueBreak_def, isQueueBreak_def]
    have hk5 : k.val ≤ 5 := by have := k.isLt; have : k.val ≠ 6 := fun h ↦ hk6 (Fin.ext h); omega
    have hCBk : CB k = C k := hC k hk6
    constructor <;> rintro ⟨hpos, hlt⟩ <;> refine ⟨hpos, ?_⟩
    · rwa [← hI_eq ⟨k.val - 1, by omega⟩ (Fin.le_def.mpr (by change k.val - 1 ≤ 5; omega)),
        ← hCBk]
    · rwa [hI_eq ⟨k.val - 1, by omega⟩ (Fin.le_def.mpr (by change k.val - 1 ≤ 5; omega)), hCBk]

private lemma cex7_step_advance {D F : Fin 7 → ℝ} {M : Fin 7 → ℕ}
    (hD : ∀ k, 1 / 500 ≤ D k) (hFM : ∀ k, 128 * (M k : ℝ) / 512 = F k)
    (hD6 : D 6 = 26) {B C C' : Fin 7 → ℝ} (hB : ∀ k, 0 < B k)
    (hC : ∀ k : Fin 7, k ≠ 6 → localTxDelay (unitSNRDevice (D k) (M k) (hD k)) 0 (B k) = C k)
    (hI5 : serialCompletion C F 1 5 < 18) (S : Finset (Fin 7))
    (hS : ∀ k : Fin 7, k ≠ 6 → (IsQueueBreak C F 1 k ↔ k ∈ S))
    (h6 : 6 ∈ S) (hcard : 2 < S.card) (p mMin : Fin 7) (hm_mem : mMin ∈ S)
    (hm_le : ∀ x ∈ S, mMin ≤ x) (hp : p.val + 1 = mMin.val) (hm_lt : mMin < 6)
    (hCnext : ∀ k : Fin 7, k ≠ 6 → (if k = p then C mMin - F p else C k) = C' k) :
    ∃ B' : Fin 7 → ℝ,
      HeurStep (fun k ↦ unitSNRDevice (D k) (M k) (hD k)) (fun _ ↦ 0) 512 2 B B' ∧
      (∀ k, 0 < B' k) ∧
      ∀ k : Fin 7, k ≠ 6 → localTxDelay (unitSNRDevice (D k) (M k) (hD k)) 0 (B' k) = C' k := by
  let devs := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  let CB := fun k ↦ localTxDelay (devs k) 0 (B k)
  let Fdev := fun k ↦ serverWorkload (devs k) 0
  have hFdiv : ∀ k, Fdev k / 512 = F k := fun k ↦ by
    dsimp [Fdev, devs]; rw [unitSNRDevice_serverWorkload]; exact hFM k
  have hℳ := cex7_breakSet_eq hD hFM hD6 (hB 6) hC hI5 hS h6
  have hne : (breakSet CB Fdev 512).Nonempty := Finset.card_pos.mp (by rw [hℳ]; omega)
  have hmin_eq : (breakSet CB Fdev 512).min' hne = mMin :=
    le_antisymm (Finset.min'_le _ mMin (hℳ ▸ hm_mem)) (Finset.le_min' _ _ _ fun x hx ↦
      hm_le x (hℳ ▸ hx))
  have hmax_eq : (breakSet CB Fdev 512).max' hne = 6 :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ 6 (hℳ ▸ h6))
  have htgt0 := localTxDelay_lt_reallocation_target CB Fdev 512 (hmin_eq ▸ Finset.min'_mem _ hne)
  dsimp only at htgt0
  rw [show (⟨mMin.val - 1, by omega⟩ : Fin 7) = p from Fin.ext (by dsimp; omega)] at htgt0
  have hDp := unitSNRDevice_txDataBits_pos (D p) (M p) (hD p)
  let Bp' := reallocatedMinPredBandwidth (devs p) 0 (hB p) hDp htgt0
  have hspec := reallocatedMinPredBandwidth_spec (devs p) 0 (hB p) hDp htgt0
  let B' : Fin 7 → ℝ := fun k ↦ if k = p then Bp' else if k = 6 then B 6 + (B p - Bp') else B k
  have hp_ne_6 : p ≠ 6 := ((Fin.lt_def.mpr (by omega)).trans hm_lt).ne
  have hstep : HeurStep devs (fun _ ↦ 0) 512 2 B B' := by
    rw [heurStep_def]; dsimp only
    refine ⟨hB, by omega, by rwa [hℳ], hne, p, by rw [hmin_eq]; exact hp, ?_, ?_, ?_, ?_⟩
    · dsimp only [B']; rw [ite_eq_left rfl]; exact hspec.1
    · dsimp only [B']; rw [ite_eq_left rfl, hmin_eq]; exact hspec.2
    · rw [hmax_eq]; dsimp only [B']
      rw [ite_eq_right hp_ne_6.symm, ite_eq_left rfl, ite_eq_left rfl]
    · intro k hk1 hk2; rw [hmax_eq] at hk2; dsimp only [B']; rw [ite_eq_right hk1, ite_eq_right hk2]
  refine ⟨B', hstep, (heurStep_pos_sum_delay hstep).1, fun k hk6 ↦ ?_⟩
  rw [← hCnext k hk6]
  by_cases hkp : k = p
  · subst hkp; rw [ite_eq_left rfl]; dsimp only [B']; rw [ite_eq_left rfl]
    exact hspec.2.trans (by rw [hFdiv k]; exact congrArg (· - F k) (hC mMin hm_lt.ne))
  · rw [ite_eq_right hkp, show B' k = B k by dsimp only [B']; rw [ite_eq_right hkp,
      ite_eq_right hk6]]; exact hC k hk6

private lemma cex7_check (c0 c1 c2 c3 c4 c5 : ℝ) (F : Fin 7 → ℝ) (S : Finset (Fin 7))
    (h : let i0 := c0 + F 0; let i1 := max i0 c1 + F 1; let i2 := max i1 c2 + F 2
      let i3 := max i2 c3 + F 3; let i4 := max i3 c4 + F 4; let i5 := max i4 c5 + F 5
      i5 < 18 ∧ (0 : Fin 7) ∉ S ∧ (i0 < c1 ↔ 1 ∈ S) ∧ (i1 < c2 ↔ 2 ∈ S) ∧
        (i2 < c3 ↔ 3 ∈ S) ∧ (i3 < c4 ↔ 4 ∈ S) ∧ (i4 < c5 ↔ 5 ∈ S)) :
    serialCompletion ![c0, c1, c2, c3, c4, c5, 0] F 1 5 < 18 ∧
      ∀ k : Fin 7, k ≠ 6 → (IsQueueBreak ![c0, c1, c2, c3, c4, c5, 0] F 1 k ↔ k ∈ S) := by
  refine ⟨?_, ?_⟩
  · rw [show (5 : Fin 7) = (0 : Fin 2).succ.succ.succ.succ.succ from rfl]
    simp only [serialCompletion_succ, Fin.castSucc_succ, Fin.castSucc_zero, serialCompletion_zero,
      div_one]; exact h.1
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, isQueueBreak_zero, isQueueBreak_succ_iff,
      Fin.castSucc_succ, Fin.castSucc_zero, serialCompletion_succ, serialCompletion_zero, div_one]
    exact ⟨fun _ ↦ by simpa using h.2.1, fun _ ↦ h.2.2.1, fun _ ↦ h.2.2.2.1,
      fun _ ↦ h.2.2.2.2.1, fun _ ↦ h.2.2.2.2.2.1, fun _ ↦ h.2.2.2.2.2.2,
      fun h6 ↦ absurd rfl h6, trivial⟩

private lemma cex7_step_auto {D F : Fin 7 → ℝ} {M : Fin 7 → ℕ}
    (hD : ∀ k, 1 / 500 ≤ D k) (hFM : ∀ k, 128 * (M k : ℝ) / 512 = F k) (hD6 : D 6 = 26)
    {B : Fin 7 → ℝ} (hB : ∀ k, 0 < B k) {c0 c1 c2 c3 c4 c5 : ℝ}
    (c0' c1' c2' c3' c4' c5' : ℝ)
    (hC : ∀ k : Fin 7, k ≠ 6 →
      localTxDelay (unitSNRDevice (D k) (M k) (hD k)) 0 (B k) = ![c0, c1, c2, c3, c4, c5, 0] k)
    (S : Finset (Fin 7)) (hcard : 2 < S.card) (p mMin : Fin 7) (hm_mem : mMin ∈ S)
    (hm_le : ∀ x ∈ S, mMin ≤ x) (hp : p.val + 1 = mMin.val) (hm_lt : mMin < 6) (h6 : 6 ∈ S)
    (hchk : let i0 := c0 + F 0; let i1 := max i0 c1 + F 1
      let i2 := max i1 c2 + F 2; let i3 := max i2 c3 + F 3; let i4 := max i3 c4 + F 4
      let i5 := max i4 c5 + F 5; i5 < 18 ∧ (0 : Fin 7) ∉ S ∧ (i0 < c1 ↔ 1 ∈ S) ∧
        (i1 < c2 ↔ 2 ∈ S) ∧ (i2 < c3 ↔ 3 ∈ S) ∧ (i3 < c4 ↔ 4 ∈ S) ∧ (i4 < c5 ↔ 5 ∈ S))
    (hupd : (∀ k : Fin 7, k ≠ 6 →
      (if k = p then ![c0, c1, c2, c3, c4, c5, 0] mMin - F p else
        ![c0, c1, c2, c3, c4, c5, 0] k) = ![c0', c1', c2', c3', c4', c5', 0] k)) :
    ∃ B' : Fin 7 → ℝ,
      HeurStep (fun k ↦ unitSNRDevice (D k) (M k) (hD k)) (fun _ ↦ 0) 512 2 B B' ∧
      (∀ k, 0 < B' k) ∧
      ∀ k : Fin 7, k ≠ 6 → localTxDelay (unitSNRDevice (D k) (M k) (hD k)) 0 (B' k) =
        ![c0', c1', c2', c3', c4', c5', 0] k :=
  have hc := cex7_check c0 c1 c2 c3 c4 c5 F S hchk
  cex7_step_advance hD hFM hD6 hB hC hc.1 S hc.2 h6 hcard p mMin hm_mem hm_le hp hm_lt hupd

private lemma cex7_nine_steps :
    let D : Fin 7 → ℝ := ![1, 2, 4, 8, 12, 16, 26]
    let M : Fin 7 → ℕ := ![4, 1, 3, 2, 6, 6, 8]
    ∃ (hD : ∀ k, 1 / 500 ≤ D k) (B_end : Fin 7 → ℝ),
      let devs : Fin 7 → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
      HeurSteps devs (fun _ ↦ 0) 512 2 9 (fun _ ↦ 1) B_end ∧
      (breakSet (fun k ↦ localTxDelay (devs k) 0 (B_end k))
        (fun k ↦ serverWorkload (devs k) 0) 512).card = 2 := by
  intro D M
  let F : Fin 7 → ℝ := ![1, 1 / 4, 3 / 4, 1 / 2, 3 / 2, 3 / 2, 2]
  have hD : ∀ k, 1 / 500 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hFM : ∀ k, 128 * (M k : ℝ) / 512 = F k := fun k ↦ by fin_cases k <;> norm_num [M, F]
  let devs : Fin 7 → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  have hD6 : D 6 = 26 := by norm_num [D]
  have hC0 : ∀ k ≠ 6, localTxDelay (devs k) 0 1 = ![1, 2, 4, 8, 12, 16, 0] k := fun k hk ↦ by
    dsimp [devs]; rw [unitSNRDevice_localTxDelay_one]; fin_cases k <;> simp_all [D]
  obtain ⟨B1, hs1, hB1, hC1⟩ := cex7_step_auto hD hFM hD6 (fun _ ↦ zero_lt_one) 1 (15 / 4) 4 8
    12 16 hC0 {2, 3, 4, 5, 6} (by decide) 1 2 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B2, hs2, hB2, hC2⟩ := cex7_step_auto hD hFM hD6 hB1 (11 / 4) (15 / 4) 4 8 12 16
    hC1 {1, 3, 4, 5, 6} (by decide) 0 1 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B3, hs3, hB3, hC3⟩ := cex7_step_auto hD hFM hD6 hB2 (11 / 4) (15 / 4) (29 / 4) 8 12 16
    hC2 {3, 4, 5, 6} (by decide) 2 3 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B4, hs4, hB4, hC4⟩ := cex7_step_auto hD hFM hD6 hB3 (11 / 4) 7 (29 / 4) 8 12 16
    hC3 {2, 4, 5, 6} (by decide) 1 2 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B5, hs5, hB5, hC5⟩ := cex7_step_auto hD hFM hD6 hB4 6 7 (29 / 4) 8 12 16
    hC4 {1, 4, 5, 6} (by decide) 0 1 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B6, hs6, hB6, hC6⟩ := cex7_step_auto hD hFM hD6 hB5 6 7 (29 / 4) (23 / 2) 12 16
    hC5 {4, 5, 6} (by decide) 3 4 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B7, hs7, hB7, hC7⟩ := cex7_step_auto hD hFM hD6 hB6 6 7 (43 / 4) (23 / 2) 12 16
    hC6 {3, 5, 6} (by decide) 2 3 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B8, hs8, hB8, hC8⟩ := cex7_step_auto hD hFM hD6 hB7 6 (21 / 2) (43 / 4) (23 / 2) 12 16
    hC7 {2, 5, 6} (by decide) 1 2 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  obtain ⟨B9, hs9, hB9, hC9⟩ := cex7_step_auto hD hFM hD6 hB8 (19 / 2) (21 / 2) (43 / 4) (23 / 2)
    12 16 hC8 {1, 5, 6} (by decide) 0 1 (by decide) (by decide) rfl (by decide) (by decide)
    (by simp; norm_num [F]) (fun k hk ↦ by fin_cases k <;> norm_num [F] at *)
  have hchk9 := cex7_check (19 / 2) (21 / 2) (43 / 4) (23 / 2) 12 16 F {5, 6}
    (by simp; norm_num [F])
  have hfinal := cex7_breakSet_eq hD hFM hD6 (hB9 6) hC9 hchk9.1 hchk9.2 (by decide)
  exact ⟨hD, B9, .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6
    (.step hs7 (.step hs8 (.step hs9 (.refl B9))))))))), by rw [hfinal]; decide⟩

/-- **7-Device Shannon-Rate Counterexample Exceeding `K` Iterations (`Section IV-C`, `Table III`)**:
starting from equal bandwidth `B₀ = 1` on `K = 7` balanced-CNN `EdgeDevice`s with `StrictMono C₀`
and positive workloads (`fMax = 512`), Algorithm 1 (`threshold = 2`, i.e., `while |ℳ| > 2`)
executes `9 > 7` inner-loop steps before terminating at `|ℳ| = 2`. -/
theorem erratum_alg1_exceeds_K_iterations :
    let D : Fin 7 → ℝ := ![1, 2, 4, 8, 12, 16, 26]
    let F : Fin 7 → ℝ := ![1, 1 / 4, 3 / 4, 1 / 2, 3 / 2, 3 / 2, 2]
    ∃ (devs : Fin 7 → EdgeDevice 2) (B_end : Fin 7 → ℝ),
      (∀ k, IsBalancedUnitDevice (devs k) 512 (D k) (F k)) ∧
      StrictMono (fun k ↦ localTxDelay (devs k) 0 1) ∧
      HeurSteps devs (fun _ ↦ 0) 512 2 9 (fun _ ↦ 1) B_end ∧ 9 > 7 ∧
      (breakSet (fun k ↦ localTxDelay (devs k) 0 (B_end k))
        (fun k ↦ serverWorkload (devs k) 0) 512).card = 2 := by
  intro D F
  let M : Fin 7 → ℕ := ![4, 1, 3, 2, 6, 6, 8]
  have hM : ∀ k, 0 < M k := fun k ↦ by fin_cases k <;> decide
  have hFM : ∀ k, 128 * (M k : ℝ) / 512 = F k := fun k ↦ by fin_cases k <;> norm_num [M, F]
  obtain ⟨hD, B9, hsteps, hcard9⟩ := cex7_nine_steps
  let devs : Fin 7 → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  refine ⟨devs, B9, fun k ↦ unitSNRDevice_witness_props (hD k) (hM k) (hFM k), ?_, hsteps,
    by omega, hcard9⟩
  have hC0 : (fun k ↦ localTxDelay (devs k) 0 1) = D :=
    funext fun k ↦ unitSNRDevice_localTxDelay_one _ _ _
  rw [hC0]; exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [D]

/-- **3-Device Arrival-Order Reversal Counterexample**: without
re-sorting inside Algorithm 1's `while` loop, a single reallocation step on `K = 3` balanced-CNN
`EdgeDevice`s with strictly ordered initial arrival times `C₀ 0 < C₀ 1 < C₀ 2` (`fMax = 1280`)
reverses queue arrival order (`C' 2 < C' 1`). -/
theorem erratum_alg1_order_reversal :
    let D : Fin 3 → ℝ := ![1, 4, 21 / 5]
    let F : Fin 3 → ℝ := ![1, 1 / 10, 1]
    ∃ (devs : Fin 3 → EdgeDevice 2) (B' : Fin 3 → ℝ),
      (∀ k, IsBalancedUnitDevice (devs k) 1280 (D k) (F k)) ∧
      StrictMono (fun k ↦ localTxDelay (devs k) 0 1) ∧
      HeurStep devs (fun _ ↦ 0) 1280 1 (fun _ ↦ 1) B' ∧
      localTxDelay (devs 2) 0 (B' 2) < localTxDelay (devs 1) 0 (B' 1) := by
  intro D F
  let M : Fin 3 → ℕ := ![10, 1, 10]
  have hD : ∀ k, 1 / 500 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hS : breakSet D F 1 = {1, 2} := by
    rw [Finset.ext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, mem_breakSet,
      isQueueBreak_zero, isQueueBreak_succ_iff, Fin.castSucc_succ, Fin.castSucc_zero,
      serialCompletion_succ, serialCompletion_zero, Finset.mem_insert, Finset.mem_singleton]
    norm_num [D, F]
  obtain ⟨B', hprops, _, _, hStrict, _, hstep, hBp0, hBmMax', _, hC'0, hC'oth⟩ :=
    unitSNR_heurStep_setup M 1280 hD (fun k ↦ by fin_cases k <;> decide)
      (fun k ↦ by fin_cases k <;> norm_num [M, F])
      (fun i ↦ by fin_cases i <;> norm_num [D]) hS (by decide)
      (p := 0) (mMin := 1) (mMax := 2) (by decide) (by decide) (by decide) (by decide) rfl
  let devs : Fin 3 → EdgeDevice 2 := fun k ↦ unitSNRDevice (D k) (M k) (hD k)
  have hc_sev : localTxDelay (devs 0) 0 (1 / 7) = 583 / 250 := by
    dsimp [devs]; rw [unitSNRDevice_localTxDelay, shannonRate_apply,
      show (1 + 1 / (1 / 7 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num [D]
  have hb0_lt : B' 0 < 1 / 7 := by
    by_contra hge
    have hle := antitoneOn_localTxDelay (devs 0) 0 (by norm_num : (0 : ℝ) < 1 / 7) hBp0.1
      (not_lt.mp hge)
    have h3 : localTxDelay (devs 0) 0 (B' 0) = 3 := by rw [hC'0]; norm_num [D, F]
    linarith
  have hr_gt : (39 / 35 : ℝ) < shannonRate 1 (13 / 7) := by
    rw [shannonRate_eq_div_log_two, lt_div_iff₀ (Real.log_pos (by norm_num))]
    have hlog := Real.log_lt_log (by positivity)
      (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (20 / 13 : ℝ) ^ (5 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
    rw [show (1 + 1 / (13 / 7 : ℝ)) = 20 / 13 by norm_num]; linarith
  have hB'2_gt : (13 / 7 : ℝ) < B' 2 := by linarith
  have hC'2_lt : localTxDelay (devs 2) 0 (B' 2) < 4 := by
    have h1 := strictAntiOn_localTxDelay (devs 2) 0
      (unitSNRDevice_txDataBits_pos (D 2) (M 2) (hD 2))
      (by norm_num : (0 : ℝ) < 13 / 7) (by linarith : 0 < B' 2) hB'2_gt
    have h2 : localTxDelay (devs 2) 0 (13 / 7) < 4 := by
      dsimp [devs]; rw [unitSNRDevice_localTxDelay]
      have hdiv : (D 2 - 1 / 1000) / shannonRate 1 (13 / 7) < 4 - 1 / 1000 := by
        rw [div_lt_iff₀ (by linarith : 0 < shannonRate 1 (13 / 7))]
        have hD2 : D 2 = 21 / 5 := by norm_num [D]
        linarith
      linarith
    exact h1.trans h2
  have hC'1_eq : localTxDelay (devs 1) 0 (B' 1) = 4 := by
    rw [hC'oth 1 (by decide) (by decide)]; norm_num [D]
  exact ⟨devs, B', hprops, hStrict, hstep, by linarith⟩

end Alg1Counterexamples

end Papers.arxiv_2412_14272
