module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Zunker, Marvin Geiselhart, Lucas
   Johannsen, Claus Kestel, Stephan ten Brink, Timo Vogt, Norbert Wehn, "Row-Merged Polar Codes:
   Analysis, Design and Decoder Implementation", arXiv:2312.14749 (v1),
   https://arxiv.org/abs/2312.14749v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_14749.Defs

import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error Probability and AWGN-BPSK Maximum-Likelihood Union Bound

This module formalizes Section II-B of `arXiv:2312.14749v1` (`sec_preliminaries.tex:11-29`,
Eq. `eq:unionbound`): BPSK modulation over the $N$-dimensional additive white Gaussian noise
product measure `Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)`, channel symmetry showing that
the maximum-likelihood frame error probability is independent of the transmitted codeword, the
full weight-spectrum union bound $P_{\mathrm{FE}}^{\mathrm{ML}} \le P_{\mathrm{FE}}^{\mathrm{UB}}$,
the truncated union bound, and a joint $[16, 2]_2$ row-merged polar code non-vacuity witness,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14749.gaussianQ`, `Papers.arxiv_2312_14749.awgnNoiseMeasure`,
  `Papers.arxiv_2312_14749.codeRate`, `Papers.arxiv_2312_14749.bpskModulate`:
  standard normal tail function $Q(x)$, $N$-dimensional AWGN product measure, code rate
  $R = K / N$, and BPSK modulation.
* `Papers.arxiv_2312_14749.mlErrorEvent`, `Papers.arxiv_2312_14749.awgnBpskMlFer`,
  `Papers.arxiv_2312_14749.awgnBpskMlFer_eq_zero_codeword`:
  maximum-likelihood decoding frame-error event, frame error rate $P_{\mathrm{FE}}^{\mathrm{ML}}$,
  and codeword-independence under AWGN-BPSK symmetry.
* `Papers.arxiv_2312_14749.awgnBpskUnionBound`,
  `Papers.arxiv_2312_14749.awgnBpskTruncatedUnionBound`,
  `Papers.arxiv_2312_14749.awgnBpskTruncatedUnionBound_le_unionBound`,
  `Papers.arxiv_2312_14749.awgnBpskMlFer_le_unionBound`:
  the AWGN-BPSK union bound (Eq. `eq:unionbound`) and its truncated partial-spectrum lower
  approximant.
* `Papers.arxiv_2312_14749.nonvacuity_rowMergedPolarCode_witness`:
  joint non-vacuity witness on a $[16, 2]_2$ row-merged polar code.

## Source correspondence

* `sec_preliminaries.tex`: lines 11–29 (Eq. `eq:unionbound`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14749

open Finset Matrix ProbabilityTheory MeasureTheory TauCeti InformationTheory
open scoped BigOperators NNReal ENNReal

private theorem zmod_two_eq_zero_or_one_local (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private theorem measurable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Standard normal tail function $Q(x) = \mathbb{P}_{Z \sim \mathcal{N}(0, 1)}(Z > x)$. -/
noncomputable def gaussianQ (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi x)

theorem gaussianQ_def (x : ℝ) : gaussianQ x = (gaussianReal 0 1).real (Set.Ioi x) := (rfl)
theorem gaussianQ_nonneg (x : ℝ) : 0 ≤ gaussianQ x := measureReal_nonneg
theorem gaussianQ_le_one (x : ℝ) : gaussianQ x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
theorem gaussianQ_antitone : Antitone gaussianQ :=
  fun _ _ hxy ↦ measureReal_mono (Set.Ioi_subset_Ioi hxy)

/-- Because $\mathcal{N}(0, 1)$ has no atoms, $[x, \infty)$ has real measure `gaussianQ x`. -/
theorem gaussianReal_real_Ici_eq_gaussianQ (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ici x) = gaussianQ x := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hunion : Set.Ici x = {x} ∪ Set.Ioi x := by
    ext t; simp [Set.mem_Ici, le_iff_eq_or_lt]
  have hsing : (gaussianReal 0 1).real {x} = 0 := by
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  rw [hunion, measureReal_union (by simp) measurableSet_Ioi, hsing, zero_add, gaussianQ_def]

@[simp] theorem gaussianQ_zero : gaussianQ 0 = 1 / 2 := by
  have hsymm : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) = gaussianQ 0 := by
    have hneg : (gaussianReal 0 1).map (fun t : ℝ ↦ -t) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
    calc
      (gaussianReal 0 1).real (Set.Iio (0 : ℝ))
        = ((gaussianReal 0 1).map (fun t : ℝ ↦ -t)).real (Set.Iio (0 : ℝ)) := by rw [hneg]
      _ = (gaussianReal 0 1).real ((fun t : ℝ ↦ -t) ⁻¹' Set.Iio (0 : ℝ)) :=
          map_measureReal_apply measurable_neg measurableSet_Iio
      _ = (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by congr 1; ext t; simp
      _ = gaussianQ 0 := rfl
  have huniv : (Set.univ : Set ℝ) = Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) := by ext t; simp
  have h1 : (1 : ℝ) = gaussianQ 0 + gaussianQ 0 := by
    calc
      (1 : ℝ) = (gaussianReal 0 1).real Set.univ := by simp
      _ = (gaussianReal 0 1).real (Set.Iio 0) + (gaussianReal 0 1).real (Set.Ici 0) := by
          rw [huniv, measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici]
      _ = gaussianQ 0 + gaussianQ 0 := by rw [hsymm, gaussianReal_real_Ici_eq_gaussianQ]
  linarith

/-- Standard $N$-dimensional AWGN product measure $\mathcal{N}(0, I_N)$ on $\mathbb{R}^N$. -/
noncomputable def awgnNoiseMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianReal 0 1

theorem awgnNoiseMeasure_def (N : ℕ) :
    awgnNoiseMeasure N = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := (rfl)

/-- `awgnNoiseMeasure N` is a probability measure on $\mathbb{R}^N$. -/
instance instIsProbabilityMeasureAwgnNoiseMeasure (N : ℕ) :
    IsProbabilityMeasure (awgnNoiseMeasure N) := by rw [awgnNoiseMeasure_def]; infer_instance

/-- Code rate $R = K / N$ of a binary linear block code. -/
noncomputable def codeRate {N : ℕ} (C : LinearCode (ZMod 2) (Fin N)) : ℝ :=
  (Module.finrank (ZMod 2) C : ℝ) / (N : ℝ)

theorem codeRate_def {N : ℕ} (C : LinearCode (ZMod 2) (Fin N)) :
    codeRate C = (Module.finrank (ZMod 2) C : ℝ) / (N : ℝ) := (rfl)
theorem codeRate_nonneg {N : ℕ} (C : LinearCode (ZMod 2) (Fin N)) : 0 ≤ codeRate C := by
  rw [codeRate_def]; positivity
theorem codeRate_pos {N : ℕ} {C : LinearCode (ZMod 2) (Fin N)} (hN : 0 < N)
    (hK : 0 < Module.finrank (ZMod 2) C) : 0 < codeRate C :=
  div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hN)

/-- BPSK modulation mapping $0 \mapsto +\sqrt{2 \gamma_s}$ and $1 \mapsto -\sqrt{2 \gamma_s}$. -/
noncomputable def bpskModulate {N : ℕ} (γs : ℝ) (c : Fin N → ZMod 2) (j : Fin N) : ℝ :=
  (1 - 2 * ((c j).val : ℝ)) * Real.sqrt (2 * γs)

theorem bpskModulate_def {N : ℕ} (γs : ℝ) (c : Fin N → ZMod 2) :
    bpskModulate γs c = fun j ↦ (1 - 2 * ((c j).val : ℝ)) * Real.sqrt (2 * γs) := (rfl)
@[simp, grind =] theorem bpskModulate_apply {N : ℕ} (γs : ℝ) (c : Fin N → ZMod 2) (j : Fin N) :
    bpskModulate γs c j = (1 - 2 * ((c j).val : ℝ)) * Real.sqrt (2 * γs) := (rfl)
theorem bpskModulate_zero {N : ℕ} (γs : ℝ) (j : Fin N) :
    bpskModulate γs 0 j = Real.sqrt (2 * γs) := by simp [bpskModulate]

private theorem zmod_two_sign_sq (x : ZMod 2) : (1 - 2 * (x.val : ℝ)) ^ 2 = 1 := by
  rcases zmod_two_eq_zero_or_one_local x with rfl | rfl <;>
    simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one] <;> norm_num

private theorem zmod_two_sign_sub_sq (a b : ZMod 2) :
    ((1 - 2 * (a.val : ℝ)) - (1 - 2 * (b.val : ℝ))) ^ 2 = if a ≠ b then 4 else 0 := by
  rcases zmod_two_eq_zero_or_one_local a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one_local b with rfl | rfl <;>
    simp only [ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, not_true_eq_false,
      ↓reduceIte, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one] <;> norm_num

private theorem bpskModulate_sign_flip_sq {N : ℕ} (γs : ℝ) (c d : Fin N → ZMod 2)
    (z : Fin N → ℝ) (j : Fin N) :
    (bpskModulate γs 0 j + (1 - 2 * ((c j).val : ℝ)) * z j - bpskModulate γs d j) ^ 2 =
      (bpskModulate γs c j + z j - bpskModulate γs (c + d) j) ^ 2 := by
  rw [bpskModulate_zero, bpskModulate_apply, bpskModulate_apply, bpskModulate_apply, Pi.add_apply]
  rcases zmod_two_eq_zero_or_one_local (c j) with hc0 | hc1 <;>
    rcases zmod_two_eq_zero_or_one_local (d j) with hd0 | hd1 <;>
    first | (rw [hc0, hd0]) | (rw [hc0, hd1]) | (rw [hc1, hd0]) | (rw [hc1, hd1])
  all_goals
    simp only [zero_add, add_zero, CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one,
      Nat.cast_zero, Nat.cast_one]; ring

/-- Squared Euclidean distance between BPSK-modulated codewords equals
$8 \gamma_s \cdot d_{\mathrm{H}}(c, c')$ for $\gamma_s \ge 0$. -/
theorem sum_sq_bpskModulate_sub {N : ℕ} {γs : ℝ} (hγs : 0 ≤ γs)
    (c c' : Fin N → ZMod 2) :
    ∑ j : Fin N, (bpskModulate γs c j - bpskModulate γs c' j) ^ 2 =
      8 * γs * (hammingDist c c' : ℝ) := by
  classical
  have hsq : Real.sqrt (2 * γs) ^ 2 = 2 * γs := Real.sq_sqrt (by linarith)
  have hterm : ∀ j : Fin N,
      (bpskModulate γs c j - bpskModulate γs c' j) ^ 2 =
        if c j ≠ c' j then 8 * γs else 0 := fun j ↦ by
    rw [bpskModulate_apply, bpskModulate_apply]
    have hfac : ((1 - 2 * ((c j).val : ℝ)) * Real.sqrt (2 * γs) -
        (1 - 2 * ((c' j).val : ℝ)) * Real.sqrt (2 * γs)) ^ 2 =
        ((1 - 2 * ((c j).val : ℝ)) - (1 - 2 * ((c' j).val : ℝ))) ^ 2 *
          (Real.sqrt (2 * γs) ^ 2) := by ring
    rw [hfac, hsq, zmod_two_sign_sub_sq (c j) (c' j)]; split_ifs <;> ring
  simp_rw [hterm]
  rw [hammingDist, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : c j = c' j <;> simp [h]

/-- Maximum-likelihood decoding frame-error event when codeword $c \in \mathcal{C}$ is transmitted
at symbol SNR $\gamma_s$ under additive noise $z \in \mathbb{R}^N$. -/
def mlErrorEvent {N : ℕ} (C : LinearCode (ZMod 2) (Fin N)) (γs : ℝ)
    (c : Fin N → ZMod 2) : Set (Fin N → ℝ) :=
  {z | ∃ c' ∈ C, c' ≠ c ∧
    ∑ j : Fin N, (bpskModulate γs c j + z j - bpskModulate γs c' j) ^ 2 ≤ ∑ j : Fin N, (z j) ^ 2}

theorem mlErrorEvent_def {N : ℕ} (C : LinearCode (ZMod 2) (Fin N)) (γs : ℝ)
    (c : Fin N → ZMod 2) :
    mlErrorEvent C γs c =
      {z | ∃ c' ∈ C, c' ≠ c ∧
        ∑ j : Fin N, (bpskModulate γs c j + z j - bpskModulate γs c' j) ^ 2 ≤
          ∑ j : Fin N, (z j) ^ 2} := (rfl)

@[simp] theorem mem_mlErrorEvent {N : ℕ} {C : LinearCode (ZMod 2) (Fin N)} {γs : ℝ}
    {c : Fin N → ZMod 2} {z : Fin N → ℝ} :
    z ∈ mlErrorEvent C γs c ↔
      ∃ c' ∈ C, c' ≠ c ∧
        ∑ j : Fin N, (bpskModulate γs c j + z j - bpskModulate γs c' j) ^ 2 ≤
          ∑ j : Fin N, (z j) ^ 2 := Iff.rfl

private theorem measurableSet_mlErrorEvent {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (γs : ℝ) (c : Fin N → ZMod 2) : MeasurableSet (mlErrorEvent C γs c) := by
  classical
  let S : Finset (Fin N → ZMod 2) := Finset.univ.filter fun c' ↦ c' ∈ C ∧ c' ≠ c
  have heq : mlErrorEvent C γs c =
      ⋃ c' ∈ S, {z : Fin N → ℝ |
        ∑ j : Fin N, (bpskModulate γs c j + z j - bpskModulate γs c' j) ^ 2 ≤
          ∑ j : Fin N, (z j) ^ 2} := by
    ext z
    simp only [S, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, mem_mlErrorEvent, exists_prop, and_assoc]
  rw [heq]
  refine Finset.measurableSet_biUnion S fun c' _ ↦ measurableSet_le ?_ ?_
  · exact measurable_finset_sum_real Finset.univ fun j _ ↦
      ((measurable_const.add (measurable_pi_apply j)).sub measurable_const).pow_const 2
  · exact measurable_finset_sum_real Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const 2

/-- Maximum-likelihood frame error probability $P_{\mathrm{FE}}^{\mathrm{ML}}$ over the
$N$-dimensional AWGN channel at SNR $E_{\mathrm{b}} / N_0$. -/
noncomputable def awgnBpskMlFer {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (ebN0 : ℝ) (c : Fin N → ZMod 2) : ℝ :=
  (awgnNoiseMeasure N).real (mlErrorEvent C (codeRate C * ebN0) c)

theorem awgnBpskMlFer_def {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (ebN0 : ℝ) (c : Fin N → ZMod 2) :
    awgnBpskMlFer C ebN0 c =
      (awgnNoiseMeasure N).real (mlErrorEvent C (codeRate C * ebN0) c) := (rfl)
theorem awgnBpskMlFer_nonneg {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (ebN0 : ℝ) (c : Fin N → ZMod 2) : 0 ≤ awgnBpskMlFer C ebN0 c := measureReal_nonneg
theorem awgnBpskMlFer_le_one {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (ebN0 : ℝ) (c : Fin N → ZMod 2) : awgnBpskMlFer C ebN0 c ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

private theorem gaussianReal_map_zmod_two_sign (x : ZMod 2) :
    (gaussianReal 0 1).map (fun t : ℝ ↦ (1 - 2 * (x.val : ℝ)) * t) = gaussianReal 0 1 := by
  rcases zmod_two_eq_zero_or_one_local x with rfl | rfl
  · have hid : (fun t : ℝ ↦ (1 - 2 * (((0 : ZMod 2).val : ℕ) : ℝ)) * t) = id := by
      ext t; simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero, one_mul, id_eq]
    rw [hid, Measure.map_id]
  · have hneg : (fun t : ℝ ↦ (1 - 2 * (((1 : ZMod 2).val : ℕ) : ℝ)) * t) = fun t ↦ -t := by
      ext t; simp only [ZMod.val_one, Nat.cast_one]; ring
    rw [hneg]; simpa using (gaussianReal_map_neg (μ := 0) (v := 1))

/-- **AWGN-BPSK channel symmetry**: for every codeword $c \in \mathcal{C}$ of a binary linear
block code, the ML frame error probability given $c$ equals that given codeword $0$. -/
theorem awgnBpskMlFer_eq_zero_codeword {N : ℕ} {C : LinearCode (ZMod 2) (Fin N)}
    (ebN0 : ℝ) {c : Fin N → ZMod 2} (hc : c ∈ C) :
    awgnBpskMlFer C ebN0 c = awgnBpskMlFer C ebN0 0 := by
  set γs := codeRate C * ebN0
  let f : Fin N → ℝ → ℝ := fun j t ↦ (1 - 2 * ((c j).val : ℝ)) * t
  let Φ : (Fin N → ℝ) → (Fin N → ℝ) := fun z j ↦ f j (z j)
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_const.mul measurable_id
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun j ↦ (hf_meas j).comp (measurable_pi_apply j)
  have hf_map : ∀ j, (gaussianReal 0 1).map (f j) = gaussianReal 0 1 :=
    fun j ↦ gaussianReal_map_zmod_two_sign (c j)
  have : ∀ j, SigmaFinite ((gaussianReal 0 1).map (f j)) := fun j ↦ by
    rw [hf_map j]; infer_instance
  have hpi_map : (awgnNoiseMeasure N).map Φ = awgnNoiseMeasure N := by
    rw [awgnNoiseMeasure_def]
    exact (Measure.pi_map_pi fun j ↦ (hf_meas j).aemeasurable).trans (by simp_rw [hf_map])
  have hc_self : c + c = 0 := by ext j; exact CharTwo.add_self_eq_zero (c j)
  have hc_inv : ∀ v : Fin N → ZMod 2, c + (c + v) = v := fun v ↦ by
    rw [← add_assoc, hc_self, zero_add]
  have hsq_z : ∀ (z : Fin N → ℝ) (j : Fin N),
      ((1 - 2 * ((c j).val : ℝ)) * z j) ^ 2 = (z j) ^ 2 := fun z j ↦ by
    rw [mul_pow, zmod_two_sign_sq (c j), one_mul]
  have hpre : Φ ⁻¹' mlErrorEvent C γs 0 = mlErrorEvent C γs c := by
    ext z; simp only [Set.mem_preimage, mem_mlErrorEvent]
    constructor
    · rintro ⟨d, hdC, hd0, hle⟩
      refine ⟨c + d, C.add_mem hc hdC,
        fun hcd ↦ hd0 (by simpa [hc_inv d, hc_self] using congrArg (c + ·) hcd), ?_⟩
      dsimp only [Φ, f] at hle
      simpa only [bpskModulate_sign_flip_sq γs c d z, hsq_z z] using hle
    · rintro ⟨c', hc'C, hc'c, hle⟩
      refine ⟨c + c', C.add_mem hc hc'C,
        fun h0 ↦ hc'c (by simpa [hc_inv c', add_zero] using congrArg (c + ·) h0), ?_⟩
      have hmod := fun j ↦ bpskModulate_sign_flip_sq γs c (c + c') z j
      simp only [hc_inv c'] at hmod
      dsimp only [Φ, f]
      simpa only [← hmod, hsq_z z] using hle
  rw [awgnBpskMlFer_def, awgnBpskMlFer_def, ← hpre,
    ← map_measureReal_apply hΦ_meas (measurableSet_mlErrorEvent C γs 0), hpi_map]

/-- Union bound upper estimate $P_{\mathrm{FE}}^{\mathrm{UB}}$ on the AWGN-BPSK frame error rate
(Eq. `eq:unionbound`). -/
noncomputable def awgnBpskUnionBound {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (ebN0 : ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc 1 N,
    ((C : Set (Fin N → ZMod 2)).weightDistribution w : ℝ) *
      gaussianQ (Real.sqrt (2 * (w : ℝ) * codeRate C * ebN0))

theorem awgnBpskUnionBound_def {N : ℕ} (C : LinearCode (ZMod 2) (Fin N)) (ebN0 : ℝ) :
    awgnBpskUnionBound C ebN0 =
      ∑ w ∈ Finset.Icc 1 N,
        ((C : Set (Fin N → ZMod 2)).weightDistribution w : ℝ) *
          gaussianQ (Real.sqrt (2 * (w : ℝ) * codeRate C * ebN0)) := (rfl)

theorem awgnBpskUnionBound_nonneg {N : ℕ} (C : LinearCode (ZMod 2) (Fin N)) (ebN0 : ℝ) :
    0 ≤ awgnBpskUnionBound C ebN0 :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (gaussianQ_nonneg _)

/-- Truncated union bound retaining weights $1 \le w \le W$ from the partial weight spectrum. -/
noncomputable def awgnBpskTruncatedUnionBound {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (W : ℕ) (ebN0 : ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc 1 (min W N),
    ((C : Set (Fin N → ZMod 2)).weightDistribution w : ℝ) *
      gaussianQ (Real.sqrt (2 * (w : ℝ) * codeRate C * ebN0))

theorem awgnBpskTruncatedUnionBound_def {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (W : ℕ) (ebN0 : ℝ) :
    awgnBpskTruncatedUnionBound C W ebN0 =
      ∑ w ∈ Finset.Icc 1 (min W N),
        ((C : Set (Fin N → ZMod 2)).weightDistribution w : ℝ) *
          gaussianQ (Real.sqrt (2 * (w : ℝ) * codeRate C * ebN0)) := (rfl)

/-- Every truncated union bound lower-bounds the full union bound and equals it once $N \le W$. -/
theorem awgnBpskTruncatedUnionBound_le_unionBound {N : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (W : ℕ) (ebN0 : ℝ) :
    awgnBpskTruncatedUnionBound C W ebN0 ≤ awgnBpskUnionBound C ebN0 := by
  rw [awgnBpskTruncatedUnionBound_def, awgnBpskUnionBound_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (min_le_right W N))
    fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (gaussianQ_nonneg _)

@[simp] theorem awgnBpskTruncatedUnionBound_of_le {N W : ℕ} (C : LinearCode (ZMod 2) (Fin N))
    (hNW : N ≤ W) (ebN0 : ℝ) :
    awgnBpskTruncatedUnionBound C W ebN0 = awgnBpskUnionBound C ebN0 := by
  rw [awgnBpskTruncatedUnionBound_def, awgnBpskUnionBound_def, min_eq_right hNW]

private theorem hasLaw_sum_neg_awgnNoiseMeasure {N : ℕ} (S : Finset (Fin N)) :
    HasLaw (fun z : Fin N → ℝ ↦ ∑ j ∈ S, -z j)
      (gaussianReal 0 (S.card : ℝ≥0)) (awgnNoiseMeasure N) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | @insert k S hk ih =>
    have hk_eval : HasLaw (fun z : Fin N → ℝ ↦ z k) (gaussianReal 0 1) (awgnNoiseMeasure N) := by
      rw [awgnNoiseMeasure_def]
      exact (measurePreserving_eval (μ := fun _ : Fin N ↦ gaussianReal 0 1) k).hasLaw
    have hk_law : HasLaw (fun z : Fin N → ℝ ↦ -z k) (gaussianReal 0 1) (awgnNoiseMeasure N) := by
      have hneg := gaussianReal_neg hk_eval
      rw [neg_zero] at hneg
      exact hneg
    have hindep_all : iIndepFun (fun (j : Fin N) (z : Fin N → ℝ) ↦ -z j)
        (awgnNoiseMeasure N) := by
      rw [awgnNoiseMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_neg.aemeasurable
    have hindep_sub := iIndepFun.indepFun_finset ({k} : Finset (Fin N)) S
      (Finset.disjoint_singleton_left.mpr hk) hindep_all (fun j ↦ (measurable_pi_apply j).neg)
    have hmeas_k : Measurable (fun f : ({k} : Finset (Fin N)) → ℝ ↦
        f ⟨k, Finset.mem_singleton_self k⟩) :=
      measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset (Fin N)))
    have hmeas_S : Measurable (fun f : S → ℝ ↦ ∑ i : S, f i) :=
      measurable_finset_sum_real Finset.univ fun i _ ↦ measurable_pi_apply i
    have hcomp := hindep_sub.comp hmeas_k hmeas_S
    have hsum_eq : (fun z : Fin N → ℝ ↦ ∑ i : S, -z i.1) = fun z ↦ ∑ j ∈ S, -z j := by
      ext z; rw [Finset.univ_eq_attach]; exact Finset.sum_attach S (fun j ↦ -z j)
    have hindep_pair : IndepFun (fun z : Fin N → ℝ ↦ -z k) (fun z : Fin N → ℝ ↦ ∑ j ∈ S, -z j)
        (awgnNoiseMeasure N) := by simpa only [Function.comp_def, hsum_eq] using hcomp
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hindep_pair hk_law ih
    have hfun : (fun z : Fin N → ℝ ↦ -z k) + (fun z : Fin N → ℝ ↦ ∑ j ∈ S, -z j) =
        fun z : Fin N → ℝ ↦ ∑ j ∈ insert k S, -z j := by ext z; simp [Finset.sum_insert hk]
    refine ⟨hfun ▸ hk_law.aemeasurable.add ih.aemeasurable, ?_⟩
    rw [← hfun, hmap, add_zero, Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one,
      add_comm]

private theorem pairwiseError_measureReal_eq_gaussianQ {N : ℕ} {γs : ℝ} (hγs : 0 < γs)
    {c' : Fin N → ZMod 2} (hc'0 : c' ≠ 0) :
    (awgnNoiseMeasure N).real
      {z : Fin N → ℝ |
        ∑ j : Fin N, (bpskModulate γs 0 j + z j - bpskModulate γs c' j) ^ 2 ≤
          ∑ j : Fin N, (z j) ^ 2} =
      gaussianQ (Real.sqrt (2 * (hammingNorm c' : ℝ) * γs)) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ c' j ≠ 0
  have hw_eq : S.card = hammingNorm c' := rfl
  have hw_pos : 0 < S.card := by rw [hw_eq, hammingNorm_pos_iff]; exact hc'0
  have hw_real_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hw_pos
  have ha_pos : 0 < Real.sqrt (2 * γs) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_w_pos : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr hw_real_pos
  have hset : {z : Fin N → ℝ |
        ∑ j : Fin N, (bpskModulate γs 0 j + z j - bpskModulate γs c' j) ^ 2 ≤
          ∑ j : Fin N, (z j) ^ 2} =
      {z : Fin N → ℝ |
        Real.sqrt (2 * (hammingNorm c' : ℝ) * γs) ≤
          (Real.sqrt (S.card : ℝ))⁻¹ * ∑ j ∈ S, -z j} := by
    ext z; simp only [Set.mem_ofPred_eq]
    set a := Real.sqrt (2 * γs)
    have hdiff : ∀ j : Fin N,
        (bpskModulate γs 0 j + z j - bpskModulate γs c' j) ^ 2 - (z j) ^ 2 =
          if c' j ≠ 0 then 4 * a ^ 2 + 4 * a * z j else 0 := fun j ↦ by
      rw [bpskModulate_zero, bpskModulate_apply]
      rcases zmod_two_eq_zero_or_one_local (c' j) with hj0 | hj1
      · rw [hj0]; simp
      · rw [hj1]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, ZMod.val_one, Nat.cast_one]
        ring
    have hsum_diff :
        (∑ j : Fin N, (bpskModulate γs 0 j + z j - bpskModulate γs c' j) ^ 2) -
          ∑ j : Fin N, (z j) ^ 2 =
          4 * a ^ 2 * (S.card : ℝ) - 4 * a * ∑ j ∈ S, -z j := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hdiff]
      rw [← Finset.sum_filter, show (Finset.univ.filter fun j ↦ c' j ≠ 0) = S from rfl,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)]
      have hneg_sum : ∑ x ∈ S, 4 * a * z x = -(4 * a * ∑ j ∈ S, -z j) := by simp [Finset.mul_sum]
      linarith
    have hstep1 :
        (∑ j : Fin N, (bpskModulate γs 0 j + z j - bpskModulate γs c' j) ^ 2 ≤
          ∑ j : Fin N, (z j) ^ 2) ↔ (S.card : ℝ) * a ≤ ∑ j ∈ S, -z j :=
      ⟨fun _ ↦ le_of_mul_le_mul_left (a := 4 * a) (by linarith) (by linarith),
        fun hle ↦ by
          have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * a by linarith); linarith⟩
    rw [hstep1, ← hw_eq]
    have hsqrt_prod :
        Real.sqrt (2 * (S.card : ℝ) * γs) =
          (Real.sqrt (S.card : ℝ))⁻¹ * ((S.card : ℝ) * a) := by
      have hsqw := Real.mul_self_sqrt hw_real_pos.le
      calc
        Real.sqrt (2 * (S.card : ℝ) * γs) = Real.sqrt ((S.card : ℝ) * (2 * γs)) := by ring_nf
        _ = Real.sqrt (S.card : ℝ) * a := Real.sqrt_mul hw_real_pos.le (2 * γs)
        _ = (Real.sqrt (S.card : ℝ))⁻¹ *
              (Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ) * a) := by
            field_simp [hsqrt_w_pos.ne']
        _ = (Real.sqrt (S.card : ℝ))⁻¹ * ((S.card : ℝ) * a) := by rw [hsqw]
    rw [hsqrt_prod]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hsqrt_w_pos.le),
      fun h ↦ le_of_mul_le_mul_left h (inv_pos.mpr hsqrt_w_pos)⟩
  rw [hset]
  have hlaw_norm :=
    gaussianReal_const_mul (hasLaw_sum_neg_awgnNoiseMeasure S) (Real.sqrt (S.card : ℝ))⁻¹
  have hvar :
      NNReal.mk (((Real.sqrt (S.card : ℝ))⁻¹) ^ 2) (sq_nonneg _) * (S.card : ℝ≥0) = 1 := by
    ext; push_cast; rw [inv_pow, Real.sq_sqrt hw_real_pos.le, inv_mul_cancel₀ hw_real_pos.ne']
  rw [mul_zero, hvar] at hlaw_norm
  rw [hlaw_norm.measureReal_eq measurableSet_Ici]
  exact gaussianReal_real_Ici_eq_gaussianQ _

/-- **AWGN-BPSK Maximum-Likelihood Union Bound** (Eq. `eq:unionbound`): for any binary linear
block code $\mathcal{C} \le \mathbb{F}_2^N$ of block length $N > 0$ and dimension
$K = \dim_{\mathbb{F}_2} \mathcal{C} > 0$, any positive bit SNR $E_{\mathrm{b}} / N_0 > 0$, and
any transmitted codeword $c \in \mathcal{C}$,
$$P_{\mathrm{FE}}^{\mathrm{ML}}(\mathcal{C}, E_{\mathrm{b}} / N_0, c) \le
  \sum_{w=1}^{N} A_w(\mathcal{C})\, Q\!\left(\sqrt{2 w R \frac{E_{\mathrm{b}}}{N_0}}\right).$$ -/
theorem awgnBpskMlFer_le_unionBound {N : ℕ} {C : LinearCode (ZMod 2) (Fin N)}
    {ebN0 : ℝ} {c : Fin N → ZMod 2} (hN : 0 < N) (hK : 0 < Module.finrank (ZMod 2) C)
    (hebN0 : 0 < ebN0) (hc : c ∈ C) :
    awgnBpskMlFer C ebN0 c ≤ awgnBpskUnionBound C ebN0 := by
  classical
  rw [awgnBpskMlFer_eq_zero_codeword ebN0 hc, awgnBpskMlFer_def, awgnBpskUnionBound_def]
  set γs := codeRate C * ebN0
  have hγs : 0 < γs := mul_pos (codeRate_pos hN hK) hebN0
  let S : Finset (Fin N → ZMod 2) := Finset.univ.filter fun c' ↦ c' ∈ C ∧ c' ≠ 0
  let E : (Fin N → ZMod 2) → Set (Fin N → ℝ) := fun c' ↦
    {z : Fin N → ℝ |
      ∑ j : Fin N, (bpskModulate γs 0 j + z j - bpskModulate γs c' j) ^ 2 ≤
        ∑ j : Fin N, (z j) ^ 2}
  have hevent : mlErrorEvent C γs 0 = ⋃ c' ∈ S, E c' := by
    ext z
    simp only [S, E, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, mem_mlErrorEvent, exists_prop, and_assoc]
  have hmaps : ∀ c' ∈ S, hammingNorm c' ∈ Finset.Icc 1 N := fun c' hc' ↦
    Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr (Finset.mem_filter.mp hc').2.2),
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)⟩
  calc
    (awgnNoiseMeasure N).real (mlErrorEvent C γs 0)
      = (awgnNoiseMeasure N).real (⋃ c' ∈ S, E c') := by rw [hevent]
    _ ≤ ∑ c' ∈ S, (awgnNoiseMeasure N).real (E c') := measureReal_biUnion_finset_le S E
    _ = ∑ c' ∈ S, gaussianQ (Real.sqrt (2 * (hammingNorm c' : ℝ) * γs)) :=
        Finset.sum_congr rfl fun c' hc' ↦
          pairwiseError_measureReal_eq_gaussianQ hγs (Finset.mem_filter.mp hc').2.2
    _ = ∑ w ∈ Finset.Icc 1 N,
          ∑ c' ∈ S.filter (fun c' ↦ hammingNorm c' = w),
            gaussianQ (Real.sqrt (2 * (hammingNorm c' : ℝ) * γs)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ w ∈ Finset.Icc 1 N,
          ((C : Set (Fin N → ZMod 2)).weightDistribution w : ℝ) *
            gaussianQ (Real.sqrt (2 * (w : ℝ) * codeRate C * ebN0)) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [Finset.mem_Icc] at hw
        have hconst :
            ∑ c' ∈ S.filter (fun c' ↦ hammingNorm c' = w),
              gaussianQ (Real.sqrt (2 * (hammingNorm c' : ℝ) * γs)) =
            ((S.filter (fun c' ↦ hammingNorm c' = w)).card : ℝ) *
              gaussianQ (Real.sqrt (2 * (w : ℝ) * codeRate C * ebN0)) := by
          trans (∑ _c' ∈ S.filter (fun c' ↦ hammingNorm c' = w),
              gaussianQ (Real.sqrt (2 * (w : ℝ) * codeRate C * ebN0)))
          · refine Finset.sum_congr rfl fun c' hc' ↦ ?_
            rw [Finset.mem_filter] at hc'; congr 2; rw [hc'.2]; dsimp [γs]; ring
          · rw [Finset.sum_const, nsmul_eq_mul]
        have hfilt : (S.filter (fun c' ↦ hammingNorm c' = w)).card =
            (C : Set (Fin N → ZMod 2)).weightDistribution w := by
          rw [weightDistribution_linearCode_eq_card_filter]
          congr 1
          ext c'; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.Finite.mem_toFinset, SetLike.mem_coe]
          refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
          rintro rfl; simp only [hammingNorm_zero] at h; omega
        rw [hconst, hfilt]

/-! ### Joint Non-Vacuity Witness -/

/-- Concrete $[16, 2]_2$ row-merged polar code witness jointly instantiating `ValidRowMerges`,
`DisjointFrozenTargets`, `IsSystematicPreTransform`, `preTransformableIndices`, zero XOR overhead,
and the hypotheses of `awgnBpskMlFer_le_unionBound`. -/
theorem nonvacuity_rowMergedPolarCode_witness :
    ValidRowMerges ({3, 13} : Finset (Fin (2 ^ 4))) {(3, 14)} ∧
      DisjointFrozenTargets ({(3, 14)} : Finset (Fin (2 ^ 4) × Fin (2 ^ 4))) ∧
      IsSystematicPreTransform ({3, 13} : Finset (Fin (2 ^ 4)))
        (rowMergeMatrix {3, 13} {(3, 14)}) ∧
      (3 : Fin (2 ^ 4)) ∈ preTransformableIndices 4 {3, 13} ∧
      (14 : Fin (2 ^ 4)) ∈ weightIncreasingFrozen 4 {3, 13} 3 ∧
      totalDynamicFrozenXorCount ({3, 13} : Finset (Fin (2 ^ 4)))
        (rowMergeMatrix {3, 13} {(3, 14)}) = 0 ∧
      Module.finrank (ZMod 2) (rowMergedPolarCode 4 {3, 13} {(3, 14)}) = 2 ∧
      awgnBpskMlFer (rowMergedPolarCode 4 {3, 13} {(3, 14)}) 1 0 ≤
        awgnBpskUnionBound (rowMergedPolarCode 4 {3, 13} {(3, 14)}) 1 := by
  have hvalid : ValidRowMerges ({3, 13} : Finset (Fin (2 ^ 4))) {(3, 14)} := by
    simp [validRowMerges_iff]
  have hdisj : DisjointFrozenTargets ({(3, 14)} : Finset (Fin (2 ^ 4) × Fin (2 ^ 4))) := by
    simp [disjointFrozenTargets_iff]
  have hsys : IsSystematicPreTransform ({3, 13} : Finset (Fin (2 ^ 4)))
      (rowMergeMatrix {3, 13} {(3, 14)}) := isSystematicPreTransform_rowMergeMatrix hvalid
  have h14 : (14 : Fin (2 ^ 4)) ∈ weightIncreasingFrozen 4 {3, 13} 3 := by
    rw [mem_weightIncreasingFrozen_iff_xor_and]
    simp only [Nat.popcount_eq_length_bitIndices]; decide
  have h3min : (3 : Fin (2 ^ 4)) ∈ minWeightIndices 4 {3, 13} := by
    rw [minWeightIndices_eq_filter_inf' (by decide)]
    simp only [Nat.popcount_eq_length_bitIndices]; decide
  have h3pre : (3 : Fin (2 ^ 4)) ∈ preTransformableIndices 4 {3, 13} :=
    mem_preTransformableIndices_iff.mpr ⟨h3min, ⟨14, h14⟩⟩
  have hxor : totalDynamicFrozenXorCount ({3, 13} : Finset (Fin (2 ^ 4)))
      (rowMergeMatrix {3, 13} {(3, 14)}) = 0 :=
    totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero hdisj
  have hrank : Module.finrank (ZMod 2) (rowMergedPolarCode 4 {3, 13} {(3, 14)}) = 2 := by
    rw [finrank_rowMergedPolarCode hvalid]; decide
  have hub : awgnBpskMlFer (rowMergedPolarCode 4 {3, 13} {(3, 14)}) 1 0 ≤
      awgnBpskUnionBound (rowMergedPolarCode 4 {3, 13} {(3, 14)}) 1 := by
    refine awgnBpskMlFer_le_unionBound (by decide) ?_ zero_lt_one (Submodule.zero_mem _)
    rw [hrank]; omega
  exact ⟨hvalid, hdisj, hsys, h3pre, h14, hxor, hrank, hub⟩

end Papers.arxiv_2312_14749
