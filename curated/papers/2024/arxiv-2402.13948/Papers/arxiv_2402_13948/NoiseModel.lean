module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   "Improved Syndrome-based Neural Decoder for Linear Block Codes", arXiv:2402.13948 (v1),
   https://arxiv.org/abs/2402.13948, DOI: https://doi.org/10.1109/GLOBECOM54140.2023.10436980.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_13948.CodingStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive and Multiplicative AWGN Channel Models for SBND

Formalizes Section II.B (`Noise model`, `Globecom_v2.tex:80-108`) of De Boni Rovella and
Benammar (2024), *Improved Syndrome-based Neural Decoder for Linear Block Codes*
(`arXiv:2402.13948v1`), including the bit-error probability identities for binary-input AWGN
channels and the equivalent multiplicative noise formulation $\bsm{Y} = \bsm{X} \odot \bsm{Z}$
with $Z_i \sim \mathcal{N}(1, \sigma^2)$ (Richardson and Urbanke 2001, Lemma 1).

## Main declarations

* `Papers.arxiv_2402_13948.multiplicativeNoise`: multiplicative noise variable
  $\bsm{Z} = \bsm{X} \odot \bsm{Y}$ inverting BPSK modulation $\bsm{Y} = \bsm{X} \odot \bsm{Z}$.
* `Papers.arxiv_2402_13948.awgn_scalar_error_prob_decomposition`,
  `Papers.arxiv_2402_13948.awgn_scalar_error_prob_eq`, and
  `Papers.arxiv_2402_13948.awgn_scalar_error_prob_eq_of_uniform`: bit-error probability
  decomposition $\mathbb{P}(Y_i^s \neq X_i) = \mathbb{P}(N_i > 1) = \mathbb{P}(N_i < -1)$ under
  additive Gaussian noise $N_i \sim \mathcal{N}(0, \sigma^2)$.
* `Papers.arxiv_2402_13948.multiplicativeNoise_coord_hasLaw` and
  `Papers.arxiv_2402_13948.multiplicativeNoise_vector_hasLaw_and_indepFun`: equivalence of
  the additive model $\bsm{Y} = \bsm{X} + \bsm{N}$ ($N_i \stackrel{\mathrm{i.i.d.}}{\sim}
  \mathcal{N}(0, \sigma^2)$) and the multiplicative model $\bsm{Y} = \bsm{X} \odot \bsm{Z}$
  ($Z_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(1, \sigma^2)$ independent of $\bsm{X}$),
  together with a.s. magnitude preservation $|\bsm{Y}| = |\bsm{Z}|$ and hard-decision additivity
  $\bsm{Y}^b = \bsm{X}^b \oplus \bsm{Z}^b$.
* `Papers.arxiv_2402_13948.multiplicative_awgn_error_prob_eq`: bit-error probability
  simplification $\mathbb{P}(Y_i^s \neq X_i) = \mathbb{P}(Z_i < 0) = \mathbb{P}(N_i > 1)$.

## Source correspondence

* Section II.B (`Noise model`, `Globecom_v2.tex:80-91`, Eqs. 87-90):
  `awgn_scalar_error_prob_decomposition`, `awgn_scalar_error_prob_eq`,
  `awgn_scalar_error_prob_eq_of_uniform`.
* Section II.B (`Noise model`, `Globecom_v2.tex:93-108`, Eqs. 95-106, Richardson and Urbanke 2001
  Lemma 1): `multiplicativeNoise`, `hadamard_bpskVec_multiplicativeNoise`,
  `multiplicativeNoise_coord_hasLaw`, `multiplicativeNoise_vector_hasLaw_and_indepFun`,
  `multiplicative_awgn_error_prob_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_13948

/-! ### Measurability of hard-decision, BPSK, and Hadamard maps -/

/-- Scalar hard-decision slicer `bin : ℝ → ZMod 2` is measurable. -/
@[fun_prop]
theorem measurable_bin : Measurable bin := by
  have heq : bin = fun x : ℝ ↦ if 0 < x then (0 : ZMod 2) else 1 := funext bin_def
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- Componentwise hard-decision slicer `binVec : (ι → ℝ) → (ι → ZMod 2)` is measurable. -/
@[fun_prop]
theorem measurable_binVec {ι : Type*} : Measurable (binVec (ι := ι)) := by
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun x : ι → ℝ ↦ binVec x i) = fun x ↦ bin (x i) := funext fun x ↦ binVec_apply x i
  rw [heq]
  exact measurable_bin.comp (measurable_pi_apply i)

/-- Scalar BPSK modulator `bpsk : ZMod 2 → ℝ` is measurable. -/
@[fun_prop]
theorem measurable_bpsk : Measurable bpsk :=
  measurable_of_countable bpsk

/-- Componentwise BPSK modulator `bpskVec : (ι → ZMod 2) → (ι → ℝ)` is measurable. -/
@[fun_prop]
theorem measurable_bpskVec {ι : Type*} : Measurable (bpskVec (ι := ι)) := by
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun u : ι → ZMod 2 ↦ bpskVec u i) = fun u ↦ bpsk (u i) :=
    funext fun u ↦ bpskVec_apply u i
  rw [heq]
  exact measurable_bpsk.comp (measurable_pi_apply i)

/-- Scalar sign demapper `sign : ℝ → ℝ` is measurable. -/
@[fun_prop]
theorem measurable_sign : Measurable sign := by
  have heq : sign = fun x : ℝ ↦ bpsk (bin x) := funext sign_def
  rw [heq]
  exact measurable_bpsk.comp measurable_bin

/-- Componentwise sign demapper `signVec : (ι → ℝ) → (ι → ℝ)` is measurable. -/
@[fun_prop]
theorem measurable_signVec {ι : Type*} : Measurable (signVec (ι := ι)) := by
  have heq : signVec (ι := ι) = fun x ↦ bpskVec (binVec x) := funext signVec_def
  rw [heq]
  exact measurable_bpskVec.comp measurable_binVec

/-- Componentwise Hadamard product `hadamard` is jointly measurable. -/
@[fun_prop]
theorem measurable_hadamard {ι : Type*} :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ hadamard p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦ hadamard p.1 p.2 i) = fun p ↦ p.1 i * p.2 i :=
    funext fun p ↦ hadamard_apply p.1 p.2 i
  rw [heq]
  exact ((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)

/-! ### Multiplicative AWGN noise transformation -/

/-- Multiplicative noise vector $\bsm{Z} = \bsm{X} \odot \bsm{Y}$ inverting BPSK modulation
$\bsm{Y} = \bsm{X} \odot \bsm{Z}$ (`Globecom_v2.tex:95`). -/
def multiplicativeNoise {ι : Type*} (x y : ι → ℝ) : ι → ℝ :=
  hadamard x y

theorem multiplicativeNoise_def {ι : Type*} (x y : ι → ℝ) :
    multiplicativeNoise x y = hadamard x y := by
  unfold multiplicativeNoise; rfl

@[simp]
theorem multiplicativeNoise_apply {ι : Type*} (x y : ι → ℝ) (i : ι) :
    multiplicativeNoise x y i = x i * y i := by
  rw [multiplicativeNoise_def, hadamard_apply]

/-- For any binary vector $\bsm{x}^b$ and real output $\bsm{y}$,
$\bsm{x}^s \odot (\bsm{x}^s \odot \bsm{y}) = \bsm{y}$. -/
@[simp]
theorem hadamard_bpskVec_multiplicativeNoise {ι : Type*} (xb : ι → ZMod 2) (y : ι → ℝ) :
    hadamard (bpskVec xb) (multiplicativeNoise (bpskVec xb) y) = y := by
  ext i
  simp [← mul_assoc]

/-- Under additive noise $\bsm{y} = \bsm{x}^s + \bsm{n}$, the multiplicative noise equals
$\bsm{z} = \mathbf{1} + \bsm{x}^s \odot \bsm{n}$. -/
theorem multiplicativeNoise_bpskVec_add {ι : Type*} (xb : ι → ZMod 2) (n : ι → ℝ) :
    multiplicativeNoise (bpskVec xb) (bpskVec xb + n) = (fun _ ↦ 1) + hadamard (bpskVec xb) n := by
  ext i
  simp [mul_add]

/-! ### Gaussian symmetry and additive AWGN bit-error probability (Section II.B) -/

/-- Tail symmetry of $\mathcal{N}(0, v)$: $\mathbb{P}(N > 1) = \mathbb{P}(N < -1)$. -/
theorem gaussianReal_Ioi_one_eq_Iio_neg_one (v : ℝ≥0) :
    gaussianReal 0 v (Set.Ioi 1) = gaussianReal 0 v (Set.Iio (-1)) := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 1 = Set.Iio (-1) := by
    ext x
    simp [lt_neg]
  calc
    gaussianReal 0 v (Set.Ioi 1)
      = ((gaussianReal 0 v).map (fun x : ℝ ↦ -x)) (Set.Ioi 1) := by rw [hmap]
    _ = gaussianReal 0 v ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 1) :=
      Measure.map_apply measurable_neg measurableSet_Ioi
    _ = gaussianReal 0 v (Set.Iio (-1)) := by rw [hpre]

/-- Shifted Gaussian tail identity (`Globecom_v2.tex:108`): for $N \sim \mathcal{N}(0, v)$ and
$Z \sim \mathcal{N}(1, v)$, $\mathbb{P}(N > 1) = \mathbb{P}(Z < 0)$. -/
theorem gaussianReal_zero_Ioi_one_eq_one_Iio_zero (v : ℝ≥0) :
    gaussianReal 0 v (Set.Ioi 1) = gaussianReal 1 v (Set.Iio 0) := by
  have hmap : (gaussianReal 1 v).map (fun x : ℝ ↦ 1 - x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_const_sub (μ := 1) (v := v) 1
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioi 1 = Set.Iio 0 := by
    ext x
    simp
  calc
    gaussianReal 0 v (Set.Ioi 1)
      = ((gaussianReal 1 v).map (fun x : ℝ ↦ 1 - x)) (Set.Ioi 1) := by rw [hmap]
    _ = gaussianReal 1 v ((fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioi 1) :=
      Measure.map_apply (measurable_const.sub measurable_id) measurableSet_Ioi
    _ = gaussianReal 1 v (Set.Iio 0) := by rw [hpre]

private theorem gaussianReal_zero_Iic_neg_one_eq_Iio_neg_one {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Iic (-1)) = gaussianReal 0 v (Set.Iio (-1)) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hunion : Set.Iic (-1 : ℝ) = Set.Iio (-1) ∪ {-1} := by
    ext x
    simp [le_iff_lt_or_eq]
  rw [hunion, measure_union (by simp) (measurableSet_singleton _), measure_singleton, add_zero]

private theorem bpsk_event_union_univ {Ω : Type*} {X : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = -1) :
    {ω | X ω = -1} ∪ {ω | X ω = 1} = Set.univ := by
  ext ω
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact (hX ω).symm

private theorem bpsk_event_disjoint {Ω : Type*} (X : Ω → ℝ) :
    Disjoint {ω | X ω = -1} {ω | X ω = 1} := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  change X ω = -1 at h1
  change X ω = 1 at h2
  rw [h1] at h2
  norm_num at h2

/-- **Section II.B, additive AWGN error probability** (`Globecom_v2.tex:86-91`, Eqs. 87-90):
for an independent BPSK symbol $X_i \in \{\pm 1\}$ and Gaussian noise
$N_i \sim \mathcal{N}(0, \sigma^2)$ ($\sigma^2 > 0$) with $Y_i = X_i + N_i$,
$\mathbb{P}(Y_i^s \neq X_i) = \mathbb{P}(Y_i^s = 1, X_i = -1) + \mathbb{P}(Y_i^s = -1, X_i = 1)
= \mathbb{P}(N_i > 1)\,\mathbb{P}(X_i = -1) + \mathbb{P}(N_i < -1)\,\mathbb{P}(X_i = 1)$,
which simplifies to $\mathbb{P}(N_i > 1) = \mathbb{P}(N_i < -1)$ whenever
$\mathbb{P}(X_i = \pm 1) = 1/2$. -/
theorem awgn_scalar_error_prob_decomposition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω}
    {X N : Ω → ℝ} (hX_meas : Measurable X) (hX_bpsk : ∀ ω, X ω = 1 ∨ X ω = -1)
    {v : ℝ≥0} (hv : v ≠ 0) (hN : HasLaw N (gaussianReal 0 v) P)
    (hXN : IndepFun X N P) :
    P {ω | sign (X ω + N ω) ≠ X ω} =
      gaussianReal 0 v (Set.Ioi 1) * P {ω | X ω = -1} +
        gaussianReal 0 v (Set.Iio (-1)) * P {ω | X ω = 1} := by
  have h1 :
      {ω | sign (X ω + N ω) ≠ X ω} =
        ({ω | X ω = -1} ∩ {ω | 1 < N ω}) ∪ ({ω | X ω = 1} ∩ {ω | N ω ≤ -1}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    rcases hX_bpsk ω with hx | hx
    · rw [hx]
      constructor
      · intro hne
        right
        refine ⟨rfl, ?_⟩
        by_contra hgt
        push Not at hgt
        have hpos : 0 < 1 + N ω := by linarith
        exact hne (sign_of_pos hpos)
      · rintro (⟨h1, _⟩ | ⟨_, hle⟩)
        · norm_num at h1
        · have hnonpos : 1 + N ω ≤ 0 := by linarith
          rw [sign_of_nonpos hnonpos]
          norm_num
    · rw [hx]
      constructor
      · intro hne
        left
        refine ⟨rfl, ?_⟩
        by_contra hle
        push Not at hle
        have hnonpos : -1 + N ω ≤ 0 := by linarith
        exact hne (sign_of_nonpos hnonpos)
      · rintro (⟨_, hgt⟩ | ⟨h1, _⟩)
        · have hpos : 0 < -1 + N ω := by linarith
          rw [sign_of_pos hpos]
          norm_num
        · norm_num at h1
  have hdisj :
      Disjoint ({ω | X ω = -1} ∩ {ω | 1 < N ω}) ({ω | X ω = 1} ∩ {ω | N ω ≤ -1}) :=
    (bpsk_event_disjoint X).mono Set.inter_subset_left Set.inter_subset_left
  have hm_pos : MeasurableSet {ω | X ω = 1} := hX_meas (measurableSet_singleton 1)
  have hm_le : NullMeasurableSet {ω | N ω ≤ -1} P :=
    hN.aemeasurable.nullMeasurable measurableSet_Iic
  have hind1 : P ({ω | X ω = -1} ∩ {ω | 1 < N ω}) =
      P {ω | X ω = -1} * P {ω | 1 < N ω} :=
    hXN.measure_inter_preimage_eq_mul {-1} (Set.Ioi 1)
      (measurableSet_singleton (-1)) measurableSet_Ioi
  have hind2 : P ({ω | X ω = 1} ∩ {ω | N ω ≤ -1}) =
      P {ω | X ω = 1} * P {ω | N ω ≤ -1} :=
    hXN.measure_inter_preimage_eq_mul {1} (Set.Iic (-1))
      (measurableSet_singleton 1) measurableSet_Iic
  have hN_gt : P {ω | 1 < N ω} = gaussianReal 0 v (Set.Ioi 1) := by
    change P (N ⁻¹' Set.Ioi 1) = gaussianReal 0 v (Set.Ioi 1)
    rw [← Measure.map_apply_of_aemeasurable hN.aemeasurable measurableSet_Ioi, hN.map_eq]
  have hN_le : P {ω | N ω ≤ -1} = gaussianReal 0 v (Set.Iio (-1)) := by
    change P (N ⁻¹' Set.Iic (-1)) = gaussianReal 0 v (Set.Iio (-1))
    rw [← Measure.map_apply_of_aemeasurable hN.aemeasurable measurableSet_Iic, hN.map_eq,
      gaussianReal_zero_Iic_neg_one_eq_Iio_neg_one hv]
  rw [h1, measure_union₀ (hm_pos.nullMeasurableSet.inter hm_le) hdisj.aedisjoint,
    hind1, hind2, hN_gt, hN_le, mul_comm (P {ω | X ω = -1}), mul_comm (P {ω | X ω = 1})]

/-- Unconditional bit-error probability equality (`Globecom_v2.tex:90`): for any independent BPSK
symbol $X_i \in \{\pm 1\}$ and $N_i \sim \mathcal{N}(0, \sigma^2)$ ($\sigma^2 > 0$),
$\mathbb{P}(Y_i^s \neq X_i) = \mathbb{P}(N_i > 1) = \mathbb{P}(N_i < -1)$. -/
theorem awgn_scalar_error_prob_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N : Ω → ℝ} (hX_meas : Measurable X) (hX_bpsk : ∀ ω, X ω = 1 ∨ X ω = -1)
    {v : ℝ≥0} (hv : v ≠ 0) (hN : HasLaw N (gaussianReal 0 v) P)
    (hXN : IndepFun X N P) :
    P {ω | sign (X ω + N ω) ≠ X ω} = P {ω | 1 < N ω} ∧
      P {ω | 1 < N ω} = P {ω | N ω < -1} := by
  have hm_pos : MeasurableSet {ω | X ω = 1} := hX_meas (measurableSet_singleton 1)
  have hsum_one : P {ω | X ω = -1} + P {ω | X ω = 1} = 1 := by
    rw [← measure_union (bpsk_event_disjoint X) hm_pos, bpsk_event_union_univ hX_bpsk, measure_univ]
  have hN_gt : P {ω | 1 < N ω} = gaussianReal 0 v (Set.Ioi 1) := by
    change P (N ⁻¹' Set.Ioi 1) = gaussianReal 0 v (Set.Ioi 1)
    rw [← Measure.map_apply_of_aemeasurable hN.aemeasurable measurableSet_Ioi, hN.map_eq]
  have hN_lt : P {ω | N ω < -1} = gaussianReal 0 v (Set.Iio (-1)) := by
    change P (N ⁻¹' Set.Iio (-1)) = gaussianReal 0 v (Set.Iio (-1))
    rw [← Measure.map_apply_of_aemeasurable hN.aemeasurable measurableSet_Iio, hN.map_eq]
  rw [awgn_scalar_error_prob_decomposition hX_meas hX_bpsk hv hN hXN,
    ← gaussianReal_Ioi_one_eq_Iio_neg_one v, ← mul_add, hsum_one, mul_one, hN_gt, hN_lt,
    gaussianReal_Ioi_one_eq_Iio_neg_one v]
  exact ⟨rfl, rfl⟩

/-- **Section II.B, symmetric BPSK bit-error probability** (`Globecom_v2.tex:89-90`, Eqs. 89-90):
under $\mathbb{P}(X_i = -1) = \mathbb{P}(X_i = 1) = 1/2$, the weighted decomposition reduces to
$\frac{1}{2}\mathbb{P}(N_i > 1) + \frac{1}{2}\mathbb{P}(N_i < -1) = \mathbb{P}(N_i > 1) =
\mathbb{P}(N_i < -1)$. -/
theorem awgn_scalar_error_prob_eq_of_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N : Ω → ℝ} (hX_meas : Measurable X) (hX_bpsk : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hX_neg : P {ω | X ω = -1} = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : P {ω | X ω = 1} = (2 : ℝ≥0∞)⁻¹)
    {v : ℝ≥0} (hv : v ≠ 0) (hN : HasLaw N (gaussianReal 0 v) P)
    (hXN : IndepFun X N P) :
    P {ω | sign (X ω + N ω) ≠ X ω} =
      gaussianReal 0 v (Set.Ioi 1) * (2 : ℝ≥0∞)⁻¹ +
        gaussianReal 0 v (Set.Iio (-1)) * (2 : ℝ≥0∞)⁻¹ ∧
      gaussianReal 0 v (Set.Ioi 1) * (2 : ℝ≥0∞)⁻¹ +
        gaussianReal 0 v (Set.Iio (-1)) * (2 : ℝ≥0∞)⁻¹ = P {ω | 1 < N ω} ∧
      P {ω | 1 < N ω} = P {ω | N ω < -1} := by
  have hdec := awgn_scalar_error_prob_decomposition hX_meas hX_bpsk hv hN hXN
  rw [hX_neg, hX_pos] at hdec
  have heq := awgn_scalar_error_prob_eq hX_meas hX_bpsk hv hN hXN
  exact ⟨hdec, hdec.symm.trans heq.1, heq.2⟩

/-! ### Equivalence of additive and multiplicative AWGN models (Richardson & Urbanke 2001) -/

/-- **Richardson & Urbanke (2001), Lemma 1 — coordinate law** (`Globecom_v2.tex:95-104`):
if $X_i = \mathrm{bpsk}(X_i^b)$ is independent of $N_i \sim \mathcal{N}(0, v)$, then the
multiplicative noise $Z_i = X_i (X_i + N_i)$ has Gaussian distribution $\mathcal{N}(1, v)$. -/
theorem multiplicativeNoise_coord_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xb : Ω → ZMod 2} (hXb : Measurable Xb)
    {Ni : Ω → ℝ} {v : ℝ≥0} (hNi : HasLaw Ni (gaussianReal 0 v) P)
    (hInd : IndepFun Xb Ni P) :
    HasLaw (fun ω ↦ bpsk (Xb ω) * (bpsk (Xb ω) + Ni ω)) (gaussianReal 1 v) P := by
  have hZ_aem : AEMeasurable (fun ω ↦ bpsk (Xb ω) * (bpsk (Xb ω) + Ni ω)) P :=
    (measurable_bpsk.comp hXb).aemeasurable.mul
      ((measurable_bpsk.comp hXb).aemeasurable.add hNi.aemeasurable)
  refine ⟨hZ_aem, ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hZ_aem hs]
  have h0 : HasLaw (fun ω ↦ 1 + Ni ω) (gaussianReal 1 v) P := by
    simpa using gaussianReal_const_add hNi 1
  have h1 : HasLaw (fun ω ↦ 1 - Ni ω) (gaussianReal 1 v) P := by
    simpa using gaussianReal_const_sub hNi 1
  have huniv : {ω | Xb ω = 0} ∪ {ω | Xb ω = 1} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    generalize Xb ω = b; revert b; decide
  have hdisj : Disjoint {ω | Xb ω = 0} {ω | Xb ω = 1} := by
    rw [Set.disjoint_left]
    intro ω h0' h1'
    change Xb ω = 0 at h0'
    change Xb ω = 1 at h1'
    rw [h0'] at h1'
    exact zero_ne_one h1'
  have hpart :
      ((fun ω ↦ bpsk (Xb ω) * (bpsk (Xb ω) + Ni ω)) ⁻¹' s) =
        ({ω | Xb ω = 0} ∩ ((fun ω ↦ 1 + Ni ω) ⁻¹' s)) ∪
          ({ω | Xb ω = 1} ∩ ((fun ω ↦ 1 - Ni ω) ⁻¹' s)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hb : Xb ω = 0 ∨ Xb ω = 1 := by generalize Xb ω = b; revert b; decide
    rcases hb with h | h
    · simp [h]
    · simp only [h, one_ne_zero, false_and, false_or, true_and, bpsk_one, neg_one_mul]
      have hneg : -(-1 + Ni ω) = 1 - Ni ω := by ring
      rw [hneg]
  have hm1 : MeasurableSet {ω | Xb ω = 1} := hXb (measurableSet_singleton 1)
  have hsum : P {ω | Xb ω = 0} + P {ω | Xb ω = 1} = 1 := by
    rw [← measure_union hdisj hm1, huniv, measure_univ]
  have hind0 :
      P ({ω | Xb ω = 0} ∩ ((fun ω ↦ 1 + Ni ω) ⁻¹' s)) =
        P {ω | Xb ω = 0} * P ((fun ω ↦ 1 + Ni ω) ⁻¹' s) :=
    hInd.measure_inter_preimage_eq_mul {0} ((fun x : ℝ ↦ 1 + x) ⁻¹' s)
      (measurableSet_singleton 0) ((measurable_const.add measurable_id) hs)
  have hind1 :
      P ({ω | Xb ω = 1} ∩ ((fun ω ↦ 1 - Ni ω) ⁻¹' s)) =
        P {ω | Xb ω = 1} * P ((fun ω ↦ 1 - Ni ω) ⁻¹' s) :=
    hInd.measure_inter_preimage_eq_mul {1} ((fun x : ℝ ↦ 1 - x) ⁻¹' s)
      (measurableSet_singleton 1) ((measurable_const.sub measurable_id) hs)
  have hlaw0 : P ((fun ω ↦ 1 + Ni ω) ⁻¹' s) = gaussianReal 1 v s := by
    rw [← Measure.map_apply_of_aemeasurable h0.aemeasurable hs, h0.map_eq]
  have hlaw1 : P ((fun ω ↦ 1 - Ni ω) ⁻¹' s) = gaussianReal 1 v s := by
    rw [← Measure.map_apply_of_aemeasurable h1.aemeasurable hs, h1.map_eq]
  rw [hpart, measure_union₀ (hm1.nullMeasurableSet.inter (h1.aemeasurable.nullMeasurable hs))
      (hdisj.mono Set.inter_subset_left Set.inter_subset_left).aedisjoint,
    hind0, hind1, hlaw0, hlaw1, ← add_mul, hsum, one_mul]

/-- **Section II.B, vector multiplicative AWGN model** (`Globecom_v2.tex:94-107`):
for any binary codeword random vector $\bsm{X}^b : \Omega \to (\iota \to \mathbb{F}_2)$
independent of i.i.d. additive Gaussian noise
$\bsm{N} \sim \mathcal{N}(0, v)^{\otimes \iota}$ ($v \neq 0$) on a finite index type $\iota$,
the multiplicative noise $\bsm{Z} = \bsm{X}^s \odot (\bsm{X}^s + \bsm{N})$ satisfies:
1. $\bsm{Y} = \bsm{X}^s \odot \bsm{Z}$,
2. $\bsm{Z} \sim \mathcal{N}(1, v)^{\otimes \iota}$ (i.i.d. $\mathcal{N}(1, v)$ coordinates) and
   $\bsm{Z}$ is independent of $\bsm{X}^b$,
3. Almost surely, $Z_i \neq 0$, $|\bsm{Y}| = |\bsm{Z}|$, and
   $\bsm{Y}^b = \bsm{X}^b \oplus \bsm{Z}^b$. -/
theorem multiplicativeNoise_vector_hasLaw_and_indepFun {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {Xb : Ω → ι → ZMod 2} (hXb : Measurable Xb)
    {N : Ω → ι → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hN : HasLaw N (Measure.pi fun _ : ι ↦ gaussianReal 0 v) P)
    (hInd : IndepFun Xb N P) :
    let Y := fun ω ↦ bpskVec (Xb ω) + N ω
    let Z := fun ω ↦ multiplicativeNoise (bpskVec (Xb ω)) (Y ω)
    (∀ ω, Y ω = hadamard (bpskVec (Xb ω)) (Z ω)) ∧
    HasLaw Z (Measure.pi fun _ : ι ↦ gaussianReal 1 v) P ∧
    IndepFun Xb Z P ∧
    (∀ᵐ ω ∂P, ∀ i, Z ω i ≠ 0) ∧
    (∀ᵐ ω ∂P, (fun i ↦ |Y ω i|) = (fun i ↦ |Z ω i|) ∧
      binVec (Y ω) = Xb ω + binVec (Z ω)) := by
  intro Y Z
  classical
  have hZ_aem : AEMeasurable Z P := by
    refine AEMeasurable.of_eval fun i ↦ ?_
    have heq : (fun ω ↦ Z ω i) = fun ω ↦ bpsk (Xb ω i) * (bpsk (Xb ω i) + N ω i) := by
      ext ω
      simp [Z, Y]
    rw [heq]
    exact (measurable_bpsk.comp ((measurable_pi_apply i).comp hXb)).aemeasurable.mul
      ((measurable_bpsk.comp ((measurable_pi_apply i).comp hXb)).aemeasurable.add
        ((measurable_pi_apply i).comp_aemeasurable hN.aemeasurable))
  have hY_eq : ∀ ω, Y ω = hadamard (bpskVec (Xb ω)) (Z ω) := fun ω ↦
    (hadamard_bpskVec_multiplicativeNoise (Xb ω) (Y ω)).symm
  have hjoint : P.map (fun ω ↦ (Xb ω, Z ω)) =
      (P.map Xb).prod (Measure.pi fun _ : ι ↦ gaussianReal 1 v) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable (hXb.aemeasurable.prodMk hZ_aem) (hs.prod ht)]
    have hpre : ((fun ω ↦ (Xb ω, Z ω)) ⁻¹' (s ×ˢ t)) =
        ⋃ xb ∈ (Finset.univ.filter (· ∈ s)), ({ω | Xb ω = xb} ∩ (Z ⁻¹' t)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Xb ω, h1, rfl, h2⟩, fun ⟨xb, h1, h2, h3⟩ ↦ ⟨h2 ▸ h1, h3⟩⟩
    have hdisj : (Finset.univ.filter (· ∈ s) : Set (ι → ZMod 2)).Pairwise
        (Function.onFun (AEDisjoint P) fun xb ↦ {ω | Xb ω = xb} ∩ (Z ⁻¹' t)) := by
      intro x _ y _ hxy
      refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hxy (h1.1.symm.trans h2.1)
    rw [hpre, measure_biUnion_finset₀ hdisj (fun xb _ ↦
      (hXb (measurableSet_singleton xb)).nullMeasurableSet.inter (hZ_aem.nullMeasurable ht))]
    have hterm : ∀ xb : ι → ZMod 2,
        P ({ω | Xb ω = xb} ∩ (Z ⁻¹' t)) =
          P {ω | Xb ω = xb} * (Measure.pi fun _ : ι ↦ gaussianReal 1 v) t := by
      intro xb
      let φ : (ι → ℝ) → (ι → ℝ) := fun n i ↦ bpsk (xb i) * (bpsk (xb i) + n i)
      have hφ_meas : Measurable φ :=
        Measurable.of_eval fun i ↦ measurable_const.mul (measurable_const.add
          (measurable_pi_apply i))
      have hinter : {ω | Xb ω = xb} ∩ (Z ⁻¹' t) = {ω | Xb ω = xb} ∩ (N ⁻¹' (φ ⁻¹' t)) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
        · convert h2 using 1
          ext i
          simp [φ, Z, Y, h1]
        · convert h2 using 1
          ext i
          simp [φ, Z, Y, h1]
      have hφ_law : (Measure.pi fun _ : ι ↦ gaussianReal 0 v).map φ =
          Measure.pi fun _ : ι ↦ gaussianReal 1 v := by
        symm
        refine Measure.pi_eq fun E hE ↦ ?_
        rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hE)]
        have hpreE : φ ⁻¹' Set.univ.pi E =
            Set.univ.pi (fun i ↦ (fun x : ℝ ↦ bpsk (xb i) * (bpsk (xb i) + x)) ⁻¹' E i) := by
          ext n
          simp [φ]
        rw [hpreE, Measure.pi_pi]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcoord : (gaussianReal 0 v).map (fun x : ℝ ↦ bpsk (xb i) * (bpsk (xb i) + x)) =
            gaussianReal 1 v := by
          have hb : xb i = 0 ∨ xb i = 1 := by generalize xb i = b; revert b; decide
          rcases hb with h | h
          · simp only [h, bpsk_zero, one_mul]
            simpa [add_comm] using gaussianReal_map_const_add (μ := 0) (v := v) 1
          · simp only [h, bpsk_one, neg_one_mul]
            have hneg : (fun x : ℝ ↦ -(-1 + x)) = (fun x : ℝ ↦ 1 - x) := by ext x; ring
            rw [hneg]
            simpa using gaussianReal_map_const_sub (μ := 0) (v := v) 1
        rw [← hcoord]
        exact (Measure.map_apply (measurable_const.mul (measurable_const.add measurable_id))
          (hE i)).symm
      rw [hinter]
      change P (Xb ⁻¹' {xb} ∩ N ⁻¹' (φ ⁻¹' t)) =
        P (Xb ⁻¹' {xb}) * (Measure.pi fun _ : ι ↦ gaussianReal 1 v) t
      rw [hInd.measure_inter_preimage_eq_mul {xb} (φ ⁻¹' t)
        (measurableSet_singleton xb) (hφ_meas ht),
        ← Measure.map_apply_of_aemeasurable hN.aemeasurable (hφ_meas ht), hN.map_eq,
        ← Measure.map_apply hφ_meas ht, hφ_law]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum_s : ∑ xb ∈ Finset.univ.filter (· ∈ s), P {ω | Xb ω = xb} = P (Xb ⁻¹' s) := by
      have hdisj_s : (Finset.univ.filter (· ∈ s) : Set (ι → ZMod 2)).PairwiseDisjoint
          fun xb ↦ Xb ⁻¹' {xb} := by
        intro x _ y _ hxy
        change Disjoint (Xb ⁻¹' {x}) (Xb ⁻¹' {y})
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hxy (h1.symm.trans h2)
      change ∑ xb ∈ Finset.univ.filter (· ∈ s), P (Xb ⁻¹' {xb}) = P (Xb ⁻¹' s)
      rw [← measure_biUnion_finset hdisj_s (fun xb _ ↦ hXb (measurableSet_singleton xb))]
      congr 1
      ext ω
      simp
    rw [hsum_s, Measure.map_apply hXb hs]
  have hZ_law : HasLaw Z (Measure.pi fun _ : ι ↦ gaussianReal 1 v) P := by
    refine ⟨hZ_aem, ?_⟩
    have hsnd : (P.map (fun ω ↦ (Xb ω, Z ω))).snd = P.map Z :=
      Measure.snd_map_prodMk₀ hXb.aemeasurable hZ_aem
    rw [← hsnd, hjoint, Measure.snd_prod]
  have hXZ_indep : IndepFun Xb Z P :=
    (indepFun_iff_map_prod_eq_prod_map_map hXb.aemeasurable hZ_aem).mpr
      (by rw [hjoint, hZ_law.map_eq])
  have hZ_ne_zero : ∀ᵐ ω ∂P, ∀ i, Z ω i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have hZi : HasLaw (fun ω ↦ Z ω i) (gaussianReal 1 v) P := by
      have heval : (Measure.pi fun _ : ι ↦ gaussianReal 1 v).map (fun f : ι → ℝ ↦ f i) =
          gaussianReal 1 v := by
        simp [Measure.pi_map_eval]
      exact HasLaw.comp ⟨(measurable_pi_apply i).aemeasurable, heval⟩ hZ_law
    have : NullSingletonClass (gaussianReal 1 v) := nullSingletonClass_gaussianReal hv
    rw [ae_iff]
    simp only [ne_eq, not_not]
    change P ((fun ω ↦ Z ω i) ⁻¹' {0}) = 0
    rw [← Measure.map_apply_of_aemeasurable hZi.aemeasurable (measurableSet_singleton 0),
      hZi.map_eq, measure_singleton]
  have hY_props : ∀ᵐ ω ∂P, (fun i ↦ |Y ω i|) = (fun i ↦ |Z ω i|) ∧
      binVec (Y ω) = Xb ω + binVec (Z ω) := by
    filter_upwards [hZ_ne_zero] with ω hω
    refine ⟨?_, ?_⟩
    · ext i
      rw [hY_eq ω, abs_hadamard_bpskVec]
    · rw [hY_eq ω, binVec_hadamard_bpskVec hω]
  exact ⟨hY_eq, hZ_law, hXZ_indep, hZ_ne_zero, hY_props⟩

/-- **Section II.B, multiplicative error probability** (`Globecom_v2.tex:106`, Eq. 106):
for $\bsm{Y} = \bsm{X}^s + \bsm{N}$ and $\bsm{Z} = \bsm{X}^s \odot \bsm{Y}$,
$\mathbb{P}(Y_i^s \neq X_i) = \mathbb{P}(Z_i < 0) = \mathbb{P}(N_i > 1)$. -/
theorem multiplicative_awgn_error_prob_eq {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {Xb : Ω → ι → ZMod 2} (hXb : Measurable Xb)
    {N : Ω → ι → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hN : HasLaw N (Measure.pi fun _ : ι ↦ gaussianReal 0 v) P)
    (hInd : IndepFun Xb N P) (i : ι) :
    let Y := fun ω ↦ bpskVec (Xb ω) + N ω
    let Z := fun ω ↦ multiplicativeNoise (bpskVec (Xb ω)) (Y ω)
    P {ω | sign (Y ω i) ≠ bpsk (Xb ω i)} = P {ω | Z ω i < 0} ∧
      P {ω | Z ω i < 0} = P {ω | 1 < N ω i} := by
  intro Y Z
  classical
  have hXi_meas : Measurable (fun ω ↦ bpsk (Xb ω i)) :=
    measurable_bpsk.comp ((measurable_pi_apply i).comp hXb)
  have hXi_bpsk : ∀ ω, bpsk (Xb ω i) = 1 ∨ bpsk (Xb ω i) = -1 := by
    intro ω
    have hb : Xb ω i = 0 ∨ Xb ω i = 1 := by generalize Xb ω i = b; revert b; decide
    rcases hb with h | h <;> simp [h]
  have hNi : HasLaw (fun ω ↦ N ω i) (gaussianReal 0 v) P := by
    have heval : (Measure.pi fun _ : ι ↦ gaussianReal 0 v).map (fun f : ι → ℝ ↦ f i) =
        gaussianReal 0 v := by
      simp [Measure.pi_map_eval]
    exact HasLaw.comp ⟨(measurable_pi_apply i).aemeasurable, heval⟩ hN
  have hXiNi : IndepFun (fun ω ↦ bpsk (Xb ω i)) (fun ω ↦ N ω i) P :=
    hInd.comp (measurable_bpsk.comp (measurable_pi_apply i)) (measurable_pi_apply i)
  have herr := (awgn_scalar_error_prob_eq hXi_meas hXi_bpsk hv hNi hXiNi).1
  have hZi_raw := multiplicativeNoise_coord_hasLaw ((measurable_pi_apply i).comp hXb) hNi
    (hInd.comp (measurable_pi_apply i) (measurable_pi_apply i))
  have hZi_eq : (fun ω ↦ bpsk (((fun f ↦ f i) ∘ Xb) ω) *
      (bpsk (((fun f ↦ f i) ∘ Xb) ω) + N ω i)) = fun ω ↦ Z ω i := by
    ext ω
    simp [Z, Y]
  have hZi : HasLaw (fun ω ↦ Z ω i) (gaussianReal 1 v) P := hZi_eq ▸ hZi_raw
  have hZ_lt : P {ω | Z ω i < 0} = gaussianReal 1 v (Set.Iio 0) := by
    change P ((fun ω ↦ Z ω i) ⁻¹' Set.Iio 0) = gaussianReal 1 v (Set.Iio 0)
    rw [← Measure.map_apply_of_aemeasurable hZi.aemeasurable measurableSet_Iio, hZi.map_eq]
  have hN_gt : P {ω | 1 < N ω i} = gaussianReal 0 v (Set.Ioi 1) := by
    change P ((fun ω ↦ N ω i) ⁻¹' Set.Ioi 1) = gaussianReal 0 v (Set.Ioi 1)
    rw [← Measure.map_apply_of_aemeasurable hNi.aemeasurable measurableSet_Ioi, hNi.map_eq]
  refine ⟨?_, ?_⟩
  · simpa [Y, bpskVec_apply, Pi.add_apply, hZ_lt, hN_gt,
      gaussianReal_zero_Ioi_one_eq_one_Iio_zero v] using herr
  · rw [hZ_lt, hN_gt, gaussianReal_zero_Ioi_one_eq_one_Iio_zero v]

end Papers.arxiv_2402_13948
