module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, "Gauss Circle Lattices with
   Geometric Convolutions for Synthesizing High Dimensional Image-Source Room Impulse
   Responses", arXiv:2606.04358, https://arxiv.org/abs/2606.04358. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04358.ImageSourceCount
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Fin


/-!
# Phase-Flip Reflection Weights, Echo Density Profile, and Schroeder Energy Decay Curve

Formalization of the phase-inverted reflection weight identities (`FIG:INVERSE_GCP_HIGH_REFL`) and
room impulse response (RIR) statistical metrics — the Abel–Huang echo density profile $\eta(t)$,
Schroeder reverse-integration Energy Decay Curve (EDC), decibel EDC, and P50 energy percentile
index (`SEC:INTRO`, `SEC:EXP`, `FIG:FORWARD_INVERSE_GCP`, `FIG:INVERSE_GCP_HIGH_REFL`,
`FIG:RIR_RT60_CTR_SAMPLE`) — from Yuancheng Luo, *Gauss Circle Lattices with Geometric Convolutions
for Synthesizing High Dimensional Image-Source Room Impulse Responses* (`arXiv:2606.04358v2`),
under standard Lean axioms.

## Main declarations

- `reflWeight1D_neg_both`, `reflWeight1D_neg_pos`, `reflWeight1D_neg_neg`,
  `reflWeight_neg_both`, `reflWeight_neg_pos`, `reflWeight_alt`: exact sign-factor transformations
  of 1D and $N$-dimensional image-source wall-reflection weights under all-wall, positive-wall,
  and alternating-wall phase inversions (`FIG:INVERSE_GCP_HIGH_REFL`).
- `gaussianTailFraction`, `windowRMS`, `echoDensity`: Abel–Huang echo density profile $\eta(t)$
  measuring the fraction of window samples exceeding one root-mean-square standard deviation
  normalized by the Gaussian tail fraction $\mathrm{erfc}(1/\sqrt{2})$, together with bounds
  $0 \le \eta(w) \le 1 / \mathrm{erfc}(1/\sqrt{2})$ and vanishing on constant windows.
- `schroederEDC`, `schroederEDCDb`, `p50EnergyIndex`: Schroeder reverse-integration energy decay
  curve $E(n) = \sum_{m \ge n} h(m)^2$, normalized logarithmic decay $10 \log_{10}(E(n)/E(0))$,
  and the P50 median-energy sample index $n_{50} = \min \{n \le M : 2 E(n) \le E(0)\}$.
-/

@[expose] public section

namespace Papers.arxiv_2606_04358

open scoped BigOperators

/-! ### Phase-Flip Reflection Weight Identities -/

section PhaseFlipWeights

/-- Phase-flipping both positive and negative wall reflection coefficients multiplies the 1D
reflection weight by `(-1) ^ m.natAbs`. -/
theorem reflWeight1D_neg_both (γPos γNeg : ℂ) (m : ℤ) :
    reflWeight1D (-γPos) (-γNeg) m = (-1 : ℂ) ^ m.natAbs * reflWeight1D γPos γNeg m := by
  rw [reflWeight1D_def, reflWeight1D_def, neg_eq_neg_one_mul γPos, neg_eq_neg_one_mul γNeg,
    mul_pow, mul_pow]
  calc
    (-1 : ℂ) ^ posWallCount m * γPos ^ posWallCount m *
        ((-1 : ℂ) ^ negWallCount m * γNeg ^ negWallCount m) =
      ((-1 : ℂ) ^ posWallCount m * (-1 : ℂ) ^ negWallCount m) *
        (γPos ^ posWallCount m * γNeg ^ negWallCount m) := by ring
    _ = (-1 : ℂ) ^ (posWallCount m + negWallCount m) *
          (γPos ^ posWallCount m * γNeg ^ negWallCount m) := by rw [← pow_add]
    _ = (-1 : ℂ) ^ m.natAbs * (γPos ^ posWallCount m * γNeg ^ negWallCount m) := by
          rw [posWallCount_add_negWallCount]

/-- Phase-flipping only the positive-wall reflection coefficient multiplies the 1D reflection
weight by `(-1) ^ posWallCount m`. -/
theorem reflWeight1D_neg_pos (γPos γNeg : ℂ) (m : ℤ) :
    reflWeight1D (-γPos) γNeg m = (-1 : ℂ) ^ posWallCount m * reflWeight1D γPos γNeg m := by
  rw [reflWeight1D_def, reflWeight1D_def, neg_eq_neg_one_mul γPos, mul_pow]
  ring

/-- Phase-flipping only the negative-wall reflection coefficient multiplies the 1D reflection
weight by `(-1) ^ negWallCount m`. -/
theorem reflWeight1D_neg_neg (γPos γNeg : ℂ) (m : ℤ) :
    reflWeight1D γPos (-γNeg) m = (-1 : ℂ) ^ negWallCount m * reflWeight1D γPos γNeg m := by
  rw [reflWeight1D_def, reflWeight1D_def, neg_eq_neg_one_mul γNeg, mul_pow]
  ring

/-- Phase-flipping all positive and negative wall reflection coefficients across `N` dimensions
multiplies `reflWeight γPos γNeg ν` by `(-1) ^ ∑ n, (ν n).natAbs`. -/
theorem reflWeight_neg_both {N : ℕ} (γPos γNeg : Fin N → ℂ) (ν : Fin N → ℤ) :
    reflWeight (-γPos) (-γNeg) ν =
      (-1 : ℂ) ^ (∑ n : Fin N, (ν n).natAbs) * reflWeight γPos γNeg ν := by
  rw [reflWeight_def, reflWeight_def]
  have hcongr :
      (∏ n : Fin N, reflWeight1D ((-γPos) n) ((-γNeg) n) (ν n)) =
        ∏ n : Fin N, ((-1 : ℂ) ^ (ν n).natAbs * reflWeight1D (γPos n) (γNeg n) (ν n)) :=
    Finset.prod_congr rfl fun n _ ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, reflWeight1D_neg_both]
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Phase-flipping all positive-wall reflection coefficients across `N` dimensions multiplies
`reflWeight γPos γNeg ν` by `(-1) ^ ∑ n, posWallCount (ν n)`. -/
theorem reflWeight_neg_pos {N : ℕ} (γPos γNeg : Fin N → ℂ) (ν : Fin N → ℤ) :
    reflWeight (-γPos) γNeg ν =
      (-1 : ℂ) ^ (∑ n : Fin N, posWallCount (ν n)) * reflWeight γPos γNeg ν := by
  rw [reflWeight_def, reflWeight_def]
  have hcongr :
      (∏ n : Fin N, reflWeight1D ((-γPos) n) (γNeg n) (ν n)) =
        ∏ n : Fin N, ((-1 : ℂ) ^ posWallCount (ν n) * reflWeight1D (γPos n) (γNeg n) (ν n)) :=
    Finset.prod_congr rfl fun n _ ↦ by
      rw [Pi.neg_apply, reflWeight1D_neg_pos]
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Alternating dimension-dependent sign flips `(-1) ^ (n.val + 1) * γPos n` and
`(-1) ^ (n.val + 2) * γNeg n` multiply `reflWeight γPos γNeg ν` by the exact cumulative parity
factor across all axes. -/
theorem reflWeight_alt {N : ℕ} (γPos γNeg : Fin N → ℂ) (ν : Fin N → ℤ) :
    reflWeight (fun n : Fin N ↦ (-1 : ℂ) ^ (n.val + 1) * γPos n)
        (fun n : Fin N ↦ (-1 : ℂ) ^ (n.val + 2) * γNeg n) ν =
      (-1 : ℂ) ^ (∑ n : Fin N,
        ((n.val + 1) * posWallCount (ν n) + (n.val + 2) * negWallCount (ν n))) *
        reflWeight γPos γNeg ν := by
  rw [reflWeight_def, reflWeight_def]
  have hcongr :
      (∏ n : Fin N,
          reflWeight1D ((-1 : ℂ) ^ (n.val + 1) * γPos n)
            ((-1 : ℂ) ^ (n.val + 2) * γNeg n) (ν n)) =
        ∏ n : Fin N,
          ((-1 : ℂ) ^ ((n.val + 1) * posWallCount (ν n) + (n.val + 2) * negWallCount (ν n)) *
            reflWeight1D (γPos n) (γNeg n) (ν n)) := by
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [reflWeight1D_def, reflWeight1D_def, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
    ring
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end PhaseFlipWeights

/-! ### Abel–Huang Echo Density Profile -/

section EchoDensity

/-- Gaussian tail probability $\mathrm{erfc}(1/\sqrt{2}) = \mathbb{P}(|Z| > 1)$ for a standard
normal random variable $Z \sim \mathcal{N}(0, 1)$, used as the normalization constant in the
Abel–Huang echo density profile. -/
noncomputable def gaussianTailFraction : ℝ :=
  TauCeti.Real.erfc (1 / Real.sqrt 2)

/-- Defining formula for `gaussianTailFraction`. -/
lemma gaussianTailFraction_def :
    gaussianTailFraction = TauCeti.Real.erfc (1 / Real.sqrt 2) := rfl

/-- Strict positivity of `gaussianTailFraction`. -/
theorem gaussianTailFraction_pos : 0 < gaussianTailFraction :=
  TauCeti.Real.erfc_pos _

/-- Strict upper bound `gaussianTailFraction < 2`. -/
theorem gaussianTailFraction_lt_two : gaussianTailFraction < 2 :=
  TauCeti.Real.erfc_lt_two _

/-- Strict upper bound `gaussianTailFraction < 1` since `0 < 1 / Real.sqrt 2`. -/
theorem gaussianTailFraction_lt_one : gaussianTailFraction < 1 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
  rw [gaussianTailFraction_def]
  exact (TauCeti.Real.strictAnti_erfc hpos).trans_eq TauCeti.Real.erfc_zero

/-- Root-mean-square (RMS) amplitude $\sqrt{\frac{1}{W} \sum_{i=0}^{W-1} w_i^2}$ of a finite
signal window `w : Fin W → ℝ`. -/
noncomputable def windowRMS {W : ℕ} (w : Fin W → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin W, w i ^ 2) / (W : ℝ))

/-- Defining formula for `windowRMS`. -/
lemma windowRMS_def {W : ℕ} (w : Fin W → ℝ) :
    windowRMS w = Real.sqrt ((∑ i : Fin W, w i ^ 2) / (W : ℝ)) := rfl

/-- An empty window has zero RMS amplitude. -/
@[simp] theorem windowRMS_zero_len (w : Fin 0 → ℝ) : windowRMS w = 0 := by
  simp [windowRMS_def]

/-- The zero window has zero RMS amplitude. -/
@[simp] theorem windowRMS_zero {W : ℕ} : windowRMS (0 : Fin W → ℝ) = 0 := by
  simp [windowRMS_def]

/-- Nonnegativity of `windowRMS`. -/
theorem windowRMS_nonneg {W : ℕ} (w : Fin W → ℝ) : 0 ≤ windowRMS w :=
  Real.sqrt_nonneg _

/-- Squared RMS amplitude equals the mean squared sample value. -/
theorem windowRMS_sq {W : ℕ} (w : Fin W → ℝ) :
    windowRMS w ^ 2 = (∑ i : Fin W, w i ^ 2) / (W : ℝ) := by
  rw [windowRMS_def]
  exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)) (Nat.cast_nonneg W))

/-- On a nonempty window (`0 < W`), `windowRMS w` is strictly positive if and only if `w ≠ 0`. -/
theorem windowRMS_pos_iff {W : ℕ} (hW : 0 < W) (w : Fin W → ℝ) :
    0 < windowRMS w ↔ w ≠ 0 := by
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hzero_iff : windowRMS w = 0 ↔ w = 0 := by
    constructor
    · intro hrms
      have hsq : (∑ i : Fin W, w i ^ 2) / (W : ℝ) = 0 := by
        rw [← windowRMS_sq w, hrms, sq, zero_mul]
      have hsum : ∑ i : Fin W, w i ^ 2 = 0 := (div_eq_zero_iff.mp hsq).resolve_right hW_ne
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (w i)] at hsum
      ext i
      exact sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i))
    · rintro rfl
      exact windowRMS_zero
  exact ⟨fun hpos hw ↦ hpos.ne' (hzero_iff.mpr hw),
    fun hne ↦ lt_of_le_of_ne (windowRMS_nonneg w) (Ne.symm (mt hzero_iff.mp hne))⟩

/-- On a nonempty window (`0 < W`), a constant signal `fun _ ↦ c` has `windowRMS = |c|`. -/
theorem windowRMS_const {W : ℕ} (hW : 0 < W) (c : ℝ) :
    windowRMS (fun _ : Fin W ↦ c) = |c| := by
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  rw [windowRMS_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hW_ne, Real.sqrt_sq_eq_abs]

/-- Abel–Huang normalized echo density $\eta(w)$ of a finite window `w : Fin W → ℝ`, defined as
the fraction of samples with `|w i| > windowRMS w` divided by `gaussianTailFraction` (and `0`
when `W = 0` or `windowRMS w = 0`). -/
noncomputable def echoDensity {W : ℕ} (w : Fin W → ℝ) : ℝ := by
  classical
  exact if W = 0 ∨ windowRMS w = 0 then 0
    else
      (((Finset.univ.filter fun i : Fin W ↦ windowRMS w < |w i|).card : ℝ) / (W : ℝ)) /
        gaussianTailFraction

/-- Defining formula for `echoDensity`. -/
lemma echoDensity_def {W : ℕ} (w : Fin W → ℝ)
    [DecidablePred fun i : Fin W ↦ windowRMS w < |w i|] :
    echoDensity w =
      if W = 0 ∨ windowRMS w = 0 then 0
      else
        (((Finset.univ.filter fun i : Fin W ↦ windowRMS w < |w i|).card : ℝ) / (W : ℝ)) /
          gaussianTailFraction := by
  classical
  unfold echoDensity
  by_cases h : W = 0 ∨ windowRMS w = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    convert rfl

/-- Nonnegativity of `echoDensity`. -/
theorem echoDensity_nonneg {W : ℕ} (w : Fin W → ℝ) : 0 ≤ echoDensity w := by
  classical
  rw [echoDensity_def]
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      gaussianTailFraction_pos.le

/-- Upper bound `echoDensity w ≤ 1 / gaussianTailFraction` for every finite window `w`. -/
theorem echoDensity_le_inv_gaussianTailFraction {W : ℕ} (w : Fin W → ℝ) :
    echoDensity w ≤ 1 / gaussianTailFraction := by
  classical
  rw [echoDensity_def]
  split_ifs with h
  · exact one_div_nonneg.mpr gaussianTailFraction_pos.le
  · obtain ⟨hW, _⟩ := not_or.mp h
    have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW)
    have hcard :
        ((Finset.univ.filter fun i : Fin W ↦ windowRMS w < |w i|).card : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin W)
    exact div_le_div_of_nonneg_right
      ((div_le_one hW_pos).mpr hcard)
      gaussianTailFraction_pos.le

/-- A constant window has zero echo density since `|w i| = windowRMS w` for every sample. -/
theorem echoDensity_zero_of_const {W : ℕ} (c : ℝ) :
    echoDensity (fun _ : Fin W ↦ c) = 0 := by
  classical
  rw [echoDensity_def]
  split_ifs with h
  · rfl
  · obtain ⟨hW, _⟩ := not_or.mp h
    have hrms : windowRMS (fun _ : Fin W ↦ c) = |c| :=
      windowRMS_const (Nat.pos_of_ne_zero hW) c
    have hempty :
        (Finset.univ.filter fun i : Fin W ↦
          windowRMS (fun _ : Fin W ↦ c) < |(fun _ : Fin W ↦ c) i|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      simp [hrms]
    simp [hempty]

end EchoDensity

/-! ### Schroeder Energy Decay Curve (EDC) and P50 Energy Percentile -/

section SchroederEDC

/-- Schroeder reverse-integration Energy Decay Curve (EDC) $E(n) = \sum_{m \ge n} h(m)^2$ of a
discrete impulse response `h : Fin M → ℝ` starting at sample index `n`. -/
def schroederEDC {M : ℕ} (h : Fin M → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ n ≤ m.val), h m ^ 2

/-- Defining formula for `schroederEDC`. -/
lemma schroederEDC_def {M : ℕ} (h : Fin M → ℝ) (n : ℕ) :
    schroederEDC h n = ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ n ≤ m.val), h m ^ 2 := rfl

/-- Total signal energy at index `0`: `schroederEDC h 0 = ∑ m : Fin M, h m ^ 2`. -/
@[simp] theorem schroederEDC_zero {M : ℕ} (h : Fin M → ℝ) :
    schroederEDC h 0 = ∑ m : Fin M, h m ^ 2 := by
  simp [schroederEDC_def]

/-- For `M ≤ n`, the remaining tail sum is empty and `schroederEDC h n = 0`. -/
theorem schroederEDC_eq_zero_of_le {M : ℕ} (h : Fin M → ℝ) {n : ℕ} (hn : M ≤ n) :
    schroederEDC h n = 0 := by
  rw [schroederEDC_def, Finset.filter_eq_empty_iff.mpr]
  · simp
  · intro m _
    omega

/-- At the signal length `M`, `schroederEDC h M = 0`. -/
@[simp] theorem schroederEDC_len {M : ℕ} (h : Fin M → ℝ) : schroederEDC h M = 0 :=
  schroederEDC_eq_zero_of_le h le_rfl

/-- Nonnegativity of `schroederEDC`. -/
theorem schroederEDC_nonneg {M : ℕ} (h : Fin M → ℝ) (n : ℕ) :
    0 ≤ schroederEDC h n :=
  Finset.sum_nonneg fun m _ ↦ sq_nonneg (h m)

/-- Monotonicity: `schroederEDC h` is antitone in the starting sample index `n`. -/
theorem schroederEDC_antitone {M : ℕ} (h : Fin M → ℝ) :
    Antitone (schroederEDC h) := by
  intro n₁ n₂ hn
  rw [schroederEDC_def, schroederEDC_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ sq_nonneg (h m))
  intro m hm
  rw [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hn.trans hm.2⟩

/-- Remaining energy at index `n` never exceeds total energy `schroederEDC h 0`. -/
theorem schroederEDC_le_zero {M : ℕ} (h : Fin M → ℝ) (n : ℕ) :
    schroederEDC h n ≤ schroederEDC h 0 :=
  schroederEDC_antitone h (Nat.zero_le n)

/-- Single-step finite difference of `schroederEDC` recovers the squared sample energy
`h ⟨n, hn⟩ ^ 2` for `n < M` and `0` otherwise. -/
theorem schroederEDC_succ_sub {M : ℕ} (h : Fin M → ℝ) (n : ℕ) :
    schroederEDC h n - schroederEDC h (n + 1) =
      if hn : n < M then h ⟨n, hn⟩ ^ 2 else 0 := by
  split_ifs with hn
  · let s₁ : Finset (Fin M) := Finset.univ.filter fun m : Fin M ↦ n + 1 ≤ m.val
    let s₀ : Finset (Fin M) := Finset.univ.filter fun m : Fin M ↦ n ≤ m.val
    have hnotMem : (⟨n, hn⟩ : Fin M) ∉ s₁ := by
      simp [s₁]
    have hins : insert (⟨n, hn⟩ : Fin M) s₁ = s₀ := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        s₁, s₀]
      omega
    have hsplit : schroederEDC h n = h ⟨n, hn⟩ ^ 2 + schroederEDC h (n + 1) := by
      rw [schroederEDC_def, schroederEDC_def]
      change ∑ m ∈ s₀, h m ^ 2 = h ⟨n, hn⟩ ^ 2 + ∑ m ∈ s₁, h m ^ 2
      rw [← hins, Finset.sum_insert hnotMem]
    linarith
  · have hle : M ≤ n := Nat.not_lt.mp hn
    rw [schroederEDC_eq_zero_of_le h hle, schroederEDC_eq_zero_of_le h (Nat.le_succ_of_le hle),
      sub_self]

/-- Normalized logarithmic Schroeder Energy Decay Curve in decibels,
$10 \log_{10}(E(n) / E(0))$, guarded to `0` when $E(0) = 0$ or $E(n) = 0$. -/
noncomputable def schroederEDCDb {M : ℕ} (h : Fin M → ℝ) (n : ℕ) : ℝ :=
  if schroederEDC h 0 = 0 ∨ schroederEDC h n = 0 then 0
  else 10 * Real.logb 10 (schroederEDC h n / schroederEDC h 0)

/-- Defining formula for `schroederEDCDb`. -/
lemma schroederEDCDb_def {M : ℕ} (h : Fin M → ℝ) (n : ℕ) :
    schroederEDCDb h n =
      if schroederEDC h 0 = 0 ∨ schroederEDC h n = 0 then 0
      else 10 * Real.logb 10 (schroederEDC h n / schroederEDC h 0) := rfl

/-- At `n = 0`, `schroederEDCDb h 0 = 0` whenever total energy `schroederEDC h 0` is nonzero. -/
theorem schroederEDCDb_zero {M : ℕ} {h : Fin M → ℝ} (h0 : schroederEDC h 0 ≠ 0) :
    schroederEDCDb h 0 = 0 := by
  have hcond : ¬ (schroederEDC h 0 = 0 ∨ schroederEDC h 0 = 0) := fun h' ↦ h0 (h'.elim id id)
  rw [schroederEDCDb_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hcond, div_self h0,
    Real.logb_one, mul_zero]

/-- For nonzero total and tail energy, `schroederEDCDb h n ≤ 0`. -/
theorem schroederEDCDb_nonpos {M : ℕ} {h : Fin M → ℝ} {n : ℕ}
    (h0 : schroederEDC h 0 ≠ 0) (hn : schroederEDC h n ≠ 0) :
    schroederEDCDb h n ≤ 0 := by
  have hcond : ¬ (schroederEDC h 0 = 0 ∨ schroederEDC h n = 0) := not_or.mpr ⟨h0, hn⟩
  rw [schroederEDCDb_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hcond]
  have h0_pos : 0 < schroederEDC h 0 :=
    lt_of_le_of_ne (schroederEDC_nonneg h 0) h0.symm
  have hn_pos : 0 < schroederEDC h n :=
    lt_of_le_of_ne (schroederEDC_nonneg h n) hn.symm
  have hlog : Real.logb 10 (schroederEDC h n / schroederEDC h 0) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (div_pos hn_pos h0_pos).le
      ((div_le_one h0_pos).mpr (schroederEDC_le_zero h n))
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog

/-- Existence of a sample index `n ≤ M` at which at least half of the total energy has decayed
(`2 * schroederEDC h n ≤ schroederEDC h 0`). -/
theorem p50Energy_exists {M : ℕ} (h : Fin M → ℝ) :
    ∃ n ≤ M, 2 * schroederEDC h n ≤ schroederEDC h 0 := by
  refine ⟨M, le_rfl, ?_⟩
  rw [schroederEDC_len, mul_zero]
  exact schroederEDC_nonneg h 0

/-- P50 energy percentile sample index: the least index `n ≤ M` at which at least half of the
total RIR energy has decayed (`2 * schroederEDC h n ≤ schroederEDC h 0`). -/
noncomputable def p50EnergyIndex {M : ℕ} (h : Fin M → ℝ) : ℕ :=
  Nat.find (p50Energy_exists h)

/-- Upper bound `p50EnergyIndex h ≤ M`. -/
theorem p50EnergyIndex_le {M : ℕ} (h : Fin M → ℝ) :
    p50EnergyIndex h ≤ M :=
  (Nat.find_spec (p50Energy_exists h)).1

/-- At `p50EnergyIndex h`, at least half of the total energy has decayed. -/
theorem two_mul_schroederEDC_p50EnergyIndex_le {M : ℕ} (h : Fin M → ℝ) :
    2 * schroederEDC h (p50EnergyIndex h) ≤ schroederEDC h 0 :=
  (Nat.find_spec (p50Energy_exists h)).2

/-- Minimality of `p50EnergyIndex h`: strictly more than half of the total energy remains at
every earlier index `k < p50EnergyIndex h`. -/
theorem lt_two_mul_schroederEDC_of_lt_p50EnergyIndex {M : ℕ} (h : Fin M → ℝ)
    {k : ℕ} (hk : k < p50EnergyIndex h) :
    schroederEDC h 0 < 2 * schroederEDC h k := by
  by_contra! hle
  exact Nat.find_min (p50Energy_exists h) hk ⟨hk.le.trans (p50EnergyIndex_le h), hle⟩

end SchroederEDC

/-! ### Concrete Non-Vacuity Evaluations -/

section NonVacuity

/-- On a 2-sample decaying RIR `![1, 1 / 2]`, the P50 median-energy index is `1`. -/
theorem p50EnergyIndex_twoSample :
    p50EnergyIndex ![1, (1 / 2 : ℝ)] = 1 := by
  have he0 : schroederEDC ![1, (1 / 2 : ℝ)] 0 = 5 / 4 := by
    rw [schroederEDC_zero, Fin.sum_univ_two]
    norm_num
  have he1 : schroederEDC ![1, (1 / 2 : ℝ)] 1 = 1 / 4 := by
    rw [schroederEDC_def]
    have hfilt : (Finset.univ.filter fun m : Fin 2 ↦ 1 ≤ m.val) = {1} := by
      ext m
      fin_cases m <;> simp
    rw [hfilt, Finset.sum_singleton]
    norm_num
  apply le_antisymm
  · refine Nat.find_le ⟨by decide, ?_⟩
    linarith
  · by_contra! hlt
    have hk0 : p50EnergyIndex ![1, (1 / 2 : ℝ)] = 0 := Nat.lt_one_iff.mp hlt
    have hle := two_mul_schroederEDC_p50EnergyIndex_le ![1, (1 / 2 : ℝ)]
    rw [hk0, he0] at hle
    linarith

/-- On a 2-sample non-constant window `![2, 0]`, `echoDensity` is strictly positive. -/
theorem echoDensity_twoSample_pos :
    0 < echoDensity ![(2 : ℝ), 0] := by
  classical
  have hrms : windowRMS ![(2 : ℝ), 0] = Real.sqrt 2 := by
    rw [windowRMS_def, Fin.sum_univ_two]
    norm_num
  have hne : ¬ ((2 : ℕ) = 0 ∨ windowRMS ![(2 : ℝ), 0] = 0) := by
    rw [hrms]
    norm_num
  rw [echoDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hlt1 : windowRMS ![(2 : ℝ), 0] < |![(2 : ℝ), 0] 0| := by
    rw [hrms]
    norm_num
  have hmem0 : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦
      windowRMS ![(2 : ℝ), 0] < |![(2 : ℝ), 0] i| :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hlt1⟩
  have hcard_pos :
      (0 : ℝ) < ((Finset.univ.filter fun i : Fin 2 ↦
        windowRMS ![(2 : ℝ), 0] < |![(2 : ℝ), 0] i|).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, hmem0⟩)
  exact div_pos (div_pos hcard_pos (by norm_num)) gaussianTailFraction_pos

end NonVacuity

end Papers.arxiv_2606_04358
