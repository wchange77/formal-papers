module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Vatedka, Venkat Chandar, Aslan
   Tchamkerten, "Local Decoding in Distributed Compression", arXiv:2204.07518 (v1),
   https://arxiv.org/abs/2204.07518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.RelativeEntropyCoupling
public import PaperLib.InformationTheory.KullbackLeibler.ReverseHypercontractivity
public import PaperLib.InformationTheory.SourceCoding.Local.SourceCode

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Preliminaries, Rate Region, Local Decoders, Source Confusability, and Markov Coupling

Core definitions and foundational lemmas for *Random Access in Distributed Source Coding*
(`arXiv:2204.07518v1`, Sections II–IV):
- Marginal distributions, base-$2$ joint and conditional Shannon entropies, chain rule,
  subadditivity, and strict entropy reduction under symbol merging (used in Theorem 3 and
  Theorem 6).
- The Slepian–Wolf rate region and its interior, together with the
  topological closure identity $\overline{\mathcal{R}_{\mathrm{SW}}^{\circ}} =
  \mathcal{R}_{\mathrm{SW}}$.
- Distributed fixed-length block compression schemes, non-adaptive local decoders, worst-case
  local decodability $r^{\mathrm{wc}}$, worst-case local
  decoding error probability $P_e^{(\mathrm{loc})}$, and strong vs. weak locality
  (Section II.B, ).
- Source confusability (Definition 1), full-support and channel examples (parametric $Z$-channel
  `zChannelPMF`, perfect binary channel `perfectBinaryChannelPMF`, and the binary
  non-confusable classification `not_isXConfusable_bool_iff`, Section III).
- The Markov chain coupling $X - Y - \widetilde{X}$, induced joint distribution
  $p_{X\widetilde{X}}$, and Lemma 2 proving that $p_{X\widetilde{X}}$ has
  full support whenever $p_{XY}$ is $\mathcal{X}$-confusable.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

/-! ### Elementary `negMulLog` and entropy inequalities -/

section NegMulLogHelpers

private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp
    · simp only [Real.negMulLog_def]
      have hloga : Real.log a ≤ Real.log (a + b) :=
        Real.log_le_log ha_pos (by linarith)
      have hlogb : Real.log b ≤ Real.log (a + b) :=
        Real.log_le_log hb_pos (by linarith)
      nlinarith

private lemma negMulLog_add_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.negMulLog (a + b) < Real.negMulLog a + Real.negMulLog b := by
  simp only [Real.negMulLog_def]
  have hloga : Real.log a < Real.log (a + b) :=
    Real.log_lt_log ha (by linarith)
  have hlogb : Real.log b < Real.log (a + b) :=
    Real.log_lt_log hb (by linarith)
  nlinarith

private lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := negMulLog_add_le (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    linarith

/-- Merging two distinct symbols `x₁ ≠ x₂` with positive probabilities strictly decreases the
base-$2$ Shannon entropy `pmfEntropyBase 2`. This is the key entropy step in the proof of
Theorem 3 and Theorem 6. -/
theorem pmfEntropyBase_two_map_merge_lt {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {x₁ x₂ : α} (hne : x₁ ≠ x₂) (hx₁ : 0 < p x₁) (hx₂ : 0 < p x₂) :
    let φ : α → α := fun x ↦ if x = x₁ then x₂ else x
    pmfEntropyBase 2 (p.map φ) < pmfEntropyBase 2 p := by
  intro φ
  have hlog2 : 0 < Real.log (2 : ℕ) := by norm_num; exact Real.log_pos one_lt_two
  rw [pmfEntropyBase_def, pmfEntropyBase_def, div_lt_div_iff_of_pos_right hlog2]
  have hval : ∀ z : α, ((p.map φ) z).toReal =
      if z = x₁ then 0 else if z = x₂ then (p x₁).toReal + (p x₂).toReal else (p z).toReal := by
    intro z
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [p.apply_ne_top x])]
    by_cases hz1 : z = x₁
    · simp only [hz1, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h
      · dsimp only [φ] at h
        split_ifs at h with hx
        · exact absurd h hne
        · exact absurd h.symm hx
      · rfl
    · simp only [hz1, ↓reduceIte]
      by_cases hz2 : z = x₂
      · simp only [hz2, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁),
          ← Finset.add_sum_erase (Finset.univ.erase x₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₂⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase x₁).erase x₂,
            (if x₂ = φ x then p x else 0).toReal = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx1 : x ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hx2 : x ≠ x₂ := (Finset.mem_erase.mp hx).1
          have hφ : x₂ ≠ φ x := by
            dsimp only [φ]; simp only [hx1, ↓reduceIte]; exact hx2.symm
          simp [hφ]
        rw [hrest, add_zero]
        simp [φ]
      · simp only [hz2, ↓reduceIte]
        rw [Finset.sum_eq_single z]
        · simp [φ, hz1]
        · intro x _ hxz
          have hφ : z ≠ φ x := by
            dsimp only [φ]
            split_ifs with hx1
            · exact hz2
            · exact hxz.symm
          simp [hφ]
        · intro h; exact absurd (Finset.mem_univ z) h
  let S : Finset α := (Finset.univ.erase x₁).erase x₂
  have hdecomp : ∀ f : α → ℝ,
      ∑ z : α, f z = f x₁ + (f x₂ + ∑ z ∈ S, f z) := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₁),
      ← Finset.add_sum_erase (Finset.univ.erase x₁) f
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₂⟩)]
  rw [hdecomp (fun z ↦ Real.negMulLog (((p.map φ) z).toReal)),
    hdecomp (fun z ↦ Real.negMulLog (p z).toReal)]
  have h1 : Real.negMulLog (((p.map φ) x₁).toReal) = 0 := by
    rw [hval x₁]; simp
  have h2 : Real.negMulLog (((p.map φ) x₂).toReal) =
      Real.negMulLog ((p x₁).toReal + (p x₂).toReal) := by
    rw [hval x₂]; simp [hne.symm]
  have hS : ∑ z ∈ S, Real.negMulLog (((p.map φ) z).toReal) =
      ∑ z ∈ S, Real.negMulLog (p z).toReal := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz1 : z ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hz2 : z ≠ x₂ := (Finset.mem_erase.mp hz).1
    rw [hval z]; simp [hz1, hz2]
  rw [h1, h2, hS, zero_add]
  have hlt := negMulLog_add_lt
    (ENNReal.toReal_pos hx₁.ne' (p.apply_ne_top x₁))
    (ENNReal.toReal_pos hx₂.ne' (p.apply_ne_top x₂))
  linarith

end NegMulLogHelpers

/-! ### Joint source marginals, base-2 entropies, and Slepian–Wolf rate region -/

section EntropiesAndRateRegion

variable {𝒳 𝒴 : Type*}

/-- First marginal $p_X$ of a joint source distribution `p : PMF (𝒳 × 𝒴)`. -/
def marginalX (p : PMF (𝒳 × 𝒴)) : PMF 𝒳 := p.map Prod.fst

/-- Second marginal $p_Y$ of a joint source distribution `p : PMF (𝒳 × 𝒴)`. -/
def marginalY (p : PMF (𝒳 × 𝒴)) : PMF 𝒴 := p.map Prod.snd

@[simp]
theorem marginalX_def (p : PMF (𝒳 × 𝒴)) : marginalX p = p.map Prod.fst := rfl

@[simp]
theorem marginalY_def (p : PMF (𝒳 × 𝒴)) : marginalY p = p.map Prod.snd := rfl

theorem marginalX_apply [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (x : 𝒳) :
    marginalX p x = ∑ y : 𝒴, p (x, y) := by
  rw [marginalX_def, PMF.map_fst_apply_fintype]

theorem marginalY_apply [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) (y : 𝒴) :
    marginalY p y = ∑ x : 𝒳, p (x, y) := by
  rw [marginalY_def, PMF.map_snd_apply_fintype]

theorem marginalX_toReal_apply [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (x : 𝒳) :
    (marginalX p x).toReal = ∑ y : 𝒴, (p (x, y)).toReal := by
  rw [marginalX_apply, ENNReal.toReal_sum (fun y _ ↦ p.apply_ne_top (x, y))]

theorem marginalY_toReal_apply [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) (y : 𝒴) :
    (marginalY p y).toReal = ∑ x : 𝒳, (p (x, y)).toReal := by
  rw [marginalY_apply, ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top (x, y))]

theorem le_marginalX (p : PMF (𝒳 × 𝒴)) (x : 𝒳) (y : 𝒴) :
    p (x, y) ≤ marginalX p x := by
  rw [marginalX_def, PMF.map_fst_apply]
  exact le_tsum (fun y' ↦ p (x, y')) y

theorem le_marginalY (p : PMF (𝒳 × 𝒴)) (x : 𝒳) (y : 𝒴) :
    p (x, y) ≤ marginalY p y := by
  rw [marginalY_def, PMF.map_snd_apply]
  exact le_tsum (fun x' ↦ p (x', y)) x

/-- Base-$2$ marginal Shannon entropy $H(X) = H_2(p_X)$ of a joint source `p : PMF (𝒳 × 𝒴)`. -/
def entropyX [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) : ℝ := pmfEntropyBase 2 (marginalX p)

/-- Base-$2$ marginal Shannon entropy $H(Y) = H_2(p_Y)$ of a joint source `p : PMF (𝒳 × 𝒴)`. -/
def entropyY [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) : ℝ := pmfEntropyBase 2 (marginalY p)

/-- Base-$2$ joint Shannon entropy $H(X, Y) = H_2(p_{XY})$ of a joint source `p : PMF (𝒳 × 𝒴)`. -/
def jointEntropy [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) : ℝ := pmfEntropyBase 2 p

/-- Base-$2$ conditional Shannon entropy $H(X \mid Y) = H(X, Y) - H(Y)$. -/
def condEntropyXGivenY [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) : ℝ :=
  jointEntropy p - entropyY p

/-- Base-$2$ conditional Shannon entropy $H(Y \mid X) = H(X, Y) - H(X)$. -/
def condEntropyYGivenX [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) : ℝ :=
  jointEntropy p - entropyX p

theorem entropyX_def [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) :
    entropyX p = pmfEntropyBase 2 (marginalX p) := rfl

theorem entropyY_def [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    entropyY p = pmfEntropyBase 2 (marginalY p) := rfl

theorem jointEntropy_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    jointEntropy p = pmfEntropyBase 2 p := rfl

theorem condEntropyXGivenY_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    condEntropyXGivenY p = jointEntropy p - entropyY p := rfl

theorem condEntropyYGivenX_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    condEntropyYGivenX p = jointEntropy p - entropyX p := rfl

theorem entropyX_nonneg [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) : 0 ≤ entropyX p :=
  pmfEntropyBase_nonneg 2 (marginalX p)

theorem entropyY_nonneg [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) : 0 ≤ entropyY p :=
  pmfEntropyBase_nonneg 2 (marginalY p)

theorem jointEntropy_nonneg [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) : 0 ≤ jointEntropy p :=
  pmfEntropyBase_nonneg 2 p

@[simp]
theorem jointEntropy_eq_entropyY_add_condEntropyXGivenY [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) :
    entropyY p + condEntropyXGivenY p = jointEntropy p :=
  add_sub_cancel _ _

@[simp]
theorem jointEntropy_eq_entropyX_add_condEntropyYGivenX [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) :
    entropyX p + condEntropyYGivenX p = jointEntropy p :=
  add_sub_cancel _ _

theorem condEntropyXGivenY_nonneg [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    0 ≤ condEntropyXGivenY p := by
  have hlog2 : 0 < Real.log (2 : ℕ) := by norm_num; exact Real.log_pos one_lt_two
  rw [condEntropyXGivenY_def, jointEntropy_def, entropyY_def, pmfEntropyBase_def,
    pmfEntropyBase_def, ← sub_div]
  refine div_nonneg ?_ hlog2.le
  rw [Fintype.sum_prod_type, Finset.sum_comm, sub_nonneg]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [marginalY_toReal_apply]
  exact negMulLog_sum_le Finset.univ (fun x ↦ (p (x, y)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg)

theorem condEntropyYGivenX_nonneg [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    0 ≤ condEntropyYGivenX p := by
  have hlog2 : 0 < Real.log (2 : ℕ) := by norm_num; exact Real.log_pos one_lt_two
  rw [condEntropyYGivenX_def, jointEntropy_def, entropyX_def, pmfEntropyBase_def,
    pmfEntropyBase_def, ← sub_div]
  refine div_nonneg ?_ hlog2.le
  rw [Fintype.sum_prod_type, sub_nonneg]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [marginalX_toReal_apply]
  exact negMulLog_sum_le Finset.univ (fun y ↦ (p (x, y)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Subadditivity of joint Shannon entropy: $H(X, Y) \le H(X) + H(Y)$. -/
theorem jointEntropy_le_entropyX_add_entropyY [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    jointEntropy p ≤ entropyX p + entropyY p := by
  have hlog2 : 0 < Real.log (2 : ℕ) := by norm_num; exact Real.log_pos one_lt_two
  rw [jointEntropy_def, entropyX_def, entropyY_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, ← add_div, div_le_div_iff_of_pos_right hlog2]
  have hx : ∑ x : 𝒳, Real.negMulLog (marginalX p x).toReal =
      ∑ xy : 𝒳 × 𝒴, -(p xy).toReal * Real.log (marginalX p xy.1).toReal := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← marginalX_toReal_apply, Real.negMulLog]
    ring
  have hy : ∑ y : 𝒴, Real.negMulLog (marginalY p y).toReal =
      ∑ xy : 𝒳 × 𝒴, -(p xy).toReal * Real.log (marginalY p xy.2).toReal := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← marginalY_toReal_apply, Real.negMulLog]
    ring
  rw [hx, hy, ← Finset.sum_add_distrib]
  have hterm : ∀ xy : 𝒳 × 𝒴,
      Real.negMulLog (p xy).toReal ≤
        (-(p xy).toReal * Real.log (marginalX p xy.1).toReal +
          -(p xy).toReal * Real.log (marginalY p xy.2).toReal) +
        ((marginalX p xy.1).toReal * (marginalY p xy.2).toReal - (p xy).toReal) := by
    intro ⟨x, y⟩
    rcases eq_or_ne (p (x, y)).toReal 0 with h0 | hne
    · simp only [h0, Real.negMulLog_zero, neg_zero, zero_mul, add_zero, sub_zero, zero_add]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · have hp_pos : 0 < (p (x, y)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm
      have hx_pos : 0 < (marginalX p x).toReal :=
        lt_of_lt_of_le hp_pos
          (ENNReal.toReal_mono ((marginalX p).apply_ne_top x) (le_marginalX p x y))
      have hy_pos : 0 < (marginalY p y).toReal :=
        lt_of_lt_of_le hp_pos
          (ENNReal.toReal_mono ((marginalY p).apply_ne_top y) (le_marginalY p x y))
      have hlog := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos hx_pos hy_pos) hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [Real.log_div (mul_pos hx_pos hy_pos).ne' hp_pos.ne',
        Real.log_mul hx_pos.ne' hy_pos.ne'] at hmul
      have hrhs : (p (x, y)).toReal *
          ((marginalX p x).toReal * (marginalY p y).toReal / (p (x, y)).toReal - 1) =
          (marginalX p x).toReal * (marginalY p y).toReal - (p (x, y)).toReal := by
        field_simp [hp_pos.ne']
      rw [hrhs] at hmul
      rw [Real.negMulLog_def]
      linarith
  have hsum := Finset.sum_le_sum fun xy (_ : xy ∈ Finset.univ) ↦ hterm xy
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_toReal_eq_one] at hsum
  have hprod_sum : ∑ xy : 𝒳 × 𝒴,
      (marginalX p xy.1).toReal * (marginalY p xy.2).toReal = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (marginalY p).sum_toReal_eq_one, mul_one,
      (marginalX p).sum_toReal_eq_one]
  rw [hprod_sum, sub_self, add_zero] at hsum
  exact hsum

/-- Conditioning reduces entropy: $H(X \mid Y) \le H(X)$. -/
theorem condEntropyXGivenY_le_entropyX [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    condEntropyXGivenY p ≤ entropyX p := by
  rw [condEntropyXGivenY_def]
  linarith [jointEntropy_le_entropyX_add_entropyY p]

/-- Conditioning reduces entropy: $H(Y \mid X) \le H(Y)$. -/
theorem condEntropyYGivenX_le_entropyY [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    condEntropyYGivenX p ≤ entropyY p := by
  rw [condEntropyYGivenX_def]
  linarith [jointEntropy_le_entropyX_add_entropyY p]

/-- **Slepian–Wolf rate region** (, Section II.A, lines 118–123):
$R_1 \ge H(X \mid Y)$, $R_2 \ge H(Y \mid X)$, and $R_1 + R_2 \ge H(X, Y)$. -/
def InSlepianWolfRegion [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (R₁ R₂ : ℝ) : Prop :=
  condEntropyXGivenY p ≤ R₁ ∧ condEntropyYGivenX p ≤ R₂ ∧ jointEntropy p ≤ R₁ + R₂

theorem inSlepianWolfRegion_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (R₁ R₂ : ℝ) :
    InSlepianWolfRegion p R₁ R₂ =
      (condEntropyXGivenY p ≤ R₁ ∧ condEntropyYGivenX p ≤ R₂ ∧ jointEntropy p ≤ R₁ + R₂) := rfl

@[simp, grind =]
theorem inSlepianWolfRegion_iff [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴)} {R₁ R₂ : ℝ} :
    InSlepianWolfRegion p R₁ R₂ ↔
      condEntropyXGivenY p ≤ R₁ ∧ condEntropyYGivenX p ≤ R₂ ∧ jointEntropy p ≤ R₁ + R₂ :=
  Iff.rfl

/-- **Interior of the Slepian–Wolf rate region** (Section II.A, line 124):
$R_1 > H(X \mid Y)$, $R_2 > H(Y \mid X)$, and $R_1 + R_2 > H(X, Y)$. -/
def InSlepianWolfInterior [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (R₁ R₂ : ℝ) : Prop :=
  condEntropyXGivenY p < R₁ ∧ condEntropyYGivenX p < R₂ ∧ jointEntropy p < R₁ + R₂

theorem inSlepianWolfInterior_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (R₁ R₂ : ℝ) :
    InSlepianWolfInterior p R₁ R₂ =
      (condEntropyXGivenY p < R₁ ∧ condEntropyYGivenX p < R₂ ∧ jointEntropy p < R₁ + R₂) := rfl

@[simp, grind =]
theorem inSlepianWolfInterior_iff [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴)} {R₁ R₂ : ℝ} :
    InSlepianWolfInterior p R₁ R₂ ↔
      condEntropyXGivenY p < R₁ ∧ condEntropyYGivenX p < R₂ ∧ jointEntropy p < R₁ + R₂ :=
  Iff.rfl

theorem InSlepianWolfInterior.inSlepianWolfRegion [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴)} {R₁ R₂ : ℝ}
    (h : InSlepianWolfInterior p R₁ R₂) : InSlepianWolfRegion p R₁ R₂ :=
  ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- Any rate pair with $R_1 > H(X)$ and $R_2 > H(Y)$ lies in the interior of the Slepian–Wolf
rate region (Section II.C, line 155). -/
theorem inSlepianWolfInterior_of_gt_marginals [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴)} {R₁ R₂ : ℝ}
    (hR₁ : entropyX p < R₁) (hR₂ : entropyY p < R₂) :
    InSlepianWolfInterior p R₁ R₂ := by
  refine ⟨(condEntropyXGivenY_le_entropyX p).trans_lt hR₁,
    (condEntropyYGivenX_le_entropyY p).trans_lt hR₂, ?_⟩
  linarith [jointEntropy_le_entropyX_add_entropyY p]

/-- The Slepian–Wolf rate region is the topological closure of its interior
(Section II.A, line 116). -/
theorem closure_slepianWolfInterior_eq_slepianWolfRegion [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) :
    closure {R : ℝ × ℝ | InSlepianWolfInterior p R.1 R.2} =
      {R : ℝ × ℝ | InSlepianWolfRegion p R.1 R.2} := by
  have hclosed : IsClosed {R : ℝ × ℝ | InSlepianWolfRegion p R.1 R.2} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
  refine Subset.antisymm (hclosed.closure_subset_iff.mpr fun _ h ↦ h.inSlepianWolfRegion) ?_
  intro ⟨R₁, R₂⟩ ⟨h1, h2, h12⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(R₁ + ε / 3, R₂ + ε / 3), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  simp only [Real.dist_eq]
  constructor <;> rw [abs_of_nonpos (by linarith)] <;> linarith

end EntropiesAndRateRegion

/-! ### Distributed block codes, local decoders, and strong vs. weak locality -/

section LocalDistributedCodes

/-- A distributed fixed-length block source code of blocklength `n` and compressed bit lengths
`(k₁, k₂)` for two separately encoded sources `(X^n, Y^n)` (Section II.A, lines 107–108). -/
structure DistributedBlockCode (𝒳 𝒴 : Type*) (n k₁ k₂ : ℕ) where
  /-- Separate binary encoder for source $X^n$. -/
  enc₁ : (Fin n → 𝒳) → (Fin k₁ → Bool)
  /-- Separate binary encoder for source $Y^n$. -/
  enc₂ : (Fin n → 𝒴) → (Fin k₂ → Bool)
  /-- Joint block decoder producing $(\hat{X}^n, \hat{Y}^n)$ from both codewords. -/
  dec : (Fin k₁ → Bool) → (Fin k₂ → Bool) → (Fin n → 𝒳 × 𝒴)

/-- Block decoding error probability $P_e = \Pr[(\hat{X}^n, \hat{Y}^n) \neq (X^n, Y^n)]$
(Section II.A, line 108). -/
def DistributedBlockCode.blockErrorProb {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {n k₁ k₂ : ℕ} (C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) : ℝ := by
  classical
  exact ∑ xy : Fin n → 𝒳 × 𝒴,
    if C.dec (C.enc₁ (fun i ↦ (xy i).1)) (C.enc₂ (fun i ↦ (xy i).2)) ≠ xy then
      (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
    else 0

theorem DistributedBlockCode.blockErrorProb_def {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {n k₁ k₂ : ℕ} [DecidableEq (Fin n → 𝒳 × 𝒴)]
    (C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) :
    C.blockErrorProb p = ∑ xy : Fin n → 𝒳 × 𝒴,
      if C.dec (C.enc₁ (fun i ↦ (xy i).1)) (C.enc₂ (fun i ↦ (xy i).2)) ≠ xy then
        (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
      else 0 := by
  unfold blockErrorProb
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- A distributed fixed-length block compression scheme equipped with a non-adaptive local decoder
(Section II.B.1, lines 134–141). For each symbol index `i : Fin n`, the local decoder probes a
fixed subset `I₁ i ⊆ Fin k₁` of bits from $C^{n R_1}(X^n)$ and a fixed subset `I₂ i ⊆ Fin k₂` of
bits from $C^{n R_2}(Y^n)$, and outputs a symbol pair estimate $(\hat{X}_i, \hat{Y}_i)$. -/
structure LocalDistributedCode (𝒳 𝒴 : Type*) (n k₁ k₂ : ℕ) where
  /-- Separate binary encoder for source $X^n$. -/
  enc₁ : (Fin n → 𝒳) → (Fin k₁ → Bool)
  /-- Separate binary encoder for source $Y^n$. -/
  enc₂ : (Fin n → 𝒴) → (Fin k₂ → Bool)
  /-- Non-adaptive bit-probe locations in $C^{n R_1}(X^n)$ for coordinate `i`. -/
  I₁ : Fin n → Finset (Fin k₁)
  /-- Non-adaptive bit-probe locations in $C^{n R_2}(Y^n)$ for coordinate `i`. -/
  I₂ : Fin n → Finset (Fin k₂)
  /-- Local decoder outputting $(\hat{X}_i, \hat{Y}_i)$ from the probed bits $C_{\mathcal{I}_i}$. -/
  decLoc : ∀ i : Fin n, (I₁ i → Bool) → (I₂ i → Bool) → 𝒳 × 𝒴

/-- Number of compressed bits $d(i) = |\mathcal{I}_i|$ probed by the local decoder to recover
$(X_i, Y_i)$ (Section II.B.1, line 139). -/
def LocalDistributedCode.probeDegree {𝒳 𝒴 : Type*} {n k₁ k₂ : ℕ}
    (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (i : Fin n) : ℕ :=
  (C.I₁ i).card + (C.I₂ i).card

theorem LocalDistributedCode.probeDegree_def {𝒳 𝒴 : Type*} {n k₁ k₂ : ℕ}
    (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (i : Fin n) :
    C.probeDegree i = (C.I₁ i).card + (C.I₂ i).card := rfl

/-- **Worst-case local decodability** $r^{\mathrm{wc}} = \max_{1 \le i \le n} d(i)$
(, Section II.B.1, lines 137–138). -/
def LocalDistributedCode.wcLocality {𝒳 𝒴 : Type*} {n k₁ k₂ : ℕ}
    (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) : ℕ :=
  Finset.univ.sup C.probeDegree

theorem LocalDistributedCode.probeDegree_le_wcLocality {𝒳 𝒴 : Type*} {n k₁ k₂ : ℕ}
    (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (i : Fin n) :
    C.probeDegree i ≤ C.wcLocality :=
  Finset.le_sup (f := C.probeDegree) (Finset.mem_univ i)

/-- Local estimate $(\hat{X}_i, \hat{Y}_i)$ produced by `C` on input pair `xy : Fin n → 𝒳 × 𝒴`. -/
def LocalDistributedCode.estimate {𝒳 𝒴 : Type*} {n k₁ k₂ : ℕ}
    (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (xy : Fin n → 𝒳 × 𝒴) (i : Fin n) : 𝒳 × 𝒴 :=
  C.decLoc i (fun j ↦ C.enc₁ (fun t ↦ (xy t).1) j.1) (fun j ↦ C.enc₂ (fun t ↦ (xy t).2) j.1)

theorem LocalDistributedCode.estimate_def {𝒳 𝒴 : Type*} {n k₁ k₂ : ℕ}
    (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (xy : Fin n → 𝒳 × 𝒴) (i : Fin n) :
    C.estimate xy i =
      C.decLoc i (fun j ↦ C.enc₁ (fun t ↦ (xy t).1) j.1)
        (fun j ↦ C.enc₂ (fun t ↦ (xy t).2) j.1) := rfl

/-- Coordinatewise local decoding error probability
$\Pr[(\hat{X}_i, \hat{Y}_i) \neq (X_i, Y_i)]$. -/
def LocalDistributedCode.coordErrorProb {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {n k₁ k₂ : ℕ} (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) (i : Fin n) : ℝ := by
  classical
  exact ∑ xy : Fin n → 𝒳 × 𝒴,
    if C.estimate xy i ≠ xy i then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0

theorem LocalDistributedCode.coordErrorProb_def {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {n k₁ k₂ : ℕ} [DecidableEq (𝒳 × 𝒴)]
    (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) (i : Fin n) :
    C.coordErrorProb p i = ∑ xy : Fin n → 𝒳 × 𝒴,
      if C.estimate xy i ≠ xy i then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0 := by
  unfold coordErrorProb
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- **Worst-case local decoding error probability**
$P_e^{(\mathrm{loc})} = \max_{1 \le i \le n} \Pr[(\hat{X}_i, \hat{Y}_i) \neq (X_i, Y_i)]$
(Section II.B.1, line 140). -/
def LocalDistributedCode.locErrorProb {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {n k₁ k₂ : ℕ} (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (C.coordErrorProb p)
  else 0

theorem LocalDistributedCode.locErrorProb_def {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {n k₁ k₂ : ℕ} (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) :
    C.locErrorProb p =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (C.coordErrorProb p)
      else 0 := rfl

theorem LocalDistributedCode.coordErrorProb_le_locErrorProb {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {n k₁ k₂ : ℕ} (C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) (i : Fin n) :
    C.coordErrorProb p i ≤ C.locErrorProb p := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [locErrorProb, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (f := C.coordErrorProb p) (Finset.mem_univ i)

/-- **Strong locality** (, Section II.B.2, line 143): a rate pair $(R_1, R_2)$ is
achievable with strong locality for source `p` if for every rate slack $\varepsilon > 0$, there
exists a constant bit-probe bound $r \in \mathbb{N}$ (independent of $n$) and a sequence of local
distributed codes operating at rates at most $(R_1 + \varepsilon, R_2 + \varepsilon)$ with
$r^{\mathrm{wc}} \le r$ and $P_e^{(\mathrm{loc})} \to 0$ as $n \to \infty$. -/
def IsAchievableWithStrongLocality {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (R₁ R₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ r : ℕ, ∃ (k₁ k₂ : ℕ → ℕ) (C : ∀ n, LocalDistributedCode 𝒳 𝒴 n (k₁ n) (k₂ n)),
    (∀ᶠ n in atTop, ((k₁ n : ℝ) ≤ (n : ℝ) * (R₁ + ε) ∧ (k₂ n : ℝ) ≤ (n : ℝ) * (R₂ + ε)) ∧
      (C n).wcLocality ≤ r) ∧
    Tendsto (fun n ↦ (C n).locErrorProb p) atTop (𝓝 0)

/-- **Weak locality** (, Section II.B.2, line 143): a rate pair $(R_1, R_2)$ is
achievable with weak locality for source `p` if for every rate slack $\varepsilon > 0$, there
exists a sequence of local distributed codes operating at rates at most
$(R_1 + \varepsilon, R_2 + \varepsilon)$ with $r^{\mathrm{wc}}(n) \to \infty$,
$r^{\mathrm{wc}}(n) / n \to 0$, and $P_e^{(\mathrm{loc})}(n) \to 0$ as $n \to \infty$. -/
def IsAchievableWithWeakLocality {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (R₁ R₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ (k₁ k₂ : ℕ → ℕ) (C : ∀ n, LocalDistributedCode 𝒳 𝒴 n (k₁ n) (k₂ n)),
    (∀ᶠ n in atTop, (k₁ n : ℝ) ≤ (n : ℝ) * (R₁ + ε) ∧ (k₂ n : ℝ) ≤ (n : ℝ) * (R₂ + ε)) ∧
    Tendsto (fun n ↦ (C n).wcLocality) atTop atTop ∧
    Tendsto (fun n ↦ ((C n).wcLocality : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (C n).locErrorProb p) atTop (𝓝 0)

end LocalDistributedCodes

/-! ### Source confusability (Definition 1) and channel examples -/

section SourceConfusability

variable {𝒳 𝒴 : Type*}

/-- **Source confusability** (Definition 1, Section III, lines 171–173): source $p_{XY}$ is
$\mathcal{X}$-confusable if for every $x_1, x_2 \in \mathcal{X}$, there exists $y \in \mathcal{Y}$
such that $p_{XY}(x_1, y) > 0$ and $p_{XY}(x_2, y) > 0$. -/
def IsXConfusable (p : PMF (𝒳 × 𝒴)) : Prop :=
  ∀ x₁ x₂ : 𝒳, ∃ y : 𝒴, 0 < p (x₁, y) ∧ 0 < p (x₂, y)

theorem isXConfusable_def (p : PMF (𝒳 × 𝒴)) :
    IsXConfusable p = (∀ x₁ x₂ : 𝒳, ∃ y : 𝒴, 0 < p (x₁, y) ∧ 0 < p (x₂, y)) := rfl

@[simp, grind =]
theorem isXConfusable_iff {p : PMF (𝒳 × 𝒴)} :
    IsXConfusable p ↔ ∀ x₁ x₂ : 𝒳, ∃ y : 𝒴, 0 < p (x₁, y) ∧ 0 < p (x₂, y) := Iff.rfl

/-- Symmetric $\mathcal{Y}$-confusability (Section III, line 174): for every
$y_1, y_2 \in \mathcal{Y}$, there exists $x \in \mathcal{X}$ such that $p_{XY}(x, y_1) > 0$ and
$p_{XY}(x, y_2) > 0$. -/
def IsYConfusable (p : PMF (𝒳 × 𝒴)) : Prop :=
  ∀ y₁ y₂ : 𝒴, ∃ x : 𝒳, 0 < p (x, y₁) ∧ 0 < p (x, y₂)

@[simp, grind =]
theorem isYConfusable_iff {p : PMF (𝒳 × 𝒴)} :
    IsYConfusable p ↔ ∀ y₁ y₂ : 𝒴, ∃ x : 𝒳, 0 < p (x, y₁) ∧ 0 < p (x, y₂) := Iff.rfl

/-- Any source with full support is $\mathcal{X}$-confusable (Section III, line 174). -/
theorem isXConfusable_of_full_support (p : PMF (𝒳 × 𝒴)) (hp : ∀ x y, 0 < p (x, y)) :
    IsXConfusable p := by
  obtain ⟨⟨_, y₀⟩, _⟩ := p.support_nonempty
  exact fun x₁ x₂ ↦ ⟨y₀, hp x₁ y₀, hp x₂ y₀⟩

/-- Any source with full support is $\mathcal{Y}$-confusable (Section III, line 174). -/
theorem isYConfusable_of_full_support (p : PMF (𝒳 × 𝒴)) (hp : ∀ x y, 0 < p (x, y)) :
    IsYConfusable p := by
  obtain ⟨⟨x₀, _⟩, _⟩ := p.support_nonempty
  exact fun y₁ y₂ ↦ ⟨x₀, hp x₀ y₁, hp x₀ y₂⟩

/-- The binary $Z$-channel joint source with Bernoulli($1/2$) input and crossover probability
$1/2$ ($p(0, 0) = 1/2$, $p(0, 1) = 0$, $p(1, 0) = 1/4$, $p(1, 1) = 1/4$), which is
$\mathcal{X}$-confusable without having full support (Section III, line 174). -/
def zChannelExamplePMF : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun xy : Bool × Bool ↦
      match xy.1, xy.2 with
      | false, false => ENNReal.ofReal (1 / 2)
      | false, true  => 0
      | true,  false => ENNReal.ofReal (1 / 4)
      | true,  true  => ENNReal.ofReal (1 / 4))
    (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have h1 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]; norm_num
      rw [h1, zero_add, h2])

@[simp]
theorem zChannelExamplePMF_apply (x y : Bool) :
    zChannelExamplePMF (x, y) =
      match x, y with
      | false, false => ENNReal.ofReal (1 / 2)
      | false, true  => 0
      | true,  false => ENNReal.ofReal (1 / 4)
      | true,  true  => ENNReal.ofReal (1 / 4) := rfl

/-- The binary $Z$-channel source `zChannelExamplePMF` is $\mathcal{X}$-confusable but does not
have full support (Section III, line 174). -/
theorem zChannelExamplePMF_isXConfusable_and_not_full_support :
    IsXConfusable zChannelExamplePMF ∧ ¬ ∀ x y : Bool, 0 < zChannelExamplePMF (x, y) := by
  constructor
  · intro x₁ x₂; refine ⟨false, by cases x₁ <;> simp, by cases x₂ <;> simp⟩
  · intro h; have h0 := h false true; simp at h0

/-- The perfect binary channel source ($p(0, 0) = 1/2$, $p(1, 1) = 1/2$, $p(0, 1) = p(1, 0) = 0$),
which is not $\mathcal{X}$-confusable (Section III, line 174). -/
def perfectBinaryChannelPMF : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun xy : Bool × Bool ↦
      match xy.1, xy.2 with
      | false, false => ENNReal.ofReal (1 / 2)
      | false, true  => 0
      | true,  false => 0
      | true,  true  => ENNReal.ofReal (1 / 2))
    (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]; norm_num
      rw [add_zero, zero_add, h2])

@[simp]
theorem perfectBinaryChannelPMF_apply (x y : Bool) :
    perfectBinaryChannelPMF (x, y) =
      match x, y with
      | false, false => ENNReal.ofReal (1 / 2)
      | false, true  => 0
      | true,  false => 0
      | true,  true  => ENNReal.ofReal (1 / 2) := rfl

theorem perfectBinaryChannelPMF_not_isXConfusable :
    ¬ IsXConfusable perfectBinaryChannelPMF := by
  intro h; obtain ⟨y, hy1, hy2⟩ := h false true; cases y <;> simp at hy1 hy2

/-- Parametric binary $Z$-channel joint source with $X \sim \mathrm{Bernoulli}(p_{\mathrm{in}})$
and crossover probability $\varepsilon \in [0, 1]$ ($p(0, 0) = 1 - p_{\mathrm{in}}$, $p(0, 1) = 0$,
$p(1, 0) = p_{\mathrm{in}} \varepsilon$, $p(1, 1) = p_{\mathrm{in}} (1 - \varepsilon)$),
Section III, line 174. -/
def zChannelPMF (p_in ε : ℝ) (hp0 : 0 ≤ p_in) (hp1 : p_in ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun xy : Bool × Bool ↦
      match xy.1, xy.2 with
      | false, false => ENNReal.ofReal (1 - p_in)
      | false, true  => 0
      | true,  false => ENNReal.ofReal (p_in * ε)
      | true,  true  => ENNReal.ofReal (p_in * (1 - ε)))
    (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      dsimp only
      have h1 : ENNReal.ofReal (p_in * ε) + ENNReal.ofReal (p_in * (1 - ε)) =
          ENNReal.ofReal p_in := by
        rw [← ENNReal.ofReal_add (mul_nonneg hp0 hε0) (mul_nonneg hp0 (sub_nonneg.mpr hε1))]
        congr 1; ring
      have h2 : ENNReal.ofReal (1 - p_in) + ENNReal.ofReal p_in = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]
      rw [add_comm (ENNReal.ofReal (p_in * (1 - ε))), h1, zero_add, add_comm, h2])

@[simp]
theorem zChannelPMF_apply (p_in ε : ℝ) (hp0 : 0 ≤ p_in) (hp1 : p_in ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Bool) :
    zChannelPMF p_in ε hp0 hp1 hε0 hε1 (x, y) =
      match x, y with
      | false, false => ENNReal.ofReal (1 - p_in)
      | false, true  => 0
      | true,  false => ENNReal.ofReal (p_in * ε)
      | true,  true  => ENNReal.ofReal (p_in * (1 - ε)) := rfl

/-- For every $0 < p_{\mathrm{in}} < 1$ and $0 < \varepsilon < 1$, the $Z$-channel source
`zChannelPMF p_in ε` has full positive marginals, is $\mathcal{X}$-confusable, and does not have
full joint support (Section III, line 174). -/
theorem zChannelPMF_isXConfusable_and_not_full_support {p_in ε : ℝ}
    (hp0 : 0 < p_in) (hp1 : p_in < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let p := zChannelPMF p_in ε hp0.le hp1.le hε0.le hε1.le
    (∀ x : Bool, 0 < marginalX p x) ∧ (∀ y : Bool, 0 < marginalY p y) ∧
      IsXConfusable p ∧ ¬ ∀ x y : Bool, 0 < p (x, y) := by
  intro p
  have hff : 0 < p (false, false) := by simp [p, sub_pos.mpr hp1]
  have htf : 0 < p (true, false) := by simp [p, mul_pos hp0 hε0]
  have htt : 0 < p (true, true) := by simp [p, mul_pos hp0 (sub_pos.mpr hε1)]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun x₁ x₂ ↦ ?_, fun h ↦ ?_⟩
  · cases x
    · exact hff.trans_le (le_marginalX p false false)
    · exact htt.trans_le (le_marginalX p true true)
  · cases y
    · exact hff.trans_le (le_marginalY p false false)
    · exact htt.trans_le (le_marginalY p true true)
  · refine ⟨false, ?_, ?_⟩
    · cases x₁ <;> assumption
    · cases x₂ <;> assumption
  · have hft := h false true
    simp [p] at hft

/-- Classification of binary non-confusable sources (Section III, line 174): for binary alphabets
$\mathcal{X} = \mathcal{Y} = \mathrm{Bool}$ with positive $X$-marginal ($p_X(x) > 0$), $p_{XY}$
fails to be $\mathcal{X}$-confusable if and only if its support is the graph of a bijection
$e : \mathrm{Bool} \simeq \mathrm{Bool}$ (the perfect binary channel up to symbol relabeling). -/
theorem not_isXConfusable_bool_iff (p : PMF (Bool × Bool))
    (hpX : ∀ x : Bool, 0 < marginalX p x) :
    ¬ IsXConfusable p ↔ ∃ e : Bool ≃ Bool, ∀ x y : Bool, 0 < p (x, y) ↔ y = e x := by
  constructor
  · intro hnot
    rw [isXConfusable_iff] at hnot
    push Not at hnot
    obtain ⟨x₁, x₂, hdisj⟩ := hnot
    have hdisj' : ∀ y : Bool, p (x₁, y) = 0 ∨ p (x₂, y) = 0 := fun y ↦ by
      by_cases h1 : 0 < p (x₁, y)
      · exact Or.inr (nonpos_iff_eq_zero.mp (hdisj y h1))
      · exact Or.inl (nonpos_iff_eq_zero.mp (not_lt.mp h1))
    have hne_x : x₁ ≠ x₂ := by
      rintro rfl
      have h0 : marginalX p x₁ = 0 := by
        rw [marginalX_apply, Fintype.sum_bool]
        rcases hdisj' false with h | h <;> rcases hdisj' true with h' | h' <;> simp [h, h']
      exact (hpX x₁).ne' h0
    have hft : ∀ y : Bool, p (false, y) = 0 ∨ p (true, y) = 0 := fun y ↦ by
      cases x₁ <;> cases x₂ <;> simp at hne_x
      · exact hdisj' y
      · exact (hdisj' y).symm
    have hex_y : ∀ x : Bool, ∃ y : Bool, 0 < p (x, y) := fun x ↦ by
      by_contra hnone
      push Not at hnone
      have h0 : marginalX p x = 0 := by
        rw [marginalX_apply, Fintype.sum_bool]
        simp [nonpos_iff_eq_zero.mp (hnone false), nonpos_iff_eq_zero.mp (hnone true)]
      exact (hpX x).ne' h0
    obtain ⟨y₀, hy₀⟩ := hex_y false
    obtain ⟨y₁, hy₁⟩ := hex_y true
    have hty₀ : p (true, y₀) = 0 := (hft y₀).resolve_left hy₀.ne'
    have hfy₁ : p (false, y₁) = 0 := (hft y₁).resolve_right hy₁.ne'
    have hne_y : y₀ ≠ y₁ := fun h ↦ by subst h; exact hy₀.ne' hfy₁
    let e : Bool ≃ Bool :=
      { toFun := fun x ↦ if x then y₁ else y₀
        invFun := fun y ↦ if y = y₁ then true else false
        left_inv := fun x ↦ by cases x <;> cases y₀ <;> cases y₁ <;> simp_all
        right_inv := fun y ↦ by cases y <;> cases y₀ <;> cases y₁ <;> simp_all }
    refine ⟨e, fun x y ↦ ?_⟩
    cases y₀ <;> cases y₁
    · exact absurd rfl hne_y
    · cases x <;> cases y <;> simp [e, hy₀, hy₁, hty₀, hfy₁]
    · cases x <;> cases y <;> simp [e, hy₀, hy₁, hty₀, hfy₁]
    · exact absurd rfl hne_y
  · rintro ⟨e, he⟩ hconf
    obtain ⟨y, hy1, hy2⟩ := hconf false true
    have h1 := (he false y).mp hy1
    have h2 := (he true y).mp hy2
    exact Bool.false_ne_true (e.injective (h1.symm.trans h2))

/-- Quantitative perfect-binary-channel consequence (Section III, line 174): whenever a binary
source `p : PMF (Bool × Bool)` with positive $X$-marginal is not $\mathcal{X}$-confusable, there
exists a bijection `e : Bool ≃ Bool` such that $p(x, y) = p_X(x)\mathbf{1}[y = e(x)]$. -/
theorem not_isXConfusable_bool_eq_of_marginalX (p : PMF (Bool × Bool))
    (hpX : ∀ x : Bool, 0 < marginalX p x) (hnot : ¬ IsXConfusable p) :
    ∃ e : Bool ≃ Bool, ∀ x y : Bool, p (x, y) = if y = e x then marginalX p x else 0 := by
  obtain ⟨e, he⟩ := (not_isXConfusable_bool_iff p hpX).mp hnot
  refine ⟨e, fun x y ↦ ?_⟩
  have hother : ∀ y' : Bool, y' ≠ e x → p (x, y') = 0 := fun y' hy' ↦
    nonpos_iff_eq_zero.mp (not_lt.mp fun hpos ↦ hy' ((he x y').mp hpos))
  have hsum : marginalX p x = p (x, e x) := by
    rw [marginalX_apply, Fintype.sum_bool]
    cases h : e x
    · have ht := hother true (by simp [h]); simp [ht]
    · have hf := hother false (by simp [h]); simp [hf]
  by_cases hy : y = e x
  · simp only [hy, ↓reduceIte, hsum]
  · simp only [hy, ↓reduceIte, hother y hy]

end SourceConfusability

/-! ### Markov chain coupling $X - Y - \widetilde{X}$ and Lemma 2 -/

section MarkovCoupling

variable {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]

/-- The three-way Markov coupling $(X, Y, \widetilde{X}) \sim p_{XY\widetilde{X}}$ satisfying
$X - Y - \widetilde{X}$ with $p_{X \mid Y} = p_{\widetilde{X} \mid Y}$
(Section IV.A, line 334):
$p_{XY\widetilde{X}}(x, y, \tilde{x}) = p_{XY}(x, y) p_{XY}(\tilde{x}, y) / p_Y(y)$. -/
def markovTriplePMF (p : PMF (𝒳 × 𝒴)) : PMF (𝒳 × 𝒴 × 𝒳) :=
  PMF.ofFintype
    (fun z : 𝒳 × 𝒴 × 𝒳 ↦ (p (z.1, z.2.1) * p (z.2.2, z.2.1)) / marginalY p z.2.1)
    (by
      have h1 : ∀ y : 𝒴,
          ∑ x : 𝒳, ∑ x' : 𝒳, (p (x, y) * p (x', y)) / marginalY p y = marginalY p y := fun y ↦ by
        rcases eq_or_ne (marginalY p y) 0 with hy0 | hy_ne
        · rw [hy0]
          refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x' _ ↦ ?_
          have hx0 : p (x, y) = 0 := le_antisymm ((le_marginalY p x y).trans hy0.le) zero_le
          simp [hx0]
        · simp_rw [← ENNReal.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← marginalY_apply]
          exact ENNReal.mul_div_cancel_right hy_ne ((marginalY p).apply_ne_top y)
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp_rw [h1]
      exact (tsum_fintype _).symm.trans (marginalY p).tsum_coe)

@[simp]
theorem markovTriplePMF_apply (p : PMF (𝒳 × 𝒴)) (x : 𝒳) (y : 𝒴) (x' : 𝒳) :
    markovTriplePMF p (x, y, x') = (p (x, y) * p (x', y)) / marginalY p y := rfl

/-- The $(X, Y)$ marginal of `markovTriplePMF p` is `p`. -/
@[simp]
theorem map_fst_snd_markovTriplePMF (p : PMF (𝒳 × 𝒴)) :
    (markovTriplePMF p).map (fun z ↦ (z.1, z.2.1)) = p := by
  ext ⟨x, y⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun y₁ _ ↦
    Finset.sum_eq_zero fun x' _ ↦ by
      have : (x, y) ≠ (x₁, y₁) := fun h ↦ hx₁ (Prod.mk.inj h).1.symm
      simp [this]) (fun h ↦ absurd (Finset.mem_univ x) h)]
  rw [Finset.sum_eq_single y (fun y₁ _ hy₁ ↦ Finset.sum_eq_zero fun x' _ ↦ by
      have : (x, y) ≠ (x, y₁) := fun h ↦ hy₁ (Prod.mk.inj h).2.symm
      simp [this]) (fun h ↦ absurd (Finset.mem_univ y) h)]
  simp only [↓reduceIte, markovTriplePMF_apply]
  rcases eq_or_ne (marginalY p y) 0 with hy0 | hy_ne
  · have hx0 : p (x, y) = 0 := le_antisymm ((le_marginalY p x y).trans hy0.le) zero_le
    simp [hx0]
  · simp_rw [← ENNReal.sum_div, ← Finset.mul_sum, ← marginalY_apply]
    exact ENNReal.mul_div_cancel_right hy_ne ((marginalY p).apply_ne_top y)

/-- The $(\widetilde{X}, Y)$ marginal of `markovTriplePMF p` is `p`
(Section IV.A, line 334, footnote 3). -/
@[simp]
theorem map_trd_snd_markovTriplePMF (p : PMF (𝒳 × 𝒴)) :
    (markovTriplePMF p).map (fun z ↦ (z.2.2, z.2.1)) = p := by
  ext ⟨x', y⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single y (fun y₁ _ hy₁ ↦ Finset.sum_eq_zero fun x _ ↦
    Finset.sum_eq_zero fun x₂ _ ↦ by
      have : (x', y) ≠ (x₂, y₁) := fun h ↦ hy₁ (Prod.mk.inj h).2.symm
      simp [this]) (fun h ↦ absurd (Finset.mem_univ y) h)]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x' (fun x₂ _ hx₂ ↦ Finset.sum_eq_zero fun x _ ↦ by
      have : (x', y) ≠ (x₂, y) := fun h ↦ hx₂ (Prod.mk.inj h).1.symm
      simp [this]) (fun h ↦ absurd (Finset.mem_univ x') h)]
  simp only [↓reduceIte, markovTriplePMF_apply]
  rcases eq_or_ne (marginalY p y) 0 with hy0 | hy_ne
  · have hx0 : p (x', y) = 0 := le_antisymm ((le_marginalY p x' y).trans hy0.le) zero_le
    simp [hx0]
  · simp_rw [← ENNReal.sum_div, ← Finset.sum_mul, ← marginalY_apply]
    rw [mul_comm, ENNReal.mul_div_cancel_right hy_ne ((marginalY p).apply_ne_top y)]

/-- The induced Markov-coupled joint distribution $p_{X\widetilde{X}}$ on
$\mathcal{X} \times \mathcal{X}$ (Section IV.A, lines 334–340):
$p_{X\widetilde{X}}(x, \tilde{x}) =
\sum_{y \in \mathcal{Y}} p_{XY}(x, y) p_{XY}(\tilde{x}, y) / p_Y(y)$. -/
def markovCouplingPMF (p : PMF (𝒳 × 𝒴)) : PMF (𝒳 × 𝒳) :=
  (markovTriplePMF p).map (fun z ↦ (z.1, z.2.2))

theorem markovCouplingPMF_apply (p : PMF (𝒳 × 𝒴)) (x x' : 𝒳) :
    markovCouplingPMF p (x, x') = ∑ y : 𝒴, (p (x, y) * p (x', y)) / marginalY p y := by
  rw [markovCouplingPMF, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun y _ ↦
    Finset.sum_eq_zero fun x₂ _ ↦ by
      have : (x, x') ≠ (x₁, x₂) := fun h ↦ hx₁ (Prod.mk.inj h).1.symm
      simp [this]) (fun h ↦ absurd (Finset.mem_univ x) h)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single x' (fun x₂ _ hx₂ ↦ by
      have : (x, x') ≠ (x, x₂) := fun h ↦ hx₂ (Prod.mk.inj h).2.symm
      simp [this]) (fun h ↦ absurd (Finset.mem_univ x') h)]
  simp

@[simp]
theorem map_fst_markovCouplingPMF (p : PMF (𝒳 × 𝒴)) :
    (markovCouplingPMF p).map Prod.fst = marginalX p := by
  rw [markovCouplingPMF, PMF.map_comp]
  have h : (Prod.fst ∘ fun z : 𝒳 × 𝒴 × 𝒳 ↦ (z.1, z.2.2)) =
      Prod.fst ∘ (fun z : 𝒳 × 𝒴 × 𝒳 ↦ (z.1, z.2.1)) := rfl
  rw [h, ← PMF.map_comp, map_fst_snd_markovTriplePMF, marginalX_def]

@[simp]
theorem map_snd_markovCouplingPMF (p : PMF (𝒳 × 𝒴)) :
    (markovCouplingPMF p).map Prod.snd = marginalX p := by
  rw [markovCouplingPMF, PMF.map_comp]
  have h : (Prod.snd ∘ fun z : 𝒳 × 𝒴 × 𝒳 ↦ (z.1, z.2.2)) =
      Prod.fst ∘ (fun z : 𝒳 × 𝒴 × 𝒳 ↦ (z.2.2, z.2.1)) := rfl
  rw [h, ← PMF.map_comp, map_trd_snd_markovTriplePMF, marginalX_def]

/-- **Lemma 2** (, Section IV.A, lines 343–345): if $p_{XY}$ is
$\mathcal{X}$-confusable, then $p_{X\widetilde{X}}$ has full support on
$\mathcal{X} \times \mathcal{X}$. -/
theorem lemma_pxx_full_support {p : PMF (𝒳 × 𝒴)} (hconf : IsXConfusable p) :
    ∀ x x' : 𝒳, 0 < markovCouplingPMF p (x, x') := by
  intro x x'
  obtain ⟨y, hx, hx'⟩ := hconf x x'
  rw [markovCouplingPMF_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun y' ↦ (p (x, y') * p (x', y')) / marginalY p y')
    (fun _ _ ↦ zero_le) (Finset.mem_univ y))
  exact ENNReal.div_pos (mul_ne_zero hx.ne' hx'.ne') ((marginalY p).apply_ne_top y)

/-- Exact characterization: $p_{X\widetilde{X}}$ has full support if and only if $p_{XY}$ is
$\mathcal{X}$-confusable. -/
theorem markovCouplingPMF_full_support_iff_isXConfusable (p : PMF (𝒳 × 𝒴)) :
    (∀ x x' : 𝒳, 0 < markovCouplingPMF p (x, x')) ↔ IsXConfusable p := by
  refine ⟨fun h x x' ↦ ?_, lemma_pxx_full_support⟩
  have hpos := h x x'
  rw [markovCouplingPMF_apply, pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff] at hpos
  push Not at hpos
  obtain ⟨y, _, hy⟩ := hpos
  have hmul : p (x, y) * p (x', y) ≠ 0 := fun h0 ↦ hy (by simp [h0])
  exact ⟨y, pos_iff_ne_zero.mpr (left_ne_zero_of_mul hmul),
    pos_iff_ne_zero.mpr (right_ne_zero_of_mul hmul)⟩

end MarkovCoupling

end Papers.arxiv_2204_07518
