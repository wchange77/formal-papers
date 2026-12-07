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

public import Papers.arxiv_2204_07518.MultiSourceBlockCoding
public import Papers.arxiv_2204_07518.HierarchicalCode

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Source Hierarchical Refinement Recurrence (Section VI)

Hierarchical refinement building blocks supporting Theorem 7 (, Section VI,
lines 799–801) of *Random Access in Distributed Source Coding* (`arXiv:2204.07518v1`):
- $k$-source hierarchical probe complexity and multi-source error recurrence
  (`multiProbedBitsNat`, `multiAchGamma1`, `multiAchGamma2`, `multiProbedBitsNat_le_two_rpow`,
  `lemma_multi_ach_pe_step`).
- Concrete $k$-source iterative refinement decoder (`multiRefineLevelDec`,
  `multiRefineLevelDec_ne_imp_events`), hierarchical refinement block code
  (`multiRefineBlockCode`), and deterministic random-hash existence
  (`exists_multiRefineBlockCode_le`).
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

/-! ### Theorem 7: $k$-source hierarchical coding scheme and achievability -/

section MultiSourceHierarchicalParams

/-- Total number of compressed bits $r^{\mathrm{wc}}(\ell_d)$ probed across all $k$ sources up to
decoding level $\ell_d$ (Section VI, line 798). -/
def multiProbedBitsNat (k : ℕ) (R : Fin k → ℝ) (ε₀ β : ℝ)
    (cardX : Fin k → ℕ) (b₀ ℓ_d : ℕ) : ℕ :=
  (blockLen b₀ ℓ_d / b₀) * (∑ j : Fin k, kZero (R j) ε₀ b₀) +
    ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
      (blockLen b₀ ℓ_d / blockLen b₀ ℓ) * (∑ j : Fin k, kLevel ε₀ β (cardX j) b₀ ℓ)

theorem multiProbedBitsNat_def (k : ℕ) (R : Fin k → ℝ) (ε₀ β : ℝ)
    (cardX : Fin k → ℕ) (b₀ ℓ_d : ℕ) :
    multiProbedBitsNat k R ε₀ β cardX b₀ ℓ_d =
      (blockLen b₀ ℓ_d / b₀) * (∑ j : Fin k, kZero (R j) ε₀ b₀) +
        ∑ ℓ ∈ Finset.Icc 1 ℓ_d,
          (blockLen b₀ ℓ_d / blockLen b₀ ℓ) * (∑ j : Fin k, kLevel ε₀ β (cardX j) b₀ ℓ) := rfl

/-- Rate-overhead multiplier $\gamma_1$ for the $k$-source hierarchical scheme. -/
def multiAchGamma1 (k : ℕ) (β : ℝ) (cardX : Fin k → ℕ) : ℝ :=
  (∑ j : Fin k, achGamma1 β (cardX j) 0) + achGamma1 β 0 0

theorem multiAchGamma1_def (k : ℕ) (β : ℝ) (cardX : Fin k → ℕ) :
    multiAchGamma1 k β cardX =
      (∑ j : Fin k, achGamma1 β (cardX j) 0) + achGamma1 β 0 0 := rfl

theorem multiAchGamma1_pos {k : ℕ} {β : ℝ} (hβ : 0 ≤ β) (cardX : Fin k → ℕ) :
    0 < multiAchGamma1 k β cardX :=
  add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ ↦ (achGamma1_pos hβ (cardX j) 0).le) (achGamma1_pos hβ 0 0)

/-- Natural-number locality exponent $\gamma_2$ for the $k$-source hierarchical scheme. -/
def multiAchGamma2Nat (k : ℕ) (R : Fin k → ℝ) (ε₀ β : ℝ) (cardX : Fin k → ℕ) (b₀ : ℕ) : ℕ :=
  achGamma2Nat (∑ j : Fin k, R j) ((∑ j : Fin k, achGamma1 β (cardX j) 0) * ε₀) ε₀ β 0 0 b₀

theorem multiAchGamma2Nat_def (k : ℕ) (R : Fin k → ℝ) (ε₀ β : ℝ)
    (cardX : Fin k → ℕ) (b₀ : ℕ) :
    multiAchGamma2Nat k R ε₀ β cardX b₀ =
      achGamma2Nat (∑ j : Fin k, R j)
        ((∑ j : Fin k, achGamma1 β (cardX j) 0) * ε₀) ε₀ β 0 0 b₀ := rfl

/-- Real-valued locality exponent $\gamma_2$ for the $k$-source hierarchical scheme. -/
def multiAchGamma2 (k : ℕ) (R : Fin k → ℝ) (ε₀ β : ℝ) (cardX : Fin k → ℕ) (b₀ : ℕ) : ℝ :=
  achGamma2 (∑ j : Fin k, R j) ((∑ j : Fin k, achGamma1 β (cardX j) 0) * ε₀) ε₀ β 0 0 b₀

theorem multiAchGamma2_def (k : ℕ) (R : Fin k → ℝ) (ε₀ β : ℝ) (cardX : Fin k → ℕ) (b₀ : ℕ) :
    multiAchGamma2 k R ε₀ β cardX b₀ =
      achGamma2 (∑ j : Fin k, R j)
        ((∑ j : Fin k, achGamma1 β (cardX j) 0) * ε₀) ε₀ β 0 0 b₀ := rfl

theorem multiAchGamma2_pos (k : ℕ) (R : Fin k → ℝ) (ε₀ β : ℝ) (cardX : Fin k → ℕ) (b₀ : ℕ) :
    0 < multiAchGamma2 k R ε₀ β cardX b₀ := achGamma2_pos _ _ ε₀ β 0 0 b₀

theorem multiProbedBitsNat_le_two_rpow {k : ℕ} {R : Fin k → ℝ} {ε₀ β : ℝ}
    (cardX : Fin k → ℕ) {b₀ ℓ_d : ℕ}
    (hR : ∀ j : Fin k, 0 ≤ R j) (hε₀ : 0 < ε₀) (hβ : 0 ≤ β)
    (hb₀ : 1 ≤ b₀) (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hℓ_d : 1 ≤ ℓ_d) :
    (multiProbedBitsNat k R ε₀ β cardX b₀ ℓ_d : ℝ) ≤
      (2 : ℝ) ^ (multiAchGamma2 k R ε₀ β cardX b₀ * (ℓ_d : ℝ) ^ 2) := by
  have hnat_le : multiProbedBitsNat k R ε₀ β cardX b₀ ℓ_d ≤
      ∑ j : Fin k, probedBitsNat (R j) 0 ε₀ β (cardX j) 0 b₀ ℓ_d := by
    unfold multiProbedBitsNat; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.Icc 1 ℓ_d), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [probedBitsNat_def]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      (Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hsum_R : 0 ≤ ∑ j : Fin k, R j := Finset.sum_nonneg fun j _ ↦ hR j
  have hsum_γ : 0 ≤ (∑ j : Fin k, achGamma1 β (cardX j) 0) * ε₀ :=
    mul_nonneg (Finset.sum_nonneg fun j _ ↦ (achGamma1_pos hβ (cardX j) 0).le) hε₀.le
  have hγ0_nn : 0 ≤ achGamma1 β 0 0 * ε₀ := mul_nonneg (achGamma1_pos hβ 0 0).le hε₀.le
  have h1 : (multiProbedBitsNat k R ε₀ β cardX b₀ ℓ_d : ℝ) ≤
      ∑ j : Fin k, (probedBitsNat (R j) 0 ε₀ β (cardX j) 0 b₀ ℓ_d : ℝ) := by exact_mod_cast hnat_le
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    probedBitsNat_le (cardX := cardX j) (cardY := 0) (hR j) le_rfl hε₀ hβ hb₀ hεb ℓ_d
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at h2; simp_rw [add_zero] at h2
  refine (h1.trans h2).trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (probedBitsUpper_le_two_rpow 0 0 b₀ hsum_R hsum_γ hε₀ hβ hℓ_d)); linarith

theorem lemma_multi_ach_pe_step {k : ℕ} {ε₀ β P_e_prev : ℝ} {cardX : Fin k → ℕ} {b₀ ℓ t_ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : (k : ℝ) + 1 ≤ β) (hb₀ : 1 ≤ b₀)
    (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)))
    (hcardX : ∀ j : Fin k, 1 ≤ cardX j)
    (ht_pos : 1 ≤ t_ℓ) (ht_eq : (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ))
    (hPe_nn : 0 ≤ P_e_prev)
    (hPe_le : P_e_prev ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) ^ 2))) :
    (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) * P_e_prev ^ t_ℓ +
      ∑ j : Fin k, (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
        (cardX j : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
        (2 : ℝ) ^ (-(kLevel ε₀ β (cardX j) b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) := by
  have hβ_pos : 0 < β := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβεb : 1 ≤ β * (ε₀ * (b₀ : ℝ)) := by nlinarith
  have hE1 := lemma_ach_pe_event1 hℓ hε₀ hβ_pos hb₀ hεb hβ_large ht_pos ht_eq hPe_nn hPe_le
  have hE2_j : ∀ j : Fin k,
      (Nat.choose (subBlocks b₀ ℓ) t_ℓ : ℝ) *
        (cardX j : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) *
        (2 : ℝ) ^ (-(kLevel ε₀ β (cardX j) b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) := fun j ↦
    (lemma_ach_pe_event2A hℓ hε₀ hε₀_le hβ_pos hb₀ hεb hβεb (hcardX j) ht_pos ht_eq).1
  have hE2_one := (lemma_ach_pe_event2A (cardX := 1) hℓ hε₀ hε₀_le zero_lt_one hb₀ hεb
    (by linarith) le_rfl ht_pos ht_eq).2
  have hdiv2 : (2 : ℝ) ^ (-1 * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) / 4 ≤
      (2 : ℝ) ^ (-1 * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have hpow_β : (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - β) := by
    have h1 := Real.rpow_le_rpow (by positivity) (hE2_one.trans hdiv2) hβ_pos.le
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h1
    exact (by congr 1; ring : (2 : ℝ) ^ (-β * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) =
      (2 : ℝ) ^ ((-1 * epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) * β)).trans_le
      (h1.trans_eq (by congr 1; ring))
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hE2_j j
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
  have hmul := hsum_le.trans (mul_le_mul hk_pow hpow_β (by positivity) (by positivity))
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  have hexp : (k : ℝ) + (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - β) ≤
      -β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2) - 1 := by linarith
  have hsum_E2 := hmul.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq
    (by rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]))
  linarith [hE1.1.trans hE1.2]

end MultiSourceHierarchicalParams

section MultiSourceHierarchicalConstruction

/-- Candidate set of $k$-source sequence tuples at level $\ell$ matching hashes `u` and within
sub-block Hamming distance `t` of the level-$(\ell-1)$ estimate `xHat`. -/
def multiRefineCandidateSet {k b : ℕ} {α : Fin k → Type*} {kCur : Fin k → ℕ}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (h : ∀ j : Fin k, (Fin b → α j) → (Fin (kCur j) → Bool))
    (t : ℕ) (xHat : ∀ j : Fin k, Fin b → α j)
    (u : ∀ j : Fin k, Fin (kCur j) → Bool) :
    Finset (∀ j : Fin k, Fin b → α j) :=
  Finset.univ.filter fun x' ↦
    ∀ j : Fin k, h j (x' j) = u j ∧ subBlockDist (x' j) (xHat j) ≤ t

/-- Level-$\ell$ iterative refinement decoder for $k$ sources (Section VI, line 798). -/
def multiRefineLevelDec {k b : ℕ} {α : Fin k → Type*} {kCur : Fin k → ℕ}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (defaultX : ∀ j : Fin k, Fin b → α j)
    (h : ∀ j : Fin k, (Fin b → α j) → (Fin (kCur j) → Bool))
    (t : ℕ) (xHat : ∀ j : Fin k, Fin b → α j)
    (u : ∀ j : Fin k, Fin (kCur j) → Bool) : ∀ j : Fin k, Fin b → α j :=
  let S := multiRefineCandidateSet h t xHat u
  if hs : S.card = 1 then (Finset.card_eq_one.mp hs).choose else defaultX

theorem multiRefineLevelDec_eq_of_no_error {k b : ℕ} {α : Fin k → Type*} {kCur : Fin k → ℕ}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (defaultX : ∀ j : Fin k, Fin b → α j)
    (h : ∀ j : Fin k, (Fin b → α j) → (Fin (kCur j) → Bool))
    (t : ℕ) (x xHat : ∀ j : Fin k, Fin b → α j)
    (hE1 : ∀ j : Fin k, subBlockDist (x j) (xHat j) ≤ t)
    (hE2 : ∀ j : Fin k, ∀ x', x' ≠ x j → subBlockDist x' (xHat j) ≤ t → h j x' ≠ h j (x j)) :
    multiRefineLevelDec defaultX h t xHat (fun j ↦ h j (x j)) = x := by
  have hS : multiRefineCandidateSet h t xHat (fun j ↦ h j (x j)) = {x} := by
    ext x'
    simp only [multiRefineCandidateSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun hx' ↦ funext fun j ↦ ?_, fun hx' j ↦ ?_⟩
    · by_contra hne
      exact hE2 j (x' j) hne (hx' j).2 (hx' j).1
    · subst hx'; exact ⟨rfl, hE1 j⟩
  have hcard : (multiRefineCandidateSet h t xHat (fun j ↦ h j (x j))).card = 1 := by
    rw [hS, Finset.card_singleton]
  simp only [multiRefineLevelDec, hcard, ↓reduceDIte]
  have hspec := (Finset.card_eq_one.mp hcard).choose_spec
  exact Finset.singleton_inj.mp (hspec.symm.trans hS)

theorem multiRefineLevelDec_ne_imp_events {k b : ℕ} {α : Fin k → Type*} {kCur : Fin k → ℕ}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (defaultX : ∀ j : Fin k, Fin b → α j)
    (h : ∀ j : Fin k, (Fin b → α j) → (Fin (kCur j) → Bool))
    (t : ℕ) (x xHat : ∀ j : Fin k, Fin b → α j)
    (herr : multiRefineLevelDec defaultX h t xHat (fun j ↦ h j (x j)) ≠ x) :
    (∃ j : Fin k, t < subBlockDist (x j) (xHat j)) ∨
    (∃ j : Fin k, ∃ x', x' ≠ x j ∧ subBlockDist x' (xHat j) ≤ t ∧ h j x' = h j (x j)) := by
  by_contra hnot
  push Not at hnot
  exact herr (multiRefineLevelDec_eq_of_no_error defaultX h t x xHat hnot.1 hnot.2)

/-- Reshapes a $k$-source block `Fin (b * n) → ∀ j : Fin k, 𝒳 j` into `b` sub-blocks. -/
def multiSubBlockEquiv {k : ℕ} (𝒳 : Fin k → Type*) (b n : ℕ) :
    (Fin (b * n) → ∀ j : Fin k, 𝒳 j) ≃ (Fin b → (Fin n → ∀ j : Fin k, 𝒳 j)) :=
  subBlockEquiv b n (∀ j : Fin k, 𝒳 j)

theorem multiSubBlockEquiv_apply {k : ℕ} (𝒳 : Fin k → Type*) (b n : ℕ)
    (x : Fin (b * n) → ∀ j : Fin k, 𝒳 j) (s : Fin b) (a : Fin n) :
    multiSubBlockEquiv 𝒳 b n x s a = x (finProdFinEquiv (s, a)) :=
  subBlockEquiv_apply b n (∀ j : Fin k, 𝒳 j) x s a

theorem multiSubBlockEquiv_symm_apply {k : ℕ} (𝒳 : Fin k → Type*) (b n : ℕ)
    (w : Fin b → (Fin n → ∀ j : Fin k, 𝒳 j)) (i : Fin (b * n)) :
    (multiSubBlockEquiv 𝒳 b n).symm w i =
      w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 :=
  subBlockEquiv_symm_apply b n (∀ j : Fin k, 𝒳 j) w i

private lemma pmf_pi_multiSubBlockEquiv_symm {k : ℕ} {𝒳 : Fin k → Type*}
    (p : PMF (∀ j : Fin k, 𝒳 j)) (b n_prev : ℕ) (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)) :
    (PMF.pi (fun _ : Fin (b * n_prev) ↦ p) ((multiSubBlockEquiv 𝒳 b n_prev).symm w)).toReal =
      ∏ j : Fin b, (PMF.pi (fun _ : Fin n_prev ↦ p) (w j)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  dsimp [multiSubBlockEquiv]
  simp

/-- Single-level $k$-source hierarchical refinement block code (Section VI, line 798). -/
def multiRefineBlockCode {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    [∀ j, DecidableEq (𝒳 j)] {b n_prev : ℕ} {kPrev kCur : Fin k → ℕ}
    (C_prev : MultiSourceBlockCode 𝒳 n_prev kPrev)
    (h : ∀ j : Fin k, (Fin b → (Fin n_prev → 𝒳 j)) → (Fin (kCur j) → Bool))
    (t : ℕ) (x₀ : ∀ j : Fin k, 𝒳 j) :
    MultiSourceBlockCode 𝒳 (b * n_prev) (fun j ↦ b * kPrev j + kCur j) where
  enc j x :=
    let xSub := subBlockEquiv b n_prev (𝒳 j) x
    (splitHashBitsEquiv b (kPrev j) (kCur j)).symm (fun s ↦ C_prev.enc j (xSub s), h j xSub)
  dec u :=
    let splitU := fun j ↦ splitHashBitsEquiv b (kPrev j) (kCur j) (u j)
    let zHat : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j) :=
      fun s ↦ C_prev.dec (fun j ↦ (splitU j).1 s)
    let xHat : ∀ j : Fin k, Fin b → (Fin n_prev → 𝒳 j) := fun j s a ↦ zHat s a j
    let xDec := multiRefineLevelDec (fun j _ _ ↦ x₀ j) h t xHat (fun j ↦ (splitU j).2)
    (multiSubBlockEquiv 𝒳 b n_prev).symm (fun s a j ↦ xDec j s a)

theorem multiRefineBlockCode_enc_def {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    [∀ j, DecidableEq (𝒳 j)] {b n_prev : ℕ} {kPrev kCur : Fin k → ℕ}
    (C_prev : MultiSourceBlockCode 𝒳 n_prev kPrev)
    (h : ∀ j : Fin k, (Fin b → (Fin n_prev → 𝒳 j)) → (Fin (kCur j) → Bool))
    (t : ℕ) (x₀ : ∀ j : Fin k, 𝒳 j) :
    (multiRefineBlockCode C_prev h t x₀).enc = fun j x ↦
      let xSub := subBlockEquiv b n_prev (𝒳 j) x
      (splitHashBitsEquiv b (kPrev j) (kCur j)).symm (fun s ↦ C_prev.enc j (xSub s), h j xSub) :=
  rfl

private lemma multiSubBlockEquiv_proj {k b n_prev : ℕ} {𝒳 : Fin k → Type*}
    (x : Fin (b * n_prev) → ∀ j : Fin k, 𝒳 j) (j : Fin k) :
    subBlockEquiv b n_prev (𝒳 j) (fun i ↦ x i j) =
      fun s a ↦ multiSubBlockEquiv 𝒳 b n_prev x s a j := by
  ext s a; dsimp [multiSubBlockEquiv]; simp

private lemma card_subBlockDist_ball_le_multi {b t : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ht : t ≤ b) (xHat : Fin b → A) :
    ((Finset.univ.filter (fun x' : Fin b → A ↦ subBlockDist x' xHat ≤ t)).card : ℝ) ≤
      (Nat.choose b t : ℝ) * (Fintype.card A : ℝ) ^ t := by
  classical
  let extendFromSubset : ∀ (S : Finset (Fin b)), (S → A) → (Fin b → A) :=
    fun S f s ↦ if hs : s ∈ S then f ⟨s, hs⟩ else xHat s
  have hsub : Finset.univ.filter (fun x' : Fin b → A ↦ subBlockDist x' xHat ≤ t) ⊆
      (Finset.powersetCard t (Finset.univ : Finset (Fin b))).biUnion
        (fun S ↦ Finset.univ.image (extendFromSubset S)) := by
    intro x' hx'
    let D := Finset.univ.filter (fun s : Fin b ↦ x' s ≠ xHat s)
    have hdist : D.card ≤ t := (Finset.mem_filter.mp hx').2
    have hrem : t - D.card ≤ ((Finset.univ : Finset (Fin b)) \ D).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let S := D ∪ T
    have hScard : S.card = t := by
      have hdisj : Disjoint D T := Disjoint.mono_right hT_sub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
    refine Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨fun s : S ↦ x' s.1, Finset.mem_univ _, ?_⟩
    ext s; dsimp [extendFromSubset]; split_ifs with hs
    · rfl
    · by_contra hne
      exact hs (Finset.subset_union_left (Finset.mem_filter.mpr ⟨Finset.mem_univ s, Ne.symm hne⟩))
  have hcard_nat :
      (Finset.univ.filter (fun x' : Fin b → A ↦ subBlockDist x' xHat ≤ t)).card ≤
        Nat.choose b t * (Fintype.card A) ^ t := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hterm : ∀ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)),
        (Finset.univ.image (extendFromSubset S)).card ≤ (Fintype.card A) ^ t := fun S hS ↦ by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact_mod_cast hcard_nat

private lemma multi_subblock_failure_prob_le {k b n_prev t : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] [∀ j, DecidableEq (𝒳 j)] {kPrev : Fin k → ℕ}
    (C_prev : MultiSourceBlockCode 𝒳 n_prev kPrev) (p : PMF (∀ j : Fin k, 𝒳 j)) :
    (∑ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j),
      if t ≤ (Finset.univ.filter (fun s : Fin b ↦
          C_prev.dec (fun j ↦ C_prev.enc j (fun a ↦ w s a j)) ≠ w s)).card then
        ∏ s : Fin b, (PMF.pi (fun _ : Fin n_prev ↦ p) (w s)).toReal
      else 0) ≤
      (Nat.choose b t : ℝ) * (C_prev.blockErrorProb p) ^ t := by
  classical
  let Q := PMF.pi (fun _ : Fin n_prev ↦ p)
  let Bad : (Fin n_prev → ∀ j : Fin k, 𝒳 j) → Prop := fun z ↦
    C_prev.dec (fun j ↦ C_prev.enc j (fun a ↦ z a j)) ≠ z
  have hpt : ∀ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j),
      (if t ≤ (Finset.univ.filter (fun s : Fin b ↦ Bad (w s))).card then
        ∏ s : Fin b, (Q (w s)).toReal else 0) ≤
      ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)),
        ∏ s : Fin b,
          (if s ∈ S then (if Bad (w s) then (Q (w s)).toReal else 0) else (Q (w s)).toReal) := by
    intro w
    have hterm_nn : ∀ S : Finset (Fin b),
        0 ≤ ∏ s : Fin b,
          (if s ∈ S then (if Bad (w s) then (Q (w s)).toReal else 0) else (Q (w s)).toReal) :=
      fun S ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
    by_cases hle : t ≤ (Finset.univ.filter (fun s : Fin b ↦ Bad (w s))).card
    · simp only [hle, ↓reduceIte]
      obtain ⟨S, hS_sub, hScard⟩ := Finset.exists_subset_card_eq hle
      have hS_mem : S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hS_eq :
          (∏ s : Fin b,
            (if s ∈ S then (if Bad (w s) then (Q (w s)).toReal else 0) else (Q (w s)).toReal)) =
          ∏ s : Fin b, (Q (w s)).toReal := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        by_cases hs : s ∈ S
        · have hbad : Bad (w s) := (Finset.mem_filter.mp (hS_sub hs)).2
          simp only [hs, hbad, ↓reduceIte]
        · simp only [hs, ↓reduceIte]
      rw [← hS_eq]; exact Finset.single_le_sum (fun S' _ ↦ hterm_nn S') hS_mem
    · simp only [hle, ↓reduceIte]; exact Finset.sum_nonneg fun S _ ↦ hterm_nn S
  refine (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq ?_
  rw [Finset.sum_comm]
  have hS_sum : ∀ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)),
      (∑ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j),
        ∏ s : Fin b,
          (if s ∈ S then (if Bad (w s) then (Q (w s)).toReal else 0) else (Q (w s)).toReal)) =
        (C_prev.blockErrorProb p) ^ t := by
    intro S hS
    rw [← Fintype.prod_sum (fun (s : Fin b) (z : Fin n_prev → ∀ j : Fin k, 𝒳 j) ↦
      if s ∈ S then (if Bad z then (Q z).toReal else 0) else (Q z).toReal)]
    have hfactor : ∀ s : Fin b,
        (∑ z : Fin n_prev → ∀ j : Fin k, 𝒳 j,
          if s ∈ S then (if Bad z then (Q z).toReal else 0) else (Q z).toReal) =
        if s ∈ S then C_prev.blockErrorProb p else 1 := fun s ↦ by
      by_cases hs : s ∈ S
      · simp only [hs, ↓reduceIte]; rw [MultiSourceBlockCode.blockErrorProb_def]
      · simp only [hs, ↓reduceIte]
        rw [← ENNReal.toReal_sum (fun z _ ↦ Q.apply_ne_top z)]
        have htsum := Q.tsum_coe; rw [tsum_fintype] at htsum; rw [htsum, ENNReal.toReal_one]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hS_sum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Probabilistic existence of level-$\ell$ deterministic hashes for $k$ sources** (Section VI,
line 798). -/
theorem exists_multiRefineBlockCode_le {k b n_prev t : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] [∀ j, DecidableEq (𝒳 j)]
    {kPrev kCur : Fin k → ℕ} (ht : t ≤ b)
    (C_prev : MultiSourceBlockCode 𝒳 n_prev kPrev) (p : PMF (∀ j : Fin k, 𝒳 j)) :
    ∃ (h : ∀ j : Fin k, (Fin b → (Fin n_prev → 𝒳 j)) → (Fin (kCur j) → Bool))
      (x₀ : ∀ j : Fin k, 𝒳 j),
      (multiRefineBlockCode C_prev h t x₀).blockErrorProb p ≤
        (Nat.choose b t : ℝ) * (C_prev.blockErrorProb p) ^ t +
        ∑ j : Fin k, (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(kCur j : ℝ)) := by
  classical
  obtain ⟨x₀, _⟩ := p.support_nonempty
  let A (j : Fin k) := Fin n_prev → 𝒳 j
  let H_j (j : Fin k) := (Fin b → A j) → (Fin (kCur j) → Bool)
  let H := ∀ j : Fin k, H_j j
  let N_j (j : Fin k) : ℝ := Fintype.card (H_j j)
  let N : ℝ := Fintype.card H
  have hN_eq : N = ∏ j : Fin k, N_j j := by dsimp [N, H, N_j]; rw [Fintype.card_pi, Nat.cast_prod]
  let xOf (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)) (j : Fin k) : Fin b → A j :=
    fun s a ↦ w s a j
  let zHatOf (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)) :
      Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j) :=
    fun s ↦ C_prev.dec (fun j ↦ C_prev.enc j (fun a ↦ w s a j))
  let xHatOf (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)) (j : Fin k) : Fin b → A j :=
    fun s a ↦ zHatOf w s a j
  let BadS (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)) (s : Fin b) : Prop :=
    zHatOf w s ≠ w s
  let Ball (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)) (j : Fin k) : Finset (Fin b → A j) :=
    Finset.univ.filter fun x' ↦ subBlockDist x' (xHatOf w j) ≤ t ∧ x' ≠ xOf w j
  have hpt : ∀ (h : H) (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)),
      (if (multiRefineBlockCode C_prev h t x₀).dec
          (fun j ↦ (multiRefineBlockCode C_prev h t x₀).enc j
            (fun i ↦ ((multiSubBlockEquiv 𝒳 b n_prev).symm w i) j)) ≠
          (multiSubBlockEquiv 𝒳 b n_prev).symm w then (1 : ℝ) else 0) ≤
      (if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then (1 : ℝ) else 0) +
      ∑ j : Fin k, ∑ x' ∈ Ball w j, if h j x' = h j (xOf w j) then (1 : ℝ) else 0 := by
    intro h w
    have hnn0 : 0 ≤ (if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then
        (1 : ℝ) else 0) := by split_ifs <;> positivity
    have hnnj : ∀ j : Fin k, 0 ≤ ∑ x' ∈ Ball w j, if h j x' = h j (xOf w j) then (1 : ℝ) else 0 :=
      fun j ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hsum_nn : 0 ≤ ∑ j : Fin k, ∑ x' ∈ Ball w j,
        if h j x' = h j (xOf w j) then (1 : ℝ) else 0 := Finset.sum_nonneg fun j _ ↦ hnnj j
    by_cases herr : (multiRefineBlockCode C_prev h t x₀).dec
        (fun j ↦ (multiRefineBlockCode C_prev h t x₀).enc j
          (fun i ↦ ((multiSubBlockEquiv 𝒳 b n_prev).symm w i) j)) =
        (multiSubBlockEquiv 𝒳 b n_prev).symm w
    · simp only [ne_eq, herr, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [ne_eq, herr, not_false_eq_true, ↓reduceIte]
      have href_ne : multiRefineLevelDec (fun j _ _ ↦ x₀ j) h t (xHatOf w)
          (fun j ↦ h j (xOf w j)) ≠ xOf w := by
        intro href_eq
        apply herr
        dsimp [multiRefineBlockCode]
        simp_rw [multiSubBlockEquiv_proj]
        simp only [Equiv.apply_symm_apply]
        congr 1
        ext s a j
        exact congrFun (congrFun (congrFun href_eq j) s) a
      rcases multiRefineLevelDec_ne_imp_events (fun j _ _ ↦ x₀ j) h t (xOf w) (xHatOf w)
          href_ne with ⟨j, hj⟩ | ⟨j, x', hx'ne, hx'd, hh⟩
      · have hcard_ge : t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card := by
          refine hj.le.trans (Finset.card_le_card fun s hs ↦ ?_)
          have hne := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,
            fun heq ↦ hne (by dsimp [xHatOf, xOf]; rw [heq])⟩
        simp only [hcard_ge, ↓reduceIte]; linarith
      · have hmem : x' ∈ Ball w j := Finset.mem_filter.mpr ⟨Finset.mem_univ x', hx'd, hx'ne⟩
        have hle1 : (1 : ℝ) ≤ ∑ x'' ∈ Ball w j, if h j x'' = h j (xOf w j) then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun x'' ↦ if h j x'' = h j (xOf w j) then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hmem
          simpa [hh] using this
        have hle_sum : (1 : ℝ) ≤ ∑ j' : Fin k, ∑ x'' ∈ Ball w j',
            if h j' x'' = h j' (xOf w j') then (1 : ℝ) else 0 :=
          hle1.trans (Finset.single_le_sum (fun j' _ ↦ hnnj j') (Finset.mem_univ j))
        linarith
  have hsum_h : ∀ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j),
      (∑ h : H,
        if (multiRefineBlockCode C_prev h t x₀).dec
            (fun j ↦ (multiRefineBlockCode C_prev h t x₀).enc j
              (fun i ↦ ((multiSubBlockEquiv 𝒳 b n_prev).symm w i) j)) ≠
            (multiSubBlockEquiv 𝒳 b n_prev).symm w then (1 : ℝ) else 0) ≤
      N * ((if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then (1 : ℝ) else 0) +
        ∑ j : Fin k, (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(kCur j : ℝ))) := fun w ↦ by
    have hle := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hpt h w
    rw [Finset.sum_add_distrib] at hle
    have h0 : (∑ _h : H, if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then
        (1 : ℝ) else 0) =
        N * (if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then (1 : ℝ) else 0) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hj_term : ∀ j : Fin k,
        (∑ h : H, ∑ x' ∈ Ball w j, if h j x' = h j (xOf w j) then (1 : ℝ) else 0) ≤
        N * ((Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(kCur j : ℝ))) := fun j ↦ by
      rw [Finset.sum_comm]
      have hterm : ∀ x' ∈ Ball w j,
          (∑ h : H, if h j x' = h j (xOf w j) then (1 : ℝ) else 0) =
            N * (2 : ℝ) ^ (-(kCur j : ℝ)) := fun x' hx' ↦ by
        let eqv := Equiv.piSplitAt j H_j
        let F_rest := ∀ j' : {j' : Fin k // j' ≠ j}, H_j j'.1
        have hsum_split :
            (∑ h : H, if h j x' = h j (xOf w j) then (1 : ℝ) else 0) =
              ∑ g : F_rest, ∑ f : H_j j, if f x' = f (xOf w j) then (1 : ℝ) else 0 := by
          rw [← eqv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
          have hjj : (eqv.symm (f, g)) j = f := by simp [eqv, Equiv.piSplitAt_symm_apply]
          rw [hjj]
        have hsum_f : (∑ f : H_j j, if f x' = f (xOf w j) then (1 : ℝ) else 0) =
            N_j j * (2 : ℝ) ^ (-(kCur j : ℝ)) :=
          sum_enc_collision (kCur j) (Finset.mem_filter.mp hx').2.2
        have hN_split : N = (Fintype.card F_rest : ℝ) * N_j j := by
          have hc : Fintype.card H = Fintype.card (H_j j × F_rest) := Fintype.card_congr eqv
          rw [Fintype.card_prod] at hc
          change (Fintype.card H : ℝ) = (Fintype.card F_rest : ℝ) * (Fintype.card (H_j j) : ℝ)
          exact_mod_cast hc.trans (mul_comm _ _)
        rw [hsum_split, Finset.sum_congr rfl fun _ _ ↦ hsum_f, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hN_split, mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Ball w j).card : ℝ) ≤
          (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t := by
        refine (Nat.cast_le.mpr (Finset.card_le_card fun x' hx' ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ x', (Finset.mem_filter.mp hx').2.1⟩)).trans ?_
        have hball := card_subBlockDist_ball_le_multi ht (xHatOf w j)
        have hcardA : (Fintype.card (A j) : ℝ) = (Fintype.card (𝒳 j) : ℝ) ^ n_prev := by
          simp [A]
        rwa [hcardA] at hball
      calc
        ((Ball w j).card : ℝ) * (N * (2 : ℝ) ^ (-(kCur j : ℝ)))
          ≤ ((Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t) *
              (N * (2 : ℝ) ^ (-(kCur j : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = N * ((Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
              (2 : ℝ) ^ (-(kCur j : ℝ))) := by ring
    have hsum_j :
        (∑ h : H, ∑ j : Fin k, ∑ x' ∈ Ball w j,
          if h j x' = h j (xOf w j) then (1 : ℝ) else 0) ≤
        N * ∑ j : Fin k, (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(kCur j : ℝ)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hj_term j
    linarith
  let B : ℝ :=
    (Nat.choose b t : ℝ) * (C_prev.blockErrorProb p) ^ t +
    ∑ j : Fin k, (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
      (2 : ℝ) ^ (-(kCur j : ℝ))
  have havg :
      ∑ h : H, (multiRefineBlockCode C_prev h t x₀).blockErrorProb p ≤ ∑ _h : H, B := by
    let Q_prev := PMF.pi (fun _ : Fin n_prev ↦ p)
    have h1 : ∑ h : H, (multiRefineBlockCode C_prev h t x₀).blockErrorProb p =
        ∑ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j), (∏ s : Fin b, (Q_prev (w s)).toReal) *
          ∑ h : H,
            if (multiRefineBlockCode C_prev h t x₀).dec
                (fun j ↦ (multiRefineBlockCode C_prev h t x₀).enc j
                  (fun i ↦ ((multiSubBlockEquiv 𝒳 b n_prev).symm w i) j)) ≠
                (multiSubBlockEquiv 𝒳 b n_prev).symm w then (1 : ℝ) else 0 := by
      simp_rw [MultiSourceBlockCode.blockErrorProb_def]
      rw [Finset.sum_comm, ← (multiSubBlockEquiv 𝒳 b n_prev).symm.sum_comp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [pmf_pi_multiSubBlockEquiv_symm p b n_prev w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> ring
    rw [h1]
    have hsum_w_one :
        ∑ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j), ∏ s : Fin b, (Q_prev (w s)).toReal = 1 := by
      rw [← Fintype.prod_sum
        (fun (_ : Fin b) (z : Fin n_prev → ∀ j : Fin k, 𝒳 j) ↦ (Q_prev z).toReal)]
      refine Finset.prod_eq_one fun s _ ↦ ?_
      rw [← ENNReal.toReal_sum (fun z _ ↦ Q_prev.apply_ne_top z)]
      have htsum := Q_prev.tsum_coe
      rw [tsum_fintype] at htsum
      rw [htsum, ENNReal.toReal_one]
    have h2 : ∑ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j),
          (∏ s : Fin b, (Q_prev (w s)).toReal) *
            (N * ((if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then
                (1 : ℝ) else 0) +
              ∑ j : Fin k, (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(kCur j : ℝ)))) ≤
        ∑ _h : H, B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ ≤ N * B
      have hterm : ∀ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j),
          (∏ s : Fin b, (Q_prev (w s)).toReal) *
            (N * ((if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then
                (1 : ℝ) else 0) +
              ∑ j : Fin k, (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(kCur j : ℝ)))) =
          N * ((if t ≤ (Finset.univ.filter (fun s : Fin b ↦ BadS w s)).card then
              ∏ s : Fin b, (Q_prev (w s)).toReal else 0) +
            (∏ s : Fin b, (Q_prev (w s)).toReal) *
              (∑ j : Fin k, (Nat.choose b t : ℝ) * ((Fintype.card (𝒳 j) : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(kCur j : ℝ)))) :=
        fun w ↦ by split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_w_one,
        one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hfail := multi_subblock_failure_prob_le (b := b) (t := t) C_prev p
      dsimp [B, BadS, zHatOf, xOf]
      linarith
    exact (Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (hsum_h w)
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans h2
  have hne : (Finset.univ : Finset H).Nonempty := ⟨fun _ _ _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨h, _, hh⟩ := Finset.exists_le_of_sum_le hne havg
  exact ⟨h, x₀, hh⟩

end MultiSourceHierarchicalConstruction

end Papers.arxiv_2204_07518

end
