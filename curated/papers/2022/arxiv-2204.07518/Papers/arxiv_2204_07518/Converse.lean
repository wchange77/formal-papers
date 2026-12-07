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

public import Papers.arxiv_2204_07518.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Local Decoding Error Probability Lower Bound and Necessity of Confusability

Formalization of Sections II.B.1, II.C, III, and IV of *Random Access in Distributed Source Coding*
(`arXiv:2204.07518v1`):
- **Lemma 1** (, Section IV.A, lines 265–272): reverse
  hypercontractivity for i.i.d. product distributions with full support in both `Set`
  (`lemma_reverse_hypercontractivity`) and `Finset` (`lemma_reverse_hypercontractivity_finset`)
  forms.
- **Lemma 3** (, Section IV.A, lines 346–369) and the **MAP local-estimator
  lower bounds** (Section IV.B, equations `(9)–(11)`, lines 478–494): the rate-distortion average
  Hamming distortion lower bound (`lemma_rate_distortion_hamming_sum`), the worst-case coordinate
  and local-codeword lower bound (`lemma_worsti`), and the resulting MAP symbol bounds
  (`lemma_worsti_map_bounds`).
- **Lemma 4** (, Section IV.B, lines 522–532 and 552–571): lower bound on
  the side-information local decoding error probability in terms of the Markov-coupled pair
  $(X^n, \widetilde{X}^n) \sim (p_{X\widetilde{X}})^{\otimes n}$ (`lemma_pmap_pxx'`).
- **Theorem 2** (, Section III, lines 178–182, and Section IV.B,
  lines 533–551): for any $\mathcal{X}$-confusable source $p_{XY}$ and rate $R_1 < H(X)$, any
  non-adaptive local estimator of $X_i$ probing at most $r^{\mathrm{wc}}$ bits of $C^{n R_1}(X^n)$
  with full access to $Y^n$ incurs worst-case local error at least
  $\delta_0 2^{-c r^{\mathrm{wc}}}$ (`thm_converse_general`, `thm_converse_general_distributed`),
  extending to adaptive decision-tree decoders probing at most $r^{\mathrm{wc}}$ bits
  (`AdaptiveBitQuery`, `thm_converse_general_adaptive`, Section II.B.1, line 141).
- **Strong locality above marginal entropies** (Section I, line 67; Section II.C, line 155):
  whenever $R_1 > H(X)$ and $R_2 > H(Y)$, strong locality is achievable by separately encoding
  $X^n$ and $Y^n$ (`strong_locality_of_gt_marginals`).
- **Theorem 3** (, Section III, lines 188–203): if $p_{XY}$
  is not $\mathcal{X}$-confusable, strong locality is achievable at some rate $R_1 < H(X)$ and
  $R_2 = H(Y)$ via symbol merging (`thm_yconfusable_necessary`).
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

/-! ### Indicator and coordinatewise pushforward helpers -/

section IndicatorAndPushforwardHelpers

private lemma ite_nonneg_of_nonneg {P : Prop} [Decidable P] {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ if P then w else 0 := by
  by_cases h : P <;> simp [h, hw]

private lemma ite_le_ite_of_imp {P Q : Prop} [Decidable P] [Decidable Q] {w : ℝ}
    (hw : 0 ≤ w) (h : P → Q) :
    (if P then w else 0) ≤ if Q then w else 0 := by
  by_cases hP : P
  · simp [hP, h hP]
  · by_cases hQ : Q <;> simp [hP, hQ, hw]

private lemma ite_le_ite_add_ite {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {w : ℝ} (hw : 0 ≤ w) (h : ¬ Q → ¬ R → ¬ P) :
    (if P then w else 0) ≤ (if Q then w else 0) + (if R then w else 0) := by
  by_cases hQ : Q <;> by_cases hR : R
  · by_cases hP : P <;> simp [hP, hQ, hR, hw]
  · by_cases hP : P <;> simp [hP, hQ, hR, hw]
  · by_cases hP : P <;> simp [hP, hQ, hR, hw]
  · simp [h hQ hR, hQ, hR]

private lemma sum_toReal_map {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (Q : PMF γ₁) (π : γ₁ → γ₂) (φ : γ₂ → ℝ) :
    ∑ y : γ₂, ((Q.map π) y).toReal * φ y = ∑ z : γ₁, (Q z).toReal * φ (π z) := by
  classical
  have hval : ∀ y : γ₂, ((Q.map π) y).toReal =
      ∑ z : γ₁, if y = π z then (Q z).toReal else 0 := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun z _ ↦ by split_ifs <;> simp [Q.apply_ne_top z])]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases hy : y = π z <;> simp [hy]
  simp_rw [hval, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ by simp

private lemma sum_pi_toReal_ite_comp {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF α) (π : α → β) {n : ℕ} (P : (Fin n → β) → Prop) [DecidablePred P] :
    (∑ z : Fin n → α, if P (fun i ↦ π (z i)) then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) =
      ∑ w : Fin n → β, if P w then (PMF.pi (fun _ : Fin n ↦ q.map π) w).toReal else 0 := by
  have h := sum_toReal_map (PMF.pi (fun _ : Fin n ↦ q)) (fun z i ↦ π (z i))
    (fun w ↦ if P w then 1 else 0)
  rw [map_coordTuple_pi q π] at h
  simp only [mul_boole] at h
  exact h.symm

end IndicatorAndPushforwardHelpers

/-! ### Section IV.A: Lemma 1 (Reverse hypercontractivity) -/

section ReverseHypercontractivityLemma

/-- **Lemma 1 (`Set` / outer-measure form)** (,
Section IV.A, lines 265–272): for any finite-alphabet joint distribution `p : PMF (𝒱 × 𝒲)` with
full support, there exist finite constants $\alpha_0 > 1$ and $\beta_0 > 1$ such that for all
$n \in \mathbb{N}$ and all events $A \subseteq \mathcal{V}^n$, $B \subseteq \mathcal{W}^n$,
$\Pr[V^n \in A]^{\alpha_0} \Pr[W^n \in B]^{\beta_0} \le \Pr[V^n \in A,\, W^n \in B]$. -/
theorem lemma_reverse_hypercontractivity {𝒱 𝒲 : Type*} [Finite 𝒱] [Finite 𝒲]
    (p : PMF (𝒱 × 𝒲)) (hp : ∀ v w, 0 < p (v, w)) :
    ∃ α₀ > (1 : ℝ), ∃ β₀ > (1 : ℝ),
      ∀ (n : ℕ) (A : Set (Fin n → 𝒱)) (B : Set (Fin n → 𝒲)),
        ((PMF.pi (fun _ : Fin n ↦ p.map Prod.fst)).toOuterMeasure A).toReal ^ α₀ *
          ((PMF.pi (fun _ : Fin n ↦ p.map Prod.snd)).toOuterMeasure B).toReal ^ β₀ ≤
          ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
            {vw : Fin n → 𝒱 × 𝒲 | (fun i ↦ (vw i).1) ∈ A ∧ (fun i ↦ (vw i).2) ∈ B}).toReal :=
  PaperLib.InformationTheory.reverse_hypercontractivity_event p hp

/-- **Lemma 1 (`Finset` form)** (, Section IV.A,
lines 265–272): finitary subset formulation of reverse hypercontractivity for $p^{\otimes n}$. -/
theorem lemma_reverse_hypercontractivity_finset {𝒱 𝒲 : Type*} [Fintype 𝒱] [Fintype 𝒲]
    (p : PMF (𝒱 × 𝒲)) (hp : ∀ v w, 0 < p (v, w)) :
    ∃ α₀ > (1 : ℝ), ∃ β₀ > (1 : ℝ),
      ∀ (n : ℕ) (A : Finset (Fin n → 𝒱)) (B : Finset (Fin n → 𝒲)),
        (∑ v ∈ A, (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) v).toReal) ^ α₀ *
          (∑ w ∈ B, (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) w).toReal) ^ β₀ ≤
          ∑ vw : Fin n → 𝒱 × 𝒲,
            @ite ℝ ((fun i ↦ (vw i).1) ∈ A ∧ (fun i ↦ (vw i).2) ∈ B)
              (Classical.propDecidable _)
              (PMF.pi (fun _ : Fin n ↦ p) vw).toReal 0 :=
  PaperLib.InformationTheory.reverse_hypercontractivity_finset p hp

end ReverseHypercontractivityLemma

/-! ### Section IV.A & IV.B: Lemma 3 (Rate-distortion) and MAP local-estimator bounds `(9)–(11)` -/

section RateDistortionAndMAPBounds

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (q : PMF α) :
    ∑ x : α, (q x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ q.apply_ne_top x)]
  have htsum := q.tsum_coe
  rw [tsum_fintype] at htsum
  rw [htsum, ENNReal.toReal_one]

private lemma two_le_card_of_pmfEntropyBase_pos {𝒳 : Type*} [Fintype 𝒳]
    {p_X : PMF 𝒳} (hH : 0 < pmfEntropyBase 2 p_X) : 2 ≤ Fintype.card 𝒳 := by
  by_contra hlt
  have : Subsingleton 𝒳 := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hzero : pmfEntropyBase 2 p_X = 0 := by
    rw [pmfEntropyBase_def, Finset.sum_eq_zero (fun x _ ↦ ?_), zero_div]
    have h1 : (p_X x).toReal = 1 := by
      have htot := pmf_sum_toReal_eq_one p_X
      rwa [Finset.sum_eq_single x (fun y _ hxy ↦ absurd (Subsingleton.elim y x) hxy)
        (fun h ↦ absurd (Finset.mem_univ x) h)] at htot
    simp [h1]
  linarith

private lemma neg_log_one_sub_le_two_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    -Real.log (1 - ε) ≤ 2 * ε := by
  have hpos : 0 < 1 - ε := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hrew : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by field_simp [hpos.ne']; ring
  have hdiv : ε / (1 - ε) ≤ 2 * ε := by rw [div_le_iff₀ hpos]; nlinarith
  linarith

private lemma sum_local_hamming_weight_eq_one {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (hcard : 2 ≤ Fintype.card 𝒳) {ε : ℝ} (hhat : 𝒳) :
    let M : ℝ := (Fintype.card 𝒳 : ℝ) - 1
    (∑ a : 𝒳, if a ≠ hhat then ε / M else 1 - ε) = 1 := by
  intro M
  have hM_pos : 0 < M := by
    dsimp only [M]; have : (2 : ℝ) ≤ Fintype.card 𝒳 := by exact_mod_cast hcard
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hhat)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have herase : ∀ a ∈ Finset.univ.erase hhat,
      (if a ≠ hhat then ε / M else 1 - ε) = ε / M := fun a ha ↦ by
    simp [(Finset.mem_erase.mp ha).1]
  have hcard_cast : ((Fintype.card 𝒳 - 1 : ℕ) : ℝ) = M := by
    dsimp only [M]
    simpa using Nat.cast_sub (by omega : 1 ≤ Fintype.card 𝒳)
  rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, hcard_cast, mul_div_cancel₀ _ hM_pos.ne']
  ring

/-- **Expected Hamming distortion lower bound** (first step in the proof of Lemma 3,
, Section IV.A, lines 356–360): if a memoryless source
$X^n \sim p_X^{\otimes n}$ is compressed into $k \le n R$ bits at rate $R < H(X)$, there exists a
constant $\delta > 0$ depending only on $p_X$ and $R$ such that for any blocklength $n \ge 1$, any
$k$-bit encoder `enc`, and any coordinate estimators `xHat`,
$\sum_{i=1}^n \Pr[\hat{X}_i(\mathrm{enc}(X^n)) \neq X_i] \ge n \delta$. -/
theorem lemma_rate_distortion_hamming_sum {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (p_X : PMF 𝒳) {R : ℝ} (hR : R < pmfEntropyBase 2 p_X) :
    ∃ δ > (0 : ℝ), ∀ (n k : ℕ), 1 ≤ n → (k : ℝ) ≤ (n : ℝ) * R →
      ∀ (enc : (Fin n → 𝒳) → (Fin k → Bool)) (xHat : ∀ _ : Fin n, (Fin k → Bool) → 𝒳),
        (n : ℝ) * δ ≤
          ∑ i : Fin n, ∑ x : Fin n → 𝒳,
            if xHat i (enc x) ≠ x i then (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal else 0 := by
  let H : ℝ := pmfEntropyBase 2 p_X
  rcases le_or_gt H 0 with hH_np | hH_pos
  · refine ⟨1, zero_lt_one, fun n k hn hk _ _ ↦ ?_⟩
    have hk_neg : (k : ℝ) < 0 :=
      hk.trans_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (hR.trans_le hH_np))
    exact False.elim (not_lt.mpr (Nat.cast_nonneg k) hk_neg)
  · have hcard : 2 ≤ Fintype.card 𝒳 := two_le_card_of_pmfEntropyBase_pos hH_pos
    let M : ℝ := (Fintype.card 𝒳 : ℝ) - 1
    have hM_ge1 : 1 ≤ M := by
      dsimp only [M]; have : (2 : ℝ) ≤ Fintype.card 𝒳 := by exact_mod_cast hcard
      linarith
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
    let R₀ : ℝ := max R 0
    let Δ : ℝ := H - R₀
    have hΔ_pos : 0 < Δ := sub_pos.mpr (max_lt hR hH_pos)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let ε : ℝ := min (1 / 2) (Δ * Real.log 2 / 4)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_Δ : ε ≤ Δ * Real.log 2 / 4 := min_le_right _ _
    have h1ε_pos : 0 < 1 - ε := by linarith
    have hεM_pos : 0 < ε / M := div_pos hε_pos hM_pos
    have hεM_lt1 : ε / M < 1 := by
      have hle : ε / M ≤ (1 / 2) / 1 := div_le_div₀ (by norm_num) hε_le_half zero_lt_one hM_ge1
      linarith
    have hneg_log_1ε_nn : 0 ≤ -Real.log (1 - ε) :=
      neg_nonneg.mpr (Real.log_nonpos h1ε_pos.le (by linarith))
    have hneg_log_1ε_le : -Real.log (1 - ε) ≤ (Δ / 2) * Real.log 2 :=
      (neg_log_one_sub_le_two_mul hε_pos hε_le_half).trans (by linarith)
    have hneg_log_εM_pos : 0 < -Real.log (ε / M) := neg_pos.mpr (Real.log_neg hεM_pos hεM_lt1)
    let δ : ℝ := (Δ / 2 * Real.log 2) / (-Real.log (ε / M))
    refine ⟨δ, div_pos (by positivity) hneg_log_εM_pos, fun n k _ hk enc xHat ↦ ?_⟩
    have hk_R₀ : (k : ℝ) ≤ (n : ℝ) * R₀ :=
      hk.trans (mul_le_mul_of_nonneg_left (le_max_left R 0) (Nat.cast_nonneg n))
    let P : PMF (Fin n → 𝒳) := PMF.pi (fun _ : Fin n ↦ p_X)
    let W : (Fin k → Bool) → (Fin n → 𝒳) → ℝ := fun c x ↦
      ∏ i : Fin n, if xHat i c ≠ x i then ε / M else 1 - ε
    have hW_pos : ∀ c x, 0 < W c x := fun c x ↦
      Finset.prod_pos fun i _ ↦ by split_ifs <;> positivity
    have hW_sum : ∀ c : Fin k → Bool, ∑ x : Fin n → 𝒳, W c x = 1 := fun c ↦ by
      dsimp only [W]
      rw [← Fintype.prod_sum (fun i a ↦ if xHat i c ≠ a then ε / M else 1 - ε)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hcongr : (∑ a : 𝒳, if xHat i c ≠ a then ε / M else 1 - ε) =
          ∑ a : 𝒳, if a ≠ xHat i c then ε / M else 1 - ε :=
        Finset.sum_congr rfl fun a _ ↦ by by_cases h : a = xHat i c <;> simp [h, ne_comm]
      rw [hcongr]; exact sum_local_hamming_weight_eq_one hcard (xHat i c)
    let w : (Fin n → 𝒳) → ℝ := fun x ↦ ((2 : ℝ) ^ k)⁻¹ * W (enc x) x
    have hw_pos : ∀ x, 0 < w x := fun x ↦
      mul_pos (inv_pos.mpr (pow_pos (by norm_num) k)) (hW_pos (enc x) x)
    have hw_sum_le : ∑ x : Fin n → 𝒳, w x ≤ 1 := by
      dsimp only [w]; rw [← Finset.mul_sum]
      have hle_all : (∑ x : Fin n → 𝒳, W (enc x) x) ≤
          ∑ c : Fin k → Bool, ∑ x : Fin n → 𝒳, W c x := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun x _ ↦
          Finset.single_le_sum (fun c _ ↦ (hW_pos c x).le) (Finset.mem_univ (enc x))
      simp_rw [hW_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hle_all
      exact (mul_le_mul_of_nonneg_left hle_all
        (inv_nonneg.mpr (pow_nonneg (by norm_num) k))).trans_eq
        (inv_mul_cancel₀ (pow_ne_zero k (by norm_num)))
    have hlog_w : ∀ x : Fin n → 𝒳,
        -Real.log (w x) ≤ (k : ℝ) * Real.log 2 + (n : ℝ) * (-Real.log (1 - ε)) +
          ∑ i : Fin n, if xHat i (enc x) ≠ x i then -Real.log (ε / M) else 0 := fun x ↦ by
      dsimp only [w, W]
      rw [Real.log_mul (inv_ne_zero (pow_ne_zero k (by norm_num))) (hW_pos (enc x) x).ne',
        Real.log_inv, Real.log_pow, Real.log_prod (fun i _ ↦ by split_ifs <;> positivity),
        neg_add, neg_neg, ← Finset.sum_neg_distrib]
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        (by split_ifs <;> linarith :
          -Real.log (if xHat i (enc x) ≠ x i then ε / M else 1 - ε) ≤
            -Real.log (1 - ε) + if xHat i (enc x) ≠ x i then -Real.log (ε / M) else 0)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_i
      linarith
    have hgibbs : ∀ x : Fin n → 𝒳,
        Real.negMulLog (P x).toReal ≤
          (P x).toReal * (-Real.log (w x)) + (w x - (P x).toReal) := fun x ↦ by
      rcases eq_or_ne (P x).toReal 0 with h0 | hne
      · simp [h0, (hw_pos x).le]
      · have hp_pos : 0 < (P x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm
        have hmul := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hw_pos x) hp_pos)) hp_pos.le
        rw [Real.log_div (hw_pos x).ne' hp_pos.ne',
          show (P x).toReal * (w x / (P x).toReal - 1) = w x - (P x).toReal by
            field_simp [hp_pos.ne']] at hmul
        rw [Real.negMulLog_def]; linarith
    have hsum_gibbs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hgibbs x
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, pmf_sum_toReal_eq_one P] at hsum_gibbs
    have hH_pi : ∑ x : Fin n → 𝒳, Real.negMulLog (P x).toReal =
        (n : ℝ) * H * Real.log 2 := by
      have h1 := pmfEntropyBase_pi_const 2 n p_X
      rwa [pmfEntropyBase_def, show Real.log (2 : ℕ) = Real.log 2 by norm_num,
        div_eq_iff hlog2_pos.ne'] at h1
    have hsum_w : ∑ x : Fin n → 𝒳, (P x).toReal * (-Real.log (w x)) ≤
        (k : ℝ) * Real.log 2 + (n : ℝ) * (-Real.log (1 - ε)) +
          (-Real.log (ε / M)) *
            ∑ i : Fin n, ∑ x : Fin n → 𝒳,
              if xHat i (enc x) ≠ x i then (P x).toReal else 0 := by
      refine (Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (hlog_w x) ENNReal.toReal_nonneg).trans_eq ?_
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one P,
        one_mul, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    have hk_log : (k : ℝ) * Real.log 2 ≤ (n : ℝ) * R₀ * Real.log 2 :=
      mul_le_mul_of_nonneg_right hk_R₀ hlog2_pos.le
    have hn_log : (n : ℝ) * (-Real.log (1 - ε)) ≤ (n : ℝ) * ((Δ / 2) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hneg_log_1ε_le (Nat.cast_nonneg n)
    have hHR₀ : (n : ℝ) * H * Real.log 2 -
        ((n : ℝ) * R₀ * Real.log 2 + (n : ℝ) * ((Δ / 2) * Real.log 2)) =
        (n : ℝ) * (Δ / 2 * Real.log 2) := by dsimp only [Δ]; ring
    rw [show (n : ℝ) * δ = ((n : ℝ) * (Δ / 2 * Real.log 2)) / (-Real.log (ε / M)) by
      dsimp only [δ]; ring]
    exact (div_le_iff₀ hneg_log_εM_pos).mpr (by linarith)

/-- **Lemma 3 (Rate-distortion)** (, Section IV.A, lines 346–353): for any
source `p_X : PMF 𝒳` and rate $R < H(X)$, there exists a constant $\delta > 0$ (depending only on
$p_X$ and $R$) such that for any blocklength $n \ge 1$, compressed length $k \le n R$, locality
$r^{\mathrm{wc}}$, probe sets `I : Fin n → Finset (Fin k)` with $|I_i| \le r^{\mathrm{wc}}$, and
local estimators `xHatLoc : ∀ i, (I i → Bool) → 𝒳`:
1. There exists an index `i : Fin n` with $\Pr[\hat{X}_i(C_{\mathcal{I}_i}) \neq X_i] \ge \delta$.
2. For any index `i : Fin n` satisfying $\Pr[\hat{X}_i(C_{\mathcal{I}_i}) \neq X_i] \ge \delta$
   (in particular any maximizer index), there exists a local codeword `c : I i → Bool` such that
   $\Pr[\hat{X}_i(C_{\mathcal{I}_i}) \neq X_i,\, C_{\mathcal{I}_i} = c] \ge
   \delta 2^{-r^{\mathrm{wc}}}$. -/
theorem lemma_worsti {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (p_X : PMF 𝒳) {R : ℝ} (hR : R < pmfEntropyBase 2 p_X) :
    ∃ δ > (0 : ℝ), ∀ (n k r_wc : ℕ), 1 ≤ n → (k : ℝ) ≤ (n : ℝ) * R →
      ∀ (enc : (Fin n → 𝒳) → (Fin k → Bool))
        (I : Fin n → Finset (Fin k)), (∀ i : Fin n, (I i).card ≤ r_wc) →
        ∀ (xHatLoc : ∀ i : Fin n, (I i → Bool) → 𝒳),
          (∃ i : Fin n,
            δ ≤ ∑ x : Fin n → 𝒳,
              if xHatLoc i (fun j ↦ enc x j.1) ≠ x i then
                (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal
              else 0) ∧
          (∀ i : Fin n,
            (δ ≤ ∑ x : Fin n → 𝒳,
              if xHatLoc i (fun j ↦ enc x j.1) ≠ x i then
                (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal
              else 0) →
            ∃ c : I i → Bool,
              δ * (2 : ℝ) ^ (-(r_wc : ℝ)) ≤
                ∑ x : Fin n → 𝒳,
                  if xHatLoc i (fun j ↦ enc x j.1) ≠ x i ∧ (fun j : I i ↦ enc x j.1) = c then
                    (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal
                  else 0) := by
  obtain ⟨δ, hδ_pos, hsum⟩ := lemma_rate_distortion_hamming_sum p_X hR
  refine ⟨δ, hδ_pos, fun n k r_wc hn hk enc I hI xHatLoc ↦ ?_⟩
  let P : PMF (Fin n → 𝒳) := PMF.pi (fun _ : Fin n ↦ p_X)
  let err : Fin n → ℝ := fun i ↦
    ∑ x : Fin n → 𝒳, if xHatLoc i (fun j ↦ enc x j.1) ≠ x i then (P x).toReal else 0
  constructor
  · have htot := hsum n k hn hk enc (fun i cw ↦ xHatLoc i (fun j ↦ cw j.1))
    by_contra! hlt
    have hsum_lt : ∑ i : Fin n, err i < ∑ _i : Fin n, δ :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hlt i
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_lt
    exact not_le.mpr hsum_lt htot
  · intro i hi
    let errLoc : (I i → Bool) → ℝ := fun c ↦
      ∑ x : Fin n → 𝒳,
        if xHatLoc i (fun j ↦ enc x j.1) ≠ x i ∧ (fun j : I i ↦ enc x j.1) = c then
          (P x).toReal
        else 0
    have herr_decomp : err i = ∑ c : I i → Bool, errLoc c := by
      dsimp only [err, errLoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (fun j : I i ↦ enc x j.1)]
      · simp
      · intro c _ hne; simp [show ¬ (fun j : I i ↦ enc x j.1) = c from fun h ↦ hne h.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨c, _, hc_max⟩ := Finset.exists_max_image Finset.univ errLoc
      ⟨fun _ ↦ false, Finset.mem_univ _⟩
    have herrLoc_nn : 0 ≤ errLoc c :=
      Finset.sum_nonneg fun x _ ↦ ite_nonneg_of_nonneg ENNReal.toReal_nonneg
    have herr_le : err i ≤ (Fintype.card (I i → Bool) : ℝ) * errLoc c := by
      rw [herr_decomp]
      refine (Finset.sum_le_sum fun c' hc' ↦ hc_max c' hc').trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_le : (Fintype.card (I i → Bool) : ℝ) ≤ (2 : ℝ) ^ (r_wc : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hI i)
    have hδ_le : δ ≤ (2 : ℝ) ^ (r_wc : ℝ) * errLoc c :=
      hi.trans (herr_le.trans (mul_le_mul_of_nonneg_right hcard_le herrLoc_nn))
    refine ⟨c, ?_⟩
    calc
      δ * (2 : ℝ) ^ (-(r_wc : ℝ))
        ≤ ((2 : ℝ) ^ (r_wc : ℝ) * errLoc c) * (2 : ℝ) ^ (-(r_wc : ℝ)) :=
          mul_le_mul_of_nonneg_right hδ_le (Real.rpow_nonneg (by norm_num) _)
      _ = errLoc c * ((2 : ℝ) ^ (r_wc : ℝ) * (2 : ℝ) ^ (-(r_wc : ℝ))) := by ring
      _ = errLoc c := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]

/-- **MAP local-estimator probability lower bounds** (Section IV.B, equations `(9)–(11)`,
, , , lines 478–494):
applying Lemma 3 (`lemma_worsti`) to the MAP local estimator
$\bar{x}(i, c) \in \arg\max_{x \in \mathcal{X}} \Pr[X_i = x,\, C_{\mathcal{I}_i}(X^n) = c]$
yields an index `i : Fin n`, a local codeword `c : I i → Bool`, and a MAP symbol `xBar : 𝒳` such
that:
1. $\Pr[X_i \neq \bar{x},\, C_{\mathcal{I}_i}(X^n) = c] \ge \delta 2^{-r^{\mathrm{wc}}}$,
2. $|\mathcal{X}| \cdot \Pr[X_i = \bar{x},\, C_{\mathcal{I}_i}(X^n) = c] \ge
   \Pr[C_{\mathcal{I}_i}(X^n) = c]$, and
3. $\Pr[X_i = \bar{x},\, C_{\mathcal{I}_i}(X^n) = c] \ge
   \delta 2^{-r^{\mathrm{wc}}} / |\mathcal{X}|$. -/
theorem lemma_worsti_map_bounds {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (p_X : PMF 𝒳) {R : ℝ} (hR : R < pmfEntropyBase 2 p_X) :
    ∃ δ > (0 : ℝ), ∀ (n k r_wc : ℕ), 1 ≤ n → (k : ℝ) ≤ (n : ℝ) * R →
      ∀ (enc : (Fin n → 𝒳) → (Fin k → Bool))
        (I : Fin n → Finset (Fin k)), (∀ i : Fin n, (I i).card ≤ r_wc) →
        ∃ (i : Fin n) (c : I i → Bool) (xBar : 𝒳),
          δ * (2 : ℝ) ^ (-(r_wc : ℝ)) ≤
            (∑ x : Fin n → 𝒳,
              if x i ≠ xBar ∧ (fun j : I i ↦ enc x j.1) = c then
                (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal
              else 0) ∧
          (∑ x : Fin n → 𝒳,
            if (fun j : I i ↦ enc x j.1) = c then
              (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal
            else 0) ≤
            (Fintype.card 𝒳 : ℝ) *
              (∑ x : Fin n → 𝒳,
                if x i = xBar ∧ (fun j : I i ↦ enc x j.1) = c then
                  (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal
                else 0) ∧
          δ * (2 : ℝ) ^ (-(r_wc : ℝ)) / (Fintype.card 𝒳 : ℝ) ≤
            (∑ x : Fin n → 𝒳,
              if x i = xBar ∧ (fun j : I i ↦ enc x j.1) = c then
                (PMF.pi (fun _ : Fin n ↦ p_X) x).toReal
              else 0) := by
  obtain ⟨δ, hδ_pos, hworsti⟩ := lemma_worsti p_X hR
  refine ⟨δ, hδ_pos, fun n k r_wc hn hk enc I hI ↦ ?_⟩
  obtain ⟨x₀, _⟩ := p_X.support_nonempty
  have hne_𝒳 : (Finset.univ : Finset 𝒳).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card 𝒳 := Nat.cast_pos.mpr (Finset.card_pos.mpr hne_𝒳)
  let P : PMF (Fin n → 𝒳) := PMF.pi (fun _ : Fin n ↦ p_X)
  let jointProb : ∀ i : Fin n, (I i → Bool) → 𝒳 → ℝ := fun i c a ↦
    ∑ x : Fin n → 𝒳, if x i = a ∧ (fun j : I i ↦ enc x j.1) = c then (P x).toReal else 0
  let xBarLoc : ∀ i : Fin n, (I i → Bool) → 𝒳 := fun i c ↦
    Classical.choose (Finset.exists_max_image Finset.univ (jointProb i c) hne_𝒳)
  have hxBar_max : ∀ (i : Fin n) (c : I i → Bool) (a : 𝒳),
      jointProb i c a ≤ jointProb i c (xBarLoc i c) := fun i c a ↦
    (Classical.choose_spec (Finset.exists_max_image Finset.univ (jointProb i c) hne_𝒳)).2
      a (Finset.mem_univ a)
  obtain ⟨⟨i, hi⟩, hloc⟩ := hworsti n k r_wc hn hk enc I hI xBarLoc
  obtain ⟨c, hc⟩ := hloc i hi
  let xBar : 𝒳 := xBarLoc i c
  have heq_ne :
      (∑ x : Fin n → 𝒳,
        if xBarLoc i (fun j ↦ enc x j.1) ≠ x i ∧ (fun j : I i ↦ enc x j.1) = c then
          (P x).toReal
        else 0) =
      ∑ x : Fin n → 𝒳,
        if x i ≠ xBar ∧ (fun j : I i ↦ enc x j.1) = c then (P x).toReal else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hcx : (fun j : I i ↦ enc x j.1) = c
    · simp only [hcx, and_true, xBar]; by_cases hx : x i = xBarLoc i c <;> simp [hx, ne_comm]
    · simp [hcx]
  have hbound1 : δ * (2 : ℝ) ^ (-(r_wc : ℝ)) ≤
      ∑ x : Fin n → 𝒳,
        if x i ≠ xBar ∧ (fun j : I i ↦ enc x j.1) = c then (P x).toReal else 0 := heq_ne ▸ hc
  have hsum_a :
      (∑ x : Fin n → 𝒳, if (fun j : I i ↦ enc x j.1) = c then (P x).toReal else 0) =
      ∑ a : 𝒳, jointProb i c a := by
    dsimp only [jointProb]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (x i)]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbound2 :
      (∑ x : Fin n → 𝒳, if (fun j : I i ↦ enc x j.1) = c then (P x).toReal else 0) ≤
        (Fintype.card 𝒳 : ℝ) * jointProb i c xBar := by
    rw [hsum_a]
    refine (Finset.sum_le_sum fun a _ ↦ hxBar_max i c a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne_le_c :
      (∑ x : Fin n → 𝒳,
        if x i ≠ xBar ∧ (fun j : I i ↦ enc x j.1) = c then (P x).toReal else 0) ≤
      ∑ x : Fin n → 𝒳, if (fun j : I i ↦ enc x j.1) = c then (P x).toReal else 0 :=
    Finset.sum_le_sum fun _ _ ↦ ite_le_ite_of_imp ENNReal.toReal_nonneg And.right
  have hbound3 : δ * (2 : ℝ) ^ (-(r_wc : ℝ)) / (Fintype.card 𝒳 : ℝ) ≤ jointProb i c xBar :=
    (div_le_iff₀ hcard_pos).mpr ((hbound1.trans hne_le_c).trans (by linarith [hbound2]))
  exact ⟨i, c, xBar, hbound1, hbound2, hbound3⟩

end RateDistortionAndMAPBounds

/-! ### Section IV.B: Lemma 4 (Coupled MAP error lower bound) and Proof of Theorem 2 -/

section CoupledErrorBoundAndConverse

private def prodTupleEquiv (α β : Type*) (n : ℕ) :
    ((Fin n → α) × (Fin n → β)) ≃ (Fin n → α × β) where
  toFun pair t := (pair.1 t, pair.2 t)
  invFun xy := (fun t ↦ (xy t).1, fun t ↦ (xy t).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma markovCouplingPMF_toReal_apply {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (x x' : 𝒳) :
    (markovCouplingPMF p (x, x')).toReal =
      ∑ y : 𝒴, ((p (x, y)).toReal * (p (x', y)).toReal) / (marginalY p y).toReal := by
  have hsum : markovCouplingPMF p (x, x') = ∑ y : 𝒴, markovTriplePMF p (x, y, x') :=
    markovCouplingPMF_apply p x x'
  rw [hsum, ENNReal.toReal_sum (fun y _ ↦ (markovTriplePMF p).apply_ne_top (x, y, x'))]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [markovTriplePMF_apply, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- **Lemma 4** (, Section IV.B, lines 522–532, proof lines 552–571):
for any joint source `p : PMF (𝒳 × 𝒴)`, block encoder `enc : (Fin n → 𝒳) → (Fin k → Bool)`,
coordinate `i : Fin n`, probe set `I_i : Finset (Fin k)`, side-information estimator
`xHat : (I_i → Bool) → (Fin n → 𝒴) → 𝒳`, local codeword `c : I_i → Bool`, and reference symbol
`xBar : 𝒳`,
$\Pr_{(X^n, Y^n) \sim p^{\otimes n}}[\hat{X}_i(C_{\mathcal{I}_i}(X^n), Y^n) \neq X_i,\,
C_{\mathcal{I}_i}(X^n) = c] \ge
\Pr_{(X^n, \widetilde{X}^n) \sim p_{X\widetilde{X}}^{\otimes n}}[X_i = \bar{x},\,
\widetilde{X}_i \neq \bar{x},\,
C_{\mathcal{I}_i}(X^n) = C_{\mathcal{I}_i}(\widetilde{X}^n) = c]$. -/
theorem lemma_pmap_pxx' {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳]
    (p : PMF (𝒳 × 𝒴)) {n k : ℕ} (enc : (Fin n → 𝒳) → (Fin k → Bool))
    (i : Fin n) (I_i : Finset (Fin k))
    (xHat : (I_i → Bool) → (Fin n → 𝒴) → 𝒳) (c : I_i → Bool) (xBar : 𝒳) :
    (∑ xx' : Fin n → 𝒳 × 𝒳,
      if (xx' i).1 = xBar ∧ (xx' i).2 ≠ xBar ∧
          (fun j : I_i ↦ enc (fun t ↦ (xx' t).1) j.1) = c ∧
          (fun j : I_i ↦ enc (fun t ↦ (xx' t).2) j.1) = c then
        (PMF.pi (fun _ : Fin n ↦ markovCouplingPMF p) xx').toReal
      else 0) ≤
    (∑ xy : Fin n → 𝒳 × 𝒴,
      if xHat (fun j : I_i ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 ∧
          (fun j : I_i ↦ enc (fun t ↦ (xy t).1) j.1) = c then
        (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
      else 0) := by
  let locCode : (Fin n → 𝒳) → (I_i → Bool) := fun x j ↦ enc x j.1
  let Pn : (Fin n → 𝒳) → (Fin n → 𝒴) → ℝ := fun x y ↦ ∏ t : Fin n, (p (x t, y t)).toReal
  let PY : (Fin n → 𝒴) → ℝ := fun y ↦ ∏ t : Fin n, (marginalY p (y t)).toReal
  let A : (Fin n → 𝒴) → ℝ := fun y ↦
    ∑ x : Fin n → 𝒳, if x i = xBar ∧ locCode x = c then Pn x y else 0
  let B : (Fin n → 𝒴) → ℝ := fun y ↦
    ∑ x : Fin n → 𝒳, if x i ≠ xBar ∧ locCode x = c then Pn x y else 0
  have hPn_nn : ∀ x y, 0 ≤ Pn x y := fun x y ↦
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hA_nn : ∀ y, 0 ≤ A y := fun y ↦
    Finset.sum_nonneg fun x _ ↦ ite_nonneg_of_nonneg (hPn_nn x y)
  have hB_nn : ∀ y, 0 ≤ B y := fun y ↦
    Finset.sum_nonneg fun x _ ↦ ite_nonneg_of_nonneg (hPn_nn x y)
  have hrhs_eq :
      (∑ xy : Fin n → 𝒳 × 𝒴,
        if xHat (fun j : I_i ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 ∧
            (fun j : I_i ↦ enc (fun t ↦ (xy t).1) j.1) = c then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
        else 0) =
      ∑ y : Fin n → 𝒴, ∑ x : Fin n → 𝒳,
        if xHat (locCode x) y ≠ x i ∧ locCode x = c then Pn x y else 0 := by
    rw [← (prodTupleEquiv 𝒳 𝒴 n).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      simp [prodTupleEquiv, locCode, Pn, PMF.pi_apply, ENNReal.toReal_prod]
  have hmin_le_inner : ∀ y : Fin n → 𝒴,
      min (A y) (B y) ≤
        ∑ x : Fin n → 𝒳, if xHat (locCode x) y ≠ x i ∧ locCode x = c then Pn x y else 0 := by
    intro y
    by_cases hhat : xHat c y = xBar
    · refine (min_le_right (A y) (B y)).trans (Finset.sum_le_sum fun x _ ↦
        ite_le_ite_of_imp (hPn_nn x y) fun ⟨h1, h2⟩ ↦ ⟨by rw [h2, hhat]; exact h1.symm, h2⟩)
    · refine (min_le_left (A y) (B y)).trans (Finset.sum_le_sum fun x _ ↦
        ite_le_ite_of_imp (hPn_nn x y) fun ⟨h1, h2⟩ ↦ ⟨by rw [h2, h1]; exact hhat, h2⟩)
  have hAB_le_PY : ∀ y : Fin n → 𝒴, A y + B y ≤ PY y := fun y ↦ by
    have hsum_Pn : ∑ x : Fin n → 𝒳, Pn x y = PY y := by
      dsimp only [Pn, PY]
      rw [← Fintype.prod_sum (fun t a ↦ (p (a, y t)).toReal)]
      exact Finset.prod_congr rfl fun t _ ↦ (marginalY_toReal_apply p (y t)).symm
    rw [← hsum_Pn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hcx : locCode x = c
    · by_cases hxi : x i = xBar <;> simp [hcx, hxi]
    · simp [hcx, hPn_nn x y]
  have hprod_div_le_min : ∀ y : Fin n → 𝒴, (A y * B y) / PY y ≤ min (A y) (B y) := fun y ↦ by
    rcases eq_or_ne (PY y) 0 with hPY0 | hPY_ne
    · rw [hPY0, div_zero]; exact le_min (hA_nn y) (hB_nn y)
    · have hPY_pos : 0 < PY y :=
        lt_of_le_of_ne (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hPY_ne.symm
      rw [div_le_iff₀ hPY_pos]
      rcases le_total (A y) (B y) with hAB | hBA
      · rw [min_eq_left hAB]
        exact mul_le_mul_of_nonneg_left (by linarith [hA_nn y, hAB_le_PY y]) (hA_nn y)
      · rw [min_eq_right hBA, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [hB_nn y, hAB_le_PY y]) (hB_nn y)
  have hlhs_eq :
      (∑ xx' : Fin n → 𝒳 × 𝒳,
        if (xx' i).1 = xBar ∧ (xx' i).2 ≠ xBar ∧
            (fun j : I_i ↦ enc (fun t ↦ (xx' t).1) j.1) = c ∧
            (fun j : I_i ↦ enc (fun t ↦ (xx' t).2) j.1) = c then
          (PMF.pi (fun _ : Fin n ↦ markovCouplingPMF p) xx').toReal
        else 0) =
      ∑ y : Fin n → 𝒴, (A y * B y) / PY y := by
    have hfactor : ∀ x x' : Fin n → 𝒳,
        (PMF.pi (fun _ : Fin n ↦ markovCouplingPMF p) (prodTupleEquiv 𝒳 𝒳 n (x, x'))).toReal =
          ∑ y : Fin n → 𝒴, (Pn x y * Pn x' y) / PY y := fun x x' ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
      simp_rw [prodTupleEquiv, Equiv.coe_fn_mk, markovCouplingPMF_toReal_apply]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        dsimp only [Pn, PY]; rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    have hinner : ∀ y : Fin n → 𝒴,
        (A y * B y) / PY y =
          ∑ x : Fin n → 𝒳, ∑ x' : Fin n → 𝒳,
            if x i = xBar ∧ x' i ≠ xBar ∧ locCode x = c ∧ locCode x' = c then
              (Pn x y * Pn x' y) / PY y
            else 0 := fun y ↦ by
      dsimp only [A, B]
      rw [Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases h1 : x i = xBar <;> by_cases h2 : x' i ≠ xBar <;>
        by_cases h3 : locCode x = c <;> by_cases h4 : locCode x' = c <;>
        simp [h1, h2, h3, h4]
    calc
      (∑ xx' : Fin n → 𝒳 × 𝒳,
          if (xx' i).1 = xBar ∧ (xx' i).2 ≠ xBar ∧
              (fun j : I_i ↦ enc (fun t ↦ (xx' t).1) j.1) = c ∧
              (fun j : I_i ↦ enc (fun t ↦ (xx' t).2) j.1) = c then
            (PMF.pi (fun _ : Fin n ↦ markovCouplingPMF p) xx').toReal
          else 0)
        = ∑ x : Fin n → 𝒳, ∑ x' : Fin n → 𝒳, ∑ y : Fin n → 𝒴,
            if x i = xBar ∧ x' i ≠ xBar ∧ locCode x = c ∧ locCode x' = c then
              (Pn x y * Pn x' y) / PY y
            else 0 := by
          rw [← (prodTupleEquiv 𝒳 𝒳 n).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
          by_cases hcond : x i = xBar ∧ x' i ≠ xBar ∧ locCode x = c ∧ locCode x' = c
          · have hcond' : (prodTupleEquiv 𝒳 𝒳 n (x, x') i).1 = xBar ∧
                (prodTupleEquiv 𝒳 𝒳 n (x, x') i).2 ≠ xBar ∧
                (fun j : I_i ↦ enc (fun t ↦ (prodTupleEquiv 𝒳 𝒳 n (x, x') t).1) j.1) = c ∧
                (fun j : I_i ↦ enc (fun t ↦ (prodTupleEquiv 𝒳 𝒳 n (x, x') t).2) j.1) = c := hcond
            simp only [ne_eq, hcond', hcond, not_false_eq_true, and_self, ↓reduceIte]
            exact hfactor x x'
          · have hcond' : ¬ ((prodTupleEquiv 𝒳 𝒳 n (x, x') i).1 = xBar ∧
                (prodTupleEquiv 𝒳 𝒳 n (x, x') i).2 ≠ xBar ∧
                (fun j : I_i ↦ enc (fun t ↦ (prodTupleEquiv 𝒳 𝒳 n (x, x') t).1) j.1) = c ∧
                (fun j : I_i ↦ enc (fun t ↦ (prodTupleEquiv 𝒳 𝒳 n (x, x') t).2) j.1) = c) := hcond
            simp only [hcond', hcond, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ y : Fin n → 𝒴, ∑ x : Fin n → 𝒳, ∑ x' : Fin n → 𝒳,
            if x i = xBar ∧ x' i ≠ xBar ∧ locCode x = c ∧ locCode x' = c then
              (Pn x y * Pn x' y) / PY y
            else 0 :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ y : Fin n → 𝒴, (A y * B y) / PY y :=
          Finset.sum_congr rfl fun y _ ↦ (hinner y).symm
  rw [hlhs_eq, hrhs_eq]
  exact Finset.sum_le_sum fun y _ ↦ (hprod_div_le_min y).trans (hmin_le_inner y)

/-- **Theorem 2** (, Section III, lines 178–182, proof in
Section IV.B, lines 533–551): suppose source $p_{XY}$ is $\mathcal{X}$-confusable and $X^n$ is
encoded into binary codeword $C^{k_1}(X^n)$ of length $k_1 \le n R_1$ at rate $R_1 < H(X)$. Then
there exist constants $\delta_0 > 0$ and $c > 0$ (depending only on $p_{XY}$ and $R_1$) such that
for any blocklength $n \ge 1$, any probe sets `I : Fin n → Finset (Fin k₁)` of size at most
$r^{\mathrm{wc}}$, and any estimators $\hat{X}_i(C_{\mathcal{I}_i}, Y^n)$ having access to the
probed bits $C_{\mathcal{I}_i}$ and the entire uncompressed side information $Y^n$,
$\max_{1 \le i \le n} \Pr[\hat{X}_i(C_{\mathcal{I}_i}, Y^n) \neq X_i] \ge
\delta_0 2^{-c r^{\mathrm{wc}}}$. -/
theorem thm_converse_general {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳]
    (p : PMF (𝒳 × 𝒴)) (hconf : IsXConfusable p) {R₁ : ℝ} (hR₁ : R₁ < entropyX p) :
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (n k₁ r_wc : ℕ), 1 ≤ n → (k₁ : ℝ) ≤ (n : ℝ) * R₁ →
        ∀ (enc : (Fin n → 𝒳) → (Fin k₁ → Bool))
          (I : Fin n → Finset (Fin k₁)), (∀ i : Fin n, (I i).card ≤ r_wc) →
          ∀ (xHat : ∀ i : Fin n, (I i → Bool) → (Fin n → 𝒴) → 𝒳),
            ∃ i : Fin n,
              δ₀ * (2 : ℝ) ^ (-c * (r_wc : ℝ)) ≤
                ∑ xy : Fin n → 𝒳 × 𝒴,
                  if xHat i (fun j ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 then
                    (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
                  else 0 := by
  let q : PMF (𝒳 × 𝒳) := markovCouplingPMF p
  obtain ⟨α₀, hα₀, β₀, hβ₀, hrhc⟩ :=
    lemma_reverse_hypercontractivity_finset q (lemma_pxx_full_support hconf)
  obtain ⟨δ, hδ_pos, hmap⟩ := lemma_worsti_map_bounds (marginalX p) hR₁
  obtain ⟨⟨x₀, _⟩, _⟩ := p.support_nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card 𝒳 :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, Finset.mem_univ x₀⟩)
  have hα₀_pos : 0 < α₀ := zero_lt_one.trans hα₀
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  let δ₀ : ℝ := (δ / (Fintype.card 𝒳 : ℝ)) ^ α₀ * δ ^ β₀
  have hδ₀_pos : 0 < δ₀ :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hδ_pos hcard_pos) _) (Real.rpow_pos_of_pos hδ_pos _)
  let c : ℝ := α₀ + β₀
  refine ⟨δ₀, hδ₀_pos, c, add_pos hα₀_pos hβ₀_pos, fun n k₁ r_wc hn hk₁ enc I hI xHat ↦ ?_⟩
  obtain ⟨i, cLoc, xBar, hne_bound, _, heq_bound⟩ := hmap n k₁ r_wc hn hk₁ enc I hI
  refine ⟨i, ?_⟩
  let A : Finset (Fin n → 𝒳) :=
    Finset.univ.filter (fun x : Fin n → 𝒳 ↦ x i = xBar ∧ (fun j : I i ↦ enc x j.1) = cLoc)
  let B : Finset (Fin n → 𝒳) :=
    Finset.univ.filter (fun x' : Fin n → 𝒳 ↦ x' i ≠ xBar ∧ (fun j : I i ↦ enc x' j.1) = cLoc)
  have hA_sum :
      (∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ q.map Prod.fst) x).toReal) =
      ∑ x : Fin n → 𝒳,
        if x i = xBar ∧ (fun j : I i ↦ enc x j.1) = cLoc then
          (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal
        else 0 := by rw [map_fst_markovCouplingPMF p, Finset.sum_filter]
  have hB_sum :
      (∑ x' ∈ B, (PMF.pi (fun _ : Fin n ↦ q.map Prod.snd) x').toReal) =
      ∑ x' : Fin n → 𝒳,
        if x' i ≠ xBar ∧ (fun j : I i ↦ enc x' j.1) = cLoc then
          (PMF.pi (fun _ : Fin n ↦ marginalX p) x').toReal
        else 0 := by rw [map_snd_markovCouplingPMF p, Finset.sum_filter]
  have hrhc_AB := hrhc n A B
  have hrhc_rhs :
      (∑ xx' : Fin n → 𝒳 × 𝒳,
        @ite ℝ ((fun t ↦ (xx' t).1) ∈ A ∧ (fun t ↦ (xx' t).2) ∈ B)
          (Classical.propDecidable _)
          (PMF.pi (fun _ : Fin n ↦ q) xx').toReal 0) =
      ∑ xx' : Fin n → 𝒳 × 𝒳,
        if (xx' i).1 = xBar ∧ (xx' i).2 ≠ xBar ∧
            (fun j : I i ↦ enc (fun t ↦ (xx' t).1) j.1) = cLoc ∧
            (fun j : I i ↦ enc (fun t ↦ (xx' t).2) j.1) = cLoc then
          (PMF.pi (fun _ : Fin n ↦ markovCouplingPMF p) xx').toReal
        else 0 := by
    refine Finset.sum_congr rfl fun xx' _ ↦ ?_
    have hiff : ((fun t ↦ (xx' t).1) ∈ A ∧ (fun t ↦ (xx' t).2) ∈ B) ↔
        ((xx' i).1 = xBar ∧ (xx' i).2 ≠ xBar ∧
          (fun j : I i ↦ enc (fun t ↦ (xx' t).1) j.1) = cLoc ∧
          (fun j : I i ↦ enc (fun t ↦ (xx' t).2) j.1) = cLoc) := by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    by_cases h : (fun t ↦ (xx' t).1) ∈ A ∧ (fun t ↦ (xx' t).2) ∈ B
    · simp [h, hiff.mp h, q]
    · simp [h, show ¬ ((xx' i).1 = xBar ∧ (xx' i).2 ≠ xBar ∧
        (fun j : I i ↦ enc (fun t ↦ (xx' t).1) j.1) = cLoc ∧
        (fun j : I i ↦ enc (fun t ↦ (xx' t).2) j.1) = cLoc) from fun hc ↦ h (hiff.mpr hc)]
  have hlo1 : 0 < δ * (2 : ℝ) ^ (-(r_wc : ℝ)) / (Fintype.card 𝒳 : ℝ) :=
    div_pos (mul_pos hδ_pos (Real.rpow_pos_of_pos (by norm_num) _)) hcard_pos
  have hlo2 : 0 < δ * (2 : ℝ) ^ (-(r_wc : ℝ)) :=
    mul_pos hδ_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hpow_le :
      δ₀ * (2 : ℝ) ^ (-c * (r_wc : ℝ)) ≤
        (∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ q.map Prod.fst) x).toReal) ^ α₀ *
          (∑ x' ∈ B, (PMF.pi (fun _ : Fin n ↦ q.map Prod.snd) x').toReal) ^ β₀ := by
    rw [hA_sum, hB_sum]
    have hmul := mul_le_mul (Real.rpow_le_rpow hlo1.le heq_bound hα₀_pos.le)
      (Real.rpow_le_rpow hlo2.le hne_bound hβ₀_pos.le) (Real.rpow_nonneg hlo2.le _)
      (Real.rpow_nonneg (hlo1.le.trans heq_bound) _)
    have hlhs_rew :
        (δ * (2 : ℝ) ^ (-(r_wc : ℝ)) / (Fintype.card 𝒳 : ℝ)) ^ α₀ *
          (δ * (2 : ℝ) ^ (-(r_wc : ℝ))) ^ β₀ =
        δ₀ * (2 : ℝ) ^ (-c * (r_wc : ℝ)) := by
      rw [show δ * (2 : ℝ) ^ (-(r_wc : ℝ)) / (Fintype.card 𝒳 : ℝ) =
            (δ / (Fintype.card 𝒳 : ℝ)) * (2 : ℝ) ^ (-(r_wc : ℝ)) by ring,
        Real.mul_rpow (div_pos hδ_pos hcard_pos).le (Real.rpow_nonneg (by norm_num) _),
        Real.mul_rpow hδ_pos.le (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      have hexp :
          ((2 : ℝ) ^ (-(r_wc : ℝ) * α₀)) * ((2 : ℝ) ^ (-(r_wc : ℝ) * β₀)) =
          (2 : ℝ) ^ (-c * (r_wc : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [c]; ring
      dsimp only [δ₀]
      calc
        (δ / (Fintype.card 𝒳 : ℝ)) ^ α₀ * (2 : ℝ) ^ (-(r_wc : ℝ) * α₀) *
            (δ ^ β₀ * (2 : ℝ) ^ (-(r_wc : ℝ) * β₀))
          = ((δ / (Fintype.card 𝒳 : ℝ)) ^ α₀ * δ ^ β₀) *
              ((2 : ℝ) ^ (-(r_wc : ℝ) * α₀) * (2 : ℝ) ^ (-(r_wc : ℝ) * β₀)) := by ring
        _ = ((δ / (Fintype.card 𝒳 : ℝ)) ^ α₀ * δ ^ β₀) * (2 : ℝ) ^ (-c * (r_wc : ℝ)) := by
            rw [hexp]
    rwa [hlhs_rew] at hmul
  have hpmap := lemma_pmap_pxx' p enc i (I i) (xHat i) cLoc xBar
  have hdrop_c :
      (∑ xy : Fin n → 𝒳 × 𝒴,
        if xHat i (fun j : I i ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 ∧
            (fun j : I i ↦ enc (fun t ↦ (xy t).1) j.1) = cLoc then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
        else 0) ≤
      ∑ xy : Fin n → 𝒳 × 𝒴,
        if xHat i (fun j : I i ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
        else 0 :=
    Finset.sum_le_sum fun _ _ ↦ ite_le_ite_of_imp ENNReal.toReal_nonneg And.left
  exact hpow_le.trans ((hrhc_rhs ▸ hrhc_AB).trans (hpmap.trans hdrop_c))

/-- **Theorem 2 for distributed local codes** (, Section III,
lines 178–183): for any $\mathcal{X}$-confusable source $p_{XY}$ and rate $R_1 < H(X)$, there exist
$\delta_0 > 0$ and $c > 0$ such that every distributed local code
`C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂` with $n \ge 1$ and $k_1 \le n R_1$ satisfies
$P_e^{(\mathrm{loc})}(C) \ge \delta_0 2^{-c r^{\mathrm{wc}}(C)}$. -/
theorem thm_converse_general_distributed {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (hconf : IsXConfusable p) {R₁ : ℝ} (hR₁ : R₁ < entropyX p) :
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (n k₁ k₂ : ℕ), 1 ≤ n → (k₁ : ℝ) ≤ (n : ℝ) * R₁ →
        ∀ C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂,
          δ₀ * (2 : ℝ) ^ (-c * (C.wcLocality : ℝ)) ≤ C.locErrorProb p := by
  classical
  obtain ⟨δ₀, hδ₀_pos, c, hc_pos, hthm⟩ := thm_converse_general p hconf hR₁
  refine ⟨δ₀, hδ₀_pos, c, hc_pos, fun n k₁ k₂ hn hk₁ C ↦ ?_⟩
  have hI₁ : ∀ i : Fin n, (C.I₁ i).card ≤ C.wcLocality := fun i ↦
    (Nat.le_add_right _ _).trans (C.probeDegree_le_wcLocality i)
  let xHat : ∀ i : Fin n, (C.I₁ i → Bool) → (Fin n → 𝒴) → 𝒳 := fun i w₁ y ↦
    (C.decLoc i w₁ (fun j ↦ C.enc₂ y j.1)).1
  obtain ⟨i, hi⟩ := hthm n k₁ C.wcLocality hn hk₁ C.enc₁ C.I₁ hI₁ xHat
  have hcoord :
      (∑ xy : Fin n → 𝒳 × 𝒴,
        if xHat i (fun j ↦ C.enc₁ (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
        else 0) ≤ C.coordErrorProb p i := by
    rw [LocalDistributedCode.coordErrorProb_def]
    simp_rw [LocalDistributedCode.estimate_def]
    dsimp only [xHat]
    exact Finset.sum_le_sum fun _ _ ↦
      ite_le_ite_of_imp ENNReal.toReal_nonneg fun h1 heq ↦ h1 (congrArg Prod.fst heq)
  exact hi.trans (hcoord.trans (C.coordErrorProb_le_locErrorProb p i))

/-- **Impossibility of strong locality for $\mathcal{X}$-confusable sources** (Section I, line 69;
Section III, lines 178–183): whenever $p_{XY}$ is $\mathcal{X}$-confusable and $R_1 < H(X)$,
strong locality is unachievable for every $R_2 \in \mathbb{R}$. -/
theorem not_isAchievableWithStrongLocality_of_isXConfusable {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (hconf : IsXConfusable p) {R₁ R₂ : ℝ} (hR₁ : R₁ < entropyX p) :
    ¬ IsAchievableWithStrongLocality p R₁ R₂ := by
  intro hach
  let ε : ℝ := (entropyX p - R₁) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hR₁' : R₁ + ε < entropyX p := by dsimp [ε]; linarith
  obtain ⟨r, k₁, k₂, C, hfreq, htend⟩ := hach ε hε
  obtain ⟨δ₀, hδ₀, c, hc, hconv⟩ := thm_converse_general_distributed p hconf hR₁'
  let η : ℝ := δ₀ * (2 : ℝ) ^ (-c * (r : ℝ))
  have hη : 0 < η := mul_pos hδ₀ (Real.rpow_pos_of_pos (by norm_num) _)
  have hev_lt := htend.eventually (gt_mem_nhds hη)
  rw [Filter.eventually_atTop] at hfreq hev_lt
  obtain ⟨N₁, hN₁⟩ := hfreq
  obtain ⟨N₂, hN₂⟩ := hev_lt
  let n : ℕ := max 1 (max N₁ N₂)
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨⟨hk₁, _⟩, hwc⟩ := hN₁ n hn₁
  have hlt := hN₂ n hn₂
  have hlb := hconv n (k₁ n) (k₂ n) hn1 hk₁ (C n)
  have hmono : η ≤ δ₀ * (2 : ℝ) ^ (-c * ((C n).wcLocality : ℝ)) := by
    have hwc_r : ((C n).wcLocality : ℝ) ≤ (r : ℝ) := by exact_mod_cast hwc
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
      hδ₀.le
  linarith

/-- Adaptive binary decision tree making at most `depth` sequential bit queries to a codeword
`c : Fin k → Bool` and outputting a value in `β` (Section II.B.1, line 141). -/
inductive AdaptiveBitQuery (k : ℕ) (β : Type*) : Type _
  | leaf : β → AdaptiveBitQuery k β
  | branch : Fin k → AdaptiveBitQuery k β → AdaptiveBitQuery k β → AdaptiveBitQuery k β

/-- Maximum number of adaptive bit queries along any root-to-leaf path of an `AdaptiveBitQuery`
tree (Section II.B.1, line 141). -/
def AdaptiveBitQuery.depth {k : ℕ} {β : Type*} : AdaptiveBitQuery k β → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

@[simp]
theorem AdaptiveBitQuery.depth_leaf {k : ℕ} {β : Type*} (b : β) :
    (AdaptiveBitQuery.leaf b : AdaptiveBitQuery k β).depth = 0 := rfl

@[simp]
theorem AdaptiveBitQuery.depth_branch {k : ℕ} {β : Type*} (idx : Fin k)
    (l r : AdaptiveBitQuery k β) :
    (AdaptiveBitQuery.branch idx l r).depth = 1 + max l.depth r.depth := rfl

/-- Evaluate an adaptive query tree on a compressed binary codeword `c : Fin k → Bool`. -/
def AdaptiveBitQuery.eval {k : ℕ} {β : Type*} :
    AdaptiveBitQuery k β → (Fin k → Bool) → β
  | .leaf b, _ => b
  | .branch idx l r, c => if c idx then r.eval c else l.eval c

@[simp]
theorem AdaptiveBitQuery.eval_leaf {k : ℕ} {β : Type*} (b : β) (c : Fin k → Bool) :
    (AdaptiveBitQuery.leaf b).eval c = b := rfl

@[simp]
theorem AdaptiveBitQuery.eval_branch {k : ℕ} {β : Type*} (idx : Fin k)
    (l r : AdaptiveBitQuery k β) (c : Fin k → Bool) :
    (AdaptiveBitQuery.branch idx l r).eval c =
      if c idx then r.eval c else l.eval c := rfl

/-- Non-adaptive cover of all bit coordinates probed along any branch of `t`. -/
def AdaptiveBitQuery.probedIndices {k : ℕ} {β : Type*} :
    AdaptiveBitQuery k β → Finset (Fin k)
  | .leaf _ => ∅
  | .branch idx l r => insert idx (l.probedIndices ∪ r.probedIndices)

theorem AdaptiveBitQuery.probedIndices_card_le {k : ℕ} {β : Type*}
    (t : AdaptiveBitQuery k β) :
    t.probedIndices.card ≤ 2 ^ t.depth - 1 := by
  induction t with
  | leaf _ => simp [AdaptiveBitQuery.probedIndices]
  | branch idx l r ihl ihr =>
    have h1 : (l.probedIndices ∪ r.probedIndices).card ≤
        l.probedIndices.card + r.probedIndices.card := Finset.card_union_le _ _
    have h2 : l.probedIndices.card ≤ 2 ^ max l.depth r.depth - 1 :=
      ihl.trans (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) (le_max_left _ _)) 1)
    have h3 : r.probedIndices.card ≤ 2 ^ max l.depth r.depth - 1 :=
      ihr.trans (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _)) 1)
    have hpow_pos : 1 ≤ 2 ^ max l.depth r.depth := Nat.one_le_pow _ 2 (by decide)
    have hcard_ins :
        (insert idx (l.probedIndices ∪ r.probedIndices)).card ≤
          1 + (l.probedIndices ∪ r.probedIndices).card := by
      have := Finset.card_insert_le idx (l.probedIndices ∪ r.probedIndices)
      omega
    simp only [AdaptiveBitQuery.probedIndices, AdaptiveBitQuery.depth]
    rw [pow_add, pow_one]
    omega

theorem AdaptiveBitQuery.eval_factors {k : ℕ} {β : Type*} (t : AdaptiveBitQuery k β) :
    ∃ f : (t.probedIndices → Bool) → β, ∀ c : Fin k → Bool,
      t.eval c = f (fun j ↦ c j.1) := by
  induction t with
  | leaf b => exact ⟨fun _ ↦ b, fun _ ↦ rfl⟩
  | branch idx l r ihl ihr =>
    obtain ⟨fl, hfl⟩ := ihl
    obtain ⟨fr, hfr⟩ := ihr
    let S : Finset (Fin k) := (AdaptiveBitQuery.branch idx l r).probedIndices
    have hidx : idx ∈ S := Finset.mem_insert_self _ _
    have hlS : ∀ j : l.probedIndices, j.1 ∈ S := fun j ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ j.2)
    have hrS : ∀ j : r.probedIndices, j.1 ∈ S := fun j ↦
      Finset.mem_insert_of_mem (Finset.mem_union_right _ j.2)
    refine ⟨fun w ↦ if w ⟨idx, hidx⟩ then fr (fun j ↦ w ⟨j.1, hrS j⟩)
      else fl (fun j ↦ w ⟨j.1, hlS j⟩), fun c ↦ ?_⟩
    simp only [AdaptiveBitQuery.eval_branch, hfl c, hfr c]

/-- **Adaptive local decoding lower bound** (Section II.B.1, line 141; Section III, Theorem 2):
since any `r_wc`-query adaptive binary decision tree accesses a non-adaptive union of at most
`2 ^ r_wc` codeword coordinates, Theorem 2 (`thm_converse_general`) implies a
$\delta_0 2^{-c \cdot 2^{r_{\mathrm{wc}}}}$ worst-case local error lower bound for adaptive local
estimators whenever $p_{XY}$ is $\mathcal{X}$-confusable and $R_1 < H(X)$. -/
theorem thm_converse_general_adaptive {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳]
    (p : PMF (𝒳 × 𝒴)) (hconf : IsXConfusable p) {R₁ : ℝ} (hR₁ : R₁ < entropyX p) :
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (n k₁ r_wc : ℕ), 1 ≤ n → (k₁ : ℝ) ≤ (n : ℝ) * R₁ →
        ∀ (enc : (Fin n → 𝒳) → (Fin k₁ → Bool))
          (t : Fin n → AdaptiveBitQuery k₁ ((Fin n → 𝒴) → 𝒳)),
          (∀ i : Fin n, (t i).depth ≤ r_wc) →
          ∃ i : Fin n,
            δ₀ * (2 : ℝ) ^ (-c * ((2 ^ r_wc : ℕ) : ℝ)) ≤
              ∑ xy : Fin n → 𝒳 × 𝒴,
                if (t i).eval (enc (fun s ↦ (xy s).1)) (fun s ↦ (xy s).2) ≠ (xy i).1 then
                  (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
                else 0 := by
  classical
  obtain ⟨δ₀, hδ₀, c, hc, hthm⟩ := thm_converse_general p hconf hR₁
  refine ⟨δ₀, hδ₀, c, hc, fun n k₁ r_wc hn hk₁ enc t ht ↦ ?_⟩
  let I : Fin n → Finset (Fin k₁) := fun i ↦ (t i).probedIndices
  have hI : ∀ i : Fin n, (I i).card ≤ 2 ^ r_wc := fun i ↦
    (t i).probedIndices_card_le.trans
      ((Nat.sub_le _ 1).trans (Nat.pow_le_pow_right (by decide) (ht i)))
  choose f hf using fun i : Fin n ↦ (t i).eval_factors
  let xHat : ∀ i : Fin n, (I i → Bool) → (Fin n → 𝒴) → 𝒳 := fun i w y ↦ f i w y
  obtain ⟨i, hi⟩ := hthm n k₁ (2 ^ r_wc) hn hk₁ enc I hI xHat
  refine ⟨i, hi.trans_eq (Finset.sum_congr rfl fun xy _ ↦ ?_)⟩
  have heq : xHat i (fun j ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) =
      (t i).eval (enc (fun s ↦ (xy s).1)) (fun s ↦ (xy s).2) :=
    congrFun (hf i _).symm _
  by_cases h : (t i).eval (enc (fun s ↦ (xy s).1)) (fun s ↦ (xy s).2) ≠ (xy i).1
  · have h' : xHat i (fun j ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 :=
      heq ▸ h
    simp [h, h']
  · have h' : ¬ xHat i (fun j ↦ enc (fun t ↦ (xy t).1) j.1) (fun t ↦ (xy t).2) ≠ (xy i).1 :=
      heq ▸ h
    simp [h, h']

end CoupledErrorBoundAndConverse

/-! ### Section III: Theorem 3 (Necessity of $\mathcal{X}$-confusability) -/

section NecessityOfConfusability

private lemma tendsto_rpow_neg_mul_natCast {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦ (2 : ℝ) ^ (-c * (n : ℝ))) = fun n : ℕ ↦ ((2 : ℝ) ^ (-c)) ^ n := by
    ext n; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hrew]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hc)).trans_eq (Real.rpow_zero 2))

private lemma exists_local_source_code_seq {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : PMF α) (R : ℝ) (hR : pmfEntropyBase 2 p < R) :
    ∃ (r : ℕ) (c : ℝ) (N₀ : ℕ) (k : ℕ → ℕ)
      (enc : ∀ n, (Fin n → α) → (Fin (k n) → Bool))
      (I : ∀ n, Fin n → Finset (Fin (k n)))
      (dec : ∀ n (i : Fin n), (I n i → Bool) → α),
      0 < c ∧
      ∀ n ≥ N₀,
        (k n : ℝ) ≤ (n : ℝ) * R ∧
        (∀ i : Fin n, (I n i).card ≤ r) ∧
        (∀ i : Fin n,
          (∑ x : Fin n → α,
            if dec n i (fun j ↦ enc n x j.1) ≠ x i then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal
            else 0) ≤ (2 : ℝ) ^ (-c * (n : ℝ))) := by
  obtain ⟨r, c, hc_pos, N₀, hcode⟩ :=
    PaperLib.InformationTheory.exists_strongly_local_source_code p hR
  have hcode_all : ∀ n : ℕ,
      ∃ (k : ℕ) (enc : (Fin n → α) → (Fin k → Bool))
        (I : Fin n → Finset (Fin k)) (dec : ∀ i : Fin n, (I i → Bool) → α),
        N₀ ≤ n →
          (k : ℝ) ≤ (n : ℝ) * R ∧
          (∀ i : Fin n, (I i).card ≤ r) ∧
          (∀ i : Fin n,
            (∑ x : Fin n → α,
              if dec i (fun j ↦ enc x j.1) ≠ x i then
                (PMF.pi (fun _ : Fin n ↦ p) x).toReal
              else 0) ≤ (2 : ℝ) ^ (-c * (n : ℝ))) := fun n ↦ by
    by_cases hn : N₀ ≤ n
    · obtain ⟨k, enc, I, dec, _, hk, hI, herr, _⟩ := hcode n hn
      exact ⟨k, enc, I, dec, fun _ ↦ ⟨hk, hI, herr⟩⟩
    · exact ⟨0, fun _ ↦ Fin.elim0, fun _ ↦ ∅, fun _ _ ↦ Classical.arbitrary α,
        fun h ↦ absurd h hn⟩
  choose k enc I dec hspec using hcode_all
  exact ⟨r, c, N₀, k, enc, I, dec, hc_pos, hspec⟩

/-- **Theorem 3** (, Section III, lines 188–203): suppose
source $p_{XY}$ has positive $X$-marginal ($p_X(x) > 0$ for all $x \in \mathcal{X}$) and is not
$\mathcal{X}$-confusable. Then there exists a rate $R_1 < H(X)$ such that $(R_1, H(Y))$ is
achievable with strong locality (`IsAchievableWithStrongLocality p R₁ (entropyY p)`). -/
theorem thm_yconfusable_necessary {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (hpX : ∀ x : 𝒳, 0 < marginalX p x) (hnot : ¬ IsXConfusable p) :
    ∃ R₁ : ℝ, R₁ < entropyX p ∧ IsAchievableWithStrongLocality p R₁ (entropyY p) := by
  classical
  obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
  have : Nonempty 𝒳 := ⟨x₀⟩
  have : Nonempty 𝒴 := ⟨y₀⟩
  rw [isXConfusable_iff] at hnot
  push Not at hnot
  obtain ⟨x₁, x₂, hdisj⟩ := hnot
  have hdisj' : ∀ y : 𝒴, p (x₁, y) = 0 ∨ p (x₂, y) = 0 := fun y ↦ by
    by_cases h1 : 0 < p (x₁, y)
    · exact Or.inr (nonpos_iff_eq_zero.mp (hdisj y h1))
    · exact Or.inl (nonpos_iff_eq_zero.mp (not_lt.mp h1))
  have hne : x₁ ≠ x₂ := by
    rintro rfl
    have h0 : marginalX p x₁ = 0 := by
      rw [marginalX_apply]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rcases hdisj' y with hy | hy <;> exact hy
    exact (hpX x₁).ne' h0
  let φ : 𝒳 → 𝒳 := fun x ↦ if x = x₁ then x₂ else x
  let p_U : PMF 𝒳 := (marginalX p).map φ
  let R₁ : ℝ := pmfEntropyBase 2 p_U
  have hR₁_lt : R₁ < entropyX p :=
    pmfEntropyBase_two_map_merge_lt (marginalX p) hne (hpX x₁) (hpX x₂)
  let ψ : 𝒳 → 𝒴 → 𝒳 := fun u y ↦
    if u = x₂ then (if 0 < p (x₁, y) then x₁ else x₂) else u
  have hψ_recover : ∀ (x : 𝒳) (y : 𝒴), p (x, y) ≠ 0 → ψ (φ x) y = x := fun x y hpxy ↦ by
    dsimp only [ψ, φ]
    by_cases hx1 : x = x₁
    · subst hx1; simp [pos_iff_ne_zero.mpr hpxy]
    · simp only [hx1, ↓reduceIte]
      by_cases hx2 : x = x₂
      · subst hx2
        rcases hdisj' y with h10 | h20
        · simp [h10]
        · exact absurd h20 hpxy
      · simp [hx2]
  refine ⟨R₁, hR₁_lt, fun ε hε ↦ ?_⟩
  obtain ⟨r₁, c₁, N₁, k₁, encU, IU, decU, hc₁_pos, hspec₁⟩ :=
    exists_local_source_code_seq p_U (R₁ + ε) (by dsimp only [R₁]; linarith)
  obtain ⟨r₂, c₂, N₂, k₂, encY, IY, decY, hc₂_pos, hspec₂⟩ :=
    exists_local_source_code_seq (marginalY p) (entropyY p + ε)
      (by rw [← entropyY_def]; linarith)
  let C : ∀ n : ℕ, LocalDistributedCode 𝒳 𝒴 n (k₁ n) (k₂ n) := fun n ↦
    { enc₁ := fun x ↦ encU n (fun t ↦ φ (x t))
      enc₂ := encY n
      I₁ := IU n
      I₂ := IY n
      decLoc := fun i w₁ w₂ ↦
        let uHat := decU n i w₁
        let yHat := decY n i w₂
        (ψ uHat yHat, yHat) }
  let N₀ : ℕ := max N₁ N₂
  have hbounds : ∀ n : ℕ, N₀ ≤ n →
      (((k₁ n : ℝ) ≤ (n : ℝ) * (R₁ + ε) ∧ (k₂ n : ℝ) ≤ (n : ℝ) * (entropyY p + ε)) ∧
        (C n).wcLocality ≤ r₁ + r₂) ∧
      (C n).locErrorProb p ≤ (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)) := by
    intro n hn
    obtain ⟨hk₁, hIU, herr₁⟩ := hspec₁ n ((le_max_left N₁ N₂).trans hn)
    obtain ⟨hk₂, hIY, herr₂⟩ := hspec₂ n ((le_max_right N₁ N₂).trans hn)
    have hwc : (C n).wcLocality ≤ r₁ + r₂ :=
      Finset.sup_le fun i _ ↦ Nat.add_le_add (hIU i) (hIY i)
    have hcoord : ∀ i : Fin n,
        (C n).coordErrorProb p i ≤
          (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)) := fun i ↦ by
      have hunion :
          (C n).coordErrorProb p i ≤
            (∑ xy : Fin n → 𝒳 × 𝒴,
              if decU n i (fun j ↦ encU n (fun t ↦ φ (xy t).1) j.1) ≠ φ (xy i).1 then
                (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
              else 0) +
            (∑ xy : Fin n → 𝒳 × 𝒴,
              if decY n i (fun j ↦ encY n (fun t ↦ (xy t).2) j.1) ≠ (xy i).2 then
                (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
              else 0) := by
        rw [LocalDistributedCode.coordErrorProb_def, ← Finset.sum_add_distrib]
        simp_rw [LocalDistributedCode.estimate_def]
        dsimp only [C]
        refine Finset.sum_le_sum fun xy _ ↦ ?_
        rcases eq_or_ne (PMF.pi (fun _ : Fin n ↦ p) xy) 0 with h0 | hne0
        · simp [h0]
        · have hpi_i : p (xy i) ≠ 0 := fun hpi0 ↦
            hne0 (by rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hpi0)
          refine ite_le_ite_add_ite ENNReal.toReal_nonneg fun hQ hR hP ↦ hP ?_
          rw [not_not.mp hQ, not_not.mp hR, hψ_recover (xy i).1 (xy i).2 hpi_i, Prod.mk.eta]
      have hpushU :
          (∑ xy : Fin n → 𝒳 × 𝒴,
            if decU n i (fun j ↦ encU n (fun t ↦ φ (xy t).1) j.1) ≠ φ (xy i).1 then
              (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
            else 0) =
          ∑ u : Fin n → 𝒳,
            if decU n i (fun j ↦ encU n u j.1) ≠ u i then
              (PMF.pi (fun _ : Fin n ↦ p_U) u).toReal
            else 0 := by
        have h1 := sum_pi_toReal_ite_comp p (fun z : 𝒳 × 𝒴 ↦ φ z.1)
          (fun u : Fin n → 𝒳 ↦ decU n i (fun j ↦ encU n u j.1) ≠ u i)
        have hmap_eq : p.map (fun z : 𝒳 × 𝒴 ↦ φ z.1) = p_U :=
          (PMF.map_comp Prod.fst p φ).symm
        rwa [hmap_eq] at h1
      have hpushY :
          (∑ xy : Fin n → 𝒳 × 𝒴,
            if decY n i (fun j ↦ encY n (fun t ↦ (xy t).2) j.1) ≠ (xy i).2 then
              (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
            else 0) =
          ∑ y : Fin n → 𝒴,
            if decY n i (fun j ↦ encY n y j.1) ≠ y i then
              (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal
            else 0 :=
        sum_pi_toReal_ite_comp p Prod.snd
          (fun y : Fin n → 𝒴 ↦ decY n i (fun j ↦ encY n y j.1) ≠ y i)
      exact hunion.trans (by rw [hpushU, hpushY]; exact add_le_add (herr₁ i) (herr₂ i))
    have hloc_err :
        (C n).locErrorProb p ≤
          (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)) := by
      rw [LocalDistributedCode.locErrorProb_def]
      split_ifs with hne_fin
      · exact Finset.sup'_le hne_fin _ fun i _ ↦ hcoord i
      · positivity
    exact ⟨⟨⟨hk₁, hk₂⟩, hwc⟩, hloc_err⟩
  have hloc_nonneg : ∀ n : ℕ, 0 ≤ (C n).locErrorProb p := fun n ↦ by
    rw [LocalDistributedCode.locErrorProb_def]
    split_ifs with hne_fin
    · obtain ⟨i₀, hi₀⟩ := hne_fin
      refine (le_trans ?_ (Finset.le_sup' (f := (C n).coordErrorProb p) hi₀))
      rw [LocalDistributedCode.coordErrorProb_def]
      exact Finset.sum_nonneg fun _ _ ↦ ite_nonneg_of_nonneg ENNReal.toReal_nonneg
    · exact le_rfl
  have htendsto :
      Tendsto (fun n : ℕ ↦ (C n).locErrorProb p) atTop (𝓝 0) := by
    have hsum_zero :
        Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)))
          atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_mul_natCast hc₁_pos).add
        (tendsto_rpow_neg_mul_natCast hc₂_pos)
    exact squeeze_zero' (Eventually.of_forall hloc_nonneg)
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hbounds n hn).2⟩) hsum_zero
  exact ⟨r₁ + r₂, k₁, k₂, C, eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hbounds n hn).1⟩, htendsto⟩

/-- **Strong locality above both marginal entropies** (Section I, line 67; Section II.C, line 155):
for any rate pair $(R_1, R_2)$ satisfying $R_1 > H(X)$ and $R_2 > H(Y)$, strong locality is
achievable (`IsAchievableWithStrongLocality p R₁ R₂`) by separately encoding $X^n$ and $Y^n$
with single-source strongly local source codes. -/
theorem strong_locality_of_gt_marginals {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ} (hR₁ : entropyX p < R₁) (hR₂ : entropyY p < R₂) :
    IsAchievableWithStrongLocality p R₁ R₂ := by
  classical
  obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
  have : Nonempty 𝒳 := ⟨x₀⟩
  have : Nonempty 𝒴 := ⟨y₀⟩
  intro ε hε
  obtain ⟨r₁, c₁, N₁, k₁, encX, IX, decX, hc₁_pos, hspec₁⟩ :=
    exists_local_source_code_seq (marginalX p) (R₁ + ε) (by rw [← entropyX_def]; linarith)
  obtain ⟨r₂, c₂, N₂, k₂, encY, IY, decY, hc₂_pos, hspec₂⟩ :=
    exists_local_source_code_seq (marginalY p) (R₂ + ε) (by rw [← entropyY_def]; linarith)
  let C : ∀ n : ℕ, LocalDistributedCode 𝒳 𝒴 n (k₁ n) (k₂ n) := fun n ↦
    { enc₁ := encX n
      enc₂ := encY n
      I₁ := IX n
      I₂ := IY n
      decLoc := fun i w₁ w₂ ↦ (decX n i w₁, decY n i w₂) }
  let N₀ : ℕ := max N₁ N₂
  have hbounds : ∀ n : ℕ, N₀ ≤ n →
      (((k₁ n : ℝ) ≤ (n : ℝ) * (R₁ + ε) ∧ (k₂ n : ℝ) ≤ (n : ℝ) * (R₂ + ε)) ∧
        (C n).wcLocality ≤ r₁ + r₂) ∧
      (C n).locErrorProb p ≤ (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)) := by
    intro n hn
    obtain ⟨hk₁, hIX, herr₁⟩ := hspec₁ n ((le_max_left N₁ N₂).trans hn)
    obtain ⟨hk₂, hIY, herr₂⟩ := hspec₂ n ((le_max_right N₁ N₂).trans hn)
    have hwc : (C n).wcLocality ≤ r₁ + r₂ :=
      Finset.sup_le fun i _ ↦ Nat.add_le_add (hIX i) (hIY i)
    have hcoord : ∀ i : Fin n,
        (C n).coordErrorProb p i ≤
          (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)) := fun i ↦ by
      have hunion :
          (C n).coordErrorProb p i ≤
            (∑ xy : Fin n → 𝒳 × 𝒴,
              if decX n i (fun j ↦ encX n (fun t ↦ (xy t).1) j.1) ≠ (xy i).1 then
                (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
              else 0) +
            (∑ xy : Fin n → 𝒳 × 𝒴,
              if decY n i (fun j ↦ encY n (fun t ↦ (xy t).2) j.1) ≠ (xy i).2 then
                (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
              else 0) := by
        rw [LocalDistributedCode.coordErrorProb_def, ← Finset.sum_add_distrib]
        simp_rw [LocalDistributedCode.estimate_def]
        dsimp only [C]
        refine Finset.sum_le_sum fun xy _ ↦
          ite_le_ite_add_ite ENNReal.toReal_nonneg fun hQ hR hP ↦ hP ?_
        rw [not_not.mp hQ, not_not.mp hR, Prod.mk.eta]
      have hpushX :
          (∑ xy : Fin n → 𝒳 × 𝒴,
            if decX n i (fun j ↦ encX n (fun t ↦ (xy t).1) j.1) ≠ (xy i).1 then
              (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
            else 0) =
          ∑ x : Fin n → 𝒳,
            if decX n i (fun j ↦ encX n x j.1) ≠ x i then
              (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal
            else 0 :=
        sum_pi_toReal_ite_comp p Prod.fst
          (fun x : Fin n → 𝒳 ↦ decX n i (fun j ↦ encX n x j.1) ≠ x i)
      have hpushY :
          (∑ xy : Fin n → 𝒳 × 𝒴,
            if decY n i (fun j ↦ encY n (fun t ↦ (xy t).2) j.1) ≠ (xy i).2 then
              (PMF.pi (fun _ : Fin n ↦ p) xy).toReal
            else 0) =
          ∑ y : Fin n → 𝒴,
            if decY n i (fun j ↦ encY n y j.1) ≠ y i then
              (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal
            else 0 :=
        sum_pi_toReal_ite_comp p Prod.snd
          (fun y : Fin n → 𝒴 ↦ decY n i (fun j ↦ encY n y j.1) ≠ y i)
      exact hunion.trans (by rw [hpushX, hpushY]; exact add_le_add (herr₁ i) (herr₂ i))
    have hloc_err :
        (C n).locErrorProb p ≤
          (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)) := by
      rw [LocalDistributedCode.locErrorProb_def]
      split_ifs with hne_fin
      · exact Finset.sup'_le hne_fin _ fun i _ ↦ hcoord i
      · positivity
    exact ⟨⟨⟨hk₁, hk₂⟩, hwc⟩, hloc_err⟩
  have hloc_nonneg : ∀ n : ℕ, 0 ≤ (C n).locErrorProb p := fun n ↦ by
    rw [LocalDistributedCode.locErrorProb_def]
    split_ifs with hne_fin
    · obtain ⟨i₀, hi₀⟩ := hne_fin
      exact (Finset.sum_nonneg fun _ _ ↦ ite_nonneg_of_nonneg ENNReal.toReal_nonneg).trans
        (Finset.le_sup' (f := (C n).coordErrorProb p) hi₀)
    · exact le_rfl
  have htendsto :
      Tendsto (fun n : ℕ ↦ (C n).locErrorProb p) atTop (𝓝 0) := by
    have hsum_zero :
        Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-c₁ * (n : ℝ)) + (2 : ℝ) ^ (-c₂ * (n : ℝ)))
          atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_mul_natCast hc₁_pos).add
        (tendsto_rpow_neg_mul_natCast hc₂_pos)
    exact squeeze_zero' (Eventually.of_forall hloc_nonneg)
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hbounds n hn).2⟩) hsum_zero
  exact ⟨r₁ + r₂, k₁, k₂, C, eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hbounds n hn).1⟩, htendsto⟩

end NecessityOfConfusability

end Papers.arxiv_2204_07518

end
