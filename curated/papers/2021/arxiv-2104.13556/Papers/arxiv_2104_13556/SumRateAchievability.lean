module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, "Topological Content
   Delivery with Feedback and Random Receiver Cache", arXiv:2104.13556 (v1),
   https://arxiv.org/abs/2104.13556, DOI: https://doi.org/10.1109/JSAIT.2021.3126209. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13556.Phase1Coding
public import Papers.arxiv_2104_13556.AchievabilityGeometry

import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Sum-Capacity Achievability for Theorem 2, Part 1

Formalizes the operational achievability proof of Theorem 2, Part 1 (`THM:Achievability-EIC`,
Sections III.B, V.A, and V.B.1) of Alireza Vahid, *Topological Content Delivery with Feedback and
Random Receiver Cache* (`arXiv:2104.13556v1`) on the canonical `capacityRegion` under
`fourTopologyPMF`, proved under standard Lean axioms:
- Motivating-example identities (`motivatingExample_sumCapacityThreshold`,
  `motivatingExample_phase1Time`, `motivatingExample_topologyA_balance`).
- Three-phase operational achievability of `maxSumRatePoint δ ε` for $0 \le \delta \le 1/2$ and
  `sumCapacityThreshold δ ≤ ε ≤ 1` (`maxSumRatePoint_mem_capacityRegion`, plus the $\delta = 0,
  \epsilon = 1/2$ corollary `maxSumRatePoint_mem_capacityRegion_zero_delta_half_eps`).
- Two-phase no-cache ($\epsilon = 1$) operational achievability for all $0 \le \delta < 1$
  (`noCache_sumCapacity_achievable`), covering both $\delta(1 + \delta) \le 1$ and
  $1 \le \delta(1 + \delta)$.
- Combined operational sum-capacity achievability (`sumCapacity_achievable_operational`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set Real

namespace Papers.arxiv_2104_13556

/-! ### Section 1: Motivating Example Algebraic Identities (Section V.A) -/

section MotivatingExampleAlgebra

/-- **Motivating Example (Section V.A)**: $\mathrm{sumCapacityThreshold}\,(1/5) = 2/3$. -/
theorem motivatingExample_sumCapacityThreshold : sumCapacityThreshold (1 / 5) = 2 / 3 := by
  rw [sumCapacityThreshold_eq_of_le_half (1 / 5) (by norm_num) (by norm_num)]; norm_num

/-- **Motivating Example (Section V.A, Eq. (36))**: Phase 1 duration is $\frac{25}{36} m$. -/
theorem motivatingExample_phase1Time (m : ℝ) :
    (1 / (1 - (1 / 5 : ℝ) ^ 2)) * ((2 / 3 : ℝ) * m) = (25 / 36 : ℝ) * m := by ring

/-- **Motivating Example (Section V.A, line 531)**: expected Topology-$A$ count $\frac{4}{9} m$
balances the $\frac{1}{3} m$ cached bits plus $\frac{1}{9} m$ Topology-$B$ bits. -/
theorem motivatingExample_topologyA_balance (m : ℝ) :
    (1 - (1 / 5 : ℝ)) ^ 2 * ((25 / 36 : ℝ) * m) = (4 / 9 : ℝ) * m ∧
    (1 / 5 : ℝ) * (1 - (1 / 5 : ℝ)) * ((25 / 36 : ℝ) * m) = (1 / 9 : ℝ) * m ∧
    (4 / 9 : ℝ) * m = (1 / 3 : ℝ) * m + (1 / 9 : ℝ) * m :=
  ⟨by ring, by ring, by ring⟩

end MotivatingExampleAlgebra

/-! ### Section 2: Shared Padding, Vector/List, and Asymptotic Helpers -/

section SharedHelpers

private abbrev srU (m : ℕ) : ℝ := (m : ℝ) ^ ((2 : ℝ) / 3)

private abbrev allFourTop {n : ℕ} (G : Fin n → ChannelState) : Prop :=
  ∀ t : Fin n, G t = topologyA ∨ G t = topologyB ∨ G t = topologyC ∨ G t = topologyD

private def padToCode {n N : ℕ} {m : Fin 2 → ℕ} (h : n ≤ N)
    (code : DelayedCSITBlockCode n m) : DelayedCSITBlockCode N m :=
  Nat.add_sub_of_le h ▸ padSlotsCode code (N - n)

private lemma decodingErrorProb_padToCode {n N : ℕ} {m : Fin 2 → ℕ} (h : n ≤ N)
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    (padToCode h code).decodingErrorProb P_G ε hε0 hε1 i =
      code.decodingErrorProb P_G ε hε0 hε1 i := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (c : DelayedCSITBlockCode a m),
      (hab ▸ c : DelayedCSITBlockCode b m).decodingErrorProb P_G ε hε0 hε1 i =
        c.decodingErrorProb P_G ε hε0 hε1 i := by rintro a _ rfl _; rfl
  rw [padToCode, hcast, decodingErrorProb_padSlotsCode_eq]

private lemma zmod2_vec_add_cancel_right {k : ℕ} (x y : Fin k → ZMod 2) : x + y + y = x :=
  funext fun j ↦ (by decide : ∀ a b : ZMod 2, a + b + b = a) (x j) (y j)

private lemma zmod2_vec_add_cancel_left {k : ℕ} (x y : Fin k → ZMod 2) : x + y + x = y :=
  funext fun j ↦ (by decide : ∀ a b : ZMod 2, a + b + a = b) (x j) (y j)

private lemma take_ofFn_takePad_zero {k : ℕ} {L : List (ZMod 2)} (hL : L.length ≤ k) :
    (List.ofFn (takePad (k := k) L 0)).take L.length = L := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hL]) fun j _ hj₂ ↦ ?_
  rw [List.getElem_take, List.getElem_ofFn, takePad_eq_getElem (by simpa using hj₂)]; simp

private lemma takePad_zipWith_add {k : ℕ} {L₁ L₂ : List (ZMod 2)} (hlen : L₁.length = L₂.length)
    (off : ℕ) : takePad (k := k) (List.zipWith (· + ·) L₁ L₂) off =
      takePad (k := k) L₁ off + takePad (k := k) L₂ off := by
  funext j; simp only [Pi.add_apply, takePad_apply]
  have hz : (List.zipWith (· + ·) L₁ L₂).length = L₁.length := by
    rw [List.length_zipWith, ← hlen, min_self]
  by_cases h : off + j.val < L₁.length
  · simp [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (hlen ▸ h),
      List.getElem?_eq_getElem (hz ▸ h)]
  · have hge := not_lt.1 h
    simp [List.getElem?_eq_none hge, List.getElem?_eq_none (hlen ▸ hge),
      List.getElem?_eq_none (hz ▸ hge)]

private lemma take_three_takePad {s r₁ r₂ : ℕ} {L : List (ZMod 2)} (hL : L.length ≤ s + r₁ + r₂) :
    (List.ofFn (takePad (k := s) L 0) ++ List.ofFn (takePad (k := r₁) L s) ++
        List.ofFn (takePad (k := r₂) L (s + r₁))).take L.length = L := by
  refine List.ext_getElem (by simp; omega) fun j _ hj₂ ↦ ?_
  rw [List.getElem_take]
  by_cases h1 : j < s
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_ofFn, takePad_eq_getElem (by simpa using hj₂)]; simp
  · by_cases h2 : j < s + r₁
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_ofFn, takePad_eq_getElem (by simp only [List.length_ofFn]; omega)]
      congr 1; simp only [List.length_ofFn]; omega
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn,
        takePad_eq_getElem (by simp only [List.length_append, List.length_ofFn]; omega)]
      congr 1; simp only [List.length_append, List.length_ofFn]; omega

private lemma srU_ge_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ srU m := by
  simpa using Real.one_le_rpow (Nat.one_le_cast.2 hm) (by norm_num : (0 : ℝ) ≤ 2 / 3)

private lemma srU_ge_four {m : ℕ} (hm : 8 ≤ m) : 4 ≤ srU m := by
  have h4 : (4 : ℝ) = (8 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h4]; exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm) (by norm_num)

private lemma tendsto_cheb_rpow (f : ℕ → ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ᶠ m : ℕ in atTop, (f m : ℝ) ≤ a * (m : ℝ) + b * srU m + 1) :
    Tendsto (fun m : ℕ ↦ (f m : ℝ) / (4 * (srU m) ^ 2)) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_linear_div_sq_rpow_two_thirds a b ha hb)
  filter_upwards [hf] with m hm; exact div_le_div_of_nonneg_right hm (by positivity)

private lemma tendsto_ceil_linear_rpow_div (A C : ℝ) (hA : 0 < A) (hC : 0 ≤ C) :
    Tendsto (fun m : ℕ ↦ (⌈A * (m : ℝ) + C * srU m⌉₊ : ℝ) / (m : ℝ)) atTop (nhds A) := by
  have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun m : ℕ ↦ A + (C + 1) * (m : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds A) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ A) atTop (nhds A)).add (hrpow.const_mul (C + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    rw [le_div_iff₀ (Nat.cast_pos.2 hm)]
    exact le_trans (by linarith [show 0 ≤ C * srU m by positivity]) (Nat.le_ceil _)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hu1 : 1 ≤ srU m := srU_ge_one hm
    have hsub : srU m = (m : ℝ) ^ (-(1 / 3 : ℝ)) * (m : ℝ) := by
      rw [show -(1 / 3 : ℝ) = (2 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub hm_pos, Real.rpow_one,
        div_mul_cancel₀ _ hm_pos.ne']
    rw [div_le_iff₀ hm_pos]
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ A * (m : ℝ) + C * srU m)).le
    calc (⌈A * (m : ℝ) + C * srU m⌉₊ : ℝ) ≤ A * (m : ℝ) + (C + 1) * srU m := by linarith
      _ = (A + (C + 1) * (m : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) := by rw [hsub]; ring

private lemma mem_capacityRegion_ceil_subseq (P_G : PMF ChannelState)
    (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (err : ℕ → ℝ) (herr : Tendsto err atTop (nhds 0))
    (hex : ∀ k : ℕ, ∃ code : DelayedCSITBlockCode
      ⌈A * ((k + 8 : ℕ) : ℝ) + C * srU (k + 8)⌉₊ (fun _ ↦ k + 8),
      ∀ i : Fin 2, code.decodingErrorProb P_G ε hε0 hε1 i ≤ err (k + 8)) :
    (1 / A, 1 / A) ∈ capacityRegion P_G ε hε0 hε1 := by
  choose codes hcodes using hex
  have hshift := tendsto_add_atTop_nat 8
  have hd := tendsto_ceil_linear_rpow_div A C hA hC
  have hinv := hd.inv₀ hA.ne'; rw [inv_eq_one_div] at hinv
  have hrate : Tendsto (fun m : ℕ ↦ (m : ℝ) / (⌈A * (m : ℝ) + C * srU m⌉₊ : ℝ))
      atTop (nhds (1 / A)) :=
    hinv.congr' (by filter_upwards [eventually_ge_atTop 1] with m _; simp [inv_div])
  have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
    refine h0.congr' ?_; filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'; push_cast; field_simp
  have hq := ((hd.comp (tendsto_add_atTop_nat 1)).mul hrat).div hd hA.ne'
  rw [mul_one, div_self hA.ne'] at hq
  have hratio : Tendsto (fun m : ℕ ↦ (⌈A * ((m + 1 : ℕ) : ℝ) + C * srU (m + 1)⌉₊ : ℝ) /
      (⌈A * (m : ℝ) + C * srU m⌉₊ : ℝ)) atTop (nhds 1) := by
    refine hq.congr' ?_; filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    simp only [Function.comp_apply, Pi.div_apply]
    rw [div_mul_div_cancel₀ hm1, div_div_div_cancel_right₀ hm0]
  have hat : Tendsto (fun m : ℕ ↦ ⌈A * (m : ℝ) + C * srU m⌉₊) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun K ↦ ⟨⌈(K : ℝ) / A⌉₊, fun m hm ↦ ?_⟩
    have h1 : (K : ℝ) / A ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hm)
    rw [div_le_iff₀ hA, mul_comm] at h1
    exact_mod_cast (by linarith [show 0 ≤ C * srU m by positivity] :
      (K : ℝ) ≤ A * (m : ℝ) + C * srU m).trans (Nat.le_ceil _)
  refine achievableRateSet_subset_capacityRegion P_G ε hε0 hε1
    ((mem_achievableRateSet_iff P_G ε hε0 hε1 (1 / A, 1 / A)).2 ?_)
  exact isAchievableRatePair_of_subseq P_G ε hε0 hε1
    (fun k ↦ ⌈A * ((k + 8 : ℕ) : ℝ) + C * srU (k + 8)⌉₊) (fun k _ ↦ k + 8) codes
    (hat.comp hshift) (fun k ↦ Nat.ceil_mono (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_succ (k + 8))) hA.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.2 (Nat.le_succ (k + 8))) (by norm_num)) hC)))
    (hratio.comp hshift) (hrate.comp hshift) (hrate.comp hshift) (fun i ↦ squeeze_zero
      (fun k ↦ (codes k).decodingErrorProb_nonneg P_G ε hε0 hε1 i)
      (fun k ↦ hcodes k i) (herr.comp hshift))

private def macEval {N k₁ k₂ : ℕ} (A₁ : Fin N → Fin k₁ → ZMod 2) (A₂ : Fin N → Fin k₂ → ZMod 2)
    (G : Fin N → ChannelState) (i : Fin 2)
    (v : (Fin k₁ → ZMod 2) × (Fin k₂ → ZMod 2)) : Fin N → ZMod 2 :=
  fun t ↦ receivedSignal (G t) (fun j ↦ if j = 0 then matVecMul A₁ v.1 t else matVecMul A₂ v.2 t) i

private lemma matVecMul_sub_add {N k : ℕ} (M : Fin N → Fin k → ZMod 2)
    (x y : Fin k → ZMod 2) (t : Fin N) :
    matVecMul M x t - matVecMul M (y + x) t = matVecMul M (-y) t := by
  rw [matVecMul_add, show matVecMul M (-y) t = -matVecMul M y t by simp [matVecMul_def]]; ring

private lemma prob_sum_le_of_subset_four {n : ℕ} {m : Fin 2 → ℕ}
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (E P₁ P₂ P₃ P₄ : CodeSample n m → Prop)
    [DecidablePred E] [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] [DecidablePred P₄]
    (h : ∀ ω, E ω → P₁ ω ∨ P₂ ω ∨ P₃ ω ∨ P₄ ω) :
    (∑ ω with E ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) ≤
      (∑ ω with P₁ ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) +
      (∑ ω with P₂ ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) +
      (∑ ω with P₃ ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) +
      (∑ ω with P₄ ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) := by
  have hsub : (∑ ω with E ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) ≤
      ∑ ω with P₁ ω ∨ (P₂ ω ∨ (P₃ ω ∨ P₄ ω)), (codeJointPMF P_G ε hε0 hε1 n m ω).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω hω ↦ Finset.mem_filter.2 ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.1 hω).2⟩)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have h1 := codeJointPMF_prob_filter_le_add P_G ε hε0 hε1 n m P₁ (fun ω ↦ P₂ ω ∨ P₃ ω ∨ P₄ ω)
  have h2 := codeJointPMF_prob_filter_le_add P_G ε hε0 hε1 n m P₂ (fun ω ↦ P₃ ω ∨ P₄ ω)
  have h3 := codeJointPMF_prob_filter_le_add P_G ε hε0 hε1 n m P₃ P₄
  linarith

private lemma prob_channel_event_le {N n : ℕ} {m : Fin 2 → ℕ} (P_G : PMF ChannelState)
    (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (emb : Fin n ↪ Fin N)
    (P Q : (Fin n → ChannelState) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ G, P G → Q G) {b : ℝ}
    (hb : (∑ G with Q G, (PMF.pi (fun _ : Fin n ↦ P_G) G).toReal) ≤ b) :
    (∑ ω : CodeSample N m with P (ω.2.2 ∘ emb),
      (codeJointPMF P_G ε hε0 hε1 N m ω).toReal) ≤ b := by
  rw [codeJointPMF_prob_event_channel_block P_G ε hε0 hε1 N m emb P]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun G hG ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hPQ G (Finset.mem_filter.1 hG).2⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans hb

private lemma prob_phase1_counts_bad_le {N : ℕ} (k₁ n₁ kB kA m_i : ℕ)
    (δ t_dev : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (εf : Fin 2 → ℝ) (hε0f : ∀ j, 0 ≤ εf j) (hε1f : ∀ j, εf j ≤ 1)
    (e1 : Fin n₁ ↪ Fin N) (ht : 0 < t_dev) (hn1 : (k₁ : ℝ) ≤ (n₁ : ℝ) * (1 - δ ^ 2) - t_dev)
    (hkB : (n₁ : ℝ) * (δ * (1 - δ)) + t_dev ≤ (kB : ℝ))
    (hkA : (n₁ : ℝ) * (1 - δ) ^ 2 + t_dev ≤ (kA : ℝ)) :
    (∑ ω : CodeSample N (fun _ ↦ m_i) with ¬ allFourTop (ω.2.2 ∘ e1) ∨
        (totalNonD (ω.2.2 ∘ e1) < k₁ ∨ kB < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyB ∨
          kA < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyA),
      (codeJointPMF (fourTopologyPMF δ hδ0 hδ1) εf hε0f hε1f N (fun _ ↦ m_i) ω).toReal) ≤
      3 * ((n₁ : ℝ) / (4 * t_dev ^ 2)) := by
  classical
  let P_G := fourTopologyPMF δ hδ0 hδ1
  have hSupp : (∑ ω : CodeSample N (fun _ ↦ m_i) with ¬ allFourTop (ω.2.2 ∘ e1),
      (codeJointPMF P_G εf hε0f hε1f N (fun _ ↦ m_i) ω).toReal) = 0 := by
    rw [codeJointPMF_prob_event_channel_block P_G εf hε0f hε1f N (fun _ ↦ m_i) e1
      (fun G ↦ ¬ allFourTop G)]
    refine Finset.sum_eq_zero fun G hG ↦ ?_
    have h0 : PMF.pi (fun _ : Fin n₁ ↦ P_G) G = 0 := by
      by_contra hne; exact (Finset.mem_filter.1 hG).2 (fourTopologyPMF_support_eq δ hδ0 hδ1 hne)
    simp [h0]
  have hND := prob_channel_event_le (m := fun _ ↦ m_i) P_G εf hε0f hε1f e1
    (fun G ↦ totalNonD G < k₁) (fun G ↦ (totalNonD G : ℝ) ≤ (n₁ : ℝ) * (1 - δ ^ 2) - t_dev)
    (fun G hG ↦ le_trans (by exact_mod_cast (hG : totalNonD G < k₁).le) hn1)
    (prob_totalNonD_lower_le n₁ δ hδ0 hδ1 ht)
  have hB := prob_channel_event_le (m := fun _ ↦ m_i) P_G εf hε0f hε1f e1
    (fun G ↦ kB < phase1StateCount G k₁ topologyB)
    (fun G ↦ (n₁ : ℝ) * (P_G topologyB).toReal + t_dev ≤ (countState G topologyB : ℝ))
    (fun G hG ↦ by
      have hlt : (kB : ℝ) ≤ countState G topologyB :=
        by exact_mod_cast (lt_of_lt_of_le hG (phase1StateCount_le_countState G k₁ topologyB)).le
      rw [toReal_fourTopologyPMF_topologyB]; linarith)
    (prob_countState_upper_le n₁ δ hδ0 hδ1 topologyB ht)
  have hA := prob_channel_event_le (m := fun _ ↦ m_i) P_G εf hε0f hε1f e1
    (fun G ↦ kA < phase1StateCount G k₁ topologyA)
    (fun G ↦ (n₁ : ℝ) * (P_G topologyA).toReal + t_dev ≤ (countState G topologyA : ℝ))
    (fun G hG ↦ by
      have hlt : (kA : ℝ) ≤ countState G topologyA :=
        by exact_mod_cast (lt_of_lt_of_le hG (phase1StateCount_le_countState G k₁ topologyA)).le
      rw [toReal_fourTopologyPMF_topologyA]; linarith)
    (prob_countState_upper_le n₁ δ hδ0 hδ1 topologyA ht)
  refine (prob_sum_le_of_subset_four P_G εf hε0f hε1f _ (fun ω ↦ ¬ allFourTop (ω.2.2 ∘ e1))
    (fun ω ↦ totalNonD (ω.2.2 ∘ e1) < k₁)
    (fun ω ↦ kB < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyB)
    (fun ω ↦ kA < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyA)
    fun ω hω ↦ by rcases hω with h | h | h | h <;> tauto).trans (by linarith)

private lemma prob_channel_counts_or_mat_le {N n : ℕ} {m : Fin 2 → ℕ}
    (cAC cAB cABC : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (emb : Fin n ↪ Fin N) {t_dev : ℝ} (ht : 0 < t_dev)
    (hcAC : (cAC : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev)
    (hcAB : (cAB : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev)
    (hcABC : (cABC : ℝ) ≤ (n : ℝ) * (1 - δ ^ 2) - t_dev)
    (E : CodeSample N m → Prop) [DecidablePred E]
    (P_mat : (Fin n → ChannelState) → Prop) [DecidablePred P_mat]
    (hE : ∀ ω, E ω →
      cAC ≤ countState (ω.2.2 ∘ emb) topologyA + countState (ω.2.2 ∘ emb) topologyC →
      cAB ≤ countState (ω.2.2 ∘ emb) topologyA + countState (ω.2.2 ∘ emb) topologyB →
      cABC ≤ countState (ω.2.2 ∘ emb) topologyA + countState (ω.2.2 ∘ emb) topologyB +
        countState (ω.2.2 ∘ emb) topologyC → P_mat (ω.2.2 ∘ emb)) :
    (∑ ω with E ω, (codeJointPMF (fourTopologyPMF δ hδ0 hδ1) ε hε0 hε1 N m ω).toReal) ≤
      3 * ((n : ℝ) / (4 * t_dev ^ 2)) +
      (∑ G : Fin n → ChannelState with
        cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC ∧
        P_mat G, (PMF.pi (fun _ : Fin n ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) := by
  classical
  let P_G := fourTopologyPMF δ hδ0 hδ1
  let pAC (G : Fin n → ChannelState) : Prop :=
    ((countState G topologyA + countState G topologyC : ℕ) : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev
  let pAB (G : Fin n → ChannelState) : Prop :=
    ((countState G topologyA + countState G topologyB : ℕ) : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev
  let pABC (G : Fin n → ChannelState) : Prop :=
    ((countState G topologyA + countState G topologyB + countState G topologyC : ℕ) : ℝ) ≤
      (n : ℝ) * (1 - δ ^ 2) - t_dev
  let pGood (G : Fin n → ChannelState) : Prop :=
    cAC ≤ countState G topologyA + countState G topologyC ∧
    cAB ≤ countState G topologyA + countState G topologyB ∧
    cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC ∧ P_mat G
  have hcov : ∀ ω : CodeSample N m, E ω →
      pAC (ω.2.2 ∘ emb) ∨ pAB (ω.2.2 ∘ emb) ∨ pABC (ω.2.2 ∘ emb) ∨ pGood (ω.2.2 ∘ emb) := by
    intro ω hω
    by_cases h1 : cAC ≤ countState (ω.2.2 ∘ emb) topologyA + countState (ω.2.2 ∘ emb) topologyC
    · by_cases h2 : cAB ≤ countState (ω.2.2 ∘ emb) topologyA + countState (ω.2.2 ∘ emb) topologyB
      · by_cases h3 : cABC ≤ countState (ω.2.2 ∘ emb) topologyA +
            countState (ω.2.2 ∘ emb) topologyB + countState (ω.2.2 ∘ emb) topologyC
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hE ω hω h1 h2 h3⟩))
        · exact Or.inr (Or.inr (Or.inl (le_trans (by exact_mod_cast (not_le.1 h3).le) hcABC)))
      · exact Or.inr (Or.inl (le_trans (by exact_mod_cast (not_le.1 h2).le) hcAB))
    · exact Or.inl (le_trans (by exact_mod_cast (not_le.1 h1).le) hcAC)
  have hsum := prob_sum_le_of_subset_four P_G ε hε0 hε1 E (fun ω ↦ pAC (ω.2.2 ∘ emb))
    (fun ω ↦ pAB (ω.2.2 ∘ emb)) (fun ω ↦ pABC (ω.2.2 ∘ emb)) (fun ω ↦ pGood (ω.2.2 ∘ emb)) hcov
  have hAC := prob_channel_event_le (m := m) P_G ε hε0 hε1 emb pAC pAC (fun _ h ↦ h)
    (prob_countState_AC_lower_le n δ hδ0 hδ1 ht)
  have hAB := prob_channel_event_le (m := m) P_G ε hε0 hε1 emb pAB pAB (fun _ h ↦ h)
    (prob_countState_AB_lower_le n δ hδ0 hδ1 ht)
  have hABC := prob_channel_event_le (m := m) P_G ε hε0 hε1 emb pABC pABC (fun _ h ↦ h)
    (prob_countState_ABC_lower_le n δ hδ0 hδ1 ht)
  rw [codeJointPMF_prob_event_channel_block P_G ε hε0 hε1 N m emb pGood] at hsum; linarith

private lemma exists_mac_matrices_error_le {N n k₁ k₂ : ℕ} {m : Fin 2 → ℕ}
    (cAC cAB cABC : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (emb : Fin n ↪ Fin N) {t_dev : ℝ} (ht : 0 < t_dev)
    (hcAC : (cAC : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev)
    (hcAB : (cAB : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev)
    (hcABC : (cABC : ℝ) ≤ (n : ℝ) * (1 - δ ^ 2) - t_dev) :
    ∃ (A₁ : Fin n → Fin k₁ → ZMod 2) (A₂ : Fin n → Fin k₂ → ZMod 2),
      ∀ i : Fin 2,
        (∑ ω : CodeSample N m with ¬ Function.Injective (macEval A₁ A₂ (ω.2.2 ∘ emb) i),
          (codeJointPMF (fourTopologyPMF δ hδ0 hδ1) ε hε0 hε1 N m ω).toReal) ≤
        3 * ((n : ℝ) / (4 * t_dev ^ 2)) +
        (((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ k₂ - 1) / (2 : ℝ) ^ cAB +
         (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ k₂ - 1)) / (2 : ℝ) ^ cABC +
         ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB + ((2 : ℝ) ^ k₂ - 1) / (2 : ℝ) ^ cAC +
         (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ k₂ - 1)) / (2 : ℝ) ^ cABC) := by
  classical
  rcases exists_linearMACWithSideInfo n k₁ k₂ 0 0 cAC cAB cABC δ hδ0 hδ1 with
    ⟨A₁, B₁, A₂, B₂, hMat⟩
  let P_mat : (Fin n → ChannelState) → Prop := fun G ↦
    ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin 0 → ZMod 2) × (Fin k₂ → ZMod 2) ↦
      fun t : Fin n ↦ G t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2.1 t) +
        G t 0 1 * matVecMul A₂ v.2.2 t) ∨
    ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin k₂ → ZMod 2) × (Fin 0 → ZMod 2) ↦
      fun t : Fin n ↦ G t 1 0 * matVecMul A₁ v.1 t +
        G t 1 1 * (matVecMul A₂ v.2.1 t + matVecMul B₂ v.2.2 t))
  refine ⟨A₁, A₂, fun i ↦ (prob_channel_counts_or_mat_le cAC cAB cABC δ hδ0 hδ1 ε hε0 hε1 emb ht
    hcAC hcAB hcABC (fun ω ↦ ¬ Function.Injective (macEval A₁ A₂ (ω.2.2 ∘ emb) i)) P_mat
    fun ω hni _ _ _ ↦ ?_).trans (add_le_add le_rfl (by simpa only [add_zero] using hMat))⟩
  fin_cases i
  · refine Or.inl fun hinj ↦ hni fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h ↦ ?_
    have h' : (u₁, Fin.elim0, u₂) = (v₁, Fin.elim0, v₂) := hinj <| funext fun t ↦ by
      simpa [macEval, receivedSignal_def, matVecMul_def, otherUser_zero] using congrFun h t
    exact Prod.ext (Prod.mk.inj h').1 (Prod.mk.inj (Prod.mk.inj h').2).2
  · refine Or.inr fun hinj ↦ hni fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h ↦ ?_
    have h' : (u₁, u₂, Fin.elim0) = (v₁, v₂, Fin.elim0) := hinj <| funext fun t ↦ by
      simpa [macEval, receivedSignal_def, matVecMul_def, otherUser_one, add_comm] using
        congrFun h t
    exact Prod.ext (Prod.mk.inj h').1 (Prod.mk.inj (Prod.mk.inj h').2).1

end SharedHelpers

/-! ### Section 3: Case 1 — Operational Achievability of `maxSumRatePoint`
($0 \le \delta \le 1/2$) -/

section SumRateCase1

private def sumRateStage2Vec {m k₁ n₁ kC kB : ℕ} (w e : Fin m → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) : Fin (kC + kB) → ZMod 2 :=
  takePad (k := kC + kB) (phase1StateBits G₁ k₁ (phase1UncachedVec w e k₁) topologyA) 0 +
    Fin.addCases (takePad (k := kC) (phase1CachedList w e) 0)
      (takePad (k := kB) (phase1StateBits G₁ k₁ (phase1UncachedVec w e k₁) topologyB) 0)

private def srEnc1 (m k₁ n₁ : ℕ) (_ : Fin 2) (t : Fin n₁) (w e : Fin m → ZMod 2)
    (hist : Fin t.val → ChannelState) : ZMod 2 :=
  phase1Encode n₁ k₁ (phase1UncachedVec w e k₁) t hist

private def srEnc2 (m k₁ n₁ kC kB n₂ : ℕ) (A₂₀ A₂₁ : Fin n₂ → Fin (kC + kB) → ZMod 2)
    (i : Fin 2) (t : Fin n₂) (w e : Fin m → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (_ : Fin t.val → ChannelState) : ZMod 2 :=
  if i = 0 then matVecMul A₂₀ (sumRateStage2Vec (k₁ := k₁) (kC := kC) (kB := kB) w e G₁) t
  else matVecMul A₂₁ (sumRateStage2Vec (k₁ := k₁) (kC := kC) (kB := kB) w e G₁) t

private def srEnc3 (m k₁ n₁ kC kB n₂ r₁ r₂ n₃ : ℕ)
    (A₃₀ : Fin n₃ → Fin r₁ → ZMod 2) (A₃₁ : Fin n₃ → Fin r₂ → ZMod 2)
    (i : Fin 2) (t : Fin n₃) (w e : Fin m → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (_ : Fin n₂ → ChannelState) (_ : Fin t.val → ChannelState) : ZMod 2 :=
  if i = 0 then
    matVecMul A₃₀ (takePad (k := r₁)
      (phase1StateBits G₁ k₁ (phase1UncachedVec w e k₁) topologyA) (kC + kB)) t
  else
    matVecMul A₃₁ (takePad (k := r₂)
      (phase1StateBits G₁ k₁ (phase1UncachedVec w e k₁) topologyA) (kC + kB + r₁)) t

private def srDec' (m k₁ n₁ kC kB n₂ r₁ r₂ n₃ : ℕ)
    (A₂₀ A₂₁ : Fin n₂ → Fin (kC + kB) → ZMod 2)
    (A₃₀ : Fin n₃ → Fin r₁ → ZMod 2) (A₃₁ : Fin n₃ → Fin r₂ → ZMod 2)
    (i : Fin 2) (Y₁ : Fin n₁ → ZMod 2) (Y₂ : Fin n₂ → ZMod 2) (Y₃ : Fin n₃ → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (G₂ : Fin n₂ → ChannelState) (G₃ : Fin n₃ → ChannelState)
    (cache : Fin m → Option (ZMod 2)) (e : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  let sOther : Fin (kC + kB) → ZMod 2 :=
    Fin.addCases (takePad (k := kC) (rxPhase1CachedList cache) 0)
      (takePad (k := kB) (rxPhase1StateBits G₁ Y₁ k₁ topologyB) 0)
  let rxAList := rxPhase1StateBits G₁ Y₁ k₁ topologyA
  let rxA2 : Fin (kC + kB) → ZMod 2 := takePad rxAList 0
  let dec2 := Function.invFun (macEval A₂₀ A₂₁ G₂ i) Y₂
  let dec3 := Function.invFun (macEval A₃₀ A₃₁ G₃ i) Y₃
  let sSelf : Fin (kC + kB) → ZMod 2 :=
    if i = 0 then dec2.1 + (rxA2 + (dec2.2 + sOther))
    else dec2.2 + (rxA2 + (dec2.1 + sOther))
  let bitsA : List (ZMod 2) :=
    if i = 0 then List.ofFn (rxA2 + (dec2.2 + sOther)) ++ List.ofFn dec3.1 ++
        List.ofFn (takePad rxAList (kC + kB + r₁) + dec3.2)
    else List.ofFn (rxA2 + (dec2.1 + sOther)) ++
        List.ofFn (takePad rxAList (kC + kB) + dec3.1) ++ List.ofFn dec3.2
  let cachedBits : List (ZMod 2) := List.ofFn (fun j : Fin kC ↦ sSelf (Fin.castAdd kB j))
  let bitsB : List (ZMod 2) := List.ofFn (fun j : Fin kB ↦ sSelf (Fin.natAdd kC j))
  let bitsC : List (ZMod 2) := rxPhase1StateBits G₁ Y₁ k₁ topologyC
  reconstructFullMsg e (List.ofFn (reconstructPhase1Vec G₁ k₁ bitsA bitsB bitsC)) cachedBits

private lemma srDec_eq {m k₁ n₁ kC kB n₂ r₁ r₂ n₃ : ℕ}
    (A₂₀ A₂₁ : Fin n₂ → Fin (kC + kB) → ZMod 2)
    (A₃₀ : Fin n₃ → Fin r₁ → ZMod 2) (A₃₁ : Fin n₃ → Fin r₂ → ZMod 2)
    (ω : CodeSample (n₁ + n₂ + n₃) (fun _ ↦ m)) (i : Fin 2)
    {Y₁ : Fin n₁ → ZMod 2} {Y₂ : Fin n₂ → ZMod 2} {Y₃ : Fin n₃ → ZMod 2}
    (hSupp : ∀ t : Fin n₁,
      (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) t = topologyA ∨
      (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) t = topologyB ∨
      (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) t = topologyC ∨
      (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) t = topologyD)
    (hU : (uncachedIndices (ω.2.1 i)).length ≤ k₁)
    (hC : (cachedIndices (ω.2.1 i)).length ≤ kC)
    (hND : k₁ ≤ totalNonD (ω.2.2 ∘ stage1Emb n₁ n₂ n₃))
    (hB : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyB ≤ kB)
    (hA : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyA ≤ kC + kB + r₁ + r₂)
    (hinj2 : Function.Injective (macEval A₂₀ A₂₁ (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) i))
    (hinj3 : Function.Injective (macEval A₃₀ A₃₁ (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) i))
    (hY1 : Y₁ = stage1RxTrajectory n₁
      (fun j t _ _ hist ↦ phase1Encode n₁ k₁ (phase1UncachedVec (ω.1 j) (ω.2.1 j) k₁) t hist)
      ω.1 ω.2.1 (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) i)
    (hY2 : Y₂ = macEval A₂₀ A₂₁ (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) i
      (takePad (k := kC + kB) (phase1StateBits (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁
        (phase1UncachedVec (ω.1 0) (ω.2.1 0) k₁) topologyA) 0 +
        Fin.addCases (takePad (k := kC) (phase1CachedList (ω.1 0) (ω.2.1 0)) 0)
          (takePad (k := kB) (phase1StateBits (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁
            (phase1UncachedVec (ω.1 0) (ω.2.1 0) k₁) topologyB) 0),
       takePad (k := kC + kB) (phase1StateBits (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁
        (phase1UncachedVec (ω.1 1) (ω.2.1 1) k₁) topologyA) 0 +
        Fin.addCases (takePad (k := kC) (phase1CachedList (ω.1 1) (ω.2.1 1)) 0)
          (takePad (k := kB) (phase1StateBits (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁
            (phase1UncachedVec (ω.1 1) (ω.2.1 1) k₁) topologyB) 0)))
    (hY3 : Y₃ = macEval A₃₀ A₃₁ (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) i
      (takePad (k := r₁) (phase1StateBits (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁
        (phase1UncachedVec (ω.1 0) (ω.2.1 0) k₁) topologyA) (kC + kB),
       takePad (k := r₂) (phase1StateBits (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁
        (phase1UncachedVec (ω.1 1) (ω.2.1 1) k₁) topologyA) (kC + kB + r₁))) :
    srDec' m k₁ n₁ kC kB n₂ r₁ r₂ n₃ A₂₀ A₂₁ A₃₀ A₃₁ i Y₁ Y₂ Y₃
      (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) (ω.2.2 ∘ stage2Emb n₁ n₂ n₃)
      (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) (cacheSideInfo ω (otherUser i)) (ω.2.1 i) = ω.1 i := by
  let G₁ := ω.2.2 ∘ stage1Emb n₁ n₂ n₃
  let u : Fin 2 → Fin k₁ → ZMod 2 := fun j ↦ phase1UncachedVec (ω.1 j) (ω.2.1 j) k₁
  let S : Fin 2 → Fin (kC + kB) → ZMod 2 := fun j ↦
    Fin.addCases (takePad (k := kC) (phase1CachedList (ω.1 j) (ω.2.1 j)) 0)
      (takePad (k := kB) (phase1StateBits G₁ k₁ (u j) topologyB) 0)
  let A2 : Fin 2 → Fin (kC + kB) → ZMod 2 := fun j ↦
    takePad (k := kC + kB) (phase1StateBits G₁ k₁ (u j) topologyA) 0
  let A3a : Fin 2 → Fin r₁ → ZMod 2 := fun j ↦
    takePad (k := r₁) (phase1StateBits G₁ k₁ (u j) topologyA) (kC + kB)
  let A3b : Fin 2 → Fin r₂ → ZMod 2 := fun j ↦
    takePad (k := r₂) (phase1StateBits G₁ k₁ (u j) topologyA) (kC + kB + r₁)
  have hlenA : (phase1StateBits G₁ k₁ (u 0) topologyA).length =
      (phase1StateBits G₁ k₁ (u 1) topologyA).length := by simp
  dsimp only [srDec']
  rw [hY1, hY2, hY3, Function.leftInverse_invFun hinj2, Function.leftInverse_invFun hinj3,
    rxPhase1CachedList_cacheSideInfo, rxPhase1StateBits_topologyC u,
    rxPhase1StateBits_topologyB u, rxPhase1StateBits_topologyA u,
    takePad_zipWith_add hlenA 0, takePad_zipWith_add hlenA (kC + kB),
    takePad_zipWith_add hlenA (kC + kB + r₁)]
  change reconstructFullMsg (ω.2.1 i) (List.ofFn (reconstructPhase1Vec G₁ k₁
    (if i = 0 then List.ofFn (A2 0 + A2 1 + (A2 1 + S 1 + S (otherUser i))) ++
        List.ofFn (A3a 0) ++ List.ofFn (A3b 0 + A3b 1 + A3b 1)
      else List.ofFn (A2 0 + A2 1 + (A2 0 + S 0 + S (otherUser i))) ++
        List.ofFn (A3a 0 + A3a 1 + A3a 0) ++ List.ofFn (A3b 1))
    (List.ofFn fun j : Fin kB ↦ (if i = 0 then A2 0 + S 0 + (A2 0 + A2 1 +
      (A2 1 + S 1 + S (otherUser i))) else A2 1 + S 1 + (A2 0 + A2 1 +
      (A2 0 + S 0 + S (otherUser i)))) (Fin.natAdd kC j))
    (phase1StateBits G₁ k₁ (u i) topologyC)))
    (List.ofFn fun j : Fin kC ↦ (if i = 0 then A2 0 + S 0 + (A2 0 + A2 1 +
      (A2 1 + S 1 + S (otherUser i))) else A2 1 + S 1 + (A2 0 + A2 1 +
      (A2 0 + S 0 + S (otherUser i)))) (Fin.castAdd kB j)) = ω.1 i
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsSelf : (if i = 0 then A2 0 + S 0 + (A2 0 + A2 1 + (A2 1 + S 1 + S (otherUser i)))
      else A2 1 + S 1 + (A2 0 + A2 1 + (A2 0 + S 0 + S (otherUser i)))) = S i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, otherUser_zero,
      otherUser_one, zmod2_vec_add_cancel_right, zmod2_vec_add_cancel_left]
  have hbitsA : (if i = 0 then List.ofFn (A2 0 + A2 1 + (A2 1 + S 1 + S (otherUser i))) ++
        List.ofFn (A3a 0) ++ List.ofFn (A3b 0 + A3b 1 + A3b 1)
      else List.ofFn (A2 0 + A2 1 + (A2 0 + S 0 + S (otherUser i))) ++
        List.ofFn (A3a 0 + A3a 1 + A3a 0) ++ List.ofFn (A3b 1)) =
      List.ofFn (A2 i) ++ List.ofFn (A3a i) ++ List.ofFn (A3b i) := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, otherUser_zero,
      otherUser_one, zmod2_vec_add_cancel_right, zmod2_vec_add_cancel_left]
  rw [hsSelf, hbitsA, show (List.ofFn fun j : Fin kC ↦ S i (Fin.castAdd kB j)) =
      List.ofFn (takePad (k := kC) (phase1CachedList (ω.1 i) (ω.2.1 i)) 0) by
      congr 1; funext j; simp [S],
    show (List.ofFn fun j : Fin kB ↦ S i (Fin.natAdd kC j)) =
      List.ofFn (takePad (k := kB) (phase1StateBits G₁ k₁ (u i) topologyB) 0) by
      congr 1; funext j; simp [S]]
  have huHat : reconstructPhase1Vec G₁ k₁
      (List.ofFn (A2 i) ++ List.ofFn (A3a i) ++ List.ofFn (A3b i))
      (List.ofFn (takePad (k := kB) (phase1StateBits G₁ k₁ (u i) topologyB) 0))
      (phase1StateBits G₁ k₁ (u i) topologyC) = u i := by
    refine reconstructPhase1Vec_eq hND hSupp ?_ ?_ ?_
    · dsimp only [A2, A3a, A3b]
      simpa only [length_phase1StateBits] using take_three_takePad (s := kC + kB) (r₁ := r₁)
        (r₂ := r₂) (L := phase1StateBits G₁ k₁ (u i) topologyA) (by simpa using hA)
    · simpa only [length_phase1StateBits] using take_ofFn_takePad_zero
        (L := phase1StateBits G₁ k₁ (u i) topologyB) (by simpa using hB)
    · rw [← length_phase1StateBits G₁ k₁ (u i) topologyC, List.take_length]
  rw [huHat]
  refine reconstructFullMsg_eq (ω.2.1 i) (ω.1 i)
    (take_ofFn_phase1UncachedVec (ω.1 i) (ω.2.1 i) hU) ?_
  simpa only [length_phase1CachedList, phase1CachedList_def, List.length_map] using
    take_ofFn_takePad_zero (L := phase1CachedList (ω.1 i) (ω.2.1 i)) (by simpa using hC)

private lemma prob_sumRate_phase1_bad_le (m k₁ n₁ kC kB aMax n₂ n₃ : ℕ)
    (δ ε t_dev : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ht : 0 < t_dev)
    (hk1 : ε * (m : ℝ) + t_dev ≤ (k₁ : ℝ)) (hkC : (1 - ε) * (m : ℝ) + t_dev ≤ (kC : ℝ))
    (hn1 : (k₁ : ℝ) ≤ (n₁ : ℝ) * (1 - δ ^ 2) - t_dev)
    (hkB : (n₁ : ℝ) * (δ * (1 - δ)) + t_dev ≤ (kB : ℝ))
    (haMax : (n₁ : ℝ) * (1 - δ) ^ 2 + t_dev ≤ (aMax : ℝ)) (i : Fin 2) :
    let P_G := fourTopologyPMF δ hδ0 hδ1
    let e1 := stage1Emb n₁ n₂ n₃
    (∑ ω : CodeSample (n₁ + n₂ + n₃) (fun _ ↦ m) with
        ¬ (∀ t : Fin n₁, (ω.2.2 ∘ e1) t = topologyA ∨ (ω.2.2 ∘ e1) t = topologyB ∨
            (ω.2.2 ∘ e1) t = topologyC ∨ (ω.2.2 ∘ e1) t = topologyD) ∨
        (k₁ < (uncachedIndices (ω.2.1 i)).length ∨ kC < (cachedIndices (ω.2.1 i)).length) ∨
        (totalNonD (ω.2.2 ∘ e1) < k₁ ∨
          kB < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyB ∨
          aMax < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyA),
      (codeJointPMF P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) _ _ ω).toReal) ≤
      2 * ((m : ℝ) / (4 * t_dev ^ 2)) + 3 * ((n₁ : ℝ) / (4 * t_dev ^ 2)) := by
  classical
  intro P_G e1
  let N := n₁ + n₂ + n₃
  let εf : Fin 2 → ℝ := fun _ ↦ ε
  have hε0f : ∀ j, 0 ≤ εf j := fun _ ↦ hε0
  have hε1f : ∀ j, εf j ≤ 1 := fun _ ↦ hε1
  have hU : (∑ ω : CodeSample N (fun _ ↦ m) with k₁ < (uncachedIndices (ω.2.1 i)).length,
      (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) ≤ (m : ℝ) / (4 * t_dev ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      by have : (k₁ : ℝ) < (uncachedIndices (ω.2.1 i)).length :=
          by exact_mod_cast (Finset.mem_filter.1 hω).2
         linarith⟩) (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans
      (prob_uncached_upper_le P_G εf hε0f hε1f _ _ i ht)
  have hC : (∑ ω : CodeSample N (fun _ ↦ m) with kC < (cachedIndices (ω.2.1 i)).length,
      (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) ≤ (m : ℝ) / (4 * t_dev ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      by have : (kC : ℝ) < (cachedIndices (ω.2.1 i)).length :=
          by exact_mod_cast (Finset.mem_filter.1 hω).2
         linarith⟩) (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans
      (prob_cached_upper_le P_G εf hε0f hε1f _ _ i ht)
  have hCounts := prob_phase1_counts_bad_le k₁ n₁ kB aMax m δ t_dev hδ0 hδ1 εf hε0f hε1f
    e1 ht hn1 hkB haMax
  have hF : (∑ ω : CodeSample N (fun _ ↦ m) with False,
      (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) = 0 := by simp
  let E : CodeSample N (fun _ ↦ m) → Prop := fun ω ↦
    ¬ (∀ t : Fin n₁, (ω.2.2 ∘ e1) t = topologyA ∨ (ω.2.2 ∘ e1) t = topologyB ∨
        (ω.2.2 ∘ e1) t = topologyC ∨ (ω.2.2 ∘ e1) t = topologyD) ∨
    (k₁ < (uncachedIndices (ω.2.1 i)).length ∨ kC < (cachedIndices (ω.2.1 i)).length) ∨
    (totalNonD (ω.2.2 ∘ e1) < k₁ ∨ kB < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyB ∨
      aMax < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyA)
  have hsum := prob_sum_le_of_subset_four P_G εf hε0f hε1f E
    (fun ω ↦ k₁ < (uncachedIndices (ω.2.1 i)).length)
    (fun ω ↦ kC < (cachedIndices (ω.2.1 i)).length)
    (fun ω ↦ ¬ (∀ t : Fin n₁, (ω.2.2 ∘ e1) t = topologyA ∨ (ω.2.2 ∘ e1) t = topologyB ∨
      (ω.2.2 ∘ e1) t = topologyC ∨ (ω.2.2 ∘ e1) t = topologyD) ∨
      (totalNonD (ω.2.2 ∘ e1) < k₁ ∨ kB < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyB ∨
        aMax < phase1StateCount (ω.2.2 ∘ e1) k₁ topologyA))
    (fun _ ↦ False) fun ω hω ↦ by dsimp only [E] at hω; rcases hω with h | (h | h) | h <;> tauto
  change (∑ ω with E ω, (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) ≤ _
  linarith

private def srK1 (ε : ℝ) (m : ℕ) : ℕ := ⌈ε * (m : ℝ) + srU m⌉₊
private def srN1 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈((srK1 ε m : ℝ) + srU m) / (1 - δ ^ 2)⌉₊
private def srKC (ε : ℝ) (m : ℕ) : ℕ := ⌈(1 - ε) * (m : ℝ) + srU m⌉₊
private def srKB (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(srN1 δ ε m : ℝ) * (δ * (1 - δ)) + srU m⌉₊
private def srS (δ ε : ℝ) (m : ℕ) : ℕ := srKC ε m + srKB δ ε m
private def srN2 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(2 * (srS δ ε m : ℝ) + 3 * srU m) / (1 - δ ^ 2)⌉₊
private def srAMax (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(srN1 δ ε m : ℝ) * (1 - δ) ^ 2 + srU m⌉₊
private def srR (δ ε : ℝ) (m : ℕ) : ℕ := srAMax δ ε m - srS δ ε m
private def srR1 (δ ε : ℝ) (m : ℕ) : ℕ := (srR δ ε m + 1) / 2
private def srR2 (δ ε : ℝ) (m : ℕ) : ℕ := srR δ ε m - srR1 δ ε m
private def srN3 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈((srR δ ε m : ℝ) + 3 * srU m) / (1 - δ ^ 2)⌉₊
private def srCAC2 (δ ε : ℝ) (m : ℕ) : ℕ := srS δ ε m + ⌈srU m / 4⌉₊
private def srCABC2 (δ ε : ℝ) (m : ℕ) : ℕ := 2 * srS δ ε m + ⌈srU m⌉₊
private def srCAC3 (δ ε : ℝ) (m : ℕ) : ℕ := srR1 δ ε m + ⌈srU m / 4⌉₊
private def srCAB3 (δ ε : ℝ) (m : ℕ) : ℕ := srR2 δ ε m + ⌈srU m / 4⌉₊
private def srCABC3 (δ ε : ℝ) (m : ℕ) : ℕ := srR δ ε m + ⌈srU m⌉₊

private lemma srN1_ub (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε0 : 0 ≤ ε)
    {m : ℕ} (hm : 1 ≤ m) : (srN1 δ ε m : ℝ) ≤ sumRatePhase1Time δ ε (m : ℝ) + 5 * srU m := by
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hsq_ge : (3 / 4 : ℝ) ≤ 1 - δ ^ 2 := by nlinarith
  have hu1 : 1 ≤ srU m := srU_ge_one hm
  have hk1 : (srK1 ε m : ℝ) ≤ ε * (m : ℝ) + srU m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hn1 : (srN1 δ ε m : ℝ) ≤ ((srK1 ε m : ℝ) + srU m) / (1 - δ ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hdiv : ((srK1 ε m : ℝ) + srU m) / (1 - δ ^ 2) ≤
      ε * (m : ℝ) / (1 - δ ^ 2) + (2 * srU m + 1) / (1 - δ ^ 2) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hsq.le
  have hrem : (2 * srU m + 1) / (1 - δ ^ 2) ≤ 4 * srU m := by rw [div_le_iff₀ hsq]; nlinarith
  rw [sumRatePhase1Time_def]; linarith

private lemma srSchedule_bounds (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hcond : sumCapacityThreshold δ ≤ ε) {m : ℕ} (hm : 1 ≤ m) :
    (srN2 δ ε m : ℝ) ≤ sumRatePhase2Time δ ε (m : ℝ) + 29 * srU m ∧
      (srN3 δ ε m : ℝ) ≤ sumRatePhase3Time δ ε (m : ℝ) + 15 * srU m := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hsq_ge : (3 / 4 : ℝ) ≤ 1 - δ ^ 2 := by nlinarith
  have hu1 : 1 ≤ srU m := srU_ge_one hm
  have hu_nn : 0 ≤ srU m := by linarith
  have heqB : sumRatePhase1Time δ ε (m : ℝ) * (δ * (1 - δ)) = expectedCountB δ ε (m : ℝ) := by
    rw [sumRatePhase1Time_def, expectedCountB_def]; ring
  have hkC_ub : (srKC ε m : ℝ) ≤ (1 - ε) * (m : ℝ) + 2 * srU m := by
    have hnn : 0 ≤ (1 - ε) * (m : ℝ) + srU m :=
      add_nonneg (mul_nonneg (sub_nonneg.2 hε1) (Nat.cast_nonneg m)) hu_nn
    have hle : (srKC ε m : ℝ) ≤ (1 - ε) * (m : ℝ) + srU m + 1 := (Nat.ceil_lt_add_one hnn).le
    linarith
  have hkB_ub : (srKB δ ε m : ℝ) ≤ expectedCountB δ ε (m : ℝ) + 7 * srU m := by
    have hle : (srKB δ ε m : ℝ) ≤ (srN1 δ ε m : ℝ) * (δ * (1 - δ)) + srU m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hprod : δ * (1 - δ) ≤ 1 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right (srN1_ub δ ε hδ0 hδ hε0 hm) (mul_nonneg hδ0 h1mδ.le)
    nlinarith
  have hkC_lb : (1 - ε) * (m : ℝ) ≤ (srKC ε m : ℝ) :=
    (le_add_of_nonneg_right hu_nn).trans (Nat.le_ceil _)
  have hk1_lb : ε * (m : ℝ) ≤ (srK1 ε m : ℝ) :=
    (le_add_of_nonneg_right hu_nn).trans (Nat.le_ceil _)
  have hn1_lb : sumRatePhase1Time δ ε (m : ℝ) ≤ (srN1 δ ε m : ℝ) := by
    rw [sumRatePhase1Time_def]
    exact (div_le_div_of_nonneg_right (by linarith) hsq.le).trans (Nat.le_ceil _)
  have hkB_lb : expectedCountB δ ε (m : ℝ) ≤ (srKB δ ε m : ℝ) := by
    rw [← heqB]
    exact ((mul_le_mul_of_nonneg_right hn1_lb (mul_nonneg hδ0 h1mδ.le)).trans
      (le_add_of_nonneg_right hu_nn)).trans (Nat.le_ceil _)
  have hs_lb : (1 - ε) * (m : ℝ) + expectedCountB δ ε (m : ℝ) ≤ (srS δ ε m : ℝ) := by
    simp only [srS, Nat.cast_add]; linarith
  have hs_ub : (srS δ ε m : ℝ) ≤ (1 - ε) * (m : ℝ) + expectedCountB δ ε (m : ℝ) + 9 * srU m := by
    simp only [srS, Nat.cast_add]; linarith
  have haMax_ub : (srAMax δ ε m : ℝ) ≤ expectedCountA δ ε (m : ℝ) + 7 * srU m := by
    have hle : (srAMax δ ε m : ℝ) ≤ (srN1 δ ε m : ℝ) * (1 - δ) ^ 2 + srU m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsq1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right (srN1_ub δ ε hδ0 hδ hε0 hm) (sq_nonneg (1 - δ))
    have heq : sumRatePhase1Time δ ε (m : ℝ) * (1 - δ) ^ 2 = expectedCountA δ ε (m : ℝ) := by
      rw [sumRatePhase1Time_def, expectedCountA_def]; ring
    nlinarith
  have hr_ub : (srR δ ε m : ℝ) ≤
      (expectedCountA δ ε (m : ℝ) - (1 - ε) * (m : ℝ) - expectedCountB δ ε (m : ℝ)) +
        7 * srU m := by
    have hT3 : 0 ≤ sumRatePhase3Time δ ε (m : ℝ) :=
      (sumRatePhase3Time_nonneg_iff δ ε (m : ℝ) hδ0 hδ (Nat.cast_pos.2 hm)).2
        ((sumCapacityThreshold_eq_of_le_half δ hδ0 hδ).symm ▸ hcond)
    rw [sumRatePhase3Time_def] at hT3
    have hrem_nn := (mul_nonneg_iff_of_pos_left (one_div_pos.2 hsq)).1 hT3
    by_cases hle : srAMax δ ε m ≤ srS δ ε m
    · rw [show srR δ ε m = 0 from Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; linarith
    · dsimp only [srR]; rw [Nat.cast_sub (not_le.1 hle).le]; linarith
  have hn2 : (srN2 δ ε m : ℝ) ≤ sumRatePhase2Time δ ε (m : ℝ) + 29 * srU m := by
    have hle : (srN2 δ ε m : ℝ) ≤ (2 * (srS δ ε m : ℝ) + 3 * srU m) / (1 - δ ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv := div_le_div_of_nonneg_right (show 2 * (srS δ ε m : ℝ) + 3 * srU m ≤
      2 * ((1 - ε) * (m : ℝ) + expectedCountB δ ε (m : ℝ)) + 21 * srU m by linarith) hsq.le
    have heq2 : (2 * ((1 - ε) * (m : ℝ) + expectedCountB δ ε (m : ℝ)) + 21 * srU m) / (1 - δ ^ 2) =
        sumRatePhase2Time δ ε (m : ℝ) + 21 * srU m / (1 - δ ^ 2) := by
      rw [sumRatePhase2Time_def]; ring
    have hrem : 21 * srU m / (1 - δ ^ 2) ≤ 28 * srU m := by rw [div_le_iff₀ hsq]; nlinarith
    linarith
  have hn3 : (srN3 δ ε m : ℝ) ≤ sumRatePhase3Time δ ε (m : ℝ) + 15 * srU m := by
    have hle : (srN3 δ ε m : ℝ) ≤ ((srR δ ε m : ℝ) + 3 * srU m) / (1 - δ ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv := div_le_div_of_nonneg_right (show (srR δ ε m : ℝ) + 3 * srU m ≤
      (expectedCountA δ ε (m : ℝ) - (1 - ε) * (m : ℝ) - expectedCountB δ ε (m : ℝ)) +
        10 * srU m by linarith) hsq.le
    have heq3 : (expectedCountA δ ε (m : ℝ) - (1 - ε) * (m : ℝ) - expectedCountB δ ε (m : ℝ) +
        10 * srU m) / (1 - δ ^ 2) = sumRatePhase3Time δ ε (m : ℝ) + 10 * srU m / (1 - δ ^ 2) := by
      rw [sumRatePhase3Time_def]; ring
    have hrem : 10 * srU m / (1 - δ ^ 2) ≤ 14 * srU m := by rw [div_le_iff₀ hsq]; nlinarith
    linarith
  exact ⟨hn2, hn3⟩

private lemma sr_div_1pδ_ge {δ x : ℝ} {n m : ℕ} (hδ : δ ≤ 1 / 2) (h1pδ : 0 < 1 + δ)
    (hsq : 0 < 1 - δ ^ 2) (hx : 0 ≤ x) (hlb : (x + 3 * srU m) / (1 - δ ^ 2) ≤ (n : ℝ)) :
    (2 / 3 : ℝ) * x + 2 * srU m ≤ (n : ℝ) * (1 - δ) ∧ x + 3 * srU m ≤ (n : ℝ) * (1 - δ ^ 2) := by
  have hmul_sq : x + 3 * srU m ≤ (n : ℝ) * (1 - δ ^ 2) := by rwa [div_le_iff₀ hsq] at hlb
  have hmul_1mδ : (x + 3 * srU m) / (1 + δ) ≤ (n : ℝ) * (1 - δ) := by
    rw [div_le_iff₀ h1pδ]; exact hmul_sq.trans_eq (by ring)
  have h23 : (2 / 3 : ℝ) * (x + 3 * srU m) ≤ (x + 3 * srU m) / (1 + δ) := by
    rw [le_div_iff₀ h1pδ]; nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) ((2 : ℝ) / 3)]
  exact ⟨by linarith, hmul_sq⟩

private lemma srC_bounds (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {m : ℕ} (hm : 8 ≤ m) :
    ((srCAC2 δ ε m : ℝ) ≤ (srN2 δ ε m : ℝ) * (1 - δ) - srU m ∧
      (srCABC2 δ ε m : ℝ) ≤ (srN2 δ ε m : ℝ) * (1 - δ ^ 2) - srU m) ∧
    ((srCAC3 δ ε m : ℝ) ≤ (srN3 δ ε m : ℝ) * (1 - δ) - srU m ∧
      (srCAB3 δ ε m : ℝ) ≤ (srN3 δ ε m : ℝ) * (1 - δ) - srU m ∧
      (srCABC3 δ ε m : ℝ) ≤ (srN3 δ ε m : ℝ) * (1 - δ ^ 2) - srU m) := by
  have h1pδ : 0 < 1 + δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hu4 : 4 ≤ srU m := srU_ge_four hm
  have hq_le : (⌈srU m / 4⌉₊ : ℝ) ≤ srU m / 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hu_le : (⌈srU m⌉₊ : ℝ) ≤ srU m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨h2a, h2b⟩ := sr_div_1pδ_ge hδ h1pδ hsq (by positivity : (0 : ℝ) ≤ 2 * srS δ ε m)
    (show (2 * (srS δ ε m : ℝ) + 3 * srU m) / (1 - δ ^ 2) ≤ (srN2 δ ε m : ℝ) from Nat.le_ceil _)
  obtain ⟨h3a, h3b⟩ := sr_div_1pδ_ge hδ h1pδ hsq (by positivity : (0 : ℝ) ≤ srR δ ε m)
    (show ((srR δ ε m : ℝ) + 3 * srU m) / (1 - δ ^ 2) ≤ (srN3 δ ε m : ℝ) from Nat.le_ceil _)
  have hr1_le : (srR1 δ ε m : ℝ) ≤ (srR δ ε m : ℝ) / 2 + 1 / 2 := by
    have h2 : (2 : ℝ) * srR1 δ ε m ≤ srR δ ε m + 1 := by exact_mod_cast Nat.mul_div_le _ 2
    linarith
  have hr2_le : (srR2 δ ε m : ℝ) ≤ (srR δ ε m : ℝ) / 2 := by
    have h2 : (2 : ℝ) * srR2 δ ε m ≤ srR δ ε m := by
      exact_mod_cast (by dsimp [srR1, srR2]; omega : 2 * srR2 δ ε m ≤ srR δ ε m)
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [srCAC2, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) (srS δ ε m)]
  · simp only [srCABC2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
  · simp only [srCAC3, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) (srR δ ε m)]
  · simp only [srCAB3, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) (srR δ ε m)]
  · simp only [srCABC3, Nat.cast_add]; linarith

private def srErrBound (δ ε : ℝ) (m : ℕ) : ℝ :=
  2 * ((m : ℝ) / (4 * (srU m) ^ 2)) + 3 * ((srN1 δ ε m : ℝ) / (4 * (srU m) ^ 2)) +
  3 * ((srN2 δ ε m : ℝ) / (4 * (srU m) ^ 2)) +
  (4 * (((2 : ℝ) ^ (srS δ ε m) - 1) / (2 : ℝ) ^ (srCAC2 δ ε m)) +
   2 * ((((2 : ℝ) ^ (srS δ ε m) - 1) * ((2 : ℝ) ^ (srS δ ε m) - 1)) /
     (2 : ℝ) ^ (srCABC2 δ ε m))) +
  3 * ((srN3 δ ε m : ℝ) / (4 * (srU m) ^ 2)) +
  (((2 : ℝ) ^ (srR1 δ ε m) - 1) / (2 : ℝ) ^ (srCAC3 δ ε m) +
   ((2 : ℝ) ^ (srR2 δ ε m) - 1) / (2 : ℝ) ^ (srCAB3 δ ε m) +
   2 * ((((2 : ℝ) ^ (srR1 δ ε m) - 1) * ((2 : ℝ) ^ (srR2 δ ε m) - 1)) /
     (2 : ℝ) ^ (srCABC3 δ ε m)) +
   ((2 : ℝ) ^ (srR1 δ ε m) - 1) / (2 : ℝ) ^ (srCAB3 δ ε m) +
   ((2 : ℝ) ^ (srR2 δ ε m) - 1) / (2 : ℝ) ^ (srCAC3 δ ε m))

private lemma tendsto_srErrBound (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcond : sumCapacityThreshold δ ≤ ε) :
    Tendsto (srErrBound δ ε) atTop (nhds 0) := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  let A : ℝ := (1 - δ) / (1 - δ ^ 2) ^ 2 * (1 + δ + ε)
  have hA_pos : 0 < A := mul_pos (div_pos h1mδ (sq_pos_of_pos hsq)) (by linarith)
  have ht_m := tendsto_cheb_rpow (fun m ↦ m) 1 0 zero_le_one le_rfl
    (Eventually.of_forall fun m ↦ by simp)
  have ht_n1 := tendsto_cheb_rpow (srN1 δ ε) (ε / (1 - δ ^ 2)) 5 (div_nonneg hε0 hsq.le)
    (by norm_num) (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have h := srN1_ub δ ε hδ0 hδ hε0 hm; rw [sumRatePhase1Time_def] at h
      linarith [show ε / (1 - δ ^ 2) * (m : ℝ) = ε * (m : ℝ) / (1 - δ ^ 2) by ring])
  have ht_n2 := tendsto_cheb_rpow (srN2 δ ε)
    (2 / (1 - δ ^ 2) * ((1 - ε) + δ * (1 - δ) / (1 - δ ^ 2) * ε)) 29 (by positivity)
    (by norm_num) (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have h := (srSchedule_bounds δ ε hδ0 hδ hε0 hε1 hcond hm).1
      rw [sumRatePhase2Time_def, expectedCountB_def] at h
      have hm' : 2 / (1 - δ ^ 2) * ((1 - ε) + δ * (1 - δ) / (1 - δ ^ 2) * ε) * (m : ℝ) =
          2 / (1 - δ ^ 2) * ((1 - ε) * (m : ℝ) + δ * (1 - δ) / (1 - δ ^ 2) * (ε * (m : ℝ))) := by
        ring
      linarith)
  have ht_n3 := tendsto_cheb_rpow (srN3 δ ε) A 15 hA_pos.le (by norm_num) (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have h := (srSchedule_bounds δ ε hδ0 hδ hε0 hε1 hcond hm).2
      have h1 : 0 ≤ sumRatePhase1Time δ ε (m : ℝ) := by rw [sumRatePhase1Time_def]; positivity
      have h2 : 0 ≤ sumRatePhase2Time δ ε (m : ℝ) := by
        rw [sumRatePhase2Time_def, expectedCountB_def]
        have : 0 ≤ 1 - ε := sub_nonneg.2 hε1; positivity
      have htot := sumRateTotalTime_eq δ ε (m : ℝ) hsq.ne'
      rw [sumRateTotalTime_def] at htot; dsimp only [A] at htot ⊢; linarith)
  have ht_e21 := tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin (srS δ ε) (srCAC2 δ ε)
    (by norm_num : (0 : ℝ) < 1 / 4) (Eventually.of_forall fun m ↦ by
      simp only [srCAC2, Nat.cast_add]; linarith [Nat.le_ceil (srU m / 4)])
  have ht_e23 := tendsto_two_pow_prod_div_two_pow_of_rpow_margin (srS δ ε) (srS δ ε)
    (srCABC2 δ ε) one_pos (Eventually.of_forall fun m ↦ by
      simp only [srCABC2, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]; linarith [Nat.le_ceil (srU m)])
  have ht_e31 := tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin (srR1 δ ε) (srCAC3 δ ε)
    (by norm_num : (0 : ℝ) < 1 / 4) (Eventually.of_forall fun m ↦ by
      simp only [srCAC3, Nat.cast_add]; linarith [Nat.le_ceil (srU m / 4)])
  have ht_e32 := tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin (srR2 δ ε) (srCAB3 δ ε)
    (by norm_num : (0 : ℝ) < 1 / 4) (Eventually.of_forall fun m ↦ by
      simp only [srCAB3, Nat.cast_add]; linarith [Nat.le_ceil (srU m / 4)])
  have ht_e33 := tendsto_two_pow_prod_div_two_pow_of_rpow_margin (srR1 δ ε) (srR2 δ ε)
    (srCABC3 δ ε) one_pos (Eventually.of_forall fun m ↦ by
      have hsum : (srR1 δ ε m : ℝ) + (srR2 δ ε m : ℝ) = (srR δ ε m : ℝ) := by
        exact_mod_cast (by dsimp [srR1, srR2]; omega : srR1 δ ε m + srR2 δ ε m = srR δ ε m)
      simp only [srCABC3, Nat.cast_add]; linarith [Nat.le_ceil (srU m)])
  have ht_e34 := tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin (srR1 δ ε) (srCAB3 δ ε)
    (by norm_num : (0 : ℝ) < 1 / 4) (Eventually.of_forall fun m ↦ by
      have hr12 : (srR1 δ ε m : ℝ) ≤ (srR2 δ ε m : ℝ) + 1 := by
        exact_mod_cast (by dsimp [srR1, srR2]; omega : srR1 δ ε m ≤ srR2 δ ε m + 1)
      simp only [srCAB3, Nat.cast_add]; linarith [Nat.le_ceil (srU m / 4)])
  have ht_e35 := tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin (srR2 δ ε) (srCAC3 δ ε)
    (by norm_num : (0 : ℝ) < 1 / 4) (Eventually.of_forall fun m ↦ by
      have hr21 : (srR2 δ ε m : ℝ) ≤ (srR1 δ ε m : ℝ) := by
        exact_mod_cast (by dsimp [srR1, srR2]; omega : srR2 δ ε m ≤ srR1 δ ε m)
      simp only [srCAC3, Nat.cast_add]; linarith [Nat.le_ceil (srU m / 4)])
  have h2block := (ht_e21.const_mul 4).add (ht_e23.const_mul 2)
  have h3block := (((ht_e31.add ht_e32).add (ht_e33.const_mul 2)).add ht_e34).add ht_e35
  have htot := (((((ht_m.const_mul 2).add (ht_n1.const_mul 3)).add
    (ht_n2.const_mul 3)).add h2block).add (ht_n3.const_mul 3)).add h3block
  rw [show (2 : ℝ) * 0 + 3 * 0 + 3 * 0 + (4 * 0 + 2 * 0) + 3 * 0 +
      (0 + 0 + 2 * 0 + 0 + 0) = 0 by norm_num] at htot
  exact htot.congr fun m ↦ by dsimp only [srErrBound]

/-- **Theorem 2, Part 1 (Case $0 \le \delta \le 1/2$)**: whenever $0 \le \delta \le 1/2$ and
$\mathrm{sumCapacityThreshold}\,\delta \le \epsilon \le 1$, the symmetric maximum sum-rate point
`maxSumRatePoint δ ε` lies in the operational capacity region `capacityRegion` under
`fourTopologyPMF`. -/
theorem maxSumRatePoint_mem_capacityRegion (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcond : sumCapacityThreshold δ ≤ ε) :
    maxSumRatePoint δ ε ∈
      capacityRegion (fourTopologyPMF δ hδ0 (by linarith)) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) := by
  classical
  have hδ1 : δ ≤ 1 := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  let P_G := fourTopologyPMF δ hδ0 hδ1
  let A : ℝ := (1 - δ) / (1 - δ ^ 2) ^ 2 * (1 + δ + ε)
  have hA_pos : 0 < A := mul_pos (div_pos h1mδ (sq_pos_of_pos hsq)) (by linarith)
  have hA_inv : 1 / A = maxSumRateCoord δ ε := by
    dsimp [A]; rw [maxSumRateCoord_def]
    field_simp [h1mδ.ne', h1pδ.ne', hsq.ne', (show 1 + δ + ε ≠ 0 by linarith)]; ring
  let N (m : ℕ) : ℕ := ⌈A * (m : ℝ) + 50 * srU m⌉₊
  have htot_le : ∀ m, 1 ≤ m → srN1 δ ε m + srN2 δ ε m + srN3 δ ε m ≤ N m := fun m hm ↦ by
    obtain ⟨hn2, hn3⟩ := srSchedule_bounds δ ε hδ0 hδ hε0 hε1 hcond hm
    have hsum : (srN1 δ ε m : ℝ) + (srN2 δ ε m : ℝ) + (srN3 δ ε m : ℝ) ≤
        sumRateTotalTime δ ε (m : ℝ) + 49 * srU m := by
      rw [sumRateTotalTime_def]; linarith [srN1_ub δ ε hδ0 hδ hε0 hm]
    have hAeq := sumRateTotalTime_eq δ ε (m : ℝ) hsq.ne'
    have hle : ((srN1 δ ε m + srN2 δ ε m + srN3 δ ε m : ℕ) : ℝ) ≤ A * (m : ℝ) + 50 * srU m := by
      push_cast; linarith [Real.rpow_nonneg (Nat.cast_nonneg m) ((2 : ℝ) / 3)]
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hmem := mem_capacityRegion_ceil_subseq P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
    hA_pos (by norm_num : (0 : ℝ) ≤ 50) (srErrBound δ ε)
    (tendsto_srErrBound δ ε hδ0 hδ hε0 hε1 hcond) fun k ↦ by
    let m := k + 8
    have hm8 : 8 ≤ m := Nat.le_add_left 8 k
    have hm1 : 1 ≤ m := by omega
    have hu_pos : 0 < srU m := lt_of_lt_of_le zero_lt_one (srU_ge_one hm1)
    obtain ⟨⟨hcAC2, hcABC2⟩, ⟨hcAC3, hcAB3, hcABC3⟩⟩ := srC_bounds δ ε hδ0 hδ hm8
    rcases exists_mac_matrices_error_le (N := srN1 δ ε m + srN2 δ ε m + srN3 δ ε m)
        (m := fun _ ↦ m) (srCAC2 δ ε m) (srCAC2 δ ε m) (srCABC2 δ ε m) δ hδ0 hδ1
        (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
        (stage2Emb (srN1 δ ε m) (srN2 δ ε m) (srN3 δ ε m)) hu_pos hcAC2 hcAC2 hcABC2 with
      ⟨A₂₀, A₂₁, hA2⟩
    rcases exists_mac_matrices_error_le (N := srN1 δ ε m + srN2 δ ε m + srN3 δ ε m)
        (m := fun _ ↦ m) (srCAC3 δ ε m) (srCAB3 δ ε m) (srCABC3 δ ε m) δ hδ0 hδ1
        (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
        (stage3Emb (srN1 δ ε m) (srN2 δ ε m) (srN3 δ ε m)) hu_pos hcAC3 hcAB3 hcABC3 with
      ⟨A₃₀, A₃₁, hA3⟩
    let rawCode := threeStageCode (srN1 δ ε m) (srN2 δ ε m) (srN3 δ ε m)
      (srEnc1 m (srK1 ε m) (srN1 δ ε m))
      (srEnc2 m (srK1 ε m) (srN1 δ ε m) (srKC ε m) (srKB δ ε m) (srN2 δ ε m) A₂₀ A₂₁)
      (srEnc3 m (srK1 ε m) (srN1 δ ε m) (srKC ε m) (srKB δ ε m) (srN2 δ ε m)
        (srR1 δ ε m) (srR2 δ ε m) (srN3 δ ε m) A₃₀ A₃₁)
      (srDec' m (srK1 ε m) (srN1 δ ε m) (srKC ε m) (srKB δ ε m) (srN2 δ ε m)
        (srR1 δ ε m) (srR2 δ ε m) (srN3 δ ε m) A₂₀ A₂₁ A₃₀ A₃₁)
    refine ⟨padToCode (htot_le m hm1) rawCode, fun i ↦ ?_⟩
    rw [decodingErrorProb_padToCode]
    let e1 := stage1Emb (srN1 δ ε m) (srN2 δ ε m) (srN3 δ ε m)
    let e2 := stage2Emb (srN1 δ ε m) (srN2 δ ε m) (srN3 δ ε m)
    let e3 := stage3Emb (srN1 δ ε m) (srN2 δ ε m) (srN3 δ ε m)
    let Bad₁ : CodeSample (srN1 δ ε m + srN2 δ ε m + srN3 δ ε m) (fun _ ↦ m) → Prop := fun ω ↦
      ¬ (∀ t : Fin (srN1 δ ε m), (ω.2.2 ∘ e1) t = topologyA ∨ (ω.2.2 ∘ e1) t = topologyB ∨
          (ω.2.2 ∘ e1) t = topologyC ∨ (ω.2.2 ∘ e1) t = topologyD) ∨
      (srK1 ε m < (uncachedIndices (ω.2.1 i)).length ∨
        srKC ε m < (cachedIndices (ω.2.1 i)).length) ∨
      (totalNonD (ω.2.2 ∘ e1) < srK1 ε m ∨
        srKB δ ε m < phase1StateCount (ω.2.2 ∘ e1) (srK1 ε m) topologyB ∨
        srAMax δ ε m < phase1StateCount (ω.2.2 ∘ e1) (srK1 ε m) topologyA)
    let Bad₂ : CodeSample (srN1 δ ε m + srN2 δ ε m + srN3 δ ε m) (fun _ ↦ m) → Prop := fun ω ↦
      ¬ Function.Injective (macEval A₂₀ A₂₁ (ω.2.2 ∘ e2) i)
    let Bad₃ : CodeSample (srN1 δ ε m + srN2 δ ε m + srN3 δ ε m) (fun _ ↦ m) → Prop := fun ω ↦
      ¬ Function.Injective (macEval A₃₀ A₃₁ (ω.2.2 ∘ e3) i)
    have hr_le : srAMax δ ε m ≤ srS δ ε m + srR1 δ ε m + srR2 δ ε m := by
      dsimp only [srR1, srR2, srR]; omega
    have hBad : ∀ ω, rawCode.decodedMsg ω i ≠ ω.1 i → Bad₁ ω ∨ Bad₂ ω ∨ Bad₃ ω := by
      intro ω hne; by_contra hnone; dsimp only [Bad₁, Bad₂, Bad₃] at hnone; push Not at hnone
      rcases hnone with ⟨⟨hSupp, ⟨hU, hC⟩, ⟨hND, hB, hA⟩⟩, hinj2, hinj3⟩
      apply hne; rw [decodedMsg_threeStageCode]
      refine srDec_eq A₂₀ A₂₁ A₃₀ A₃₁ ω i hSupp hU hC hND hB (hA.trans hr_le) hinj2 hinj3
        (stage1RxTrajectory_phase1Encode (fun _ w e ↦ phase1UncachedVec w e (srK1 ε m)) _ _ _ _)
        (funext fun t ↦ ?_) (funext fun t ↦ ?_)
      · rw [stage2RxTrajectory_apply, macEval]
        congr 1; funext j; fin_cases j <;> simp [srEnc2, sumRateStage2Vec]
      · rw [stage3RxTrajectory_apply, macEval]
        congr 1; funext j; fin_cases j <;> simp [srEnc3]
    have h3 := decodingErrorProb_threeStageCode_le _ _ _ _ _ _ _ P_G (fun _ ↦ ε) (fun _ ↦ hε0)
      (fun _ ↦ hε1) i Bad₁ Bad₂ Bad₃ hBad
    have hn1_c : (srK1 ε m : ℝ) ≤ (srN1 δ ε m : ℝ) * (1 - δ ^ 2) - srU m := by
      have hc : ((srK1 ε m : ℝ) + srU m) / (1 - δ ^ 2) ≤ (srN1 δ ε m : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hsq] at hc; linarith
    have hBad1 := prob_sumRate_phase1_bad_le m (srK1 ε m) (srN1 δ ε m) (srKC ε m)
      (srKB δ ε m) (srAMax δ ε m) (srN2 δ ε m) (srN3 δ ε m) δ ε (srU m) hδ0 hδ1 hε0 hε1
      hu_pos (Nat.le_ceil _) (Nat.le_ceil _) hn1_c (Nat.le_ceil _) (Nat.le_ceil _) i
    refine h3.trans ((add_le_add (add_le_add hBad1 (hA2 i)) (hA3 i)).trans_eq ?_)
    dsimp only [srErrBound, srS]; ring
  simpa [maxSumRatePoint_def, hA_inv] using hmem

/-- Operational achievability at the noiseless benchmark $\delta = 0, \epsilon = 1/2$:
`maxSumRatePoint 0 (1 / 2) = (2 / 3, 2 / 3)` belongs to `capacityRegion`. -/
theorem maxSumRatePoint_mem_capacityRegion_zero_delta_half_eps :
    maxSumRatePoint 0 (1 / 2) ∈
      capacityRegion (fourTopologyPMF 0 le_rfl zero_le_one) (fun _ ↦ 1 / 2)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) :=
  maxSumRatePoint_mem_capacityRegion 0 (1 / 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by rw [sumCapacityThreshold_eq_of_le_half 0 le_rfl (by norm_num)]; norm_num)

end SumRateCase1

/-! ### Section 4: Case 2 — Operational Sum-Capacity Achievability at $\epsilon = 1$
($0 \le \delta < 1$) -/

section NoCacheCase2

private def ncMacEval {N kB kA : ℕ}
    (A₁ : Fin N → Fin kB → ZMod 2) (B₁ : Fin N → Fin kA → ZMod 2)
    (A₂ : Fin N → Fin kB → ZMod 2) (B₂ : Fin N → Fin kA → ZMod 2)
    (G : Fin N → ChannelState) (i : Fin 2)
    (v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2)) : Fin N → ZMod 2 :=
  fun t ↦
    if i = 0 then
      G t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t) + G t 0 1 * matVecMul B₂ (-v.2) t
    else
      G t 1 1 * (matVecMul A₂ v.1 t + matVecMul B₂ v.2 t) + G t 1 0 * matVecMul B₁ (-v.2) t

private def ncEnc2 (m n₁ kB kA n₂ : ℕ) (A₁ : Fin n₂ → Fin kB → ZMod 2)
    (B₁ : Fin n₂ → Fin kA → ZMod 2) (A₂ : Fin n₂ → Fin kB → ZMod 2)
    (B₂ : Fin n₂ → Fin kA → ZMod 2) (i : Fin 2) (t : Fin n₂) (w e : Fin m → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (_ : Fin t.val → ChannelState) : ZMod 2 :=
  let bVec := takePad (k := kB) (phase1StateBits G₁ m (phase1UncachedVec w e m) topologyB) 0
  let aVec := takePad (k := kA) (phase1StateBits G₁ m (phase1UncachedVec w e m) topologyA) 0
  if i = 0 then matVecMul A₁ bVec t + matVecMul B₁ aVec t
  else matVecMul A₂ bVec t + matVecMul B₂ aVec t

private def ncDec (m n₁ kB kA n₂ : ℕ) (A₁ : Fin n₂ → Fin kB → ZMod 2)
    (B₁ : Fin n₂ → Fin kA → ZMod 2) (A₂ : Fin n₂ → Fin kB → ZMod 2)
    (B₂ : Fin n₂ → Fin kA → ZMod 2) (i : Fin 2) (Y₁ : Fin n₁ → ZMod 2)
    (Y₂ : Fin n₂ → ZMod 2) (_ : Fin 0 → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (G₂ : Fin n₂ → ChannelState) (_ : Fin 0 → ChannelState)
    (_ : Fin m → Option (ZMod 2)) (e : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  let bOther := takePad (k := kB) (rxPhase1StateBits G₁ Y₁ m topologyB) 0
  let rxA := takePad (k := kA) (rxPhase1StateBits G₁ Y₁ m topologyA) 0
  let yHat : Fin n₂ → ZMod 2 := fun t ↦
    Y₂ t - G₂ t i (otherUser i) *
      (if i = 0 then matVecMul A₂ bOther t + matVecMul B₂ rxA t
        else matVecMul A₁ bOther t + matVecMul B₁ rxA t)
  let dec := Function.invFun (ncMacEval A₁ B₁ A₂ B₂ G₂ i) yHat
  reconstructFullMsg e
    (List.ofFn (reconstructPhase1Vec G₁ m (List.ofFn dec.2) (List.ofFn dec.1)
      (rxPhase1StateBits G₁ Y₁ m topologyC))) []

private lemma ncDec_eq {m n₁ kB kA n₂ : ℕ}
    (A₁ : Fin n₂ → Fin kB → ZMod 2) (B₁ : Fin n₂ → Fin kA → ZMod 2)
    (A₂ : Fin n₂ → Fin kB → ZMod 2) (B₂ : Fin n₂ → Fin kA → ZMod 2)
    (ω : CodeSample (n₁ + n₂ + 0) (fun _ ↦ m)) (i : Fin 2)
    {Y₁ : Fin n₁ → ZMod 2} {Y₂ : Fin n₂ → ZMod 2} {Y₃ : Fin 0 → ZMod 2}
    (hSupp : ∀ t : Fin n₁,
      (ω.2.2 ∘ stage1Emb n₁ n₂ 0) t = topologyA ∨ (ω.2.2 ∘ stage1Emb n₁ n₂ 0) t = topologyB ∨
      (ω.2.2 ∘ stage1Emb n₁ n₂ 0) t = topologyC ∨ (ω.2.2 ∘ stage1Emb n₁ n₂ 0) t = topologyD)
    (hNoCache : (cachedIndices (ω.2.1 i)).length = 0)
    (hND : m ≤ totalNonD (ω.2.2 ∘ stage1Emb n₁ n₂ 0))
    (hB : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ 0) m topologyB ≤ kB)
    (hA : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ 0) m topologyA ≤ kA)
    (hinj : Function.Injective (ncMacEval A₁ B₁ A₂ B₂ (ω.2.2 ∘ stage2Emb n₁ n₂ 0) i))
    (hY1 : Y₁ = stage1RxTrajectory n₁
      (fun j t _ _ hist ↦ phase1Encode n₁ m (phase1UncachedVec (ω.1 j) (ω.2.1 j) m) t hist)
      ω.1 ω.2.1 (ω.2.2 ∘ stage1Emb n₁ n₂ 0) i)
    (hY2 : Y₂ = stage2RxTrajectory n₁ n₂ (ncEnc2 m n₁ kB kA n₂ A₁ B₁ A₂ B₂) ω.1 ω.2.1
      (ω.2.2 ∘ stage1Emb n₁ n₂ 0) (ω.2.2 ∘ stage2Emb n₁ n₂ 0) i) :
    ncDec m n₁ kB kA n₂ A₁ B₁ A₂ B₂ i Y₁ Y₂ Y₃
      (ω.2.2 ∘ stage1Emb n₁ n₂ 0) (ω.2.2 ∘ stage2Emb n₁ n₂ 0)
      (ω.2.2 ∘ stage3Emb n₁ n₂ 0) (cacheSideInfo ω (otherUser i)) (ω.2.1 i) = ω.1 i := by
  let G₁ := ω.2.2 ∘ stage1Emb n₁ n₂ 0
  let G₂ := ω.2.2 ∘ stage2Emb n₁ n₂ 0
  let u : Fin 2 → Fin m → ZMod 2 := fun j ↦ phase1UncachedVec (ω.1 j) (ω.2.1 j) m
  let Bv : Fin 2 → Fin kB → ZMod 2 := fun j ↦ takePad (phase1StateBits G₁ m (u j) topologyB) 0
  let Av : Fin 2 → Fin kA → ZMod 2 := fun j ↦ takePad (phase1StateBits G₁ m (u j) topologyA) 0
  have hlenA : (phase1StateBits G₁ m (u 0) topologyA).length =
      (phase1StateBits G₁ m (u 1) topologyA).length := by simp
  dsimp only [ncDec]
  rw [hY1, rxPhase1StateBits_topologyC u, rxPhase1StateBits_topologyB u,
    rxPhase1StateBits_topologyA u, takePad_zipWith_add hlenA 0]
  have hyHat : (fun t ↦ Y₂ t - G₂ t i (otherUser i) *
      (if i = 0 then matVecMul A₂ (Bv (otherUser i)) t + matVecMul B₂ (Av 0 + Av 1) t
        else matVecMul A₁ (Bv (otherUser i)) t + matVecMul B₁ (Av 0 + Av 1) t)) =
      ncMacEval A₁ B₁ A₂ B₂ G₂ i (Bv i, Av i) := by
    funext t; rw [hY2, stage2RxTrajectory_apply, receivedSignal_def, ncMacEval]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, otherUser_zero, h10, ncEnc2]
      change G₂ t 0 0 * (matVecMul A₁ (Bv 0) t + matVecMul B₁ (Av 0) t) +
          G₂ t 0 1 * (matVecMul A₂ (Bv 1) t + matVecMul B₂ (Av 1) t) -
          G₂ t 0 1 * (matVecMul A₂ (Bv 1) t + matVecMul B₂ (Av 0 + Av 1) t) = _
      rw [show ∀ a b c d e : ZMod 2, a + b * (c + d) - b * (c + e) = a + b * (d - e) from
        fun _ _ _ _ _ ↦ by ring, matVecMul_sub_add]
    · simp only [Fin.mk_one, h10, ↓reduceIte, otherUser_one, ncEnc2]
      change G₂ t 1 1 * (matVecMul A₂ (Bv 1) t + matVecMul B₂ (Av 1) t) +
          G₂ t 1 0 * (matVecMul A₁ (Bv 0) t + matVecMul B₁ (Av 0) t) -
          G₂ t 1 0 * (matVecMul A₁ (Bv 0) t + matVecMul B₁ (Av 0 + Av 1) t) = _
      rw [add_comm (Av 0) (Av 1),
        show ∀ a b c d e : ZMod 2, a + b * (c + d) - b * (c + e) = a + b * (d - e) from
          fun _ _ _ _ _ ↦ by ring, matVecMul_sub_add]
  change reconstructFullMsg (ω.2.1 i) (List.ofFn (reconstructPhase1Vec G₁ m
    (List.ofFn (Function.invFun (ncMacEval A₁ B₁ A₂ B₂ G₂ i) _).2)
    (List.ofFn (Function.invFun (ncMacEval A₁ B₁ A₂ B₂ G₂ i) _).1)
    (phase1StateBits G₁ m (u i) topologyC))) [] = ω.1 i
  rw [hyHat, Function.leftInverse_invFun hinj _]
  have huHat : reconstructPhase1Vec G₁ m (List.ofFn (Av i)) (List.ofFn (Bv i))
      (phase1StateBits G₁ m (u i) topologyC) = u i := by
    refine reconstructPhase1Vec_eq hND hSupp ?_ ?_ ?_
    · dsimp only [Av]
      simpa only [length_phase1StateBits] using take_ofFn_takePad_zero
        (L := phase1StateBits G₁ m (u i) topologyA) (by simpa using hA)
    · dsimp only [Bv]
      simpa only [length_phase1StateBits] using take_ofFn_takePad_zero
        (L := phase1StateBits G₁ m (u i) topologyB) (by simpa using hB)
    · rw [← length_phase1StateBits G₁ m (u i) topologyC, List.take_length]
  rw [huHat]
  have hU : (uncachedIndices (ω.2.1 i)).length ≤ m := by
    have := length_uncachedIndices_add_cachedIndices (ω.2.1 i); dsimp only at this; omega
  refine reconstructFullMsg_eq (ω.2.1 i) (ω.1 i)
    (take_ofFn_phase1UncachedVec (ω.1 i) (ω.2.1 i) hU) ?_
  rw [hNoCache, List.take_zero]
  symm; rw [List.map_eq_nil_iff, List.eq_nil_iff_length_eq_zero]; exact hNoCache

private lemma exists_ncMac_matrices_error_le {N n kB kA : ℕ} {m : Fin 2 → ℕ}
    (cAC cAB cABC : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (emb : Fin n ↪ Fin N) {t_dev : ℝ} (ht : 0 < t_dev)
    (hcAC : (cAC : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev)
    (hcAB : (cAB : ℝ) ≤ (n : ℝ) * (1 - δ) - t_dev)
    (hcABC : (cABC : ℝ) ≤ (n : ℝ) * (1 - δ ^ 2) - t_dev) :
    ∃ (A₁ : Fin n → Fin kB → ZMod 2) (B₁ : Fin n → Fin kA → ZMod 2)
      (A₂ : Fin n → Fin kB → ZMod 2) (B₂ : Fin n → Fin kA → ZMod 2),
      ∀ i : Fin 2,
        (∑ ω : CodeSample N m with ¬ Function.Injective (ncMacEval A₁ B₁ A₂ B₂ (ω.2.2 ∘ emb) i),
          (codeJointPMF (fourTopologyPMF δ hδ0 hδ1) ε hε0 hε1 N m ω).toReal) ≤
        3 * ((n : ℝ) / (4 * t_dev ^ 2)) +
        (((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAC +
         (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC +
         ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAB +
         (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC) := by
  classical
  rcases exists_linearNoCacheMACCode n kB kA cAC cAB cABC δ hδ0 hδ1 with
    ⟨A₁, B₁, A₂, B₂, hMat⟩
  let P_mat : (Fin n → ChannelState) → Prop := fun G ↦
    ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
        fun t : Fin n ↦
          G t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t) +
          G t 0 1 * matVecMul B₂ (-v.2) t) ∨
    ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
        fun t : Fin n ↦
          G t 1 1 * (matVecMul A₂ v.1 t + matVecMul B₂ v.2 t) +
          G t 1 0 * matVecMul B₁ (-v.2) t)
  refine ⟨A₁, B₁, A₂, B₂, fun i ↦ (prob_channel_counts_or_mat_le cAC cAB cABC δ hδ0 hδ1
    ε hε0 hε1 emb ht hcAC hcAB hcABC
    (fun ω ↦ ¬ Function.Injective (ncMacEval A₁ B₁ A₂ B₂ (ω.2.2 ∘ emb) i)) P_mat
    fun ω hni _ _ _ ↦ ?_).trans (add_le_add le_rfl hMat)⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i
  · exact Or.inl fun hinj ↦ hni fun u v huv ↦ hinj <| funext fun t ↦ by
      have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      simpa only [ncMacEval, h0, ↓reduceIte] using congrFun huv t
  · exact Or.inr fun hinj ↦ hni fun u v huv ↦ hinj <| funext fun t ↦ by
      have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      simpa only [ncMacEval, h1, h10, ↓reduceIte] using congrFun huv t

private def ncN1 (δ : ℝ) (m : ℕ) : ℕ := ⌈((m : ℝ) + srU m) / (1 - δ ^ 2)⌉₊
private def ncKB (δ : ℝ) (m : ℕ) : ℕ := ⌈(ncN1 δ m : ℝ) * (δ * (1 - δ)) + srU m⌉₊
private def ncKA (δ : ℝ) (m : ℕ) : ℕ := ⌈(ncN1 δ m : ℝ) * (1 - δ) ^ 2 + srU m⌉₊
private def ncN2 (δ : ℝ) (m : ℕ) : ℕ :=
  max ⌈((ncKB δ m : ℝ) + 2 * srU m) / (1 - δ)⌉₊
    ⌈((ncKB δ m : ℝ) + (ncKA δ m : ℝ) + 3 * srU m) / (1 - δ ^ 2)⌉₊
private def ncCAC (δ : ℝ) (m : ℕ) : ℕ := ncKB δ m + ⌈srU m / 2⌉₊
private def ncCABC (δ : ℝ) (m : ℕ) : ℕ := ncKB δ m + ncKA δ m + ⌈srU m⌉₊

private lemma ncSchedule_bounds (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {m : ℕ} (hm : 1 ≤ m) :
    let CB := 2 / (1 - δ ^ 2) + 2
    let A₂ := max (δ / (1 - δ ^ 2)) (1 / ((1 + δ) * (1 - δ ^ 2)))
    let C₂ := max ((CB + 2) / (1 - δ) + 1) ((2 * CB + 3) / (1 - δ ^ 2) + 1)
    (ncN1 δ m : ℝ) ≤ (1 / (1 - δ ^ 2)) * (m : ℝ) + (2 / (1 - δ ^ 2)) * srU m ∧
    (ncN2 δ m : ℝ) ≤ A₂ * (m : ℝ) + C₂ * srU m := by
  intro CB A₂ C₂
  have h1mδ : 0 < 1 - δ := sub_pos.2 hδ1
  have h1pδ : 0 < 1 + δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hu1 : 1 ≤ srU m := srU_ge_one hm
  have h1_inv : 1 ≤ 1 / (1 - δ ^ 2) := (one_le_div hsq).2 (by nlinarith)
  have hfac : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
  have hn1 : (ncN1 δ m : ℝ) ≤ (1 / (1 - δ ^ 2)) * (m : ℝ) + (2 / (1 - δ ^ 2)) * srU m := by
    have hle : (ncN1 δ m : ℝ) ≤ ((m : ℝ) + srU m) / (1 - δ ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : (1 : ℝ) ≤ (1 / (1 - δ ^ 2)) * srU m := by nlinarith
    have h2 : (2 / (1 - δ ^ 2)) * srU m =
        (1 / (1 - δ ^ 2)) * srU m + (1 / (1 - δ ^ 2)) * srU m := by ring
    have hsplit : ((m : ℝ) + srU m) / (1 - δ ^ 2) + 1 =
        (1 / (1 - δ ^ 2)) * (m : ℝ) + (1 / (1 - δ ^ 2)) * srU m + 1 := by ring
    linarith
  have hkB : (ncKB δ m : ℝ) ≤ (δ / (1 + δ)) * (m : ℝ) + CB * srU m := by
    have hle : (ncKB δ m : ℝ) ≤ (ncN1 δ m : ℝ) * (δ * (1 - δ)) + srU m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hm1 := mul_le_mul_of_nonneg_right hn1 (mul_nonneg hδ0 h1mδ.le)
    rw [add_mul] at hm1
    have hcoeff : 1 / (1 - δ ^ 2) * (m : ℝ) * (δ * (1 - δ)) = (δ / (1 + δ)) * (m : ℝ) := by
      rw [hfac]; field_simp [h1mδ.ne', h1pδ.ne']
    have hrem : 2 / (1 - δ ^ 2) * srU m * (δ * (1 - δ)) ≤ 2 / (1 - δ ^ 2) * srU m :=
      mul_le_of_le_one_right (by positivity) (by nlinarith)
    dsimp only [CB]; linarith
  have hkA : (ncKA δ m : ℝ) ≤ ((1 - δ) / (1 + δ)) * (m : ℝ) + CB * srU m := by
    have hle : (ncKA δ m : ℝ) ≤ (ncN1 δ m : ℝ) * (1 - δ) ^ 2 + srU m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hm1 := mul_le_mul_of_nonneg_right hn1 (sq_nonneg (1 - δ))
    rw [add_mul] at hm1
    have hcoeff : 1 / (1 - δ ^ 2) * (m : ℝ) * (1 - δ) ^ 2 = ((1 - δ) / (1 + δ)) * (m : ℝ) := by
      rw [hfac]; field_simp [h1mδ.ne', h1pδ.ne']
    have hrem : 2 / (1 - δ ^ 2) * srU m * (1 - δ) ^ 2 ≤ 2 / (1 - δ ^ 2) * srU m :=
      mul_le_of_le_one_right (by positivity) (by nlinarith)
    dsimp only [CB]; linarith
  have hn2_1 : (⌈((ncKB δ m : ℝ) + 2 * srU m) / (1 - δ)⌉₊ : ℝ) ≤ A₂ * (m : ℝ) + C₂ * srU m := by
    have hle : (⌈((ncKB δ m : ℝ) + 2 * srU m) / (1 - δ)⌉₊ : ℝ) ≤
        ((ncKB δ m : ℝ) + 2 * srU m) / (1 - δ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv := div_le_div_of_nonneg_right
      (show (ncKB δ m : ℝ) + 2 * srU m ≤ (δ / (1 + δ)) * (m : ℝ) + (CB + 2) * srU m by linarith)
      h1mδ.le
    have heq : ((δ / (1 + δ)) * (m : ℝ) + (CB + 2) * srU m) / (1 - δ) =
        (δ / (1 - δ ^ 2)) * (m : ℝ) + ((CB + 2) / (1 - δ)) * srU m := by
      rw [hfac]; field_simp [h1mδ.ne', h1pδ.ne']
    have hA := mul_le_mul_of_nonneg_right (le_max_left (δ / (1 - δ ^ 2))
      (1 / ((1 + δ) * (1 - δ ^ 2)))) (Nat.cast_nonneg m)
    have hC := mul_le_mul_of_nonneg_right (le_max_left ((CB + 2) / (1 - δ) + 1)
      ((2 * CB + 3) / (1 - δ ^ 2) + 1)) (by positivity : 0 ≤ srU m)
    dsimp only [A₂, C₂] at *; linarith
  have hn2_2 : (⌈((ncKB δ m : ℝ) + (ncKA δ m : ℝ) + 3 * srU m) / (1 - δ ^ 2)⌉₊ : ℝ) ≤
      A₂ * (m : ℝ) + C₂ * srU m := by
    have hle : (⌈((ncKB δ m : ℝ) + (ncKA δ m : ℝ) + 3 * srU m) / (1 - δ ^ 2)⌉₊ : ℝ) ≤
        ((ncKB δ m : ℝ) + (ncKA δ m : ℝ) + 3 * srU m) / (1 - δ ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsum : (ncKB δ m : ℝ) + (ncKA δ m : ℝ) + 3 * srU m ≤
        (1 / (1 + δ)) * (m : ℝ) + (2 * CB + 3) * srU m := by
      have heq : (δ / (1 + δ)) * (m : ℝ) + ((1 - δ) / (1 + δ)) * (m : ℝ) =
          (1 / (1 + δ)) * (m : ℝ) := by field_simp [h1pδ.ne']; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hsum hsq.le
    have heq : ((1 / (1 + δ)) * (m : ℝ) + (2 * CB + 3) * srU m) / (1 - δ ^ 2) =
        (1 / ((1 + δ) * (1 - δ ^ 2))) * (m : ℝ) + ((2 * CB + 3) / (1 - δ ^ 2)) * srU m := by
      field_simp [h1pδ.ne', hsq.ne']
    have hA := mul_le_mul_of_nonneg_right (le_max_right (δ / (1 - δ ^ 2))
      (1 / ((1 + δ) * (1 - δ ^ 2)))) (Nat.cast_nonneg m)
    have hC := mul_le_mul_of_nonneg_right (le_max_right ((CB + 2) / (1 - δ) + 1)
      ((2 * CB + 3) / (1 - δ ^ 2) + 1)) (by positivity : 0 ≤ srU m)
    dsimp only [A₂, C₂] at *; linarith
  refine ⟨hn1, ?_⟩; simp only [ncN2, Nat.cast_max]; exact max_le hn2_1 hn2_2

private def ncErrBound (δ : ℝ) (m : ℕ) : ℝ :=
  3 * ((ncN1 δ m : ℝ) / (4 * (srU m) ^ 2)) + 3 * ((ncN2 δ m : ℝ) / (4 * (srU m) ^ 2)) +
  (2 * (((2 : ℝ) ^ (ncKB δ m) - 1) / (2 : ℝ) ^ (ncCAC δ m)) +
   2 * ((2 : ℝ) ^ (ncKB δ m) * ((2 : ℝ) ^ (ncKA δ m) - 1) / (2 : ℝ) ^ (ncCABC δ m)))

private lemma tendsto_ncErrBound (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Tendsto (ncErrBound δ) atTop (nhds 0) := by
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have h1mδ : 0 < 1 - δ := sub_pos.2 hδ1
  let CB := 2 / (1 - δ ^ 2) + 2
  let A₂ := max (δ / (1 - δ ^ 2)) (1 / ((1 + δ) * (1 - δ ^ 2)))
  let C₂ := max ((CB + 2) / (1 - δ) + 1) ((2 * CB + 3) / (1 - δ ^ 2) + 1)
  have ht_n1 := tendsto_cheb_rpow (ncN1 δ) (1 / (1 - δ ^ 2)) (2 / (1 - δ ^ 2)) (by positivity)
    (by positivity) (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      linarith [(ncSchedule_bounds δ hδ0 hδ1 hm).1])
  have ht_n2 := tendsto_cheb_rpow (ncN2 δ) A₂ C₂ (le_max_of_le_left (by positivity))
    (le_max_of_le_left (by positivity)) (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      linarith [(ncSchedule_bounds δ hδ0 hδ1 hm).2])
  have ht_b := tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin (ncKB δ) (ncCAC δ)
    (by norm_num : (0 : ℝ) < 1 / 2) (Eventually.of_forall fun m ↦ by
      simp only [ncCAC, Nat.cast_add]; linarith [Nat.le_ceil (srU m / 2)])
  have ht_a := tendsto_two_pow_mul_sub_one_div_two_pow_of_rpow_margin (ncKB δ) (ncKA δ)
    (ncCABC δ) one_pos (Eventually.of_forall fun m ↦ by
      simp only [ncCABC, Nat.cast_add]; linarith [Nat.le_ceil (srU m)])
  have htot := (((ht_n1.const_mul 3).add (ht_n2.const_mul 3)).add
    ((ht_b.const_mul 2).add (ht_a.const_mul 2)))
  rw [show 3 * (0 : ℝ) + 3 * 0 + (2 * 0 + 2 * 0) = 0 by norm_num] at htot
  exact htot.congr fun m ↦ by dsimp only [ncErrBound]

/-- **Theorem 2, Part 1 (No-cache regime $\epsilon = 1$, $0 \le \delta < 1$)**:
when $\epsilon = 1$, the operational capacity region achieves `maxSumRatePoint δ 1` if
$\delta(1 + \delta) \le 1$, and $(1 - \delta, 1 - \delta)$ if $1 \le \delta(1 + \delta)$. -/
theorem noCache_sumCapacity_achievable (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (δ * (1 + δ) ≤ 1 →
      maxSumRatePoint δ 1 ∈
        capacityRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ 1)
          (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)) ∧
    (1 ≤ δ * (1 + δ) →
      ((1 - δ, 1 - δ) : ℝ × ℝ) ∈
        capacityRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ 1)
          (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)) := by
  classical
  have h1mδ : 0 < 1 - δ := sub_pos.2 hδ1
  have h1pδ : 0 < 1 + δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  let P_G := fourTopologyPMF δ hδ0 hδ1.le
  let εf : Fin 2 → ℝ := fun _ ↦ 1
  have hε0f : ∀ j, 0 ≤ εf j := fun _ ↦ zero_le_one
  have hε1f : ∀ j, εf j ≤ 1 := fun _ ↦ le_rfl
  let CB := 2 / (1 - δ ^ 2) + 2
  let A₂ := max (δ / (1 - δ ^ 2)) (1 / ((1 + δ) * (1 - δ ^ 2)))
  let C₂ := max ((CB + 2) / (1 - δ) + 1) ((2 * CB + 3) / (1 - δ ^ 2) + 1)
  let A_tot := 1 / (1 - δ ^ 2) + A₂
  let C_tot := 2 / (1 - δ ^ 2) + C₂ + 1
  have hA_tot_pos : 0 < A_tot := add_pos (one_div_pos.2 hsq) (lt_max_of_lt_right (by positivity))
  have hC_tot_nn : 0 ≤ C_tot := by
    have hC2 : 0 ≤ C₂ := le_max_of_le_left (by positivity); positivity
  let N (m : ℕ) : ℕ := ⌈A_tot * (m : ℝ) + C_tot * srU m⌉₊
  have htot_le : ∀ m, 1 ≤ m → ncN1 δ m + ncN2 δ m + 0 ≤ N m := fun m hm ↦ by
    obtain ⟨hn1, hn2⟩ := ncSchedule_bounds δ hδ0 hδ1 hm
    have hle : ((ncN1 δ m + ncN2 δ m + 0 : ℕ) : ℝ) ≤ A_tot * (m : ℝ) + C_tot * srU m := by
      have hu_nn : 0 ≤ srU m := Real.rpow_nonneg (Nat.cast_nonneg m) ((2 : ℝ) / 3)
      push_cast; dsimp only [A_tot, C_tot]; linarith
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hmem := mem_capacityRegion_ceil_subseq P_G εf hε0f hε1f hA_tot_pos hC_tot_nn (ncErrBound δ)
    (tendsto_ncErrBound δ hδ0 hδ1) fun k ↦ by
    let m := k + 8
    have hm8 : 8 ≤ m := Nat.le_add_left 8 k
    have hm1 : 1 ≤ m := by omega
    have hu_pos : 0 < srU m := lt_of_lt_of_le zero_lt_one (srU_ge_one hm1)
    have hu4 : 4 ≤ srU m := srU_ge_four hm8
    have hq_le : (⌈srU m / 2⌉₊ : ℝ) ≤ srU m / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hu_le : (⌈srU m⌉₊ : ℝ) ≤ srU m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hmax1 : ⌈((ncKB δ m : ℝ) + 2 * srU m) / (1 - δ)⌉₊ ≤ ncN2 δ m := le_max_left _ _
    have hmax2 : ⌈((ncKB δ m : ℝ) + (ncKA δ m : ℝ) + 3 * srU m) / (1 - δ ^ 2)⌉₊ ≤ ncN2 δ m :=
      le_max_right _ _
    have hn2_1 : ((ncKB δ m : ℝ) + 2 * srU m) / (1 - δ) ≤ (ncN2 δ m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmax1)
    have hn2_2 : ((ncKB δ m : ℝ) + (ncKA δ m : ℝ) + 3 * srU m) / (1 - δ ^ 2) ≤ (ncN2 δ m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmax2)
    rw [div_le_iff₀ h1mδ] at hn2_1; rw [div_le_iff₀ hsq] at hn2_2
    have hcAC : (ncCAC δ m : ℝ) ≤ (ncN2 δ m : ℝ) * (1 - δ) - srU m := by
      simp only [ncCAC, Nat.cast_add]; linarith
    have hcABC : (ncCABC δ m : ℝ) ≤ (ncN2 δ m : ℝ) * (1 - δ ^ 2) - srU m := by
      simp only [ncCABC, Nat.cast_add]; linarith
    rcases exists_ncMac_matrices_error_le (N := ncN1 δ m + ncN2 δ m + 0) (m := fun _ ↦ m)
        (ncCAC δ m) (ncCAC δ m) (ncCABC δ m) δ hδ0 hδ1.le εf hε0f hε1f
        (stage2Emb (ncN1 δ m) (ncN2 δ m) 0) hu_pos hcAC hcAC hcABC with
      ⟨A₁, B₁, A₂m, B₂m, hMat⟩
    let rawCode := threeStageCode (ncN1 δ m) (ncN2 δ m) 0
      (srEnc1 m m (ncN1 δ m)) (ncEnc2 m (ncN1 δ m) (ncKB δ m) (ncKA δ m) (ncN2 δ m) A₁ B₁ A₂m B₂m)
      (fun _ _ _ _ _ _ _ ↦ 0)
      (ncDec m (ncN1 δ m) (ncKB δ m) (ncKA δ m) (ncN2 δ m) A₁ B₁ A₂m B₂m)
    refine ⟨padToCode (htot_le m hm1) rawCode, fun i ↦ ?_⟩
    rw [decodingErrorProb_padToCode]
    let e1 := stage1Emb (ncN1 δ m) (ncN2 δ m) 0
    let e2 := stage2Emb (ncN1 δ m) (ncN2 δ m) 0
    let Bad₁ : CodeSample (ncN1 δ m + ncN2 δ m + 0) (fun _ ↦ m) → Prop := fun ω ↦
      0 < (cachedIndices (ω.2.1 i)).length ∨
      ¬ (∀ t : Fin (ncN1 δ m), (ω.2.2 ∘ e1) t = topologyA ∨ (ω.2.2 ∘ e1) t = topologyB ∨
          (ω.2.2 ∘ e1) t = topologyC ∨ (ω.2.2 ∘ e1) t = topologyD) ∨
      (totalNonD (ω.2.2 ∘ e1) < m ∨
        ncKB δ m < phase1StateCount (ω.2.2 ∘ e1) m topologyB ∨
        ncKA δ m < phase1StateCount (ω.2.2 ∘ e1) m topologyA)
    let Bad₂ : CodeSample (ncN1 δ m + ncN2 δ m + 0) (fun _ ↦ m) → Prop := fun ω ↦
      ¬ Function.Injective (ncMacEval A₁ B₁ A₂m B₂m (ω.2.2 ∘ e2) i)
    let Bad₃ : CodeSample (ncN1 δ m + ncN2 δ m + 0) (fun _ ↦ m) → Prop := fun _ ↦ False
    have hBad : ∀ ω, rawCode.decodedMsg ω i ≠ ω.1 i → Bad₁ ω ∨ Bad₂ ω ∨ Bad₃ ω := by
      intro ω hne; by_contra hnone; dsimp only [Bad₁, Bad₂, Bad₃] at hnone; push Not at hnone
      rcases hnone with ⟨⟨hNoC, hSupp, ⟨hND, hB, hA⟩⟩, hinj, _⟩
      apply hne; rw [decodedMsg_threeStageCode]
      exact ncDec_eq A₁ B₁ A₂m B₂m ω i hSupp (by omega) hND hB hA hinj
        (stage1RxTrajectory_phase1Encode (fun _ w e ↦ phase1UncachedVec w e m) _ _ _ _) rfl
    have h3 := decodingErrorProb_threeStageCode_le (ncN1 δ m) (ncN2 δ m) 0
      _ _ _ _ P_G εf hε0f hε1f i Bad₁ Bad₂ Bad₃ hBad
    have hC0 : (∑ ω : CodeSample (ncN1 δ m + ncN2 δ m + 0) (fun _ ↦ m) with
          0 < (cachedIndices (ω.2.1 i)).length,
        (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) = 0 := by
      rw [codeJointPMF_prob_event_mask P_G εf hε0f hε1f (ncN1 δ m + ncN2 δ m + 0)
        (fun _ ↦ m) i (fun e ↦ 0 < (cachedIndices e).length)]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨ℓ, hℓ⟩ := List.length_pos_iff_exists_mem.1 (Finset.mem_filter.1 he).2
      have hpi : PMF.pi (fun _ : Fin m ↦ bernoulliBitPMF 1 zero_le_one le_rfl) e = 0 := by
        rw [PMF.pi_apply]; refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
        rw [(mem_cachedIndices_iff e ℓ).1 hℓ, bernoulliBitPMF_apply_one, sub_self,
          ENNReal.ofReal_zero]
      have hpi' : PMF.pi (fun _ : Fin m ↦ bernoulliBitPMF (εf (otherUser i))
          (hε0f (otherUser i)) (hε1f (otherUser i))) e = 0 := hpi
      simp [hpi']
    have hn1_c : (m : ℝ) ≤ (ncN1 δ m : ℝ) * (1 - δ ^ 2) - srU m := by
      have hc : ((m : ℝ) + srU m) / (1 - δ ^ 2) ≤ (ncN1 δ m : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hsq] at hc; linarith
    have hCounts := prob_phase1_counts_bad_le m (ncN1 δ m) (ncKB δ m) (ncKA δ m) m δ (srU m)
      hδ0 hδ1.le εf hε0f hε1f e1 hu_pos hn1_c (Nat.le_ceil _) (Nat.le_ceil _)
    have hBad1_le : (∑ ω with Bad₁ ω, (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) ≤
        3 * ((ncN1 δ m : ℝ) / (4 * (srU m) ^ 2)) := by
      have h0 : (∑ ω : CodeSample (ncN1 δ m + ncN2 δ m + 0) (fun _ ↦ m) with False,
          (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) = 0 := by simp
      have hsub := prob_sum_le_of_subset_four P_G εf hε0f hε1f Bad₁
        (fun ω ↦ 0 < (cachedIndices (ω.2.1 i)).length)
        (fun ω ↦ ¬ (∀ t : Fin (ncN1 δ m), (ω.2.2 ∘ e1) t = topologyA ∨
            (ω.2.2 ∘ e1) t = topologyB ∨ (ω.2.2 ∘ e1) t = topologyC ∨ (ω.2.2 ∘ e1) t = topologyD) ∨
          (totalNonD (ω.2.2 ∘ e1) < m ∨
            ncKB δ m < phase1StateCount (ω.2.2 ∘ e1) m topologyB ∨
            ncKA δ m < phase1StateCount (ω.2.2 ∘ e1) m topologyA))
        (fun _ ↦ False) (fun _ ↦ False)
        (fun ω hω ↦ by dsimp only [Bad₁] at hω; rcases hω with h | h | h <;> tauto)
      linarith
    have hBad3_0 : (∑ ω with Bad₃ ω, (codeJointPMF P_G εf hε0f hε1f _ _ ω).toReal) = 0 := by
      simp [Bad₃]
    refine h3.trans ((add_le_add (add_le_add hBad1_le (hMat i)) hBad3_0.le).trans_eq ?_)
    dsimp only [ncErrBound]; ring
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have hA2_eq : A₂ = 1 / ((1 + δ) * (1 - δ ^ 2)) := max_eq_right <| by
      rw [div_le_div_iff₀ hsq (mul_pos h1pδ hsq)]; nlinarith
    have hinv : 1 / A_tot = maxSumRateCoord δ 1 := by
      dsimp only [A_tot]; rw [hA2_eq, maxSumRateCoord_def]
      field_simp [h1mδ.ne', h1pδ.ne', hsq.ne', (show 1 + δ + 1 ≠ 0 by linarith)]
    simpa [maxSumRatePoint_def, hinv] using hmem
  · have hA2_eq : A₂ = δ / (1 - δ ^ 2) := max_eq_left <| by
      rw [div_le_div_iff₀ (mul_pos h1pδ hsq) hsq]; nlinarith
    have hinv : 1 / A_tot = 1 - δ := by
      dsimp only [A_tot]; rw [hA2_eq]
      rw [show 1 - δ ^ 2 = (1 - δ) * (1 + δ) by ring]; field_simp [h1mδ.ne', h1pδ.ne']
    simpa [hinv] using hmem

end NoCacheCase2

/-! ### Section 5: Combined Operational Sum-Capacity Achievability ($0 \le \delta < 1$) -/

section CombinedTheorem

/-- **Theorem 2, Part 1 (`THM:Achievability-EIC`, Sections III.B & V)**: for all
$0 \le \delta < 1$ and $0 \le \epsilon \le 1$ satisfying $\epsilon_{\mathrm{sum}}(\delta) \le
\epsilon$, there exists a rate pair $R \in \mathcal{C}$ attaining the maximum sum-rate over
$\mathcal{C}^{\mathrm{out}}$, equal to `maxSumRatePoint δ ε` when $\delta(1 + \delta) \le
\epsilon$ and to $(1 - \delta, 1 - \delta)$ when $\epsilon \le \delta(1 + \delta)$. -/
theorem sumCapacity_achievable_operational (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcond : sumCapacityThreshold δ ≤ ε) :
    ∃ R ∈ capacityRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1),
      IsGreatest ((fun R : ℝ × ℝ ↦ R.1 + R.2) ''
        outerBoundRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε)) (R.1 + R.2) ∧
      (δ * (1 + δ) ≤ ε → R = maxSumRatePoint δ ε) ∧
      (ε ≤ δ * (1 + δ) → R = (1 - δ, 1 - δ)) := by
  by_cases hhalf : δ ≤ 1 / 2
  · have hstrict : δ * (1 + δ) < ε :=
      (mul_one_add_lt_sumCapacityThreshold δ hδ0 hhalf).trans_le hcond
    refine ⟨maxSumRatePoint δ ε,
      maxSumRatePoint_mem_capacityRegion δ ε hδ0 hhalf hε0 hε1 hcond, ?_, fun _ ↦ rfl,
      fun h ↦ absurd h (not_le_of_gt hstrict)⟩
    rw [outerBoundRegion_fourTopologyPMF δ ε hδ0 hδ1]
    simpa [maxSumRatePoint_fst, maxSumRatePoint_snd, two_mul] using
      isGreatest_sumRate_symmOuterBoundRegion δ ε hδ0 hδ1.le hε0 hstrict.le
  · push Not at hhalf
    have hε_eq : ε = 1 :=
      (sumCapacityThreshold_le_iff_eq_one_of_half_le δ ε hhalf.le hε1).1 hcond
    subst hε_eq
    rcases le_or_gt (δ * (1 + δ)) 1 with hle | hgt
    · refine ⟨maxSumRatePoint δ 1,
        (noCache_sumCapacity_achievable δ hδ0 hδ1).1 hle, ?_, fun _ ↦ rfl, fun hge ↦ ?_⟩
      · rw [outerBoundRegion_fourTopologyPMF δ 1 hδ0 hδ1]
        simpa [maxSumRatePoint_fst, maxSumRatePoint_snd, two_mul] using
          isGreatest_sumRate_symmOuterBoundRegion δ 1 hδ0 hδ1.le zero_le_one hle
      · have heq : δ * (1 + δ) = 1 := le_antisymm hle hge
        have hcoord : maxSumRateCoord δ 1 = 1 - δ := by
          rw [maxSumRateCoord_def]
          have hnum : (1 + δ) * (1 - δ ^ 2) = (1 - δ) * (1 + δ + δ * (1 + δ)) := by ring
          rw [hnum, heq, mul_div_cancel_right₀ _ (by linarith)]
        simp [maxSumRatePoint_def, hcoord]
    · refine ⟨(1 - δ, 1 - δ), (noCache_sumCapacity_achievable δ hδ0 hδ1).2 hgt.le, ?_,
        fun hle ↦ absurd hle (not_le_of_gt hgt), fun _ ↦ rfl⟩
      rw [outerBoundRegion_fourTopologyPMF δ 1 hδ0 hδ1]
      simpa [two_mul] using
        isGreatest_sumRate_symmOuterBoundRegion_parallel δ 1 hδ0 hδ1.le zero_le_one hgt.le

end CombinedTheorem

end Papers.arxiv_2104_13556

end
