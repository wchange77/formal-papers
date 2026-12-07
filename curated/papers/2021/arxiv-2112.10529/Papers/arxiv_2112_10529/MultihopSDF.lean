module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngo Hoang Tu, Kyungchun Lee,
   "Ultra-Reliable and Low-Latency Short-Packet Communications for Multihop MIMO Relaying",
   arXiv:2112.10529 (v1), https://arxiv.org/abs/2112.10529. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# End-to-End BLER, Latency, and Throughput for Multihop SDF Relaying

Formalizes Propositions 1 and 2 (`\label{Proposition:SDF}` and
`\label{Proposition:e2eLatencyThoughput}`) of Ngo Hoang Tu and Kyungchun Lee,
*Ultra-Reliable and Low-Latency Short-Packet Communications for Multihop MIMO Relaying*
(`arXiv:2112.10529v1`, `Main.tex`, lines 310–346).

## Main declarations

* `Papers.arxiv_2112_10529.sdfE2eBler`: end-to-end block error rate (BLER) for a `(K + 1)`-hop
  selective decode-and-forward (SDF) relay network (`\eqref{eq:SDF_approximate}`).
* `Papers.arxiv_2112_10529.sdfE2eBler_eq_one_sub_prod`: exact telescoping identity equating
  `sdfE2eBler ε` to `1 - ∏ k, (1 - ε k)`.
* `Papers.arxiv_2112_10529.sdfE2eBler_eq_prob_iUnion`: probabilistic derivation of
  `sdfE2eBler ε` from mutually independent hop decoding error events.
* `Papers.arxiv_2112_10529.successRoundLatency`, `Papers.arxiv_2112_10529.failureRoundLatency`,
  `Papers.arxiv_2112_10529.e2eLatency`, and `Papers.arxiv_2112_10529.e2eThroughput`:
  end-to-end packet transmission latency and throughput under truncated ARQ with at most `L`
  retransmissions (Proposition 2).
* `Papers.arxiv_2112_10529.e2eLatency_eq_closedForm`: closed-form evaluation of the finite
  arithmetico-geometric retransmission sum in `e2eLatency`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2112_10529

/-- End-to-end BLER of a `(K + 1)`-hop selective decode-and-forward (SDF) network with
per-hop BLER vector `ε : Fin (K + 1) → ℝ` (`\eqref{eq:SDF_approximate}`, Proposition 1):
`∑ k, ε k * ∏ m < k, (1 - ε m)`. -/
def sdfE2eBler {K : ℕ} (ε : Fin (K + 1) → ℝ) : ℝ :=
  ∑ k : Fin (K + 1), ε k * ∏ m ∈ Finset.univ.filter (· < k), (1 - ε m)

/-- Definitional unfolding lemma for `sdfE2eBler`. -/
theorem sdfE2eBler_def {K : ℕ} (ε : Fin (K + 1) → ℝ) :
    sdfE2eBler ε =
      ∑ k : Fin (K + 1), ε k * ∏ m ∈ Finset.univ.filter (· < k), (1 - ε m) := rfl

/-- Expanded 1-indexed form of `sdfE2eBler` matching `\eqref{eq:SDF_approximate}`:
`ε_1 + ∑_{k=2}^{K+1} ε_k ∏_{m=2}^k (1 - ε_{m-1})`. -/
theorem sdfE2eBler_eq_oneIndexed {K : ℕ} (ε : Fin (K + 1) → ℝ) :
    sdfE2eBler ε =
      ε ⟨0, Nat.succ_pos K⟩ +
        ∑ k ∈ Finset.Icc 1 K,
          if hk : k < K + 1 then
            ε ⟨k, hk⟩ *
              ∏ m ∈ Finset.Icc 1 k,
                if hm : m - 1 < K + 1 then (1 - ε ⟨m - 1, hm⟩) else 1
          else 0 := by
  unfold sdfE2eBler
  rw [Fin.sum_univ_succ]
  have hzero : Finset.univ.filter (· < (0 : Fin (K + 1))) = ∅ := by
    ext x
    simp
  rw [hzero, Finset.prod_empty, mul_one]
  congr 1
  have hrange : (Finset.Icc 1 K : Finset ℕ) = (Finset.range K).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, hK⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hrange]
  have hsum := Finset.sum_image
    (f := fun k : ℕ =>
      if hk : k < K + 1 then
        ε ⟨k, hk⟩ *
          ∏ m ∈ Finset.Icc 1 k,
            if hm : m - 1 < K + 1 then (1 - ε ⟨m - 1, hm⟩) else 1
      else 0)
    (s := Finset.range K) (g := (· + 1))
    (fun a _ b _ h => Nat.add_right_cancel h)
  rw [hsum]
  refine Finset.sum_bij (fun (i : Fin K) _ => i.val)
    (fun i _ => Finset.mem_range.mpr i.2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
    fun i _ => ?_
  have hi1 : i.val + 1 < K + 1 := Nat.add_lt_add_right i.2 1
  simp only [hi1, ↓reduceDIte]
  have hsucc : i.succ = ⟨i.val + 1, hi1⟩ := rfl
  rw [hsucc]
  congr 1
  have hprodRange :
      (Finset.Icc 1 (i.val + 1) : Finset ℕ) = (Finset.range (i.val + 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, hK⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hprodRange]
  have hprod1 := Finset.prod_image
    (f := fun m : ℕ => if hm : m - 1 < K + 1 then (1 - ε ⟨m - 1, hm⟩) else 1)
    (s := Finset.range (i.val + 1)) (g := (· + 1))
    (fun a _ b _ h => Nat.add_right_cancel h)
  rw [hprod1]
  have hfilt :
      (Finset.univ.filter (· < (⟨i.val + 1, hi1⟩ : Fin (K + 1)))) =
        (Finset.range (i.val + 1)).attach.image
          (fun j => ⟨j.1, Nat.lt_trans (Finset.mem_range.mp j.2) hi1⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨x.1, hx, Fin.ext rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hfilt]
  have hprod2 := Finset.prod_image
    (f := fun m : Fin (K + 1) => 1 - ε m)
    (s := (Finset.range (i.val + 1)).attach)
    (g := fun j : {x // x ∈ Finset.range (i.val + 1)} =>
      (⟨j.1, Nat.lt_trans (Finset.mem_range.mp j.2) hi1⟩ : Fin (K + 1)))
    (fun a _ b _ h => Subtype.ext (congrArg Fin.val h))
  rw [hprod2]
  rw [← Finset.prod_attach (Finset.range (i.val + 1))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : j.1 < K + 1 := Nat.lt_trans (Finset.mem_range.mp j.2) hi1
  simp [hj]

/-- Telescoping product identity for SDF multihop relaying:
`sdfE2eBler ε = 1 - ∏ k : Fin (K + 1), (1 - ε k)`. -/
theorem sdfE2eBler_eq_one_sub_prod {K : ℕ} (ε : Fin (K + 1) → ℝ) :
    sdfE2eBler ε = 1 - ∏ k : Fin (K + 1), (1 - ε k) := by
  induction K with
  | zero =>
    simp [sdfE2eBler]
  | succ K ih =>
    unfold sdfE2eBler at ih ⊢
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hfront :
        (∑ i : Fin (K + 1),
          ε i.castSucc * ∏ m ∈ Finset.univ.filter (· < i.castSucc), (1 - ε m)) =
        ∑ i : Fin (K + 1),
          ε i.castSucc * ∏ m ∈ Finset.univ.filter (· < i), (1 - ε m.castSucc) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hmap :
          Finset.univ.filter (· < i.castSucc) =
            (Finset.univ.filter (· < i)).map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb]
        constructor
        · intro hx
          have hxlt : x.1 < K + 1 := Nat.lt_trans hx i.2
          exact ⟨⟨x.1, hxlt⟩, hx, Fin.ext rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact hy
      rw [hmap, Finset.prod_map]
      rfl
    have hlast :
        Finset.univ.filter (· < Fin.last (K + 1)) =
          Finset.univ.map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_castSuccEmb, Fin.lt_def, Fin.val_last]
      constructor
      · intro hx
        exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.2
    rw [hfront, ih (fun i => ε i.castSucc), hlast, Finset.prod_map]
    simp only [Fin.coe_castSuccEmb]
    ring

/-- If every per-hop BLER lies in `[0, 1]`, then `sdfE2eBler ε` lies in `[0, 1]`. -/
theorem sdfE2eBler_mem_Icc {K : ℕ} {ε : Fin (K + 1) → ℝ}
    (hε : ∀ k : Fin (K + 1), ε k ∈ Set.Icc (0 : ℝ) 1) :
    sdfE2eBler ε ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sdfE2eBler_eq_one_sub_prod]
  have hnonneg : 0 ≤ ∏ k : Fin (K + 1), (1 - ε k) :=
    Finset.prod_nonneg fun k _ => by linarith [(hε k).2]
  have hle1 : ∏ k : Fin (K + 1), (1 - ε k) ≤ 1 :=
    Finset.prod_le_one₀
      (fun k _ => by linarith [(hε k).2]) (fun k _ => by linarith [(hε k).1])
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `sdfE2eBler`: if `0 ≤ ε₁ k ≤ ε₂ k ≤ 1` for every hop `k`, then
`sdfE2eBler ε₁ ≤ sdfE2eBler ε₂`. -/
theorem sdfE2eBler_mono {K : ℕ} {ε₁ ε₂ : Fin (K + 1) → ℝ}
    (hle : ∀ k : Fin (K + 1), ε₁ k ≤ ε₂ k)
    (hle1 : ∀ k : Fin (K + 1), ε₂ k ≤ 1) :
    sdfE2eBler ε₁ ≤ sdfE2eBler ε₂ := by
  rw [sdfE2eBler_eq_one_sub_prod, sdfE2eBler_eq_one_sub_prod]
  have hprod : ∏ k : Fin (K + 1), (1 - ε₂ k) ≤ ∏ k : Fin (K + 1), (1 - ε₁ k) := by
    refine Finset.prod_le_prod₀
      (fun k _ => by linarith [hle1 k]) (fun k _ => by linarith [hle k])
  linarith

/-- Probabilistic derivation of Proposition 1: when hop decoding error events `E k` are
mutually independent with probabilities `P.real (E k) = ε k`, the probability that at least
one hop fails equals `sdfE2eBler ε`. -/
theorem sdfE2eBler_eq_prob_iUnion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {E : Fin (K + 1) → Set Ω}
    (hmeas : ∀ k, MeasurableSet (E k)) (hindep : iIndepSet E P)
    {ε : Fin (K + 1) → ℝ} (hprob : ∀ k, P.real (E k) = ε k) :
    P.real (⋃ k : Fin (K + 1), E k) = sdfE2eBler ε := by
  rw [sdfE2eBler_eq_one_sub_prod]
  have hunionMeas : MeasurableSet (⋃ k : Fin (K + 1), E k) := MeasurableSet.iUnion hmeas
  rw [Measure.real_def, ← compl_compl (⋃ k : Fin (K + 1), E k),
    measure_compl hunionMeas.compl (measure_ne_top P _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, compl_iUnion]
  simp only [ENNReal.toReal_one]
  congr 1
  have hinter := (ProbabilityTheory.iIndepSet_iff E P).mp hindep Finset.univ
    (f := fun k => (E k)ᶜ)
    (fun k _ => MeasurableSet.compl
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)))
  simp only [Finset.mem_univ, iInter_true] at hinter
  rw [hinter, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [measure_compl (hmeas k) (measure_ne_top P _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, ← Measure.real_def, hprob k]

/-- Average latency `T_S = (K + 1)(β + D(β))` of a successful end-to-end transmission across
`K + 1` hops (Proposition 2). -/
def successRoundLatency (K : ℕ) (β decDelay : ℝ) : ℝ :=
  ((K + 1 : ℕ) : ℝ) * (β + decDelay)

/-- Linear decoding delay profile `D(β) = α β` used in the latency/throughput evaluation
(Section V, line 520). -/
def linearDecodingDelay (α β : ℝ) : ℝ :=
  α * β

/-- Specialization of `successRoundLatency` under the linear decoding delay `D(β) = α β`. -/
theorem successRoundLatency_linearDecodingDelay (K : ℕ) (α β : ℝ) :
    successRoundLatency K β (linearDecodingDelay α β) =
      ((K + 1 : ℕ) : ℝ) * (1 + α) * β := by
  simp only [successRoundLatency, linearDecodingDelay]
  ring

/-- Average latency contribution `T_F^X` of a failed end-to-end transmission round across
`K + 1` SDF hops (Proposition 2):
`(β + D(β) + F) * ∑_{k=1}^{K+1} k ε_k ∏_{m=2}^k (1 - ε_{m-1})`. -/
def failureRoundLatency {K : ℕ} (β decDelay fbDelay : ℝ) (ε : Fin (K + 1) → ℝ) : ℝ :=
  (β + decDelay + fbDelay) *
    ∑ k : Fin (K + 1),
      ((k.val + 1 : ℕ) : ℝ) * ε k * ∏ m ∈ Finset.univ.filter (· < k), (1 - ε m)

/-- Expanded 1-indexed form of `failureRoundLatency` matching Proposition 2 verbatim. -/
theorem failureRoundLatency_eq_oneIndexed {K : ℕ} (β decDelay fbDelay : ℝ)
    (ε : Fin (K + 1) → ℝ) :
    failureRoundLatency β decDelay fbDelay ε =
      (β + decDelay + fbDelay) *
        (ε ⟨0, Nat.succ_pos K⟩ +
          ∑ k ∈ Finset.Icc 1 K,
            if hk : k < K + 1 then
              ((k + 1 : ℕ) : ℝ) * ε ⟨k, hk⟩ *
                ∏ m ∈ Finset.Icc 1 k,
                  if hm : m - 1 < K + 1 then (1 - ε ⟨m - 1, hm⟩) else 1
            else 0) := by
  unfold failureRoundLatency
  congr 1
  rw [Fin.sum_univ_succ]
  have hzero : Finset.univ.filter (· < (0 : Fin (K + 1))) = ∅ := by
    ext x
    simp
  rw [hzero, Finset.prod_empty]
  simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, mul_one]
  congr 1
  have hrange : (Finset.Icc 1 K : Finset ℕ) = (Finset.range K).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, hK⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hrange]
  have hsum := Finset.sum_image
    (f := fun k : ℕ =>
      if hk : k < K + 1 then
        ((k + 1 : ℕ) : ℝ) * ε ⟨k, hk⟩ *
          ∏ m ∈ Finset.Icc 1 k,
            if hm : m - 1 < K + 1 then (1 - ε ⟨m - 1, hm⟩) else 1
      else 0)
    (s := Finset.range K) (g := (· + 1))
    (fun a _ b _ h => Nat.add_right_cancel h)
  rw [hsum]
  refine Finset.sum_bij (fun (i : Fin K) _ => i.val)
    (fun i _ => Finset.mem_range.mpr i.2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
    fun i _ => ?_
  have hi1 : i.val + 1 < K + 1 := Nat.add_lt_add_right i.2 1
  simp only [hi1, ↓reduceDIte]
  have hsucc : i.succ = ⟨i.val + 1, hi1⟩ := rfl
  rw [hsucc]
  congr 1
  have hprodRange :
      (Finset.Icc 1 (i.val + 1) : Finset ℕ) = (Finset.range (i.val + 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, hK⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hprodRange]
  have hprod1 := Finset.prod_image
    (f := fun m : ℕ => if hm : m - 1 < K + 1 then (1 - ε ⟨m - 1, hm⟩) else 1)
    (s := Finset.range (i.val + 1)) (g := (· + 1))
    (fun a _ b _ h => Nat.add_right_cancel h)
  rw [hprod1]
  have hfilt :
      (Finset.univ.filter (· < (⟨i.val + 1, hi1⟩ : Fin (K + 1)))) =
        (Finset.range (i.val + 1)).attach.image
          (fun j => ⟨j.1, Nat.lt_trans (Finset.mem_range.mp j.2) hi1⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨x.1, hx, Fin.ext rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hfilt]
  have hprod2 := Finset.prod_image
    (f := fun m : Fin (K + 1) => 1 - ε m)
    (s := (Finset.range (i.val + 1)).attach)
    (g := fun j : {x // x ∈ Finset.range (i.val + 1)} =>
      (⟨j.1, Nat.lt_trans (Finset.mem_range.mp j.2) hi1⟩ : Fin (K + 1)))
    (fun a _ b _ h => Subtype.ext (congrArg Fin.val h))
  rw [hprod2]
  rw [← Finset.prod_attach (Finset.range (i.val + 1))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : j.1 < K + 1 := Nat.lt_trans (Finset.mem_range.mp j.2) hi1
  simp [hj]

/-- End-to-end packet transmission latency `L_e2e^X` (measured in channel uses) under truncated
ARQ with at most `L` retransmissions (Proposition 2):
`((1 - ε_e2e) / (1 - ε_e2e^{L + 1})) * ∑_{r=0}^L ε_e2e^r (r T_F + T_S)`. -/
def e2eLatency (L : ℕ) (εE2e tS tF : ℝ) : ℝ :=
  ((1 - εE2e) / (1 - εE2e ^ (L + 1))) *
    ∑ r ∈ Finset.range (L + 1), εE2e ^ r * ((r : ℝ) * tF + tS)

/-- End-to-end throughput `δ_e2e^X` (measured in bits per channel use, BPCU) under truncated
ARQ with at most `L` retransmissions and `T` information bits per packet (Proposition 2). -/
def e2eThroughput (T : ℝ) (L : ℕ) (εE2e lE2e tF : ℝ) : ℝ :=
  (T * (1 - εE2e ^ (L + 1))) /
    (lE2e * (1 - εE2e ^ (L + 1)) + ((L + 1 : ℕ) : ℝ) * tF * εE2e ^ (L + 1))

/-- At zero e2e BLER (`εE2e = 0`), the end-to-end latency equals `tS`. -/
theorem e2eLatency_zero (L : ℕ) (tS tF : ℝ) :
    e2eLatency L 0 tS tF = tS := by
  unfold e2eLatency
  rw [Finset.sum_range_succ']
  simp

/-- Positivity of `e2eLatency` when `0 ≤ εE2e < 1`, `0 < tS`, and `0 ≤ tF`. -/
theorem e2eLatency_pos (L : ℕ) {εE2e tS tF : ℝ}
    (hε0 : 0 ≤ εE2e) (hε1 : εE2e < 1) (htS : 0 < tS) (htF : 0 ≤ tF) :
    0 < e2eLatency L εE2e tS tF := by
  unfold e2eLatency
  have hpow : εE2e ^ (L + 1) < 1 := pow_lt_one₀ hε0 hε1 (Nat.succ_ne_zero L)
  have hpref : 0 < (1 - εE2e) / (1 - εE2e ^ (L + 1)) :=
    div_pos (by linarith) (by linarith)
  have hsum : 0 < ∑ r ∈ Finset.range (L + 1), εE2e ^ r * ((r : ℝ) * tF + tS) := by
    rw [Finset.sum_range_succ']
    have h0 : 0 < εE2e ^ 0 * (((0 : ℕ) : ℝ) * tF + tS) := by simpa using htS
    have hrest : 0 ≤ ∑ r ∈ Finset.range L, εE2e ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * tF + tS) := by
      refine Finset.sum_nonneg fun r _ => ?_
      refine mul_nonneg (pow_nonneg hε0 _) ?_
      positivity
    linarith
  exact mul_pos hpref hsum

private lemma geom_sum_identity (L : ℕ) (x : ℝ) :
    (1 - x) * ∑ r ∈ Finset.range (L + 1), x ^ r = 1 - x ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma geom_weighted_sum_identity (L : ℕ) (x : ℝ) :
    (1 - x) ^ 2 * ∑ r ∈ Finset.range (L + 1), (r : ℝ) * x ^ r =
      x * (1 - x ^ (L + 1)) - ((L + 1 : ℕ) : ℝ) * x ^ (L + 1) * (1 - x) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep :
        (1 - x) ^ 2 * (((L + 1 : ℕ) : ℝ) * x ^ (L + 1)) =
          ((L + 1 : ℕ) : ℝ) * x ^ (L + 1) * (1 - x) -
            ((L + 1 : ℕ) : ℝ) * x ^ (L + 2) * (1 - x) := by
      ring
    rw [ih, hstep]
    push_cast
    ring

/-- Closed-form evaluation of `e2eLatency` for `0 ≤ εE2e < 1`:
`L_e2e = tS + tF * (εE2e / (1 - εE2e) - (L + 1) * εE2e^{L + 1} / (1 - εE2e^{L + 1}))`. -/
theorem e2eLatency_eq_closedForm (L : ℕ) {εE2e : ℝ} (hε1 : εE2e ≠ 1)
    (hpow1 : 1 - εE2e ^ (L + 1) ≠ 0) (tS tF : ℝ) :
    e2eLatency L εE2e tS tF =
      tS + tF * (εE2e / (1 - εE2e) -
        ((L + 1 : ℕ) : ℝ) * εE2e ^ (L + 1) / (1 - εE2e ^ (L + 1))) := by
  unfold e2eLatency
  have h1sub : 1 - εE2e ≠ 0 := sub_ne_zero.mpr hε1.symm
  have hsplit :
      ∑ r ∈ Finset.range (L + 1), εE2e ^ r * ((r : ℝ) * tF + tS) =
        tF * (∑ r ∈ Finset.range (L + 1), (r : ℝ) * εE2e ^ r) +
          tS * (∑ r ∈ Finset.range (L + 1), εE2e ^ r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit]
  have hgeom := geom_sum_identity L εE2e
  have hw := geom_weighted_sum_identity L εE2e
  field_simp [h1sub, hpow1]
  calc
    (1 - εE2e) ^ 2 *
        (tF * ∑ x ∈ Finset.range (L + 1), (x : ℝ) * εE2e ^ x +
          tS * ∑ r ∈ Finset.range (L + 1), εE2e ^ r)
      = tF * ((1 - εE2e) ^ 2 * ∑ x ∈ Finset.range (L + 1), (x : ℝ) * εE2e ^ x) +
          tS * (1 - εE2e) * ((1 - εE2e) * ∑ r ∈ Finset.range (L + 1), εE2e ^ r) := by ring
    _ = tF * (εE2e * (1 - εE2e ^ (L + 1)) -
          ((L + 1 : ℕ) : ℝ) * εE2e ^ (L + 1) * (1 - εE2e)) +
          tS * (1 - εE2e) * (1 - εE2e ^ (L + 1)) := by rw [hw, hgeom]
    _ = (1 - εE2e) * (1 - εE2e ^ (L + 1)) * tS +
          tF * (εE2e * (1 - εE2e ^ (L + 1)) -
            (1 - εE2e) * εE2e ^ (L + 1) * ((L + 1 : ℕ) : ℝ)) := by ring

/-- Positivity of `e2eThroughput` when `0 < T`, `0 ≤ εE2e < 1`, `0 < tS`, and `0 ≤ tF`. -/
theorem e2eThroughput_pos {T : ℝ} (hT : 0 < T) (L : ℕ) {εE2e tS tF : ℝ}
    (hε0 : 0 ≤ εE2e) (hε1 : εE2e < 1) (htS : 0 < tS) (htF : 0 ≤ tF) :
    0 < e2eThroughput T L εE2e (e2eLatency L εE2e tS tF) tF := by
  unfold e2eThroughput
  have hpow : εE2e ^ (L + 1) < 1 := pow_lt_one₀ hε0 hε1 (Nat.succ_ne_zero L)
  have h1pow : 0 < 1 - εE2e ^ (L + 1) := by linarith
  have hl := e2eLatency_pos L hε0 hε1 htS htF
  have hnum : 0 < T * (1 - εE2e ^ (L + 1)) := mul_pos hT h1pow
  have hden :
      0 < e2eLatency L εE2e tS tF * (1 - εE2e ^ (L + 1)) +
        ((L + 1 : ℕ) : ℝ) * tF * εE2e ^ (L + 1) := by
    have h1 : 0 < e2eLatency L εE2e tS tF * (1 - εE2e ^ (L + 1)) := mul_pos hl h1pow
    have h2 : 0 ≤ ((L + 1 : ℕ) : ℝ) * tF * εE2e ^ (L + 1) := by positivity
    linarith
  exact div_pos hnum hden

end Papers.arxiv_2112_10529
