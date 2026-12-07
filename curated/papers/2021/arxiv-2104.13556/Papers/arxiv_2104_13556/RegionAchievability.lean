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
# Operational Corner-Point Achievability for the Four-Topology Capacity Region

Proves operational achievability of the asymmetric corner points `cornerPoint2 δ ε` and
`cornerPoint1 δ ε` of Section V.B.2 of Alireza Vahid, *Topological Content Delivery with Feedback
and Random Receiver Cache* (`arXiv:2104.13556v1`), on `capacityRegion` under `fourTopologyPMF` for
all $0 \le \delta < 1$ and $\epsilon \in [\mathrm{capacityRegionThreshold}\,\delta, 1]$, under
standard Lean axioms:
- `zero_one_mem_capacityRegion_zero`: boundary case $\delta = 0$, achieving $(0, 1)$.
- `cornerPoint2_mem_capacityRegion`, `cornerPoint1_mem_capacityRegion`: interior three-phase
  delayed-CSIT block coding and symmetry swap (Section V.B.2, Eqs. (48)–(56)).

## Formalization notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set Real

namespace Papers.arxiv_2104_13556

/-! ### Section 1: Boundary case $\delta = 0$ -/

section BoundaryZeroDelta

private def pairLen (m₁ m₂ : ℕ) : Fin 2 → ℕ | ⟨0, _⟩ => m₁ | ⟨1, _⟩ => m₂

private def singleUserCode (n : ℕ) : DelayedCSITBlockCode n (pairLen 0 n) where
  encode | ⟨0, _⟩, _, _, _, _ => 0 | ⟨1, _⟩, t, w, _, _ => w t
  decode | ⟨0, _⟩, _, _, _, _ => Fin.elim0 | ⟨1, _⟩, y, _, _, _ => y

private lemma support_fourTopologyPMF_zero {n : ℕ} {m : Fin 2 → ℕ} (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) {ω : CodeSample n m}
    (hω : codeJointPMF (fourTopologyPMF 0 le_rfl zero_le_one) ε hε0 hε1 n m ω ≠ 0) :
    ∀ t : Fin n, ω.2.2 t = topologyA := by
  classical
  have hmap : (codeJointPMF (fourTopologyPMF 0 le_rfl zero_le_one) ε hε0 hε1 n m).map
      (fun x ↦ x.2.2) ω.2.2 ≠ 0 := fun h0 ↦ by
    rw [PMF.map_apply] at h0; simpa [hω] using (tsum_eq_zero_iff.1 h0) ω
  rw [map_channel_codeJointPMF, PMF.pi_apply] at hmap
  intro t
  have ht : fourTopologyPMF 0 le_rfl zero_le_one (ω.2.2 t) ≠ 0 :=
    fun h0 ↦ hmap (Finset.prod_eq_zero (Finset.mem_univ t) h0)
  rw [fourTopologyPMF_zero, PMF.pure_apply] at ht
  by_contra hne; exact ht (by simp [hne])

private lemma decodingErrorProb_singleUserCode_zero (n : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin 2) :
    (singleUserCode n).decodingErrorProb (fourTopologyPMF 0 le_rfl zero_le_one)
      (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) i = 0 := by
  rw [DelayedCSITBlockCode.decodingErrorProb_def]
  refine Finset.sum_eq_zero fun ω hω ↦ ?_
  by_cases hp : codeJointPMF (fourTopologyPMF 0 le_rfl zero_le_one) (fun _ ↦ ε)
      (fun _ ↦ hε0) (fun _ ↦ hε1) n (pairLen 0 n) ω = 0
  · simp [hp]
  · exfalso; apply (Finset.mem_filter.1 hω).2
    have hG := support_fourTopologyPMF_zero (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) hp
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact funext fun k ↦ Fin.elim0 k
    · rw [DelayedCSITBlockCode.decodedMsg_def]
      change (singleUserCode n).rxTrajectory ω 1 = ω.1 1
      funext t; rw [DelayedCSITBlockCode.rxTrajectory_def]; dsimp only
      rw [DelayedCSITBlockCode.rxSignal_def, hG t, receivedSignal_topologyA_eq_add,
        DelayedCSITBlockCode.txSignal_def, DelayedCSITBlockCode.txSignal_def]
      exact zero_add _

/-- At $\delta = 0$, the rate pair $(0, 1) = \mathrm{cornerPoint2}\,0\,\epsilon$ belongs to the
operational capacity region `capacityRegion` for every $\epsilon \in [0, 1]$. -/
theorem zero_one_mem_capacityRegion_zero (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((0 : ℝ), (1 : ℝ)) ∈
      capacityRegion (fourTopologyPMF 0 le_rfl zero_le_one) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) := by
  refine achievableRateSet_subset_capacityRegion _ _ _ _ ?_
  rw [mem_achievableRateSet_iff, isAchievableRatePair_def]
  refine ⟨fun n ↦ pairLen 0 n, singleUserCode, by simp [pairLen],
    tendsto_const_nhds.congr' ?_, fun i ↦ by
      simp_rw [decodingErrorProb_singleUserCode_zero _ ε hε0 hε1 i]; exact tendsto_const_nhds⟩
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact (div_self (Nat.cast_pos (α := ℝ).2 hn).ne').symm

end BoundaryZeroDelta

/-! ### Section 2: Fixed-parameter three-stage corner-point code and deterministic decoding -/

section CornerThreeStageCode

private lemma take_ofFn_takePad_zero {L : List (ZMod 2)} {k : ℕ} (hk : L.length ≤ k) :
    (List.ofFn (takePad (k := k) L 0)).take L.length = L := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hk]) fun j _ hj₂ ↦ ?_
  rw [List.getElem_take, List.getElem_ofFn, takePad_apply, zero_add]
  simp [List.getElem?_eq_getElem hj₂]

private lemma take_ofFn_takePad_append {L : List (ZMod 2)} {k₁ k₂ : ℕ} (hk : L.length ≤ k₁ + k₂) :
    (List.ofFn (takePad (k := k₁) L 0) ++ List.ofFn (takePad (k := k₂) L k₁)).take L.length =
      L := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hk]) fun j _ hj₂ ↦ ?_
  rw [List.getElem_take]
  by_cases hj1 : j < k₁
  · rw [List.getElem_append_left (by simp [hj1]), List.getElem_ofFn, takePad_apply, zero_add]
    simp [List.getElem?_eq_getElem hj₂]
  · push Not at hj1
    simp [List.getElem_append_right, hj1, takePad_apply, Nat.add_sub_cancel' hj1,
      List.getElem?_eq_getElem hj₂]

private lemma take_ofFn_phase1UncachedVec_append {m_i k₁ k₂ : ℕ} (w e : Fin m_i → ZMod 2)
    (hk : (uncachedIndices e).length ≤ k₁ + k₂) :
    (List.ofFn (phase1UncachedVec w e k₁) ++
      List.ofFn (takePad (k := k₂) ((uncachedIndices e).map w) k₁)).take
      (uncachedIndices e).length = (uncachedIndices e).map w := by
  rw [show phase1UncachedVec w e k₁ = takePad (k := k₁) ((uncachedIndices e).map w) 0 from
    funext fun j ↦ by simp [phase1UncachedVec_apply, takePad_apply]]
  simpa only [List.length_map] using take_ofFn_takePad_append
    (L := (uncachedIndices e).map w) (k₁ := k₁) (k₂ := k₂) (by simpa using hk)

private def cornerEnc₁ (m₁ m₂ k₁ n₁ : ℕ) :
    ∀ (i : Fin 2) (t : Fin n₁), (Fin (pairLen m₁ m₂ i) → ZMod 2) →
      (Fin (pairLen m₁ m₂ i) → ZMod 2) → (Fin t.val → ChannelState) → ZMod 2 :=
  fun _ t w e hist ↦ phase1Encode n₁ k₁ (phase1UncachedVec w e k₁) t hist

private def cornerEnc₂ (m₁ m₂ k₁ n₁ kRem n₂ kP2 : ℕ)
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2) :
    ∀ (i : Fin 2) (t : Fin n₂),
      (Fin (pairLen m₁ m₂ i) → ZMod 2) → (Fin (pairLen m₁ m₂ i) → ZMod 2) →
      (Fin n₁ → ChannelState) → (Fin t.val → ChannelState) → ZMod 2
  | ⟨0, _⟩, t, w, e, G₁, _ =>
      matVecMul A_bc (takePad (phase1StateBits G₁ k₁ (phase1UncachedVec w e k₁) topologyA) 0) t
  | ⟨1, _⟩, t, w, e, _, hist₂ =>
      phase1Encode n₂ kRem (takePad ((uncachedIndices e).map w) k₁) t hist₂

private def cornerEnc₃ (m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ : ℕ)
    (A₁ : Fin n₃ → Fin rA → ZMod 2) (B₁ : Fin n₃ → Fin (kC0 + kB1) → ZMod 2)
    (A₂ : Fin n₃ → Fin (kC1 + kB1 + kB2) → ZMod 2) :
    ∀ (i : Fin 2) (t : Fin n₃),
      (Fin (pairLen m₁ m₂ i) → ZMod 2) → (Fin (pairLen m₁ m₂ i) → ZMod 2) →
      (Fin n₁ → ChannelState) → (Fin n₂ → ChannelState) →
      (Fin t.val → ChannelState) → ZMod 2
  | ⟨0, _⟩, t, w, e, G₁, _, _ =>
      let u0 := phase1UncachedVec w e k₁
      matVecMul A₁ (takePad (phase1StateBits G₁ k₁ u0 topologyA) kP2) t +
        matVecMul B₁ (Fin.addCases (takePad (phase1CachedList w e) 0)
          (takePad (phase1StateBits G₁ k₁ u0 topologyB) 0)) t
  | ⟨1, _⟩, t, w, e, G₁, G₂, _ =>
      let u1 := phase1UncachedVec w e k₁
      let u1_rem : Fin kRem → ZMod 2 := takePad ((uncachedIndices e).map w) k₁
      matVecMul A₂ (Fin.addCases
        (Fin.addCases (takePad (phase1CachedList w e) 0)
          (takePad (phase1StateBits G₁ k₁ u1 topologyB) 0))
        (takePad (phase1StateBits G₂ kRem u1_rem topologyB) 0)) t

private def cornerDec (m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ : ℕ)
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2)
    (A₁ : Fin n₃ → Fin rA → ZMod 2) (B₁ : Fin n₃ → Fin (kC0 + kB1) → ZMod 2)
    (A₂ : Fin n₃ → Fin (kC1 + kB1 + kB2) → ZMod 2) :
    ∀ i : Fin 2,
      (Fin n₁ → ZMod 2) → (Fin n₂ → ZMod 2) → (Fin n₃ → ZMod 2) →
      (Fin n₁ → ChannelState) → (Fin n₂ → ChannelState) → (Fin n₃ → ChannelState) →
      (Fin (pairLen m₁ m₂ (otherUser i)) → Option (ZMod 2)) →
      (Fin (pairLen m₁ m₂ i) → ZMod 2) → (Fin (pairLen m₁ m₂ i) → ZMod 2)
  | ⟨0, _⟩, y₁, y₂, y₃, G₁, G₂, G₃, cache, e₀ =>
      let uA_P2 := Function.invFun
        (fun (u : Fin kP2 → ZMod 2) t ↦ if G₂ t = topologyC then matVecMul A_bc u t else 0)
        (fun t ↦ if G₂ t = topologyC then y₂ t else 0)
      let vSI2 : Fin (kC1 + kB1 + kB2) → ZMod 2 := Fin.addCases
        (Fin.addCases (takePad (rxPhase1CachedList cache) 0)
          (takePad (rxPhase1StateBits G₁ y₁ k₁ topologyB) 0))
        (takePad (rxPhase1StateBits G₂ y₂ kRem topologyB) 0)
      let dec3 := Function.invFun
        (fun (v : (Fin rA → ZMod 2) × (Fin (kC0 + kB1) → ZMod 2)) t ↦
          G₃ t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t))
        (fun t ↦ y₃ t - G₃ t 0 1 * matVecMul A₂ vSI2 t)
      let u0 := reconstructPhase1Vec G₁ k₁ (List.ofFn uA_P2 ++ List.ofFn dec3.1)
        (List.ofFn fun j : Fin kB1 ↦ dec3.2 (Fin.natAdd kC0 j))
        (rxPhase1StateBits G₁ y₁ k₁ topologyC)
      reconstructFullMsg e₀ (List.ofFn u0)
        (List.ofFn fun j : Fin kC0 ↦ dec3.2 (Fin.castAdd kB1 j))
  | ⟨1, _⟩, y₁, y₂, y₃, G₁, G₂, G₃, cache, e₁ =>
      let uA_P2 := Function.invFun
        (fun (u : Fin kP2 → ZMod 2) t ↦ if G₂ t = topologyB then matVecMul A_bc u t else 0)
        (fun t ↦ if G₂ t = topologyB then y₂ t else 0)
      let vSI1 : Fin (kC0 + kB1) → ZMod 2 := Fin.addCases
        (takePad (rxPhase1CachedList cache) 0) (takePad (rxPhase1StateBits G₁ y₁ k₁ topologyB) 0)
      let dec3 := Function.invFun
        (fun (v : (Fin rA → ZMod 2) × (Fin (kC1 + kB1 + kB2) → ZMod 2)) t ↦
          G₃ t 1 0 * matVecMul A₁ v.1 t + G₃ t 1 1 * matVecMul A₂ v.2 t)
        (fun t ↦ y₃ t - G₃ t 1 0 * matVecMul B₁ vSI1 t)
      let bitsA0 := (List.ofFn uA_P2 ++ List.ofFn dec3.1).take (phase1StateCount G₁ k₁ topologyA)
      let u1 := reconstructPhase1Vec G₁ k₁
        (List.zipWith (· + ·) (rxPhase1StateBits G₁ y₁ k₁ topologyA) bitsA0)
        (List.ofFn fun j : Fin kB1 ↦ dec3.2 (Fin.castAdd kB2 (Fin.natAdd kC1 j)))
        (rxPhase1StateBits G₁ y₁ k₁ topologyC)
      let u1_rem := reconstructPhase1Vec G₂ kRem
        (rxPhase1StateBits G₂ (fun t ↦ y₂ t - matVecMul A_bc uA_P2 t) kRem topologyA)
        (List.ofFn fun j : Fin kB2 ↦ dec3.2 (Fin.natAdd (kC1 + kB1) j))
        (rxPhase1StateBits G₂ y₂ kRem topologyC)
      reconstructFullMsg e₁ (List.ofFn u1 ++ List.ofFn u1_rem)
        (List.ofFn fun j : Fin kC1 ↦ dec3.2 (Fin.castAdd kB2 (Fin.castAdd kB1 j)))

private def cornerThreeStageCode (m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ : ℕ)
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2)
    (A₁ : Fin n₃ → Fin rA → ZMod 2) (B₁ : Fin n₃ → Fin (kC0 + kB1) → ZMod 2)
    (A₂ : Fin n₃ → Fin (kC1 + kB1 + kB2) → ZMod 2) :
    DelayedCSITBlockCode (n₁ + n₂ + n₃) (pairLen m₁ m₂) :=
  threeStageCode n₁ n₂ n₃
    (cornerEnc₁ m₁ m₂ k₁ n₁) (cornerEnc₂ m₁ m₂ k₁ n₁ kRem n₂ kP2 A_bc)
    (cornerEnc₃ m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A₁ B₁ A₂)
    (cornerDec m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A_bc A₁ B₁ A₂)

private def isFourSupp {N : ℕ} (G : Fin N → ChannelState) : Prop :=
  ∀ t : Fin N, G t = topologyA ∨ G t = topologyB ∨ G t = topologyC ∨ G t = topologyD

private lemma rxPhase2_topologyB_zero {m₁ m₂ k₁ n₁ kRem n₂ kP2 : ℕ}
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2) (W E : ∀ i, Fin (pairLen m₁ m₂ i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (G₂ : Fin n₂ → ChannelState) :
    rxPhase1StateBits G₂
      (stage2RxTrajectory n₁ n₂ (cornerEnc₂ m₁ m₂ k₁ n₁ kRem n₂ kP2 A_bc) W E G₁ G₂ 0)
      kRem topologyB =
      phase1StateBits G₂ kRem (takePad ((uncachedIndices (E 1)).map (W 1)) k₁) topologyB := by
  rw [rxPhase1StateBits_def, phase1StateBits_def]
  refine List.map_congr_left fun t ht ↦ ?_
  rw [stage2RxTrajectory_apply, show G₂ t = topologyB by simpa using (List.mem_filter.1 ht).2,
    receivedSignal_topologyB, otherUser_zero]; exact phase1Encode_def n₂ kRem _ t _

private lemma rxPhase2_topologyC_one {m₁ m₂ k₁ n₁ kRem n₂ kP2 : ℕ}
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2) (W E : ∀ i, Fin (pairLen m₁ m₂ i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (G₂ : Fin n₂ → ChannelState) :
    rxPhase1StateBits G₂
      (stage2RxTrajectory n₁ n₂ (cornerEnc₂ m₁ m₂ k₁ n₁ kRem n₂ kP2 A_bc) W E G₁ G₂ 1)
      kRem topologyC =
      phase1StateBits G₂ kRem (takePad ((uncachedIndices (E 1)).map (W 1)) k₁) topologyC := by
  rw [rxPhase1StateBits_def, phase1StateBits_def]
  refine List.map_congr_left fun t ht ↦ ?_
  rw [stage2RxTrajectory_apply, show G₂ t = topologyC by simpa using (List.mem_filter.1 ht).2,
    receivedSignal_topologyC]; exact phase1Encode_def n₂ kRem _ t _

private lemma rxPhase2_topologyA_clean_one {m₁ m₂ k₁ n₁ kRem n₂ kP2 : ℕ}
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2) (W E : ∀ i, Fin (pairLen m₁ m₂ i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (G₂ : Fin n₂ → ChannelState) :
    let uA_P2 : Fin kP2 → ZMod 2 :=
      takePad (phase1StateBits G₁ k₁ (phase1UncachedVec (W 0) (E 0) k₁) topologyA) 0
    rxPhase1StateBits G₂
      (fun t ↦ stage2RxTrajectory n₁ n₂ (cornerEnc₂ m₁ m₂ k₁ n₁ kRem n₂ kP2 A_bc) W E G₁ G₂ 1 t -
        matVecMul A_bc uA_P2 t)
      kRem topologyA =
      phase1StateBits G₂ kRem (takePad ((uncachedIndices (E 1)).map (W 1)) k₁) topologyA := by
  intro uA_P2; rw [rxPhase1StateBits_def, phase1StateBits_def]
  refine List.map_congr_left fun t ht ↦ ?_
  rw [stage2RxTrajectory_apply, show G₂ t = topologyA by simpa using (List.mem_filter.1 ht).2,
    receivedSignal_topologyA_eq_add]
  change (matVecMul A_bc uA_P2 t +
    phase1Encode n₂ kRem (takePad ((uncachedIndices (E 1)).map (W 1)) k₁) t (causalPrefix G₂ t)) -
    matVecMul A_bc uA_P2 t = _
  rw [add_sub_cancel_left, phase1Encode_def]

private lemma cornerThreeStageCode_decodedMsg_zero {m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ :
    ℕ}
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2) (A₁ : Fin n₃ → Fin rA → ZMod 2)
    (B₁ : Fin n₃ → Fin (kC0 + kB1) → ZMod 2) (A₂ : Fin n₃ → Fin (kC1 + kB1 + kB2) → ZMod 2)
    (ω : CodeSample (n₁ + n₂ + n₃) (pairLen m₁ m₂))
    (hU0 : (uncachedIndices (ω.2.1 0)).length ≤ k₁) (hC0 : (cachedIndices (ω.2.1 0)).length ≤ kC0)
    (hSupp1 : isFourSupp (ω.2.2 ∘ stage1Emb n₁ n₂ n₃))
    (hNonD1 : k₁ ≤ totalNonD (ω.2.2 ∘ stage1Emb n₁ n₂ n₃))
    (hA1 : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyA ≤ kP2 + rA)
    (hB1 : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyB ≤ kB1)
    (hInjBC : Function.Injective fun (u : Fin kP2 → ZMod 2) t ↦
      if (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) t = topologyC then matVecMul A_bc u t else 0)
    (hInjSup : Function.Injective fun (v : (Fin rA → ZMod 2) × (Fin (kC0 + kB1) → ZMod 2)) t ↦
      (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t)) :
    (cornerThreeStageCode m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A_bc A₁ B₁ A₂).decodedMsg
      ω 0 = ω.1 0 := by
  let G₁ := ω.2.2 ∘ stage1Emb n₁ n₂ n₃; let G₂ := ω.2.2 ∘ stage2Emb n₁ n₂ n₃
  let G₃ := ω.2.2 ∘ stage3Emb n₁ n₂ n₃
  let u : ∀ _ : Fin 2, Fin k₁ → ZMod 2 := fun j ↦ phase1UncachedVec (ω.1 j) (ω.2.1 j) k₁
  let u1_rem : Fin kRem → ZMod 2 := takePad ((uncachedIndices (ω.2.1 1)).map (ω.1 1)) k₁
  let uA_P2 : Fin kP2 → ZMod 2 := takePad (phase1StateBits G₁ k₁ (u 0) topologyA) 0
  let vA : Fin rA → ZMod 2 := takePad (phase1StateBits G₁ k₁ (u 0) topologyA) kP2
  let vC0 : Fin kC0 → ZMod 2 := takePad (phase1CachedList (ω.1 0) (ω.2.1 0)) 0
  let vB0 : Fin kB1 → ZMod 2 := takePad (phase1StateBits G₁ k₁ (u 0) topologyB) 0
  let vSI1 : Fin (kC0 + kB1) → ZMod 2 := Fin.addCases vC0 vB0
  let vSI2 : Fin (kC1 + kB1 + kB2) → ZMod 2 := Fin.addCases
    (Fin.addCases (takePad (phase1CachedList (ω.1 1) (ω.2.1 1)) 0)
      (takePad (phase1StateBits G₁ k₁ (u 1) topologyB) 0))
    (takePad (phase1StateBits G₂ kRem u1_rem topologyB) 0)
  let y₁ := stage1RxTrajectory n₁ (cornerEnc₁ m₁ m₂ k₁ n₁) ω.1 ω.2.1 G₁ 0
  let y₂ := stage2RxTrajectory n₁ n₂ (cornerEnc₂ m₁ m₂ k₁ n₁ kRem n₂ kP2 A_bc) ω.1 ω.2.1 G₁ G₂ 0
  let y₃ := stage3RxTrajectory n₁ n₂ n₃
    (cornerEnc₃ m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A₁ B₁ A₂) ω.1 ω.2.1 G₁ G₂ G₃ 0
  have hy₁_eq : y₁ = stage1RxTrajectory n₁
      (fun j t _ _ hist ↦ phase1Encode n₁ k₁ (u j) t hist) ω.1 ω.2.1 G₁ 0 :=
    stage1RxTrajectory_phase1Encode _ ω.1 ω.2.1 G₁ 0
  have huA_P2 : Function.invFun (fun (u' : Fin kP2 → ZMod 2) t ↦
      if G₂ t = topologyC then matVecMul A_bc u' t else 0)
      (fun t ↦ if G₂ t = topologyC then y₂ t else 0) = uA_P2 := by
    rw [show (fun t ↦ if G₂ t = topologyC then y₂ t else 0) =
        fun t ↦ if G₂ t = topologyC then matVecMul A_bc uA_P2 t else 0 from funext fun t ↦ by
      split_ifs with hGt
      · rw [show y₂ t = _ from stage2RxTrajectory_apply n₁ n₂ _ ω.1 ω.2.1 G₁ G₂ 0 t,
          hGt, receivedSignal_topologyC]; rfl
      · rfl]
    exact Function.leftInverse_invFun hInjBC uA_P2
  have hvSI2 : Fin.addCases (Fin.addCases
      (takePad (k := kC1) (rxPhase1CachedList (cacheSideInfo ω (otherUser 0))) 0)
      (takePad (k := kB1) (rxPhase1StateBits G₁ y₁ k₁ topologyB) 0))
      (takePad (k := kB2) (rxPhase1StateBits G₂ y₂ kRem topologyB) 0) = vSI2 := by
    rw [rxPhase1CachedList_cacheSideInfo, hy₁_eq, rxPhase1StateBits_topologyB,
      rxPhase2_topologyB_zero, otherUser_zero]
  have hdec3 : Function.invFun (fun (v : (Fin rA → ZMod 2) × (Fin (kC0 + kB1) → ZMod 2)) t ↦
      G₃ t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t))
      (fun t ↦ y₃ t - G₃ t 0 1 * matVecMul A₂ vSI2 t) = (vA, vSI1) := by
    rw [show (fun t ↦ y₃ t - G₃ t 0 1 * matVecMul A₂ vSI2 t) =
        fun t ↦ G₃ t 0 0 * (matVecMul A₁ vA t + matVecMul B₁ vSI1 t) from funext fun t ↦ by
      rw [show y₃ t = _ from stage3RxTrajectory_apply n₁ n₂ n₃ _ ω.1 ω.2.1 G₁ G₂ G₃ 0 t,
        receivedSignal_def, otherUser_zero]; exact add_sub_cancel_right _ _]
    exact Function.leftInverse_invFun hInjSup (vA, vSI1)
  rw [cornerThreeStageCode, decodedMsg_threeStageCode]
  change cornerDec m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A_bc A₁ B₁ A₂ 0
    y₁ y₂ y₃ G₁ G₂ G₃ (cacheSideInfo ω (otherUser 0)) (ω.2.1 0) = ω.1 0
  dsimp only [cornerDec]; rw [huA_P2, hvSI2, hdec3]
  have hu0 : reconstructPhase1Vec G₁ k₁ (List.ofFn uA_P2 ++ List.ofFn vA)
      (List.ofFn fun j : Fin kB1 ↦ vSI1 (Fin.natAdd kC0 j))
      (rxPhase1StateBits G₁ y₁ k₁ topologyC) = u 0 := by
    refine reconstructPhase1Vec_eq hNonD1 hSupp1 ?_ ?_ ?_
    · simpa only [length_phase1StateBits] using take_ofFn_takePad_append
        (L := phase1StateBits G₁ k₁ (u 0) topologyA)
          (by simpa only [length_phase1StateBits] using hA1)
    · rw [show (fun j : Fin kB1 ↦ vSI1 (Fin.natAdd kC0 j)) = vB0 from funext fun j ↦ by simp [vSI1]]
      simpa only [length_phase1StateBits] using take_ofFn_takePad_zero
        (L := phase1StateBits G₁ k₁ (u 0) topologyB)
          (by simpa only [length_phase1StateBits] using hB1)
    · rw [hy₁_eq, rxPhase1StateBits_topologyC, ← length_phase1StateBits G₁ k₁ (u 0) topologyC,
        List.take_length]
  rw [hu0]
  refine reconstructFullMsg_eq (ω.2.1 0) (ω.1 0) (take_ofFn_phase1UncachedVec _ _ hU0) ?_
  rw [show (fun j : Fin kC0 ↦ vSI1 (Fin.castAdd kB1 j)) = vC0 from funext fun j ↦ by simp [vSI1],
    ← length_phase1CachedList (ω.1 0) (ω.2.1 0), ← phase1CachedList_def]
  exact take_ofFn_takePad_zero (by simpa only [length_phase1CachedList] using hC0)

private lemma cornerThreeStageCode_decodedMsg_one {m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ :
    ℕ}
    (A_bc : Fin n₂ → Fin kP2 → ZMod 2) (A₁ : Fin n₃ → Fin rA → ZMod 2)
    (B₁ : Fin n₃ → Fin (kC0 + kB1) → ZMod 2) (A₂ : Fin n₃ → Fin (kC1 + kB1 + kB2) → ZMod 2)
    (ω : CodeSample (n₁ + n₂ + n₃) (pairLen m₁ m₂))
    (hU1 : (uncachedIndices (ω.2.1 1)).length ≤ k₁ + kRem)
    (hC1 : (cachedIndices (ω.2.1 1)).length ≤ kC1)
    (hSupp1 : isFourSupp (ω.2.2 ∘ stage1Emb n₁ n₂ n₃))
    (hNonD1 : k₁ ≤ totalNonD (ω.2.2 ∘ stage1Emb n₁ n₂ n₃))
    (hA1 : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyA ≤ kP2 + rA)
    (hB1 : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyB ≤ kB1)
    (hSupp2 : isFourSupp (ω.2.2 ∘ stage2Emb n₁ n₂ n₃))
    (hNonD2 : kRem ≤ totalNonD (ω.2.2 ∘ stage2Emb n₁ n₂ n₃))
    (hB2 : phase1StateCount (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) kRem topologyB ≤ kB2)
    (hInjBC : Function.Injective fun (u : Fin kP2 → ZMod 2) t ↦
      if (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) t = topologyB then matVecMul A_bc u t else 0)
    (hInjSup : Function.Injective fun (v : (Fin rA → ZMod 2) × (Fin (kC1 + kB1 + kB2) → ZMod 2))
      t ↦ (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) t 1 0 * matVecMul A₁ v.1 t +
        (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) t 1 1 * matVecMul A₂ v.2 t) :
    (cornerThreeStageCode m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A_bc A₁ B₁ A₂).decodedMsg
      ω 1 = ω.1 1 := by
  let G₁ := ω.2.2 ∘ stage1Emb n₁ n₂ n₃; let G₂ := ω.2.2 ∘ stage2Emb n₁ n₂ n₃
  let G₃ := ω.2.2 ∘ stage3Emb n₁ n₂ n₃
  let u : ∀ _ : Fin 2, Fin k₁ → ZMod 2 := fun j ↦ phase1UncachedVec (ω.1 j) (ω.2.1 j) k₁
  let u1_rem : Fin kRem → ZMod 2 := takePad ((uncachedIndices (ω.2.1 1)).map (ω.1 1)) k₁
  let uA_P2 : Fin kP2 → ZMod 2 := takePad (phase1StateBits G₁ k₁ (u 0) topologyA) 0
  let vA : Fin rA → ZMod 2 := takePad (phase1StateBits G₁ k₁ (u 0) topologyA) kP2
  let vSI1 : Fin (kC0 + kB1) → ZMod 2 := Fin.addCases
    (takePad (phase1CachedList (ω.1 0) (ω.2.1 0)) 0)
    (takePad (phase1StateBits G₁ k₁ (u 0) topologyB) 0)
  let vC1 : Fin kC1 → ZMod 2 := takePad (phase1CachedList (ω.1 1) (ω.2.1 1)) 0
  let vB1_1 : Fin kB1 → ZMod 2 := takePad (phase1StateBits G₁ k₁ (u 1) topologyB) 0
  let vB1_2 : Fin kB2 → ZMod 2 := takePad (phase1StateBits G₂ kRem u1_rem topologyB) 0
  let vSI2 : Fin (kC1 + kB1 + kB2) → ZMod 2 := Fin.addCases (Fin.addCases vC1 vB1_1) vB1_2
  let y₁ := stage1RxTrajectory n₁ (cornerEnc₁ m₁ m₂ k₁ n₁) ω.1 ω.2.1 G₁ 1
  let y₂ := stage2RxTrajectory n₁ n₂ (cornerEnc₂ m₁ m₂ k₁ n₁ kRem n₂ kP2 A_bc) ω.1 ω.2.1 G₁ G₂ 1
  let y₃ := stage3RxTrajectory n₁ n₂ n₃
    (cornerEnc₃ m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A₁ B₁ A₂) ω.1 ω.2.1 G₁ G₂ G₃ 1
  have hy₁_eq : y₁ = stage1RxTrajectory n₁
      (fun j t _ _ hist ↦ phase1Encode n₁ k₁ (u j) t hist) ω.1 ω.2.1 G₁ 1 :=
    stage1RxTrajectory_phase1Encode _ ω.1 ω.2.1 G₁ 1
  have huA_P2 : Function.invFun (fun (u' : Fin kP2 → ZMod 2) t ↦
      if G₂ t = topologyB then matVecMul A_bc u' t else 0)
      (fun t ↦ if G₂ t = topologyB then y₂ t else 0) = uA_P2 := by
    rw [show (fun t ↦ if G₂ t = topologyB then y₂ t else 0) =
        fun t ↦ if G₂ t = topologyB then matVecMul A_bc uA_P2 t else 0 from funext fun t ↦ by
      split_ifs with hGt
      · rw [show y₂ t = _ from stage2RxTrajectory_apply n₁ n₂ _ ω.1 ω.2.1 G₁ G₂ 1 t,
          hGt, receivedSignal_topologyB, otherUser_one]; rfl
      · rfl]
    exact Function.leftInverse_invFun hInjBC uA_P2
  have hvSI1 : Fin.addCases
      (takePad (k := kC0) (rxPhase1CachedList (cacheSideInfo ω (otherUser 1))) 0)
      (takePad (k := kB1) (rxPhase1StateBits G₁ y₁ k₁ topologyB) 0) = vSI1 := by
    rw [rxPhase1CachedList_cacheSideInfo, hy₁_eq, rxPhase1StateBits_topologyB, otherUser_one]
  have hdec3 : Function.invFun (fun (v : (Fin rA → ZMod 2) × (Fin (kC1 + kB1 + kB2) → ZMod 2))
      t ↦ G₃ t 1 0 * matVecMul A₁ v.1 t + G₃ t 1 1 * matVecMul A₂ v.2 t)
      (fun t ↦ y₃ t - G₃ t 1 0 * matVecMul B₁ vSI1 t) = (vA, vSI2) := by
    rw [show (fun t ↦ y₃ t - G₃ t 1 0 * matVecMul B₁ vSI1 t) =
        fun t ↦ G₃ t 1 0 * matVecMul A₁ vA t + G₃ t 1 1 * matVecMul A₂ vSI2 t from funext fun t ↦ by
      rw [show y₃ t = _ from stage3RxTrajectory_apply n₁ n₂ n₃ _ ω.1 ω.2.1 G₁ G₂ G₃ 1 t,
        receivedSignal_def, otherUser_one]
      change G₃ t 1 1 * matVecMul A₂ vSI2 t +
        G₃ t 1 0 * (matVecMul A₁ vA t + matVecMul B₁ vSI1 t) - G₃ t 1 0 * matVecMul B₁ vSI1 t = _
      ring]
    exact Function.leftInverse_invFun hInjSup (vA, vSI2)
  rw [cornerThreeStageCode, decodedMsg_threeStageCode]
  change cornerDec m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A_bc A₁ B₁ A₂ 1
    y₁ y₂ y₃ G₁ G₂ G₃ (cacheSideInfo ω (otherUser 1)) (ω.2.1 1) = ω.1 1
  dsimp only [cornerDec]; rw [huA_P2, hvSI1, hdec3]
  have hu1 : reconstructPhase1Vec G₁ k₁
      (List.zipWith (· + ·) (rxPhase1StateBits G₁ y₁ k₁ topologyA)
        ((List.ofFn uA_P2 ++ List.ofFn vA).take (phase1StateCount G₁ k₁ topologyA)))
      (List.ofFn fun j : Fin kB1 ↦ vSI2 (Fin.castAdd kB2 (Fin.natAdd kC1 j)))
      (rxPhase1StateBits G₁ y₁ k₁ topologyC) = u 1 := by
    refine reconstructPhase1Vec_eq hNonD1 hSupp1 ?_ ?_ ?_
    · have hA0 : (List.ofFn uA_P2 ++ List.ofFn vA).take (phase1StateCount G₁ k₁ topologyA) =
          phase1StateBits G₁ k₁ (u 0) topologyA := by
        simpa only [length_phase1StateBits] using take_ofFn_takePad_append
          (L := phase1StateBits G₁ k₁ (u 0) topologyA)
            (by simpa only [length_phase1StateBits] using hA1)
      rw [hA0, hy₁_eq, rxPhase1StateBits_topologyA, zipWith_add_cancel_left (by simp),
        ← length_phase1StateBits G₁ k₁ (u 1) topologyA, List.take_length]
    · rw [show (fun j : Fin kB1 ↦ vSI2 (Fin.castAdd kB2 (Fin.natAdd kC1 j))) = vB1_1 from
        funext fun j ↦ by simp [vSI2]]
      simpa only [length_phase1StateBits] using take_ofFn_takePad_zero
        (L := phase1StateBits G₁ k₁ (u 1) topologyB)
          (by simpa only [length_phase1StateBits] using hB1)
    · rw [hy₁_eq, rxPhase1StateBits_topologyC, ← length_phase1StateBits G₁ k₁ (u 1) topologyC,
        List.take_length]
  have hu1_rem : reconstructPhase1Vec G₂ kRem
      (rxPhase1StateBits G₂ (fun t ↦ y₂ t - matVecMul A_bc uA_P2 t) kRem topologyA)
      (List.ofFn fun j : Fin kB2 ↦ vSI2 (Fin.natAdd (kC1 + kB1) j))
      (rxPhase1StateBits G₂ y₂ kRem topologyC) = u1_rem := by
    refine reconstructPhase1Vec_eq hNonD2 hSupp2 ?_ ?_ ?_
    · rw [rxPhase2_topologyA_clean_one, ← length_phase1StateBits G₂ kRem u1_rem topologyA,
        List.take_length]
    · rw [show (fun j : Fin kB2 ↦ vSI2 (Fin.natAdd (kC1 + kB1) j)) = vB1_2 from
        funext fun j ↦ by simp [vSI2]]
      simpa only [length_phase1StateBits] using take_ofFn_takePad_zero
        (L := phase1StateBits G₂ kRem u1_rem topologyB)
        (by simpa only [length_phase1StateBits] using hB2)
    · rw [rxPhase2_topologyC_one, ← length_phase1StateBits G₂ kRem u1_rem topologyC,
        List.take_length]
  rw [hu1, hu1_rem]
  refine reconstructFullMsg_eq (ω.2.1 1) (ω.1 1) (take_ofFn_phase1UncachedVec_append _ _ hU1) ?_
  rw [show (fun j : Fin kC1 ↦ vSI2 (Fin.castAdd kB2 (Fin.castAdd kB1 j))) = vC1 from
    funext fun j ↦ by simp [vSI2], ← length_phase1CachedList (ω.1 1) (ω.2.1 1),
    ← phase1CachedList_def]
  exact take_ofFn_takePad_zero (by simpa only [length_phase1CachedList] using hC1)

end CornerThreeStageCode

/-! ### Section 3: Probabilistic error bound for fixed blocklength -/

section CornerProbabilisticBound

private lemma prob_filter_mono {α : Type*} [Fintype α] (p : PMF α)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a → Q a) :
    (∑ a : α with P a, (p a).toReal) ≤ ∑ a : α with Q a, (p a).toReal :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ a, hPQ a (Finset.mem_filter.1 ha).2⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

private lemma pmf_prob_or_le {α : Type*} [Fintype α] (p : PMF α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ a : α with P a ∨ Q a, (p a).toReal) ≤
      (∑ a : α with P a, (p a).toReal) + (∑ a : α with Q a, (p a).toReal) := by
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by
    by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ, ENNReal.toReal_nonneg]

private lemma pmf_prob_or4_le {α : Type*} [Fintype α] (p : PMF α)
    (P₁ P₂ P₃ P₄ : α → Prop) [DecidablePred P₁] [DecidablePred P₂]
    [DecidablePred P₃] [DecidablePred P₄] :
    (∑ a : α with (P₁ a ∨ P₂ a) ∨ (P₃ a ∨ P₄ a), (p a).toReal) ≤
      (∑ a : α with P₁ a, (p a).toReal) + (∑ a : α with P₂ a, (p a).toReal) +
      (∑ a : α with P₃ a, (p a).toReal) + (∑ a : α with P₄ a, (p a).toReal) := by
  have h1 := pmf_prob_or_le p (fun a ↦ P₁ a ∨ P₂ a) (fun a ↦ P₃ a ∨ P₄ a)
  have h2 := pmf_prob_or_le p P₁ P₂; have h3 := pmf_prob_or_le p P₃ P₄; linarith

private lemma prob_not_fourSupp_eq_zero {N : ℕ} (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    [DecidablePred fun G : Fin N → ChannelState ↦ ¬ isFourSupp G] :
    (∑ G : Fin N → ChannelState with ¬ isFourSupp G,
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) = 0 := by
  refine Finset.sum_eq_zero fun G hG ↦ ?_
  by_cases h0 : PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G = 0
  · simp [h0]
  · exact absurd (fourTopologyPMF_support_eq δ hδ0 hδ1 h0) (Finset.mem_filter.1 hG).2

private lemma nat_lt_floor_le {c : ℕ} {x : ℝ} (h : c < ⌊x⌋₊) : (c : ℝ) ≤ x := by
  have hx : 0 ≤ x := by linarith [Nat.floor_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le c) h)]
  exact ((Nat.cast_lt (α := ℝ)).2 h).le.trans (Nat.floor_le hx)

private lemma decodingErrorProb_castBlock {n n' : ℕ} {m : Fin 2 → ℕ} (hn : n = n')
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (c : DelayedCSITBlockCode n m) (i : Fin 2) :
    (hn ▸ c : DelayedCSITBlockCode n' m).decodingErrorProb P_G ε hε0 hε1 i =
      c.decodingErrorProb P_G ε hε0 hε1 i := by subst hn; rfl

private lemma exists_cornerCode_error_le
    (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {t_dev : ℝ} (ht : 0 < t_dev)
    (m₁ m₂ k₁ n₁ kRem n₂ cBC kP2 aMax1 kB1 kB2 kC0 kC1 n₃ cAC cABC : ℕ)
    (hk1 : (m₁ : ℝ) * ε + t_dev ≤ (k₁ : ℝ)) (hkC0 : (m₁ : ℝ) * (1 - ε) + t_dev ≤ (kC0 : ℝ))
    (hk1Rem : (m₂ : ℝ) * ε + t_dev ≤ ((k₁ + kRem : ℕ) : ℝ))
    (hkC1 : (m₂ : ℝ) * (1 - ε) + t_dev ≤ (kC1 : ℝ))
    (hn1 : (k₁ : ℝ) + t_dev ≤ (n₁ : ℝ) * (1 - δ ^ 2))
    (haMax1 : (n₁ : ℝ) * (1 - δ) ^ 2 + t_dev ≤ (aMax1 : ℝ))
    (hkB1 : (n₁ : ℝ) * (δ * (1 - δ)) + t_dev ≤ (kB1 : ℝ))
    (hn2 : (kRem : ℝ) + t_dev ≤ (n₂ : ℝ) * (1 - δ ^ 2))
    (hkB2 : (n₂ : ℝ) * (δ * (1 - δ)) + t_dev ≤ (kB2 : ℝ))
    (hcBC : cBC = ⌊(n₂ : ℝ) * (δ * (1 - δ)) - t_dev⌋₊)
    (hcAC : cAC = ⌊(n₃ : ℝ) * (1 - δ) - t_dev⌋₊)
    (hcABC : cABC = ⌊(n₃ : ℝ) * (1 - δ ^ 2) - t_dev⌋₊) :
    ∃ code : DelayedCSITBlockCode (n₁ + n₂ + n₃) (pairLen m₁ m₂),
      ∀ i : Fin 2, code.decodingErrorProb (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) i ≤
        (2 * (m₁ : ℝ) + 2 * (m₂ : ℝ) + 3 * (n₁ : ℝ) + 4 * (n₂ : ℝ) + 3 * (n₃ : ℝ)) /
          (4 * t_dev ^ 2) +
        2 * (((2 : ℝ) ^ kP2 - 1) / (2 : ℝ) ^ cBC) +
        ((2 : ℝ) ^ ((aMax1 - kP2) + (kC0 + kB1)) - 1) / (2 : ℝ) ^ cAC +
        ((2 : ℝ) ^ (aMax1 - kP2) - 1) / (2 : ℝ) ^ cAC +
        ((2 : ℝ) ^ (kC1 + kB1 + kB2) - 1) / (2 : ℝ) ^ cAC +
        (((2 : ℝ) ^ (aMax1 - kP2) - 1) * ((2 : ℝ) ^ (kC1 + kB1 + kB2) - 1)) /
          (2 : ℝ) ^ cABC := by
  classical
  let rA := aMax1 - kP2; let ℓ₁ := kC0 + kB1; let ℓ₂ := kC1 + kB1 + kB2
  obtain ⟨A_bc, hAbc⟩ := exists_linearBroadcastMatrix n₂ kP2 cBC cBC δ hδ0 hδ1.le
  obtain ⟨A₁, B₁, A₂, hSup⟩ :=
    exists_linearSuperpositionCode n₃ rA ℓ₁ ℓ₂ cAC cAC cABC δ hδ0 hδ1.le
  refine ⟨cornerThreeStageCode m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃ A_bc A₁ B₁ A₂,
    fun i ↦ ?_⟩
  let P_G := fourTopologyPMF δ hδ0 hδ1.le
  let P := codeJointPMF P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) (n₁ + n₂ + n₃) (pairLen m₁ m₂)
  let Bad₁ (ω : CodeSample (n₁ + n₂ + n₃) (pairLen m₁ m₂)) : Prop :=
    (k₁ < (uncachedIndices (ω.2.1 0)).length ∨ kC0 < (cachedIndices (ω.2.1 0)).length) ∨
    (k₁ + kRem < (uncachedIndices (ω.2.1 1)).length ∨ kC1 < (cachedIndices (ω.2.1 1)).length)
  let BadP1 (G : Fin n₁ → ChannelState) : Prop :=
    (¬ isFourSupp G ∨ totalNonD G < k₁) ∨
    (aMax1 < countState G topologyA ∨ kB1 < countState G topologyB)
  let BadBC (G : Fin n₂ → ChannelState) : Prop :=
    cBC ≤ countState G topologyB ∧ cBC ≤ countState G topologyC ∧
    (¬ Function.Injective (fun (u : Fin kP2 → ZMod 2) t ↦
        if G t = topologyC then matVecMul A_bc u t else 0) ∨
     ¬ Function.Injective (fun (u : Fin kP2 → ZMod 2) t ↦
        if G t = topologyB then matVecMul A_bc u t else 0))
  let BadP2 (G : Fin n₂ → ChannelState) : Prop :=
    ((¬ isFourSupp G ∨ totalNonD G < kRem) ∨
      (kB2 < countState G topologyB ∨ countState G topologyB < cBC)) ∨
    (countState G topologyC < cBC ∨ BadBC G)
  let Bad₂ (ω : CodeSample (n₁ + n₂ + n₃) (pairLen m₁ m₂)) : Prop :=
    BadP1 (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) ∨ BadP2 (ω.2.2 ∘ stage2Emb n₁ n₂ n₃)
  let BadSup (G : Fin n₃ → ChannelState) : Prop :=
    cAC ≤ countState G topologyA + countState G topologyC ∧
    cAC ≤ countState G topologyA + countState G topologyB ∧
    cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC ∧
    (¬ Function.Injective (fun (v : (Fin rA → ZMod 2) × (Fin ℓ₁ → ZMod 2)) t ↦
        G t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t)) ∨
     ¬ Function.Injective (fun (v : (Fin rA → ZMod 2) × (Fin ℓ₂ → ZMod 2)) t ↦
        G t 1 0 * matVecMul A₁ v.1 t + G t 1 1 * matVecMul A₂ v.2 t))
  let BadP3 (G : Fin n₃ → ChannelState) : Prop :=
    (countState G topologyA + countState G topologyC < cAC ∨
     countState G topologyA + countState G topologyB < cAC) ∨
    (countState G topologyA + countState G topologyB + countState G topologyC < cABC ∨ BadSup G)
  let Bad₃ (ω : CodeSample (n₁ + n₂ + n₃) (pairLen m₁ m₂)) : Prop :=
    BadP3 (ω.2.2 ∘ stage3Emb n₁ n₂ n₃)
  have hBad : ∀ ω, (cornerThreeStageCode m₁ m₂ k₁ n₁ kRem n₂ kP2 rA kC0 kB1 kC1 kB2 n₃
      A_bc A₁ B₁ A₂).decodedMsg ω i ≠ ω.1 i → Bad₁ ω ∨ Bad₂ ω ∨ Bad₃ ω := by
    intro ω hne; by_contra hall
    dsimp only [Bad₁, Bad₂, Bad₃, BadP1, BadP2, BadP3] at hall; push Not at hall
    rcases hall with ⟨⟨⟨hU0, hC0⟩, ⟨hU1, hC1⟩⟩,
      ⟨⟨⟨hSupp1, hNonD1⟩, ⟨hA1', hB1'⟩⟩, ⟨⟨⟨hSupp2, hNonD2⟩, ⟨hB2', hCB⟩⟩, ⟨hCC, hBC⟩⟩⟩,
      ⟨⟨hCAC3, hCAB3⟩, ⟨hCABC3, hSup'⟩⟩⟩
    have hA1 : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyA ≤ kP2 + rA :=
      (phase1StateCount_le_countState _ _ _).trans (hA1'.trans (by dsimp only [rA]; omega))
    have hB1 : phase1StateCount (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) k₁ topologyB ≤ kB1 :=
      (phase1StateCount_le_countState _ _ _).trans hB1'
    have hB2 : phase1StateCount (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) kRem topologyB ≤ kB2 :=
      (phase1StateCount_le_countState _ _ _).trans hB2'
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hne (cornerThreeStageCode_decodedMsg_zero A_bc A₁ B₁ A₂ ω hU0 hC0 hSupp1 hNonD1 hA1
        hB1 (by_contra fun h ↦ hBC ⟨hCB, hCC, Or.inl h⟩)
        (by_contra fun h ↦ hSup' ⟨hCAC3, hCAB3, hCABC3, Or.inl h⟩))
    · exact hne (cornerThreeStageCode_decodedMsg_one A_bc A₁ B₁ A₂ ω hU1 hC1 hSupp1 hNonD1 hA1
        hB1 hSupp2 hNonD2 hB2 (by_contra fun h ↦ hBC ⟨hCB, hCC, Or.inr h⟩)
        (by_contra fun h ↦ hSup' ⟨hCAC3, hCAB3, hCABC3, Or.inr h⟩))
  have hmain := decodingErrorProb_threeStageCode_le n₁ n₂ n₃ _ _ _ _ P_G (fun _ ↦ ε)
    (fun _ ↦ hε0) (fun _ ↦ hε1) i Bad₁ Bad₂ Bad₃ hBad
  have hB1_le : (∑ ω with Bad₁ ω, (P ω).toReal) ≤
      2 * ((m₁ : ℝ) / (4 * t_dev ^ 2)) + 2 * ((m₂ : ℝ) / (4 * t_dev ^ 2)) := by
    have s4 := pmf_prob_or4_le P (fun ω ↦ k₁ < (uncachedIndices (ω.2.1 0)).length)
      (fun ω ↦ kC0 < (cachedIndices (ω.2.1 0)).length)
      (fun ω ↦ k₁ + kRem < (uncachedIndices (ω.2.1 1)).length)
      (fun ω ↦ kC1 < (cachedIndices (ω.2.1 1)).length)
    have hp1 := (prob_filter_mono P fun ω (h : k₁ < _) ↦ hk1.trans (Nat.cast_lt.2 h).le).trans
      (prob_uncached_upper_le P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) _ (pairLen m₁ m₂) 0 ht)
    have hp2 := (prob_filter_mono P fun ω (h : kC0 < _) ↦ hkC0.trans (Nat.cast_lt.2 h).le).trans
      (prob_cached_upper_le P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) _ (pairLen m₁ m₂) 0 ht)
    have hp3 := (prob_filter_mono P fun ω (h : k₁ + kRem < _) ↦
      hk1Rem.trans (Nat.cast_lt.2 h).le).trans
      (prob_uncached_upper_le P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) _ (pairLen m₁ m₂) 1 ht)
    have hp4 := (prob_filter_mono P fun ω (h : kC1 < _) ↦ hkC1.trans (Nat.cast_lt.2 h).le).trans
      (prob_cached_upper_le P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) _ (pairLen m₁ m₂) 1 ht)
    dsimp only [Bad₁, pairLen] at s4 hp1 hp2 hp3 hp4 ⊢; linarith
  have hP1_le : (∑ G : Fin n₁ → ChannelState with BadP1 G,
      (PMF.pi (fun _ : Fin n₁ ↦ P_G) G).toReal) ≤ 3 * ((n₁ : ℝ) / (4 * t_dev ^ 2)) := by
    let Q := PMF.pi (fun _ : Fin n₁ ↦ P_G)
    have s4 := pmf_prob_or4_le Q (fun G ↦ ¬ isFourSupp G) (fun G ↦ totalNonD G < k₁)
      (fun G ↦ aMax1 < countState G topologyA) (fun G ↦ kB1 < countState G topologyB)
    have h0 := prob_not_fourSupp_eq_zero (N := n₁) δ hδ0 hδ1.le
    have h1 := (prob_filter_mono Q fun G (h : totalNonD G < k₁) ↦ by
      linarith [(Nat.cast_lt (α := ℝ)).2 h]).trans (prob_totalNonD_lower_le n₁ δ hδ0 hδ1.le ht)
    have h2 := (prob_filter_mono Q fun G (h : aMax1 < countState G topologyA) ↦ by
      rw [toReal_fourTopologyPMF_topologyA]; linarith [(Nat.cast_lt (α := ℝ)).2 h]).trans
      (prob_countState_upper_le n₁ δ hδ0 hδ1.le topologyA ht)
    have h3 := (prob_filter_mono Q fun G (h : kB1 < countState G topologyB) ↦ by
      rw [toReal_fourTopologyPMF_topologyB]; linarith [(Nat.cast_lt (α := ℝ)).2 h]).trans
      (prob_countState_upper_le n₁ δ hδ0 hδ1.le topologyB ht)
    dsimp only [BadP1, Q, P_G] at s4 h1 h2 h3 ⊢; linarith
  have hP2_le : (∑ G : Fin n₂ → ChannelState with BadP2 G,
      (PMF.pi (fun _ : Fin n₂ ↦ P_G) G).toReal) ≤
      4 * ((n₂ : ℝ) / (4 * t_dev ^ 2)) + 2 * (((2 : ℝ) ^ kP2 - 1) / (2 : ℝ) ^ cBC) := by
    let Q := PMF.pi (fun _ : Fin n₂ ↦ P_G)
    have s1 := pmf_prob_or_le Q
      (fun G ↦ (¬ isFourSupp G ∨ totalNonD G < kRem) ∨
        (kB2 < countState G topologyB ∨ countState G topologyB < cBC))
      (fun G ↦ countState G topologyC < cBC ∨ BadBC G)
    have s4 := pmf_prob_or4_le Q (fun G ↦ ¬ isFourSupp G) (fun G ↦ totalNonD G < kRem)
      (fun G ↦ kB2 < countState G topologyB) (fun G ↦ countState G topologyB < cBC)
    have s2 := pmf_prob_or_le Q (fun G ↦ countState G topologyC < cBC) BadBC
    have h0 := prob_not_fourSupp_eq_zero (N := n₂) δ hδ0 hδ1.le
    have h1 := (prob_filter_mono Q fun G (h : totalNonD G < kRem) ↦ by
      linarith [(Nat.cast_lt (α := ℝ)).2 h]).trans (prob_totalNonD_lower_le n₂ δ hδ0 hδ1.le ht)
    have h2 := (prob_filter_mono Q fun G (h : kB2 < countState G topologyB) ↦ by
      rw [toReal_fourTopologyPMF_topologyB]; linarith [(Nat.cast_lt (α := ℝ)).2 h]).trans
      (prob_countState_upper_le n₂ δ hδ0 hδ1.le topologyB ht)
    have h3 := (prob_filter_mono Q fun G (h : countState G topologyB < cBC) ↦ by
      rw [toReal_fourTopologyPMF_topologyB]; rw [hcBC] at h; exact nat_lt_floor_le h).trans
      (prob_countState_lower_le n₂ δ hδ0 hδ1.le topologyB ht)
    have h4 := (prob_filter_mono Q fun G (h : countState G topologyC < cBC) ↦ by
      rw [toReal_fourTopologyPMF_topologyC]; rw [hcBC] at h; exact nat_lt_floor_le h).trans
      (prob_countState_lower_le n₂ δ hδ0 hδ1.le topologyC ht)
    dsimp only [BadP2, BadBC, Q, P_G] at s1 s4 s2 h1 h2 h3 h4 ⊢; linarith
  have hB2_le := (pmf_prob_or_le P (fun ω ↦ BadP1 (ω.2.2 ∘ stage1Emb n₁ n₂ n₃))
    (fun ω ↦ BadP2 (ω.2.2 ∘ stage2Emb n₁ n₂ n₃))).trans (add_le_add
    ((codeJointPMF_prob_event_channel_block P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
      (n₁ + n₂ + n₃) (pairLen m₁ m₂) (stage1Emb n₁ n₂ n₃) BadP1).trans_le hP1_le)
    ((codeJointPMF_prob_event_channel_block P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
      (n₁ + n₂ + n₃) (pairLen m₁ m₂) (stage2Emb n₁ n₂ n₃) BadP2).trans_le hP2_le))
  have hB3_le : (∑ ω with Bad₃ ω, (P ω).toReal) ≤
      3 * ((n₃ : ℝ) / (4 * t_dev ^ 2)) +
      ((2 : ℝ) ^ (rA + ℓ₁) - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ rA - 1) / (2 : ℝ) ^ cAC +
      ((2 : ℝ) ^ ℓ₂ - 1) / (2 : ℝ) ^ cAC +
      (((2 : ℝ) ^ rA - 1) * ((2 : ℝ) ^ ℓ₂ - 1)) / (2 : ℝ) ^ cABC := by
    dsimp only [Bad₃, P]
    rw [codeJointPMF_prob_event_channel_block P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
      (n₁ + n₂ + n₃) (pairLen m₁ m₂) (stage3Emb n₁ n₂ n₃) BadP3]
    let Q := PMF.pi (fun _ : Fin n₃ ↦ P_G)
    have s4 := pmf_prob_or4_le Q (fun G ↦ countState G topologyA + countState G topologyC < cAC)
      (fun G ↦ countState G topologyA + countState G topologyB < cAC)
      (fun G ↦ countState G topologyA + countState G topologyB + countState G topologyC < cABC)
      BadSup
    have h1 := (prob_filter_mono Q fun G (h : _ + _ < cAC) ↦ nat_lt_floor_le (hcAC ▸ h)).trans
      (prob_countState_AC_lower_le n₃ δ hδ0 hδ1.le ht)
    have h2 := (prob_filter_mono Q fun G (h : _ + _ < cAC) ↦ nat_lt_floor_le (hcAC ▸ h)).trans
      (prob_countState_AB_lower_le n₃ δ hδ0 hδ1.le ht)
    have h3 := (prob_filter_mono Q fun G (h : _ + _ + _ < cABC) ↦
      nat_lt_floor_le (hcABC ▸ h)).trans (prob_countState_ABC_lower_le n₃ δ hδ0 hδ1.le ht)
    dsimp only [BadP3, BadSup, Q, P_G] at s4 h1 h2 h3 ⊢; linarith
  have hcomb : 2 * ((m₁ : ℝ) / (4 * t_dev ^ 2)) + 2 * ((m₂ : ℝ) / (4 * t_dev ^ 2)) +
      3 * ((n₁ : ℝ) / (4 * t_dev ^ 2)) + 4 * ((n₂ : ℝ) / (4 * t_dev ^ 2)) +
      3 * ((n₃ : ℝ) / (4 * t_dev ^ 2)) =
      (2 * (m₁ : ℝ) + 2 * (m₂ : ℝ) + 3 * (n₁ : ℝ) + 4 * (n₂ : ℝ) + 3 * (n₃ : ℝ)) /
        (4 * t_dev ^ 2) := by ring
  dsimp only [cornerThreeStageCode, Bad₂, P_G, P, rA, ℓ₁, ℓ₂] at hmain hB1_le hB2_le hB3_le ⊢
  linarith

end CornerProbabilisticBound

/-! ### Section 4: Asymptotic schedule and interior corner-point achievability ($0 < \delta < 1$) -/

section CornerAsymptotic

private def r23 (m : ℕ) : ℝ := (m : ℝ) ^ ((2 : ℝ) / 3)
private def cpM1 (δ ε : ℝ) (m : ℕ) : ℕ := ⌊(δ * (1 + δ) / ε) * (m : ℝ)⌋₊
private def cpK1 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈ε * (cpM1 δ ε m : ℝ) + r23 m⌉₊
private def cpN1 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈((cpK1 δ ε m : ℝ) + r23 m) / (1 - δ ^ 2)⌉₊
private def cpAMax1 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(cpN1 δ ε m : ℝ) * (1 - δ) ^ 2 + r23 m⌉₊
private def cpKB1 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(cpN1 δ ε m : ℝ) * (δ * (1 - δ)) + r23 m⌉₊
private def cpKRem (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(ε - δ * (1 + δ)) * (m : ℝ) + r23 m + 1⌉₊
private def cpN2 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈((cpKRem δ ε m : ℝ) + r23 m) / (1 - δ ^ 2)⌉₊
private def cpCBC (δ ε : ℝ) (m : ℕ) : ℕ := ⌊(cpN2 δ ε m : ℝ) * (δ * (1 - δ)) - r23 m⌋₊
private def cpKP2 (δ ε : ℝ) (m : ℕ) : ℕ := cpCBC δ ε m - ⌈r23 m⌉₊
private def cpRA (δ ε : ℝ) (m : ℕ) : ℕ := cpAMax1 δ ε m - cpKP2 δ ε m
private def cpKC0 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(1 - ε) * (cpM1 δ ε m : ℝ) + r23 m⌉₊
private def cpKC1 (ε : ℝ) (m : ℕ) : ℕ := ⌈(1 - ε) * (m : ℝ) + r23 m⌉₊
private def cpKB2 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈(cpN2 δ ε m : ℝ) * (δ * (1 - δ)) + r23 m⌉₊
private def cpN3 (δ ε : ℝ) (m : ℕ) : ℕ := ⌈cornerPhase3NormTime δ ε * (m : ℝ) + 50 * r23 m⌉₊
private def cpCAC (δ ε : ℝ) (m : ℕ) : ℕ := ⌊(cpN3 δ ε m : ℝ) * (1 - δ) - r23 m⌋₊
private def cpCABC (δ ε : ℝ) (m : ℕ) : ℕ := ⌊(cpN3 δ ε m : ℝ) * (1 - δ ^ 2) - r23 m⌋₊
private def cpN (δ : ℝ) (m : ℕ) : ℕ := ⌈(1 / (1 - δ)) * (m : ℝ) + 60 * r23 m + 10⌉₊

private lemma r23_nonneg (m : ℕ) : 0 ≤ r23 m := Real.rpow_nonneg (Nat.cast_nonneg m) _
private lemma ceil_le_add_one_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (⌈x⌉₊ : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one hx).le.trans (by linarith)
private lemma sub_one_le_floor_of_le {x y : ℝ} (hxy : y ≤ x) :
    y - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [(Nat.sub_one_lt_floor x).le]

private lemma tendsto_rpow_add_div (C D : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-(1 / 3 : ℝ)) + D / (m : ℝ))
      Filter.atTop (nhds 0) := by
  have hr : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hD : Filter.Tendsto (fun m : ℕ ↦ D / (m : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := D)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using (hr.const_mul C).add hD

private lemma r23_eq_neg_third_mul {m : ℕ} (hm : 1 ≤ m) :
    r23 m = (m : ℝ) ^ (-(1 / 3 : ℝ)) * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [r23, show -(1 / 3 : ℝ) = (2 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub hm_pos, Real.rpow_one,
    div_mul_cancel₀ _ hm_pos.ne']

private lemma corner_regime {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε1 : ε ≤ 1)
    (hcond : capacityRegionThreshold δ ≤ ε) :
    δ < 1 / 2 ∧ δ * (1 + δ) < ε ∧ 0 < ε ∧ 0 < 1 - δ ∧ 0 < 1 + δ ∧ 0 < 1 - δ ^ 2 ∧
    1 / (1 - δ ^ 2) < 2 ∧ 0 ≤ cornerPhase3NormTime δ ε := by
  have hhalf := lt_half_of_capacityRegionThreshold_le δ ε hδ0.le hδ1 hε1 hcond
  have hlt := (mul_one_add_lt_sumCapacityThreshold δ hδ0.le hhalf.le).trans_le
    ((sumCapacityThreshold_le_capacityRegionThreshold δ).trans hcond)
  have hε0 : 0 < ε := lt_of_le_of_lt (by positivity) hlt
  have h1d : 0 < 1 - δ := sub_pos.2 hδ1; have h1p : 0 < 1 + δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hinv : 1 / (1 - δ ^ 2) < 2 := by rw [div_lt_iff₀ hsq]; nlinarith
  exact ⟨hhalf, hlt, hε0, h1d, h1p, hsq, hinv, by
    rw [cornerPhase3NormTime_def]
    exact mul_nonneg (one_div_nonneg.2 h1d.le) (sub_nonneg.2 ((div_le_one h1p).2 (by linarith)))⟩

private lemma eventually_rpow_two_thirds_le_linear {A : ℝ} (hA : 0 < A) (C D : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop, C * r23 m + D ≤ A * (m : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    (tendsto_rpow_add_div C D).eventually (Iio_mem_nhds hA)] with m hm hlt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmul := mul_le_mul_of_nonneg_right hlt.le hm_pos.le
  rwa [add_mul, mul_assoc, ← r23_eq_neg_third_mul hm, div_mul_cancel₀ _ hm_pos.ne'] at hmul

private lemma tendsto_cpN_div (δ : ℝ) (hδ1 : δ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ (cpN δ m : ℝ) / (m : ℝ)) Filter.atTop (nhds (1 / (1 - δ))) := by
  have h1 : 0 < 1 - δ := sub_pos.2 hδ1
  have hhi : Filter.Tendsto (fun m : ℕ ↦ 1 / (1 - δ) + (60 * (m : ℝ) ^ (-(1 / 3 : ℝ)) +
      11 / (m : ℝ))) Filter.atTop (nhds (1 / (1 - δ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 1 / (1 - δ))).add
      (tendsto_rpow_add_div 60 11)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Filter.eventually_ge_atTop 1 |>.mono fun m hm ↦ by
      rw [le_div_iff₀ (Nat.cast_pos.2 hm)]; dsimp only [cpN]
      linarith [Nat.le_ceil ((1 / (1 - δ)) * (m : ℝ) + 60 * r23 m + 10), r23_nonneg m])
    (Filter.eventually_ge_atTop 1 |>.mono fun m hm ↦ ?_)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_le_iff₀ hm_pos]; dsimp only [cpN]
  have hc := ceil_le_add_one_of_le (show 0 ≤ (1 / (1 - δ)) * (m : ℝ) + 60 * r23 m + 10 by
    have := r23_nonneg m; positivity) le_rfl
  have heq : (1 / (1 - δ) + (60 * (m : ℝ) ^ (-(1 / 3 : ℝ)) + 11 / (m : ℝ))) * (m : ℝ) =
      (1 / (1 - δ)) * (m : ℝ) + 60 * r23 m + 11 := by
    rw [r23_eq_neg_third_mul hm]; field_simp [hm_pos.ne']; ring
  linarith

private lemma cpN_mono (δ : ℝ) (hδ1 : δ < 1) (m : ℕ) : cpN δ m ≤ cpN δ (m + 1) := by
  refine Nat.ceil_mono ?_
  have hm : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_succ m)
  have hr : r23 m ≤ r23 (m + 1) := Real.rpow_le_rpow (Nat.cast_nonneg m) hm (by norm_num)
  nlinarith [one_div_pos.2 (sub_pos.2 hδ1)]

private lemma ceil_mul_add_le {n : ℕ} {a b c d : ℝ} (hn : (n : ℝ) ≤ a + b)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (⌈(n : ℝ) * c + d⌉₊ : ℝ) ≤ a * c + b + d + 1 := by
  refine (ceil_le_add_one_of_le (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right hn hc0) le_rfl)).trans ?_
  have : b * c ≤ b := mul_le_of_le_one_right hb0 hc1
  rw [add_mul]; linarith

private lemma corner_phase12_ub (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) (m : ℕ) :
    (cpM1 δ ε m : ℝ) ≤ (m : ℝ) ∧
    (cpN1 δ ε m : ℝ) ≤ (δ / (1 - δ)) * (m : ℝ) + 4 * r23 m + 3 ∧
    (cpAMax1 δ ε m : ℝ) ≤ δ * (1 - δ) * (m : ℝ) + 5 * r23 m + 4 ∧
    (cpKB1 δ ε m : ℝ) ≤ δ ^ 2 * (m : ℝ) + 5 * r23 m + 4 ∧
    (cpN2 δ ε m : ℝ) ≤ ((ε - δ * (1 + δ)) / (1 - δ ^ 2)) * (m : ℝ) + 4 * r23 m + 5 ∧
    (cpKB2 δ ε m : ℝ) ≤ (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) + 5 * r23 m + 6 := by
  obtain ⟨_, hlt, hε0, h1d, h1p, hsq, hinvsq, _⟩ := corner_regime hδ0 hδ1 hε1 hcond
  have hr : 0 ≤ r23 m := r23_nonneg m; have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsq1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
  have hd1 : δ * (1 - δ) ≤ 1 := by nlinarith
  have hm1_ub : (cpM1 δ ε m : ℝ) ≤ (δ * (1 + δ) / ε) * (m : ℝ) := Nat.floor_le (by positivity)
  have hm1_le : (cpM1 δ ε m : ℝ) ≤ (m : ℝ) :=
    hm1_ub.trans (mul_le_of_le_one_left hm0 ((div_le_one hε0).2 hlt.le))
  have hk1_ub : (cpK1 δ ε m : ℝ) ≤ δ * (1 + δ) * (m : ℝ) + r23 m + 1 := by
    refine ceil_le_add_one_of_le (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_left hm1_ub hε0.le
    have hid : ε * ((δ * (1 + δ) / ε) * (m : ℝ)) = δ * (1 + δ) * (m : ℝ) := by field_simp [hε0.ne']
    linarith
  have hn1_ub : (cpN1 δ ε m : ℝ) ≤ (δ / (1 - δ)) * (m : ℝ) + 4 * r23 m + 3 := by
    refine (ceil_le_add_one_of_le (by positivity)
      (div_le_div_of_nonneg_right (by linarith : (cpK1 δ ε m : ℝ) + r23 m ≤
        δ * (1 + δ) * (m : ℝ) + 2 * r23 m + 1) hsq.le)).trans ?_
    have hid : (δ * (1 + δ) * (m : ℝ) + 2 * r23 m + 1) / (1 - δ ^ 2) =
        (δ / (1 - δ)) * (m : ℝ) + 2 * (1 / (1 - δ ^ 2)) * r23 m + 1 / (1 - δ ^ 2) := by
      field_simp [h1d.ne', hsq.ne']; ring
    rw [hid]; nlinarith
  have haMax1_ub : (cpAMax1 δ ε m : ℝ) ≤ δ * (1 - δ) * (m : ℝ) + 5 * r23 m + 4 := by
    have h := ceil_mul_add_le (hn1_ub.trans_eq (add_assoc _ _ _)) (sq_nonneg (1 - δ)) hsq1
      (by positivity) hr
    have hid : (δ / (1 - δ)) * (m : ℝ) * (1 - δ) ^ 2 = δ * (1 - δ) * (m : ℝ) := by
      field_simp [h1d.ne']
    dsimp only [cpAMax1]; linarith
  have hkB1_ub : (cpKB1 δ ε m : ℝ) ≤ δ ^ 2 * (m : ℝ) + 5 * r23 m + 4 := by
    have h := ceil_mul_add_le (hn1_ub.trans_eq (add_assoc _ _ _))
      (show 0 ≤ δ * (1 - δ) by positivity) hd1 (by positivity) hr
    have hid : (δ / (1 - δ)) * (m : ℝ) * (δ * (1 - δ)) = δ ^ 2 * (m : ℝ) := by field_simp [h1d.ne']
    dsimp only [cpKB1]; linarith
  have hkRem_ub : (cpKRem δ ε m : ℝ) ≤ (ε - δ * (1 + δ)) * (m : ℝ) + r23 m + 2 :=
    (ceil_le_add_one_of_le (by have : 0 ≤ ε - δ * (1 + δ) := sub_nonneg.2 hlt.le; positivity)
      le_rfl).trans (by linarith)
  have hn2_ub : (cpN2 δ ε m : ℝ) ≤ ((ε - δ * (1 + δ)) / (1 - δ ^ 2)) * (m : ℝ) + 4 * r23 m + 5 := by
    refine (ceil_le_add_one_of_le (by positivity)
      (div_le_div_of_nonneg_right (by linarith : (cpKRem δ ε m : ℝ) + r23 m ≤
        (ε - δ * (1 + δ)) * (m : ℝ) + 2 * r23 m + 2) hsq.le)).trans ?_
    have hid : ((ε - δ * (1 + δ)) * (m : ℝ) + 2 * r23 m + 2) / (1 - δ ^ 2) =
        ((ε - δ * (1 + δ)) / (1 - δ ^ 2)) * (m : ℝ) +
        2 * (1 / (1 - δ ^ 2)) * r23 m + 2 * (1 / (1 - δ ^ 2)) := by field_simp [hsq.ne']
    rw [hid]; nlinarith
  have hkB2_ub : (cpKB2 δ ε m : ℝ) ≤
      (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) + 5 * r23 m + 6 := by
    have h := ceil_mul_add_le (hn2_ub.trans_eq (add_assoc _ _ _))
      (show 0 ≤ δ * (1 - δ) by positivity) hd1 (by positivity) hr
    have hid : ((ε - δ * (1 + δ)) / (1 - δ ^ 2)) * (m : ℝ) * (δ * (1 - δ)) =
        (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) := by field_simp [hsq.ne', h1p.ne']; ring
    dsimp only [cpKB2]; linarith
  exact ⟨hm1_le, hn1_ub, haMax1_ub, hkB1_ub, hn2_ub, hkB2_ub⟩

private lemma corner_total_le_cpN (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) (m : ℕ) :
    cpN1 δ ε m + cpN2 δ ε m + cpN3 δ ε m ≤ cpN δ m := by
  obtain ⟨_, _, _, h1d, h1p, hsq, _, ht3⟩ := corner_regime hδ0 hδ1 hε1 hcond
  obtain ⟨_, hn1, _, _, hn2, _⟩ := corner_phase12_ub δ ε hδ0 hδ1 hε1 hcond m
  have hr := r23_nonneg m
  have hn3 : (cpN3 δ ε m : ℝ) ≤ cornerPhase3NormTime δ ε * (m : ℝ) + 50 * r23 m + 1 :=
    ceil_le_add_one_of_le (by positivity) le_rfl
  have hsum : (δ / (1 - δ)) * (m : ℝ) + ((ε - δ * (1 + δ)) / (1 - δ ^ 2)) * (m : ℝ) +
      cornerPhase3NormTime δ ε * (m : ℝ) = (1 / (1 - δ)) * (m : ℝ) := by
    rw [← add_mul, ← add_mul, cornerPhase3NormTime_def]; field_simp [h1d.ne', h1p.ne', hsq.ne']
    ring
  exact Nat.cast_le (α := ℝ).1 (by
    push_cast; dsimp only [cpN]
    linarith [Nat.le_ceil ((1 / (1 - δ)) * (m : ℝ) + 60 * r23 m + 10)])

private lemma corner_eventually_bc_rA (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      r23 m - 2 ≤ (cpCBC δ ε m : ℝ) - (cpKP2 δ ε m : ℝ) ∧
      (cpRA δ ε m : ℝ) ≤
        (δ * (1 - δ) * cornerPhase3NormTime δ ε) * (m : ℝ) + 7 * r23 m + 6 := by
  obtain ⟨_, hlt, hε0, h1d, h1p, hsq, _, _⟩ := corner_regime hδ0 hδ1 hε1 hcond
  have hA_bc : 0 < δ * (ε - δ * (1 + δ)) / (1 + δ) := div_pos (mul_pos hδ0 (sub_pos.2 hlt)) h1p
  have hA_rA : 0 < δ * (1 - δ) * cornerPhase3NormTime δ ε := by
    rw [cornerPhase3NormTime_def]
    have : 0 < 1 - ε / (1 + δ) := by rw [sub_pos, div_lt_one h1p]; linarith
    positivity
  have hdiff : δ * (1 - δ) - δ * (ε - δ * (1 + δ)) / (1 + δ) =
      δ * (1 - δ) * cornerPhase3NormTime δ ε := by
    rw [cornerPhase3NormTime_def]; field_simp [h1d.ne', h1p.ne']; ring
  filter_upwards [eventually_rpow_two_thirds_le_linear hA_bc 2 2,
    eventually_rpow_two_thirds_le_linear hA_rA 3 7] with m hbc_lin hrA_lin
  obtain ⟨_, _, haMax1, _, hn2_ub, _⟩ := corner_phase12_ub δ ε hδ0 hδ1 hε1 hcond m
  have hr : 0 ≤ r23 m := r23_nonneg m
  have hid2 : ((ε - δ * (1 + δ)) / (1 - δ ^ 2)) * (m : ℝ) * (δ * (1 - δ)) =
      (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) := by field_simp [hsq.ne', h1p.ne']; ring
  have hdiff_m : δ * (1 - δ) * (m : ℝ) - (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) =
      δ * (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) := by rw [← sub_mul, hdiff]
  have hn2_lb : ((ε - δ * (1 + δ)) / (1 - δ ^ 2)) * (m : ℝ) ≤ (cpN2 δ ε m : ℝ) := by
    have hc1 : (ε - δ * (1 + δ)) * (m : ℝ) ≤ (cpKRem δ ε m : ℝ) := by
      dsimp only [cpKRem]; linarith [Nat.le_ceil ((ε - δ * (1 + δ)) * (m : ℝ) + r23 m + 1)]
    dsimp only [cpN2]; rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (by linarith) hsq.le).trans (Nat.le_ceil _)
  have hmul_n2 := mul_le_mul_of_nonneg_right hn2_lb (show 0 ≤ δ * (1 - δ) by positivity)
  have hcbc_lb : (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) - r23 m - 1 ≤ (cpCBC δ ε m : ℝ) :=
    sub_one_le_floor_of_le (by linarith)
  have hkp2_eq : (cpKP2 δ ε m : ℝ) = (cpCBC δ ε m : ℝ) - (⌈r23 m⌉₊ : ℝ) :=
    Nat.cast_sub (Nat.cast_le (α := ℝ).1 (by linarith [(Nat.ceil_lt_add_one hr).le]))
  have hkp2_lb : (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) - 2 * r23 m - 2 ≤
      (cpKP2 δ ε m : ℝ) := by linarith [(Nat.ceil_lt_add_one hr).le]
  have hkp2_le_amax : cpKP2 δ ε m ≤ cpAMax1 δ ε m := by
    have hkp2_ub : (cpKP2 δ ε m : ℝ) ≤ (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) +
        3 * r23 m + 5 := by
      have hle1 : (cpKP2 δ ε m : ℝ) ≤ (cpCBC δ ε m : ℝ) := Nat.cast_le.2 (Nat.sub_le _ _)
      have hcbc_ub : (cpCBC δ ε m : ℝ) ≤ (cpN2 δ ε m : ℝ) * (δ * (1 - δ)) - r23 m :=
        Nat.floor_le (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hn2_ub (show 0 ≤ δ * (1 - δ) by positivity)
      have hd1 : δ * (1 - δ) ≤ 1 := by nlinarith
      nlinarith
    have hamax_lb : δ * (1 - δ) * (m : ℝ) - 1 ≤ (cpAMax1 δ ε m : ℝ) := by
      have hk1_lb : δ * (1 + δ) * (m : ℝ) - 1 ≤ (cpK1 δ ε m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left
          (show (δ * (1 + δ) / ε) * (m : ℝ) - 1 ≤ (cpM1 δ ε m : ℝ) from
            (Nat.sub_one_lt_floor _).le) hε0.le
        have hid : ε * ((δ * (1 + δ) / ε) * (m : ℝ) - 1) = δ * (1 + δ) * (m : ℝ) - ε := by
          field_simp [hε0.ne']
        dsimp only [cpK1]; linarith [Nat.le_ceil (ε * (cpM1 δ ε m : ℝ) + r23 m)]
      have hn1_lb : (δ * (1 + δ) * (m : ℝ) - 1) / (1 - δ ^ 2) ≤ (cpN1 δ ε m : ℝ) :=
        (div_le_div_of_nonneg_right (by linarith) hsq.le).trans (Nat.le_ceil _)
      have hmul := mul_le_mul_of_nonneg_right hn1_lb (sq_nonneg (1 - δ))
      have hid : (δ * (1 + δ) * (m : ℝ) - 1) / (1 - δ ^ 2) * (1 - δ) ^ 2 =
          δ * (1 - δ) * (m : ℝ) - (1 - δ) / (1 + δ) := by field_simp [hsq.ne', h1p.ne']; ring
      have hfrac : (1 - δ) / (1 + δ) ≤ 1 := by rw [div_le_one h1p]; linarith
      dsimp only [cpAMax1]; linarith [Nat.le_ceil ((cpN1 δ ε m : ℝ) * (1 - δ) ^ 2 + r23 m)]
    exact Nat.cast_le (α := ℝ).1 (by linarith)
  have hsub : (cpRA δ ε m : ℝ) = (cpAMax1 δ ε m : ℝ) - (cpKP2 δ ε m : ℝ) :=
    Nat.cast_sub hkp2_le_amax
  exact ⟨by linarith [Nat.le_ceil (r23 m)], by linarith⟩

private lemma floor_cpN3_lb {δ ε c : ℝ} (hc : (1 / 2 : ℝ) ≤ c) (m : ℕ) :
    c * cornerPhase3NormTime δ ε * (m : ℝ) + 24 * r23 m - 1 ≤
      (⌊(cpN3 δ ε m : ℝ) * c - r23 m⌋₊ : ℝ) := by
  have hr : 0 ≤ r23 m := r23_nonneg m
  have hmul := mul_le_mul_of_nonneg_right
    (show cornerPhase3NormTime δ ε * (m : ℝ) + 50 * r23 m ≤ (cpN3 δ ε m : ℝ) from Nat.le_ceil _)
    (by linarith only [hc])
  have h25 : 25 * r23 m ≤ 50 * r23 m * c := by
    calc 25 * r23 m = 50 * r23 m * (1 / 2) := by ring
      _ ≤ 50 * r23 m * c := mul_le_mul_of_nonneg_left hc (by positivity)
  rw [add_mul] at hmul
  have hcomm : cornerPhase3NormTime δ ε * (m : ℝ) * c = c * cornerPhase3NormTime δ ε * (m : ℝ) := by
    ring
  exact sub_one_le_floor_of_le (by linarith only [hmul, h25, hcomm])

private lemma corner_eventually_margins (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      r23 m - 2 ≤ (cpCBC δ ε m : ℝ) - (cpKP2 δ ε m : ℝ) ∧
      r23 m - 2 ≤ (cpCAC δ ε m : ℝ) - ((cpRA δ ε m + (cpKC0 δ ε m + cpKB1 δ ε m) : ℕ) : ℝ) ∧
      r23 m - 2 ≤ (cpCAC δ ε m : ℝ) - (cpRA δ ε m : ℝ) ∧
      r23 m - 2 ≤ (cpCAC δ ε m : ℝ) - ((cpKC1 ε m + cpKB1 δ ε m + cpKB2 δ ε m : ℕ) : ℝ) ∧
      r23 m - 2 ≤ (cpCABC δ ε m : ℝ) -
        ((cpRA δ ε m : ℝ) + ((cpKC1 ε m + cpKB1 δ ε m + cpKB2 δ ε m : ℕ) : ℝ)) := by
  obtain ⟨hhalf, _, hε0, h1d, h1p, _, _, ht3_nn⟩ := corner_regime hδ0 hδ1 hε1 hcond
  have hT3_ineq : δ * (1 - δ) * cornerPhase3NormTime δ ε + cornerTx1SideInfoNormBits δ ε ≤
      (1 - δ) * cornerPhase3NormTime δ ε := by
    have hdel := (cornerTx1SideInfoDeliveryTime_le_cornerPhase3NormTime_iff δ ε hδ0 hδ1 hε0 hε1).2
      (by rw [capacityRegionThreshold_def] at hcond; exact (le_max_right _ _).trans hcond)
    rw [cornerTx1SideInfoDeliveryTime_def] at hdel; rw [cornerTx1SideInfoNormBits_def]
    have hmul := mul_le_mul_of_nonneg_right hdel (sq_nonneg (1 - δ))
    have hlhs : δ * (1 + δ - ε) / (ε * (1 - δ) ^ 2) * (1 - δ) ^ 2 = δ * (1 + δ - ε) / ε := by
      field_simp [hε0.ne', h1d.ne']
    rw [hlhs] at hmul; nlinarith
  have hid_ℓ1 : (1 - ε) * (δ * (1 + δ) / ε) + δ ^ 2 = cornerTx1SideInfoNormBits δ ε := by
    rw [cornerTx1SideInfoNormBits_def]; field_simp [hε0.ne']; ring
  have hid_ℓ2 : (1 - ε) + δ ^ 2 + δ * (ε - δ * (1 + δ)) / (1 + δ) =
      (1 - δ) * cornerPhase3NormTime δ ε := by
    rw [cornerPhase3NormTime_def]; field_simp [h1d.ne', h1p.ne']; ring
  have hsq_half : (1 / 2 : ℝ) ≤ 1 - δ ^ 2 := by
    have h2 : δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0.le hhalf.le 2
    norm_num at h2; linarith only [h2]
  have hr4 : ∀ᶠ m : ℕ in Filter.atTop, (4 : ℝ) ≤ r23 m :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 4)
  filter_upwards [hr4, corner_eventually_bc_rA δ ε hδ0 hδ1 hε1 hcond] with m hr4m ⟨hm_bc, hrA_ub⟩
  obtain ⟨_, _, _, hkB1, _, hkB2⟩ := corner_phase12_ub δ ε hδ0 hδ1 hε1 hcond m
  have hr : 0 ≤ r23 m := r23_nonneg m; have h1e : 0 ≤ 1 - ε := sub_nonneg.2 hε1
  have hkc0 : (cpKC0 δ ε m : ℝ) ≤ (1 - ε) * (δ * (1 + δ) / ε) * (m : ℝ) + r23 m + 1 := by
    dsimp only [cpKC0, cpM1]; refine ceil_le_add_one_of_le (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left
      (Nat.floor_le (show 0 ≤ (δ * (1 + δ) / ε) * (m : ℝ) by positivity)) h1e]
  have hkc1 : (cpKC1 ε m : ℝ) ≤ (1 - ε) * (m : ℝ) + r23 m + 1 :=
    ceil_le_add_one_of_le (by positivity) le_rfl
  have hcac_lb : (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) + 24 * r23 m - 1 ≤
      (cpCAC δ ε m : ℝ) := floor_cpN3_lb (by linarith only [hhalf]) m
  have hcabc_lb : (1 - δ ^ 2) * cornerPhase3NormTime δ ε * (m : ℝ) + 24 * r23 m - 1 ≤
      (cpCABC δ ε m : ℝ) := floor_cpN3_lb hsq_half m
  have hT3_m : (δ * (1 - δ) * cornerPhase3NormTime δ ε) * (m : ℝ) +
      cornerTx1SideInfoNormBits δ ε * (m : ℝ) ≤ (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hT3_ineq (Nat.cast_nonneg m)
  have hrA_le_1d : (δ * (1 - δ) * cornerPhase3NormTime δ ε) * (m : ℝ) ≤
      (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h1d.le hδ1.le) ht3_nn) (Nat.cast_nonneg m)
  have hsum_1d2 : δ * (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) +
      (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) =
      (1 - δ ^ 2) * cornerPhase3NormTime δ ε * (m : ℝ) := by ring
  have hl1_ub : (cpKC0 δ ε m : ℝ) + (cpKB1 δ ε m : ℝ) ≤
      cornerTx1SideInfoNormBits δ ε * (m : ℝ) + 6 * r23 m + 5 := by
    have := add_le_add hkc0 hkB1; linarith [show (1 - ε) * (δ * (1 + δ) / ε) * (m : ℝ) +
      δ ^ 2 * (m : ℝ) = cornerTx1SideInfoNormBits δ ε * (m : ℝ) by rw [← add_mul, hid_ℓ1]]
  have hl2_ub : (cpKC1 ε m : ℝ) + (cpKB1 δ ε m : ℝ) + (cpKB2 δ ε m : ℝ) ≤
      (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) + 11 * r23 m + 11 := by
    have := add_le_add (add_le_add hkc1 hkB1) hkB2
    linarith [show (1 - ε) * (m : ℝ) + δ ^ 2 * (m : ℝ) +
      (δ * (ε - δ * (1 + δ)) / (1 + δ)) * (m : ℝ) =
      (1 - δ) * cornerPhase3NormTime δ ε * (m : ℝ) by rw [← add_mul, ← add_mul, hid_ℓ2]]
  refine ⟨hm_bc, ?_, ?_, ?_, ?_⟩ <;> push_cast
  · linarith only [hr4m, hrA_ub, hl1_ub, hT3_m, hcac_lb]
  · linarith only [hr4m, hrA_ub, hrA_le_1d, hcac_lb]
  · linarith only [hr4m, hl2_ub, hcac_lb]
  · linarith only [hr4m, hrA_ub, hl2_ub, hsum_1d2, hcabc_lb]

private lemma cornerPoint2_mem_capacityRegion_of_pos (δ ε : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hcond : capacityRegionThreshold δ ≤ ε) :
    cornerPoint2 δ ε ∈
      capacityRegion (fourTopologyPMF δ hδ0.le hδ1.le) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) := by
  obtain ⟨_, _, hε_pos, h1d, _, hsq, _, _⟩ := corner_regime hδ0 hδ1 hε1 hcond
  let P_G := fourTopologyPMF δ hδ0.le hδ1.le
  let B (m : ℕ) : ℝ :=
    (2 * (cpM1 δ ε m : ℝ) + 2 * (m : ℝ) + 3 * (cpN1 δ ε m : ℝ) +
      4 * (cpN2 δ ε m : ℝ) + 3 * (cpN3 δ ε m : ℝ)) / (4 * (r23 m) ^ 2) +
    2 * (((2 : ℝ) ^ (cpKP2 δ ε m) - 1) / (2 : ℝ) ^ (cpCBC δ ε m)) +
    ((2 : ℝ) ^ (cpRA δ ε m + (cpKC0 δ ε m + cpKB1 δ ε m)) - 1) / (2 : ℝ) ^ (cpCAC δ ε m) +
    ((2 : ℝ) ^ (cpRA δ ε m) - 1) / (2 : ℝ) ^ (cpCAC δ ε m) +
    ((2 : ℝ) ^ (cpKC1 ε m + cpKB1 δ ε m + cpKB2 δ ε m) - 1) / (2 : ℝ) ^ (cpCAC δ ε m) +
    (((2 : ℝ) ^ (cpRA δ ε m) - 1) *
      ((2 : ℝ) ^ (cpKC1 ε m + cpKB1 δ ε m + cpKB2 δ ε m) - 1)) / (2 : ℝ) ^ (cpCABC δ ε m)
  have hex_code : ∀ m : ℕ, ∃ code : DelayedCSITBlockCode (cpN δ m) (pairLen (cpM1 δ ε m) m),
      1 ≤ m → ∀ i : Fin 2, code.decodingErrorProb P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) i ≤
        B m := by
    intro m; by_cases hm : 1 ≤ m
    · have ht : 0 < r23 m := Real.rpow_pos_of_pos (Nat.cast_pos.2 hm) _
      have hk1Rem : (m : ℝ) * ε + r23 m ≤ ((cpK1 δ ε m + cpKRem δ ε m : ℕ) : ℝ) := by
        push_cast; dsimp only [cpK1, cpKRem]
        have hmul := mul_le_mul_of_nonneg_left
          (show (δ * (1 + δ) / ε) * (m : ℝ) - 1 ≤ (cpM1 δ ε m : ℝ) from
            (Nat.sub_one_lt_floor _).le) hε_pos.le
        have hid : ε * ((δ * (1 + δ) / ε) * (m : ℝ) - 1) = δ * (1 + δ) * (m : ℝ) - ε := by
          field_simp [hε_pos.ne']
        linarith [Nat.le_ceil (ε * (cpM1 δ ε m : ℝ) + r23 m),
          Nat.le_ceil ((ε - δ * (1 + δ)) * (m : ℝ) + r23 m + 1), r23_nonneg m]
      obtain ⟨c0, hc0⟩ := exists_cornerCode_error_le δ ε hδ0.le hδ1 hε0 hε1 ht
        (cpM1 δ ε m) m (cpK1 δ ε m) (cpN1 δ ε m) (cpKRem δ ε m) (cpN2 δ ε m)
        (cpCBC δ ε m) (cpKP2 δ ε m) (cpAMax1 δ ε m) (cpKB1 δ ε m) (cpKB2 δ ε m)
        (cpKC0 δ ε m) (cpKC1 ε m) (cpN3 δ ε m) (cpCAC δ ε m) (cpCABC δ ε m)
        (by dsimp only [cpK1]; linarith [Nat.le_ceil (ε * (cpM1 δ ε m : ℝ) + r23 m)])
        (by dsimp only [cpKC0]; linarith [Nat.le_ceil ((1 - ε) * (cpM1 δ ε m : ℝ) + r23 m)])
        hk1Rem
        (by dsimp only [cpKC1]; linarith [Nat.le_ceil ((1 - ε) * (m : ℝ) + r23 m)])
        (by dsimp only [cpN1]; rw [← div_le_iff₀ hsq]; exact Nat.le_ceil _)
        (Nat.le_ceil _) (Nat.le_ceil _)
        (by dsimp only [cpN2]; rw [← div_le_iff₀ hsq]; exact Nat.le_ceil _)
        (Nat.le_ceil _) rfl rfl rfl
      have hn_eq := Nat.add_sub_of_le (corner_total_le_cpN δ ε hδ0 hδ1 hε1 hcond m)
      refine ⟨hn_eq ▸ padSlotsCode c0 _, fun _ i ↦ ?_⟩
      rw [decodingErrorProb_castBlock hn_eq, decodingErrorProb_padSlotsCode_eq]; exact hc0 i
    · exact ⟨⟨fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ _ ↦ 0⟩, fun h ↦ absurd h hm⟩
  choose codes hcodes using hex_code
  have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
    have hcheb : Filter.Tendsto
        (fun m : ℕ ↦ (2 * (cpM1 δ ε m : ℝ) + 2 * (m : ℝ) + 3 * (cpN1 δ ε m : ℝ) +
          4 * (cpN2 δ ε m : ℝ) + 3 * (cpN3 δ ε m : ℝ)) / (4 * (r23 m) ^ 2))
        Filter.atTop (nhds 0) := by
      let a : ℝ := 4 + 4 / (1 - δ) + 44
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
        (tendsto_linear_div_sq_rpow_two_thirds a 240 (by dsimp [a]; positivity) (by norm_num))
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm1_le := (corner_phase12_ub δ ε hδ0 hδ1 hε1 hcond m).1
      have htot : (cpN1 δ ε m : ℝ) + (cpN2 δ ε m : ℝ) + (cpN3 δ ε m : ℝ) ≤ (cpN δ m : ℝ) := by
        exact_mod_cast corner_total_le_cpN δ ε hδ0 hδ1 hε1 hcond m
      have hN_ub : (cpN δ m : ℝ) ≤ (1 / (1 - δ)) * (m : ℝ) + 60 * r23 m + 11 :=
        (ceil_le_add_one_of_le (by have := r23_nonneg m; positivity) le_rfl).trans (by linarith)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [a]; rw [show (m : ℝ) ^ ((2 : ℝ) / 3) = r23 m from rfl]
      linarith [show (4 + 4 / (1 - δ) + 44) * (m : ℝ) =
        4 * (m : ℝ) + 4 * ((1 / (1 - δ)) * (m : ℝ)) + 44 * (m : ℝ) by ring]
    have hmg := corner_eventually_margins δ ε hδ0 hδ1 hε1 hcond
    have hpow := fun (a b : ℕ → ℕ) (h : ∀ᶠ m in Filter.atTop, r23 m - 2 ≤ (b m : ℝ) - (a m : ℝ)) ↦
      tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin a b one_pos
        (h.mono fun _ hx ↦ by simpa [r23] using hx)
    have he1 : Filter.Tendsto
        (fun m ↦ 2 * (((2 : ℝ) ^ (cpKP2 δ ε m) - 1) / (2 : ℝ) ^ (cpCBC δ ε m)))
        Filter.atTop (nhds 0) := by
      simpa using (hpow (cpKP2 δ ε) (cpCBC δ ε) (hmg.mono fun _ h ↦ h.1)).const_mul 2
    have he5 := tendsto_two_pow_prod_div_two_pow_of_rpow_margin
      (cpRA δ ε) (fun m ↦ cpKC1 ε m + cpKB1 δ ε m + cpKB2 δ ε m) (cpCABC δ ε) one_pos
      (hmg.mono fun _ h ↦ by simpa [r23] using h.2.2.2.2)
    simpa [B] using ((((hcheb.add he1).add
      (hpow _ _ (hmg.mono fun _ h ↦ h.2.1))).add
      (hpow _ _ (hmg.mono fun _ h ↦ h.2.2.1))).add
      (hpow _ _ (hmg.mono fun _ h ↦ h.2.2.2.1))).add he5
  have hN_div := tendsto_cpN_div δ hδ1
  have hL_pos : 0 < 1 / (1 - δ) := one_div_pos.2 h1d
  have hN_top : Filter.Tendsto (cpN δ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun K ↦ ⟨K, fun m hm ↦ by
      have h1le : (1 : ℝ) ≤ 1 / (1 - δ) := by rw [le_div_iff₀ h1d]; linarith
      have hKm : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
      exact_mod_cast (show (K : ℝ) ≤ (cpN δ m : ℝ) by
        dsimp only [cpN]
        nlinarith [Nat.le_ceil ((1 / (1 - δ)) * (m : ℝ) + 60 * r23 m + 10), r23_nonneg m])⟩
  have hN_ratio : Filter.Tendsto (fun m : ℕ ↦ (cpN δ (m + 1) : ℝ) / (cpN δ m : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsucc : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) :=
      h1.congr' (Filter.eventually_gt_atTop 0 |>.mono fun m hm ↦ by
        have : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'; push_cast; field_simp)
    have hq := ((hN_div.comp (Filter.tendsto_add_atTop_nat 1)).mul hsucc).div hN_div hL_pos.ne'
    rw [mul_one, div_self hL_pos.ne'] at hq
    refine hq.congr' (Filter.eventually_gt_atTop 0 |>.mono fun m hm ↦ ?_)
    change ((cpN δ (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ))) /
      ((cpN δ m : ℝ) / (m : ℝ)) = _
    rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)),
      div_div_div_cancel_right₀ (Nat.cast_pos.2 hm).ne']
  have hM1_div : Filter.Tendsto (fun m : ℕ ↦ (cpM1 δ ε m : ℝ) / (m : ℝ))
      Filter.atTop (nhds (δ * (1 + δ) / ε)) := by
    have hlo : Filter.Tendsto (fun m : ℕ ↦ δ * (1 + δ) / ε - 1 / (m : ℝ))
        Filter.atTop (nhds (δ * (1 + δ) / ε)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := δ * (1 + δ) / ε)).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (Filter.eventually_gt_atTop 0 |>.mono fun m hm ↦ ?_)
      (Filter.eventually_gt_atTop 0 |>.mono fun m hm ↦ by
        rw [div_le_iff₀ (Nat.cast_pos.2 hm)]; exact Nat.floor_le (by positivity))
    have hmp : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [le_div_iff₀ hmp, sub_mul, one_div_mul_cancel hmp.ne']; exact (Nat.sub_one_lt_floor _).le
  have hR1 : Filter.Tendsto (fun m : ℕ ↦ (pairLen (cpM1 δ ε m) m 0 : ℝ) / (cpN δ m : ℝ))
      Filter.atTop (nhds (cornerPoint2 δ ε).1) := by
    have hq := hM1_div.div hN_div hL_pos.ne'
    rw [show (δ * (1 + δ) / ε) / (1 / (1 - δ)) = (cornerPoint2 δ ε).1 by
      rw [cornerPoint2_fst]; field_simp [h1d.ne', hε_pos.ne']] at hq
    exact hq.congr' (Filter.eventually_gt_atTop 0 |>.mono fun m hm ↦
      div_div_div_cancel_right₀ (Nat.cast_pos (α := ℝ).2 hm).ne' _ _)
  have hR2 : Filter.Tendsto (fun m : ℕ ↦ (pairLen (cpM1 δ ε m) m 1 : ℝ) / (cpN δ m : ℝ))
      Filter.atTop (nhds (cornerPoint2 δ ε).2) := by
    have hq := (tendsto_const_nhds (x := (1 : ℝ))).div hN_div hL_pos.ne'
    rw [show (1 : ℝ) / (1 / (1 - δ)) = (cornerPoint2 δ ε).2 by
      rw [cornerPoint2_snd, one_div_one_div]] at hq
    exact hq.congr' (Filter.Eventually.of_forall fun m ↦ one_div_div _ _)
  refine achievableRateSet_subset_capacityRegion _ _ _ _ ((mem_achievableRateSet_iff ..).2 ?_)
  exact isAchievableRatePair_of_subseq P_G (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
    (cpN δ) (fun m ↦ pairLen (cpM1 δ ε m) m) codes hN_top (cpN_mono δ hδ1) hN_ratio hR1 hR2
    fun i ↦ squeeze_zero'
      (Filter.Eventually.of_forall fun m ↦ (codes m).decodingErrorProb_nonneg P_G _ _ _ i)
      (Filter.eventually_ge_atTop 1 |>.mono fun m hm ↦ hcodes m hm i) hB_lim

end CornerAsymptotic

/-! ### Section 5: Main corner-point achievability theorems -/

section MainCornerAchievability

/-- **Section V.B.2 (Upper-left corner point)**: for all $0 \le \delta < 1$ and
$\epsilon \in [\mathrm{capacityRegionThreshold}\,\delta, 1]$, `cornerPoint2 δ ε` belongs to the
operational capacity region `capacityRegion` of `fourTopologyPMF`. -/
theorem cornerPoint2_mem_capacityRegion (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) :
    cornerPoint2 δ ε ∈
      capacityRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδpos
  · rw [show cornerPoint2 0 ε = ((0 : ℝ), (1 : ℝ)) by rw [cornerPoint2_def]; ext <;> norm_num]
    exact zero_one_mem_capacityRegion_zero ε hε0 hε1
  · exact cornerPoint2_mem_capacityRegion_of_pos δ ε hδpos hδ1 hε0 hε1 hcond

/-- **Section V.B.2 (Lower-right corner point)**: for all $0 \le \delta < 1$ and
$\epsilon \in [\mathrm{capacityRegionThreshold}\,\delta, 1]$, `cornerPoint1 δ ε` belongs to the
operational capacity region `capacityRegion` of `fourTopologyPMF`. -/
theorem cornerPoint1_mem_capacityRegion (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) :
    cornerPoint1 δ ε ∈
      capacityRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) := by
  have h2 := cornerPoint2_mem_capacityRegion δ ε hδ0 hδ1 hε0 hε1 hcond
  have hswap := mem_capacityRegion_swap (fourTopologyPMF_swap δ hδ0 hδ1.le) h2
  simpa only [cornerPoint1_def, cornerPoint2_fst, cornerPoint2_snd] using hswap

end MainCornerAchievability

end Papers.arxiv_2104_13556
end
