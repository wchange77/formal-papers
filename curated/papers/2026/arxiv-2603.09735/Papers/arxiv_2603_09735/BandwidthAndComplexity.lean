module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Didier, Toon van Waterschoot, Simon
   Doclo, Jörg Bitzer, Pourya Behmandpoor, Henri Gode, Marc Moonen, "Distributed Multichannel
   Wiener Filtering for Wireless Acoustic Sensor Networks", arXiv:2603.09735 (v2),
   https://arxiv.org/abs/2603.09735v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_09735.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Communication Bandwidth, Computational Complexity, and Concrete PODS Witness

Formalization of the communication bandwidth comparison, per-node observation dimension and
computational complexity bounds, and an explicit non-degenerate partially overlapping desired
subspaces (PODS) wireless acoustic sensor network (WASN) witness for the distributed multichannel
Wiener filter (dMWF) versus DANSE, following Didier et al., *Distributed Multichannel Wiener
Filtering for Wireless Acoustic Sensor Networks* (`arXiv:2603.09735v2`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2603_09735.rawPeerToPeerChannels`,
  `Papers.arxiv_2603_09735.dmwfDiscoveryChannels`,
  `Papers.arxiv_2603_09735.dmwfEstimationChannels`,
  `Papers.arxiv_2603_09735.danseChannels`: channel counts $\overline{M}$,
  $N_{\mathrm{dis}}$, $N_{\mathrm{est}}$, and $N_{\mathrm{D}}$ per time-frame.
* `Papers.arxiv_2603_09735.dmwfCompressionFactor`,
  `Papers.arxiv_2603_09735.danseCompressionFactor`,
  `Papers.arxiv_2603_09735.cf_dmwf_ge_cf_danse_iff`: compression factors
  $\mathrm{CF}_{\mathrm{dMWF}}$ and $\mathrm{CF}_{\mathrm{DANSE}}$ and the exact threshold
  characterizing $\mathrm{CF}_{\mathrm{dMWF}} \geq \mathrm{CF}_{\mathrm{DANSE}}$.
* `Papers.arxiv_2603_09735.dmwfObsDim`, `Papers.arxiv_2603_09735.dmwfObsDim_eq_card`,
  `Papers.arxiv_2603_09735.danseObsDim`,
  `Papers.arxiv_2603_09735.numShared_le_total_sources`,
  `Papers.arxiv_2603_09735.numShared_le_speech_of_no_shared_noise`: per-node observation
  dimensions $\tilde{M}_k$ and $M_k + (K - 1)Q^{(\mathrm{s})}$ and shared-source upper bounds.
* `Papers.arxiv_2603_09735.concretePODSWASNConfig`,
  `Papers.arxiv_2603_09735.concretePODSWASNModel`,
  `Papers.arxiv_2603_09735.concretePODSWASNModel_discoveryNonDegen`,
  `Papers.arxiv_2603_09735.concretePODSWASNModel_idealSel_isUnit`,
  `Papers.arxiv_2603_09735.concretePODSWASNModel_obsFullColRank`: explicit 3-node PODS WASN
  model with verified steering support, full column rank, ideal-selector invertibility, and
  non-degenerate discovery sum.

## Source correspondence

* `pd_dmwf2025.tex` Section IV.B (`\label{subsec:comm_bandwidth_usage}`, lines 686–697) and
  Section IV.C (`\label{subsec:complexity}`, lines 708–728).
* `pd_dmwf2025.tex` Section II.B Fig. 1 and Section V PODS scenarios.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09735

open scoped Matrix ComplexOrder

variable {K : ℕ}

private theorem sum_otherNodes_eq (f : Fin K → ℕ) :
    ∑ k : Fin K, ∑ q ∈ otherNodes K k, f q = (K - 1) * ∑ q : Fin K, f q := by
  have h1 : ∀ k : Fin K, ∑ q ∈ otherNodes K k, f q = ∑ q : Fin K, if q ≠ k then f q else 0 := by
    intro k
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ q : Fin K,
      (∑ k : Fin K, if q ≠ k then f q else 0) = (K - 1) * f q := by
    intro q
    have hne : ∀ k : Fin K, (q ≠ k) ↔ k ∈ otherNodes K q := by
      intro k
      simp [ne_comm]
    simp_rw [hne]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun k : Fin K ↦ k ∈ otherNodes K q) = otherNodes K q := by
      ext k
      simp
    rw [hfilt, Finset.sum_const, smul_eq_mul, card_otherNodes]
  simp_rw [h2, ← Finset.mul_sum]

/-! ### Communication Bandwidth Usage & Compression Factors -/

/-- Total number of raw sensor channels $\overline{M} = \sum_{k \in \mathcal{K}}
\sum_{q \in \mathcal{K}_k} M_q$ transmitted per time-frame in fusion-center-free peer-to-peer
raw signal exchange. -/
@[expose] def rawPeerToPeerChannels (cfg : WASNConfig K) : ℕ :=
  ∑ k : Fin K, ∑ q ∈ otherNodes K k, cfg.M q

theorem rawPeerToPeerChannels_def :
    rawPeerToPeerChannels (K := K) = fun cfg ↦ ∑ k : Fin K, ∑ q ∈ otherNodes K k, cfg.M q :=
  rfl

@[simp]
theorem rawPeerToPeerChannels_apply (cfg : WASNConfig K) :
    rawPeerToPeerChannels cfg = ∑ k : Fin K, ∑ q ∈ otherNodes K k, cfg.M q :=
  rfl

/-- Identity $\overline{M} = M (K - 1)$ relating peer-to-peer raw channels to the total sensor
count $M = \sum_{k \in \mathcal{K}} M_k$. -/
theorem rawPeerToPeerChannels_eq (cfg : WASNConfig K) :
    rawPeerToPeerChannels cfg = totalSensors cfg * (K - 1) := by
  change (∑ k : Fin K, ∑ q ∈ otherNodes K k, cfg.M q) = (∑ k : Fin K, cfg.M k) * (K - 1)
  rw [sum_otherNodes_eq, Nat.mul_comm]

/-- Number of signal channels $N_{\mathrm{dis}} = \sum_{k \in \mathcal{K}}
\sum_{q \in \mathcal{K}_k} Q_{kq}$ exchanged during a reduced-bandwidth dMWF discovery step. -/
@[expose] def dmwfDiscoveryChannels (cfg : WASNConfig K) : ℕ :=
  ∑ k : Fin K, ∑ q ∈ otherNodes K k, numJointObs cfg k q

theorem dmwfDiscoveryChannels_def :
    dmwfDiscoveryChannels (K := K) =
      fun cfg ↦ ∑ k : Fin K, ∑ q ∈ otherNodes K k, numJointObs cfg k q :=
  rfl

@[simp]
theorem dmwfDiscoveryChannels_apply (cfg : WASNConfig K) :
    dmwfDiscoveryChannels cfg = ∑ k : Fin K, ∑ q ∈ otherNodes K k, numJointObs cfg k q :=
  rfl

/-- Number of fused signal channels $N_{\mathrm{est}} = \sum_{k \in \mathcal{K}}
\sum_{q \in \mathcal{K}_k} \bar{Q}_q$ exchanged during each dMWF estimation step. -/
@[expose] def dmwfEstimationChannels (cfg : WASNConfig K) : ℕ :=
  ∑ k : Fin K, ∑ q ∈ otherNodes K k, numShared cfg q

theorem dmwfEstimationChannels_def :
    dmwfEstimationChannels (K := K) =
      fun cfg ↦ ∑ k : Fin K, ∑ q ∈ otherNodes K k, numShared cfg q :=
  rfl

@[simp]
theorem dmwfEstimationChannels_apply (cfg : WASNConfig K) :
    dmwfEstimationChannels cfg = ∑ k : Fin K, ∑ q ∈ otherNodes K k, numShared cfg q :=
  rfl

/-- Simplified expression $N_{\mathrm{est}} = (K - 1) \sum_{q \in \mathcal{K}} \bar{Q}_q$. -/
theorem dmwfEstimationChannels_eq (cfg : WASNConfig K) :
    dmwfEstimationChannels cfg = (K - 1) * ∑ q : Fin K, numShared cfg q :=
  sum_otherNodes_eq (numShared cfg)

/-- Reduced-bandwidth discovery exchanges at most as many channels per step as estimation:
$N_{\mathrm{dis}} \leq N_{\mathrm{est}}$. -/
theorem dmwfDiscoveryChannels_le_dmwfEstimationChannels (cfg : WASNConfig K) :
    dmwfDiscoveryChannels cfg ≤ dmwfEstimationChannels cfg := by
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun q hq ↦ ?_
  have hkq : k ≠ q := (mem_otherNodes.mp hq).symm
  have hcomm : numJointObs cfg k q = numJointObs cfg q k := by
    change (jointObs cfg k q).card = (jointObs cfg q k).card
    rw [jointObs_comm]
  rw [hcomm]
  exact numJointObs_le_numShared hkq

/-- Number of fused signal channels $N_{\mathrm{D}} = K(K - 1)Q^{(\mathrm{s})}$ exchanged per
iteration in peer-to-peer DANSE. -/
@[expose] def danseChannels (cfg : WASNConfig K) : ℕ :=
  K * (K - 1) * cfg.Q_s

theorem danseChannels_def :
    danseChannels (K := K) = fun cfg ↦ K * (K - 1) * cfg.Q_s :=
  rfl

@[simp]
theorem danseChannels_apply (cfg : WASNConfig K) :
    danseChannels cfg = K * (K - 1) * cfg.Q_s :=
  rfl

/-- Time-averaged dMWF communication compression factor
$\mathrm{CF}_{\mathrm{dMWF}} = \overline{M} / (N_{\mathrm{est}} +
N_{\mathrm{dis}} / N_{\mathrm{ds}})$ when the discovery step runs once every
$N_{\mathrm{ds}}$ time-frames. -/
@[expose] noncomputable def dmwfCompressionFactor (cfg : WASNConfig K) (N_ds : ℕ) : ℝ :=
  (rawPeerToPeerChannels cfg : ℝ) /
    ((dmwfEstimationChannels cfg : ℝ) + (dmwfDiscoveryChannels cfg : ℝ) / (N_ds : ℝ))

theorem dmwfCompressionFactor_def :
    dmwfCompressionFactor (K := K) = fun (cfg : WASNConfig K) (N_ds : ℕ) ↦
      (rawPeerToPeerChannels cfg : ℝ) /
        ((dmwfEstimationChannels cfg : ℝ) + (dmwfDiscoveryChannels cfg : ℝ) / (N_ds : ℝ)) :=
  rfl

@[simp]
theorem dmwfCompressionFactor_apply (cfg : WASNConfig K) (N_ds : ℕ) :
    dmwfCompressionFactor cfg N_ds =
      (rawPeerToPeerChannels cfg : ℝ) /
        ((dmwfEstimationChannels cfg : ℝ) + (dmwfDiscoveryChannels cfg : ℝ) / (N_ds : ℝ)) :=
  rfl

/-- DANSE communication compression factor
$\mathrm{CF}_{\mathrm{DANSE}} = \overline{M} / N_{\mathrm{D}}$. -/
@[expose] noncomputable def danseCompressionFactor (cfg : WASNConfig K) : ℝ :=
  (rawPeerToPeerChannels cfg : ℝ) / (danseChannels cfg : ℝ)

theorem danseCompressionFactor_def :
    danseCompressionFactor (K := K) =
      fun cfg ↦ (rawPeerToPeerChannels cfg : ℝ) / (danseChannels cfg : ℝ) :=
  rfl

@[simp]
theorem danseCompressionFactor_apply (cfg : WASNConfig K) :
    danseCompressionFactor cfg = (rawPeerToPeerChannels cfg : ℝ) / (danseChannels cfg : ℝ) :=
  rfl

/-- Closed-form compression factor $\mathrm{CF}_{\mathrm{DANSE}} = M / (K Q^{(\mathrm{s})})$
for $K > 1$ and $Q^{(\mathrm{s})} > 0$. -/
theorem danseCompressionFactor_eq {cfg : WASNConfig K} (hK : 1 < K) (hQs : 0 < cfg.Q_s) :
    danseCompressionFactor cfg = (totalSensors cfg : ℝ) / ((K : ℝ) * (cfg.Q_s : ℝ)) := by
  rw [danseCompressionFactor_apply, rawPeerToPeerChannels_eq, danseChannels_apply]
  push_cast
  have hKm1 : ((K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQsne : (cfg.Q_s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private theorem dmwf_denom_eq_sum (cfg : WASNConfig K) (N_ds : ℕ) :
    (∑ k : Fin K, ∑ q ∈ otherNodes K k,
        ((numShared cfg q : ℝ) + (numJointObs cfg k q : ℝ) / (N_ds : ℝ))) =
      (dmwfEstimationChannels cfg : ℝ) + (dmwfDiscoveryChannels cfg : ℝ) / (N_ds : ℝ) := by
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
  simp [dmwfEstimationChannels_apply, dmwfDiscoveryChannels_apply]

/-- Bandwidth comparison criterion between dMWF and DANSE: for a non-degenerate network
($\overline{M} > 0$, $N_{\mathrm{est}} > 0$, $N_{\mathrm{ds}} > 0$, $Q^{(\mathrm{s})} > 0$,
$K > 1$), $\mathrm{CF}_{\mathrm{DANSE}} \leq \mathrm{CF}_{\mathrm{dMWF}}$ holds if and only if
$\sum_{k \in \mathcal{K}} \sum_{q \in \mathcal{K}_k} (\bar{Q}_q + Q_{kq} / N_{\mathrm{ds}})
\leq K(K - 1)Q^{(\mathrm{s})}$. (The hypothesis $0 < N_{\mathrm{est}}$ excludes the degenerate
zero-transmission case where real division by zero in Lean totalizes to $0$.) -/
theorem cf_dmwf_ge_cf_danse_iff {cfg : WASNConfig K} {N_ds : ℕ}
    (hRaw : 0 < rawPeerToPeerChannels cfg) (hEst : 0 < dmwfEstimationChannels cfg)
    (_hNds : 0 < N_ds) (hQs : 0 < cfg.Q_s) (hK : 1 < K) :
    danseCompressionFactor cfg ≤ dmwfCompressionFactor cfg N_ds ↔
      (∑ k : Fin K, ∑ q ∈ otherNodes K k,
        ((numShared cfg q : ℝ) + (numJointObs cfg k q : ℝ) / (N_ds : ℝ))) ≤
        (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (cfg.Q_s : ℝ) := by
  rw [dmwf_denom_eq_sum, danseCompressionFactor_apply, dmwfCompressionFactor_apply]
  have hRawPos : (0 : ℝ) < (rawPeerToPeerChannels cfg : ℝ) := Nat.cast_pos.mpr hRaw
  have hEstPos : (0 : ℝ) < (dmwfEstimationChannels cfg : ℝ) := Nat.cast_pos.mpr hEst
  have hDisNonneg : (0 : ℝ) ≤ (dmwfDiscoveryChannels cfg : ℝ) / (N_ds : ℝ) := by positivity
  have hDenomDmwfPos :
      (0 : ℝ) < (dmwfEstimationChannels cfg : ℝ) + (dmwfDiscoveryChannels cfg : ℝ) / (N_ds : ℝ) :=
    by linarith
  have hDanseNatPos : 0 < danseChannels cfg := by
    rw [danseChannels_apply]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hQs
  have hDenomDansePos : (0 : ℝ) < (danseChannels cfg : ℝ) := Nat.cast_pos.mpr hDanseNatPos
  have hDanseCast : (danseChannels cfg : ℝ) = (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (cfg.Q_s : ℝ) := by
    rw [danseChannels_apply]
    push_cast
    ring
  rw [← hDanseCast, div_le_div_iff₀ hDenomDansePos hDenomDmwfPos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-! ### Per-Node Observation Dimension & Computational Complexity Bounds -/

/-- Compressed observation vector dimension
$\tilde{M}_k = M_k + \sum_{q \in \mathcal{K}_k} \bar{Q}_q$ at node $k$ in dMWF. -/
@[expose] def dmwfObsDim (cfg : WASNConfig K) (k : Fin K) : ℕ :=
  cfg.M k + ∑ q ∈ otherNodes K k, numShared cfg q

theorem dmwfObsDim_def :
    dmwfObsDim (K := K) = fun cfg k ↦ cfg.M k + ∑ q ∈ otherNodes K k, numShared cfg q :=
  rfl

@[simp]
theorem dmwfObsDim_apply (cfg : WASNConfig K) (k : Fin K) :
    dmwfObsDim cfg k = cfg.M k + ∑ q ∈ otherNodes K k, numShared cfg q :=
  rfl

/-- Cardinality of the composite observation index type `ObsIdx cfg k` equals $\tilde{M}_k$. -/
theorem dmwfObsDim_eq_card (cfg : WASNConfig K) (k : Fin K) :
    Fintype.card (ObsIdx cfg k) = dmwfObsDim cfg k := by
  rw [dmwfObsDim_apply, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  congr 1
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype (otherNodes K k) (fun _ ↦ mem_otherNodes) (numShared cfg)).symm

/-- Per-node observation dimension $M_k + (K - 1) Q^{(\mathrm{s})}$ in DANSE. -/
@[expose] def danseObsDim (cfg : WASNConfig K) (k : Fin K) : ℕ :=
  cfg.M k + (K - 1) * cfg.Q_s

theorem danseObsDim_def :
    danseObsDim (K := K) = fun cfg k ↦ cfg.M k + (K - 1) * cfg.Q_s :=
  rfl

@[simp]
theorem danseObsDim_apply (cfg : WASNConfig K) (k : Fin K) :
    danseObsDim cfg k = cfg.M k + (K - 1) * cfg.Q_s :=
  rfl

/-- Quadratic per-node SCM estimation/inversion complexity scale $\tilde{M}_k^2$ for dMWF. -/
@[expose] def dmwfComplexityCost (cfg : WASNConfig K) (k : Fin K) : ℕ :=
  (dmwfObsDim cfg k) ^ 2

theorem dmwfComplexityCost_def :
    dmwfComplexityCost (K := K) = fun cfg k ↦ (dmwfObsDim cfg k) ^ 2 :=
  rfl

@[simp]
theorem dmwfComplexityCost_apply (cfg : WASNConfig K) (k : Fin K) :
    dmwfComplexityCost cfg k = (dmwfObsDim cfg k) ^ 2 :=
  rfl

/-- Quadratic per-node SCM estimation/inversion complexity scale
$(M_k + (K - 1) Q^{(\mathrm{s})})^2$ for DANSE. -/
@[expose] def danseComplexityCost (cfg : WASNConfig K) (k : Fin K) : ℕ :=
  (danseObsDim cfg k) ^ 2

theorem danseComplexityCost_def :
    danseComplexityCost (K := K) = fun cfg k ↦ (danseObsDim cfg k) ^ 2 :=
  rfl

@[simp]
theorem danseComplexityCost_apply (cfg : WASNConfig K) (k : Fin K) :
    danseComplexityCost cfg k = (danseObsDim cfg k) ^ 2 :=
  rfl

/-- Universal upper bound $\bar{Q}_q \leq Q^{(\mathrm{s})} + Q^{(\mathrm{n})}$ on the number of
shared sources at node $q$. -/
theorem numShared_le_total_sources (cfg : WASNConfig K) (q : Fin K) :
    numShared cfg q ≤ cfg.Q_s + cfg.Q_n := by
  calc
    numShared cfg q = (sharedObs cfg q).card := numShared_eq_card cfg q
    _ ≤ Fintype.card (Fin cfg.Q_s ⊕ Fin cfg.Q_n) := Finset.card_le_univ _
    _ = cfg.Q_s + cfg.Q_n := by simp

/-- When no noise source is jointly observed across distinct nodes ($\bar{Q}_q \leq
Q^{(\mathrm{s})}$), the number of shared sources at each node $q$ is bounded by
$Q^{(\mathrm{s})}$. -/
theorem numShared_le_speech_of_no_shared_noise {cfg : WASNConfig K}
    (hNoNoise : ∀ (q : Fin K) (n : Fin cfg.Q_n), Sum.inr n ∉ sharedObs cfg q)
    (q : Fin K) :
    numShared cfg q ≤ cfg.Q_s := by
  have hsub : sharedObs cfg q ⊆ Finset.univ.image Sum.inl := by
    intro j hj
    rcases j with s | n
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
    · exact False.elim (hNoNoise q n hj)
  calc
    numShared cfg q = (sharedObs cfg q).card := numShared_eq_card cfg q
    _ ≤ (Finset.univ.image (Sum.inl : Fin cfg.Q_s → SourceIdx cfg)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin cfg.Q_s)).card := Finset.card_image_le
    _ = cfg.Q_s := Fintype.card_fin _

/-- When no noise source is jointly observed across distinct nodes, dMWF's per-node observation
dimension does not exceed DANSE's: $\tilde{M}_k \leq M_k + (K - 1) Q^{(\mathrm{s})}$. -/
theorem dmwfObsDim_le_danseObsDim_of_no_shared_noise {cfg : WASNConfig K}
    (hNoNoise : ∀ (q : Fin K) (n : Fin cfg.Q_n), Sum.inr n ∉ sharedObs cfg q)
    (k : Fin K) :
    dmwfObsDim cfg k ≤ danseObsDim cfg k := by
  rw [dmwfObsDim_apply, danseObsDim_apply]
  refine Nat.add_le_add_left ?_ _
  calc
    ∑ q ∈ otherNodes K k, numShared cfg q ≤ ∑ _q ∈ otherNodes K k, cfg.Q_s :=
      Finset.sum_le_sum fun q _ ↦ numShared_le_speech_of_no_shared_noise hNoNoise q
    _ = (otherNodes K k).card * cfg.Q_s := by rw [Finset.sum_const, smul_eq_mul]
    _ = (K - 1) * cfg.Q_s := by rw [card_otherNodes]

/-- When no noise source is jointly observed across distinct nodes, dMWF's per-iteration
quadratic complexity scale $\tilde{M}_k^2$ is at most DANSE's
$(M_k + (K - 1) Q^{(\mathrm{s})})^2$. -/
theorem dmwfComplexityCost_le_danseComplexityCost_of_no_shared_noise {cfg : WASNConfig K}
    (hNoNoise : ∀ (q : Fin K) (n : Fin cfg.Q_n), Sum.inr n ∉ sharedObs cfg q)
    (k : Fin K) :
    dmwfComplexityCost cfg k ≤ danseComplexityCost cfg k :=
  Nat.pow_le_pow_left (dmwfObsDim_le_danseObsDim_of_no_shared_noise hNoNoise k) 2

/-- Conversely, when $\bar{Q}_q \geq Q^{(\mathrm{s})}$ for all $q \in \mathcal{K}_k$, dMWF's
observation dimension $\tilde{M}_k$ is at least DANSE's $M_k + (K - 1) Q^{(\mathrm{s})}$. -/
theorem danseObsDim_le_dmwfObsDim_of_speech_le_numShared {cfg : WASNConfig K} {k : Fin K}
    (hGe : ∀ q ∈ otherNodes K k, cfg.Q_s ≤ numShared cfg q) :
    danseObsDim cfg k ≤ dmwfObsDim cfg k := by
  rw [danseObsDim_apply, dmwfObsDim_apply]
  refine Nat.add_le_add_left ?_ _
  calc
    (K - 1) * cfg.Q_s = (otherNodes K k).card * cfg.Q_s := by rw [card_otherNodes]
    _ = ∑ _q ∈ otherNodes K k, cfg.Q_s := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ q ∈ otherNodes K k, numShared cfg q := Finset.sum_le_sum hGe

/-- When $\bar{Q}_q \geq Q^{(\mathrm{s})}$ for all $q \in \mathcal{K}_k$, dMWF's per-step
quadratic complexity scale $\tilde{M}_k^2$ is at least DANSE's
$(M_k + (K - 1) Q^{(\mathrm{s})})^2$. -/
theorem danseComplexityCost_le_dmwfComplexityCost_of_speech_le_numShared {cfg : WASNConfig K}
    {k : Fin K} (hGe : ∀ q ∈ otherNodes K k, cfg.Q_s ≤ numShared cfg q) :
    danseComplexityCost cfg k ≤ dmwfComplexityCost cfg k :=
  Nat.pow_le_pow_left (danseObsDim_le_dmwfObsDim_of_speech_le_numShared hGe) 2

/-! ### Intended-Domain Non-Vacuity Witness (Concrete 3-Node PODS WASN) -/

/-- Explicit 3-node PODS WASN configuration with $M = (2, 2, 3)$, $Q^{(\mathrm{s})} = 2$,
$Q^{(\mathrm{n})} = 1$, $D = 1$, and partially overlapping observability sets
$\mathcal{O}_0 = \{s_0, n_0\}$, $\mathcal{O}_1 = \{s_1, n_0\}$, and
$\mathcal{O}_2 = \{s_0, s_1\}$. -/
@[expose] def concretePODSWASNConfig : WASNConfig 3 where
  M := ![2, 2, 3]
  Q_s := 2
  Q_n := 1
  D := 1
  hD := by
    intro k
    fin_cases k <;> decide
  obs := ![{Sum.inl 0, Sum.inr 0}, {Sum.inl 1, Sum.inr 0}, {Sum.inl 0, Sum.inl 1}]

/-- `concretePODSWASNConfig` satisfies `IsPODS`. -/
theorem concretePODSWASNConfig_isPODS : IsPODS concretePODSWASNConfig :=
  concretePODSWASNConfig.hD

/-- `concretePODSWASNConfig` is genuinely a PODS scenario rather than FODS, since node $0$
observes speech source $0$ while node $1$ observes speech source $1$. -/
theorem concretePODSWASNConfig_not_isFODS : ¬ IsFODS concretePODSWASNConfig := by
  intro hFods
  have h01 := hFods 0 1
  exact absurd h01 (by decide)

/-- Shared source counts $(\bar{Q}_0, \bar{Q}_1, \bar{Q}_2) = (2, 2, 2)$ for
`concretePODSWASNConfig`. -/
theorem concretePODSWASNConfig_numShared :
    numShared concretePODSWASNConfig = ![2, 2, 2] := by
  ext k
  fin_cases k <;> decide

/-- Shared source set $\mathring{\mathcal{O}}_0 = \{s_0, n_0\}$ at node $0$. -/
theorem concretePODSWASNConfig_sharedObs_zero :
    sharedObs concretePODSWASNConfig 0 =
      ({Sum.inl ⟨0, by decide⟩, Sum.inr ⟨0, by decide⟩} :
        Finset (SourceIdx concretePODSWASNConfig)) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
  · have h1 : (sharedObs concretePODSWASNConfig 0).card = 2 := by
      rw [← numShared_eq_card]
      simpa using congr_fun concretePODSWASNConfig_numShared 0
    have h2 :
        ({Sum.inl ⟨0, by decide⟩, Sum.inr ⟨0, by decide⟩} :
          Finset (SourceIdx concretePODSWASNConfig)).card = 2 := by decide
    rw [h1, h2]

/-- Shared source set $\mathring{\mathcal{O}}_1 = \{s_1, n_0\}$ at node $1$. -/
theorem concretePODSWASNConfig_sharedObs_one :
    sharedObs concretePODSWASNConfig 1 =
      ({Sum.inl ⟨1, by decide⟩, Sum.inr ⟨0, by decide⟩} :
        Finset (SourceIdx concretePODSWASNConfig)) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
  · have h1 : (sharedObs concretePODSWASNConfig 1).card = 2 := by
      rw [← numShared_eq_card]
      simpa using congr_fun concretePODSWASNConfig_numShared 1
    have h2 :
        ({Sum.inl ⟨1, by decide⟩, Sum.inr ⟨0, by decide⟩} :
          Finset (SourceIdx concretePODSWASNConfig)).card = 2 := by decide
    rw [h1, h2]

/-- Shared source set $\mathring{\mathcal{O}}_2 = \{s_0, s_1\}$ at node $2$. -/
theorem concretePODSWASNConfig_sharedObs_two :
    sharedObs concretePODSWASNConfig 2 =
      ({Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩} :
        Finset (SourceIdx concretePODSWASNConfig)) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
  · have h1 : (sharedObs concretePODSWASNConfig 2).card = 2 := by
      rw [← numShared_eq_card]
      simpa using congr_fun concretePODSWASNConfig_numShared 2
    have h2 :
        ({Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩} :
          Finset (SourceIdx concretePODSWASNConfig)).card = 2 := by decide
    rw [h1, h2]

private noncomputable def concreteA :
    ∀ k : Fin 3, Matrix (Fin (concretePODSWASNConfig.M k)) (Fin concretePODSWASNConfig.Q_s) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 0]
  | ⟨1, _⟩ => !![0, 0; 0, 1]
  | ⟨2, _⟩ => !![0, 1; 1, 0; 0, 1]

private noncomputable def concreteB :
    ∀ k : Fin 3, Matrix (Fin (concretePODSWASNConfig.M k)) (Fin concretePODSWASNConfig.Q_n) ℂ
  | ⟨0, _⟩ => !![0; 1]
  | ⟨1, _⟩ => !![1; 0]
  | ⟨2, _⟩ => !![0; 0; 0]

@[simp]
private lemma concreteA_eval_00 (h : 0 < concretePODSWASNConfig.M 0)
    (s : Fin concretePODSWASNConfig.Q_s) :
    concreteA 0 ⟨0, h⟩ s = if (s : ℕ) = 0 then 1 else 0 := by
  fin_cases s <;> rfl

@[simp]
private lemma concreteA_eval_01 (h : 1 < concretePODSWASNConfig.M 0)
    (s : Fin concretePODSWASNConfig.Q_s) :
    concreteA 0 ⟨1, h⟩ s = 0 := by
  fin_cases s <;> rfl

@[simp]
private lemma concreteA_eval_10 (h : 0 < concretePODSWASNConfig.M 1)
    (s : Fin concretePODSWASNConfig.Q_s) :
    concreteA 1 ⟨0, h⟩ s = 0 := by
  fin_cases s <;> rfl

@[simp]
private lemma concreteA_eval_11 (h : 1 < concretePODSWASNConfig.M 1)
    (s : Fin concretePODSWASNConfig.Q_s) :
    concreteA 1 ⟨1, h⟩ s = if (s : ℕ) = 1 then 1 else 0 := by
  fin_cases s <;> rfl

@[simp]
private lemma concreteA_eval_20 (h : 0 < concretePODSWASNConfig.M 2)
    (s : Fin concretePODSWASNConfig.Q_s) :
    concreteA 2 ⟨0, h⟩ s = if (s : ℕ) = 1 then 1 else 0 := by
  fin_cases s <;> rfl

@[simp]
private lemma concreteA_eval_21 (h : 1 < concretePODSWASNConfig.M 2)
    (s : Fin concretePODSWASNConfig.Q_s) :
    concreteA 2 ⟨1, h⟩ s = if (s : ℕ) = 0 then 1 else 0 := by
  fin_cases s <;> rfl

@[simp]
private lemma concreteB_eval_00 (h : 0 < concretePODSWASNConfig.M 0)
    (n : Fin concretePODSWASNConfig.Q_n) :
    concreteB 0 ⟨0, h⟩ n = 0 := by
  fin_cases n; rfl

@[simp]
private lemma concreteB_eval_01 (h : 1 < concretePODSWASNConfig.M 0)
    (n : Fin concretePODSWASNConfig.Q_n) :
    concreteB 0 ⟨1, h⟩ n = 1 := by
  fin_cases n; rfl

@[simp]
private lemma concreteB_eval_10 (h : 0 < concretePODSWASNConfig.M 1)
    (n : Fin concretePODSWASNConfig.Q_n) :
    concreteB 1 ⟨0, h⟩ n = 1 := by
  fin_cases n; rfl

@[simp]
private lemma concreteB_eval_11 (h : 1 < concretePODSWASNConfig.M 1)
    (n : Fin concretePODSWASNConfig.Q_n) :
    concreteB 1 ⟨1, h⟩ n = 0 := by
  fin_cases n; rfl

@[simp]
private lemma concreteB_two_zero (h : 0 < concretePODSWASNConfig.M 2)
    (n : Fin concretePODSWASNConfig.Q_n) :
    concreteB 2 ⟨0, h⟩ n = 0 := by
  fin_cases n; rfl

@[simp]
private lemma concreteB_two_one (h : 1 < concretePODSWASNConfig.M 2)
    (n : Fin concretePODSWASNConfig.Q_n) :
    concreteB 2 ⟨1, h⟩ n = 0 := by
  fin_cases n; rfl

private theorem concrete_hObsZero :
    ∀ (k : Fin 3) (j : SourceIdx concretePODSWASNConfig),
      j ∉ concretePODSWASNConfig.obs k →
        ∀ m : Fin (concretePODSWASNConfig.M k), localSteering concreteA concreteB k m j = 0 := by
  intro k j hj m
  rcases j with s | n
  · fin_cases k <;> fin_cases s <;>
      first
      | exact absurd hj (by decide)
      | (fin_cases m <;> rfl)
  · fin_cases k <;> fin_cases n <;>
      first
      | exact absurd hj (by decide)
      | (fin_cases m <;> rfl)

private lemma sharedOrderEmb_pair_eq {q : Fin 3}
    {a b : SourceIdx concretePODSWASNConfig}
    (hset : sharedObs concretePODSWASNConfig q = {a, b}) :
    ∃ (h0 : 0 < numShared concretePODSWASNConfig q)
      (h1 : 1 < numShared concretePODSWASNConfig q),
      (sharedOrderEmb concretePODSWASNConfig q ⟨0, h0⟩ = a ∧
        sharedOrderEmb concretePODSWASNConfig q ⟨1, h1⟩ = b) ∨
      (sharedOrderEmb concretePODSWASNConfig q ⟨0, h0⟩ = b ∧
        sharedOrderEmb concretePODSWASNConfig q ⟨1, h1⟩ = a) := by
  have hcard : numShared concretePODSWASNConfig q = 2 := by
    have h := congr_fun concretePODSWASNConfig_numShared q
    fin_cases q <;> simpa using h
  have h0 : 0 < numShared concretePODSWASNConfig q := by omega
  have h1 : 1 < numShared concretePODSWASNConfig q := by omega
  refine ⟨h0, h1, ?_⟩
  have hm0 := sharedOrderEmb_mem concretePODSWASNConfig q ⟨0, h0⟩
  have hm1 := sharedOrderEmb_mem concretePODSWASNConfig q ⟨1, h1⟩
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hne : sharedOrderEmb concretePODSWASNConfig q ⟨0, h0⟩ ≠
      sharedOrderEmb concretePODSWASNConfig q ⟨1, h1⟩ := by
    intro heq
    have hinj := (sharedOrderEmb concretePODSWASNConfig q).injective heq
    simp at hinj
  rcases hm0 with rfl | rfl <;> rcases hm1 with h | h
  · exact False.elim (hne h.symm)
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩
  · exact False.elim (hne h.symm)

private theorem concrete_hFullColRank :
    ∀ q : Fin 3,
      Function.Injective
        (reducedSharedSteering concretePODSWASNConfig concreteA concreteB q).mulVec := by
  intro q v w hvw
  have hcard : numShared concretePODSWASNConfig q = 2 := by
    have h := congr_fun concretePODSWASNConfig_numShared q
    fin_cases q <;> simpa using h
  have hM : ∀ r : Fin 2, r.val < concretePODSWASNConfig.M q := by
    intro r
    fin_cases q <;> fin_cases r <;> decide
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c ↦
      reducedSharedSteering concretePODSWASNConfig concreteA concreteB q
        ⟨r.val, hM r⟩ ⟨c.val, by omega⟩
  let v' : Fin 2 → ℂ := fun c ↦ v ⟨c.val, by omega⟩
  let w' : Fin 2 → ℂ := fun c ↦ w ⟨c.val, by omega⟩
  have hTvw : T *ᵥ v' = T *ᵥ w' := by
    ext r
    have hr := congr_fun hvw ⟨r.val, hM r⟩
    simp only [T, v', w', Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsum : ∀ u : Fin (numShared concretePODSWASNConfig q) → ℂ,
        (∑ c : Fin 2,
          reducedSharedSteering concretePODSWASNConfig concreteA concreteB q
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩ * u ⟨c.val, by omega⟩) =
        (∑ c : Fin (numShared concretePODSWASNConfig q),
          reducedSharedSteering concretePODSWASNConfig concreteA concreteB q
            ⟨r.val, hM r⟩ c * u c) := by
      intro u
      refine Finset.sum_bij (fun (c : Fin 2) _ ↦ (⟨c.val, by omega⟩ :
          Fin (numShared concretePODSWASNConfig q))) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c₁ _ c₂ _ h; ext; exact Fin.mk.inj h
      · intro c _; refine ⟨⟨c.val, by omega⟩, Finset.mem_univ _, ?_⟩; ext; rfl
      · intro c _; rfl
    rw [hsum v, hsum w]
    exact hr
  have hUnit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    fin_cases q
    · have hq : numShared concretePODSWASNConfig 0 = 2 := hcard
      change (Matrix.of fun (r c : Fin 2) ↦
          reducedSharedSteering concretePODSWASNConfig concreteA concreteB 0
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩).det ≠ 0
      obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
        sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_zero
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedSharedSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inr,
          localSteering_apply_inl, localSteering_apply_inr]
        simp
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedSharedSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inr, localSteering_apply_inl,
          localSteering_apply_inr, localSteering_apply_inl]
        simp
    · have hq : numShared concretePODSWASNConfig 1 = 2 := hcard
      change (Matrix.of fun (r c : Fin 2) ↦
          reducedSharedSteering concretePODSWASNConfig concreteA concreteB 1
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩).det ≠ 0
      obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
        sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_one
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedSharedSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inr,
          localSteering_apply_inl, localSteering_apply_inr]
        simp
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedSharedSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inr, localSteering_apply_inl,
          localSteering_apply_inr, localSteering_apply_inl]
        simp
    · have hq : numShared concretePODSWASNConfig 2 = 2 := hcard
      change (Matrix.of fun (r c : Fin 2) ↦
          reducedSharedSteering concretePODSWASNConfig concreteA concreteB 2
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩).det ≠ 0
      obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
        sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_two
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedSharedSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inl,
          localSteering_apply_inl, localSteering_apply_inl]
        simp
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedSharedSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inl,
          localSteering_apply_inl, localSteering_apply_inl]
        simp
  have hv'w' : v' = w' := Matrix.mulVec_injective_of_isUnit hUnit hTvw
  ext c
  exact congr_fun hv'w' ⟨c.val, by omega⟩

private lemma sum_mul_ite_val_eq {n : ℕ} (f : Fin n → ℂ) (r : ℕ) :
    (∑ j : Fin n, f j * (if (j : ℕ) = r then (1 : ℂ) else 0)) =
      if h : r < n then f ⟨r, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ r := fun hval ↦ hj (Fin.ext hval)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (j : ℕ) ≠ r := by omega
    simp [hne]

private lemma sharedLocalSteering_concrete (k : Fin 3) (m : Fin (concretePODSWASNConfig.M k))
    (j : SourceIdx concretePODSWASNConfig) :
    sharedLocalSteering concretePODSWASNConfig concreteA concreteB k m j =
      localSteering concreteA concreteB k m j := by
  have hobs : sharedObs concretePODSWASNConfig k = concretePODSWASNConfig.obs k := by
    fin_cases k
    · exact concretePODSWASNConfig_sharedObs_zero
    · exact concretePODSWASNConfig_sharedObs_one
    · exact concretePODSWASNConfig_sharedObs_two
  rw [sharedLocalSteering_apply, hobs]
  split_ifs with h
  · rfl
  · exact (concrete_hObsZero k j h m).symm

private theorem concrete_hDiscoveryNonDegen :
    ∀ q : Fin 3,
      IsUnit (∑ k ∈ otherNodes 3 q,
        (reducedSharedSteeringAt concretePODSWASNConfig concreteA concreteB k q)ᴴ *
          discoverySel concretePODSWASNConfig k q) := by
  intro q
  have hcard : numShared concretePODSWASNConfig q = 2 := by
    have h := congr_fun concretePODSWASNConfig_numShared q
    fin_cases q <;> simpa using h
  have hM00 : 0 < concretePODSWASNConfig.M 0 := by decide
  have hM01 : 1 < concretePODSWASNConfig.M 0 := by decide
  have hM10 : 0 < concretePODSWASNConfig.M 1 := by decide
  have hM11 : 1 < concretePODSWASNConfig.M 1 := by decide
  have hM20 : 0 < concretePODSWASNConfig.M 2 := by decide
  have hM21 : 1 < concretePODSWASNConfig.M 2 := by decide
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hcard)]
  refine isUnit_iff_ne_zero.mpr ?_
  fin_cases q
  · change ((∑ k ∈ otherNodes 3 0,
        (reducedSharedSteeringAt concretePODSWASNConfig concreteA concreteB k 0)ᴴ *
          discoverySel concretePODSWASNConfig k 0).reindex
          (finCongr hcard) (finCongr hcard)).det ≠ 0
    obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
      sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_zero
    · have hother : otherNodes 3 0 = {1, 2} := by decide
      have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [hother, Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Matrix.add_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteeringAt_apply, discoverySel_apply,
        sum_mul_ite_val_eq, hM10, hM11, hM20, hM21, dite_true,
        sharedLocalSteering_concrete]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
    · have hother : otherNodes 3 0 = {1, 2} := by decide
      have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [hother, Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Matrix.add_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteeringAt_apply, discoverySel_apply,
        sum_mul_ite_val_eq, hM10, hM11, hM20, hM21, dite_true,
        sharedLocalSteering_concrete]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
  · change ((∑ k ∈ otherNodes 3 1,
        (reducedSharedSteeringAt concretePODSWASNConfig concreteA concreteB k 1)ᴴ *
          discoverySel concretePODSWASNConfig k 1).reindex
          (finCongr hcard) (finCongr hcard)).det ≠ 0
    obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
      sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_one
    · have hother : otherNodes 3 1 = {0, 2} := by decide
      have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [hother, Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Matrix.add_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteeringAt_apply, discoverySel_apply,
        sum_mul_ite_val_eq, hM00, hM01, hM20, hM21, dite_true,
        sharedLocalSteering_concrete]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
    · have hother : otherNodes 3 1 = {0, 2} := by decide
      have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [hother, Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Matrix.add_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteeringAt_apply, discoverySel_apply,
        sum_mul_ite_val_eq, hM00, hM01, hM20, hM21, dite_true,
        sharedLocalSteering_concrete]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
  · change ((∑ k ∈ otherNodes 3 2,
        (reducedSharedSteeringAt concretePODSWASNConfig concreteA concreteB k 2)ᴴ *
          discoverySel concretePODSWASNConfig k 2).reindex
          (finCongr hcard) (finCongr hcard)).det ≠ 0
    obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
      sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_two
    · have hother : otherNodes 3 2 = {0, 1} := by decide
      have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [hother, Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Matrix.add_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteeringAt_apply, discoverySel_apply,
        sum_mul_ite_val_eq, hM00, hM01, hM10, hM11, dite_true,
        sharedLocalSteering_concrete]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      simp
    · have hother : otherNodes 3 2 = {0, 1} := by decide
      have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [hother, Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Matrix.add_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteeringAt_apply, discoverySel_apply,
        sum_mul_ite_val_eq, hM00, hM01, hM10, hM11, dite_true,
        sharedLocalSteering_concrete]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      simp

/-- Explicit non-degenerate `WASNModel` instance over `concretePODSWASNConfig` with unit source
powers, identity self-noise spatial covariance matrices, and verified full-rank steering. -/
noncomputable def concretePODSWASNModel : WASNModel concretePODSWASNConfig where
  A := concreteA
  B := concreteB
  speechPower := fun _ ↦ 1
  hSpeechPower := fun _ ↦ zero_lt_one
  noisePower := fun _ ↦ 1
  hNoisePower := fun _ ↦ zero_lt_one
  selfNoiseCov := fun _ ↦ 1
  hSelfNoisePosDef := fun _ ↦ Matrix.PosDef.one
  hObsZero := concrete_hObsZero
  hFullColRank := concrete_hFullColRank

/-- `concretePODSWASNModel` satisfies `WASNModel.DiscoveryNonDegen` across all three nodes. -/
theorem concretePODSWASNModel_discoveryNonDegen :
    concretePODSWASNModel.DiscoveryNonDegen :=
  concrete_hDiscoveryNonDegen

private lemma obsOrderEmb_pair_eq {q : Fin 3}
    {a b : SourceIdx concretePODSWASNConfig}
    (hset : concretePODSWASNConfig.obs q = {a, b}) :
    ∃ (h0 : 0 < numObs concretePODSWASNConfig q)
      (h1 : 1 < numObs concretePODSWASNConfig q),
      (obsOrderEmb concretePODSWASNConfig q ⟨0, h0⟩ = a ∧
        obsOrderEmb concretePODSWASNConfig q ⟨1, h1⟩ = b) ∨
      (obsOrderEmb concretePODSWASNConfig q ⟨0, h0⟩ = b ∧
        obsOrderEmb concretePODSWASNConfig q ⟨1, h1⟩ = a) := by
  have hcard : numObs concretePODSWASNConfig q = 2 := by
    fin_cases q <;> decide
  have h0 : 0 < numObs concretePODSWASNConfig q := by omega
  have h1 : 1 < numObs concretePODSWASNConfig q := by omega
  refine ⟨h0, h1, ?_⟩
  have hm0 := obsOrderEmb_mem concretePODSWASNConfig q ⟨0, h0⟩
  have hm1 := obsOrderEmb_mem concretePODSWASNConfig q ⟨1, h1⟩
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hne : obsOrderEmb concretePODSWASNConfig q ⟨0, h0⟩ ≠
      obsOrderEmb concretePODSWASNConfig q ⟨1, h1⟩ := by
    intro heq
    have hinj := (obsOrderEmb concretePODSWASNConfig q).injective heq
    simp at hinj
  rcases hm0 with rfl | rfl <;> rcases hm1 with h | h
  · exact False.elim (hne h.symm)
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩
  · exact False.elim (hne h.symm)

/-- `concretePODSWASNModel` also satisfies full column rank of the full observed compound
steering matrix $\underline{\mathbf{C}}_q$ (`pd_dmwf2025.tex` Section II.A, lines 170–172) at
every node $q \in \{0, 1, 2\}$. -/
theorem concretePODSWASNModel_obsFullColRank (q : Fin 3) :
    Function.Injective
      (reducedObsSteering concretePODSWASNConfig concretePODSWASNModel.A
        concretePODSWASNModel.B q).mulVec := by
  intro v w hvw
  have hcard : numObs concretePODSWASNConfig q = 2 := by
    fin_cases q <;> decide
  have hM : ∀ r : Fin 2, r.val < concretePODSWASNConfig.M q := by
    intro r
    fin_cases q <;> fin_cases r <;> decide
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c ↦
      reducedObsSteering concretePODSWASNConfig concreteA concreteB q
        ⟨r.val, hM r⟩ ⟨c.val, by omega⟩
  let v' : Fin 2 → ℂ := fun c ↦ v ⟨c.val, by omega⟩
  let w' : Fin 2 → ℂ := fun c ↦ w ⟨c.val, by omega⟩
  have hTvw : T *ᵥ v' = T *ᵥ w' := by
    ext r
    have hr := congr_fun hvw ⟨r.val, hM r⟩
    simp only [T, v', w', Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsum : ∀ u : Fin (numObs concretePODSWASNConfig q) → ℂ,
        (∑ c : Fin 2,
          reducedObsSteering concretePODSWASNConfig concreteA concreteB q
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩ * u ⟨c.val, by omega⟩) =
        (∑ c : Fin (numObs concretePODSWASNConfig q),
          reducedObsSteering concretePODSWASNConfig concreteA concreteB q
            ⟨r.val, hM r⟩ c * u c) := by
      intro u
      refine Finset.sum_bij (fun (c : Fin 2) _ ↦ (⟨c.val, by omega⟩ :
          Fin (numObs concretePODSWASNConfig q))) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c₁ _ c₂ _ h; ext; exact Fin.mk.inj h
      · intro c _; refine ⟨⟨c.val, by omega⟩, Finset.mem_univ _, ?_⟩; ext; rfl
      · intro c _; rfl
    rw [hsum v, hsum w]
    exact hr
  have hUnit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    fin_cases q
    · have hq : numObs concretePODSWASNConfig 0 = 2 := by decide
      have hobs0 : concretePODSWASNConfig.obs 0 =
          ({Sum.inl ⟨0, by decide⟩, Sum.inr ⟨0, by decide⟩} :
            Finset (SourceIdx concretePODSWASNConfig)) := by decide
      change (Matrix.of fun (r c : Fin 2) ↦
          reducedObsSteering concretePODSWASNConfig concreteA concreteB 0
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩).det ≠ 0
      obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ := obsOrderEmb_pair_eq hobs0
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedObsSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inr,
          localSteering_apply_inl, localSteering_apply_inr]
        simp
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedObsSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inr, localSteering_apply_inl,
          localSteering_apply_inr, localSteering_apply_inl]
        simp
    · have hq : numObs concretePODSWASNConfig 1 = 2 := by decide
      have hobs1 : concretePODSWASNConfig.obs 1 =
          ({Sum.inl ⟨1, by decide⟩, Sum.inr ⟨0, by decide⟩} :
            Finset (SourceIdx concretePODSWASNConfig)) := by decide
      change (Matrix.of fun (r c : Fin 2) ↦
          reducedObsSteering concretePODSWASNConfig concreteA concreteB 1
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩).det ≠ 0
      obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ := obsOrderEmb_pair_eq hobs1
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedObsSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inr,
          localSteering_apply_inl, localSteering_apply_inr]
        simp
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedObsSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inr, localSteering_apply_inl,
          localSteering_apply_inr, localSteering_apply_inl]
        simp
    · have hq : numObs concretePODSWASNConfig 2 = 2 := by decide
      have hobs2 : concretePODSWASNConfig.obs 2 =
          ({Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩} :
            Finset (SourceIdx concretePODSWASNConfig)) := by decide
      change (Matrix.of fun (r c : Fin 2) ↦
          reducedObsSteering concretePODSWASNConfig concreteA concreteB 2
            ⟨r.val, hM r⟩ ⟨c.val, by omega⟩).det ≠ 0
      obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ := obsOrderEmb_pair_eq hobs2
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedObsSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inl,
          localSteering_apply_inl, localSteering_apply_inl]
        simp
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, reducedObsSteering_apply, Fin.val_zero, Fin.val_one]
        rw [heq0, heq1, localSteering_apply_inl, localSteering_apply_inl,
          localSteering_apply_inl, localSteering_apply_inl]
        simp
  have hv'w' : v' = w' := Matrix.mulVec_injective_of_isUnit hUnit hTvw
  ext c
  exact congr_fun hv'w' ⟨c.val, by omega⟩

/-- `concretePODSWASNModel` also satisfies the ideal first-$\bar{Q}_q$ channel-selector
invertibility condition `hIdeal` at every node $q \in \{0, 1, 2\}$, jointly witnessing all
hypotheses of `WASNModel.columnSpace_ryqRho_eq`. -/
theorem concretePODSWASNModel_idealSel_isUnit (q : Fin 3) :
    IsUnit
      ((reducedSharedSteering concretePODSWASNConfig concretePODSWASNModel.A
          concretePODSWASNModel.B q)ᴴ *
        idealSharedSel concretePODSWASNConfig q) := by
  have hcard : numShared concretePODSWASNConfig q = 2 := by
    have h := congr_fun concretePODSWASNConfig_numShared q
    fin_cases q <;> simpa using h
  have hM00 : 0 < concretePODSWASNConfig.M 0 := by decide
  have hM01 : 1 < concretePODSWASNConfig.M 0 := by decide
  have hM10 : 0 < concretePODSWASNConfig.M 1 := by decide
  have hM11 : 1 < concretePODSWASNConfig.M 1 := by decide
  have hM20 : 0 < concretePODSWASNConfig.M 2 := by decide
  have hM21 : 1 < concretePODSWASNConfig.M 2 := by decide
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hcard)]
  refine isUnit_iff_ne_zero.mpr ?_
  fin_cases q
  · change (((reducedSharedSteering concretePODSWASNConfig concreteA concreteB 0)ᴴ *
        idealSharedSel concretePODSWASNConfig 0).reindex
        (finCongr hcard) (finCongr hcard)).det ≠ 0
    obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
      sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_zero
    · have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, reducedSharedSteering_apply, idealSharedSel_apply,
        sum_mul_ite_val_eq, hM00, hM01, dite_true]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
    · have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, reducedSharedSteering_apply, idealSharedSel_apply,
        sum_mul_ite_val_eq, hM00, hM01, dite_true]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
  · change (((reducedSharedSteering concretePODSWASNConfig concreteA concreteB 1)ᴴ *
        idealSharedSel concretePODSWASNConfig 1).reindex
        (finCongr hcard) (finCongr hcard)).det ≠ 0
    obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
      sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_one
    · have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, reducedSharedSteering_apply, idealSharedSel_apply,
        sum_mul_ite_val_eq, hM10, hM11, dite_true]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
    · have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, reducedSharedSteering_apply, idealSharedSel_apply,
        sum_mul_ite_val_eq, hM10, hM11, dite_true]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      repeat rw [localSteering_apply_inr]
      simp
  · change (((reducedSharedSteering concretePODSWASNConfig concreteA concreteB 2)ᴴ *
        idealSharedSel concretePODSWASNConfig 2).reindex
        (finCongr hcard) (finCongr hcard)).det ≠ 0
    obtain ⟨i0, i1, ⟨heq0, heq1⟩ | ⟨heq0, heq1⟩⟩ :=
      sharedOrderEmb_pair_eq concretePODSWASNConfig_sharedObs_two
    · have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, reducedSharedSteering_apply, idealSharedSel_apply,
        sum_mul_ite_val_eq, hM20, hM21, dite_true]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      simp
    · have hc0 : (finCongr hcard).symm 0 = ⟨0, i0⟩ := by ext; rfl
      have hc1 : (finCongr hcard).symm 1 = ⟨1, i1⟩ := by ext; rfl
      rw [Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, hc1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, reducedSharedSteering_apply, idealSharedSel_apply,
        sum_mul_ite_val_eq, hM20, hM21, dite_true]
      rw [heq0, heq1]
      repeat rw [localSteering_apply_inl]
      simp

/-! ### Joint Non-Vacuity Witness for Reduced-Bandwidth Discovery -/

/-- In `concretePODSWASNConfig`, every distinct pair of nodes shares strictly fewer jointly
observed sources ($Q_{kq} = 1$) than the target node's total shared sources ($\bar{Q}_q = 2$). -/
theorem concretePODSWASNConfig_numJointObs_lt_numShared (k q : Fin 3) (hqk : q ≠ k) :
    numJointObs concretePODSWASNConfig k q < numShared concretePODSWASNConfig q := by
  fin_cases k <;> fin_cases q <;> first | exact absurd rfl hqk | decide

private lemma numShared_concrete_eq_two (q : Fin 3) :
    numShared concretePODSWASNConfig q = 2 := by
  have h := congr_fun concretePODSWASNConfig_numShared q; fin_cases q <;> simpa using h

private noncomputable def redA :
    ∀ k : Fin 3, Matrix (Fin (concretePODSWASNConfig.M k)) (Fin concretePODSWASNConfig.Q_s) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 0] | ⟨1, _⟩ => !![0, 1; 0, 1] | ⟨2, _⟩ => !![1, 1; 0, 2; 0, 0]

private noncomputable def redB :
    ∀ k : Fin 3, Matrix (Fin (concretePODSWASNConfig.M k)) (Fin concretePODSWASNConfig.Q_n) ℂ
  | ⟨0, _⟩ => !![1; 1] | ⟨1, _⟩ => !![1; 2] | ⟨2, _⟩ => !![0; 0; 0]

private lemma red_localSteering_eq (k : Fin 3) (m : Fin (concretePODSWASNConfig.M k))
    (j : SourceIdx concretePODSWASNConfig) :
    localSteering redA redB k m j =
      match k.val, m.val, j with
      | 0, 0, Sum.inl ⟨0, _⟩ | 0, 0, Sum.inr ⟨0, _⟩ | 0, 1, Sum.inr ⟨0, _⟩
      | 1, 0, Sum.inl ⟨1, _⟩ | 1, 1, Sum.inl ⟨1, _⟩ | 1, 0, Sum.inr ⟨0, _⟩
      | 2, 0, Sum.inl ⟨0, _⟩ | 2, 0, Sum.inl ⟨1, _⟩ => 1
      | 1, 1, Sum.inr ⟨0, _⟩ | 2, 1, Sum.inl ⟨1, _⟩ => 2
      | _, _, _ => 0 := by
  fin_cases k <;> fin_cases m <;> rcases j with s | n
  all_goals first | (fin_cases s <;> rfl) | (fin_cases n; rfl)

private theorem red_hObsZero :
    ∀ (k : Fin 3) (j : SourceIdx concretePODSWASNConfig), j ∉ concretePODSWASNConfig.obs k →
      ∀ m : Fin (concretePODSWASNConfig.M k), localSteering redA redB k m j = 0 := by
  intro k j hj m; rcases j with s | n
  · fin_cases k <;> fin_cases s <;> first | exact absurd hj (by decide) | (fin_cases m <;> rfl)
  · fin_cases k <;> fin_cases n <;> first | exact absurd hj (by decide) | (fin_cases m <;> rfl)

private lemma sharedLocalSteering_red (k : Fin 3) (m : Fin (concretePODSWASNConfig.M k))
    (j : SourceIdx concretePODSWASNConfig) :
    sharedLocalSteering concretePODSWASNConfig redA redB k m j =
      localSteering redA redB k m j := by
  have hobs : sharedObs concretePODSWASNConfig k = concretePODSWASNConfig.obs k := by
    fin_cases k
    · exact concretePODSWASNConfig_sharedObs_zero
    · exact concretePODSWASNConfig_sharedObs_one
    · exact concretePODSWASNConfig_sharedObs_two
  rw [sharedLocalSteering_apply, hobs]
  split_ifs with h <;> first | rfl | exact (red_hObsZero k j h m).symm

private lemma sum_otherNodes3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) (q : Fin 3) :
    ∑ k ∈ otherNodes 3 q, f k = match q with
      | ⟨0, _⟩ => f 1 + f 2 | ⟨1, _⟩ => f 0 + f 2 | ⟨2, _⟩ => f 0 + f 1 := by
  rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · rw [show otherNodes 3 0 = {1, 2} by decide, Finset.sum_pair (by decide)]
  · rw [show otherNodes 3 1 = {0, 2} by decide, Finset.sum_pair (by decide)]
  · rw [show otherNodes 3 2 = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma mulVec_injective_of_top2_det_ne_zero {m n : ℕ} (hn : n = 2)
    (h0 : 0 < m) (h1 : 1 < m) (M : Matrix (Fin m) (Fin n) ℂ)
    (hdet : M ⟨0, h0⟩ ⟨0, by omega⟩ * M ⟨1, h1⟩ ⟨1, by omega⟩ -
      M ⟨0, h0⟩ ⟨1, by omega⟩ * M ⟨1, h1⟩ ⟨0, by omega⟩ ≠ 0) :
    Function.Injective M.mulVec := by
  subst hn; intro v w hvw
  let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c ↦ M (if r = 0 then ⟨0, h0⟩ else ⟨1, h1⟩) c
  have hTvw : T *ᵥ v = T *ᵥ w := by ext r; exact congr_fun hvw (if r = 0 then ⟨0, h0⟩ else ⟨1, h1⟩)
  have hUnit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr <|
    isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; simpa [T] using hdet)
  exact Matrix.mulVec_injective_of_isUnit hUnit hTvw

private abbrev sharedPairDetNeZero (q : Fin 3)
    (f : SourceIdx concretePODSWASNConfig → Fin 2 → ℂ) : Prop :=
  match q with
  | ⟨0, _⟩ => f (Sum.inl ⟨0, by decide⟩) 0 * f (Sum.inr ⟨0, by decide⟩) 1 -
      f (Sum.inl ⟨0, by decide⟩) 1 * f (Sum.inr ⟨0, by decide⟩) 0 ≠ 0
  | ⟨1, _⟩ => f (Sum.inl ⟨1, by decide⟩) 0 * f (Sum.inr ⟨0, by decide⟩) 1 -
      f (Sum.inl ⟨1, by decide⟩) 1 * f (Sum.inr ⟨0, by decide⟩) 0 ≠ 0
  | ⟨2, _⟩ => f (Sum.inl ⟨0, by decide⟩) 0 * f (Sum.inl ⟨1, by decide⟩) 1 -
      f (Sum.inl ⟨0, by decide⟩) 1 * f (Sum.inl ⟨1, by decide⟩) 0 ≠ 0

private lemma det_ne_zero_of_shared_pair {q : Fin 3}
    (f : SourceIdx concretePODSWASNConfig → Fin 2 → ℂ) (h : sharedPairDetNeZero q f)
    (i0 : 0 < numShared concretePODSWASNConfig q) (i1 : 1 < numShared concretePODSWASNConfig q) :
    f (sharedOrderEmb concretePODSWASNConfig q ⟨0, i0⟩) 0 *
      f (sharedOrderEmb concretePODSWASNConfig q ⟨1, i1⟩) 1 -
    f (sharedOrderEmb concretePODSWASNConfig q ⟨0, i0⟩) 1 *
      f (sharedOrderEmb concretePODSWASNConfig q ⟨1, i1⟩) 0 ≠ 0 := by
  have hswap : ∀ a b c d : ℂ, a * d - b * c ≠ 0 → c * b - d * a ≠ 0 :=
    fun _ _ _ _ hne h0 ↦ hne (by linear_combination -h0)
  rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · obtain ⟨_, _, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := sharedOrderEmb_pair_eq
      concretePODSWASNConfig_sharedObs_zero <;>
    first | simpa only [h0, h1] using h | simpa only [h0, h1] using hswap _ _ _ _ h
  · obtain ⟨_, _, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := sharedOrderEmb_pair_eq
      concretePODSWASNConfig_sharedObs_one <;>
    first | simpa only [h0, h1] using h | simpa only [h0, h1] using hswap _ _ _ _ h
  · obtain ⟨_, _, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := sharedOrderEmb_pair_eq
      concretePODSWASNConfig_sharedObs_two <;>
    first | simpa only [h0, h1] using h | simpa only [h0, h1] using hswap _ _ _ _ h

private lemma isUnit_of_shared_pair_det {q : Fin 3}
    (M : Matrix (Fin (numShared concretePODSWASNConfig q))
      (Fin (numShared concretePODSWASNConfig q)) ℂ)
    (f : SourceIdx concretePODSWASNConfig → Fin 2 → ℂ)
    (hentry : ∀ r c, M r c = f (sharedOrderEmb concretePODSWASNConfig q r)
      ⟨c.val, by have := numShared_concrete_eq_two q; omega⟩)
    (h : sharedPairDetNeZero q f) : IsUnit M := by
  have hn := numShared_concrete_eq_two q
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hn)]
  refine isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hentry, finCongr_symm_apply,
      Fin.val_cast, Fin.val_zero, Fin.val_one]
    exact det_ne_zero_of_shared_pair f h (by omega) (by omega))

private theorem red_hFullColRank (q : Fin 3) :
    Function.Injective (reducedSharedSteering concretePODSWASNConfig redA redB q).mulVec := by
  have hM0 : 0 < concretePODSWASNConfig.M q := by fin_cases q <;> decide
  have hM1 : 1 < concretePODSWASNConfig.M q := by fin_cases q <;> decide
  have hn := numShared_concrete_eq_two q
  refine mulVec_injective_of_top2_det_ne_zero hn hM0 hM1 _ ?_
  have hdet := det_ne_zero_of_shared_pair (q := q)
    (fun j r ↦ localSteering redA redB q (if r.val = 0 then ⟨0, hM0⟩ else ⟨1, hM1⟩) j)
    (by fin_cases q <;> simp only [sharedPairDetNeZero, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero, red_localSteering_eq] <;> norm_num) (by omega) (by omega)
  simpa only [reducedSharedSteering_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
    one_ne_zero, mul_comm] using hdet

/-- Explicit 3-node PODS `WASNModel` over `concretePODSWASNConfig` whose row-0 steering entries
are nonzero for every observed source, jointly witnessing `DiscoveryNonDegen`, full column rank,
ideal-selector invertibility, `hRed`, and a discrete probability-space `SignalRealization`. -/
noncomputable def concreteReducedPODSModel : WASNModel concretePODSWASNConfig :=
  { A := redA, B := redB, speechPower := fun _ ↦ 1, hSpeechPower := fun _ ↦ zero_lt_one,
    noisePower := fun _ ↦ 1, hNoisePower := fun _ ↦ zero_lt_one,
    selfNoiseCov := fun _ ↦ 1, hSelfNoisePosDef := fun _ ↦ Matrix.PosDef.one,
    hObsZero := red_hObsZero, hFullColRank := red_hFullColRank }

/-- `concreteReducedPODSModel` satisfies `WASNModel.DiscoveryNonDegen` at every node. -/
theorem concreteReducedPODSModel_discoveryNonDegen :
    concreteReducedPODSModel.DiscoveryNonDegen := fun q ↦ by
  have hM0 : ∀ k : Fin 3, 0 < concretePODSWASNConfig.M k := fun k ↦ by fin_cases k <;> decide
  have hM1 : ∀ k : Fin 3, 1 < concretePODSWASNConfig.M k := fun k ↦ by fin_cases k <;> decide
  refine isUnit_of_shared_pair_det _
    (fun j c ↦ ∑ k ∈ otherNodes 3 q,
      star (localSteering redA redB k (if c.val = 0 then ⟨0, hM0 k⟩ else ⟨1, hM1 k⟩) j))
    (fun r c ↦ by
      rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [concreteReducedPODSModel, Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteeringAt_apply, discoverySel_apply, sum_mul_ite_val_eq,
        sharedLocalSteering_red]
      have := numShared_concrete_eq_two q
      rcases (by omega : c.val = 0 ∨ c.val = 1) with hc | hc <;> simp [hc, hM0 k, hM1 k])
    (by fin_cases q <;> simp only [sharedPairDetNeZero, sum_otherNodes3, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero, red_localSteering_eq] <;> norm_num)

/-- `concreteReducedPODSModel` satisfies full column rank of the observed compound steering matrix
$\underline{\mathbf{C}}_q$ at every node $q \in \{0, 1, 2\}$. -/
theorem concreteReducedPODSModel_obsFullColRank (q : Fin 3) :
    Function.Injective (reducedObsSteering concretePODSWASNConfig
        concreteReducedPODSModel.A concreteReducedPODSModel.B q).mulVec := by
  rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · refine mulVec_injective_of_top2_det_ne_zero (by decide) (by decide) (by decide) _ ?_
    obtain ⟨_, _, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := obsOrderEmb_pair_eq (q := 0)
      (a := Sum.inl ⟨0, by decide⟩) (b := Sum.inr ⟨0, by decide⟩) (by decide) <;>
    · simp only [concreteReducedPODSModel, reducedObsSteering_apply, h0, h1, red_localSteering_eq]
      norm_num
  · refine mulVec_injective_of_top2_det_ne_zero (by decide) (by decide) (by decide) _ ?_
    obtain ⟨_, _, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := obsOrderEmb_pair_eq (q := 1)
      (a := Sum.inl ⟨1, by decide⟩) (b := Sum.inr ⟨0, by decide⟩) (by decide) <;>
    · simp only [concreteReducedPODSModel, reducedObsSteering_apply, h0, h1, red_localSteering_eq]
      norm_num
  · refine mulVec_injective_of_top2_det_ne_zero (by decide) (by decide) (by decide) _ ?_
    obtain ⟨_, _, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := obsOrderEmb_pair_eq (q := 2)
      (a := Sum.inl ⟨0, by decide⟩) (b := Sum.inl ⟨1, by decide⟩) (by decide) <;>
    · simp only [concreteReducedPODSModel, reducedObsSteering_apply, h0, h1, red_localSteering_eq]
      norm_num

/-- `concreteReducedPODSModel` satisfies ideal first-$\bar{Q}_q$ channel-selector invertibility
at every node $q \in \{0, 1, 2\}$. -/
theorem concreteReducedPODSModel_idealSel_isUnit (q : Fin 3) :
    IsUnit ((reducedSharedSteering concretePODSWASNConfig concreteReducedPODSModel.A
        concreteReducedPODSModel.B q)ᴴ * idealSharedSel concretePODSWASNConfig q) := by
  have hM0 : 0 < concretePODSWASNConfig.M q := by fin_cases q <;> decide
  have hM1 : 1 < concretePODSWASNConfig.M q := by fin_cases q <;> decide
  refine isUnit_of_shared_pair_det _
    (fun j c ↦ star (localSteering redA redB q (if c.val = 0 then ⟨0, hM0⟩ else ⟨1, hM1⟩) j))
    (fun r c ↦ by
      simp only [concreteReducedPODSModel, Matrix.mul_apply, Matrix.conjTranspose_apply,
        reducedSharedSteering_apply, idealSharedSel_apply, sum_mul_ite_val_eq]
      have := numShared_concrete_eq_two q
      rcases (by omega : c.val = 0 ∨ c.val = 1) with hc | hc <;> simp [hc, hM0, hM1])
    (by fin_cases q <;> simp only [sharedPairDetNeZero, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero, red_localSteering_eq] <;> norm_num)

/-- Explicit binary padding matrices $\boldsymbol{\Pi}_{kq} \in \{0, 1\}^{(\bar{Q}_q - Q_{kq})
\times Q_{kq}}$ for reduced-bandwidth discovery on `concretePODSWASNConfig`. -/
@[expose] def concreteReducedPODSPad (k q : Fin 3) :
    Matrix (Fin (numShared concretePODSWASNConfig q - numJointObs concretePODSWASNConfig k q))
      (Fin (numJointObs concretePODSWASNConfig k q)) ℂ :=
  Matrix.of fun _ _ ↦ if k.val = 0 ∨ (k.val = 1 ∧ q.val = 0) then 0 else 1

private lemma red_pad_term_apply {k q : Fin 3} (hkq : k ≠ q)
    (r c : Fin (numShared concretePODSWASNConfig q)) :
    ((reducedSharedSteeringAt concretePODSWASNConfig redA redB k q)ᴴ *
      reducedDiscoverySel concretePODSWASNConfig k q *
      (extendedDiscoveryPad concretePODSWASNConfig k q (concreteReducedPODSPad k q))ᴴ) r c =
      star (localSteering redA redB k ⟨0, by fin_cases k <;> decide⟩
        (sharedOrderEmb concretePODSWASNConfig q r)) *
        (if c.val = 0 then 1 else if k.val = 0 ∨ (k.val = 1 ∧ q.val = 0) then 0 else 1) := by
  have hJ : numJointObs concretePODSWASNConfig k q = 1 := by
    fin_cases k <;> fin_cases q <;> first | exact absurd rfl hkq | decide
  have hM0 : 0 < concretePODSWASNConfig.M k := by fin_cases k <;> decide
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩
    (fun _ _ hx ↦ absurd (Fin.ext (by omega)) hx) (fun h ↦ absurd (Finset.mem_univ _) h),
    Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, reducedSharedSteeringAt_apply, reducedDiscoverySel_apply,
    sum_mul_ite_val_eq, hM0, dite_true, sharedLocalSteering_red, extendedDiscoveryPad_apply,
    concreteReducedPODSPad, Matrix.of_apply]
  congr 1; split_ifs <;> first | omega | simp

/-- `concreteReducedPODSModel` with `concreteReducedPODSPad` satisfies the reduced-bandwidth
discovery non-degeneracy hypothesis `hRed` at every node $q \in \{0, 1, 2\}$. -/
theorem concreteReducedPODSModel_hRed (q : Fin 3) :
    IsUnit (∑ k ∈ otherNodes 3 q,
      (reducedSharedSteeringAt concretePODSWASNConfig concreteReducedPODSModel.A
          concreteReducedPODSModel.B k q)ᴴ *
        reducedDiscoverySel concretePODSWASNConfig k q *
        (extendedDiscoveryPad concretePODSWASNConfig k q (concreteReducedPODSPad k q))ᴴ) :=
  isUnit_of_shared_pair_det _
    (fun j c ↦ ∑ k ∈ otherNodes 3 q,
      star (localSteering redA redB k ⟨0, by fin_cases k <;> decide⟩ j) *
        (if c.val = 0 then 1 else if k.val = 0 ∨ (k.val = 1 ∧ q.val = 0) then 0 else 1))
    (fun r c ↦ by
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k hk ↦ red_pad_term_apply (mem_otherNodes.mp hk) r c)
    (by fin_cases q <;> simp only [sharedPairDetNeZero, sum_otherNodes3, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero, red_localSteering_eq] <;> norm_num)

/-- Discrete 16-point sample space carrying `podsWitnessProbMeasure` and 10 pairwise-orthogonal
Walsh–Rademacher random variables realizing `concreteReducedPODSModel`. -/
@[expose] def PODSWitnessSampleSpace : Type := Fin 16
instance : Fintype PODSWitnessSampleSpace := inferInstanceAs (Fintype (Fin 16))
instance : DecidableEq PODSWitnessSampleSpace := inferInstanceAs (DecidableEq (Fin 16))
instance : MeasurableSpace PODSWitnessSampleSpace := ⊤
private instance : DiscreteMeasurableSpace PODSWitnessSampleSpace := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure $\mu = \frac{1}{16}\sum_{\omega=0}^{15} \delta_\omega$ on
`PODSWitnessSampleSpace`. -/
noncomputable def podsWitnessProbMeasure : MeasureTheory.Measure PODSWitnessSampleSpace :=
  (16 : ENNReal)⁻¹ • MeasureTheory.Measure.count
noncomputable instance : MeasureTheory.MeasureSpace PODSWitnessSampleSpace :=
  ⟨podsWitnessProbMeasure⟩

/-- `podsWitnessProbMeasure` is a genuine probability measure ($\mu(\Omega) = 1$). -/
theorem isProbabilityMeasure_podsWitnessProbMeasure :
    MeasureTheory.IsProbabilityMeasure podsWitnessProbMeasure := ⟨by
  change ((16 : ENNReal)⁻¹ • MeasureTheory.Measure.count) Set.univ = 1
  rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_univ,
    show ENat.card PODSWitnessSampleSpace = 16 from by change ENat.card (Fin 16) = 16; simp]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private instance : MeasureTheory.IsProbabilityMeasure podsWitnessProbMeasure :=
  isProbabilityMeasure_podsWitnessProbMeasure
private lemma pods_integrable (f : PODSWitnessSampleSpace → ℂ) :
    MeasureTheory.Integrable f podsWitnessProbMeasure := .of_finite
private def podsEvenPop4 (x : ℕ) : Bool :=
  ((x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)) % 2 == 0
private def podsWalshVal (mask : Fin 16) (ω : PODSWitnessSampleSpace) : ℂ :=
  if podsEvenPop4 (mask.val &&& (ω : Fin 16).val) then 1 else -1
private def podsSensorMask (k : Fin 3) (m : Fin (concretePODSWASNConfig.M k)) : Fin 16 :=
  ⟨4 + 2 * k.val + m.val, by fin_cases k <;> fin_cases m <;> decide⟩

private lemma integral_podsWitnessProbMeasure (f : PODSWitnessSampleSpace → ℂ) :
    ∫ ω, f ω ∂podsWitnessProbMeasure = (1 / 16 : ℂ) * ∑ ω : PODSWitnessSampleSpace, f ω := by
  rw [MeasureTheory.integral_fintype (pods_integrable f)]
  have hreal : ∀ ω : PODSWitnessSampleSpace, podsWitnessProbMeasure.real {ω} = (1 / 16 : ℝ) := by
    intro ω; rw [MeasureTheory.measureReal_def]
    change (((16 : ENNReal)⁻¹ • MeasureTheory.Measure.count) {ω}).toReal = 1 / 16
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_singleton, mul_one,
      ENNReal.toReal_inv]; norm_num
  simp_rw [hreal, Complex.real_smul]; rw [← Finset.mul_sum]; push_cast; rfl

private lemma podsWalshVal_mul_star (m₁ m₂ : Fin 16) (ω : PODSWitnessSampleSpace) :
    podsWalshVal m₁ ω * star (podsWalshVal m₂ ω) =
      if (podsEvenPop4 (m₁.val &&& (ω : Fin 16).val) ==
          podsEvenPop4 (m₂.val &&& (ω : Fin 16).val)) then 1 else -1 := by
  unfold podsWalshVal
  cases podsEvenPop4 (m₁.val &&& (ω : Fin 16).val) <;>
    cases podsEvenPop4 (m₂.val &&& (ω : Fin 16).val) <;> simp

private lemma integral_podsWalshVal_self (m : Fin 16) :
    ∫ ω, podsWalshVal m ω * star (podsWalshVal m ω) ∂podsWitnessProbMeasure = 1 := by
  rw [integral_podsWitnessProbMeasure]
  simp only [podsWalshVal_mul_star, beq_self_eq_true, ↓reduceIte, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ : Finset PODSWitnessSampleSpace).card = 16 from Fintype.card_fin 16]
  norm_num

private lemma integral_podsWalshVal_orthog (m₁ m₂ : Fin 16) (hne : m₁ ≠ m₂) :
    ∫ ω, podsWalshVal m₁ ω * star (podsWalshVal m₂ ω) ∂podsWitnessProbMeasure = 0 := by
  have hxor_pop : ∀ a b : Fin 16,
      (podsEvenPop4 a.val == podsEvenPop4 b.val) = podsEvenPop4 (a.val ^^^ b.val) := by decide
  have hsum0 : ∀ m : Fin 16, m.val ≠ 0 →
      (∑ ω : Fin 16, if podsEvenPop4 (m.val &&& ω.val) then (1 : ℤ) else -1) = 0 := by decide
  have hpair : ∀ ω : Fin 16, (podsEvenPop4 (m₁.val &&& ω.val) == podsEvenPop4 (m₂.val &&& ω.val)) =
      podsEvenPop4 ((m₁.val ^^^ m₂.val) &&& ω.val) := fun ω ↦ by
    have hdist : (m₁.val &&& ω.val) ^^^ (m₂.val &&& ω.val) = (m₁.val ^^^ m₂.val) &&& ω.val :=
      Nat.eq_of_testBit_eq fun i ↦ by
        simp [Nat.testBit_xor, Nat.testBit_and]
        cases m₁.val.testBit i <;> cases m₂.val.testBit i <;> cases ω.val.testBit i <;> rfl
    simpa [hdist] using hxor_pop ⟨m₁.val &&& ω.val, lt_of_le_of_lt Nat.and_le_left m₁.isLt⟩
      ⟨m₂.val &&& ω.val, lt_of_le_of_lt Nat.and_le_left m₂.isLt⟩
  have hcast := congrArg (Int.cast : ℤ → ℂ)
    (hsum0 ⟨m₁.val ^^^ m₂.val, by revert m₁ m₂; decide⟩ (by revert m₁ m₂ hne; decide))
  push_cast at hcast; rw [integral_podsWitnessProbMeasure]; simp_rw [podsWalshVal_mul_star]
  change (1 / 16 : ℂ) * (∑ ω : Fin 16,
    if (podsEvenPop4 (m₁.val &&& ω.val) == podsEvenPop4 (m₂.val &&& ω.val)) = true
    then (1 : ℂ) else -1) = 0
  simp_rw [hpair]; rw [hcast, mul_zero]

private lemma podsSensorMask_ne {k₁ k₂ : Fin 3}
    {m₁ : Fin (concretePODSWASNConfig.M k₁)} {m₂ : Fin (concretePODSWASNConfig.M k₂)}
    (hne : (⟨k₁, m₁⟩ : SensorIdx concretePODSWASNConfig) ≠ ⟨k₂, m₂⟩) :
    podsSensorMask k₁ m₁ ≠ podsSensorMask k₂ m₂ := by
  have h1 : k₁.val < 2 → m₁.val < 2 := by fin_cases k₁ <;> fin_cases m₁ <;> decide
  have h2 : k₂.val < 2 → m₂.val < 2 := by fin_cases k₂ <;> fin_cases m₂ <;> decide
  intro heq
  have hval : 4 + 2 * k₁.val + m₁.val = 4 + 2 * k₂.val + m₂.val := congrArg Fin.val heq
  have hk : k₁ = k₂ := Fin.ext (by omega)
  subst hk; exact hne (congrArg (Sigma.mk k₁) (Fin.ext (by omega)))

/-- Concrete `SignalRealization` of `concreteReducedPODSModel` on
`(PODSWitnessSampleSpace, podsWitnessProbMeasure)` using 10 distinct nonzero Walsh–Rademacher
characters (masks $1, 2$ for speech, $3$ for noise, and $4, \dots, 10$ for the 7 sensors). -/
noncomputable def concreteReducedPODSSignalRealization :
    SignalRealization concreteReducedPODSModel PODSWitnessSampleSpace podsWitnessProbMeasure :=
  { s_lat := fun ω s ↦ podsWalshVal ⟨s.val + 1, by have : s.val < 2 := s.isLt; omega⟩ ω,
    n_lat := fun ω _ ↦ podsWalshVal ⟨3, by decide⟩ ω,
    v := fun ω k m ↦ podsWalshVal (podsSensorMask k m) ω,
    int_ss := fun _ _ ↦ pods_integrable _, int_nn := fun _ _ ↦ pods_integrable _,
    int_vv := fun _ _ _ _ ↦ pods_integrable _, int_sn := fun _ _ ↦ pods_integrable _,
    int_sv := fun _ _ _ ↦ pods_integrable _, int_nv := fun _ _ _ ↦ pods_integrable _,
    cov_ss := fun s₁ s₂ ↦ by
      change _ = Matrix.diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) s₁ s₂
      by_cases h : s₁ = s₂
      · subst h; rw [integral_podsWalshVal_self, Matrix.diagonal_apply_eq, Complex.ofReal_one]
      · rw [Matrix.diagonal_apply_ne _ h]
        refine integral_podsWalshVal_orthog _ _ fun heq ↦ h (Fin.ext (by
          have := congrArg Fin.val heq; dsimp only at this; omega)),
    cov_nn := fun n₁ n₂ ↦ by
      have hn : n₁ = n₂ := by fin_cases n₁; fin_cases n₂; rfl
      subst hn; change _ = Matrix.diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) n₁ n₁
      rw [integral_podsWalshVal_self, Matrix.diagonal_apply_eq, Complex.ofReal_one],
    cov_vv := fun k₁ m₁ k₂ m₂ ↦ by
      by_cases hk : k₁ = k₂
      · subst hk; by_cases hm : m₁ = m₂
        · subst hm; rw [integral_podsWalshVal_self]
          simp only [↓reduceDIte, concreteReducedPODSModel, Matrix.one_apply_eq]
        · simp only [↓reduceDIte, concreteReducedPODSModel, Matrix.one_apply_ne hm]
          exact integral_podsWalshVal_orthog _ _
            (podsSensorMask_ne fun h ↦ hm (eq_of_heq (Sigma.mk.inj h).2))
      · simp only [hk, ↓reduceDIte]
        exact integral_podsWalshVal_orthog _ _ (podsSensorMask_ne fun h ↦ hk (Sigma.mk.inj h).1),
    cov_sn := fun s _ ↦ by
      refine integral_podsWalshVal_orthog _ _ fun heq ↦ ?_
      have hs : s.val < 2 := s.isLt; have := congrArg Fin.val heq; dsimp only at this; omega,
    cov_sv := fun s k m ↦ by
      refine integral_podsWalshVal_orthog _ _ fun heq ↦ ?_
      have hs : s.val < 2 := s.isLt
      have := congrArg Fin.val heq; dsimp only [podsSensorMask] at this; omega,
    cov_nv := fun _ k m ↦ by
      refine integral_podsWalshVal_orthog _ _ fun heq ↦ ?_
      have := congrArg Fin.val heq; dsimp only [podsSensorMask] at this; omega }

end Papers.arxiv_2603_09735
