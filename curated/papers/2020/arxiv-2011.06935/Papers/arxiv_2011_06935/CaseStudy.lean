module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishfaq Hussain, Janibul Bashir,
   "Mathematical Analysis of Path MTU Discovery With New Generation Networks", arXiv:2011.06935
   (v2), https://arxiv.org/abs/2011.06935. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06935.Model

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case Study and Total Time-Delay Decomposition (`arXiv:2011.06935v2`, Section IV)

This module formalizes the 5-intermediate-node PMTUD case study (Figure 1, Section IV-A) and total
transmission-time decomposition (Section IV-B) from Ishfaq Hussain and Janibul Bashir,
*"Mathematical Analysis of Path MTU Discovery With New Generation Networks"*
(`arXiv:2011.06935v2`), inside `namespace Papers.arxiv_2011_06935`.

## Main declarations

- `caseStudyNetwork`: explicit 5-intermediate-node (`6`-link) network path from Figure 1
  (`Figure_1.pdf`) with initial packet size `1800` octets and link MTUs
  `(1800, 1800, 1600, 1500, 1575, 1400)`, proved admissible (`caseStudyNetwork_admissible`) and
  verified via `pmtudExecute` to drop at intermediate nodes `[2, 3, 5]`
  (`pmtudExecute_caseStudyNetwork`) before succeeding with packet size `1400`
  (`pmtudFinalSize_caseStudyNetwork`).
- `caseStudy_round_wastages`, `caseStudy_success_delay`, `caseStudy_hom_wastage`,
  `caseStudy_total_time`: homogeneous per-round wastages `T_{w1}, T_{w2}, T_{w3}` (Eqs. (1)--(3)),
  successful delivery delay `T_4 = 6(^p T_d)` (Eqs. (4)--(6)), total time wastage
  `^p T_w = 10(^p T_d + ^p T'_d) + 3 T_f` (Eqs. (7)--(9)), and total delay
  `^p T = 6(^p T_d) + 10(^p T_d + ^p T'_d) + 3 T_f` (Eq. (11)).
- `transWastage1`, `transWastage2`, `transWastage3`, `caseStudyHetWastage`,
  `caseStudy_het_gt_hom`, `caseStudy_hom_le_het`: heterogeneous per-round time wastage under the
  practical packet-size delay ordering `T_{d1} > T_{d2} > T_{d3} > T_{d4}` (Eq. (10)) and its
  comparison with the homogeneous `T_{d4}` baseline.
- `total_time_decomposition`, `total_time_no_drop`: general identity
  `^p T = (n + 1) ^p T_d + ^p T_w` and zero-drop reduction `^p T = (n + 1) ^p T_d` (Section IV-B).

## Source correspondence

- `math.tex` (`arXiv:2011.06935v2`, Section IV) and `Figure_1.pdf`:
  - Figure 1 (`math.tex:6--15`, `57--88`): `caseStudyLinkMtu`, `caseStudyNetwork`,
    `caseStudyNetwork_admissible`, `pmtudExecute_caseStudyNetwork`,
    `pmtudFinalSize_caseStudyNetwork`.
  - Equations (1)--(3) (`math.tex:67--80`): `caseStudy_round_wastages`.
  - Equations (4)--(6) (`math.tex:83--87`): `caseStudy_success_delay`.
  - Equations (7)--(9) (`math.tex:91--96`): `caseStudy_hom_wastage`.
  - Equation (10) (`math.tex:100--106`): `transWastage1`, `transWastage2`, `transWastage3`,
    `caseStudyHetWastage`, `caseStudyHetWastage_eq_hetListWastage`, `caseStudy_het_gt_hom`,
    `caseStudy_hom_le_het`.
  - Equation (11) (`math.tex:109--112`): `caseStudy_total_time`.
  - Section IV-B (`math.tex:116--121`): `total_time_decomposition`, `total_time_no_drop`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full cross-revision alignment notes.
-/

public section

namespace Papers.arxiv_2011_06935

/-! ### 1. Explicit 5-Node Case Study Network (`Figure_1.pdf`) -/

/-- Link MTU profile for the 5-intermediate-node (`6`-link) case-study network from Figure 1
(`Figure_1.pdf`): `(1800, 1800, 1600, 1500, 1575, 1400)` octets. -/
@[expose] def caseStudyLinkMtu : Fin 6 → ℕ
  | ⟨0, _⟩ => 1800
  | ⟨1, _⟩ => 1800
  | ⟨2, _⟩ => 1600
  | ⟨3, _⟩ => 1500
  | ⟨4, _⟩ => 1575
  | ⟨5, _⟩ => 1400

/-- Concrete 5-intermediate-node network path from Figure 1 (`Figure_1.pdf`) with initial packet
size `1800` octets and link MTUs `caseStudyLinkMtu`. -/
@[expose] def caseStudyNetwork : PmtudPath 5 where
  linkMtu := caseStudyLinkMtu
  initSize := 1800

/-- `caseStudyNetwork` satisfies `AdmissiblePath` (all link MTUs positive and `1800 ≤ 1800`). -/
theorem caseStudyNetwork_admissible : AdmissiblePath caseStudyNetwork :=
  ⟨by decide, by decide⟩

/-- Running PMTUD on `caseStudyNetwork` produces packet drops at intermediate nodes `2`, `3`, and
`5` in order. -/
theorem pmtudExecute_caseStudyNetwork : pmtudExecute caseStudyNetwork = [2, 3, 5] := by
  rw [pmtudExecute_eq_scanGo]
  decide

/-- After truncations at nodes `2`, `3`, and `5`, the 4th transmission on `caseStudyNetwork`
succeeds with packet size `1400` octets. -/
theorem pmtudFinalSize_caseStudyNetwork : pmtudFinalSize caseStudyNetwork = 1400 := by
  rw [pmtudFinalSize_eq_scanGo]
  decide

/-- Homogeneous per-round time wastages for the three failed transmissions in Section IV-A
(Equations (1)--(3)): `T_{w1} = 2(^p T_d + ^p T'_d) + T_f`,
`T_{w2} = 3(^p T_d + ^p T'_d) + T_f`, and `T_{w3} = 5(^p T_d + ^p T'_d) + T_f`. -/
theorem caseStudy_round_wastages (d : HopDelays) :
    singleDropWastage d 2 = 2 * (d.fwdDelay + d.icmpDelay) + d.fragDelay ∧
      singleDropWastage d 3 = 3 * (d.fwdDelay + d.icmpDelay) + d.fragDelay ∧
      singleDropWastage d 5 = 5 * (d.fwdDelay + d.icmpDelay) + d.fragDelay := by
  simp only [singleDropWastage_eq]
  norm_num

/-! ### 2. Heterogeneous Per-Round Time Wastage -/

/-- Time wastage `2(T_{D1} + T'_{D1}) + T_F` on the 1st transmission truncated at intermediate
node `2`. -/
@[expose] def transWastage1 (d1 : TransHopDelays) (tF : ℝ) : ℝ :=
  2 * (d1.fwdDelay + d1.icmpDelay) + tF

/-- Time wastage `3(T_{D2} + T'_{D2}) + T_F` on the 2nd transmission truncated at intermediate
node `3`. -/
@[expose] def transWastage2 (d2 : TransHopDelays) (tF : ℝ) : ℝ :=
  3 * (d2.fwdDelay + d2.icmpDelay) + tF

/-- Time wastage `5(T_{D3} + T'_{D3}) + T_F` on the 3rd transmission truncated at intermediate
node `5`. -/
@[expose] def transWastage3 (d3 : TransHopDelays) (tF : ℝ) : ℝ :=
  5 * (d3.fwdDelay + d3.icmpDelay) + tF

/-- Total heterogeneous time wastage across the three failed transmissions at nodes `2`, `3`, and
`5`. -/
@[expose] def caseStudyHetWastage (d1 d2 d3 : TransHopDelays) (tF : ℝ) : ℝ :=
  transWastage1 d1 tF + transWastage2 d2 tF + transWastage3 d3 tF

@[simp]
theorem caseStudyHetWastage_eq (d1 d2 d3 : TransHopDelays) (tF : ℝ) :
    caseStudyHetWastage d1 d2 d3 tF =
      2 * (d1.fwdDelay + d1.icmpDelay) + 3 * (d2.fwdDelay + d2.icmpDelay) +
        5 * (d3.fwdDelay + d3.icmpDelay) + 3 * tF := by
  simp only [caseStudyHetWastage, transWastage1, transWastage2, transWastage3]
  ring

theorem caseStudyHetWastage_eq_hetListWastage (d1 d2 d3 : TransHopDelays) (tF : ℝ) :
    hetListWastage tF [(2, d1), (3, d2), (5, d3)] = caseStudyHetWastage d1 d2 d3 tF := by
  simp only [hetListWastage_cons, hetListWastage_nil, caseStudyHetWastage_eq]
  ring

/-- When per-hop delays decrease strictly with packet size (`T_{D1} > T_{D2} > T_{D3} > T_{D4}`
and `T'_{D1} ≥ T'_{D2} ≥ T'_{D3} ≥ T'_{D4}`), the heterogeneous time wastage strictly exceeds
the homogeneous approximation `10(T_{D4} + T'_{D4}) + 3 T_F`. -/
theorem caseStudy_het_gt_hom {d1 d2 d3 d4 : TransHopDelays} (tF : ℝ)
    (hfwd12 : d2.fwdDelay < d1.fwdDelay)
    (hfwd23 : d3.fwdDelay < d2.fwdDelay)
    (hfwd34 : d4.fwdDelay < d3.fwdDelay)
    (hicmp12 : d2.icmpDelay ≤ d1.icmpDelay)
    (hicmp23 : d3.icmpDelay ≤ d2.icmpDelay)
    (hicmp34 : d4.icmpDelay ≤ d3.icmpDelay) :
    10 * (d4.fwdDelay + d4.icmpDelay) + 3 * tF < caseStudyHetWastage d1 d2 d3 tF := by
  rw [caseStudyHetWastage_eq]
  linarith

/-- Non-strict comparison between homogeneous and heterogeneous case-study time wastage. -/
theorem caseStudy_hom_le_het {d1 d2 d3 d4 : TransHopDelays} (tF : ℝ)
    (hfwd12 : d2.fwdDelay ≤ d1.fwdDelay)
    (hfwd23 : d3.fwdDelay ≤ d2.fwdDelay)
    (hfwd34 : d4.fwdDelay ≤ d3.fwdDelay)
    (hicmp12 : d2.icmpDelay ≤ d1.icmpDelay)
    (hicmp23 : d3.icmpDelay ≤ d2.icmpDelay)
    (hicmp34 : d4.icmpDelay ≤ d3.icmpDelay) :
    10 * (d4.fwdDelay + d4.icmpDelay) + 3 * tF ≤ caseStudyHetWastage d1 d2 d3 tF := by
  rw [caseStudyHetWastage_eq]
  linarith

/-! ### 3. Homogeneous Case Study and Total Delay Decomposition -/

/-- On a 5-intermediate-node (`6`-link) path, a successful transmission incurs expected
end-to-end delay `6(^P T_D)`. -/
theorem caseStudy_success_delay (d : HopDelays) :
    expectedDeliveryTime 5 d = 6 * d.fwdDelay := by
  rw [expectedDeliveryTime_eq]
  norm_num

/-- Under homogeneous hop delays `d`, the total time wastage on `caseStudyNetwork` equals
`10(^P T_D + ^P T'_D) + 3 T_F`. -/
theorem caseStudy_hom_wastage (d : HopDelays) :
    networkWastage caseStudyNetwork d = 10 * (d.fwdDelay + d.icmpDelay) + 3 * d.fragDelay := by
  rw [networkWastage_eq, pmtudExecute_caseStudyNetwork]
  simp only [listDropWastage_cons, listDropWastage_nil, singleDropWastage_eq]
  ring

/-- Total observed transmission time on `caseStudyNetwork` under homogeneous delays `d` equals
`6(^P T_D) + 10(^P T_D + ^P T'_D) + 3 T_F`. -/
theorem caseStudy_total_time (d : HopDelays) :
    totalTransmissionTime caseStudyNetwork d =
      6 * d.fwdDelay + 10 * (d.fwdDelay + d.icmpDelay) + 3 * d.fragDelay := by
  rw [totalTransmissionTime_eq, caseStudy_success_delay, caseStudy_hom_wastage]
  ring

/-- General decomposition of total transmission time into expected delivery delay and PMTUD time
wastage: `^P T = (n + 1) ^P T_D + ^P T_W`. -/
theorem total_time_decomposition {n : ℕ} (path : PmtudPath n) (d : HopDelays) :
    totalTransmissionTime path d =
      ((n + 1 : ℕ) : ℝ) * d.fwdDelay + networkWastage path d := by
  rw [totalTransmissionTime_eq, expectedDeliveryTime_eq]

/-- When no intermediate node truncates the packet (`pmtudExecute path = []`), total transmission
time reduces to the expected delivery time `(n + 1) ^P T_D`. -/
theorem total_time_no_drop {n : ℕ} (path : PmtudPath n) (hnone : pmtudExecute path = [])
    (d : HopDelays) :
    totalTransmissionTime path d = ((n + 1 : ℕ) : ℝ) * d.fwdDelay := by
  rw [totalTransmissionTime_eq, expectedDeliveryTime_eq, networkWastage_eq, hnone,
    listDropWastage_nil, add_zero]

end Papers.arxiv_2011_06935
