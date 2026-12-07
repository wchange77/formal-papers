# Euclidean Maximum Matchings in the Plane---Local to Global (`arXiv:2405.20424`)

Lean 4 formalization of *Euclidean Maximum Matchings in the Plane---Local to Global* by Ahmad
Biniaz, Anil Maheshwari, and Michiel Smid (`arXiv:2405.20424`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external megatheorem axioms.

## Source & Attribution

- **Title**: *Euclidean Maximum Matchings in the Plane---Local to Global*
- **Author(s)**: Ahmad Biniaz, Anil Maheshwari, Michiel Smid
- **Copyright**: Copyright © 2024 Ahmad Biniaz, Anil Maheshwari, Michiel Smid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20424 (`arXiv:2405.20424`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2405_20424` and are re-exported by
`Papers/arxiv_2405_20424.lean`:

- `Papers/arxiv_2405_20424/Defs.lean`: Core definitions (`Plane`, `matchingWeight`,
  `IsGlobalMaxMatching`, `IsKLocalMaxMatching`, `IsGlobalMinMatching`, `IsKLocalMinMatching`,
  `euclideanMatchingWeight`, `muRatio`, `diametralDisk`, `fingerhutEllipse`, `SegmentsCross`,
  `InGeneralPosition`, `IsPairwiseCrossingMatching`) and semantic API.
- `Papers/arxiv_2405_20424/KLocalGeneral.lean`: Theorem 1 (`(k - 1) / k` bound for arbitrary
  non-negatively weighted complete graphs).
- `Papers/arxiv_2405_20424/UpperBounds.lean`: Section 3 explicit point-set constructions proving
  `μ_2 < 0.93` and `μ_3 < 0.98`.
- `Papers/arxiv_2405_20424/TwoLocal.lean`: Theorem 3 (Helly's theorem in `ℝ²`), Lemmas 1 and 2,
  Theorem 6 (stretched pairwise intersecting disks by factor `2 / √3` and tightness), and
  Theorem 7 (`√(3/7) ≤ μ_2`).
- `Papers/arxiv_2405_20424/BeregSixPoints.lean`: Theorem 2 (Bereg et al. 6-point diametral disk
  intersection theorem) and Theorem 4 (`1 / √2` bound for 3-local matchings).
- `Papers/arxiv_2405_20424/PlanarK33.lean`: Straight-line `K_{3,3}` crossing theorem and the
  6-point planar duplicate-edge inequality.
- `Papers/arxiv_2405_20424/PlanarFractional.lean`: Fractional matching weight inequality on six
  planar points (`fractional_six_matching_le`).
- `Papers/arxiv_2405_20424/HexEquipartition.lean`: Smoothed 6-cone hexagonal equipartition
  (`exists_approx_hex_fractional_matching`).
- `Papers/arxiv_2405_20424/ThreeLocal.lean`: Convex separation, Fingerhut's 6-point ellipse
  theorem, and Theorem 5 (`√3 / 2 ≤ μ_3`).
- `Papers/arxiv_2405_20424/PairwiseCrossing.lean`: Observation 1, Theorem 8 (uniqueness of pairwise
  crossing matchings in general position), Theorem 10 (global maximality via Crofton's integral
  formula), and the joint non-vacuity witness `exists_pairwise_crossing_in_general_position`.
- `Papers/arxiv_2405_20424/Discussion.lean`: Section 7 construction showing unbounded ratio for
  `k`-local minimum matchings (`k ≥ 2`).

## Main Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_20424` | Statement summary |
| :--- | :--- | :--- |
| Theorem 1 (`\label{k-local-thr}`, L123–126) | `k_local_max_approx`, `k_local_max_approx_euclidean`, `muRatio_ge_sub_one_div`, `muRatio_two_ge_half`, `muRatio_three_ge_two_thirds` | Every `k`-local maximum matching (`k ≥ 2`) is a `(k - 1) / k`-approximation (`μ_k ≥ (k - 1) / k`). |
| Section 3 (`\label{upper-bounds}`, L145–164) | `exists_two_local_max_ratio_lt`, `muRatio_two_lt`, `exists_three_local_max_ratio_lt`, `muRatio_three_lt` | Explicit 6- and 8-point Euclidean instances giving `μ_2 < 0.93` and `μ_3 < 0.98`. |
| Theorem 2 (`\label{Bereg-thr}`, L171–174) | `bereg_three_edges_diametralDisks_inter`, `bereg_six_points_diametral_disks` | The three diametral disks of any maximum matching on six planar points intersect. |
| Theorem 3 (`\label{Helly-thr}`, L176–179) | `helly_plane`, `helly_plane_triples`, `helly_plane_compact` | Planar Helly theorem for finite families of convex sets (and compact families). |
| Theorem 4 (`\label{local3-thr}`, L190–193) | `three_local_max_approx_inv_sqrt_two` | Every 3-local Euclidean maximum matching is a `1 / √2`-approximation. |
| Fingerhut's 6-point theorem (L216–226) | `fingerhut_three_edges_ellipses_inter`, `fingerhut_six_points_ellipses` | The three ellipses `dist c a_i + dist c b_i ≤ (2 / √3) dist a_i b_i` of a 6-point max matching intersect. |
| Theorem 5 (`\label{local3-thr-revisited}`, L228–231) | `three_local_max_approx_sqrt_three_div_two`, `muRatio_three_ge` | Every 3-local Euclidean maximum matching is a `√3 / 2`-approximation (`√3 / 2 ≤ μ_3`). |
| Lemma 1 (`\label{endpoint-lemma}`, L244–249) | `endpoint_dist_sum_le` | If `dist p (midpoint a b) ≤ (r / 2) * dist a b` (`r ≥ 0`), then `dist p a + dist p b ≤ √(r² + 1) * dist a b`. |
| Lemma 2 (`\label{diameter-lemma}`, L271–274) | `dist_le_two_div_sqrt_three_of_angle_ge`, `convex_quad_diag_le` | Convex quadrilateral `a, p, b, q` with `|pa| = |pb|` and `∠aqb ≥ 2π / 3` satisfies `|pq| ≤ (2 / √3) |pa|`. |
| Theorem 6 (`\label{stretch-lemma}`, L287–290) | `stretched_disks_three_inter`, `stretched_disks_nonempty_inter`, `stretched_disks_factor_tight` | Stretching pairwise intersecting planar disks by `2 / √3` gives a common intersection, and `2 / √3` is tight. |
| Theorem 7 (`\label{local2Euclidean-thr}`, L311–314) | `two_local_max_approx_euclidean`, `muRatio_two_ge` | Every 2-local Euclidean maximum matching is a `√(3/7)`-approximation (`√(3/7) ≤ μ_2`). |
| Observation 1 (`\label{unique-obs}`, L346–349) | `pairwise_crossing_halfplane_card` | Each open half-plane of any edge of a pairwise crossing matching in general position holds `(|P| - 2) / 2` points. |
| Theorem 8 (`\label{unique-crossing-thr}`, L350–353) | `pairwise_crossing_matching_unique` | A pairwise crossing perfect matching on a point set in general position is unique. |
| Theorem 10 (`\label{pairwise-crossing-thr}`, L399–402) | `pairwise_crossing_is_global_max` | Every pairwise crossing perfect matching is globally maximum. |
| Section 7 discussion (L429) | `exists_k_local_min_ratio_gt` | For every `k ≥ 2` and `B : ℝ`, there exist a `k`-local minimum matching and global minimum matching of ratio `> B`. |

## Upstream Reuse

- **`Mathlib`**: `EuclideanSpace ℝ (Fin 2)`, `Convex`, `Metric.closedBall`, `openSegment`,
  `Collinear`, `EuclideanGeometry.angle`, `MeasureTheory.volume`, and `intervalIntegral`.
- **`TauCeti`**: `TauCeti.PerfectMatching` (`TauCeti.Combinatorics.Matching.PerfectMatching`).
- **`PaperLib`**: `PaperLib.Geometry.Euclidean.FermatTorricelli.Complex` (Fermat–Torricelli point
  used in the proof of Theorem 6).

## Implementation Notes

- **Unconditional proofs of cited theorems**: Both Theorem 2 (Bereg et al., 2019) and Fingerhut's
  6-point ellipse theorem (Barabanshchikova–Polyanskii, 2024) are proved unconditionally from
  first principles under standard Lean axioms (`BeregSixPoints.lean`, `PlanarK33.lean`,
  `PlanarFractional.lean`, `HexEquipartition.lean`, `ThreeLocal.lean`).
- **Theorem 10 via Crofton's integral formula**: In `main.tex:373-411`, Theorem 10 is derived using the cited planar edge-disjoint paths theorem
  of Okamura and Seymour (stated as Theorem 9, `main.tex:379-382`).
  In `PairwiseCrossing.lean`, we prove Theorem 10 directly and unconditionally (without requiring
  general position or Okamura–Seymour) via the Crofton integral identity
  `‖v‖ = (1 / 2) ∫_0^π |v_0 cos θ + v_1 sin θ| dθ` and 1D alternating-projection maximality.
- **Section 3 upper bounds**: Because the figure image files referenced in `main.tex:157-158` are
  absent from the staged arXiv source archive, `UpperBounds.lean` constructs explicit
  rational-coordinate 6- and 8-point sets and verifies the claimed bounds `μ_2 < 0.93` and
  `μ_3 < 0.98` (noting `main.tex:150` prints `μ_2 < 13.235/13.515 < 0.98` in the 3-local paragraph,
  whereas the abstract and Section 1.1 state `μ_3 < 0.98`, formalized as `muRatio_three_lt`).
