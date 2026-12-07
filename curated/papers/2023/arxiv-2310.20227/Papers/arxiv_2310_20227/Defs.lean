module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Lei, Aimin Tang, Xudong Wang,
   "Achieving Scalable Capacity in Wireless Mesh Networks", arXiv:2310.20227 (v1),
   https://arxiv.org/abs/2310.20227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.TriangularSubgrids
public import PaperLib.Combinatorics.Grid.HexagonCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Scalable Multi-Tier Wireless Mesh Networks

This module defines the mathematical objects of Lei, Tang, and Wang,
*Achieving Scalable Capacity in Wireless Mesh Networks* (`arXiv:2310.20227v1`):
1. The hexagonal cell mesh network model on the planar triangular dual lattice
   `SimpleGraph.triangularLatticeGraph`, outer rings `Combinatorics.Grid.triangularSphere`,
   Euclidean cell centers `SimpleGraph.triangularLatticeEmbed`, and regular vs. $\epsilon$-perturbed
   node placements (Section II.A, Fig. 1).
2. The physical-layer power-law attenuation, communication range threshold, and Shannon link rate
   (Section II.B, Eqs. (1)–(4), (6)).
3. The multi-tier hierarchical architecture with polynomial scaling of node counts, bandwidths,
   antenna counts, cell radii, and transmit powers (Section III.B, Table I, Eqs. (13)–(19)).
4. The $D$-hop maximum routing flow-traversal probabilities, tier relay loads, beamforming range
   gain, and per-node end-to-end throughput under spatial multiplexing and beamforming
   (Sections III.B.3, IV.A–C).
5. Throughput scalability predicates for spatial multiplexing and beamforming (Section V,
   Eqs. (35)–(37)).

## Main declarations

* `hexCellNetwork`, `hexOuterRing`, `hexNodeCount`, `hexNetworkRadius`, `hexCellCenter`,
  `IsRegularPlacement`, `IsPerturbedPlacement`, `ringMaxDist`, `ringMinDist`.
* `receivedPower`, `maxCommDistance`, `minRequiredPower`, `shannonLinkRate`,
  `singleTierThroughput`.
* `tierNodeCount`, `tierBandwidth`, `tierAntennaCount`, `tierCellArea`, `tierCellRadius`,
  `tierCountReal`, `totalBandwidth`, `maxAntennaCount`, `tierNeighborDist`, `tierMinPower`.
* `tierHopDistanceProb`, `tierLocalFinishProb`, `tierTraversalProb`, `tierCellRatio`,
  `tierHopThreshold`, `expectedTierRelayLoadSM`, `beamformingRangeGain`, `tierEndToEndRate`,
  `multiTierThroughput`.
* `IsScalableSM`, `IsScalableBF`.

## Source correspondence

* `main.tex` (`arXiv:2310.20227v1`):
  * Section II.A (`Network Model`, Fig. 1): `hexCellNetwork`, `hexOuterRing`,
    `hexNodeCount`, `hexNetworkRadius`, `hexCellCenter`, `IsRegularPlacement`,
    `IsPerturbedPlacement`, `ringMaxDist`, `ringMinDist`.
  * Section II.B (`Transmission Model`, Eqs. (1)–(4), (6)): `receivedPower`, `maxCommDistance`,
    `minRequiredPower`, `shannonLinkRate`, `singleTierThroughput`.
  * Section III.B (`Architecture Design`, Table I, Eqs. (13)–(15)): `tierNodeCount`,
    `tierBandwidth`, `tierAntennaCount`, `tierCellArea`, `tierCellRadius`, `tierCountReal`,
    `totalBandwidth`, `maxAntennaCount`, `tierNeighborDist`, `tierMinPower`.
  * Section IV (`Achievable Per-Node Throughput`, Eqs. (18)–(19), (23)): `tierHopDistanceProb`,
    `tierLocalFinishProb`, `tierTraversalProb`, `tierCellRatio`, `tierHopThreshold`,
    `expectedTierRelayLoadSM`, `beamformingRangeGain`, `tierEndToEndRate`, `multiTierThroughput`.
  * Section V (`Scalability Conditions`, Eqs. (36)–(37)): `IsScalableSM`, `IsScalableBF`.
-/

public section

namespace Papers.arxiv_2310_20227

open Combinatorics.Grid SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Hexagonal Mesh Network Model (Section II.A, Fig. 1) -/

/-- The finite hexagonal mesh network of `L_r` outer rings around the central cell `(0, 0)`,
realized as the closed ball `triangularBall 0 L_r` in the dual triangular lattice. -/
def hexCellNetwork (L_r : ℕ) : Finset (ℤ × ℤ) :=
  triangularBall 0 L_r

/-- Definitional unfolding of `hexCellNetwork`. -/
lemma hexCellNetwork_def (L_r : ℕ) : hexCellNetwork L_r = triangularBall 0 L_r := by
  unfold hexCellNetwork; rfl

/-- The `l`-th outer ring of cells around cell `c`, realized as `triangularSphere c l`. -/
def hexOuterRing (c : ℤ × ℤ) (l : ℕ) : Finset (ℤ × ℤ) :=
  triangularSphere c l

/-- Definitional unfolding of `hexOuterRing`. -/
lemma hexOuterRing_def (c : ℤ × ℤ) (l : ℕ) : hexOuterRing c l = triangularSphere c l := by
  unfold hexOuterRing; rfl

/-- Total number of hexagonal cells (and nodes) in a mesh network with `L_r` outer rings around
the central cell: `n = 3 * L_r * (L_r + 1) + 1`. -/
def hexNodeCount (L_r : ℕ) : ℕ :=
  3 * L_r * (L_r + 1) + 1

/-- Definitional unfolding of `hexNodeCount`. -/
lemma hexNodeCount_def (L_r : ℕ) : hexNodeCount L_r = 3 * L_r * (L_r + 1) + 1 := by
  unfold hexNodeCount; rfl

/-- Radius `√3 * L_r * a` of a hexagonal mesh network with cell side length `a` and `L_r` outer
rings. -/
noncomputable def hexNetworkRadius (a : ℝ) (L_r : ℕ) : ℝ :=
  Real.sqrt 3 * (L_r : ℝ) * a

/-- Definitional unfolding of `hexNetworkRadius`. -/
lemma hexNetworkRadius_def (a : ℝ) (L_r : ℕ) :
    hexNetworkRadius a L_r = Real.sqrt 3 * (L_r : ℝ) * a := by
  unfold hexNetworkRadius; rfl

/-- Euclidean position in `ℂ` of the center of hexagonal cell `c : ℤ × ℤ` when cells have side
length `a`, scaling the unit-distance embedding `SimpleGraph.triangularLatticeEmbed` by `√3 * a`. -/
noncomputable def hexCellCenter (a : ℝ) (c : ℤ × ℤ) : ℂ :=
  ((Real.sqrt 3 * a : ℝ) : ℂ) * triangularLatticeEmbed c

/-- Definitional unfolding of `hexCellCenter`. -/
lemma hexCellCenter_def (a : ℝ) (c : ℤ × ℤ) :
    hexCellCenter a c = ((Real.sqrt 3 * a : ℝ) : ℂ) * triangularLatticeEmbed c := by
  unfold hexCellCenter; rfl

/-- A node placement `pos : ℤ × ℤ → ℂ` is **regular** if every node sits at its hexagonal cell
center `hexCellCenter a c`. -/
def IsRegularPlacement (a : ℝ) (pos : ℤ × ℤ → ℂ) : Prop :=
  ∀ c : ℤ × ℤ, pos c = hexCellCenter a c

/-- Definitional unfolding of `IsRegularPlacement`. -/
lemma isRegularPlacement_def (a : ℝ) (pos : ℤ × ℤ → ℂ) :
    IsRegularPlacement a pos ↔ ∀ c : ℤ × ℤ, pos c = hexCellCenter a c := Iff.rfl

/-- A node placement `pos : ℤ × ℤ → ℂ` is **`ε`-perturbed** if every node lies within Euclidean
distance `ε * a` of its hexagonal cell center `hexCellCenter a c` (Fig. 1). -/
def IsPerturbedPlacement (a ε : ℝ) (pos : ℤ × ℤ → ℂ) : Prop :=
  ∀ c : ℤ × ℤ, ‖pos c - hexCellCenter a c‖ ≤ ε * a

/-- Definitional unfolding of `IsPerturbedPlacement`. -/
lemma isPerturbedPlacement_def (a ε : ℝ) (pos : ℤ × ℤ → ℂ) :
    IsPerturbedPlacement a ε pos ↔ ∀ c : ℤ × ℤ, ‖pos c - hexCellCenter a c‖ ≤ ε * a := Iff.rfl

/-- Upper bound `(√3 * l + 2 * ε) * a` on the Euclidean distance between two nodes in cells at
hop distance `l` under an `ε`-perturbed placement. -/
noncomputable def ringMaxDist (a ε : ℝ) (l : ℕ) : ℝ :=
  (Real.sqrt 3 * (l : ℝ) + 2 * ε) * a

/-- Definitional unfolding of `ringMaxDist`. -/
lemma ringMaxDist_def (a ε : ℝ) (l : ℕ) :
    ringMaxDist a ε l = (Real.sqrt 3 * (l : ℝ) + 2 * ε) * a := by
  unfold ringMaxDist; rfl

/-- Lower bound `((3 / 2) * l - 2 * ε) * a` on the Euclidean distance between two nodes in cells
at hop distance `l` under an `ε`-perturbed placement. -/
noncomputable def ringMinDist (a ε : ℝ) (l : ℕ) : ℝ :=
  ((3 / 2 : ℝ) * (l : ℝ) - 2 * ε) * a

/-- Definitional unfolding of `ringMinDist`. -/
lemma ringMinDist_def (a ε : ℝ) (l : ℕ) :
    ringMinDist a ε l = ((3 / 2 : ℝ) * (l : ℝ) - 2 * ε) * a := by
  unfold ringMinDist; rfl

/-! ### 2. Physical-Layer Transmission Model (Section II.B, Eqs. (1)–(5)) -/

/-- Received signal power `P_{ij} = C * P * d_{ij}^(-α)` at distance `d` with transmit power `P`,
antenna gain constant `C`, and path-loss exponent `α` (Eq. (1)). -/
noncomputable def receivedPower (C P α d : ℝ) : ℝ :=
  C * P * d ^ (-α)

/-- Definitional unfolding of `receivedPower`. -/
lemma receivedPower_def (C P α d : ℝ) : receivedPower C P α d = C * P * d ^ (-α) := by
  unfold receivedPower; rfl

/-- Maximum feasible communication distance `(C * P / P₀)^(1 / α)` for received power threshold
`P₀` (Eq. (2)). -/
noncomputable def maxCommDistance (C P P₀ α : ℝ) : ℝ :=
  (C * P / P₀) ^ (1 / α)

/-- Definitional unfolding of `maxCommDistance`. -/
lemma maxCommDistance_def (C P P₀ α : ℝ) :
    maxCommDistance C P P₀ α = (C * P / P₀) ^ (1 / α) := by
  unfold maxCommDistance; rfl

/-- Minimum required transmit power `P₀ * dMax^α / C` to reach distance `dMax` (Eq. (3)). -/
noncomputable def minRequiredPower (P₀ dMax α C : ℝ) : ℝ :=
  P₀ * dMax ^ α / C

/-- Definitional unfolding of `minRequiredPower`. -/
lemma minRequiredPower_def (P₀ dMax α C : ℝ) :
    minRequiredPower P₀ dMax α C = P₀ * dMax ^ α / C := by
  unfold minRequiredPower; rfl

/-- Shannon link transmission rate `W * log₂(1 + γ)` for bandwidth `W` and SINR `γ` (Eq. (4)). -/
noncomputable def shannonLinkRate (W γ : ℝ) : ℝ :=
  W * Real.logb 2 (1 + γ)

/-- Definitional unfolding of `shannonLinkRate`. -/
lemma shannonLinkRate_def (W γ : ℝ) : shannonLinkRate W γ = W * Real.logb 2 (1 + γ) := by
  unfold shannonLinkRate; rfl

/-- Achievable single-tier per-node throughput `R^(L) / ((1 + Δc) * Z^(U))` under TDMA with `Δc`
interfering cells and relay-flow upper bound `Z^(U)` (Eq. (6)). -/
noncomputable def singleTierThroughput (R_L : ℝ) (Δc : ℕ) (Z_U : ℝ) : ℝ :=
  R_L / ((1 + (Δc : ℝ)) * Z_U)

/-- Definitional unfolding of `singleTierThroughput`. -/
lemma singleTierThroughput_def (R_L : ℝ) (Δc : ℕ) (Z_U : ℝ) :
    singleTierThroughput R_L Δc Z_U = R_L / ((1 + (Δc : ℝ)) * Z_U) := by
  unfold singleTierThroughput; rfl

/-! ### 3. Multi-Tier Hierarchical Architecture Parameters (Section III.B, Table I) -/

/-- Number of nodes `n_l = n / l^k` at tier `l` (Table I). -/
noncomputable def tierNodeCount (n k : ℝ) (l : ℕ) : ℝ :=
  n / (l : ℝ) ^ k

/-- Definitional unfolding of `tierNodeCount`. -/
lemma tierNodeCount_def (n k : ℝ) (l : ℕ) : tierNodeCount n k l = n / (l : ℝ) ^ k := by
  unfold tierNodeCount; rfl

/-- Allocated frequency bandwidth `W_l = W₁ * l^ψ` at tier `l` (Table I). -/
noncomputable def tierBandwidth (W₁ ψ : ℝ) (l : ℕ) : ℝ :=
  W₁ * (l : ℝ) ^ ψ

/-- Definitional unfolding of `tierBandwidth`. -/
lemma tierBandwidth_def (W₁ ψ : ℝ) (l : ℕ) : tierBandwidth W₁ ψ l = W₁ * (l : ℝ) ^ ψ := by
  unfold tierBandwidth; rfl

/-- Number of antennas `M_l = M₁ * l^υ` equipped on each tier-`l` node (Table I). -/
noncomputable def tierAntennaCount (M₁ υ : ℝ) (l : ℕ) : ℝ :=
  M₁ * (l : ℝ) ^ υ

/-- Definitional unfolding of `tierAntennaCount`. -/
lemma tierAntennaCount_def (M₁ υ : ℝ) (l : ℕ) :
    tierAntennaCount M₁ υ l = M₁ * (l : ℝ) ^ υ := by
  unfold tierAntennaCount; rfl

/-- Normalized cell area `A_l = l^k` at tier `l`. -/
noncomputable def tierCellArea (k : ℝ) (l : ℕ) : ℝ :=
  (l : ℝ) ^ k

/-- Definitional unfolding of `tierCellArea`. -/
lemma tierCellArea_def (k : ℝ) (l : ℕ) : tierCellArea k l = (l : ℝ) ^ k := by
  unfold tierCellArea; rfl

/-- Cell radius `a_l = a₁ * l^(k / 2)` at tier `l` (Eq. (13)). -/
noncomputable def tierCellRadius (a₁ k : ℝ) (l : ℕ) : ℝ :=
  a₁ * (l : ℝ) ^ (k / 2)

/-- Definitional unfolding of `tierCellRadius`. -/
lemma tierCellRadius_def (a₁ k : ℝ) (l : ℕ) :
    tierCellRadius a₁ k l = a₁ * (l : ℝ) ^ (k / 2) := by
  unfold tierCellRadius; rfl

/-- Continuous tier-count scaling `n^(1 / k)` solving `n / L^k = 1` (Eq. (14)). -/
noncomputable def tierCountReal (n k : ℝ) : ℝ :=
  n ^ (1 / k)

/-- Definitional unfolding of `tierCountReal`. -/
lemma tierCountReal_def (n k : ℝ) : tierCountReal n k = n ^ (1 / k) := by
  unfold tierCountReal; rfl

/-- Total required system bandwidth `∑_{l=1}^L W_l` across `L` tiers. -/
noncomputable def totalBandwidth (W₁ ψ : ℝ) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, tierBandwidth W₁ ψ l

/-- Definitional unfolding of `totalBandwidth`. -/
lemma totalBandwidth_def (W₁ ψ : ℝ) (L : ℕ) :
    totalBandwidth W₁ ψ L = ∑ l ∈ Finset.Icc 1 L, tierBandwidth W₁ ψ l := by
  unfold totalBandwidth; rfl

/-- Maximum per-node antenna count `M_L` attained at the highest tier `L`. -/
noncomputable def maxAntennaCount (M₁ υ : ℝ) (L : ℕ) : ℝ :=
  tierAntennaCount M₁ υ L

/-- Definitional unfolding of `maxAntennaCount`. -/
lemma maxAntennaCount_def (M₁ υ : ℝ) (L : ℕ) :
    maxAntennaCount M₁ υ L = tierAntennaCount M₁ υ L := by
  unfold maxAntennaCount; rfl

/-- Neighboring cell center distance `d_l = d₁ * l^(k / 2)` at tier `l`. -/
noncomputable def tierNeighborDist (d₁ k : ℝ) (l : ℕ) : ℝ :=
  d₁ * (l : ℝ) ^ (k / 2)

/-- Definitional unfolding of `tierNeighborDist`. -/
lemma tierNeighborDist_def (d₁ k : ℝ) (l : ℕ) :
    tierNeighborDist d₁ k l = d₁ * (l : ℝ) ^ (k / 2) := by
  unfold tierNeighborDist; rfl

/-- Minimum required per-antenna transmit power `P₀ * d_l^(α_l) / C_l` at tier `l` (Eq. (15)). -/
noncomputable def tierMinPower (P₀ d₁ α_l C_l k : ℝ) (l : ℕ) : ℝ :=
  P₀ * (tierNeighborDist d₁ k l) ^ α_l / C_l

/-- Definitional unfolding of `tierMinPower`. -/
lemma tierMinPower_def (P₀ d₁ α_l C_l k : ℝ) (l : ℕ) :
    tierMinPower P₀ d₁ α_l C_l k l = P₀ * (tierNeighborDist d₁ k l) ^ α_l / C_l := by
  unfold tierMinPower; rfl

/-! ### 4. $D$-Hop Maximum Routing & Multi-Tier Throughput (Section IV) -/

/-- Empirical probability `P_h(h_l = x) = (1 / n_l) ∑_{i=1}^{n_l} b_i(n_l, x) / (n_l - 1)` that a
randomly chosen S-D pair at tier `l` is separated by `x` hops. -/
noncomputable def tierHopDistanceProb (n_l : ℕ) (b : Fin n_l → ℕ → ℕ) (x : ℕ) : ℝ :=
  (1 / (n_l : ℝ)) * ∑ i : Fin n_l, (b i x : ℝ) / ((n_l : ℝ) - 1)

/-- Definitional unfolding of `tierHopDistanceProb`. -/
lemma tierHopDistanceProb_def (n_l : ℕ) (b : Fin n_l → ℕ → ℕ) (x : ℕ) :
    tierHopDistanceProb n_l b x =
      (1 / (n_l : ℝ)) * ∑ i : Fin n_l, (b i x : ℝ) / ((n_l : ℝ) - 1) := by
  unfold tierHopDistanceProb; rfl

/-- Probability `ξ_l(n_l, D_l) = ∑_{x=1}^{D_l} P_h(h_l = x)` that a flow reaching tier `l` is
completed locally within `D_l` hops. -/
noncomputable def tierLocalFinishProb (n_l : ℕ) (b : Fin n_l → ℕ → ℕ) (D_l : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 D_l, tierHopDistanceProb n_l b x

/-- Definitional unfolding of `tierLocalFinishProb`. -/
lemma tierLocalFinishProb_def (n_l : ℕ) (b : Fin n_l → ℕ → ℕ) (D_l : ℕ) :
    tierLocalFinishProb n_l b D_l = ∑ x ∈ Finset.Icc 1 D_l, tierHopDistanceProb n_l b x := by
  unfold tierLocalFinishProb; rfl

/-- Probability `Q_l` that a randomly chosen S-D flow traverses tier `l` under the $D$-hop maximum
routing policy, defined by `Q_1 = 1` and `Q_{l+1} = (1 - ξ_l) * Q_l` for `l ≥ 1`. -/
def tierTraversalProb (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | l + 1 => (1 - ξ l) * tierTraversalProb ξ l

/-- `tierTraversalProb ξ 1 = 1`. -/
@[simp]
lemma tierTraversalProb_one (ξ : ℕ → ℝ) : tierTraversalProb ξ 1 = 1 := by
  unfold tierTraversalProb; rfl

/-- Recurrence `tierTraversalProb ξ (l + 1) = (1 - ξ l) * tierTraversalProb ξ l` for `1 ≤ l`. -/
lemma tierTraversalProb_succ {l : ℕ} (hl : 1 ≤ l) (ξ : ℕ → ℝ) :
    tierTraversalProb ξ (l + 1) = (1 - ξ l) * tierTraversalProb ξ l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl)
  rfl

/-- Cell area ratio `Δk_l = A_{l+1} / A_l = (1 + 1 / l)^k` between adjacent tiers. -/
noncomputable def tierCellRatio (k : ℝ) (l : ℕ) : ℝ :=
  (1 + 1 / (l : ℝ)) ^ k

/-- Definitional unfolding of `tierCellRatio`. -/
lemma tierCellRatio_def (k : ℝ) (l : ℕ) :
    tierCellRatio k l = (1 + 1 / (l : ℝ)) ^ k := by
  unfold tierCellRatio; rfl

/-- Optimal $D$-hop threshold `D_l = √(Δk_l) = (1 + 1 / l)^(k / 2)` at tier `l` (Eq. (23)). -/
noncomputable def tierHopThreshold (k : ℝ) (l : ℕ) : ℝ :=
  (1 + 1 / (l : ℝ)) ^ (k / 2)

/-- Definitional unfolding of `tierHopThreshold`. -/
lemma tierHopThreshold_def (k : ℝ) (l : ℕ) :
    tierHopThreshold k l = (1 + 1 / (l : ℝ)) ^ (k / 2) := by
  unfold tierHopThreshold; rfl

/-- Expected number of data flows `E[Z_{l,i}^{(SM)}]` relayed by a tier-`l` node under spatial
multiplexing (Section IV.C.1). -/
noncomputable def expectedTierRelayLoadSM (k ζ_u ζ_s Q_l Q_next D_l : ℝ) (l : ℕ) : ℝ :=
  (l : ℝ) ^ k * (Q_next * ζ_u * Real.sqrt (tierCellRatio k l) + (Q_l - Q_next) * ζ_s * D_l)

/-- Definitional unfolding of `expectedTierRelayLoadSM`. -/
lemma expectedTierRelayLoadSM_def (k ζ_u ζ_s Q_l Q_next D_l : ℝ) (l : ℕ) :
    expectedTierRelayLoadSM k ζ_u ζ_s Q_l Q_next D_l l =
      (l : ℝ) ^ k *
        (Q_next * ζ_u * Real.sqrt (tierCellRatio k l) + (Q_l - Q_next) * ζ_s * D_l) := by
  unfold expectedTierRelayLoadSM; rfl

/-- Transmission range multiplier `M^(2 / α)` from MIMO beamforming power gain `M^2`. -/
noncomputable def beamformingRangeGain (M α : ℝ) : ℝ :=
  M ^ (2 / α)

/-- Definitional unfolding of `beamformingRangeGain`. -/
lemma beamformingRangeGain_def (M α : ℝ) : beamformingRangeGain M α = M ^ (2 / α) := by
  unfold beamformingRangeGain; rfl

/-- Achievable end-to-end rate bound `R_l^{(L)} / ((1 + Δc_l) * Z_l^{(U)})` at tier `l` (Eq. (18)).
-/
noncomputable def tierEndToEndRate (R_L : ℝ) (Δc : ℕ) (Z_U : ℝ) : ℝ :=
  R_L / ((1 + (Δc : ℝ)) * Z_U)

/-- Definitional unfolding of `tierEndToEndRate`. -/
lemma tierEndToEndRate_def (R_L : ℝ) (Δc : ℕ) (Z_U : ℝ) :
    tierEndToEndRate R_L Δc Z_U = R_L / ((1 + (Δc : ℝ)) * Z_U) := by
  unfold tierEndToEndRate; rfl

/-- Achievable per-node throughput `R(n) = min_{1 ≤ l ≤ L} R_l(n)` of an `L`-tier mesh network
(Eq. (19)). -/
noncomputable def multiTierThroughput {L : ℕ} (hL : 1 ≤ L) (R_tier : ℕ → ℝ) : ℝ :=
  (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr hL) R_tier

/-- Definitional unfolding of `multiTierThroughput`. -/
lemma multiTierThroughput_def {L : ℕ} (hL : 1 ≤ L) (R_tier : ℕ → ℝ) :
    multiTierThroughput hL R_tier =
      (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr hL) R_tier := by
  unfold multiTierThroughput; rfl

/-! ### 5. Scalability Conditions (Section V, Eqs. (35)–(37)) -/

/-- Scalability condition `ψ + υ ≥ k` for a multi-tier mesh network under spatial multiplexing
(Eq. (36)). -/
def IsScalableSM (ψ υ k : ℝ) : Prop :=
  k ≤ ψ + υ

/-- Definitional unfolding of `IsScalableSM`. -/
lemma isScalableSM_def (ψ υ k : ℝ) : IsScalableSM ψ υ k ↔ k ≤ ψ + υ := Iff.rfl

/-- Scalability condition `ψ + 2 * υ / α ≥ k` for a multi-tier mesh network under beamforming
(Eq. (37)). -/
def IsScalableBF (ψ υ α k : ℝ) : Prop :=
  k ≤ ψ + 2 * υ / α

/-- Definitional unfolding of `IsScalableBF`. -/
lemma isScalableBF_def (ψ υ α k : ℝ) : IsScalableBF ψ υ α k ↔ k ≤ ψ + 2 * υ / α := Iff.rfl

end Papers.arxiv_2310_20227
