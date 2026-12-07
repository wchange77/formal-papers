module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Kumar, Mohammad Hossein
   Moghaddam, Andreas Wolfgang, Tommy Svensson, "Path Assignment in Mesh Networks at the Edge of
   Wireless Networks", arXiv:2411.10228 (v1), https://arxiv.org/abs/2411.10228v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10228.Defs

/-!
# Wireless Mesh Network Topology, Propagation Links, and SNIR Path Cost

This module proves the structural properties of mesh topologies, adjacency-matrix neighborhoods,
bounded-hop core-reaching paths, directional millimeter-wave propagation and co-channel
interference on `EuclideanSpace ℝ (Fin 2)`, link SNIR (Equation (1)), bottleneck path cost
(Equation (2)), optimal user path selection (Equation (3)), and the concrete Figure 1 mesh network
from Sections II, II-A, and II-B of Kumar, Moghaddam, Wolfgang, and Svensson,
*Path Assignment in Mesh Networks at the Edge of Wireless Networks* (`arXiv:2411.10228v1`).

## Main declarations

- `Papers.arxiv_2411_10228.MeshTopology.nodeNeighbors_eq_neighborFinset`
- `Papers.arxiv_2411_10228.card_walkLinks_of_isPath`
- `Papers.arxiv_2411_10228.fig1Mesh` / `Papers.arxiv_2411_10228.fig1Mesh_usersConnectedToTwoBS`
- `Papers.arxiv_2411_10228.RadioChannel.interferencePower_self_eq_receivedPower`
- `Papers.arxiv_2411_10228.RadioChannel.receivedPower_sub_interferencePower`
- `Papers.arxiv_2411_10228.RadioChannel.receivedPower_anti_distance`
- `Papers.arxiv_2411_10228.fig1RadioChannel`
- `Papers.arxiv_2411_10228.linkCost` / `Papers.arxiv_2411_10228.RadioChannel.linkSNIR`
- `Papers.arxiv_2411_10228.meshLinkCost_ne_symm_of_denom_ne`
- `Papers.arxiv_2411_10228.pathCost` / `Papers.arxiv_2411_10228.pathCost_le_of_isSubPath`
- `Papers.arxiv_2411_10228.optimalUserPathCost` /
  `Papers.arxiv_2411_10228.exists_optimalUserPath`
-/

public section

namespace Papers.arxiv_2411_10228

open Finset Matrix SimpleGraph

/-! ### Section II: Mesh Topology Neighborhoods and Path Link Cardinality -/

namespace MeshTopology

variable {B U : ℕ} (M : MeshTopology B U)

/-- The adjacency-matrix row-support neighborhood $\mathcal{N}_i = \mathrm{supp}\{\mathbf{a}_i\}
\setminus \{i\}$ coincides with the canonical `SimpleGraph.neighborFinset`. -/
@[simp]
theorem nodeNeighbors_eq_neighborFinset [DecidableRel M.graph.Adj] (i : Fin (B + U)) :
    M.nodeNeighbors i = M.graph.neighborFinset i := by
  ext j
  simp only [nodeNeighbors_def, mem_erase, mem_rowSupport_iff, mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨M.graph.ne_of_adj h.symm, h⟩⟩

theorem mem_nodeNeighbors_iff [DecidableRel M.graph.Adj] {i j : Fin (B + U)} :
    j ∈ M.nodeNeighbors i ↔ M.graph.Adj i j := by
  rw [nodeNeighbors_eq_neighborFinset, mem_neighborFinset]

/-- Any walk from a user node $n_{B + u}$ to a base-station node $n_c$ has positive hop count
$1 \le p.\mathrm{length}$ because user and base-station nodes are distinct. -/
theorem one_le_length_walk_user_to_bs {u : Fin U} {c : Fin B}
    (p : M.graph.Walk (userNode u) (bsNode c)) :
    1 ≤ p.length := by
  by_contra hlt
  have hzero : p.length = 0 := by omega
  exact bsNode_ne_userNode c u (SimpleGraph.Walk.eq_of_length_eq_zero hzero).symm

/-- Along a walk $p$, the number of nodes hopped after the starting node (`p.support.tail.length`)
equals the hop count $h = p.\mathrm{length}$. -/
theorem length_support_tail {v w : Fin (B + U)} (p : M.graph.Walk v w) :
    p.support.tail.length = p.length := by
  simp [SimpleGraph.Walk.length_support]

/-- Every valid backhaul path `IsValidCorePath` is in particular a bounded-hop core-reaching path
`IsCoreReachingPath`. -/
theorem IsValidCorePath.isCoreReachingPath {hmax : ℕ} {u : Fin U} {c : Fin B}
    {p : M.graph.Walk (userNode u) (bsNode c)} (hp : M.IsValidCorePath hmax p) :
    M.IsCoreReachingPath hmax p :=
  hp.1

end MeshTopology

/-- Every directed link tuple $(i_1, i_2)$ in a walk's link list has initial node $i_1$ in the
walk's support. -/
theorem fst_mem_support_of_mem_walkLinkList {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : V × V} (he : e ∈ walkLinkList p) :
    e.1 ∈ p.support := by
  rw [walkLinkList_def, List.mem_map] at he
  rcases he with ⟨d, hd, rfl⟩
  exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p hd

/-- Along a simple path (`p.IsPath`), all directed link tuples $(i_1, i_2)$ in `walkLinkList p`
are pairwise distinct. -/
theorem nodup_walkLinkList_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    (walkLinkList p).Nodup := by
  induction p with
  | nil => simp
  | @cons a b c hab p' ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [walkLinkList_cons, List.nodup_cons]
    refine ⟨?_, ih hp.1⟩
    intro hmem
    exact hp.2 (fst_mem_support_of_mem_walkLinkList p' hmem)

/-- As stated in Section II (lines 184–185), for any simple path $\rho$ (`p.IsPath`), the
cardinality of the link set $\rho$ equals $h = p.\mathrm{length}$, the number of nodes hopped. -/
theorem card_walkLinks_of_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    (walkLinks p).card = p.length := by
  rw [walkLinks_def, List.toFinset_card_of_nodup (nodup_walkLinkList_of_isPath hp),
    length_walkLinkList]

theorem isSubPath_refl {V : Type*} (ρ : Finset (V × V)) :
    IsSubPath ρ ρ :=
  Finset.Subset.refl ρ

theorem isSubPath_trans {V : Type*} {σ τ ρ : Finset (V × V)}
    (h₁ : IsSubPath σ τ) (h₂ : IsSubPath τ ρ) :
    IsSubPath σ ρ :=
  Finset.Subset.trans h₁ h₂

/-! ### Concrete 9-Node Mesh Network from Figure 1 and Example 1 -/

/-- The undirected edge list of the concrete 9-node mesh network from Figure 1
(`Figures/SystemModel.pdf`), with 7 base stations
$n_0, \dots, n_6$ and 2 users $n_7$ ($u_0$) and $n_8$ ($u_1$). -/
@[expose] def fig1EdgePairs : Finset (Fin 9 × Fin 9) :=
  {(0, 1), (1, 0), (0, 3), (3, 0), (0, 7), (7, 0), (0, 8), (8, 0),
   (1, 2), (2, 1), (2, 4), (4, 2), (2, 8), (8, 2),
   (3, 4), (4, 3), (3, 5), (5, 3), (3, 6), (6, 3),
   (4, 6), (6, 4), (5, 6), (6, 5), (5, 7), (7, 5)}

/-- The `SimpleGraph (Fin 9)` of established wireless links in Figure 1. -/
@[expose] def fig1Graph : SimpleGraph (Fin 9) where
  Adj u v := (u, v) ∈ fig1EdgePairs
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ fig1EdgePairs))

/-- The concrete mesh network from Figure 1, consisting of $B = 7$
base stations $n_0, \dots, n_6$, $U = 2$ users $u_0 = n_7$ and $u_1 = n_8$, and $C = 2$ core
base stations $\{n_2, n_6\}$. -/
@[expose] def fig1Mesh : MeshTopology 7 2 where
  graph := fig1Graph
  coreBS := {2, 6}

instance instDecidableRelFig1MeshAdj : DecidableRel fig1Mesh.graph.Adj :=
  instDecidableRelFig1GraphAdj

@[simp]
theorem fig1Mesh_numCoreBS : fig1Mesh.numCoreBS = 2 := by
  decide

/-- In Figure 1 and Example 1, the neighbors of user $u_0 = n_7$ are
$\mathcal{N}_7 = \{n_0, n_5\}$. -/
theorem fig1Mesh_nodeNeighbors_u0 :
    fig1Mesh.nodeNeighbors (userNode 0) = {0, 5} := by
  rw [MeshTopology.nodeNeighbors_eq_neighborFinset]
  decide

/-- In Figure 1, the neighbors of user $u_1 = n_8$ are $\mathcal{N}_8 = \{n_0, n_2\}$. -/
theorem fig1Mesh_nodeNeighbors_u1 :
    fig1Mesh.nodeNeighbors (userNode 1) = {0, 2} := by
  rw [MeshTopology.nodeNeighbors_eq_neighborFinset]
  decide

/-- In Figure 1 and Example 1, the neighbors of base station $n_3$ are
$\mathcal{N}_3 = \{n_0, n_4, n_5, n_6\}$. -/
theorem fig1Mesh_nodeNeighbors_bs3 :
    fig1Mesh.nodeNeighbors (bsNode 3) = {0, 4, 5, 6} := by
  rw [MeshTopology.nodeNeighbors_eq_neighborFinset]
  decide

/-- Figure 1 satisfies the Section II access-topology property: each user ($n_7$ and $n_8$) is
connected to exactly two base stations and to no other user. -/
theorem fig1Mesh_usersConnectedToTwoBS : fig1Mesh.UsersConnectedToTwoBS := by
  intro u
  rw [MeshTopology.nodeNeighbors_eq_neighborFinset]
  fin_cases u
  · refine ⟨by decide, fun v hv ↦ ?_⟩
    have hv' : v ∈ ({0, 5} : Finset (Fin 9)) := by
      have heq : fig1Mesh.graph.neighborFinset (userNode 0) = {0, 5} := by decide
      simpa [heq] using hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl <;> (rw [isBSNode_iff]; decide)
  · refine ⟨by decide, fun v hv ↦ ?_⟩
    have hv' : v ∈ ({0, 2} : Finset (Fin 9)) := by
      have heq : fig1Mesh.graph.neighborFinset (userNode 1) = {0, 2} := by decide
      simpa [heq] using hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl <;> (rw [isBSNode_iff]; decide)

/-- The 3-hop path $n_7 \to n_0 \to n_3 \to n_6$ from user $u_0 = n_7$ to core base station $n_6$
traced in Figure 3(c) and Example 1. -/
@[expose] def fig1PathU0Via036 : fig1Mesh.graph.Walk (userNode 0) (bsNode 6) :=
  SimpleGraph.Walk.cons (by decide : fig1Mesh.graph.Adj 7 0)
    (SimpleGraph.Walk.cons (by decide : fig1Mesh.graph.Adj 0 3)
      (SimpleGraph.Walk.cons (by decide : fig1Mesh.graph.Adj 3 6)
        SimpleGraph.Walk.nil))

/-- The 4-hop path $n_7 \to n_0 \to n_3 \to n_4 \to n_2$ from user $u_0 = n_7$ to core base
station $n_2$ traced in Figure 3(e) and Example 1. -/
@[expose] def fig1PathU0Via0342 : fig1Mesh.graph.Walk (userNode 0) (bsNode 2) :=
  SimpleGraph.Walk.cons (by decide : fig1Mesh.graph.Adj 7 0)
    (SimpleGraph.Walk.cons (by decide : fig1Mesh.graph.Adj 0 3)
      (SimpleGraph.Walk.cons (by decide : fig1Mesh.graph.Adj 3 4)
        (SimpleGraph.Walk.cons (by decide : fig1Mesh.graph.Adj 4 2)
          SimpleGraph.Walk.nil)))

/-- Both example paths in Figure 3 / Example 1 are valid backhaul core-reaching paths within
$h_{\mathrm{max}} = 4$. -/
theorem fig1PathU0Via036_isValidCorePath :
    fig1Mesh.IsValidCorePath 4 fig1PathU0Via036 := by
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    decide
  · intro v hv
    have hsup : fig1PathU0Via036.support.tail = [0, 3, 6] := rfl
    rw [hsup] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> (rw [isBSNode_iff]; decide)
  · intro v hv
    have hsup : fig1PathU0Via036.support.dropLast = [7, 0, 3] := rfl
    rw [hsup] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      rw [← fig1Mesh.isCoreNodeBool_eq_true_iff] <;> decide

theorem fig1PathU0Via0342_isValidCorePath :
    fig1Mesh.IsValidCorePath 4 fig1PathU0Via0342 := by
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    decide
  · intro v hv
    have hsup : fig1PathU0Via0342.support.tail = [0, 3, 4, 2] := rfl
    rw [hsup] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (rw [isBSNode_iff]; decide)
  · intro v hv
    have hsup : fig1PathU0Via0342.support.dropLast = [7, 0, 3, 4] := rfl
    rw [hsup] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      rw [← fig1Mesh.isCoreNodeBool_eq_true_iff] <;> decide

theorem fig1PathU0Via036_isCoreReachingPath :
    fig1Mesh.IsCoreReachingPath 4 fig1PathU0Via036 :=
  fig1PathU0Via036_isValidCorePath.isCoreReachingPath

theorem fig1PathU0Via0342_isCoreReachingPath :
    fig1Mesh.IsCoreReachingPath 4 fig1PathU0Via0342 :=
  fig1PathU0Via0342_isValidCorePath.isCoreReachingPath

/-! ### Section II-A: Propagation and Geometric Co-Channel Interference Properties -/

namespace RadioChannel

variable {B U : ℕ} (ch : RadioChannel B U)

theorem distance_symm (i j : Fin (B + U)) : ch.distance i j = ch.distance j i :=
  dist_comm (ch.pos i) (ch.pos j)

theorem distance_nonneg (i j : Fin (B + U)) : 0 ≤ ch.distance i j :=
  dist_nonneg

theorem distance_pos_of_pos_ne {i j : Fin (B + U)} (h : ch.pos i ≠ ch.pos j) :
    0 < ch.distance i j :=
  dist_pos.mpr h

/-- When the interfering transmitter coincides with the intended transmitter ($j_0 = i_0$) at a
distinct position from receiver $i_1$, the receiver incidence angle $\alpha$ vanishes. -/
theorem rxIncidenceAngle_self {i₁ i₀ : Fin (B + U)} (h : ch.pos i₀ ≠ ch.pos i₁) :
    ch.rxIncidenceAngle i₁ i₀ i₀ = 0 :=
  InnerProductGeometry.angle_self (sub_ne_zero.mpr h)

/-- When the interferer's intended receiver coincides with the victim receiver ($j_1 = i_1$) at a
distinct position from transmitter $j_0$, the transmitter incidence angle $\beta$ vanishes. -/
theorem txIncidenceAngle_self {i₁ j₀ : Fin (B + U)} (h : ch.pos i₁ ≠ ch.pos j₀) :
    ch.txIncidenceAngle i₁ j₀ i₁ = 0 :=
  InnerProductGeometry.angle_self (sub_ne_zero.mpr h)

/-- At bore-sight alignment ($i_0 = j_0$ and $j_1 = i_1$ with distinct positions), both incidence
angles $\alpha$ and $\beta$ vanish and the pairwise interference formula specializes to the
received power $P^{\mathrm{rx}}_{i_1 j_0}$. -/
theorem interferencePower_self_eq_receivedPower {i₁ j₀ : Fin (B + U)}
    (h : ch.pos i₁ ≠ ch.pos j₀) :
    ch.interferencePower i₁ j₀ j₀ i₁ = ch.receivedPower i₁ j₀ := by
  simp only [interferencePower_def, receivedPower_def, ch.rxIncidenceAngle_self h.symm,
    ch.txIncidenceAngle_self h]

/-- Difference between bore-sight received power from $j_0$ at $i_1$ and off-axis interference
power equals the directional antenna discrimination
$(G_{i_1}(0) - G_{i_1}(\alpha)) + (G_{j_0}(0) - G_{j_0}(\beta))$. -/
theorem receivedPower_sub_interferencePower (i₁ i₀ j₀ j₁ : Fin (B + U)) :
    ch.receivedPower i₁ j₀ - ch.interferencePower i₁ i₀ j₀ j₁ =
      (ch.antennaGain i₁ 0 - ch.antennaGain i₁ (ch.rxIncidenceAngle i₁ i₀ j₀)) +
        (ch.antennaGain j₀ 0 - ch.antennaGain j₀ (ch.txIncidenceAngle i₁ j₀ j₁)) := by
  simp only [receivedPower_def, interferencePower_def]
  ring

/-- Longer link distance strictly increases free-space path loss when carrier frequency, light
speed, and distances are positive (avoiding any totalized `Real.logb` domain degeneracy). -/
theorem freeSpacePathLoss_lt_of_distance_lt {i₁ j₁ i₂ j₂ : Fin (B + U)}
    (hf : 0 < ch.carrierFreq) (hc : 0 < ch.lightSpeed)
    (hd₁ : 0 < ch.distance i₁ j₁) (hdist : ch.distance i₁ j₁ < ch.distance i₂ j₂) :
    ch.freeSpacePathLoss i₁ j₁ < ch.freeSpacePathLoss i₂ j₂ := by
  rw [freeSpacePathLoss_def, freeSpacePathLoss_def]
  have h4pi : 0 < 4 * Real.pi * ch.carrierFreq := by positivity
  have hpos1 : 0 < 4 * Real.pi * ch.carrierFreq * ch.distance i₁ j₁ / ch.lightSpeed := by
    positivity
  have hlt : 4 * Real.pi * ch.carrierFreq * ch.distance i₁ j₁ / ch.lightSpeed <
      4 * Real.pi * ch.carrierFreq * ch.distance i₂ j₂ / ch.lightSpeed := by
    apply div_lt_div_of_pos_right _ hc
    exact mul_lt_mul_of_pos_left hdist h4pi
  have hlog : Real.logb 10 (4 * Real.pi * ch.carrierFreq * ch.distance i₁ j₁ / ch.lightSpeed) <
      Real.logb 10 (4 * Real.pi * ch.carrierFreq * ch.distance i₂ j₂ / ch.lightSpeed) :=
    Real.logb_lt_logb (by norm_num) hpos1 hlt
  linarith

/-- Under uniform transmit power and bore-sight antenna gain, non-negative rain fade margin and
oxygen attenuation, and positive physical parameters, received power $P^{\mathrm{rx}}_{ij}$
strictly decreases with link distance $d_{ij}$. -/
theorem receivedPower_anti_distance {i₁ j₁ i₂ j₂ : Fin (B + U)}
    (hf : 0 < ch.carrierFreq) (hc : 0 < ch.lightSpeed)
    (hfm : 0 ≤ ch.rainFadeMargin) (hatt : 0 ≤ ch.oxygenAttenuation)
    (htx : ch.txPower j₁ = ch.txPower j₂)
    (hgRx : ch.antennaGain i₁ 0 = ch.antennaGain i₂ 0)
    (hgTx : ch.antennaGain j₁ 0 = ch.antennaGain j₂ 0)
    (hd₁ : 0 < ch.distance i₁ j₁) (hdist : ch.distance i₁ j₁ < ch.distance i₂ j₂) :
    ch.receivedPower i₂ j₂ < ch.receivedPower i₁ j₁ := by
  rw [receivedPower_def, receivedPower_def]
  have hfspl := ch.freeSpacePathLoss_lt_of_distance_lt hf hc hd₁ hdist
  rw [freeSpacePathLoss_def, freeSpacePathLoss_def] at hfspl
  have h1 : ch.distance i₁ j₁ * ch.rainFadeMargin ≤ ch.distance i₂ j₂ * ch.rainFadeMargin :=
    mul_le_mul_of_nonneg_right hdist.le hfm
  have h2 : ch.distance i₁ j₁ * ch.oxygenAttenuation ≤ ch.distance i₂ j₂ * ch.oxygenAttenuation :=
    mul_le_mul_of_nonneg_right hdist.le hatt
  linarith

@[simp]
theorem totalInterferencePower_empty (i₁ i₀ : Fin (B + U)) :
    ch.totalInterferencePower i₁ i₀ ∅ = 0 :=
  Finset.sum_empty

/-- Adding co-channel active links with non-negative interference contributions monotonically
increases the total interference power $P^{\mathrm{tot},\mathrm{in}}_{i_1}$. -/
theorem totalInterferencePower_mono (i₁ i₀ : Fin (B + U))
    {I₁ I₂ : Finset (Fin (B + U) × Fin (B + U))} (hsub : I₁ ⊆ I₂)
    (hnonneg : ∀ p ∈ I₂, p ∉ I₁ → 0 ≤ ch.interferencePower i₁ i₀ p.1 p.2) :
    ch.totalInterferencePower i₁ i₀ I₁ ≤ ch.totalInterferencePower i₁ i₀ I₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg

end RadioChannel

/-- Helper constructor for planar coordinates in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem planarPt_apply_zero (x y : ℝ) : planarPt x y 0 = x := by
  rfl

@[simp]
theorem planarPt_apply_one (x y : ℝ) : planarPt x y 1 = y := by
  rfl

/-- Concrete 60 GHz millimeter-wave FWA radio channel parameters from Section IV (lines 605–615)
placed at genuine distinct 2D Euclidean coordinates in `EuclideanSpace ℝ (Fin 2)` matching the
planar layout of Figure 1 (with inter-node spacings in $[40, 500]$ m), transmit power $30$ dBm,
carrier frequency $60$ GHz, rain fade margin $0.0205$ dB/m, oxygen attenuation $0.016$ dB/m, and
bore-sight array gain $20$ dB. -/
noncomputable def fig1RadioChannel : RadioChannel 7 2 where
  pos
    | 0 => planarPt 80 300
    | 1 => planarPt 200 400
    | 2 => planarPt 380 320
    | 3 => planarPt 160 180
    | 4 => planarPt 310 180
    | 5 => planarPt 120 40
    | 6 => planarPt 440 40
    | 7 => planarPt 20 140
    | 8 => planarPt 230 270
  txPower _ := 30
  antennaGain _ θ := 20 * Real.cos θ
  carrierFreq := 60e9
  lightSpeed := 3e8
  rainFadeMargin := 0.0205
  oxygenAttenuation := 0.016
  noisePower _ := 1

@[simp]
theorem fig1RadioChannel_antennaGain_zero (i : Fin 9) :
    fig1RadioChannel.antennaGain i 0 = 20 := by
  simp [fig1RadioChannel]

/-- All $9$ nodes in `fig1RadioChannel` occupy distinct positions in `EuclideanSpace ℝ (Fin 2)`. -/
theorem fig1RadioChannel_pos_injective : Function.Injective fig1RadioChannel.pos := by
  intro i j hij
  have h0 : fig1RadioChannel.pos i 0 = fig1RadioChannel.pos j 0 := congrArg (fun p ↦ p 0) hij
  have h1 : fig1RadioChannel.pos i 1 = fig1RadioChannel.pos j 1 := congrArg (fun p ↦ p 1) hij
  fin_cases i <;> fin_cases j <;> first | rfl | simp [fig1RadioChannel] at h0 h1

/-! ### Section II-B: Link Cost (SNIR), Path Cost, and Optimal User Path Objective -/

/-- Link cost (SNIR) $C_{ij} = \frac{P^{\mathrm{rx}}_{ij}}{P^{\mathrm{n}}_i +
P^{\mathrm{tot},\mathrm{in}}_i}$ at receiver node $n_i$ when node $n_j$ transmits to $n_i$
(Equation (1), Section II-B, lines 315–324). -/
noncomputable def linkCost (rxPower noisePower totalInterference : ℝ) : ℝ :=
  rxPower / (noisePower + totalInterference)

theorem linkCost_def (rxPower noisePower totalInterference : ℝ) :
    linkCost rxPower noisePower totalInterference =
      rxPower / (noisePower + totalInterference) := by
  rfl

/-- When received power is positive and total noise plus interference is positive, the link SNIR
$C_{ij}$ is strictly positive. -/
theorem linkCost_pos {rxPower noisePower totalInterference : ℝ}
    (hrx : 0 < rxPower) (hdenom : 0 < noisePower + totalInterference) :
    0 < linkCost rxPower noisePower totalInterference :=
  div_pos hrx hdenom

/-- Higher co-channel interference $P^{\mathrm{tot},\mathrm{in}}_i$ reduces the link SNIR $C_{ij}$
when $P^{\mathrm{rx}}_{ij} \ge 0$ and the noise-plus-interference denominator is positive. -/
theorem linkCost_anti_interference {rxPower noisePower int₁ int₂ : ℝ}
    (hrx : 0 ≤ rxPower) (hd₁ : 0 < noisePower + int₁) (hint : int₁ ≤ int₂) :
    linkCost rxPower noisePower int₂ ≤ linkCost rxPower noisePower int₁ :=
  div_le_div_of_nonneg_left hrx hd₁ (by linarith)

/-- Directional link SNIR $C_{ij}$ evaluated directly on a `RadioChannel` given receiver $n_i$,
transmitter $n_j$, and active co-channel interfering pairs $\mathcal{I}$ (Equation (1), Section
II-B). -/
noncomputable def RadioChannel.linkSNIR {B U : ℕ} (ch : RadioChannel B U)
    (i j : Fin (B + U)) (activePairs : Finset (Fin (B + U) × Fin (B + U))) : ℝ :=
  linkCost (ch.receivedPower i j) (ch.noisePower i) (ch.totalInterferencePower i j activePairs)

theorem RadioChannel.linkSNIR_def {B U : ℕ} (ch : RadioChannel B U)
    (i j : Fin (B + U)) (activePairs : Finset (Fin (B + U) × Fin (B + U))) :
    ch.linkSNIR i j activePairs =
      ch.receivedPower i j / (ch.noisePower i + ch.totalInterferencePower i j activePairs) := by
  rfl

/-- Directional link SNIR matrix $C_{ij}$ on a mesh network given per-link received powers
$P^{\mathrm{rx}}_{ij}$, receiver noise powers $P^{\mathrm{n}}_i$, and total interference powers
$P^{\mathrm{tot},\mathrm{in}}_i$. -/
noncomputable def meshLinkCost {V : Type*}
    (rxPower : V → V → ℝ) (noisePower totalInterference : V → ℝ) (i j : V) : ℝ :=
  linkCost (rxPower i j) (noisePower i) (totalInterference i)

theorem meshLinkCost_def {V : Type*}
    (rxPower : V → V → ℝ) (noisePower totalInterference : V → ℝ) (i j : V) :
    meshLinkCost rxPower noisePower totalInterference i j =
      rxPower i j / (noisePower i + totalInterference i) := by
  rfl

/-- Formalization of the paper's remark following Equation (1) (Section II-B, line 323):
in general $C_{ij} \neq C_{ji}$ because receiver noise and interference powers at nodes $n_i$ and
$n_j$ differ even when $P^{\mathrm{rx}}_{ij} = P^{\mathrm{rx}}_{ji} \neq 0$. -/
theorem meshLinkCost_ne_symm_of_denom_ne {V : Type*}
    {rxPower : V → V → ℝ} {noisePower totalInterference : V → ℝ} {i j : V}
    (hsym : rxPower i j = rxPower j i) (hrx : rxPower i j ≠ 0)
    (hdi : noisePower i + totalInterference i ≠ 0)
    (hdj : noisePower j + totalInterference j ≠ 0)
    (hne : noisePower i + totalInterference i ≠ noisePower j + totalInterference j) :
    meshLinkCost rxPower noisePower totalInterference i j ≠
      meshLinkCost rxPower noisePower totalInterference j i := by
  simp only [meshLinkCost_def, ← hsym]
  intro hEq
  have h1 : rxPower i j * (noisePower j + totalInterference j) =
      rxPower i j * (noisePower i + totalInterference i) := by
    exact (div_eq_div_iff hdi hdj).mp hEq
  exact hne (mul_left_cancel₀ hrx h1).symm

/-- Directional asymmetry of `RadioChannel.linkSNIR` whenever received power is symmetric and
nonzero while the receiver noise-plus-interference denominators at $n_i$ and $n_j$ differ. -/
theorem RadioChannel.linkSNIR_ne_symm {B U : ℕ} (ch : RadioChannel B U)
    {i j : Fin (B + U)} {I₁ I₂ : Finset (Fin (B + U) × Fin (B + U))}
    (htx : ch.txPower j = ch.txPower i)
    (hrx : ch.receivedPower i j ≠ 0)
    (hd₁ : ch.noisePower i + ch.totalInterferencePower i j I₁ ≠ 0)
    (hd₂ : ch.noisePower j + ch.totalInterferencePower j i I₂ ≠ 0)
    (hne : ch.noisePower i + ch.totalInterferencePower i j I₁ ≠
      ch.noisePower j + ch.totalInterferencePower j i I₂) :
    ch.linkSNIR i j I₁ ≠ ch.linkSNIR j i I₂ := by
  have hsym : ch.receivedPower i j = ch.receivedPower j i := by
    simp only [RadioChannel.receivedPower_def, ch.distance_symm i j, htx]
    ring
  simp only [RadioChannel.linkSNIR_def, ← hsym]
  intro hEq
  have h1 : ch.receivedPower i j * (ch.noisePower j + ch.totalInterferencePower j i I₂) =
      ch.receivedPower i j * (ch.noisePower i + ch.totalInterferencePower i j I₁) :=
    (div_eq_div_iff hd₁ hd₂).mp hEq
  exact hne (mul_left_cancel₀ hrx h1).symm

/-- Concrete witness of directional link-cost asymmetry $C_{01} \neq C_{10}$ on `Fin 2`. -/
theorem linkCost_asymmetric_example :
    ∃ (rx : Fin 2 → Fin 2 → ℝ) (noise intf : Fin 2 → ℝ),
      meshLinkCost rx noise intf 0 1 ≠ meshLinkCost rx noise intf 1 0 := by
  refine ⟨fun _ _ ↦ 10, fun _ ↦ 1, ![0, 1], ?_⟩
  simp [meshLinkCost_def]
  norm_num

/-- Bottleneck cost (minimum link SNIR) $\hat{C}(\rho) = \min_{(i', j') \in \rho} C_{i' j'}$ of a
nonempty path $\rho$ under link cost matrix $C$ (Equation (2), Section II-B,
lines 330–333). -/
def pathCost {V : Type*} (C : V → V → ℝ) (ρ : Finset (V × V)) (hρ : ρ.Nonempty) : ℝ :=
  ρ.inf' hρ fun e ↦ C e.1 e.2

theorem pathCost_def {V : Type*} (C : V → V → ℝ) (ρ : Finset (V × V)) (hρ : ρ.Nonempty) :
    pathCost C ρ hρ = ρ.inf' hρ fun e ↦ C e.1 e.2 := by
  rfl

@[simp]
theorem pathCost_singleton {V : Type*} (C : V → V → ℝ) (e : V × V) :
    pathCost C {e} (Finset.singleton_nonempty e) = C e.1 e.2 := by
  simp [pathCost]

/-- Every link $(i', j') \in \rho$ has link SNIR at least the bottleneck path cost
$\hat{C}(\rho)$. -/
theorem pathCost_le_link {V : Type*} (C : V → V → ℝ) {ρ : Finset (V × V)}
    (hρ : ρ.Nonempty) {e : V × V} (he : e ∈ ρ) :
    pathCost C ρ hρ ≤ C e.1 e.2 := by
  rw [pathCost_def]
  exact Finset.inf'_le (fun d ↦ C d.1 d.2) he

/-- For any threshold $t \in \mathbb{R}$, $t \le \hat{C}(\rho)$ holds if and only if every link
$(i', j') \in \rho$ satisfies $t \le C_{i' j'}$. -/
@[simp]
theorem le_pathCost_iff {V : Type*} (C : V → V → ℝ) {ρ : Finset (V × V)}
    (hρ : ρ.Nonempty) {t : ℝ} :
    t ≤ pathCost C ρ hρ ↔ ∀ e ∈ ρ, t ≤ C e.1 e.2 :=
  Finset.le_inf'_iff hρ (fun e ↦ C e.1 e.2)

/-- Sub-path monotonicity: if $\sigma \subseteq \rho$ is a nonempty sub-path of $\rho$, then the
full path's bottleneck SNIR $\hat{C}(\rho)$ is bounded above by the sub-path's bottleneck SNIR
$\hat{C}(\sigma)$. -/
theorem pathCost_le_of_isSubPath {V : Type*} (C : V → V → ℝ)
    {σ ρ : Finset (V × V)} (hσ : σ.Nonempty) (hρ : ρ.Nonempty)
    (hsub : IsSubPath σ ρ) :
    pathCost C ρ hρ ≤ pathCost C σ hσ := by
  rw [pathCost_def, pathCost_def]
  exact Finset.inf'_mono (fun e ↦ C e.1 e.2) hsub hσ

/-- Pointwise monotonicity of path cost $\hat{C}(\rho)$ with respect to the link costs $C$. -/
theorem pathCost_mono_linkCost {V : Type*} {C₁ C₂ : V → V → ℝ}
    {ρ : Finset (V × V)} (hρ : ρ.Nonempty)
    (hC : ∀ e ∈ ρ, C₁ e.1 e.2 ≤ C₂ e.1 e.2) :
    pathCost C₁ ρ hρ ≤ pathCost C₂ ρ hρ := by
  rw [le_pathCost_iff]
  intro e he
  exact (pathCost_le_link C₁ hρ he).trans (hC e he)

/-- Optimal path SNIR $\max_{j \in [N_i]} \hat{C}_{ij}$ for user $i$ across a nonempty family of
$N_i$ candidate path costs $\hat{C}_{ij}$ (Equation (3), Section II-B,
lines 336–345). -/
def optimalUserPathCost {N : ℕ} (hN : 0 < N) (candidatePathCost : Fin N → ℝ) : ℝ :=
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  Finset.univ.sup' hne candidatePathCost

theorem optimalUserPathCost_def {N : ℕ} (hN : 0 < N) (candidatePathCost : Fin N → ℝ) :
    optimalUserPathCost hN candidatePathCost =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ candidatePathCost := by
  rfl

/-- Every candidate path $j \in [N_i]$ has cost $\hat{C}_{ij}$ bounded above by the user's optimal
path cost. -/
theorem le_optimalUserPathCost {N : ℕ} (hN : 0 < N) (candidatePathCost : Fin N → ℝ)
    (j : Fin N) :
    candidatePathCost j ≤ optimalUserPathCost hN candidatePathCost :=
  Finset.le_sup' candidatePathCost (Finset.mem_univ j)

/-- Existence of an optimal path index $\hat{j} \in [N_i]$ achieving $\hat{j} =
\mathrm{argmax}_{j \in [N_i]} \hat{C}_{ij}$ in Equation (3). -/
theorem exists_optimalUserPath {N : ℕ} (hN : 0 < N) (candidatePathCost : Fin N → ℝ) :
    ∃ j_hat : Fin N,
      candidatePathCost j_hat = optimalUserPathCost hN candidatePathCost ∧
        ∀ j : Fin N, candidatePathCost j ≤ candidatePathCost j_hat := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hne candidatePathCost with ⟨j_hat, _, hj⟩
  refine ⟨j_hat, hj.symm, fun j ↦ ?_⟩
  exact (le_optimalUserPathCost hN candidatePathCost j).trans hj.le

end Papers.arxiv_2411_10228
