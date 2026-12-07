module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05988.StaticRelaxation

/-!
# Horizon-Based Dynamic Range-Bearing-Velocity Localization Model

Formalization of the dynamic horizon localization network, inter-step velocity measurements, and
dynamic convex relaxation objective from Section 3 of Filipa Valdeira, Cláudia Soares, and João
Gomes, *Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from Ranges,
Bearings and Velocity measurements*
(`ML_DynRangeBearing.tex`, `arXiv:2304.05988v2`).

## Main declarations

- **Time-step indexing and dynamic network**: `Papers.arxiv_2304_05988.stepPrev`,
  `Papers.arxiv_2304_05988.stepCurr`, `Papers.arxiv_2304_05988.DynLocNetwork`,
  `Papers.arxiv_2304_05988.DynLocNetwork.slice`,
  `Papers.arxiv_2304_05988.staticDistObj_slice`, `Papers.arxiv_2304_05988.staticAngObj_slice`,
  `Papers.arxiv_2304_05988.staticRelaxObj_slice`,
  `Papers.arxiv_2304_05988.isStaticFeasible_slice`.
- **Dynamic convex relaxation objective and `T = 1` specialization**:
  `Papers.arxiv_2304_05988.dynDistObj`, `Papers.arxiv_2304_05988.dynDistObj_eq_sum`,
  `Papers.arxiv_2304_05988.dynDistObj_nonneg`, `Papers.arxiv_2304_05988.dynVelObj`,
  `Papers.arxiv_2304_05988.dynVelObj_eq_sum_comm`, `Papers.arxiv_2304_05988.dynAngObj`,
  `Papers.arxiv_2304_05988.dynAngObj_eq_sum`, `Papers.arxiv_2304_05988.dynRelaxObj`,
  `Papers.arxiv_2304_05988.IsDynFeasible`,
  `Papers.arxiv_2304_05988.dynVelObj_eq_zero_of_T_le_one`,
  `Papers.arxiv_2304_05988.dynDistObj_T_one_eq_staticDistObj`,
  `Papers.arxiv_2304_05988.dynAngObj_T_one_eq_staticAngObj`,
  `Papers.arxiv_2304_05988.dynRelaxObj_T_one_eq_staticRelaxObj`,
  `Papers.arxiv_2304_05988.isDynFeasible_T_one_iff`.

## Source correspondence

From `ML_DynRangeBearing.tex`:
- Section 3 (`\label{sec:dynamic}`, Eqs. (6)–(9), lines 213–249): `DynLocNetwork`,
  `slice`, `dynDistObj`, `dynVelObj`, `dynAngObj`, `dynRelaxObj`, `IsDynFeasible`.

## Formalization notes

- In Section 3 (lines 220 and 226), `s(\tau)` is listed over `t - T_0 \le \tau \le t` while
  `f_{\mathrm{vel}}(x, s)` (Eq. (7), line 233) indexes `s_i(\tau)` over the `T - 1` steps
  `t - T_0 + 1 \le \tau \le t`; `DynLocNetwork` models these `T - 1` steps cleanly via
  `Fin (T - 1)`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2304_05988

/-! ### Dynamic horizon localization network and objective -/

section Dynamic

variable {V K : Type*} {p T : ℕ}

/-- Earlier time index `k` in `Fin T` corresponding to velocity step `k : Fin (T - 1)`. -/
def stepPrev (k : Fin (T - 1)) : Fin T :=
  ⟨k.1, by omega⟩

/-- Later time index `k + 1` in `Fin T` corresponding to velocity step `k : Fin (T - 1)`. -/
def stepCurr (k : Fin (T - 1)) : Fin T :=
  ⟨k.1 + 1, by omega⟩

/-- Definitional formula for `stepPrev`. -/
theorem stepPrev_def (k : Fin (T - 1)) : stepPrev k = ⟨k.1, by omega⟩ := rfl

/-- Definitional formula for `stepCurr`. -/
theorem stepCurr_def (k : Fin (T - 1)) : stepCurr k = ⟨k.1 + 1, by omega⟩ := rfl

/-- Numeric value of `stepPrev k`. -/
@[simp]
theorem val_stepPrev (k : Fin (T - 1)) : (stepPrev k).1 = k.1 := rfl

/-- Numeric value of `stepCurr k`. -/
@[simp]
theorem val_stepCurr (k : Fin (T - 1)) : (stepCurr k).1 = k.1 + 1 := rfl

/-- `stepPrev k` strictly precedes `stepCurr k`. -/
theorem stepPrev_lt_stepCurr (k : Fin (T - 1)) : stepPrev k < stepCurr k :=
  Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)

/-- `stepPrev k` and `stepCurr k` are distinct. -/
theorem stepPrev_ne_stepCurr (k : Fin (T - 1)) : stepPrev k ≠ stepCurr k :=
  (stepPrev_lt_stepCurr k).ne

/-- `stepPrev` is injective. -/
theorem stepPrev_injective : Function.Injective (stepPrev (T := T)) := fun _ _ h ↦
  Fin.ext (congrArg (Fin.val : Fin T → ℕ) h)

/-- `stepCurr` is injective. -/
theorem stepCurr_injective : Function.Injective (stepCurr (T := T)) := fun _ _ h ↦
  Fin.ext (Nat.succ.inj (congrArg (Fin.val : Fin T → ℕ) h))

/-- On `T = m + 1`, `stepPrev` agrees with `Fin.castSucc`. -/
@[simp]
theorem stepPrev_eq_castSucc {m : ℕ} (k : Fin (m + 1 - 1)) :
    stepPrev k = Fin.castSucc (Fin.cast (Nat.succ_sub_one m) k) := by
  ext; simp

/-- On `T = m + 1`, `stepCurr` agrees with `Fin.succ`. -/
@[simp]
theorem stepCurr_eq_succ {m : ℕ} (k : Fin (m + 1 - 1)) :
    stepCurr k = Fin.succ (Fin.cast (Nat.succ_sub_one m) k) := by
  ext; simp

/-- Dynamic horizon localization network over `T` discrete time instants (`Fin T`) and `T - 1`
inter-step velocity measurements (`Fin (T - 1)`), with time-invariant graph topology and
anchor subsets. -/
@[ext]
structure DynLocNetwork (V K : Type*) (p T : ℕ) where
  /-- Undirected graph of node-node range measurements across the time window. -/
  rangeGraph : SimpleGraph V
  /-- Undirected graph of node-node bearing measurements across the time window. -/
  bearingGraph : SimpleGraph V
  /-- Every node-node bearing edge also carries a range measurement. -/
  bearing_le_range : bearingGraph ≤ rangeGraph
  /-- Anchors with available range measurements from each node `i`. -/
  anchorRange : V → Finset K
  /-- Anchors with available bearing measurements from each node `i`. -/
  anchorBearing : V → Finset K
  /-- Every node-anchor bearing measurement has a corresponding range measurement. -/
  anchorBearing_subset : ∀ i, anchorBearing i ⊆ anchorRange i
  /-- Known anchor trajectories `a_k(τ) ∈ ℝ^p` at each instant `τ : Fin T`. -/
  anchorPos : Fin T → K → EuclideanSpace ℝ (Fin p)
  /-- Time-indexed node-node distance measurements `d_{ij}(τ)`. -/
  distMeas : Fin T → V → V → ℝ
  /-- Symmetry of node-node distance measurements at every time instant. -/
  distMeas_symm : ∀ τ i j, distMeas τ i j = distMeas τ j i
  /-- Nonnegativity of node-node distance measurements on range edges. -/
  distMeas_nonneg : ∀ τ {i j}, rangeGraph.Adj i j → 0 ≤ distMeas τ i j
  /-- Strict positivity of node-node distance measurements on bearing edges. -/
  distMeas_pos_of_bearing : ∀ τ {i j}, bearingGraph.Adj i j → 0 < distMeas τ i j
  /-- Time-indexed node-node range standard deviations `σ_{ij}(τ)`. -/
  rangeStd : Fin T → V → V → ℝ
  /-- Symmetry of node-node range standard deviations at every time instant. -/
  rangeStd_symm : ∀ τ i j, rangeStd τ i j = rangeStd τ j i
  /-- Strict positivity of node-node range standard deviations on range edges. -/
  rangeStd_pos : ∀ τ {i j}, rangeGraph.Adj i j → 0 < rangeStd τ i j
  /-- Time-indexed unit bearing measurement vectors `u_{ij}(τ)` between nodes. -/
  bearingDir : Fin T → V → V → EuclideanSpace ℝ (Fin p)
  /-- Antisymmetry of node-node bearing vectors at every time instant. -/
  bearingDir_antisymm : ∀ τ i j, bearingDir τ j i = - bearingDir τ i j
  /-- Unit-norm condition for node-node bearing vectors. -/
  bearingDir_norm : ∀ τ {i j}, bearingGraph.Adj i j → ‖bearingDir τ i j‖ = 1
  /-- Time-indexed von Mises–Fisher concentration parameters `κ_{ij}(τ)` for node bearings. -/
  bearingConc : Fin T → V → V → ℝ
  /-- Symmetry of node-node bearing concentrations at every time instant. -/
  bearingConc_symm : ∀ τ i j, bearingConc τ i j = bearingConc τ j i
  /-- Nonnegativity of node-node bearing concentrations on bearing edges. -/
  bearingConc_nonneg : ∀ τ {i j}, bearingGraph.Adj i j → 0 ≤ bearingConc τ i j
  /-- Time-indexed node-anchor distance measurements `r_{ik}(τ)`. -/
  anchorDistMeas : Fin T → V → K → ℝ
  /-- Nonnegativity of node-anchor distance measurements on range pairs. -/
  anchorDistMeas_nonneg : ∀ τ {i k}, k ∈ anchorRange i → 0 ≤ anchorDistMeas τ i k
  /-- Strict positivity of node-anchor distance measurements on bearing pairs. -/
  anchorDistMeas_pos_of_bearing : ∀ τ {i k}, k ∈ anchorBearing i → 0 < anchorDistMeas τ i k
  /-- Time-indexed node-anchor range standard deviations `ς_{ik}(τ)`. -/
  anchorStd : Fin T → V → K → ℝ
  /-- Strict positivity of node-anchor range standard deviations on range pairs. -/
  anchorStd_pos : ∀ τ {i k}, k ∈ anchorRange i → 0 < anchorStd τ i k
  /-- Time-indexed unit bearing vectors `q_{ik}(τ)` from node `i` to anchor `k`. -/
  anchorDir : Fin T → V → K → EuclideanSpace ℝ (Fin p)
  /-- Unit-norm condition for node-anchor bearing vectors. -/
  anchorDir_norm : ∀ τ {i k}, k ∈ anchorBearing i → ‖anchorDir τ i k‖ = 1
  /-- Time-indexed von Mises–Fisher concentration parameters `λ_{ik}(τ)` for anchor bearings. -/
  anchorConc : Fin T → V → K → ℝ
  /-- Nonnegativity of node-anchor bearing concentrations on bearing pairs. -/
  anchorConc_nonneg : ∀ τ {i k}, k ∈ anchorBearing i → 0 ≤ anchorConc τ i k
  /-- Sampling interval `ΔT > 0` between consecutive time instants. -/
  deltaT : ℝ
  /-- Positivity of the sampling interval `ΔT`. -/
  deltaT_pos : 0 < deltaT
  /-- Measured node speeds `V_i(k)` over step `k : Fin (T - 1)`. -/
  velSpeed : Fin (T - 1) → V → ℝ
  /-- Measured unit heading vectors `v_i(k)` over step `k : Fin (T - 1)`. -/
  velDir : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)
  /-- Standard deviations `σ_i(k)` of step-distance velocity measurements. -/
  velStd : Fin (T - 1) → V → ℝ
  /-- Von Mises–Fisher concentration parameters `κ_i(k)` for velocity headings. -/
  velConc : Fin (T - 1) → V → ℝ
  /-- Nonnegativity of measured node speeds. -/
  velSpeed_nonneg : ∀ k i, 0 ≤ velSpeed k i
  /-- Nonnegativity of velocity heading concentrations. -/
  velConc_nonneg : ∀ k i, 0 ≤ velConc k i
  /-- Strict positivity of speed whenever velocity heading concentration is positive. -/
  velSpeed_pos_of_conc : ∀ k i, 0 < velConc k i → 0 < velSpeed k i
  /-- Unit-norm condition for velocity heading vectors when heading concentration is positive. -/
  velDir_norm : ∀ k i, 0 < velConc k i → ‖velDir k i‖ = 1
  /-- Strict positivity of velocity step-distance standard deviations. -/
  velStd_pos : ∀ k i, 0 < velStd k i

/-- Extract the static localization network slice at time instant `τ : Fin T`. -/
def DynLocNetwork.slice (N : DynLocNetwork V K p T) (τ : Fin T) : LocNetwork V K p where
  rangeGraph := N.rangeGraph
  bearingGraph := N.bearingGraph
  bearing_le_range := N.bearing_le_range
  anchorRange := N.anchorRange
  anchorBearing := N.anchorBearing
  anchorBearing_subset := N.anchorBearing_subset
  anchorPos := N.anchorPos τ
  distMeas := N.distMeas τ
  distMeas_symm := N.distMeas_symm τ
  distMeas_nonneg := N.distMeas_nonneg τ
  distMeas_pos_of_bearing := N.distMeas_pos_of_bearing τ
  rangeStd := N.rangeStd τ
  rangeStd_symm := N.rangeStd_symm τ
  rangeStd_pos := N.rangeStd_pos τ
  bearingDir := N.bearingDir τ
  bearingDir_antisymm := N.bearingDir_antisymm τ
  bearingDir_norm := N.bearingDir_norm τ
  bearingConc := N.bearingConc τ
  bearingConc_symm := N.bearingConc_symm τ
  bearingConc_nonneg := N.bearingConc_nonneg τ
  anchorDistMeas := N.anchorDistMeas τ
  anchorDistMeas_nonneg := N.anchorDistMeas_nonneg τ
  anchorDistMeas_pos_of_bearing := N.anchorDistMeas_pos_of_bearing τ
  anchorStd := N.anchorStd τ
  anchorStd_pos := N.anchorStd_pos τ
  anchorDir := N.anchorDir τ
  anchorDir_norm := N.anchorDir_norm τ
  anchorConc := N.anchorConc τ
  anchorConc_nonneg := N.anchorConc_nonneg τ

/-- Definitional formula for `DynLocNetwork.slice`. -/
theorem DynLocNetwork.slice_def (N : DynLocNetwork V K p T) (τ : Fin T) :
    N.slice τ =
      { rangeGraph := N.rangeGraph
        bearingGraph := N.bearingGraph
        bearing_le_range := N.bearing_le_range
        anchorRange := N.anchorRange
        anchorBearing := N.anchorBearing
        anchorBearing_subset := N.anchorBearing_subset
        anchorPos := N.anchorPos τ
        distMeas := N.distMeas τ
        distMeas_symm := N.distMeas_symm τ
        distMeas_nonneg := N.distMeas_nonneg τ
        distMeas_pos_of_bearing := N.distMeas_pos_of_bearing τ
        rangeStd := N.rangeStd τ
        rangeStd_symm := N.rangeStd_symm τ
        rangeStd_pos := N.rangeStd_pos τ
        bearingDir := N.bearingDir τ
        bearingDir_antisymm := N.bearingDir_antisymm τ
        bearingDir_norm := N.bearingDir_norm τ
        bearingConc := N.bearingConc τ
        bearingConc_symm := N.bearingConc_symm τ
        bearingConc_nonneg := N.bearingConc_nonneg τ
        anchorDistMeas := N.anchorDistMeas τ
        anchorDistMeas_nonneg := N.anchorDistMeas_nonneg τ
        anchorDistMeas_pos_of_bearing := N.anchorDistMeas_pos_of_bearing τ
        anchorStd := N.anchorStd τ
        anchorStd_pos := N.anchorStd_pos τ
        anchorDir := N.anchorDir τ
        anchorDir_norm := N.anchorDir_norm τ
        anchorConc := N.anchorConc τ
        anchorConc_nonneg := N.anchorConc_nonneg τ } := rfl

section SliceSimp
variable (N : DynLocNetwork V K p T) (τ : Fin T)

@[simp] theorem DynLocNetwork.slice_rangeGraph : (N.slice τ).rangeGraph = N.rangeGraph := rfl
@[simp] theorem DynLocNetwork.slice_bearingGraph : (N.slice τ).bearingGraph = N.bearingGraph := rfl
@[simp] theorem DynLocNetwork.slice_anchorRange : (N.slice τ).anchorRange = N.anchorRange := rfl
@[simp] theorem DynLocNetwork.slice_anchorBearing :
    (N.slice τ).anchorBearing = N.anchorBearing := rfl
@[simp] theorem DynLocNetwork.slice_anchorPos : (N.slice τ).anchorPos = N.anchorPos τ := rfl
@[simp] theorem DynLocNetwork.slice_distMeas : (N.slice τ).distMeas = N.distMeas τ := rfl
@[simp] theorem DynLocNetwork.slice_rangeStd : (N.slice τ).rangeStd = N.rangeStd τ := rfl
@[simp] theorem DynLocNetwork.slice_bearingDir : (N.slice τ).bearingDir = N.bearingDir τ := rfl
@[simp] theorem DynLocNetwork.slice_bearingConc : (N.slice τ).bearingConc = N.bearingConc τ := rfl
@[simp] theorem DynLocNetwork.slice_anchorDistMeas :
    (N.slice τ).anchorDistMeas = N.anchorDistMeas τ := rfl
@[simp] theorem DynLocNetwork.slice_anchorStd : (N.slice τ).anchorStd = N.anchorStd τ := rfl
@[simp] theorem DynLocNetwork.slice_anchorDir : (N.slice τ).anchorDir = N.anchorDir τ := rfl
@[simp] theorem DynLocNetwork.slice_anchorConc : (N.slice τ).anchorConc = N.anchorConc τ := rfl

end SliceSimp

/-- Range term `staticDistObj` evaluated on slice `τ` with un-aliased `w : AnchorPair N.anchorRange
→ ...`. -/
theorem staticDistObj_slice [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] (τ : Fin T) (x : V → EuclideanSpace ℝ (Fin p))
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    staticDistObj (N.slice τ) D x y w =
      (∑ e : Arc D,
        ‖x e.1.1 - x e.1.2 - y e‖ ^ 2 / (2 * N.rangeStd τ e.1.1 e.1.2 ^ 2)) +
      ∑ ik : AnchorPair N.anchorRange,
        ‖x ik.1 - N.anchorPos τ ik.2.1 - w ik‖ ^ 2 / (2 * N.anchorStd τ ik.1 ik.2.1 ^ 2) :=
  staticDistObj_def (N.slice τ) D x y w

/-- Angular term `staticAngObj` evaluated on slice `τ` with un-aliased `w : AnchorPair
N.anchorRange → ...`. -/
theorem staticAngObj_slice [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] [DecidableRel N.bearingGraph.Adj] [DecidableEq K] (τ : Fin T)
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    staticAngObj (N.slice τ) D y w =
      - ((∑ e : Arc D,
          if N.bearingGraph.Adj e.1.1 e.1.2 then
            N.bearingConc τ e.1.1 e.1.2 *
              ⟪N.bearingDir τ e.1.1 e.1.2, (N.distMeas τ e.1.1 e.1.2)⁻¹ • y e⟫
          else 0) +
        ∑ ik : AnchorPair N.anchorRange,
          if ik.2.1 ∈ N.anchorBearing ik.1 then
            N.anchorConc τ ik.1 ik.2.1 *
              ⟪N.anchorDir τ ik.1 ik.2.1, (N.anchorDistMeas τ ik.1 ik.2.1)⁻¹ • w ik⟫
          else 0) := by
  classical
  rw [staticAngObj_def (N.slice τ) D y w]
  simp only [DynLocNetwork.slice_bearingGraph, DynLocNetwork.slice_bearingConc,
    DynLocNetwork.slice_bearingDir, DynLocNetwork.slice_distMeas,
    DynLocNetwork.slice_anchorBearing, DynLocNetwork.slice_anchorConc,
    DynLocNetwork.slice_anchorDir, DynLocNetwork.slice_anchorDistMeas]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : N.bearingGraph.Adj e.1.1 e.1.2 <;> simp [h]

/-- Total static relaxation `staticRelaxObj` evaluated on slice `τ` with un-aliased `w`. -/
theorem staticRelaxObj_slice [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (τ : Fin T) (x : V → EuclideanSpace ℝ (Fin p)) (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    staticRelaxObj (N.slice τ) D x y w =
      staticDistObj (N.slice τ) D x y w + staticAngObj (N.slice τ) D y w :=
  staticRelaxObj_def (N.slice τ) D x y w

/-- Feasibility predicate `IsStaticFeasible` evaluated on slice `τ` with un-aliased `w`. -/
theorem isStaticFeasible_slice (N : DynLocNetwork V K p T) (D : Digraph V) (τ : Fin T)
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    IsStaticFeasible (N.slice τ) D y w ↔
      (∀ e : Arc D, ‖y e‖ ≤ N.distMeas τ e.1.1 e.1.2) ∧
        (∀ ik : AnchorPair N.anchorRange, ‖w ik‖ ≤ N.anchorDistMeas τ ik.1 ik.2.1) :=
  isStaticFeasible_iff

/-- Range distance term `f_{\mathrm{dist}}(x, y, w)` of the dynamic convex relaxation, summed
across the time window `Fin T`. -/
noncomputable def dynDistObj [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ τ : Fin T, staticDistObj (N.slice τ) D (x τ) (y τ) (w τ)

/-- Definitional slice-sum formula for `dynDistObj`. -/
theorem dynDistObj_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    dynDistObj N D x y w = ∑ τ : Fin T, staticDistObj (N.slice τ) D (x τ) (y τ) (w τ) := rfl

/-- Expanded edge-first double-sum formula for `dynDistObj`. -/
theorem dynDistObj_eq_sum [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] (x : Fin T → V → EuclideanSpace ℝ (Fin p))
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    dynDistObj N D x y w =
      (∑ e : Arc D, ∑ τ : Fin T,
        ‖x τ e.1.1 - x τ e.1.2 - y τ e‖ ^ 2 / (2 * N.rangeStd τ e.1.1 e.1.2 ^ 2)) +
      ∑ ik : AnchorPair N.anchorRange, ∑ τ : Fin T,
        ‖x τ ik.1 - N.anchorPos τ ik.2.1 - w τ ik‖ ^ 2 /
          (2 * N.anchorStd τ ik.1 ik.2.1 ^ 2) := by
  rw [dynDistObj_def]
  simp_rw [staticDistObj_slice, Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_comm

/-- Nonnegativity of `dynDistObj`. -/
theorem dynDistObj_nonneg [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    0 ≤ dynDistObj N D x y w :=
  Finset.sum_nonneg fun τ _ ↦ staticDistObj_nonneg (N.slice τ) D (x τ) (y τ) (w τ)

/-- Velocity term `f_{\mathrm{vel}}(x, s)` of the dynamic convex relaxation over the `T - 1`
inter-step intervals. -/
noncomputable def dynVelObj [Fintype V] (N : DynLocNetwork V K p T)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ k : Fin (T - 1), ∑ i : V,
      ‖x (stepCurr k) i - x (stepPrev k) i - s k i‖ ^ 2 / (2 * N.velStd k i ^ 2)) -
    ∑ k : Fin (T - 1), ∑ i : V,
      N.velConc k i * ⟪N.velDir k i, (N.velSpeed k i * N.deltaT)⁻¹ • s k i⟫

/-- Definitional formula for `dynVelObj`. -/
theorem dynVelObj_def [Fintype V] (N : DynLocNetwork V K p T)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    dynVelObj N x s =
      (∑ k : Fin (T - 1), ∑ i : V,
        ‖x (stepCurr k) i - x (stepPrev k) i - s k i‖ ^ 2 / (2 * N.velStd k i ^ 2)) -
      ∑ k : Fin (T - 1), ∑ i : V,
        N.velConc k i * ⟪N.velDir k i, (N.velSpeed k i * N.deltaT)⁻¹ • s k i⟫ := rfl

/-- Node-first double-sum form of `dynVelObj`. -/
theorem dynVelObj_eq_sum_comm [Fintype V] (N : DynLocNetwork V K p T)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    dynVelObj N x s =
      (∑ i : V, ∑ k : Fin (T - 1),
        ‖x (stepCurr k) i - x (stepPrev k) i - s k i‖ ^ 2 / (2 * N.velStd k i ^ 2)) -
      ∑ i : V, ∑ k : Fin (T - 1),
        N.velConc k i * ⟪N.velDir k i, (N.velSpeed k i * N.deltaT)⁻¹ • s k i⟫ := by
  rw [dynVelObj_def]
  congr 1 <;> exact Finset.sum_comm

/-- Node-node and node-anchor angular proxy term `f_{\mathrm{ang}}(y, w)` of the dynamic convex
relaxation across `Fin T`. -/
noncomputable def dynAngObj [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ τ : Fin T, staticAngObj (N.slice τ) D (y τ) (w τ)

/-- Definitional slice-sum formula for `dynAngObj`. -/
theorem dynAngObj_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    dynAngObj N D y w = ∑ τ : Fin T, staticAngObj (N.slice τ) D (y τ) (w τ) := rfl

/-- Expanded edge-first double-sum formula for `dynAngObj`. -/
theorem dynAngObj_eq_sum [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [DecidableRel N.bearingGraph.Adj] [DecidableEq K]
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    dynAngObj N D y w =
      - ((∑ e : Arc D, ∑ τ : Fin T,
          if N.bearingGraph.Adj e.1.1 e.1.2 then
            N.bearingConc τ e.1.1 e.1.2 *
              ⟪N.bearingDir τ e.1.1 e.1.2, (N.distMeas τ e.1.1 e.1.2)⁻¹ • y τ e⟫
          else 0) +
        ∑ ik : AnchorPair N.anchorRange, ∑ τ : Fin T,
          if ik.2.1 ∈ N.anchorBearing ik.1 then
            N.anchorConc τ ik.1 ik.2.1 *
              ⟪N.anchorDir τ ik.1 ik.2.1, (N.anchorDistMeas τ ik.1 ik.2.1)⁻¹ • w τ ik⟫
          else 0) := by
  rw [dynAngObj_def]
  simp_rw [staticAngObj_slice, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1 <;> exact Finset.sum_comm

/-- Total dynamic convex relaxation objective `f_{\mathrm{dist}} + f_{\mathrm{ang}} +
f_{\mathrm{vel}}`. -/
noncomputable def dynRelaxObj [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) : ℝ :=
  dynDistObj N D x y w + dynAngObj N D y w + dynVelObj N x s

/-- Definitional formula for `dynRelaxObj`. -/
theorem dynRelaxObj_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    dynRelaxObj N D x y w s = dynDistObj N D x y w + dynAngObj N D y w + dynVelObj N x s := rfl

/-- Closed-ball feasibility constraint `‖y_{ij}(τ)‖ ≤ d_{ij}(τ)`, `‖w_{ik}(τ)‖ ≤ r_{ik}(τ)`,
and `‖s_i(k)‖ ≤ V_i(k) ΔT` for the dynamic convex relaxation. -/
def IsDynFeasible (N : DynLocNetwork V K p T) (D : Digraph V)
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ τ : Fin T, IsStaticFeasible (N.slice τ) D (y τ) (w τ)) ∧
    (∀ k : Fin (T - 1), ∀ i : V, ‖s k i‖ ≤ N.velSpeed k i * N.deltaT)

/-- Definitional formula for `IsDynFeasible`. -/
theorem isDynFeasible_def (N : DynLocNetwork V K p T) (D : Digraph V)
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    IsDynFeasible N D y w s =
      ((∀ τ : Fin T, IsStaticFeasible (N.slice τ) D (y τ) (w τ)) ∧
        (∀ k : Fin (T - 1), ∀ i : V, ‖s k i‖ ≤ N.velSpeed k i * N.deltaT)) := rfl

/-- Expanded characterization of `IsDynFeasible`. -/
@[simp]
theorem isDynFeasible_iff {N : DynLocNetwork V K p T} {D : Digraph V}
    {y : Fin T → Arc D → EuclideanSpace ℝ (Fin p)}
    {w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)}
    {s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)} :
    IsDynFeasible N D y w s ↔
      (∀ τ : Fin T, ∀ e : Arc D, ‖y τ e‖ ≤ N.distMeas τ e.1.1 e.1.2) ∧
        (∀ τ : Fin T, ∀ ik : AnchorPair N.anchorRange, ‖w τ ik‖ ≤ N.anchorDistMeas τ ik.1 ik.2.1) ∧
        (∀ k : Fin (T - 1), ∀ i : V, ‖s k i‖ ≤ N.velSpeed k i * N.deltaT) := by
  rw [isDynFeasible_def]
  simp only [isStaticFeasible_slice, forall_and, and_assoc]

/-- For horizon `T ≤ 1`, there are no inter-step intervals, so `dynVelObj` vanishes identically. -/
theorem dynVelObj_eq_zero_of_T_le_one [Fintype V] (N : DynLocNetwork V K p T) (hT : T ≤ 1)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    dynVelObj N x s = 0 := by
  rw [dynVelObj_def,
    Finset.sum_eq_zero (fun k _ ↦ False.elim (by have hk := k.isLt; omega)),
    Finset.sum_eq_zero (fun k _ ↦ False.elim (by have hk := k.isLt; omega)),
    sub_zero]

/-- For `T = 1`, `dynDistObj` reduces to `staticDistObj` on slice `0`. -/
theorem dynDistObj_T_one_eq_staticDistObj [Fintype V] (N : DynLocNetwork V K p 1) (D : Digraph V)
    (x : Fin 1 → V → EuclideanSpace ℝ (Fin p)) (y : Fin 1 → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin 1 → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    dynDistObj N D x y w = staticDistObj (N.slice 0) D (x 0) (y 0) (w 0) := by
  rw [dynDistObj_def, Fin.sum_univ_one]

/-- For `T = 1`, `dynAngObj` reduces to `staticAngObj` on slice `0`. -/
theorem dynAngObj_T_one_eq_staticAngObj [Fintype V] (N : DynLocNetwork V K p 1) (D : Digraph V)
    (y : Fin 1 → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin 1 → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    dynAngObj N D y w = staticAngObj (N.slice 0) D (y 0) (w 0) := by
  rw [dynAngObj_def, Fin.sum_univ_one]

/-- For `T = 1`, the dynamic objective `dynRelaxObj` reduces to the static relaxation
`staticRelaxObj` on slice `0`. -/
theorem dynRelaxObj_T_one_eq_staticRelaxObj [Fintype V] (N : DynLocNetwork V K p 1) (D : Digraph V)
    (x : Fin 1 → V → EuclideanSpace ℝ (Fin p)) (y : Fin 1 → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin 1 → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin 0 → V → EuclideanSpace ℝ (Fin p)) :
    dynRelaxObj N D x y w s = staticRelaxObj (N.slice 0) D (x 0) (y 0) (w 0) := by
  rw [dynRelaxObj_def, dynDistObj_T_one_eq_staticDistObj, dynAngObj_T_one_eq_staticAngObj,
    dynVelObj_eq_zero_of_T_le_one N le_rfl x s, add_zero]
  exact (staticRelaxObj_def (N.slice 0) D (x 0) (y 0) (w 0)).symm

/-- For `T = 1`, dynamic feasibility reduces to static feasibility on slice `0`. -/
theorem isDynFeasible_T_one_iff (N : DynLocNetwork V K p 1) (D : Digraph V)
    (y : Fin 1 → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin 1 → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin 0 → V → EuclideanSpace ℝ (Fin p)) :
    IsDynFeasible N D y w s ↔ IsStaticFeasible (N.slice 0) D (y 0) (w 0) := by
  rw [isDynFeasible_def, Fin.forall_fin_one]
  simp only [and_iff_left_iff_imp]
  intro _ k
  exact Fin.elim0 k

end Dynamic

end Papers.arxiv_2304_05988
