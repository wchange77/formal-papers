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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_20227.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scalability Analysis of Single-Tier Wireless Mesh Networks (Section II)

This module formalizes Section II of Lei, Tang, and Wang,
*Achieving Scalable Capacity in Wireless Mesh Networks* (`arXiv:2310.20227v1`):
1. Hexagonal cell network combinatorics (`card_hexOuterRing`, `card_hexCellNetwork`,
   `card_interferingCells`), extended-network radius scaling (`L_r = Θ(√n)`), and Euclidean
   inter-node distance bounds under regular and `ε`-perturbed placements (Section II.A, Fig. 1).
2. Physical-layer power-law received power threshold equivalence
   (`receivedPower_ge_iff_le_maxCommDistance`), exact calibration of `minRequiredPower`, and
   transmit power scaling `P = Θ(r^α)` in the Short-Hop (`Θ(1)`) and Long-Hop (`Θ(n^(α/2))`)
   regimes (Section II.B, Eqs. (1)–(3)).
3. Single-tier throughput components (Section II.C, Eqs. (4), (6)–(12)): Shannon link-rate
   monotonicity and `Θ(W)` scaling, interfering cell count `Δc = 3 r (r + 1) = Θ(r^2)`, the
   Chernoff upper-tail bound `ℙ(Z_i ≥ (1 + δ) 𝔼[Z_i]) ≤ n^(-2)` with
   `δ = √(6 log n / 𝔼[Z_i])`, and the Short-Hop relay load bound `Z^{(U,SH)} = Θ(√n)`.
4. Theorem 1 (`thm_singleTier_throughput_sh`, `thm_singleTier_throughput_lh`,
   `thm_singleTier_perturbed_and_regular`): achievable per-node
   throughput `R(n) = Θ(W / √n)` for Short-Hop and `R(n) = Θ(W / n)` for Long-Hop, together with
   the link-sharing vs. interference trade-off (`singleTier_linkSharing_vs_interference_tradeoff`,
   Section II.D).

## Main declarations

* `card_hexOuterRing`, `card_hexCellNetwork`, `card_interferingCells`,
  `natCast_isTheta_sqrt_hexNodeCount`, `hexNetworkRadius_isTheta_sqrt_nodeCount`.
* `isRegularPlacement_isPerturbedPlacement`, `dist_hexCellCenter_eq_of_adj`,
  `dist_perturbed_le_ringMaxDist`, `ringMinDist_le_dist_perturbed`,
  `dist_perturbed_le_iff_triangularDist_le`, `ringMaxDist_isTheta`, `ringMinDist_isTheta`.
* `receivedPower_ge_iff_le_maxCommDistance`, `receivedPower_minRequiredPower`,
  `minRequiredPower_ringMaxDist_isTheta`, `minRequiredPower_sh_isTheta`,
  `minRequiredPower_lh_isTheta`.
* `shannonLinkRate_mono`, `shannonLinkRate_isTheta`, `interferingCells_isTheta_sq`,
  `interferingCells_sh_isTheta`, `interferingCells_lh_isTheta`, `chernoff_relayLoad_upperTail`,
  `relayLoadBound_sh_isTheta`.
* `thm_singleTier_throughput_sh`, `thm_singleTier_throughput_lh`,
  `thm_singleTier_perturbed_and_regular`, `singleTier_linkSharing_vs_interference_tradeoff`.

## Source correspondence

* `main.tex` (`arXiv:2310.20227v1`), Section II (lines 128–348):
  * Section II.A (`Network Model`, Fig. 1): `card_hexOuterRing`, `card_hexCellNetwork`,
    `natCast_isTheta_sqrt_hexNodeCount`, `hexNetworkRadius_isTheta_sqrt_nodeCount`,
    `isRegularPlacement_isPerturbedPlacement`, `dist_hexCellCenter_eq_of_adj`,
    `dist_perturbed_le_ringMaxDist`, `ringMinDist_le_dist_perturbed`,
    `dist_perturbed_le_iff_triangularDist_le`, `ringMaxDist_isTheta`, `ringMinDist_isTheta`.
  * Section II.B (`Transmission Model`, Eqs. (1)–(5)): `receivedPower_ge_iff_le_maxCommDistance`,
    `receivedPower_minRequiredPower`, `minRequiredPower_ringMaxDist_isTheta`,
    `minRequiredPower_sh_isTheta`, `minRequiredPower_lh_isTheta`, `shannonLinkRate_mono`.
  * Section II.C (`Throughput Analysis of Single-Tier Mesh Networks`, Theorem 1, Eqs. (6)–(12)):
    `shannonLinkRate_isTheta`, `card_interferingCells`, `interferingCells_isTheta_sq`,
    `interferingCells_sh_isTheta`, `interferingCells_lh_isTheta`, `chernoff_relayLoad_upperTail`,
    `relayLoadBound_sh_isTheta`, `thm_singleTier_throughput_sh`, `thm_singleTier_throughput_lh`,
    `thm_singleTier_perturbed_and_regular`.
  * Section II.D (`Key Factors that Limit the Scalability`):
    `singleTier_linkSharing_vs_interference_tradeoff`.
-/

public section

namespace Papers.arxiv_2310_20227

open Asymptotics Combinatorics.Grid Filter MeasureTheory ProbabilityTheory SimpleGraph
  PaperLib.SimpleGraph

/-! ### 1. Hexagonal Cell Network Combinatorics & Euclidean Geometry (Section II.A, Fig. 1) -/

/-- The `l`-th outer ring of cells around any cell `c` contains `6 * l` hexagonal cells for
`1 ≤ l` (Section II.A). -/
theorem card_hexOuterRing (c : ℤ × ℤ) {l : ℕ} (hl : 1 ≤ l) :
    (hexOuterRing c l).card = 6 * l := by
  rw [hexOuterRing_def]
  exact card_triangularSphere c hl

/-- A hexagonal mesh network with `L_r` outer rings around the central cell `(0, 0)` contains
`n = 3 * L_r * (L_r + 1) + 1` cells (Section II.A). -/
theorem card_hexCellNetwork (L_r : ℕ) :
    (hexCellNetwork L_r).card = hexNodeCount L_r := by
  rw [hexCellNetwork_def, hexNodeCount_def, card_triangularBall]
  ring

/-- The number of interfering cells inside the `r`-th outer ring around a receiving cell
(excluding the active transmitting cell) is `3 * r * (r + 1)` (Section II.C.2). -/
theorem card_interferingCells (r : ℕ) :
    ((hexCellNetwork r).erase 0).card = 3 * r * (r + 1) := by
  rw [hexCellNetwork_def, Finset.card_erase_of_mem (self_mem_triangularBall 0 r),
    card_triangularBall]
  omega

/-- The outer-ring count `L_r` scales as `Θ(√n)` in the total node count `n = hexNodeCount L_r`
(Section II.A). -/
theorem natCast_isTheta_sqrt_hexNodeCount :
    (fun L_r : ℕ ↦ (L_r : ℝ)) =Θ[atTop] fun L_r : ℕ ↦ Real.sqrt (hexNodeCount L_r : ℝ) := by
  have hsq :
      (fun L_r : ℕ ↦ (L_r : ℝ) ^ 2) =Θ[atTop] fun L_r : ℕ ↦ (hexNodeCount L_r : ℝ) := by
    refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 7 ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with L_r hL
      have hcast : (1 : ℝ) ≤ (L_r : ℝ) := by exact_mod_cast hL
      rw [hexNodeCount_def]
      push_cast
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with L_r hL
      have hcast : (1 : ℝ) ≤ (L_r : ℝ) := by exact_mod_cast hL
      rw [hexNodeCount_def]
      push_cast
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      nlinarith
  have hsqrt := hsq.sqrt (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
  refine EventuallyEq.trans_isTheta ?_ hsqrt
  exact Eventually.of_forall fun L_r : ℕ ↦ (Real.sqrt_sq (Nat.cast_nonneg L_r)).symm

/-- For fixed cell side length `a > 0`, the network radius `√3 * L_r * a` scales as `Θ(√n)` in
the total node count `n = hexNodeCount L_r` (Section II.A). -/
theorem hexNetworkRadius_isTheta_sqrt_nodeCount {a : ℝ} (ha : 0 < a) :
    (fun L_r : ℕ ↦ hexNetworkRadius a L_r) =Θ[atTop]
      fun L_r : ℕ ↦ Real.sqrt (hexNodeCount L_r : ℝ) := by
  have heq :
      (fun L_r : ℕ ↦ hexNetworkRadius a L_r) = fun L_r : ℕ ↦ (Real.sqrt 3 * a) * (L_r : ℝ) := by
    ext L_r
    rw [hexNetworkRadius_def]
    ring
  rw [heq]
  exact (isTheta_const_mul_left (by positivity)).mpr natCast_isTheta_sqrt_hexNodeCount

/-- Every regular node placement is a `0`-perturbed placement (Section II.A, Fig. 1). -/
theorem isRegularPlacement_isPerturbedPlacement {a : ℝ} {pos : ℤ × ℤ → ℂ}
    (hreg : IsRegularPlacement a pos) : IsPerturbedPlacement a 0 pos := by
  rw [isPerturbedPlacement_def]
  intro c
  rw [isRegularPlacement_def] at hreg
  simp [hreg c]

/-- Two adjacent hexagonal cells have center-to-center Euclidean distance `√3 * a`
(Section II.A, Fig. 1). -/
theorem dist_hexCellCenter_eq_of_adj {a : ℝ} (ha : 0 ≤ a) {p q : ℤ × ℤ}
    (hadj : triangularLatticeGraph.Adj p q) :
    ‖hexCellCenter a p - hexCellCenter a q‖ = Real.sqrt 3 * a := by
  rw [hexCellCenter_def, hexCellCenter_def, ← mul_sub, norm_mul,
    Complex.norm_of_nonneg (by positivity)]
  have hdist : Dist.dist (triangularLatticeEmbed p) (triangularLatticeEmbed q) = 1 :=
    isFaithfulUnitDistEmbedding_triangularLatticeGraph.adj_iff.mp hadj
  rw [dist_eq_norm] at hdist
  rw [hdist, mul_one]

/-- Euclidean distance between unit-embedded triangular lattice points is bounded by their
graph hop distance. -/
private lemma norm_triangularLatticeEmbed_sub_le_triangularDist (p q : ℤ × ℤ) :
    ‖triangularLatticeEmbed p - triangularLatticeEmbed q‖ ≤ (triangularDist p q : ℝ) := by
  suffices h : ∀ {p q : ℤ × ℤ} (w : triangularLatticeGraph.Walk p q),
      ‖triangularLatticeEmbed p - triangularLatticeEmbed q‖ ≤ (w.length : ℝ) by
    obtain ⟨w, hw⟩ := exists_walk_length_eq_triangularDist p q
    simpa only [hw] using h w
  intro p q w
  induction w with
  | nil => simp
  | @cons u x v hadj w' ih =>
    have hstep : ‖triangularLatticeEmbed u - triangularLatticeEmbed x‖ = 1 := by
      have hdist : Dist.dist (triangularLatticeEmbed u) (triangularLatticeEmbed x) = 1 :=
        isFaithfulUnitDistEmbedding_triangularLatticeGraph.adj_iff.mp hadj
      rwa [dist_eq_norm] at hdist
    calc
      ‖triangularLatticeEmbed u - triangularLatticeEmbed v‖
        = ‖(triangularLatticeEmbed u - triangularLatticeEmbed x) +
            (triangularLatticeEmbed x - triangularLatticeEmbed v)‖ := by ring_nf
      _ ≤ ‖triangularLatticeEmbed u - triangularLatticeEmbed x‖ +
            ‖triangularLatticeEmbed x - triangularLatticeEmbed v‖ := norm_add_le _ _
      _ ≤ 1 + (w'.length : ℝ) := add_le_add hstep.le ih
      _ = ((Walk.cons hadj w').length : ℝ) := by
        simp [Nat.cast_add, add_comm]

/-- Under an `ε`-perturbed placement, any two nodes in cells at hop distance `l` lie within
Euclidean distance `ringMaxDist a ε l = (√3 * l + 2 * ε) * a` (Section II.B, Fig. 1). -/
theorem dist_perturbed_le_ringMaxDist {a ε : ℝ} (ha : 0 ≤ a)
    {pos : ℤ × ℤ → ℂ} (hpos : IsPerturbedPlacement a ε pos)
    {p q : ℤ × ℤ} {l : ℕ} (hl : triangularDist p q = l) :
    ‖pos p - pos q‖ ≤ ringMaxDist a ε l := by
  rw [isPerturbedPlacement_def] at hpos
  have hcenter : ‖hexCellCenter a p - hexCellCenter a q‖ ≤ Real.sqrt 3 * a * (l : ℝ) := by
    rw [hexCellCenter_def, hexCellCenter_def, ← mul_sub, norm_mul,
      Complex.norm_of_nonneg (by positivity)]
    have hlat := norm_triangularLatticeEmbed_sub_le_triangularDist p q
    rw [hl] at hlat
    exact mul_le_mul_of_nonneg_left hlat (by positivity)
  have hq : ‖hexCellCenter a q - pos q‖ ≤ ε * a := by
    rw [norm_sub_rev]
    exact hpos q
  calc
    ‖pos p - pos q‖
      = ‖(pos p - hexCellCenter a p) +
          ((hexCellCenter a p - hexCellCenter a q) + (hexCellCenter a q - pos q))‖ := by ring_nf
    _ ≤ ‖pos p - hexCellCenter a p‖ +
          ‖(hexCellCenter a p - hexCellCenter a q) + (hexCellCenter a q - pos q)‖ :=
        norm_add_le _ _
    _ ≤ ‖pos p - hexCellCenter a p‖ +
          (‖hexCellCenter a p - hexCellCenter a q‖ + ‖hexCellCenter a q - pos q‖) :=
        add_le_add_right (norm_add_le _ _) _
    _ ≤ ε * a + (Real.sqrt 3 * a * (l : ℝ) + ε * a) :=
        add_le_add (hpos p) (add_le_add hcenter hq)
    _ = ringMaxDist a ε l := by
        rw [ringMaxDist_def]
        ring

/-- Lower bound on the squared Euclidean norm of a unit-embedded triangular lattice vector in
terms of its hexagonal norm: `(3 / 4) * (triangularNorm d)^2 ≤ ‖triangularLatticeEmbed d‖^2`. -/
private lemma three_fourths_sq_triangularNorm_le_norm_sq (d : ℤ × ℤ) :
    (3 / 4 : ℝ) * (triangularNorm d : ℝ) ^ 2 ≤ ‖triangularLatticeEmbed d‖ ^ 2 := by
  have hnormSq : ‖triangularLatticeEmbed d‖ ^ 2 =
      (d.1 : ℝ) ^ 2 - (d.1 : ℝ) * (d.2 : ℝ) + (d.2 : ℝ) ^ 2 := by
    rw [← _root_.Complex.normSq_eq_norm_sq, normSq_triangularLatticeEmbed]
    push_cast
    ring
  rw [hnormSq]
  have h1 : (3 / 4 : ℝ) * (d.1 : ℝ) ^ 2 ≤
      (d.1 : ℝ) ^ 2 - (d.1 : ℝ) * (d.2 : ℝ) + (d.2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((d.2 : ℝ) - (d.1 : ℝ) / 2)]
  have h2 : (3 / 4 : ℝ) * (d.2 : ℝ) ^ 2 ≤
      (d.1 : ℝ) ^ 2 - (d.1 : ℝ) * (d.2 : ℝ) + (d.2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((d.1 : ℝ) - (d.2 : ℝ) / 2)]
  have h3 : (3 / 4 : ℝ) * ((d.1 : ℝ) - (d.2 : ℝ)) ^ 2 ≤
      (d.1 : ℝ) ^ 2 - (d.1 : ℝ) * (d.2 : ℝ) + (d.2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (((d.1 : ℝ) + (d.2 : ℝ)) / 2)]
  rw [triangularNorm_def]
  rcases le_total (max d.1.natAbs d.2.natAbs) (d.1 - d.2).natAbs with h | h
  · rw [max_eq_right h, Nat.cast_natAbs]
    push_cast
    rw [sq_abs]
    exact h3
  · rw [max_eq_left h]
    rcases le_total d.1.natAbs d.2.natAbs with h' | h'
    · rw [max_eq_right h', Nat.cast_natAbs]; push_cast; rw [sq_abs]; exact h2
    · rw [max_eq_left h', Nat.cast_natAbs]; push_cast; rw [sq_abs]; exact h1

/-- Under an `ε`-perturbed placement, any two nodes in cells at hop distance `l` are separated by
at least Euclidean distance `ringMinDist a ε l = ((3 / 2) * l - 2 * ε) * a` (Section II.B). -/
theorem ringMinDist_le_dist_perturbed {a ε : ℝ} (ha : 0 ≤ a)
    {pos : ℤ × ℤ → ℂ} (hpos : IsPerturbedPlacement a ε pos)
    {p q : ℤ × ℤ} {l : ℕ} (hl : triangularDist p q = l) :
    ringMinDist a ε l ≤ ‖pos p - pos q‖ := by
  rw [isPerturbedPlacement_def] at hpos
  have hsq : (Real.sqrt 3 / 2 * (l : ℝ)) ^ 2 ≤ ‖triangularLatticeEmbed (p - q)‖ ^ 2 := by
    have hlat := three_fourths_sq_triangularNorm_le_norm_sq (p - q)
    rw [← triangularDist_def, hl] at hlat
    have h3 : (Real.sqrt 3 / 2 * (l : ℝ)) ^ 2 = (3 / 4 : ℝ) * (l : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    linarith
  have hlat_le : Real.sqrt 3 / 2 * (l : ℝ) ≤ ‖triangularLatticeEmbed (p - q)‖ :=
    (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hcenter : (3 / 2 : ℝ) * (l : ℝ) * a ≤ ‖hexCellCenter a p - hexCellCenter a q‖ := by
    rw [hexCellCenter_def, hexCellCenter_def, ← mul_sub, norm_mul,
      Complex.norm_of_nonneg (by positivity), ← triangularLatticeEmbed_sub]
    calc
      (3 / 2 : ℝ) * (l : ℝ) * a
          = (Real.sqrt 3 * a) * (Real.sqrt 3 / 2 * (l : ℝ)) := by
            have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
            calc
              (3 / 2 : ℝ) * (l : ℝ) * a
                  = (Real.sqrt 3 * Real.sqrt 3 / 2) * (l : ℝ) * a := by rw [h3]
              _ = (Real.sqrt 3 * a) * (Real.sqrt 3 / 2 * (l : ℝ)) := by ring
      _ ≤ (Real.sqrt 3 * a) * ‖triangularLatticeEmbed (p - q)‖ :=
            mul_le_mul_of_nonneg_left hlat_le (by positivity)
  have htri : ‖hexCellCenter a p - hexCellCenter a q‖ ≤
      ε * a + ‖pos p - pos q‖ + ε * a := by
    have hp : ‖hexCellCenter a p - pos p‖ ≤ ε * a := by
      rw [norm_sub_rev]; exact hpos p
    calc
      ‖hexCellCenter a p - hexCellCenter a q‖
          = ‖(hexCellCenter a p - pos p) +
              ((pos p - pos q) + (pos q - hexCellCenter a q))‖ := by ring_nf
      _ ≤ ‖hexCellCenter a p - pos p‖ +
            ‖(pos p - pos q) + (pos q - hexCellCenter a q)‖ := norm_add_le _ _
      _ ≤ ‖hexCellCenter a p - pos p‖ + (‖pos p - pos q‖ + ‖pos q - hexCellCenter a q‖) :=
            add_le_add_right (norm_add_le _ _) _
      _ ≤ ε * a + (‖pos p - pos q‖ + ε * a) := add_le_add hp (add_le_add_right (hpos q) _)
      _ = ε * a + ‖pos p - pos q‖ + ε * a := by ring
  rw [ringMinDist_def]
  linarith

/-- Monotonicity of `ringMaxDist a ε` in the hop distance `l` for `a ≥ 0`. -/
theorem ringMaxDist_mono {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    ringMaxDist a ε l₁ ≤ ringMaxDist a ε l₂ := by
  rw [ringMaxDist_def, ringMaxDist_def]
  have hcast : (l₁ : ℝ) ≤ (l₂ : ℝ) := Nat.cast_le.mpr hl
  have hsqrt : Real.sqrt 3 * (l₁ : ℝ) ≤ Real.sqrt 3 * (l₂ : ℝ) :=
    mul_le_mul_of_nonneg_left hcast (Real.sqrt_nonneg 3)
  exact mul_le_mul_of_nonneg_right (by linarith) ha

/-- Monotonicity of `ringMinDist a ε` in the hop distance `l` for `a ≥ 0`. -/
theorem ringMinDist_mono {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    ringMinDist a ε l₁ ≤ ringMinDist a ε l₂ := by
  rw [ringMinDist_def, ringMinDist_def]
  have hcast : (l₁ : ℝ) ≤ (l₂ : ℝ) := Nat.cast_le.mpr hl
  nlinarith

/-- Ring communication characterization (Section II.B): whenever the transmission range `r₀`
satisfies `d_{r,max} ≤ r₀ < d_{r+1,min}`, two `ε`-perturbed nodes lie within distance `r₀` if and
only if their cells are at hop distance at most `r`. -/
theorem dist_perturbed_le_iff_triangularDist_le {a ε r₀ : ℝ} (ha : 0 ≤ a)
    {pos : ℤ × ℤ → ℂ} (hpos : IsPerturbedPlacement a ε pos)
    {r : ℕ} (hr_lo : ringMaxDist a ε r ≤ r₀) (hr_hi : r₀ < ringMinDist a ε (r + 1))
    (p q : ℤ × ℤ) :
    ‖pos p - pos q‖ ≤ r₀ ↔ triangularDist p q ≤ r := by
  constructor
  · intro hdist
    by_contra hnot
    have hr1 : r + 1 ≤ triangularDist p q := Nat.lt_of_not_le hnot
    have hmin := ringMinDist_le_dist_perturbed ha hpos (p := p) (q := q) rfl
    have hmono := ringMinDist_mono ha ε hr1
    linarith
  · intro htri
    have hmax := dist_perturbed_le_ringMaxDist ha hpos (p := p) (q := q) rfl
    have hmono := ringMaxDist_mono ha ε htri
    linarith

/-- For fixed `a > 0` and `ε ≥ 0`, the upper hop distance `ringMaxDist a ε l` scales linearly
as `Θ(l)` (Section II.B). -/
theorem ringMaxDist_isTheta {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) :
    (fun l : ℕ ↦ ringMaxDist a ε l) =Θ[atTop] fun l : ℕ ↦ (l : ℝ) := by
  refine ⟨IsBigO.of_bound ((Real.sqrt 3 + 2 * ε) * a) ?_,
    IsBigO.of_bound ((Real.sqrt 3 * a)⁻¹) ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hcast : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hnonneg : 0 ≤ ringMaxDist a ε l := by
      rw [ringMaxDist_def]
      positivity
    rw [Real.norm_of_nonneg hnonneg, ringMaxDist_def, Real.norm_of_nonneg (Nat.cast_nonneg l)]
    have h2εa : 0 ≤ 2 * ε * a := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hnonneg : 0 ≤ ringMaxDist a ε l := by
      rw [ringMaxDist_def]
      positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg l), Real.norm_of_nonneg hnonneg, ringMaxDist_def]
    have hpos : 0 < Real.sqrt 3 * a := by positivity
    have hlow : (Real.sqrt 3 * a) * (l : ℝ) ≤ (Real.sqrt 3 * (l : ℝ) + 2 * ε) * a := by
      nlinarith
    calc
      (l : ℝ) = (Real.sqrt 3 * a)⁻¹ * ((Real.sqrt 3 * a) * (l : ℝ)) := by
        rw [inv_mul_cancel_left₀ hpos.ne']
      _ ≤ (Real.sqrt 3 * a)⁻¹ * ((Real.sqrt 3 * (l : ℝ) + 2 * ε) * a) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)

/-- For fixed `a > 0` and `ε ≥ 0`, the lower hop distance `ringMinDist a ε l` scales linearly
as `Θ(l)` (Section II.B). -/
theorem ringMinDist_isTheta {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) :
    (fun l : ℕ ↦ ringMinDist a ε l) =Θ[atTop] fun l : ℕ ↦ (l : ℝ) := by
  let N := max 1 (Nat.ceil (4 * ε))
  refine ⟨IsBigO.of_bound ((3 / 2 : ℝ) * a) ?_, IsBigO.of_bound ((a / 2)⁻¹) ?_⟩
  · filter_upwards [eventually_ge_atTop N] with l hl
    have hN : (Nat.ceil (4 * ε) : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast le_trans (le_max_right 1 _) hl
    have h4ε : 4 * ε ≤ (l : ℝ) := le_trans (Nat.le_ceil _) hN
    have hnonneg : 0 ≤ ringMinDist a ε l := by
      rw [ringMinDist_def]
      nlinarith
    rw [Real.norm_of_nonneg hnonneg, ringMinDist_def, Real.norm_of_nonneg (Nat.cast_nonneg l)]
    nlinarith
  · filter_upwards [eventually_ge_atTop N] with l hl
    have hN : (Nat.ceil (4 * ε) : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast le_trans (le_max_right 1 _) hl
    have h4ε : 4 * ε ≤ (l : ℝ) := le_trans (Nat.le_ceil _) hN
    have hnonneg : 0 ≤ ringMinDist a ε l := by
      rw [ringMinDist_def]
      nlinarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg l), Real.norm_of_nonneg hnonneg, ringMinDist_def]
    have ha2 : 0 < a / 2 := by positivity
    have hlow : (a / 2) * (l : ℝ) ≤ ((3 / 2 : ℝ) * (l : ℝ) - 2 * ε) * a := by
      nlinarith
    calc
      (l : ℝ) = (a / 2)⁻¹ * ((a / 2) * (l : ℝ)) := by
        rw [inv_mul_cancel_left₀ ha2.ne']
      _ ≤ (a / 2)⁻¹ * (((3 / 2 : ℝ) * (l : ℝ) - 2 * ε) * a) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr ha2.le)

/-! ### 2. Physical-Layer Transmission Model (Section II.B, Eqs. (1)–(3)) -/

/-- Received signal power meets threshold `P₀` if and only if distance `d` does not exceed the
maximum communication range `maxCommDistance C P P₀ α = (C * P / P₀)^(1 / α)` (Eqs. (1)–(2)). -/
theorem receivedPower_ge_iff_le_maxCommDistance {C P P₀ α d : ℝ}
    (hC : 0 < C) (hP : 0 < P) (hP₀ : 0 < P₀) (hα : 0 < α) (hd : 0 < d) :
    P₀ ≤ receivedPower C P α d ↔ d ≤ maxCommDistance C P P₀ α := by
  rw [receivedPower_def, maxCommDistance_def, Real.rpow_neg hd.le]
  have hdα : 0 < d ^ α := Real.rpow_pos_of_pos hd α
  have hbase : 0 < C * P / P₀ := by positivity
  rw [le_mul_inv_iff₀ hdα, mul_comm P₀, ← le_div_iff₀ hP₀]
  rw [← Real.rpow_le_rpow_iff hd.le (Real.rpow_nonneg hbase.le _) hα]
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα.ne', Real.rpow_one]

/-- Transmitting at `minRequiredPower P₀ dMax α C` yields received power `P₀` at distance `dMax`
(Eq. (3)). -/
theorem receivedPower_minRequiredPower {C P₀ dMax α : ℝ}
    (hC : 0 < C) (hdMax : 0 < dMax) :
    receivedPower C (minRequiredPower P₀ dMax α C) α dMax = P₀ := by
  rw [receivedPower_def, minRequiredPower_def]
  calc
    C * (P₀ * dMax ^ α / C) * dMax ^ (-α)
      = P₀ * (dMax ^ α * dMax ^ (-α)) := by
        rw [mul_div_cancel₀ _ hC.ne']
        ring
    _ = P₀ * dMax ^ (α + -α) := by rw [← Real.rpow_add hdMax]
    _ = P₀ := by simp

/-- Minimum required transmit power to reach the `r`-th outer ring scales as `Θ(r^α)`
(Eq. (3)). -/
theorem minRequiredPower_ringMaxDist_isTheta {P₀ C a ε α : ℝ}
    (hP₀ : 0 < P₀) (hC : 0 < C) (ha : 0 < a) (hε : 0 ≤ ε) :
    (fun r : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε r) α C) =Θ[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ α := by
  have heq : (fun r : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε r) α C) =
      fun r : ℕ ↦ (P₀ / C) * (ringMaxDist a ε r) ^ α := by
    ext r
    rw [minRequiredPower_def]
    ring
  rw [heq]
  refine (isTheta_const_mul_left (by positivity)).mpr ?_
  refine (ringMaxDist_isTheta ha hε).rpow ?_ ?_
  · exact Eventually.of_forall fun k ↦ by dsimp only; rw [ringMaxDist_def]; positivity
  · exact Eventually.of_forall fun k ↦ Nat.cast_nonneg k

/-- In the Short-Hop regime `r(n) = Θ(1)`, minimum required transmit power scales as `Θ(1)`
(Eq. (5)). -/
theorem minRequiredPower_sh_isTheta {P₀ C a ε α : ℝ}
    (hP₀ : 0 < P₀) (hC : 0 < C) (ha : 0 < a) (hε : 0 ≤ ε)
    {r : ℕ → ℕ} (hr : (fun n : ℕ ↦ (r n : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    (fun n : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε (r n)) α C) =Θ[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
  obtain ⟨c₁, hc₁, hlow⟩ := hr.symm.isBigO.exists_pos
  obtain ⟨c₂, hc₂, hhigh⟩ := hr.isBigO.exists_pos
  have hring : (fun n : ℕ ↦ ringMaxDist a ε (r n)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine ⟨IsBigO.of_bound ((Real.sqrt 3 * c₂ + 2 * ε) * a) ?_,
      IsBigO.of_bound ((Real.sqrt 3 * a)⁻¹ * c₁) ?_⟩
    · filter_upwards [hhigh.bound] with n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hn
      have hnonneg : 0 ≤ ringMaxDist a ε (r n) := by rw [ringMaxDist_def]; positivity
      rw [Real.norm_of_nonneg hnonneg, ringMaxDist_def, Real.norm_of_nonneg zero_le_one, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ Real.sqrt 3 * a)
      linarith
    · filter_upwards [hlow.bound] with n hn
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
      have hnonneg : 0 ≤ ringMaxDist a ε (r n) := by rw [ringMaxDist_def]; positivity
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hnonneg, ringMaxDist_def]
      have hpos : 0 < Real.sqrt 3 * a := by positivity
      have h2εa : 0 ≤ 2 * ε * a := by positivity
      have hstep : Real.sqrt 3 * a ≤ ((Real.sqrt 3 * (r n : ℝ) + 2 * ε) * a) * c₁ := by
        have hmul := mul_le_mul_of_nonneg_left hn hpos.le
        nlinarith
      calc
        (1 : ℝ) = (Real.sqrt 3 * a)⁻¹ * (Real.sqrt 3 * a) := by
          rw [inv_mul_cancel₀ hpos.ne']
        _ ≤ (Real.sqrt 3 * a)⁻¹ * (((Real.sqrt 3 * (r n : ℝ) + 2 * ε) * a) * c₁) :=
          mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
        _ = ((Real.sqrt 3 * a)⁻¹ * c₁) * ((Real.sqrt 3 * (r n : ℝ) + 2 * ε) * a) := by ring
  have hrpow := hring.rpow (r := α)
    (Eventually.of_forall fun n ↦ by rw [ringMaxDist_def]; positivity)
    (Eventually.of_forall fun _ ↦ zero_le_one)
  have heq : (fun n : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε (r n)) α C) =
      fun n : ℕ ↦ (P₀ / C) * (ringMaxDist a ε (r n)) ^ α := by
    ext n
    rw [minRequiredPower_def]
    ring
  rw [heq]
  refine (isTheta_const_mul_left (by positivity)).mpr ?_
  simpa only [Real.one_rpow] using hrpow

/-- In the Long-Hop regime `r(n) = Θ(√n)`, minimum required transmit power scales as `Θ(n^(α/2))`
(Eq. (5)). -/
theorem minRequiredPower_lh_isTheta {P₀ C a ε α : ℝ}
    (hP₀ : 0 < P₀) (hC : 0 < C) (ha : 0 < a) (hε : 0 ≤ ε)
    {r : ℕ → ℕ} (hr : (fun n : ℕ ↦ (r n : ℝ)) =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ)) :
    (fun n : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε (r n)) α C) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (α / 2) := by
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr_tendsto : Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop atTop := by
    have hnorm : Tendsto (norm ∘ fun n : ℕ ↦ (r n : ℝ)) atTop atTop :=
      hr.tendsto_norm_atTop_iff.mpr <|
        hsqrt_tendsto.congr fun n ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm
    exact hnorm.congr fun n ↦ Real.norm_of_nonneg (Nat.cast_nonneg _)
  have hring_r : (fun n : ℕ ↦ ringMaxDist a ε (r n)) =Θ[atTop] fun n : ℕ ↦ (r n : ℝ) := by
    refine ⟨IsBigO.of_bound ((Real.sqrt 3 + 2 * ε) * a) ?_,
      IsBigO.of_bound ((Real.sqrt 3 * a)⁻¹) ?_⟩
    · filter_upwards [hr_tendsto.eventually_ge_atTop 1] with n hn
      have hnonneg : 0 ≤ ringMaxDist a ε (r n) := by rw [ringMaxDist_def]; positivity
      rw [Real.norm_of_nonneg hnonneg, ringMaxDist_def, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have h2εa : 0 ≤ 2 * ε * a := by positivity
      nlinarith
    · filter_upwards [hr_tendsto.eventually_ge_atTop 1] with n hn
      have hnonneg : 0 ≤ ringMaxDist a ε (r n) := by rw [ringMaxDist_def]; positivity
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg, ringMaxDist_def]
      have hpos : 0 < Real.sqrt 3 * a := by positivity
      have hlow : (Real.sqrt 3 * a) * (r n : ℝ) ≤ (Real.sqrt 3 * (r n : ℝ) + 2 * ε) * a := by
        nlinarith
      calc
        (r n : ℝ) = (Real.sqrt 3 * a)⁻¹ * ((Real.sqrt 3 * a) * (r n : ℝ)) := by
          rw [inv_mul_cancel_left₀ hpos.ne']
        _ ≤ (Real.sqrt 3 * a)⁻¹ * ((Real.sqrt 3 * (r n : ℝ) + 2 * ε) * a) :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)
  have hrpow := (hring_r.trans hr).rpow (r := α)
    (Eventually.of_forall fun n ↦ by rw [ringMaxDist_def]; positivity)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
  have hsqrt_rpow : (fun n : ℕ ↦ (Real.sqrt (n : ℝ)) ^ α) = fun n : ℕ ↦ (n : ℝ) ^ (α / 2) := by
    ext n
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  rw [hsqrt_rpow] at hrpow
  have heq : (fun n : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε (r n)) α C) =
      fun n : ℕ ↦ (P₀ / C) * (ringMaxDist a ε (r n)) ^ α := by
    ext n
    rw [minRequiredPower_def]
    ring
  rw [heq]
  exact (isTheta_const_mul_left (by positivity)).mpr hrpow

/-! ### 3. Single-Tier Throughput Components & Theorem 1 (Section II.C, Eqs. (4)–(10)) -/

/-- Shannon link rate `W * log₂(1 + γ)` is monotone in SINR `γ` on `(-1, ∞)` for `W ≥ 0`
(Eq. (4)). -/
theorem shannonLinkRate_mono {W γ₁ γ₂ : ℝ} (hW : 0 ≤ W) (hγ₁ : -1 < γ₁) (hγ : γ₁ ≤ γ₂) :
    shannonLinkRate W γ₁ ≤ shannonLinkRate W γ₂ := by
  rw [shannonLinkRate_def, shannonLinkRate_def]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) hW

/-- When SINR is eventually bounded between positive constants `γ_min` and `γ_max`, the Shannon
link rate scales as `Θ(W)` (Eq. (7)). -/
theorem shannonLinkRate_isTheta {W γ_min γ_max : ℝ} (hW : 0 < W) (hγ_min : 0 < γ_min)
    {γ : ℕ → ℝ} (hγ : ∀ᶠ n in atTop, γ_min ≤ γ n ∧ γ n ≤ γ_max) :
    (fun n : ℕ ↦ shannonLinkRate W (γ n)) =Θ[atTop] fun _ : ℕ ↦ W := by
  have hlow_pos : 0 < shannonLinkRate W γ_min := by
    rw [shannonLinkRate_def]
    exact mul_pos hW (Real.logb_pos (by norm_num) (by linarith))
  have hhigh_pos : 0 < shannonLinkRate W γ_max :=
    lt_of_lt_of_le hlow_pos (shannonLinkRate_mono hW.le (by linarith)
      (by obtain ⟨n, hn1, hn2⟩ := hγ.exists; exact le_trans hn1 hn2))
  refine ⟨IsBigO.of_bound (shannonLinkRate W γ_max / W) ?_,
    IsBigO.of_bound (W / shannonLinkRate W γ_min) ?_⟩
  · filter_upwards [hγ] with n ⟨hn1, hn2⟩
    have h1 : shannonLinkRate W γ_min ≤ shannonLinkRate W (γ n) :=
      shannonLinkRate_mono hW.le (by linarith) hn1
    have h2 : shannonLinkRate W (γ n) ≤ shannonLinkRate W γ_max :=
      shannonLinkRate_mono hW.le (by linarith) hn2
    rw [Real.norm_of_nonneg (le_trans hlow_pos.le h1), Real.norm_of_nonneg hW.le,
      div_mul_cancel₀ _ hW.ne']
    exact h2
  · filter_upwards [hγ] with n ⟨hn1, _⟩
    have h1 : shannonLinkRate W γ_min ≤ shannonLinkRate W (γ n) :=
      shannonLinkRate_mono hW.le (by linarith) hn1
    rw [Real.norm_of_nonneg hW.le, Real.norm_of_nonneg (le_trans hlow_pos.le h1)]
    calc
      W = (W / shannonLinkRate W γ_min) * shannonLinkRate W γ_min := by
        rw [div_mul_cancel₀ _ hlow_pos.ne']
      _ ≤ (W / shannonLinkRate W γ_min) * shannonLinkRate W (γ n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The interfering cell count `3 * r * (r + 1)` scales quadratically as `Θ(r^2)`
(Eq. (8)). -/
theorem interferingCells_isTheta_sq :
    (fun r : ℕ ↦ ((3 * r * (r + 1) : ℕ) : ℝ)) =Θ[atTop] fun r : ℕ ↦ (r : ℝ) ^ (2 : ℝ) := by
  refine ⟨IsBigO.of_bound 6 ?_, IsBigO.of_bound (1 / 3 : ℝ) ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hcast : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    push_cast
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_two]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hcast : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    push_cast
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_two]
    nlinarith

/-- In the Short-Hop regime `r(n) = Θ(1)`, both `Δc(n)` and `1 + Δc(n)` scale as `Θ(1)`
(Eq. (8)). -/
theorem interferingCells_sh_isTheta {r : ℕ → ℕ}
    (hr : (fun n : ℕ ↦ (r n : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    (fun n : ℕ ↦ ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
    (fun n : ℕ ↦ 1 + ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨c₂, hc₂, hhigh⟩ := hr.isBigO.exists_pos
  have hΔ : (fun n : ℕ ↦ ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine ⟨IsBigO.of_bound (3 * c₂ * (c₂ + 1)) ?_, IsBigO.of_bound 1 ?_⟩
    · filter_upwards [hhigh.bound] with n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hn
      push_cast
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, mul_one]
      have h0 : (0 : ℝ) ≤ (r n : ℝ) := Nat.cast_nonneg _
      nlinarith
    · filter_upwards [hr.eq_zero_iff] with n hiff
      have hr0 : (r n : ℝ) ≠ 0 := fun h ↦ one_ne_zero (hiff.mp h)
      have hr1 : (1 : ℝ) ≤ (r n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hr0))
      push_cast
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity), one_mul]
      nlinarith
  have h1Δ : (fun n : ℕ ↦ 1 + ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    obtain ⟨c₃, hc₃, hhigh₃⟩ := hΔ.isBigO.exists_pos
    refine ⟨IsBigO.of_bound (1 + c₃) ?_, IsBigO.of_bound 1 ?_⟩
    · filter_upwards [hhigh₃.bound] with n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hn
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, mul_one]
      linarith
    · filter_upwards with n
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity), one_mul]
      linarith [Nat.cast_nonneg (α := ℝ) (3 * r n * (r n + 1))]
  exact ⟨hΔ, h1Δ⟩

/-- In the Long-Hop regime `r(n) = Θ(√n)`, both `Δc(n)` and `1 + Δc(n)` scale as `Θ(n)`
(Eq. (8)). -/
theorem interferingCells_lh_isTheta {r : ℕ → ℕ}
    (hr : (fun n : ℕ ↦ (r n : ℝ)) =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ)) :
    (fun n : ℕ ↦ ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
    (fun n : ℕ ↦ 1 + ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hsq : (fun n : ℕ ↦ (r n : ℝ) ^ 2) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) := by
    have h2 := hr.pow 2
    have hsqrt2 : (fun n : ℕ ↦ Real.sqrt (n : ℝ) ^ 2) = fun n : ℕ ↦ (n : ℝ) := by
      ext n
      exact Real.sq_sqrt (Nat.cast_nonneg n)
    rwa [hsqrt2] at h2
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr_tendsto : Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop atTop := by
    have hnorm : Tendsto (norm ∘ fun n : ℕ ↦ (r n : ℝ)) atTop atTop :=
      hr.tendsto_norm_atTop_iff.mpr <| by
        simpa [Function.comp_def, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hsqrt_tendsto
    simpa [Function.comp_def, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hnorm
  have hΔ_sq :
      (fun n : ℕ ↦ ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] fun n : ℕ ↦ (r n : ℝ) ^ 2 := by
    refine ⟨IsBigO.of_bound 6 ?_, IsBigO.of_bound (1 / 3 : ℝ) ?_⟩
    · filter_upwards [hr_tendsto.eventually_ge_atTop 1] with n hn
      push_cast
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith
    · filter_upwards [hr_tendsto.eventually_ge_atTop 1] with n hn
      push_cast
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
      nlinarith
  have hΔ : (fun n : ℕ ↦ ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) :=
    hΔ_sq.trans hsq
  have h1Δ : (fun n : ℕ ↦ 1 + ((3 * r n * (r n + 1) : ℕ) : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) := by
    obtain ⟨c₂, hc₂, hhigh⟩ := hΔ.isBigO.exists_pos
    obtain ⟨c₁, hc₁, hlow⟩ := hΔ.symm.isBigO.exists_pos
    refine ⟨IsBigO.of_bound (1 + c₂) ?_, IsBigO.of_bound c₁ ?_⟩
    · filter_upwards [eventually_ge_atTop 1, hhigh.bound] with n hn1 hn2
      have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn2
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      nlinarith
    · filter_upwards [hlow.bound] with n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (3 * r n * (r n + 1))]
  exact ⟨hΔ, h1Δ⟩

/-- Multiplicative Chernoff upper-tail bound for node relay load `Z_i = ∑_{j=1}^n X_j` with
independent `[0, 1]`-valued flow indicators `X_j` and mean `μ = 𝔼[Z_i] ≥ 6 log n` (`n ≥ 2`):
setting `δ = √(6 log n / μ)`, we have `0 ≤ δ ≤ 1` and
`ℙ(Z_i ≥ (1 + δ) μ) ≤ n^(-2)` (Section II.C.3, Eq. (9)). -/
theorem chernoff_relayLoad_upperTail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X P)
    (hX : ∀ j : Fin n, AEMeasurable (X j) P)
    (h01 : ∀ j : Fin n, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ : 6 * Real.log (n : ℝ) ≤ ∑ j : Fin n, ∫ ω, X j ω ∂P) :
    let μ := ∑ j : Fin n, ∫ ω, X j ω ∂P
    let δ := Real.sqrt (6 * Real.log (n : ℝ) / μ)
    0 ≤ δ ∧ δ ≤ 1 ∧ P.real {ω | (1 + δ) * μ ≤ ∑ j : Fin n, X j ω} ≤ (n : ℝ) ^ (-2 : ℝ) := by
  dsimp only
  set μ := ∑ j : Fin n, ∫ ω, X j ω ∂P
  set δ := Real.sqrt (6 * Real.log (n : ℝ) / μ)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hμ_pos : 0 < μ := by linarith
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hratio_le : 6 * Real.log (n : ℝ) / μ ≤ 1 := (div_le_one hμ_pos).mpr hμ
  have hδ1 : δ ≤ 1 := by
    calc
      δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hratio_le
      _ = 1 := Real.sqrt_one
  have hchernoff := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three
    (s := Finset.univ) (fun j _ ↦ hX j) (fun j _ ↦ h01 j) hδ0 hδ1
  have hδ_sq : δ ^ 2 = 6 * Real.log (n : ℝ) / μ := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-μ * δ ^ 2 / 3) = (n : ℝ) ^ (-2 : ℝ) := by
    rw [hδ_sq, Real.rpow_def_of_pos hn_pos]
    congr 1
    field_simp [hμ_pos.ne']
    ring
  rw [hexp] at hchernoff
  exact ⟨hδ0, hδ1, hchernoff⟩

/-- Under the Short-Hop scaling `𝔼[Z_i] = μ(n) = Θ(√n)`, the Chernoff relay-load upper bound
`Z^{(U,SH)} = (1 + √(6 log n / μ(n))) * μ(n)` scales as `Θ(√n)` (Eq. (9)). -/
theorem relayLoadBound_sh_isTheta {μ : ℕ → ℝ}
    (hμ : μ =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ)) :
    (fun n : ℕ ↦ (1 + Real.sqrt (6 * Real.log (n : ℝ) / μ n)) * μ n) =Θ[atTop]
      fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC, hhigh⟩ := hμ.symm.isBigO.exists_pos
  have hlog_o : Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_bound : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ 1 * ‖((n : ℝ) ^ (1 / 2 : ℝ))‖ :=
    tendsto_natCast_atTop_atTop.eventually (hlog_o.def zero_lt_one)
  have hlog_ev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    filter_upwards [hlog_bound, eventually_ge_atTop 1] with n hn hn1
    have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hcast),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow] at hn
    exact hn
  have hfactor :
      (fun n : ℕ ↦ 1 + Real.sqrt (6 * Real.log (n : ℝ) / μ n)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine ⟨IsBigO.of_bound (1 + Real.sqrt (6 * C)) ?_, IsBigO.of_bound 1 ?_⟩
    · filter_upwards [eventually_ge_atTop 1, hhigh.bound, hlog_ev] with n hn1 hμn hlogn
      have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [Real.norm_of_nonneg hsqrt_pos.le] at hμn
      have hCμ_pos : 0 < C * ‖μ n‖ := lt_of_lt_of_le hsqrt_pos hμn
      have hμ_norm_pos : 0 < ‖μ n‖ := pos_of_mul_pos_right hCμ_pos hC.le
      have hratio : 6 * Real.log (n : ℝ) / μ n ≤ 6 * C := by
        calc
          6 * Real.log (n : ℝ) / μ n ≤ |6 * Real.log (n : ℝ) / μ n| := le_abs_self _
          _ = 6 * Real.log (n : ℝ) / ‖μ n‖ := by
            rw [abs_div, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hcast)),
              Real.norm_eq_abs]
          _ ≤ 6 * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) / C) := by
            refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
            exact (div_le_iff₀ hC).mpr (by linarith)
          _ = 6 * C := by field_simp [hsqrt_pos.ne', hC.ne']
      have hnonneg : 0 ≤ 1 + Real.sqrt (6 * Real.log (n : ℝ) / μ n) := by positivity
      rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg zero_le_one, mul_one]
      exact add_le_add_right (Real.sqrt_le_sqrt hratio) 1
    · filter_upwards with n
      have hnonneg : 0 ≤ 1 + Real.sqrt (6 * Real.log (n : ℝ) / μ n) := by positivity
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hnonneg, one_mul]
      linarith [Real.sqrt_nonneg (6 * Real.log (n : ℝ) / μ n)]
  simpa only [one_mul] using hfactor.mul hμ

/-- **Theorem 1 (Short-Hop regime)**: for a single-tier hexagonal
mesh network with link rate `R_L(n) = Θ(W)`, Short-Hop range `r(n) = Θ(1)`, interfering cell count
`Δc(n) = 3 * r(n) * (r(n) + 1)`, and relay-flow bound `Z_U(n) = Θ(√n)`, the achievable per-node
throughput scales as `R(n) = Θ(W / √n)`. -/
theorem thm_singleTier_throughput_sh {W : ℝ} {R_L Z_U : ℕ → ℝ} {r : ℕ → ℕ}
    (hR : R_L =Θ[atTop] fun _ : ℕ ↦ W)
    (hr : (fun n : ℕ ↦ (r n : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ))
    (hZ : Z_U =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ)) :
    (fun n : ℕ ↦ singleTierThroughput (R_L n) (3 * r n * (r n + 1)) (Z_U n)) =Θ[atTop]
      fun n : ℕ ↦ W / Real.sqrt (n : ℝ) := by
  have h1Δ := (interferingCells_sh_isTheta hr).2
  have hprod := h1Δ.mul hZ
  have hdiv := hR.div hprod
  have heq_lhs : (fun n : ℕ ↦ singleTierThroughput (R_L n) (3 * r n * (r n + 1)) (Z_U n)) =
      fun n : ℕ ↦ R_L n / ((1 + ((3 * r n * (r n + 1) : ℕ) : ℝ)) * Z_U n) := by
    ext n
    rw [singleTierThroughput_def]
  have heq_rhs : (fun n : ℕ ↦ W / ((1 : ℝ) * Real.sqrt (n : ℝ))) =
      fun n : ℕ ↦ W / Real.sqrt (n : ℝ) := by
    ext n
    rw [one_mul]
  rw [heq_lhs, ← heq_rhs]
  exact hdiv

/-- **Theorem 1 (Long-Hop regime)**: for a single-tier hexagonal
mesh network with link rate `R_L(n) = Θ(W)`, Long-Hop range `r(n) = Θ(√n)`, interfering cell
count `Δc(n) = 3 * r(n) * (r(n) + 1)`, and relay-flow bound `Z_U(n) = Θ(1)`, the achievable
per-node throughput scales as `R(n) = Θ(W / n)`. -/
theorem thm_singleTier_throughput_lh {W : ℝ} {R_L Z_U : ℕ → ℝ} {r : ℕ → ℕ}
    (hR : R_L =Θ[atTop] fun _ : ℕ ↦ W)
    (hr : (fun n : ℕ ↦ (r n : ℝ)) =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ))
    (hZ : Z_U =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    (fun n : ℕ ↦ singleTierThroughput (R_L n) (3 * r n * (r n + 1)) (Z_U n)) =Θ[atTop]
      fun n : ℕ ↦ W / (n : ℝ) := by
  have h1Δ := (interferingCells_lh_isTheta hr).2
  have hprod := h1Δ.mul hZ
  have hdiv := hR.div hprod
  have heq_lhs : (fun n : ℕ ↦ singleTierThroughput (R_L n) (3 * r n * (r n + 1)) (Z_U n)) =
      fun n : ℕ ↦ R_L n / ((1 + ((3 * r n * (r n + 1) : ℕ) : ℝ)) * Z_U n) := by
    ext n
    rw [singleTierThroughput_def]
  have heq_rhs : (fun n : ℕ ↦ W / ((n : ℝ) * (1 : ℝ))) =
      fun n : ℕ ↦ W / (n : ℝ) := by
    ext n
    rw [mul_one]
  rw [heq_lhs, ← heq_rhs]
  exact hdiv

/-- **Theorem 1 (Unified regular and `ε`-perturbed hexagonal mesh statement)**: for both regular
(`IsRegularPlacement a pos`) and
`ε`-perturbed (`IsPerturbedPlacement a ε pos`) hexagonal mesh networks (`0 < a`, `0 ≤ ε`),
inter-node distances at hop `l` obey `‖pos p - pos q‖ ≤ ringMaxDist a ε l`, transmit powers
scale as `Θ(1)` (SH) and `Θ(n^(α/2))` (LH), and achievable per-node throughputs using the exact
interfering cell count `((hexCellNetwork (r n)).erase 0).card` scale as `Θ(W / √n)` (SH) and
`Θ(W / n)` (LH). -/
theorem thm_singleTier_perturbed_and_regular {a ε P₀ C α W : ℝ}
    (ha : 0 < a) (hε : 0 ≤ ε) (hP₀ : 0 < P₀) (hC : 0 < C)
    {pos : ℤ × ℤ → ℂ} (hpos : IsPerturbedPlacement a ε pos)
    {R_L Z_sh Z_lh : ℕ → ℝ} {r_sh r_lh : ℕ → ℕ}
    (hR : R_L =Θ[atTop] fun _ : ℕ ↦ W)
    (hr_sh : (fun n : ℕ ↦ (r_sh n : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ))
    (hZ_sh : Z_sh =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ))
    (hr_lh : (fun n : ℕ ↦ (r_lh n : ℝ)) =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ))
    (hZ_lh : Z_lh =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    (∀ {pos₀ : ℤ × ℤ → ℂ}, IsRegularPlacement a pos₀ → IsPerturbedPlacement a 0 pos₀) ∧
    (∀ {p q : ℤ × ℤ} {l : ℕ}, triangularDist p q = l → ‖pos p - pos q‖ ≤ ringMaxDist a ε l) ∧
    ((fun n : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε (r_sh n)) α C) =Θ[atTop]
      fun _ : ℕ ↦ (1 : ℝ)) ∧
    ((fun n : ℕ ↦ minRequiredPower P₀ (ringMaxDist a ε (r_lh n)) α C) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (α / 2)) ∧
    ((fun n : ℕ ↦ singleTierThroughput (R_L n) ((hexCellNetwork (r_sh n)).erase 0).card (Z_sh n))
      =Θ[atTop] fun n : ℕ ↦ W / Real.sqrt (n : ℝ)) ∧
    ((fun n : ℕ ↦ singleTierThroughput (R_L n) ((hexCellNetwork (r_lh n)).erase 0).card (Z_lh n))
      =Θ[atTop] fun n : ℕ ↦ W / (n : ℝ)) := by
  refine ⟨fun hreg ↦ isRegularPlacement_isPerturbedPlacement hreg,
    fun hl ↦ dist_perturbed_le_ringMaxDist ha.le hpos hl,
    minRequiredPower_sh_isTheta hP₀ hC ha hε hr_sh,
    minRequiredPower_lh_isTheta hP₀ hC ha hε hr_lh, ?_, ?_⟩
  · simpa only [card_interferingCells] using thm_singleTier_throughput_sh hR hr_sh hZ_sh
  · simpa only [card_interferingCells] using thm_singleTier_throughput_lh hR hr_lh hZ_lh

/-! ### 4. Link-Sharing vs. Interference Trade-Off (Section II.D) -/

/-- **Link-sharing vs. interference trade-off (Section II.D)**: increasing transmission range from
Short-Hop (`r_sh = Θ(1)`) to Long-Hop (`r_lh = Θ(√n)`) reduces per-node relay load from
`Z_sh = Θ(√n)` to `Z_lh = Θ(1)`, at the cost of increasing interfering cells from `Δc_sh = Θ(1)`
to `Δc_lh = Θ(n)`, yielding throughput `Θ(W / √n)` under SH versus `Θ(W / n)` under LH. -/
theorem singleTier_linkSharing_vs_interference_tradeoff {W : ℝ}
    {R_L μ_sh Z_lh : ℕ → ℝ} {r_sh r_lh : ℕ → ℕ}
    (hR : R_L =Θ[atTop] fun _ : ℕ ↦ W)
    (hr_sh : (fun n : ℕ ↦ (r_sh n : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ))
    (hμ_sh : μ_sh =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ))
    (hr_lh : (fun n : ℕ ↦ (r_lh n : ℝ)) =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ))
    (hZ_lh : Z_lh =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    let Z_sh := fun n : ℕ ↦ (1 + Real.sqrt (6 * Real.log (n : ℝ) / μ_sh n)) * μ_sh n
    ((fun n : ℕ ↦ (((hexCellNetwork (r_sh n)).erase 0).card : ℝ)) =Θ[atTop]
      fun _ : ℕ ↦ (1 : ℝ)) ∧
    (Z_sh =Θ[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ)) ∧
    ((fun n : ℕ ↦ singleTierThroughput (R_L n) ((hexCellNetwork (r_sh n)).erase 0).card (Z_sh n))
      =Θ[atTop] fun n : ℕ ↦ W / Real.sqrt (n : ℝ)) ∧
    ((fun n : ℕ ↦ (((hexCellNetwork (r_lh n)).erase 0).card : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ)) ∧
    (Z_lh =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
    ((fun n : ℕ ↦ singleTierThroughput (R_L n) ((hexCellNetwork (r_lh n)).erase 0).card (Z_lh n))
      =Θ[atTop] fun n : ℕ ↦ W / (n : ℝ)) := by
  dsimp only
  have hZ_sh := relayLoadBound_sh_isTheta hμ_sh
  refine ⟨?_, hZ_sh, ?_, ?_, hZ_lh, ?_⟩
  · simpa only [card_interferingCells] using (interferingCells_sh_isTheta hr_sh).1
  · simpa only [card_interferingCells] using thm_singleTier_throughput_sh hR hr_sh hZ_sh
  · simpa only [card_interferingCells] using (interferingCells_lh_isTheta hr_lh).1
  · simpa only [card_interferingCells] using thm_singleTier_throughput_lh hR hr_lh hZ_lh

end Papers.arxiv_2310_20227
