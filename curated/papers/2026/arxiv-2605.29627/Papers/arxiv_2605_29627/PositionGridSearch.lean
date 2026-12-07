module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29627.SignalAndProblem
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Grid Search for Pinching-Antenna Positions

This module formalizes the Gauss-Seidel one-dimensional discrete grid search algorithm for
pinching-antenna (PA) position optimization from Section III-C1 (Algorithm 3) of Li, Sun, Hou,
Li, Liu, and Nallanathan (*Rate Maximization for Multi-Waveguide PASS: A Hierarchical User
Scheduling and Joint Optimization Framework*, `arXiv:2605.29627v1`).

## Main declarations

- `paGridPoint`, `paGridPoint_mem_Ioo`, `paGridPoint_strictMono`: Midpoint grid discretization of
  a waveguide of length `D` into `G` subintervals.
- `litGridLastPoint`, `erratum4_literal_grid_endpoint_exceeds_D`: Counterexample showing that the
  literal last entry `(2G - 1)D / G` in the candidate set expression exceeds `D` for all `G \ge 2`
  and differs from the midpoint `D / 2` at `G = 1`.
- `paFeasibleLower`, `paFeasibleUpper`, `isSeqPositions_update_iff`: Exact interval
  characterization of single-coordinate updates preserving sequential PA placement (`C1`).
- `feasibleGridIndices`, `paUpdate`, `pa1DStep`, `paSweep`: Feasible candidate index set
  `\mathbb{I}_{m,n}`, single-PA 1D grid update, and full lexicographic sweep (Algorithm 3).
- `isJointFeasible_paSweep`, `jointSumRate_paSweep_ge`,
  `paSweep_converges_finite_steps`: Preservation of joint feasibility (`C1`, `C2`, `C3`, and
  scheduling constraints), monotonic ascent of the sum rate, and finite-step termination at a
  coordinatewise discrete local optimum within `(G + 1)^{M N}` sweeps.

## Source correspondence (`arXiv:2605.29627v1`)

- Subproblems `(37)`–`(38)`: coordinatewise update
  `paUpdate` and objective `jointSumRate`.
- Discretization `(39)`–`(40)`: `paGridPoint` and
  `feasibleGridIndices`.
- Algorithm 3: `pa1DStep`, `paSweep`, and `paSweep_converges_finite_steps`.

## Formalization Notes

In Eq. `(39)` of `arXiv:2605.29627v1`, the final element of the candidate
grid `\mathbb{L}_m` is written `\frac{(2G - 1)D}{G}`, omitting the factor of `2` in the
denominator. As proved in `erratum4_literal_grid_endpoint_exceeds_D`, for any `D > 0` and
`G \ge 2` this value strictly exceeds the waveguide length `D` (violating `x_{m,N} \le D`),
whereas Eq. `(40)` gives the true subinterval midpoint `\frac{(2G - 1)D}{2G}`.
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

/-! ### Waveguide Grid Discretization & Endpoint Erratum -/

/-- Midpoint `\frac{(2i + 1) D}{2 G}` of the `i`-th uniform subinterval (for `0`-indexed
`i : Fin G`) partitioning `[0, D]` into `G` intervals. -/
noncomputable def paGridPoint (D : ℝ) (G : ℕ) (i : Fin G) : ℝ :=
  ((2 * (i.val : ℝ) + 1) * D) / (2 * (G : ℝ))

/-- Definitional unfolding lemma for `paGridPoint`. -/
theorem paGridPoint_def (D : ℝ) (G : ℕ) (i : Fin G) :
    paGridPoint D G i = ((2 * (i.val : ℝ) + 1) * D) / (2 * (G : ℝ)) := rfl

/-- Every grid midpoint lies strictly in `(0, D)` when `0 < D` and `0 < G`. -/
theorem paGridPoint_mem_Ioo {D : ℝ} (hD : 0 < D) {G : ℕ} (hG : 0 < G) (i : Fin G) :
    paGridPoint D G i ∈ Set.Ioo 0 D := by
  rw [paGridPoint_def, Set.mem_Ioo]
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hi_nonneg : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hi_le : (i.val : ℝ) + 1 ≤ G := by
    have hlt : i.val + 1 ≤ G := i.isLt
    exact_mod_cast hlt
  refine ⟨div_pos (mul_pos (by linarith) hD) (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Grid midpoints are strictly increasing in the interval index `i : Fin G` when `0 < D`. -/
theorem paGridPoint_strictMono {D : ℝ} (hD : 0 < D) (G : ℕ) :
    StrictMono (paGridPoint D G) := by
  intro i j hij
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  rw [paGridPoint_def, paGridPoint_def, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Literal last element `\frac{(2G - 1) D}{G}` written in the source preprint's expression for
`\mathbb{L}_m`. -/
noncomputable def litGridLastPoint (D : ℝ) (G : ℕ) : ℝ :=
  (2 * (G : ℝ) - 1) * D / (G : ℝ)

/-- Definitional unfolding lemma for `litGridLastPoint`. -/
theorem litGridLastPoint_def (D : ℝ) (G : ℕ) :
    litGridLastPoint D G = (2 * (G : ℝ) - 1) * D / (G : ℝ) := rfl

/-- Counterexample showing that the literal last grid endpoint `(2G - 1) D / G` violates the
waveguide bound `x \le D` for every `G \ge 2` (and equals `D` rather than `D / 2` at `G = 1`),
whereas the repaired midpoint `(2G - 1) D / (2G)` always lies in `(0, D)`. -/
theorem erratum4_literal_grid_endpoint_exceeds_D :
    (∀ (D : ℝ), 0 < D → ∀ G : ℕ, ∀ hG : 2 ≤ G,
      D < litGridLastPoint D G ∧
        paGridPoint D G ⟨G - 1, by omega⟩ ∈ Set.Ioo 0 D) ∧
    (∀ (D : ℝ), 0 < D →
      litGridLastPoint D 1 = D ∧
        paGridPoint D 1 ⟨0, Nat.one_pos⟩ = D / 2 ∧
        litGridLastPoint D 1 ≠ paGridPoint D 1 ⟨0, Nat.one_pos⟩) ∧
    benchmarkPassGeometry.D < litGridLastPoint benchmarkPassGeometry.D 10000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro D hD G hG
    have hGpos : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
    have hGge2 : (2 : ℝ) ≤ G := by exact_mod_cast hG
    refine ⟨?_, paGridPoint_mem_Ioo hD (by omega) ⟨G - 1, by omega⟩⟩
    rw [litGridLastPoint_def, lt_div_iff₀ hGpos]
    nlinarith
  · intro D hD
    have h1 : litGridLastPoint D 1 = D := by
      rw [litGridLastPoint_def]; norm_num
    have h2 : paGridPoint D 1 ⟨0, Nat.one_pos⟩ = D / 2 := by
      rw [paGridPoint_def]; simp
    exact ⟨h1, h2, by rw [h1, h2]; linarith⟩
  · have hD : benchmarkPassGeometry.D = 10 := rfl
    rw [litGridLastPoint_def, hD]
    norm_num

/-! ### Coordinatewise Sequential Placement Interval (`C1`) -/

/-- Lower endpoint of the feasible deployment interval for the `n`-th PA on a waveguide with
coupling lengths `L` and sibling positions `x`. -/
def paFeasibleLower {N : ℕ} (L : Fin N → ℝ) (x : Fin N → ℝ) (n : Fin N) : ℝ :=
  if n.val = 0 then L n
  else x ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.val 1) n.isLt⟩ + L n

/-- Upper endpoint of the feasible deployment interval for the `n`-th PA on a waveguide of length
`D` with coupling lengths `L` and sibling positions `x`. -/
def paFeasibleUpper {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ) (n : Fin N) : ℝ :=
  if h : n.val + 1 < N then x ⟨n.val + 1, h⟩ - L ⟨n.val + 1, h⟩ else D

/-- Under `IsSeqPositions N L D x`, every coordinate `x n` lies in
`[paFeasibleLower L x n, paFeasibleUpper L D x n]`. -/
theorem mem_Icc_feasibleInterval_of_isSeqPositions {N : ℕ} (L : Fin N → ℝ) (D : ℝ)
    (x : Fin N → ℝ) (hseq : IsSeqPositions N L D x) (n : Fin N) :
    paFeasibleLower L x n ≤ x n ∧ x n ≤ paFeasibleUpper L D x n := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) n.isLt
  have hn_lt : n.val < N := n.isLt
  obtain ⟨h0, hlast, hadj⟩ := (isSeqPositions_def N L D x).mp hseq hN
  constructor
  · unfold paFeasibleLower
    split_ifs with hn0
    · have hn_eq : n = ⟨0, hN⟩ := Fin.ext hn0
      rwa [hn_eq]
    · have hi : n.val - 1 < N - 1 := by omega
      have hstep := hadj ⟨n.val - 1, hi⟩
      have h1 : (⟨(n.val - 1) + 1, Nat.add_lt_of_lt_sub hi⟩ : Fin N) = n :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0))
      have h2 : (⟨n.val - 1, Nat.lt_trans hi (Nat.sub_lt hN Nat.one_pos)⟩ : Fin N) =
          ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.val 1) n.isLt⟩ := rfl
      rw [h1, h2] at hstep
      linarith
  · unfold paFeasibleUpper
    split_ifs with hnext
    · have hi : n.val < N - 1 := Nat.lt_sub_of_add_lt hnext
      have hstep := hadj ⟨n.val, hi⟩
      have h1 : (⟨n.val + 1, Nat.add_lt_of_lt_sub hi⟩ : Fin N) = ⟨n.val + 1, hnext⟩ := rfl
      have h2 : (⟨n.val, Nat.lt_trans hi (Nat.sub_lt hN Nat.one_pos)⟩ : Fin N) = n := rfl
      rw [h1, h2] at hstep
      linarith
    · have hn_last : n = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
        Fin.ext (by change n.val = N - 1; omega)
      rwa [hn_last]

/-- Exact characterization of sequential PA placement under a single-coordinate update: when
`IsSeqPositions N L D x`, updating `x n` to `v` preserves `IsSeqPositions` if and only if
`v ∈ [paFeasibleLower L x n, paFeasibleUpper L D x n]`. -/
theorem isSeqPositions_update_iff {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ)
    (hseq : IsSeqPositions N L D x) (n : Fin N) (v : ℝ) :
    IsSeqPositions N L D (Function.update x n v) ↔
      paFeasibleLower L x n ≤ v ∧ v ≤ paFeasibleUpper L D x n := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) n.isLt
  have hn_lt : n.val < N := n.isLt
  obtain ⟨h0, hlast, hadj⟩ := (isSeqPositions_def N L D x).mp hseq hN
  constructor
  · intro hupd
    obtain ⟨h0', hlast', hadj'⟩ := (isSeqPositions_def N L D _).mp hupd hN
    constructor
    · unfold paFeasibleLower
      split_ifs with hn0
      · have hn_eq : (⟨0, hN⟩ : Fin N) = n := Fin.ext hn0.symm
        simpa [hn_eq] using h0'
      · have hi : n.val - 1 < N - 1 := by omega
        have hstep := hadj' ⟨n.val - 1, hi⟩
        have h1 : (⟨(n.val - 1) + 1, Nat.add_lt_of_lt_sub hi⟩ : Fin N) = n :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0))
        have h2 : (⟨n.val - 1, Nat.lt_trans hi (Nat.sub_lt hN Nat.one_pos)⟩ : Fin N) =
            ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.val 1) n.isLt⟩ := rfl
        have hne : (⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.val 1) n.isLt⟩ : Fin N) ≠ n := by
          intro h; apply Nat.sub_ne_zero_of_lt (Nat.pos_of_ne_zero hn0)
          have := congrArg Fin.val h; dsimp at this; omega
        rw [h1, h2, Function.update_self, Function.update_of_ne hne] at hstep
        linarith
    · unfold paFeasibleUpper
      split_ifs with hnext
      · have hi : n.val < N - 1 := Nat.lt_sub_of_add_lt hnext
        have hstep := hadj' ⟨n.val, hi⟩
        have h1 : (⟨n.val + 1, Nat.add_lt_of_lt_sub hi⟩ : Fin N) = ⟨n.val + 1, hnext⟩ := rfl
        have h2 : (⟨n.val, Nat.lt_trans hi (Nat.sub_lt hN Nat.one_pos)⟩ : Fin N) = n := rfl
        have hne : (⟨n.val + 1, hnext⟩ : Fin N) ≠ n := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [h1, h2, Function.update_self, Function.update_of_ne hne] at hstep
        linarith
      · have hn_eq : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N) = n :=
          Fin.ext (by change N - 1 = n.val; omega)
        simpa [hn_eq] using hlast'
  · rintro ⟨hlow, hupp⟩ _
    refine ⟨?_, ?_, ?_⟩
    · by_cases hn0 : n.val = 0
      · have hn_eq : (⟨0, hN⟩ : Fin N) = n := Fin.ext hn0.symm
        rw [hn_eq, Function.update_self]
        simpa [paFeasibleLower, hn0] using hlow
      · have hne : (⟨0, hN⟩ : Fin N) ≠ n := fun h => hn0 (congrArg Fin.val h).symm
        rwa [Function.update_of_ne hne]
    · by_cases hnext : n.val + 1 < N
      · have hne : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N) ≠ n := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rwa [Function.update_of_ne hne]
      · have hn_eq : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N) = n :=
          Fin.ext (by change N - 1 = n.val; omega)
        rw [hn_eq, Function.update_self]
        simpa [paFeasibleUpper, hnext] using hupp
    · intro i
      let i1 : Fin N := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      let i0 : Fin N := ⟨i.val, Nat.lt_trans i.isLt (Nat.sub_lt hN Nat.one_pos)⟩
      change L i1 ≤ Function.update x n v i1 - Function.update x n v i0
      by_cases hi1 : i1 = n
      · have hi0 : i0 ≠ n := by
          intro h; have h1 := congrArg Fin.val hi1; have h2 := congrArg Fin.val h
          dsimp [i1, i0] at h1 h2; omega
        have hn0 : n.val ≠ 0 := by
          have h1 := congrArg Fin.val hi1; dsimp [i1] at h1; omega
        have hi0_eq : i0 = ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.val 1) n.isLt⟩ := by
          apply Fin.ext; have h1 := congrArg Fin.val hi1; dsimp [i1, i0] at h1 ⊢; omega
        rw [hi1, Function.update_self, Function.update_of_ne hi0, hi0_eq]
        have hlow' : x ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.val 1) n.isLt⟩ + L n ≤ v := by
          simpa [paFeasibleLower, hn0] using hlow
        linarith
      · by_cases hi0 : i0 = n
        · have hnext : n.val + 1 < N := by
            have h2 := congrArg Fin.val hi0; dsimp [i0] at h2; omega
          have hi1_eq : i1 = ⟨n.val + 1, hnext⟩ := by
            apply Fin.ext; have h2 := congrArg Fin.val hi0; dsimp [i1, i0] at h2 ⊢; omega
          rw [Function.update_of_ne hi1, hi0, Function.update_self, hi1_eq]
          have hupp' : v ≤ x ⟨n.val + 1, hnext⟩ - L ⟨n.val + 1, hnext⟩ := by
            simpa [paFeasibleUpper, hnext] using hupp
          linarith
        · rw [Function.update_of_ne hi1, Function.update_of_ne hi0]
          exact hadj i

/-- Finset `\mathbb{I}_{m,n}` of grid indices whose midpoints lie in the `C1`-feasible interval
`[paFeasibleLower L x n, paFeasibleUpper L D x n]`. -/
noncomputable def feasibleGridIndices {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (G : ℕ)
    (x : Fin N → ℝ) (n : Fin N) : Finset (Fin G) := by
  classical
  exact Finset.univ.filter fun i : Fin G =>
    paFeasibleLower L x n ≤ paGridPoint D G i ∧ paGridPoint D G i ≤ paFeasibleUpper L D x n

/-- Membership characterization for `feasibleGridIndices`. -/
theorem mem_feasibleGridIndices_iff {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (G : ℕ) (x : Fin N → ℝ)
    (n : Fin N) (i : Fin G) :
    i ∈ feasibleGridIndices L D G x n ↔
      paFeasibleLower L x n ≤ paGridPoint D G i ∧
        paGridPoint D G i ≤ paFeasibleUpper L D x n := by
  classical
  simp [feasibleGridIndices]

/-- Updating PA `n` on waveguide `m` to position `v` while keeping all other PA positions fixed. -/
noncomputable def paUpdate {M N : ℕ} (paX : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N)
    (v : ℝ) : Fin M → Fin N → ℝ :=
  Function.update paX m (Function.update (paX m) n v)

/-- Updating a PA coordinate to its current value leaves `paX` unchanged. -/
@[simp]
theorem paUpdate_self {M N : ℕ} (paX : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    paUpdate paX m n (paX m n) = paX := by
  simp [paUpdate]

/-- Multi-waveguide `C1` invariance under `paUpdate`: when all waveguides satisfy `IsSeqPositions`,
`paUpdate paX m n v` satisfies `IsSeqPositions` on all waveguides if and only if `v` lies in the
feasible deployment interval of PA `(m, n)`. -/
theorem isSeqPositions_paUpdate_iff (g : PassGeometry) (paX : Fin g.M → Fin g.N → ℝ)
    (hC1 : ∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX m')) (m : Fin g.M) (n : Fin g.N)
    (v : ℝ) :
    (∀ m', IsSeqPositions g.N (g.paLength m') g.D (paUpdate paX m n v m')) ↔
      paFeasibleLower (g.paLength m) (paX m) n ≤ v ∧
        v ≤ paFeasibleUpper (g.paLength m) g.D (paX m) n := by
  constructor
  · intro h
    exact (isSeqPositions_update_iff (g.paLength m) g.D (paX m) (hC1 m) n v).mp
      (by simpa [paUpdate] using h m)
  · intro hv m'
    by_cases hm' : m' = m
    · subst hm'
      simpa [paUpdate] using
        (isSeqPositions_update_iff (g.paLength m') g.D (paX m') (hC1 m') n v).mpr hv
    · simpa [paUpdate, Function.update_of_ne hm'] using hC1 m'

/-! ### One-Dimensional Grid Search (Algorithm 3) & Finite Convergence -/

/-- Minimum-rate feasibility predicate `C2` for PA positions `paX`. -/
def paMinRateFeasible (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq R_min : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (paX : Fin g.M → Fin g.N → ℝ) : Prop :=
  ∀ k : Fin g.numUsers,
    R_min ≤ userRate g.T (userSinr g userXY γ_g paX σSq w δM δT
      (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k))

/-- Definitional unfolding lemma for `paMinRateFeasible`. -/
theorem paMinRateFeasible_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq R_min : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (paX : Fin g.M → Fin g.N → ℝ) :
    paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX ↔
      ∀ k : Fin g.numUsers,
        R_min ≤ userRate g.T (userSinr g userXY γ_g paX σSq w δM δT
          (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k)) := Iff.rfl

/-- Subset of `feasibleGridIndices` for PA `(m, n)` whose updated positions also satisfy the
minimum-rate constraints `C2`. -/
noncomputable def paFeasibleGridCandidates (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq R_min : ℝ)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ) (paX : Fin g.M → Fin g.N → ℝ)
    (m : Fin g.M) (n : Fin g.N) : Finset (Fin G) := by
  classical
  exact (feasibleGridIndices (g.paLength m) g.D G (paX m) n).filter fun i : Fin G =>
    paMinRateFeasible g userXY γ_g σSq R_min w δM δT
      (paUpdate paX m n (paGridPoint g.D G i))

/-- Single-PA one-dimensional grid search update for PA `(m, n)`: evaluates `jointSumRate` across
all `C1`- and `C2`-feasible grid positions in `paFeasibleGridCandidates`, updating `paX m n` when
a feasible grid position strictly improves `jointSumRate` (and retaining `paX` otherwise). -/
noncomputable def pa1DStep (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq R_min : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ) (paX : Fin g.M → Fin g.N → ℝ)
    (m : Fin g.M) (n : Fin g.N) : Fin g.M → Fin g.N → ℝ := by
  classical
  let cands := paFeasibleGridCandidates g userXY γ_g σSq R_min w δM δT G paX m n
  let obj := fun i : Fin G =>
    jointSumRate g userXY γ_g (paUpdate paX m n (paGridPoint g.D G i)) σSq w δM δT
  exact if h : cands.Nonempty then
    let iStar := Classical.choose (Finset.exists_max_image cands obj h)
    if jointSumRate g userXY γ_g paX σSq w δM δT < obj iStar then
      paUpdate paX m n (paGridPoint g.D G iStar)
    else paX
  else paX

/-- Full Gauss-Seidel sweep across all waveguides `m : Fin g.M` and all PAs `n : Fin g.N`
(Algorithm 3). -/
noncomputable def paSweep (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq R_min : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ) (paX : Fin g.M → Fin g.N → ℝ) :
    Fin g.M → Fin g.N → ℝ :=
  (List.finRange g.M).foldl
    (fun acc m =>
      (List.finRange g.N).foldl
        (fun acc' n => pa1DStep g userXY γ_g σSq R_min w δM δT G acc' m n) acc)
    paX

private lemma pa1DStep_preserves (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (σSq R_min : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ)
    (paX : Fin g.M → Fin g.N → ℝ) (m : Fin g.M) (n : Fin g.N)
    (hC1 : ∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX m'))
    (hC2 : paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX) :
    let paX' := pa1DStep g userXY γ_g σSq R_min w δM δT G paX m n
    (∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX' m')) ∧
    paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX' ∧
    jointSumRate g userXY γ_g paX σSq w δM δT ≤ jointSumRate g userXY γ_g paX' σSq w δM δT ∧
    (paX' ≠ paX →
      jointSumRate g userXY γ_g paX σSq w δM δT < jointSumRate g userXY γ_g paX' σSq w δM δT) ∧
    (paX' = paX → ∀ i ∈ paFeasibleGridCandidates g userXY γ_g σSq R_min w δM δT G paX m n,
      jointSumRate g userXY γ_g (paUpdate paX m n (paGridPoint g.D G i)) σSq w δM δT ≤
        jointSumRate g userXY γ_g paX σSq w δM δT) ∧
    (paX' = paX ∨ ∃ i : Fin G, paX' = paUpdate paX m n (paGridPoint g.D G i)) := by
  classical
  dsimp only [pa1DStep]
  set cands := paFeasibleGridCandidates g userXY γ_g σSq R_min w δM δT G paX m n
  let obj : Fin G → ℝ := fun i =>
    jointSumRate g userXY γ_g (paUpdate paX m n (paGridPoint g.D G i)) σSq w δM δT
  by_cases hne : cands.Nonempty
  · have hspec := Classical.choose_spec (Finset.exists_max_image cands obj hne)
    set iStar := Classical.choose (Finset.exists_max_image cands obj hne)
    have hiStar_mem : iStar ∈ cands := hspec.1
    have hiStar_max : ∀ i ∈ cands, obj i ≤ obj iStar := hspec.2
    rw [dite_eq_left hne]
    by_cases himp : jointSumRate g userXY γ_g paX σSq w δM δT < obj iStar
    · rw [ite_eq_left himp]
      have hmem_filt : iStar ∈ feasibleGridIndices (g.paLength m) g.D G (paX m) n ∧
          paMinRateFeasible g userXY γ_g σSq R_min w δM δT
            (paUpdate paX m n (paGridPoint g.D G iStar)) := by
        simpa [cands, paFeasibleGridCandidates] using hiStar_mem
      have hC1' : ∀ m', IsSeqPositions g.N (g.paLength m') g.D
          (paUpdate paX m n (paGridPoint g.D G iStar) m') :=
        (isSeqPositions_paUpdate_iff g paX hC1 m n (paGridPoint g.D G iStar)).mpr
          ((mem_feasibleGridIndices_iff (g.paLength m) g.D G (paX m) n iStar).mp hmem_filt.1)
      refine ⟨hC1', hmem_filt.2, himp.le, fun _ => himp, fun hEq => ?_, Or.inr ⟨iStar, rfl⟩⟩
      intro i hi
      calc obj i ≤ obj iStar := hiStar_max i hi
        _ = jointSumRate g userXY γ_g paX σSq w δM δT := by
            change jointSumRate g userXY γ_g (paUpdate paX m n (paGridPoint g.D G iStar))
              σSq w δM δT = _
            rw [hEq]
    · rw [ite_eq_right himp]
      refine ⟨hC1, hC2, le_rfl, fun h => False.elim (h rfl), fun _ i hi => ?_, Or.inl rfl⟩
      exact le_trans (hiStar_max i hi) (not_lt.mp himp)
  · rw [dite_eq_right hne]
    refine ⟨hC1, hC2, le_rfl, fun h => False.elim (h rfl), ?_, Or.inl rfl⟩
    intro _ i hi; exact False.elim (hne ⟨i, hi⟩)

private lemma foldl_preserves_list {α : Type*} (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq R_min : ℝ)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (l : List α)
    (step : (Fin g.M → Fin g.N → ℝ) → α → (Fin g.M → Fin g.N → ℝ))
    (hstep : ∀ paX a,
      (∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX m')) →
      paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX →
      (∀ m', IsSeqPositions g.N (g.paLength m') g.D (step paX a m')) ∧
      paMinRateFeasible g userXY γ_g σSq R_min w δM δT (step paX a) ∧
      jointSumRate g userXY γ_g paX σSq w δM δT ≤
        jointSumRate g userXY γ_g (step paX a) σSq w δM δT ∧
      (step paX a ≠ paX →
        jointSumRate g userXY γ_g paX σSq w δM δT <
          jointSumRate g userXY γ_g (step paX a) σSq w δM δT))
    (paX : Fin g.M → Fin g.N → ℝ)
    (hC1 : ∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX m'))
    (hC2 : paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX) :
    let paX' := l.foldl step paX
    (∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX' m')) ∧
    paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX' ∧
    jointSumRate g userXY γ_g paX σSq w δM δT ≤ jointSumRate g userXY γ_g paX' σSq w δM δT ∧
    (paX' ≠ paX →
      jointSumRate g userXY γ_g paX σSq w δM δT < jointSumRate g userXY γ_g paX' σSq w δM δT) := by
  induction l generalizing paX with
  | nil => exact ⟨hC1, hC2, le_rfl, fun h => False.elim (h rfl)⟩
  | cons a tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨hC1₁, hC2₁, hle₁, hlt₁⟩ := hstep paX a hC1 hC2
    obtain ⟨hC1₂, hC2₂, hle₂, hlt₂⟩ := ih (step paX a) hC1₁ hC2₁
    refine ⟨hC1₂, hC2₂, hle₁.trans hle₂, fun hne => ?_⟩
    by_cases h1 : step paX a = paX
    · have hne2 : tl.foldl step (step paX a) ≠ step paX a := by
        intro heq; apply hne; rw [heq, h1]
      calc jointSumRate g userXY γ_g paX σSq w δM δT
          = jointSumRate g userXY γ_g (step paX a) σSq w δM δT := by rw [h1]
        _ < jointSumRate g userXY γ_g (tl.foldl step (step paX a)) σSq w δM δT := hlt₂ hne2
    · exact lt_of_lt_of_le (hlt₁ h1) hle₂

private lemma paSweep_core (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq R_min : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ) (paX : Fin g.M → Fin g.N → ℝ)
    (hC1 : ∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX m'))
    (hC2 : paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX) :
    let paX' := paSweep g userXY γ_g σSq R_min w δM δT G paX
    (∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX' m')) ∧
    paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX' ∧
    jointSumRate g userXY γ_g paX σSq w δM δT ≤ jointSumRate g userXY γ_g paX' σSq w δM δT ∧
    (paX' ≠ paX →
      jointSumRate g userXY γ_g paX σSq w δM δT < jointSumRate g userXY γ_g paX' σSq w δM δT) := by
  unfold paSweep
  refine foldl_preserves_list g userXY γ_g σSq R_min w δM δT (List.finRange g.M)
    (fun acc m => (List.finRange g.N).foldl
      (fun acc' n => pa1DStep g userXY γ_g σSq R_min w δM δT G acc' m n) acc)
    (fun acc m h1 h2 => foldl_preserves_list g userXY γ_g σSq R_min w δM δT (List.finRange g.N)
      (fun acc' n => pa1DStep g userXY γ_g σSq R_min w δM δT G acc' m n)
      (fun acc' n h1' h2' => by
        obtain ⟨a, b, c, d, _, _⟩ := pa1DStep_preserves g userXY γ_g σSq R_min w δM δT G acc' m n
          h1' h2'
        exact ⟨a, b, c, d⟩)
      acc h1 h2)
    paX hC1 hC2

/-- Preservation of joint feasibility under one sweep of Algorithm 3 (`paSweep`): `C1`, `C2`, `C3`,
and all scheduling constraints remain satisfied. -/
theorem isJointFeasible_paSweep (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq P R_min : ℝ) (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ)
    (hfeas : IsJointFeasible g userXY γ_g σSq P R_min paX w δM δT) :
    IsJointFeasible g userXY γ_g σSq P R_min
      (paSweep g userXY γ_g σSq R_min w δM δT G paX) w δM δT := by
  rcases (isJointFeasible_def g userXY γ_g σSq P R_min paX w δM δT).mp hfeas with
    ⟨hC1, hC2, hC3, hδM, hδT, horth⟩
  obtain ⟨hC1', hC2', _, _⟩ := paSweep_core g userXY γ_g σSq R_min w δM δT G paX hC1 hC2
  exact (isJointFeasible_def g userXY γ_g σSq P R_min _ w δM δT).mpr
    ⟨hC1', hC2', hC3, hδM, hδT, horth⟩

/-- Monotonic non-decrease of the system sum rate under one sweep of Algorithm 3 (`paSweep`). -/
theorem jointSumRate_paSweep_ge (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq P R_min : ℝ) (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ)
    (hfeas : IsJointFeasible g userXY γ_g σSq P R_min paX w δM δT) :
    jointSumRate g userXY γ_g paX σSq w δM δT ≤
      jointSumRate g userXY γ_g
        (paSweep g userXY γ_g σSq R_min w δM δT G paX) σSq w δM δT := by
  rcases (isJointFeasible_def g userXY γ_g σSq P R_min paX w δM δT).mp hfeas with
    ⟨hC1, hC2, _, _, _, _⟩
  exact (paSweep_core g userXY γ_g σSq R_min w δM δT G paX hC1 hC2).2.2.1

private lemma foldl_fixed_eq_step {α : Type*} (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq : ℝ)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (l : List α)
    (step : (Fin g.M → Fin g.N → ℝ) → α → (Fin g.M → Fin g.N → ℝ))
    (inv : (Fin g.M → Fin g.N → ℝ) → Prop)
    (hstep : ∀ paX a, inv paX →
      inv (step paX a) ∧
      jointSumRate g userXY γ_g paX σSq w δM δT ≤
        jointSumRate g userXY γ_g (step paX a) σSq w δM δT ∧
      (step paX a ≠ paX →
        jointSumRate g userXY γ_g paX σSq w δM δT <
          jointSumRate g userXY γ_g (step paX a) σSq w δM δT))
    (paX : Fin g.M → Fin g.N → ℝ) (hinv : inv paX)
    (hfix : l.foldl step paX = paX) :
    ∀ a ∈ l, step paX a = paX := by
  induction l generalizing paX with
  | nil => intro a ha; cases ha
  | cons hd tl ih =>
    simp only [List.foldl_cons] at hfix
    obtain ⟨hinv₁, hle₁, hlt₁⟩ := hstep paX hd hinv
    have hmono : ∀ (l' : List α) acc, inv acc →
        jointSumRate g userXY γ_g acc σSq w δM δT ≤
          jointSumRate g userXY γ_g (l'.foldl step acc) σSq w δM δT := by
      intro l' acc hacc
      induction l' generalizing acc with
      | nil => exact le_rfl
      | cons x xs ihx =>
        simp only [List.foldl_cons]
        obtain ⟨hx1, hx2, _⟩ := hstep acc x hacc
        exact hx2.trans (ihx (step acc x) hx1)
    have hhd : step paX hd = paX := by
      by_contra hne
      have h1 := hlt₁ hne
      have h2 := hmono tl (step paX hd) hinv₁
      rw [hfix] at h2
      linarith
    intro a ha
    rw [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact hhd
    · rw [hhd] at hfix
      exact ih paX hinv hfix a hmem

/-- Discrete coordinatewise optimality at any fixed point of `paSweep`: no feasible grid
candidate `i ∈ paFeasibleGridCandidates` for any PA `(m, n)` yields a strictly higher sum rate. -/
theorem discreteOptimal_of_paSweep_fixed (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq R_min : ℝ)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ) (paX : Fin g.M → Fin g.N → ℝ)
    (hC1 : ∀ m', IsSeqPositions g.N (g.paLength m') g.D (paX m'))
    (hC2 : paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX)
    (hfix : paSweep g userXY γ_g σSq R_min w δM δT G paX = paX) :
    ∀ (m : Fin g.M) (n : Fin g.N) (i : Fin G),
      i ∈ paFeasibleGridCandidates g userXY γ_g σSq R_min w δM δT G paX m n →
      jointSumRate g userXY γ_g (paUpdate paX m n (paGridPoint g.D G i)) σSq w δM δT ≤
        jointSumRate g userXY γ_g paX σSq w δM δT := by
  let inv : (Fin g.M → Fin g.N → ℝ) → Prop := fun p =>
    (∀ m', IsSeqPositions g.N (g.paLength m') g.D (p m')) ∧
    paMinRateFeasible g userXY γ_g σSq R_min w δM δT p
  let innerStep := fun (m : Fin g.M) (acc : Fin g.M → Fin g.N → ℝ) (n : Fin g.N) =>
    pa1DStep g userXY γ_g σSq R_min w δM δT G acc m n
  let outerStep := fun (acc : Fin g.M → Fin g.N → ℝ) (m : Fin g.M) =>
    (List.finRange g.N).foldl (innerStep m) acc
  have hinner : ∀ m p n, inv p →
      inv (innerStep m p n) ∧
      jointSumRate g userXY γ_g p σSq w δM δT ≤
        jointSumRate g userXY γ_g (innerStep m p n) σSq w δM δT ∧
      (innerStep m p n ≠ p →
        jointSumRate g userXY γ_g p σSq w δM δT <
          jointSumRate g userXY γ_g (innerStep m p n) σSq w δM δT) := by
    intro m p n ⟨hp1, hp2⟩
    obtain ⟨a, b, c, d, _, _⟩ := pa1DStep_preserves g userXY γ_g σSq R_min w δM δT G p m n hp1 hp2
    exact ⟨⟨a, b⟩, c, d⟩
  have houter : ∀ p m, inv p →
      inv (outerStep p m) ∧
      jointSumRate g userXY γ_g p σSq w δM δT ≤
        jointSumRate g userXY γ_g (outerStep p m) σSq w δM δT ∧
      (outerStep p m ≠ p →
        jointSumRate g userXY γ_g p σSq w δM δT <
          jointSumRate g userXY γ_g (outerStep p m) σSq w δM δT) := by
    intro p m ⟨hp1, hp2⟩
    obtain ⟨a, b, c, d⟩ := foldl_preserves_list g userXY γ_g σSq R_min w δM δT
      (List.finRange g.N) (innerStep m)
      (fun q n h1 h2 => by
        obtain ⟨⟨a', b'⟩, c', d'⟩ := hinner m q n ⟨h1, h2⟩
        exact ⟨a', b', c', d'⟩)
      p hp1 hp2
    exact ⟨⟨a, b⟩, c, d⟩
  have hm_fixed := foldl_fixed_eq_step g userXY γ_g σSq w δM δT (List.finRange g.M) outerStep inv
    houter paX ⟨hC1, hC2⟩ hfix
  intro m n i hi
  have hfold_m : outerStep paX m = paX := hm_fixed m (List.mem_finRange m)
  have hn_fixed := foldl_fixed_eq_step g userXY γ_g σSq w δM δT (List.finRange g.N) (innerStep m)
    inv (hinner m) paX ⟨hC1, hC2⟩ hfold_m n (List.mem_finRange n)
  exact (pa1DStep_preserves g userXY γ_g σSq R_min w δM δT G paX m n hC1 hC2).2.2.2.2.1
    hn_fixed i hi

private noncomputable def evalGridState {M N G : ℕ} (D : ℝ) (paX₀ : Fin M → Fin N → ℝ)
    (s : Fin M → Fin N → Option (Fin G)) : Fin M → Fin N → ℝ :=
  fun m n => match s m n with
    | none => paX₀ m n
    | some i => paGridPoint D G i

private lemma exists_gridState_pa1DStep (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq R_min : ℝ)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ) (paX₀ : Fin g.M → Fin g.N → ℝ)
    (s : Fin g.M → Fin g.N → Option (Fin G)) (m : Fin g.M) (n : Fin g.N) :
    ∃ s' : Fin g.M → Fin g.N → Option (Fin G),
      pa1DStep g userXY γ_g σSq R_min w δM δT G (evalGridState g.D paX₀ s) m n =
        evalGridState g.D paX₀ s' := by
  classical
  let paX := evalGridState g.D paX₀ s
  by_cases hfix : pa1DStep g userXY γ_g σSq R_min w δM δT G paX m n = paX
  · exact ⟨s, hfix⟩
  · dsimp only [pa1DStep] at hfix ⊢
    set cands := paFeasibleGridCandidates g userXY γ_g σSq R_min w δM δT G paX m n
    let obj : Fin G → ℝ := fun i =>
      jointSumRate g userXY γ_g (paUpdate paX m n (paGridPoint g.D G i)) σSq w δM δT
    by_cases hne : cands.Nonempty
    · rw [dite_eq_left hne] at hfix ⊢
      set iStar := Classical.choose (Finset.exists_max_image cands obj hne)
      by_cases himp : jointSumRate g userXY γ_g paX σSq w δM δT < obj iStar
      · rw [ite_eq_left himp]
        refine ⟨Function.update s m (Function.update (s m) n (some iStar)), ?_⟩
        ext m' n'
        by_cases hm' : m' = m
        · subst hm'
          by_cases hn' : n' = n
          · subst hn'
            simp [paUpdate, evalGridState]
          · simp [paUpdate, evalGridState, Function.update_of_ne hn']
        · simp [paUpdate, evalGridState, Function.update_of_ne hm']
      · rw [ite_eq_right himp] at hfix
        exact False.elim (hfix rfl)
    · rw [dite_eq_right hne] at hfix
      exact False.elim (hfix rfl)

private lemma exists_gridState_foldl {α : Type*} (g : PassGeometry) (G : ℕ)
    (paX₀ : Fin g.M → Fin g.N → ℝ) (l : List α)
    (step : (Fin g.M → Fin g.N → ℝ) → α → (Fin g.M → Fin g.N → ℝ))
    (hstep : ∀ (s : Fin g.M → Fin g.N → Option (Fin G)) (a : α),
      ∃ s' : Fin g.M → Fin g.N → Option (Fin G),
        step (evalGridState g.D paX₀ s) a = evalGridState g.D paX₀ s')
    (s : Fin g.M → Fin g.N → Option (Fin G)) :
    ∃ s' : Fin g.M → Fin g.N → Option (Fin G),
      l.foldl step (evalGridState g.D paX₀ s) = evalGridState g.D paX₀ s' := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons a tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨s₁, hs₁⟩ := hstep s a
    rw [hs₁]
    exact ih s₁

private lemma exists_gridState_paSweep_iter (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq R_min : ℝ)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ) (paX₀ : Fin g.M → Fin g.N → ℝ) :
    ∀ k : ℕ, ∃ s : Fin g.M → Fin g.N → Option (Fin G),
      (paSweep g userXY γ_g σSq R_min w δM δT G)^[k] paX₀ =
        evalGridState g.D paX₀ s
  | 0 => ⟨fun _ _ => none, rfl⟩
  | k + 1 => by
    obtain ⟨s, hs⟩ := exists_gridState_paSweep_iter g userXY γ_g σSq R_min w δM δT G paX₀ k
    rw [Function.iterate_succ_apply', hs]
    unfold paSweep
    refine exists_gridState_foldl g G paX₀ (List.finRange g.M) _ (fun s' m =>
      exists_gridState_foldl g G paX₀ (List.finRange g.N) _ (fun s'' n =>
        exists_gridState_pa1DStep g userXY γ_g σSq R_min w δM δT G paX₀ s'' m n) s') s

/-- Finite-step convergence of Algorithm 3 (`paSweep`): starting from any jointly feasible
configuration `(paX₀, w, δM, δT)`, iterating `paSweep` preserves joint feasibility with
monotonically non-decreasing sum rate and reaches an exact fixed point within at most
`(G + 1) ^ (g.M * g.N)` sweeps, which is a discrete coordinatewise local optimum over all
`C1`- and `C2`-feasible grid positions. -/
theorem paSweep_converges_finite_steps (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq P R_min : ℝ)
    (paX₀ : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (G : ℕ)
    (hfeas : IsJointFeasible g userXY γ_g σSq P R_min paX₀ w δM δT) :
    let sweep := paSweep g userXY γ_g σSq R_min w δM δT G
    (∀ k, IsJointFeasible g userXY γ_g σSq P R_min (sweep^[k] paX₀) w δM δT) ∧
    Monotone (fun k => jointSumRate g userXY γ_g (sweep^[k] paX₀) σSq w δM δT) ∧
    ∃ k ≤ (G + 1) ^ (g.M * g.N),
      (∀ t ≥ k, sweep^[t] paX₀ = sweep^[k] paX₀) ∧
      ∀ (m : Fin g.M) (n : Fin g.N) (i : Fin G),
        i ∈ paFeasibleGridCandidates g userXY γ_g σSq R_min w δM δT G (sweep^[k] paX₀) m n →
        jointSumRate g userXY γ_g
          (paUpdate (sweep^[k] paX₀) m n (paGridPoint g.D G i)) σSq w δM δT ≤
          jointSumRate g userXY γ_g (sweep^[k] paX₀) σSq w δM δT := by
  classical
  dsimp only
  set sweep := paSweep g userXY γ_g σSq R_min w δM δT G
  have hinv : ∀ k, IsJointFeasible g userXY γ_g σSq P R_min (sweep^[k] paX₀) w δM δT := by
    intro k; induction k with
    | zero => simpa using hfeas
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isJointFeasible_paSweep g userXY γ_g σSq P R_min (sweep^[k] paX₀) w δM δT G ih
  have hmono : Monotone (fun k => jointSumRate g userXY γ_g (sweep^[k] paX₀) σSq w δM δT) :=
    monotone_nat_of_le_succ fun k => by
      rw [Function.iterate_succ_apply']
      exact jointSumRate_paSweep_ge g userXY γ_g σSq P R_min (sweep^[k] paX₀) w δM δT G (hinv k)
  let bound := (G + 1) ^ (g.M * g.N)
  let stateFn : Fin (bound + 1) → (Fin g.M → Fin g.N → Option (Fin G)) := fun k =>
    Classical.choose (exists_gridState_paSweep_iter g userXY γ_g σSq R_min w δM δT G paX₀ k.val)
  have hcard : Fintype.card (Fin g.M → Fin g.N → Option (Fin G)) <
      Fintype.card (Fin (bound + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, bound]
    rw [← Nat.pow_mul, Nat.mul_comm g.N g.M]
    exact Nat.lt_succ_self _
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt stateFn hcard
  wlog hab : a.val < b.val generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm
      (lt_of_le_of_ne (not_lt.mp hab) (fun h => hab_ne (Fin.ext h.symm)))
  have hstate_eq : sweep^[a.val] paX₀ = sweep^[b.val] paX₀ := by
    have ha := Classical.choose_spec
      (exists_gridState_paSweep_iter g userXY γ_g σSq R_min w δM δT G paX₀ a.val)
    have hb := Classical.choose_spec
      (exists_gridState_paSweep_iter g userXY γ_g σSq R_min w δM δT G paX₀ b.val)
    change sweep^[a.val] paX₀ = evalGridState g.D paX₀ (stateFn a) at ha
    change sweep^[b.val] paX₀ = evalGridState g.D paX₀ (stateFn b) at hb
    rw [ha, hb, hab_eq]
  have hR_eq : jointSumRate g userXY γ_g (sweep^[a.val + 1] paX₀) σSq w δM δT =
      jointSumRate g userXY γ_g (sweep^[a.val] paX₀) σSq w δM δT := by
    have h1 := hmono (Nat.le_succ a.val)
    have h2 := hmono (hab : a.val + 1 ≤ b.val)
    change jointSumRate g userXY γ_g (sweep^[a.val] paX₀) σSq w δM δT ≤
      jointSumRate g userXY γ_g (sweep^[a.val + 1] paX₀) σSq w δM δT at h1
    change jointSumRate g userXY γ_g (sweep^[a.val + 1] paX₀) σSq w δM δT ≤
      jointSumRate g userXY γ_g (sweep^[b.val] paX₀) σSq w δM δT at h2
    rw [← hstate_eq] at h2
    linarith
  have hfix : sweep (sweep^[a.val] paX₀) = sweep^[a.val] paX₀ := by
    by_contra hne
    rcases (isJointFeasible_def g userXY γ_g σSq P R_min (sweep^[a.val] paX₀) w δM δT).mp
        (hinv a.val) with ⟨hC1a, hC2a, _, _, _, _⟩
    have hlt := (paSweep_core g userXY γ_g σSq R_min w δM δT G (sweep^[a.val] paX₀) hC1a hC2a).2.2.2
      hne
    change jointSumRate g userXY γ_g (sweep^[a.val] paX₀) σSq w δM δT <
      jointSumRate g userXY γ_g (sweep (sweep^[a.val] paX₀)) σSq w δM δT at hlt
    rw [← Function.iterate_succ_apply' sweep a.val, hR_eq] at hlt
    exact lt_irrefl _ hlt
  have hconst : ∀ t ≥ a.val, sweep^[t] paX₀ = sweep^[a.val] paX₀ := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right _ _), hfix]
  rcases (isJointFeasible_def g userXY γ_g σSq P R_min (sweep^[a.val] paX₀) w δM δT).mp
      (hinv a.val) with ⟨hC1a, hC2a, _, _, _, _⟩
  refine ⟨hinv, hmono, a.val, Nat.le_of_lt_succ a.isLt, hconst, ?_⟩
  exact discreteOptimal_of_paSweep_fixed g userXY γ_g σSq R_min w δM δT G (sweep^[a.val] paX₀)
    hC1a hC2a hfix

end Papers.arxiv_2605_29627
