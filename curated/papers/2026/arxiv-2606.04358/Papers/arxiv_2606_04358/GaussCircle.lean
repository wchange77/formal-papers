module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, "Gauss Circle Lattices with
   Geometric Convolutions for Synthesizing High Dimensional Image-Source Room Impulse
   Responses", arXiv:2606.04358, https://arxiv.org/abs/2606.04358. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution


/-!
# Image-Source Gauss Circle Lattices, Slice Recurrences, Convolution, and DFT

Formalization of Section 2 (`\label{SEC:GCP}`, Eqs. (4)–(8), Fig. 2 `\label{FIG:GCP}`) of
Yuancheng Luo, *Gauss Circle Lattices with Geometric Convolutions for Synthesizing High
Dimensional Image-Source Room Impulse Responses* (`arXiv:2606.04358v2`).

## Main declarations

- `latticePoint`, `norm_latticePoint_sq`, `gcpBall`, `mem_gcpBall_iff`, `gcpCount`: lattice
  embedding $\mathbb{Z}^N \hookrightarrow \mathbb{R}^N$, closed Euclidean ball carved from
  `Combinatorics.Grid.intLInfBall`, and point count.
- `gcpCount_zero_dim`, `gcpCount_one`, `gcpCount_one_int`, `gcpCount_succ`,
  `gcpCount_eq_sum_pred`, `gcpCount_eq_tsum`: base cases and slice recurrences (`EQ:GCP`,
  `EQ:GCP_COUNT`, `FIG:GCP`).
- `gcpArea`, `gcpArea_eq_gcpCount_sqrt`, `gcpCount_natCast_eq_gcpArea`, `gcpCount_one_two`,
  `gcpCount_two_two`: area-indexed memoization (`EQ:GCP_COUNT_MEMO`) and 2D checks.
- `sqKernel`, `gcpArea_succ_eq_sum`, `gcpArea_succ_eq_sum_self`, `gcpArea_eq_addRingConvolution`:
  sparse kernel and `DiscreteConvolution.addRingConvolution` identity (`EQ:GCP_COUNT_MEMO_CONV`).
- `zeroPad`, `cyclicConv_zeroPad_eq_sum`, `cyclicConv_zeroPad_eq_sum_of_le`,
  `cyclicConv_zeroPad_step`, `cyclicConv_zeroPad_iter`, `gcp_fft_length_mul_sq_wraparound`:
  zero-padded DFT exponentiation for $L \ge N k^2 + 1$ (`EQ:GCP_COUNT_MEMO_CONV_FFT`) and
  wrap-around counterexamples at $L = N k^2$.
-/

@[expose] public section

namespace Papers.arxiv_2606_04358

open scoped BigOperators DiscreteConvolution ZMod

/-! ### Integer Lattice Embedding and Gauss Circle Balls -/

section LatticeBalls

/-- Canonical embedding of `ν : Fin N → ℤ` into `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def latticePoint {N : ℕ} (ν : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ (ν i : ℝ))

/-- Coordinate evaluation of `latticePoint`. -/
@[simp, grind =]
lemma latticePoint_apply {N : ℕ} (ν : Fin N → ℤ) (i : Fin N) :
    latticePoint ν i = (ν i : ℝ) := rfl

/-- Squared Euclidean norm of `latticePoint ν`. -/
theorem norm_latticePoint_sq {N : ℕ} (ν : Fin N → ℤ) :
    ‖latticePoint ν‖ ^ 2 = ∑ i : Fin N, (ν i : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

/-- Finite closed Euclidean lattice ball in `ℤ^N` of radius `k`, carved from
`Combinatorics.Grid.intLInfBall 0 ⌊max k 0⌋₊` (empty when `k < 0`). -/
noncomputable def gcpBall (k : ℝ) (N : ℕ) : Finset (Fin N → ℤ) := by
  classical
  exact if k < 0 then ∅
    else (Combinatorics.Grid.intLInfBall (0 : Fin N → ℤ) ⌊max k 0⌋₊).filter
      fun ν ↦ ‖latticePoint ν‖ ≤ k

/-- Membership in `gcpBall k N` characterizes `‖latticePoint ν‖ ≤ k`. -/
@[simp]
theorem mem_gcpBall_iff {k : ℝ} {N : ℕ} {ν : Fin N → ℤ} :
    ν ∈ gcpBall k N ↔ ‖latticePoint ν‖ ≤ k := by
  classical
  by_cases hk : k < 0
  · simp only [gcpBall, hk, ↓reduceIte, Finset.notMem_empty, false_iff, not_le]
    exact hk.trans_le (norm_nonneg _)
  · have hk0 : 0 ≤ k := le_of_not_gt hk
    rw [gcpBall]; split_ifs
    rw [Finset.mem_filter, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.intLInfNorm_le_iff]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
    rw [max_eq_left hk0, Nat.le_floor_iff hk0]
    have hcast : ((ν i).natAbs : ℝ) ^ 2 = (ν i : ℝ) ^ 2 := by simp
    have hterm : (ν i : ℝ) ^ 2 ≤ k ^ 2 := by
      have h1 : (ν i : ℝ) ^ 2 ≤ ‖latticePoint ν‖ ^ 2 := by
        rw [norm_latticePoint_sq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (ν j : ℝ)) (Finset.mem_univ i)
      exact h1.trans ((sq_le_sq₀ (norm_nonneg _) hk0).mpr h)
    nlinarith [Nat.cast_nonneg (α := ℝ) (ν i).natAbs, hcast]

/-- Number of integer lattice points in `ℤ^N` within closed Euclidean radius `k`. -/
noncomputable def gcpCount (k : ℝ) (N : ℕ) : ℕ := (gcpBall k N).card

/-- Negative radii yield an empty lattice ball. -/
@[simp]
theorem gcpBall_of_neg {k : ℝ} (hk : k < 0) (N : ℕ) : gcpBall k N = ∅ := by
  ext ν; simp only [mem_gcpBall_iff, Finset.notMem_empty, iff_false, not_le]
  exact hk.trans_le (norm_nonneg _)

/-- Negative radii yield a zero lattice point count. -/
@[simp]
theorem gcpCount_of_neg {k : ℝ} (hk : k < 0) (N : ℕ) : gcpCount k N = 0 := by
  simp [gcpCount, gcpBall_of_neg hk]

end LatticeBalls

/-! ### Base Cases and Slice Recurrences -/

section SliceRecurrence

private lemma int_sq_le_iff_mem_Icc {k : ℝ} (hk : 0 ≤ k) (m : ℤ) :
    (m : ℝ) ^ 2 ≤ k ^ 2 ↔ m ∈ Finset.Icc (-⌊k⌋) ⌊k⌋ := by
  rw [Finset.mem_Icc, sq_le_sq, abs_of_nonneg hk, abs_le, Int.le_floor]
  exact and_congr_left fun _ ↦ by rw [← neg_le, ← Int.cast_neg, ← Int.le_floor, neg_le]

/-- In dimension `N = 0`, `gcpCount k 0` is `1` when `0 ≤ k` and `0` otherwise. -/
theorem gcpCount_zero_dim (k : ℝ) : gcpCount k 0 = if 0 ≤ k then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · have huniv : gcpBall k 0 = Finset.univ := by
      ext ν
      have h0 : ‖latticePoint ν‖ = 0 := sq_eq_zero_iff.mp (by simp [norm_latticePoint_sq])
      rw [mem_gcpBall_iff, h0]; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ hk⟩
    rw [gcpCount, huniv, Finset.card_univ, Fintype.card_unique]; simp [hk]
  · simp [hk, gcpCount_of_neg (lt_of_not_ge hk)]

/-- In dimension `N = 1`, for `0 ≤ k`, `gcpCount k 1 = 1 + 2 * ⌊k⌋₊`. -/
theorem gcpCount_one {k : ℝ} (hk : 0 ≤ k) : gcpCount k 1 = 1 + 2 * ⌊k⌋₊ := by
  have hcard : gcpCount k 1 = (Finset.Icc (-⌊k⌋) ⌊k⌋).card := by
    refine Finset.card_bij (fun ν _ ↦ ν 0) (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ h ↦ ?_) (fun m hm ↦ ?_)
    · have hnorm : (ν 0 : ℝ) ^ 2 = ‖latticePoint ν‖ ^ 2 := by simp [norm_latticePoint_sq]
      exact (int_sq_le_iff_mem_Icc hk (ν 0)).mp
        (hnorm ▸ (sq_le_sq₀ (norm_nonneg _) hk).mpr (mem_gcpBall_iff.mp hν))
    · ext i; rw [Fin.fin_one_eq_zero i]; exact h
    · refine ⟨fun _ ↦ m, ?_, rfl⟩
      rw [mem_gcpBall_iff, ← sq_le_sq₀ (norm_nonneg _) hk, norm_latticePoint_sq]
      simpa using (int_sq_le_iff_mem_Icc hk m).mpr hm
  rw [hcard, Int.card_Icc, ← Int.natCast_floor_eq_floor hk]; omega

/-- Integer-cast version of `gcpCount_one`: `((gcpCount k 1 : ℕ) : ℤ) = 1 + 2 * ⌊k⌋`. -/
theorem gcpCount_one_int {k : ℝ} (hk : 0 ≤ k) : ((gcpCount k 1 : ℕ) : ℤ) = 1 + 2 * ⌊k⌋ := by
  rw [gcpCount_one hk, Nat.cast_add, Nat.cast_mul, Int.natCast_floor_eq_floor hk]; norm_num

private lemma norm_latticePoint_snoc_sq {N : ℕ} (ν' : Fin N → ℤ) (m : ℤ) :
    ‖latticePoint (Fin.snoc ν' m)‖ ^ 2 = ‖latticePoint ν'‖ ^ 2 + (m : ℝ) ^ 2 := by
  rw [norm_latticePoint_sq, norm_latticePoint_sq, Fin.sum_univ_castSucc]; simp

private lemma snoc_mem_gcpBall_iff {k : ℝ} (hk : 0 ≤ k) {N : ℕ} {m : ℤ}
    (hm : m ∈ Finset.Icc (-⌊k⌋) ⌊k⌋) (ν' : Fin N → ℤ) :
    Fin.snoc ν' m ∈ gcpBall k (N + 1) ↔
      ν' ∈ gcpBall (Real.sqrt (k ^ 2 - (m : ℝ) ^ 2)) N := by
  have hr : 0 ≤ k ^ 2 - (m : ℝ) ^ 2 := sub_nonneg.mpr ((int_sq_le_iff_mem_Icc hk m).mpr hm)
  rw [mem_gcpBall_iff, mem_gcpBall_iff, ← sq_le_sq₀ (norm_nonneg _) hk,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hr, norm_latticePoint_snoc_sq]
  constructor <;> intro h <;> linarith

/-- Slice recurrence for `gcpCount`: for `k ≥ 0`, counting lattice points in `ℤ^(N + 1)` slices
along the final coordinate `m ∈ [-⌊k⌋, ⌊k⌋]`. -/
theorem gcpCount_succ {k : ℝ} (hk : 0 ≤ k) (N : ℕ) :
    gcpCount k (N + 1) =
      ∑ m ∈ Finset.Icc (-⌊k⌋) ⌊k⌋, gcpCount (Real.sqrt (k ^ 2 - (m : ℝ) ^ 2)) N := by
  simp only [gcpCount, ← Finset.card_sigma]
  refine Finset.card_bij (fun ν _ ↦ ⟨ν (Fin.last N), Fin.init ν⟩)
    (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ h ↦ ?_) (fun ⟨m, ν'⟩ hmem ↦ ?_)
  · have hsn := norm_latticePoint_snoc_sq (Fin.init ν) (ν (Fin.last N))
    rw [Fin.snoc_init_self] at hsn
    have hsq : ‖latticePoint (Fin.init ν)‖ ^ 2 + (ν (Fin.last N) : ℝ) ^ 2 ≤ k ^ 2 :=
      hsn ▸ (sq_le_sq₀ (norm_nonneg _) hk).mpr (mem_gcpBall_iff.mp hν)
    have hm : ν (Fin.last N) ∈ Finset.Icc (-⌊k⌋) ⌊k⌋ :=
      (int_sq_le_iff_mem_Icc hk _).mp (by linarith [sq_nonneg ‖latticePoint (Fin.init ν)‖])
    refine Finset.mem_sigma.mpr ⟨hm, (snoc_mem_gcpBall_iff hk hm (Fin.init ν)).mp ?_⟩
    rwa [Fin.snoc_init_self]
  · have h₁ : ν₁ (Fin.last N) = ν₂ (Fin.last N) := congrArg Sigma.fst h
    have h₂ : Fin.init ν₁ = Fin.init ν₂ := by simpa using congrArg Sigma.snd h
    rw [← Fin.snoc_init_self ν₁, ← Fin.snoc_init_self ν₂, h₁, h₂]
  · rw [Finset.mem_sigma] at hmem
    exact ⟨Fin.snoc ν' m, (snoc_mem_gcpBall_iff hk hmem.1 ν').mpr hmem.2, by ext <;> simp⟩

/-- Dimension-step slice recurrence written with `N - 1` for `N ≥ 1`. -/
theorem gcpCount_eq_sum_pred {k : ℝ} (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    gcpCount k N =
      ∑ m ∈ Finset.Icc (-⌊k⌋) ⌊k⌋, gcpCount (Real.sqrt (k ^ 2 - (m : ℝ) ^ 2)) (N - 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  exact gcpCount_succ hk M

/-- Infinite-sum slice recurrence over `m : ℤ`, guarding negative radicands and `k < 0`. -/
theorem gcpCount_eq_tsum (k : ℝ) (N : ℕ) :
    gcpCount k (N + 1) =
      ∑' m : ℤ, if 0 ≤ k ∧ (m : ℝ) ^ 2 ≤ k ^ 2
        then gcpCount (Real.sqrt (k ^ 2 - (m : ℝ) ^ 2)) N else 0 := by
  by_cases hk : 0 ≤ k
  · rw [gcpCount_succ hk N]; symm
    refine (tsum_eq_sum (s := Finset.Icc (-⌊k⌋) ⌊k⌋) fun m hm ↦ ?_).trans
      (Finset.sum_congr rfl fun m hm ↦ ?_)
    · exact ite_eq_right_iff.mpr fun h ↦ absurd ((int_sq_le_iff_mem_Icc hk m).mp h.2) hm
    · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, (int_sq_le_iff_mem_Icc hk m).mpr hm⟩ h
  · rw [gcpCount_of_neg (lt_of_not_ge hk)]; symm; simp [hk]

end SliceRecurrence

/-! ### Area-Indexed Memoization -/

section AreaMemoization

/-- Area-indexed count `\hat{C}(q, N)` for squared radius `q : ℤ` (`0` for `q < 0`). -/
def gcpArea (q : ℤ) : ℕ → ℕ
  | 0 => if q < 0 then 0 else 1
  | 1 => if q < 0 then 0 else 1 + 2 * Nat.sqrt q.toNat
  | N + 2 =>
    if q < 0 then 0
    else ∑ m ∈ Finset.Icc (-(Nat.sqrt q.toNat : ℤ)) (Nat.sqrt q.toNat : ℤ),
      gcpArea (q - m ^ 2) (N + 1)

/-- Negative squared radius gives zero in `gcpArea`. -/
@[simp]
theorem gcpArea_of_neg {q : ℤ} (hq : q < 0) : ∀ N : ℕ, gcpArea q N = 0
  | 0 | 1 | _ + 2 => by dsimp [gcpArea]; split_ifs; rfl

/-- Zero-dimensional evaluation of `gcpArea` for `0 ≤ q`. -/
@[simp]
theorem gcpArea_zero_dim {q : ℤ} (hq : 0 ≤ q) : gcpArea q 0 = 1 := by
  dsimp [gcpArea]; split_ifs <;> first | rfl | omega

/-- One-dimensional evaluation of `gcpArea` for `0 ≤ q`. -/
theorem gcpArea_one {q : ℤ} (hq : 0 ≤ q) : gcpArea q 1 = 1 + 2 * Nat.sqrt q.toNat := by
  dsimp [gcpArea]; split_ifs <;> first | rfl | omega

/-- Recurrence relation for `gcpArea` at `N + 1` for every `N : ℕ` and `0 ≤ q`. -/
theorem gcpArea_succ {q : ℤ} (hq : 0 ≤ q) : ∀ N : ℕ,
    gcpArea q (N + 1) =
      ∑ m ∈ Finset.Icc (-(Nat.sqrt q.toNat : ℤ)) (Nat.sqrt q.toNat : ℤ),
        gcpArea (q - m ^ 2) N
  | 0 => by
    rw [gcpArea_one hq, Finset.sum_congr rfl (fun m hm ↦ gcpArea_zero_dim (by
      rw [Finset.mem_Icc] at hm
      have h1 : ((m.natAbs ^ 2 : ℕ) : ℤ) ≤ (q.toNat : ℤ) :=
        Int.ofNat_le.mpr (Nat.le_sqrt'.mp (by omega))
      have hm2 : m ^ 2 = ((m.natAbs ^ 2 : ℕ) : ℤ) := by rw [← Int.natAbs_sq m, Nat.cast_pow]
      omega))]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]; omega
  | _ + 1 => by dsimp [gcpArea]; split_ifs <;> first | rfl | omega

private lemma natFloor_sqrt_natCast (q : ℕ) : ⌊Real.sqrt q⌋₊ = Nat.sqrt q := by
  refine le_antisymm ?_ ?_
  · have h1 : (⌊Real.sqrt q⌋₊ : ℝ) ^ 2 ≤ (Real.sqrt q) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg q)] at h1; exact Nat.le_sqrt'.mpr (by exact_mod_cast h1)
  · rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
    have h1 : ((Nat.sqrt q : ℝ)) ^ 2 ≤ (Real.sqrt q) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg q)]; exact_mod_cast Nat.sqrt_le' q
    nlinarith [Real.sqrt_nonneg q, Nat.cast_nonneg (α := ℝ) (Nat.sqrt q)]

private lemma intFloor_sqrt_natCast (q : ℕ) : ⌊Real.sqrt q⌋ = (Nat.sqrt q : ℤ) := by
  rw [← Int.natCast_floor_eq_floor (Real.sqrt_nonneg _), natFloor_sqrt_natCast]

/-- Exact identification `gcpArea q N = gcpCount (Real.sqrt q) N` for `q : ℕ`. -/
theorem gcpArea_eq_gcpCount_sqrt (q N : ℕ) : gcpArea q N = gcpCount (Real.sqrt q) N := by
  induction N generalizing q with
  | zero => rw [gcpArea_zero_dim (Int.natCast_nonneg q), gcpCount_zero_dim]; simp [Real.sqrt_nonneg]
  | succ N ih =>
    rw [gcpArea_succ (Int.natCast_nonneg q) N, Int.toNat_natCast,
      gcpCount_succ (Real.sqrt_nonneg _) N, intFloor_sqrt_natCast]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hsq : m.natAbs ^ 2 ≤ q := Nat.le_sqrt'.mp (by omega)
    have hm2 : m ^ 2 = ((m.natAbs ^ 2 : ℕ) : ℤ) := by rw [← Int.natAbs_sq m, Nat.cast_pow]
    have hr : (Real.sqrt q) ^ 2 - (m : ℝ) ^ 2 = ((q - m.natAbs ^ 2 : ℕ) : ℝ) := by
      have hm2r : (m : ℝ) ^ 2 = ((m.natAbs ^ 2 : ℕ) : ℝ) := by simp
      rw [Real.sq_sqrt (Nat.cast_nonneg q), hm2r, Nat.cast_sub hsq]
    rw [show (q : ℤ) - m ^ 2 = ((q - m.natAbs ^ 2 : ℕ) : ℤ) by omega, hr]
    exact ih (q - m.natAbs ^ 2)

/-- Natural-radius identification `gcpCount (k : ℝ) N = gcpArea ((k : ℤ) ^ 2) N`. -/
theorem gcpCount_natCast_eq_gcpArea (k N : ℕ) : gcpCount (k : ℝ) N = gcpArea ((k : ℤ) ^ 2) N := by
  rw [show (k : ℝ) = Real.sqrt ((k ^ 2 : ℕ) : ℝ) by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)],
    ← gcpArea_eq_gcpCount_sqrt (k ^ 2) N, Nat.cast_pow]

end AreaMemoization

/-! ### Sparse Squares Kernel and Additive Discrete Convolution -/

section Convolution

/-- Sparse squares kernel `f(τ)`: `1` at `τ = 0`, `2` at nonzero squares `τ = n^2`, else `0`. -/
def sqKernel (τ : ℕ) : ℕ :=
  if τ = 0 then 1 else if Nat.sqrt τ * Nat.sqrt τ = τ then 2 else 0

/-- Evaluation of `sqKernel` at `0`. -/
@[simp]
theorem sqKernel_zero : sqKernel 0 = 1 := rfl

/-- Evaluation of `sqKernel` at nonzero perfect squares `n ^ 2` (`0 < n`). -/
theorem sqKernel_sq_of_pos {n : ℕ} (hn : 0 < n) : sqKernel (n ^ 2) = 2 := by
  have hne : n ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
  have hsq : Nat.sqrt (n ^ 2) * Nat.sqrt (n ^ 2) = n ^ 2 := by rw [Nat.sqrt_eq', pow_two]
  dsimp [sqKernel]; split_ifs <;> first | rfl | contradiction

/-- Evaluation of `sqKernel` at non-squares. -/
theorem sqKernel_of_not_isSquare {τ : ℕ} (hτ : ¬ IsSquare τ) : sqKernel τ = 0 := by
  have hne : τ ≠ 0 := by rintro rfl; exact hτ ⟨0, rfl⟩
  have hns : Nat.sqrt τ * Nat.sqrt τ ≠ τ := fun h ↦ hτ ⟨Nat.sqrt τ, h.symm⟩
  dsimp [sqKernel]; split_ifs <;> first | rfl | contradiction

/-- Equivalence between `sqKernel` and the `IsSquare`-based piecewise definition. -/
theorem sqKernel_eq_ite_isSquare (τ : ℕ) [Decidable (IsSquare τ)] :
    sqKernel τ = if τ = 0 then 1 else if IsSquare τ then 2 else 0 := by
  split_ifs with h0 hs
  · subst h0; rfl
  · obtain ⟨n, hn⟩ := hs.exists_sq
    rw [hn, sqKernel_sq_of_pos (Nat.pos_of_ne_zero (by rintro rfl; exact h0 (by simpa using hn)))]
  · exact sqKernel_of_not_isSquare hs

private lemma card_filter_natAbs_sq_eq {τ s : ℕ} (hτ : τ ≤ s ^ 2) :
    ((Finset.Icc (-(s : ℤ)) (s : ℤ)).filter fun m ↦ m.natAbs ^ 2 = τ).card = sqKernel τ := by
  by_cases h0 : τ = 0
  · subst h0
    have hfilt : ((Finset.Icc (-(s : ℤ)) (s : ℤ)).filter fun m ↦ m.natAbs ^ 2 = 0) = {0} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun hm ↦ Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp hm.2),
        fun hm ↦ hm ▸ ⟨⟨by omega, by omega⟩, rfl⟩⟩
    rw [hfilt, Finset.card_singleton, sqKernel_zero]
  · by_cases hs : IsSquare τ
    · obtain ⟨n, hn⟩ := hs.exists_sq
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact h0 (by simpa using hn))
      have hns : n ≤ s := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hn ▸ hτ)
      have hfilt : ((Finset.Icc (-(s : ℤ)) (s : ℤ)).filter fun m ↦ m.natAbs ^ 2 = τ) =
          {(n : ℤ), -(n : ℤ)} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton, hn]
        refine ⟨fun ⟨_, hm2⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨⟨by omega,
          by omega⟩, by simp⟩⟩
        have hm : m.natAbs = n := Nat.pow_left_injective (by decide) hm2
        rcases Int.natAbs_eq m with hp | hn' <;> [left; right] <;> omega
      rw [hfilt, Finset.card_pair (by omega : (n : ℤ) ≠ -(n : ℤ)), hn, sqKernel_sq_of_pos hn0]
    · have hfilt : ((Finset.Icc (-(s : ℤ)) (s : ℤ)).filter fun m ↦ m.natAbs ^ 2 = τ) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun _ hm2 ↦ hs ⟨m.natAbs, by simpa [pow_two] using hm2.symm⟩
      rw [hfilt, Finset.card_empty, sqKernel_of_not_isSquare hs]

/-- Sparse-kernel convolution form of the area recurrence for `q ≤ k ^ 2`. -/
theorem gcpArea_succ_eq_sum {q k : ℕ} (hqk : q ≤ k ^ 2) (N : ℕ) :
    gcpArea q (N + 1) =
      ∑ τ ∈ Finset.Icc 0 (k ^ 2), sqKernel τ * gcpArea ((q : ℤ) - (τ : ℤ)) N := by
  rw [gcpArea_succ (Int.natCast_nonneg q) N, Int.toNat_natCast]
  have hsub : Finset.Icc (-(Nat.sqrt q : ℤ)) (Nat.sqrt q : ℤ) ⊆
      Finset.Icc (-(k : ℤ)) (k : ℤ) := by
    have hsk : Nat.sqrt q ≤ k := (Nat.sqrt_le_sqrt hqk).trans (by rw [Nat.sqrt_eq'])
    intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  have hpad :
      ∑ m ∈ Finset.Icc (-(Nat.sqrt q : ℤ)) (Nat.sqrt q : ℤ), gcpArea ((q : ℤ) - m ^ 2) N =
        ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), gcpArea ((q : ℤ) - m ^ 2) N := by
    refine Finset.sum_subset hsub fun m _ hm_not ↦ gcpArea_of_neg ?_ N
    rw [Finset.mem_Icc] at hm_not
    have hlt : Nat.sqrt q < m.natAbs := by omega
    have hqlt : (q : ℤ) < ((m.natAbs ^ 2 : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (by by_contra! hle; exact hlt.not_ge (Nat.le_sqrt'.mpr hle))
    have hm2 : m ^ 2 = ((m.natAbs ^ 2 : ℕ) : ℤ) := by rw [← Int.natAbs_sq m, Nat.cast_pow]
    omega
  rw [hpad, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc (-(k : ℤ)) (k : ℤ)) (t := Finset.Icc 0 (k ^ 2))
    (g := fun m : ℤ ↦ m.natAbs ^ 2)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.pow_le_pow_left (by
      rw [Finset.mem_Icc] at hm; omega) 2⟩)
    (fun m ↦ gcpArea ((q : ℤ) - m ^ 2) N)]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [Finset.sum_congr rfl (fun m hm ↦ by
    rw [show m ^ 2 = (τ : ℤ) by rw [← (Finset.mem_filter.mp hm).2, Nat.cast_pow, Int.natAbs_sq]]),
    Finset.sum_const, smul_eq_mul, card_filter_natAbs_sq_eq (Finset.mem_Icc.mp hτ).2]

/-- Self-indexed sparse-kernel convolution form over `τ ∈ Finset.Icc 0 q`. -/
theorem gcpArea_succ_eq_sum_self (q N : ℕ) :
    gcpArea q (N + 1) = ∑ τ ∈ Finset.Icc 0 q, sqKernel τ * gcpArea (q - τ : ℕ) N := by
  have hqk : q ≤ q ^ 2 := by nlinarith
  rw [gcpArea_succ_eq_sum hqk N, Finset.sum_congr rfl (fun τ hτ ↦
    congrArg (sqKernel τ * gcpArea · N) (Nat.cast_sub (Finset.mem_Icc.mp hτ).2))]
  symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right hqk) fun τ _ hτ_not ↦ ?_
  rw [Finset.mem_Icc] at hτ_not; rw [gcpArea_of_neg (by omega) N, mul_zero]

/-- Exact identification of `gcpArea (·, N + 1)` with Mathlib's `ℕ`-indexed additive discrete
convolution `(sqKernel ⋆ᵣ₊ gcpArea (·, N))`. -/
theorem gcpArea_eq_addRingConvolution (q N : ℕ) :
    (gcpArea q (N + 1) : ℤ) =
      ((fun τ : ℕ ↦ (sqKernel τ : ℤ)) ⋆ᵣ₊ (fun τ : ℕ ↦ (gcpArea τ N : ℤ))) q := by
  rw [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal,
    gcpArea_succ_eq_sum_self q N, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun ab _ ↦ ab.1)
    (fun ab hab ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      rw [Finset.mem_antidiagonal] at hab; omega⟩)
    (fun _ hab₁ _ hab₂ h ↦ Prod.ext h (by rw [Finset.mem_antidiagonal] at hab₁ hab₂; omega))
    (fun τ hτ ↦ ⟨(τ, q - τ), Finset.mem_antidiagonal.mpr (by
      rw [Finset.mem_Icc] at hτ; omega), rfl⟩)
    (fun ab hab ↦ by
      rw [Finset.mem_antidiagonal] at hab; rw [show ab.2 = q - ab.1 by omega, Nat.cast_mul])

private lemma nat_sqrt_three : Nat.sqrt 3 = 1 := (Nat.eq_sqrt.mpr (by decide)).symm
private lemma nat_sqrt_four : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
private lemma sum_Icc_zero_eq_range (q : ℕ) (f : ℕ → ℕ) :
    ∑ τ ∈ Finset.Icc 0 q, f τ = ∑ τ ∈ Finset.range (q + 1), f τ := by congr 1; ext τ; simp

/-- Concrete 2D Gauss circle count check at radius `k = 1`: `gcpCount 1 2 = 5`. -/
theorem gcpCount_one_two : gcpCount 1 2 = 5 := by
  have h : gcpCount 1 2 = gcpArea ((1 : ℕ) : ℤ) 2 := by simpa using gcpCount_natCast_eq_gcpArea 1 2
  rw [h, gcpArea_succ_eq_sum_self 1 1]
  norm_num [sum_Icc_zero_eq_range, Finset.sum_range_succ, sqKernel, gcpArea_one]

/-- Concrete 2D Gauss circle count check at radius `k = 2`: `gcpCount 2 2 = 13`. -/
theorem gcpCount_two_two : gcpCount 2 2 = 13 := by
  have h : gcpCount 2 2 = gcpArea ((4 : ℕ) : ℤ) 2 := by simpa using gcpCount_natCast_eq_gcpArea 2 2
  rw [h, gcpArea_succ_eq_sum_self 4 1]
  norm_num [sum_Icc_zero_eq_range, Finset.sum_range_succ, sqKernel, gcpArea_one,
    nat_sqrt_three, nat_sqrt_four]

end Convolution

/-! ### Zero-Padded DFT Convolution Theorem and Wrap-Around Counterexample -/

section ZeroPadDFT

/-- Zero-padding of `f : ℕ → ℂ` on `[0, M]` into `ZMod L → ℂ`, setting values beyond `M` to `0`. -/
def zeroPad (M L : ℕ) (f : ℕ → ℂ) : ZMod L → ℂ :=
  fun j ↦ if j.val ≤ M then f j.val else 0

/-- Pointwise evaluation of `zeroPad`. -/
@[simp, grind =]
lemma zeroPad_apply (M L : ℕ) (f : ℕ → ℂ) (j : ZMod L) :
    zeroPad M L f j = if j.val ≤ M then f j.val else 0 := rfl

private lemma val_sub_of_lt {L : ℕ} [NeZero L] {a b : ZMod L} (h : a.val < b.val) :
    (a - b).val = L + a.val - b.val := by
  have : NeZero b := ⟨by rintro rfl; simp at h⟩
  have := ZMod.val_lt b
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero, Nat.mod_eq_of_lt (by omega)]; omega

private lemma cyclicConv_eq_zero_of_lt {d₁ d₂ L : ℕ} [NeZero L]
    {u v : ZMod L → ℂ} (hu : ∀ j : ZMod L, d₁ < j.val → u j = 0)
    (hv : ∀ j : ZMod L, d₂ < j.val → v j = 0) {j : ZMod L} (hj : d₁ + d₂ < j.val) :
    ZMod.cyclicConv u v j = 0 := by
  rw [ZMod.cyclicConv_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases ht : d₁ < t.val
  · simp [hu t ht]
  · have : d₂ < (j - t).val := by
      have := ZMod.val_lt j
      by_cases hjt : t.val ≤ j.val
      · rw [ZMod.val_sub hjt]; omega
      · rw [val_sub_of_lt (lt_of_not_ge hjt)]; omega
    simp [hv (j - t) this]

private lemma cyclicConv_natCast_eq_sum {d₁ d₂ L : ℕ} [NeZero L] (hL : d₁ + d₂ + 1 ≤ L)
    {u v : ZMod L → ℂ} (hu : ∀ j : ZMod L, d₁ < j.val → u j = 0)
    (hv : ∀ j : ZMod L, d₂ < j.val → v j = 0) {q : ℕ} (hq : q ≤ d₁ + d₂) :
    ZMod.cyclicConv u v (q : ZMod L) =
      ∑ τ ∈ Finset.Icc 0 q, u (τ : ZMod L) * v ((q - τ : ℕ) : ZMod L) := by
  have hqL : q < L := by omega
  have hvalq : (q : ZMod L).val = q := ZMod.val_natCast_of_lt hqL
  rw [ZMod.cyclicConv_apply]
  have hfilter : ∑ t : ZMod L, u t * v ((q : ZMod L) - t) =
      ∑ t ∈ Finset.univ.filter (fun t : ZMod L ↦ t.val ≤ q), u t * v ((q : ZMod L) - t) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht_not ↦ ?_
    have hqt : q < t.val :=
      lt_of_not_ge fun h ↦ ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    by_cases ht1 : d₁ < t.val
    · simp [hu t ht1]
    · have hsub : d₂ < ((q : ZMod L) - t).val := by
        rw [val_sub_of_lt (by rwa [hvalq]), hvalq]; omega
      simp [hv ((q : ZMod L) - t) hsub]
  rw [hfilter]
  refine Finset.sum_bij (fun t _ ↦ t.val)
    (fun t ht ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ _ _ h ↦ ZMod.val_injective L h)
    (fun τ hτ ↦ by
      have hτL : τ < L := (Finset.mem_Icc.mp hτ).2.trans_lt hqL
      exact ⟨(τ : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast_of_lt hτL]; exact (Finset.mem_Icc.mp hτ).2⟩,
        ZMod.val_natCast_of_lt hτL⟩)
    (fun t ht ↦ by
      have ht_eq : (t.val : ZMod L) = t := ZMod.natCast_zmod_val t
      rw [ht_eq, show (q : ZMod L) - t = ((q - t.val : ℕ) : ZMod L) by
        rw [Nat.cast_sub (Finset.mem_filter.mp ht).2, ht_eq]])

private lemma cyclicConv_zeroPad_eq_sum_trunc {d₁ d₂ L : ℕ} [NeZero L] (hL : d₁ + d₂ + 1 ≤ L)
    (f g : ℕ → ℂ) {q : ℕ} (hq : q ≤ d₁ + d₂) :
    ZMod.cyclicConv (zeroPad d₁ L f) (zeroPad d₂ L g) (q : ZMod L) =
      ∑ τ ∈ Finset.Icc 0 q,
        (if τ ≤ d₁ then f τ else 0) * (if q - τ ≤ d₂ then g (q - τ) else 0) := by
  have hu : ∀ j : ZMod L, d₁ < j.val → zeroPad d₁ L f j = 0 := fun j hj ↦ by simp [hj.not_ge]
  have hv : ∀ j : ZMod L, d₂ < j.val → zeroPad d₂ L g j = 0 := fun j hj ↦ by simp [hj.not_ge]
  rw [cyclicConv_natCast_eq_sum hL hu hv hq]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hτL : τ < L := (Finset.mem_Icc.mp hτ).2.trans_lt (by omega)
  have hqτL : q - τ < L := (Nat.sub_le q τ).trans_lt (by omega)
  simp [ZMod.val_natCast_of_lt hτL, ZMod.val_natCast_of_lt hqτL]

/-- Linear convolution recovery from zero-padded cyclic convolution for sequences supported on
`[0, d₁]` and `[0, d₂]` when `L ≥ d₁ + d₂ + 1`. -/
theorem cyclicConv_zeroPad_eq_sum {d₁ d₂ L : ℕ} [NeZero L] (hL : d₁ + d₂ + 1 ≤ L)
    {f g : ℕ → ℂ} (hf : ∀ n, d₁ < n → f n = 0) (hg : ∀ n, d₂ < n → g n = 0)
    {q : ℕ} (hq : q ≤ d₁ + d₂) :
    ZMod.cyclicConv (zeroPad d₁ L f) (zeroPad d₂ L g) (q : ZMod L) =
      ∑ τ ∈ Finset.Icc 0 q, f τ * g (q - τ) := by
  rw [cyclicConv_zeroPad_eq_sum_trunc hL f g hq]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ (hf τ (lt_of_not_ge h)).symm,
    ite_eq_left_iff.mpr fun h ↦ (hg (q - τ) (lt_of_not_ge h)).symm]

/-- Prefix linear convolution recovery from zero-padded cyclic convolution without tail-vanishing
hypotheses when `q ≤ d₁`, `q ≤ d₂`, and `L ≥ d₁ + d₂ + 1`. -/
theorem cyclicConv_zeroPad_eq_sum_of_le {d₁ d₂ L : ℕ} [NeZero L] (hL : d₁ + d₂ + 1 ≤ L)
    (f g : ℕ → ℂ) {q : ℕ} (hq₁ : q ≤ d₁) (hq₂ : q ≤ d₂) :
    ZMod.cyclicConv (zeroPad d₁ L f) (zeroPad d₂ L g) (q : ZMod L) =
      ∑ τ ∈ Finset.Icc 0 q, f τ * g (q - τ) := by
  rw [cyclicConv_zeroPad_eq_sum_trunc hL f g (hq₁.trans (Nat.le_add_right _ _))]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  simp [(Finset.mem_Icc.mp hτ).2.trans hq₁, (Nat.sub_le q τ).trans hq₂]

private lemma idft_pow_mul_dft {L : ℕ} [NeZero L] (u v : ZMod L → ℂ) (m : ℕ) :
    ZMod.dft.symm ((ZMod.dft u) ^ m * ZMod.dft v) = (ZMod.cyclicConv u)^[m] v := by
  induction m with
  | zero => simp [ZMod.dft.symm_apply_apply]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ← ZMod.dft.apply_symm_apply ((ZMod.dft u) ^ m * ZMod.dft v), ih,
      ← ZMod.dft_cyclicConv, ZMod.dft.symm_apply_apply, Function.iterate_succ_apply']

/-- Single-step DFT convolution theorem recovering `gcpArea q (N + 1)` on `0 ≤ q ≤ k ^ 2`
whenever `L ≥ 2 * k ^ 2 + 1`. -/
theorem cyclicConv_zeroPad_step {k q L : ℕ} [NeZero L] (hq : q ≤ k ^ 2)
    (hL : 2 * k ^ 2 + 1 ≤ L) (N : ℕ) :
    ZMod.dft.symm (ZMod.dft (zeroPad (k ^ 2) L (fun τ ↦ (sqKernel τ : ℂ))) *
        ZMod.dft (zeroPad (k ^ 2) L (fun r ↦ (gcpArea r N : ℂ)))) (q : ZMod L) =
      (gcpArea q (N + 1) : ℂ) := by
  rw [← ZMod.dft_cyclicConv, ZMod.dft.symm_apply_apply,
    cyclicConv_zeroPad_eq_sum_of_le (by omega) _ _ hq hq,
    gcpArea_succ_eq_sum_self q N, Nat.cast_sum]
  simp only [Nat.cast_mul]

/-- Iterated `(N - 1)`-fold DFT convolution theorem recovering `gcpArea q N` on `0 ≤ q ≤ k ^ 2`
for `N ≥ 1` whenever `L ≥ N * k ^ 2 + 1`. -/
theorem cyclicConv_zeroPad_iter {N k q L : ℕ} [NeZero L] (hN : 1 ≤ N) (hq : q ≤ k ^ 2)
    (hL : N * k ^ 2 + 1 ≤ L) :
    ZMod.dft.symm ((ZMod.dft (zeroPad (k ^ 2) L (fun τ ↦ (sqKernel τ : ℂ)))) ^ (N - 1) *
        ZMod.dft (zeroPad (k ^ 2) L (fun r ↦ (gcpArea r 1 : ℂ)))) (q : ZMod L) =
      (gcpArea q N : ℂ) := by
  let u : ZMod L → ℂ := zeroPad (k ^ 2) L (fun τ ↦ (sqKernel τ : ℂ))
  let v₀ : ZMod L → ℂ := zeroPad (k ^ 2) L (fun r ↦ (gcpArea r 1 : ℂ))
  have hinv : ∀ m : ℕ, (m + 1) * k ^ 2 + 1 ≤ L →
      (∀ j : ZMod L, (m + 1) * k ^ 2 < j.val → ((ZMod.cyclicConv u)^[m] v₀) j = 0) ∧
      (∀ r ≤ k ^ 2, ((ZMod.cyclicConv u)^[m] v₀) (r : ZMod L) = (gcpArea r (m + 1) : ℂ)) := by
    intro m; induction m with
    | zero =>
      intro hLm; simp only [Nat.zero_add, one_mul, Function.iterate_zero, id_eq] at hLm ⊢
      exact ⟨fun j hj ↦ by simp [v₀, hj.not_ge], fun r hr ↦ by
        simp only [v₀, zeroPad_apply, ZMod.val_natCast_of_lt (by omega : r < L), hr, ↓reduceIte]⟩
    | succ m ih =>
      intro hLm
      obtain ⟨ih_supp, ih_val⟩ := ih (by nlinarith)
      have hu_supp : ∀ j : ZMod L, k ^ 2 < j.val → u j = 0 := fun j hj ↦ by simp [u, hj.not_ge]
      rw [Function.iterate_succ_apply']
      refine ⟨fun j hj ↦ cyclicConv_eq_zero_of_lt hu_supp ih_supp (by nlinarith), fun r hr ↦ ?_⟩
      rw [cyclicConv_natCast_eq_sum (by nlinarith) hu_supp ih_supp
          (hr.trans (Nat.le_add_right _ _)), gcpArea_succ_eq_sum_self r (m + 1), Nat.cast_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτr : τ ≤ r := (Finset.mem_Icc.mp hτ).2
      rw [ih_val (r - τ) ((Nat.sub_le r τ).trans hr), Nat.cast_mul]
      simp only [u, zeroPad_apply, ZMod.val_natCast_of_lt (by nlinarith : τ < L),
        hτr.trans hr, ↓reduceIte]
  rw [idft_pow_mul_dft]
  have heq := (hinv (N - 1) (by rwa [Nat.sub_add_cancel hN])).2 q hq
  rwa [Nat.sub_add_cancel hN] at heq

private def zeroPadNat (M L : ℕ) (f : ℕ → ℕ) (j : ZMod L) : ℕ :=
  if j.val ≤ M then f j.val else 0

private def cyclicConvNat {L : ℕ} [NeZero L] (a b : ZMod L → ℕ) (j : ZMod L) : ℕ :=
  ∑ t : ZMod L, a t * b (j - t)

private lemma zeroPad_natCast (M L : ℕ) (f : ℕ → ℕ) :
    zeroPad M L (fun n ↦ (f n : ℂ)) = fun j ↦ (zeroPadNat M L f j : ℂ) := by
  ext j; simp only [zeroPad_apply, zeroPadNat]; split_ifs <;> simp

private lemma cyclicConv_natCast {L : ℕ} [NeZero L] (a b : ZMod L → ℕ) :
    ZMod.cyclicConv (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) =
      fun j ↦ (cyclicConvNat a b j : ℂ) := by
  ext j; simp [ZMod.cyclicConv_apply, cyclicConvNat]

private lemma gcpArea_zero_succ (N : ℕ) : gcpArea 0 (N + 1) = 1 := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [show gcpArea 0 (N + 1 + 1) = gcpArea ((0 : ℕ) : ℤ) (N + 1 + 1) from rfl,
      gcpArea_succ_eq_sum_self 0 (N + 1)]
    simp [ih]

private lemma sqKernel_le_four {n : ℕ} (hn : n ≤ 4) :
    sqKernel n = if n = 0 then 1 else if n = 1 ∨ n = 4 then 2 else 0 := by
  interval_cases n <;> simp [sqKernel, nat_sqrt_three, nat_sqrt_four]

private lemma gcpArea_one_le_four {n : ℕ} (hn : n ≤ 4) :
    gcpArea (n : ℤ) 1 = if n = 0 then 1 else if n = 4 then 5 else 3 := by
  interval_cases n <;> simp [gcpArea_one, nat_sqrt_three, nat_sqrt_four]

/-- Wrap-around counterexamples showing that zero-padding to `L = N * k ^ 2` fails at `q = 0`:
for `(N, k, L) = (2, 1, 2)` the IDFT evaluates to `7 ≠ 1 = gcpArea 0 2`, and for
`(N, k, L) = (3, 2, 12)` it evaluates to `21 ≠ 1 = gcpArea 0 3`, while padding to `N * k ^ 2 + 1`
recovers `1`. -/
theorem gcp_fft_length_mul_sq_wraparound :
    (ZMod.dft.symm ((ZMod.dft (zeroPad (1 ^ 2) 2 (fun τ ↦ (sqKernel τ : ℂ)))) ^ (2 - 1) *
        ZMod.dft (zeroPad (1 ^ 2) 2 (fun r ↦ (gcpArea r 1 : ℂ)))) (0 : ZMod 2) = 7 ∧
      (7 : ℂ) ≠ (gcpArea 0 2 : ℂ) ∧
      ZMod.dft.symm ((ZMod.dft (zeroPad (1 ^ 2) 3 (fun τ ↦ (sqKernel τ : ℂ)))) ^ (2 - 1) *
        ZMod.dft (zeroPad (1 ^ 2) 3 (fun r ↦ (gcpArea r 1 : ℂ)))) (0 : ZMod 3) = 1) ∧
    (ZMod.dft.symm ((ZMod.dft (zeroPad (2 ^ 2) 12 (fun τ ↦ (sqKernel τ : ℂ)))) ^ (3 - 1) *
        ZMod.dft (zeroPad (2 ^ 2) 12 (fun r ↦ (gcpArea r 1 : ℂ)))) (0 : ZMod 12) = 21 ∧
      (21 : ℂ) ≠ (gcpArea 0 3 : ℂ) ∧
      ZMod.dft.symm ((ZMod.dft (zeroPad (2 ^ 2) 13 (fun τ ↦ (sqKernel τ : ℂ)))) ^ (3 - 1) *
        ZMod.dft (zeroPad (2 ^ 2) 13 (fun r ↦ (gcpArea r 1 : ℂ)))) (0 : ZMod 13) = 1) := by
  have hc2 : (gcpArea 0 2 : ℂ) = 1 := by simp [gcpArea_zero_succ 1]
  have hc3 : (gcpArea 0 3 : ℂ) = 1 := by simp [gcpArea_zero_succ 2]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [idft_pow_mul_dft, zeroPad_natCast, zeroPad_natCast]
    simp only [Nat.reduceSub, Function.iterate_one, cyclicConv_natCast, one_pow]
    have hval : cyclicConvNat (zeroPadNat 1 2 sqKernel)
        (zeroPadNat 1 2 (fun r ↦ gcpArea r 1)) (0 : ZMod 2) = 7 := by decide
    simp [hval]
  · rw [hc2]; norm_num
  · simpa [hc2] using cyclicConv_zeroPad_iter (N := 2) (k := 1) (q := 0) (L := 3)
      (by decide) (by decide) (by decide)
  · rw [idft_pow_mul_dft, zeroPad_natCast, zeroPad_natCast]
    simp only [Nat.reduceSub, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, cyclicConv_natCast, Nat.reducePow]
    let u' : ZMod 12 → ℕ := fun t ↦
      if t.val ≤ 4 then if t.val = 0 then 1 else if t.val = 1 ∨ t.val = 4 then 2 else 0 else 0
    let v' : ZMod 12 → ℕ :=
      fun t ↦ if t.val ≤ 4 then if t.val = 0 then 1 else if t.val = 4 then 5 else 3 else 0
    have hu : zeroPadNat 4 12 sqKernel = u' := by
      ext t; by_cases ht : t.val ≤ 4 <;> simp [zeroPadNat, u', ht, sqKernel_le_four]
    have hv : zeroPadNat 4 12 (fun r ↦ gcpArea r 1) = v' := by
      ext t; by_cases ht : t.val ≤ 4
      · simp only [zeroPadNat, v', ht, ↓reduceIte, gcpArea_one_le_four ht]
      · simp only [zeroPadNat, v', ht, ↓reduceIte]
    rw [hu, hv]
    have hval : cyclicConvNat u' (cyclicConvNat u' v') (0 : ZMod 12) = 21 := by decide
    simp [hval]
  · rw [hc3]; norm_num
  · simpa [hc3] using cyclicConv_zeroPad_iter (N := 3) (k := 2) (q := 0) (L := 13)
      (by decide) (by decide) (by decide)

end ZeroPadDFT

end Papers.arxiv_2606_04358
