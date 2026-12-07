module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.BlockedMALA
public import Papers.arxiv_2409_09810.LocalPotentials

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Four-Color Parity Schedule, Kernel Commutation, and Parallel Local MLwG

Four-color parity partition of the `(n / m) × (n / m)` block grid, cardinality bound
`⌊n / (2m)⌋² ≤ |𝒰_c|`, same-color block separation under `2r < m`, within-color conditional
independence and Markov kernel commutation, simultaneous parallel color updates, and exact
equivalence and posterior invariance of the Local & Parallel MLwG algorithm (`\label{alg:loc_TV}`)
with the four-color sequential MLwG sweep (`\label{alg:MLwG}`).

## Main declarations

* `Papers.«arxiv-2409.09810».colorBlockClass`, `Papers.«arxiv-2409.09810».colorBlockSet`,
  `Papers.«arxiv-2409.09810».colorBlockList`, `Papers.«arxiv-2409.09810».fourColorOrder`,
  `Papers.«arxiv-2409.09810».card_colorBlockSet_ge`,
  `Papers.«arxiv-2409.09810».disjoint_blockPhi_blockPixels_of_same_color`: four-color parity
  partition, lower bound `\label{eq:num_par_upd}`, and disjointness of `Φ_i` and block `j` for
  distinct same-color blocks when `2r < m`.
* `Papers.«arxiv-2409.09810».blockGrad_updateImageBlock_of_same_color`,
  `Papers.«arxiv-2409.09810».mlwgAcceptProb_updateImageBlock_of_same_color`,
  `Papers.«arxiv-2409.09810».mlwgBlockStep_comm_of_same_color`,
  `Papers.«arxiv-2409.09810».mlwgBlockKernel_comp_comm_of_same_color`: within-color conditional
  independence and exact commutation of single-block MLwG kernels.
* `Papers.«arxiv-2409.09810».parallelColorStep`, `Papers.«arxiv-2409.09810».parallelColorKernel`,
  `Papers.«arxiv-2409.09810».localParallelColorKernel`,
  `Papers.«arxiv-2409.09810».parallelColorKernel_eq_mlwgListKernel`,
  `Papers.«arxiv-2409.09810».parallelMLwGCycleKernel`,
  `Papers.«arxiv-2409.09810».localParallelMLwGCycleKernel`,
  `Papers.«arxiv-2409.09810».invariant_parallelMLwGCycleKernel`,
  `Papers.«arxiv-2409.09810».parallelMLwGCycleKernel_eq_mlwgListKernel_fourColor`: simultaneous
  parallel color updates, exact kernel identity with sequential execution of `𝒰_c`, four-round
  local & parallel cycle kernel, and stationarity of `smoothedPosteriorMeasure`.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 2.2 (`\label{fig:upd_sched}`, lines 330–341) and
  Section 5.3 (`\label{eq:num_par_upd}`, `\label{alg:loc_TV}`, lines 642–682).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)
local notation:max "GridMat " k:max => Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ
local notation:max "BlockIdx " n:max m:max => Fin (n / m) × Fin (n / m)

/-! ### Section 1: Four-Color Parity Partition and Same-Color Separation -/

section FourColorPartition

/-- Four-color parity class `(i.1 % 2, i.2 % 2) : Fin 2 × Fin 2` of a block index `i`. -/
def colorBlockClass {k : ℕ} (i : Fin k × Fin k) : Fin 2 × Fin 2 :=
  (⟨i.1.1 % 2, Nat.mod_lt _ two_pos⟩, ⟨i.2.1 % 2, Nat.mod_lt _ two_pos⟩)

/-- Defining formula for `colorBlockClass`. -/
theorem colorBlockClass_def {k : ℕ} (i : Fin k × Fin k) :
    colorBlockClass i = (⟨i.1.1 % 2, Nat.mod_lt _ two_pos⟩, ⟨i.2.1 % 2, Nat.mod_lt _ two_pos⟩) :=
  by rfl

/-- Finset `𝒰_c` of all `(n / m) × (n / m)` blocks belonging to parity class `c`. -/
def colorBlockSet (n m : ℕ) (c : Fin 2 × Fin 2) : Finset (BlockIdx n m) :=
  Finset.univ.filter fun i ↦ colorBlockClass i = c

@[simp, grind =] theorem mem_colorBlockSet (n m : ℕ) (c : Fin 2 × Fin 2) (i : BlockIdx n m) :
    i ∈ colorBlockSet n m c ↔ colorBlockClass i = c := by simp [colorBlockSet]

/-- Ordered list of blocks in color class `c`, induced from `mlwgCanonicalBlocks n m`. -/
def colorBlockList (n m : ℕ) (c : Fin 2 × Fin 2) : List (BlockIdx n m) :=
  (mlwgCanonicalBlocks n m).filter fun i ↦ decide (colorBlockClass i = c)

/-- Defining formula for `colorBlockList`. -/
theorem colorBlockList_def (n m : ℕ) (c : Fin 2 × Fin 2) :
    colorBlockList n m c =
      (mlwgCanonicalBlocks n m).filter fun i ↦ decide (colorBlockClass i = c) := by rfl

/-- Canonical four-color sweep order `[(0, 0), (1, 0), (0, 1), (1, 1)]` matching
`𝒰₁, 𝒰₂, 𝒰₃, 𝒰₄` in `Graphics/par_upd_3.pdf`. -/
def fourColorOrder : List (Fin 2 × Fin 2) := [(0, 0), (1, 0), (0, 1), (1, 1)]

/-- Defining formula for `fourColorOrder`. -/
theorem fourColorOrder_def : fourColorOrder = [(0, 0), (1, 0), (0, 1), (1, 1)] := by rfl

/-- Distinct color classes `c₁ ≠ c₂` are pairwise disjoint. -/
theorem disjoint_colorBlockSet (n m : ℕ) {c₁ c₂ : Fin 2 × Fin 2} (h : c₁ ≠ c₂) :
    Disjoint (colorBlockSet n m c₁) (colorBlockSet n m c₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_colorBlockSet] at h1 h2
  exact h (h1.symm.trans h2)

/-- Every block `i` belongs to the color class `colorBlockClass i`. -/
theorem mem_colorBlockSet_colorBlockClass (n m : ℕ) (i : BlockIdx n m) :
    i ∈ colorBlockSet n m (colorBlockClass i) :=
  (mem_colorBlockSet n m _ i).mpr rfl

/-- `colorBlockList n m c` has no duplicate blocks. -/
theorem nodup_colorBlockList (n m : ℕ) (c : Fin 2 × Fin 2) : (colorBlockList n m c).Nodup :=
  (nodup_mlwgCanonicalBlocks n m).filter _

/-- Membership in `colorBlockList n m c` agrees with membership in `colorBlockSet n m c`. -/
@[simp, grind =] theorem mem_colorBlockList_iff (n m : ℕ) (c : Fin 2 × Fin 2) (i : BlockIdx n m) :
    i ∈ colorBlockList n m c ↔ i ∈ colorBlockSet n m c := by
  rw [colorBlockList_def, List.mem_filter, mem_colorBlockSet]
  simp [mem_mlwgCanonicalBlocks]

/-- Converting `colorBlockList n m c` to a `Finset` recovers `colorBlockSet n m c`. -/
@[simp] theorem toFinset_colorBlockList (n m : ℕ) (c : Fin 2 × Fin 2) :
    (colorBlockList n m c).toFinset = colorBlockSet n m c := by
  ext i; rw [List.mem_toFinset, mem_colorBlockList_iff]

/-- Flattening `colorBlockList n m` across `fourColorOrder` is a permutation of
`mlwgCanonicalBlocks n m`. -/
theorem flatten_colorBlockList_perm (n m : ℕ) :
    (fourColorOrder.map (colorBlockList n m)).flatten.Perm (mlwgCanonicalBlocks n m) := by
  have hnodup_four : fourColorOrder.Nodup := by decide
  have hnodup_flat : (fourColorOrder.map (colorBlockList n m)).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨c, _, rfl⟩; exact nodup_colorBlockList n m c
    · rw [List.pairwise_map]
      refine hnodup_four.pairwise_of_forall_ne fun c₁ _ c₂ _ hne ↦ ?_
      rw [List.disjoint_left]
      intro i h1 h2
      rw [mem_colorBlockList_iff, mem_colorBlockSet] at h1 h2
      exact hne (h1.symm.trans h2)
  refine (List.perm_ext_iff_of_nodup hnodup_flat (nodup_mlwgCanonicalBlocks n m)).mpr fun i ↦ ?_
  simp only [mem_mlwgCanonicalBlocks, iff_true, List.mem_flatten, List.mem_map]
  refine ⟨colorBlockList n m (colorBlockClass i), ⟨colorBlockClass i, ?_, rfl⟩,
    (mem_colorBlockList_iff n m _ i).mpr (mem_colorBlockSet_colorBlockClass n m i)⟩
  rcases colorBlockClass i with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- Parallelism lower bound `\label{eq:num_par_upd}`: each of the four color classes contains at
least `⌊n / (2m)⌋²` blocks. -/
theorem card_colorBlockSet_ge (n m : ℕ) (c : Fin 2 × Fin 2) :
    (n / (2 * m)) ^ 2 ≤ (colorBlockSet n m c).card := by
  have hdiv : n / (2 * m) = (n / m) / 2 := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hdiv]
  let k := n / m
  let f : Fin (k / 2) × Fin (k / 2) → BlockIdx n m := fun p ↦
    (⟨2 * p.1.1 + c.1.1, by have := p.1.2; have := c.1.2; omega⟩,
     ⟨2 * p.2.1 + c.2.1, by have := p.2.2; have := c.2.2; omega⟩)
  have hmem : ∀ p ∈ (Finset.univ : Finset (Fin (k / 2) × Fin (k / 2))),
      f p ∈ colorBlockSet n m c := fun p _ ↦ by
    rw [mem_colorBlockSet, colorBlockClass_def]
    ext <;> dsimp [f] <;> [have := c.1.2; have := c.2.2] <;> omega
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin (k / 2) × Fin (k / 2))) := by
    intro p₁ _ p₂ _ heq
    have h1 := congrArg (fun q : BlockIdx n m ↦ q.1.1) heq
    have h2 := congrArg (fun q : BlockIdx n m ↦ q.2.1) heq
    dsimp [f] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  calc (k / 2) ^ 2 = (Finset.univ : Finset (Fin (k / 2) × Fin (k / 2))).card := by simp [sq]
    _ ≤ (colorBlockSet n m c).card := Finset.card_le_card_of_injOn f hmem hinj

/-- Distinct blocks in the same parity class lie outside Chebyshev radius `1` of each other. -/
theorem not_isWithinChebyshevRadius_one_of_same_color {k : ℕ} {i j : Fin k × Fin k}
    (hij : i ≠ j) (hcol : colorBlockClass i = colorBlockClass j) :
    ¬ IsWithinChebyshevRadius 1 i j := by
  intro hcheb
  rw [isWithinChebyshevRadius_iff, abs_sub_le_iff, abs_sub_le_iff] at hcheb
  have h1 : i.1.1 % 2 = j.1.1 % 2 := by
    have := congrArg (fun c : Fin 2 × Fin 2 ↦ c.1.1) hcol
    simpa [colorBlockClass_def] using this
  have h2 : i.2.1 % 2 = j.2.1 % 2 := by
    have := congrArg (fun c : Fin 2 × Fin 2 ↦ c.2.1) hcol
    simpa [colorBlockClass_def] using this
  exact hij (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Under `2 * r < m`, distinct same-color blocks `i ≠ j` have `blockPhi hm r i` completely
disjoint from `blockPixels hm j`. -/
theorem disjoint_blockPhi_blockPixels_of_same_color {n m r : ℕ} (hm : m ∣ n) (hrm : 2 * r < m)
    {i j : BlockIdx n m} (hij : i ≠ j) (hcol : colorBlockClass i = colorBlockClass j) :
    Disjoint (blockPhi hm r i) (blockPixels hm j) := by
  rw [Finset.disjoint_left]
  intro p hphi hpix
  rcases (mem_blockPhi hm r i p).mp hphi with ⟨u, hu⟩
  rcases (mem_blockPixels_iff_exists hm j p).mp hpix with ⟨v, rfl⟩
  rw [isWithinChebyshevRadius_iff, abs_sub_le_iff, abs_sub_le_iff] at hu
  have hu1 : (blockPixelEquiv hm (i, u)).1.1 = i.1.1 * m + u.1.1 := (blockPixelEquiv_def hm _).1
  have hu2 : (blockPixelEquiv hm (i, u)).2.1 = i.2.1 * m + u.2.1 := (blockPixelEquiv_def hm _).2
  have hv1 : (blockPixelEquiv hm (j, v)).1.1 = j.1.1 * m + v.1.1 := (blockPixelEquiv_def hm _).1
  have hv2 : (blockPixelEquiv hm (j, v)).2.1 = j.2.1 * m + v.2.1 := (blockPixelEquiv_def hm _).2
  rw [hu1, hu2, hv1, hv2] at hu
  have h1 : i.1.1 % 2 = j.1.1 % 2 := by
    simpa [colorBlockClass_def] using congrArg (fun c : Fin 2 × Fin 2 ↦ c.1.1) hcol
  have h2 : i.2.1 % 2 = j.2.1 % 2 := by
    simpa [colorBlockClass_def] using congrArg (fun c : Fin 2 × Fin 2 ↦ c.2.1) hcol
  have hsep : ∀ (a b c d : ℕ), c < m → d < m → a % 2 = b % 2 →
      (a * m + c : ℤ) - (b * m + d : ℤ) ≤ (2 * r : ℕ) →
      (b * m + d : ℤ) - (a * m + c : ℤ) ≤ (2 * r : ℕ) → a = b := by
    intro a b c d hc hd hmod hle1 hle2
    by_contra hne
    rcases (by omega : a + 2 ≤ b ∨ b + 2 ≤ a) with hab | hba
    · have hmle := Nat.mul_le_mul_right m hab
      have hmul : (a + 2) * m = a * m + m + m := by ring
      omega
    · have hmle := Nat.mul_le_mul_right m hba
      have hmul : (b + 2) * m = b * m + m + m := by ring
      omega
  have hc_eq := hsep i.1.1 j.1.1 u.1.1 v.1.1 u.1.2 v.1.2 h1 (by exact_mod_cast hu.1.1)
    (by exact_mod_cast hu.1.2)
  have hr_eq := hsep i.2.1 j.2.1 u.2.1 v.2.1 u.2.2 v.2.2 h2 (by exact_mod_cast hu.2.1)
    (by exact_mod_cast hu.2.2)
  exact hij (Prod.ext (Fin.ext hc_eq) (Fin.ext hr_eq))

/-- Updating block `j` leaves all pixels in `blockPhi hm r i` unchanged when `i ≠ j` share a
color class and `2 * r < m`. -/
theorem eqOn_blockPhi_updateImageBlock_of_same_color {n m r : ℕ} (hm : m ∣ n) (hrm : 2 * r < m)
    {i j : BlockIdx n m} (hij : i ≠ j) (hcol : colorBlockClass i = colorBlockClass j)
    (x : GridSpace n) (w : GridSpace m) :
    ∀ p ∈ blockPhi hm r i, (updateImageBlock hm j x w).ofLp p = x.ofLp p := fun p hp ↦ by
  have hdisj := disjoint_blockPhi_blockPixels_of_same_color hm hrm hij hcol
  have hnot : ((blockPixelEquiv hm).symm p).1 ≠ j := fun h ↦
    Finset.disjoint_left.mp hdisj hp ((mem_blockPixels hm j p).mpr h)
  rw [updateImageBlock_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

end FourColorPartition

/-! ### Section 2: Within-Color Conditional Independence and Kernel Commutation -/

section SameColorCommutation

/-- Under `HasPSFLocality r A`, `1 ≤ r`, `2 * r < m`, and `0 < ε`, updating block `j` leaves the
block-`i` gradient of `smoothedPosteriorPotential` invariant for distinct same-color `i ≠ j`. -/
theorem blockGrad_updateImageBlock_of_same_color {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) {i j : BlockIdx n m} (hij : i ≠ j)
    (hcol : colorBlockClass i = colorBlockClass j) (x : GridSpace n) (w : GridSpace m) :
    imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) (updateImageBlock hm j x w)) =
      imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) x) := by
  have hphi := eqOn_blockPhi_updateImageBlock_of_same_color hm hrm hij hcol x w
  calc imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) (updateImageBlock hm j x w))
      = localBlockGrad hm r lam δ ε A y i (updateImageBlock hm j x w)
          (imageBlock hm i (updateImageBlock hm j x w)) := by
          rw [localBlockGrad_eq_imageBlock_gradient hm lam δ hε hA y i,
            updateImageBlock_imageBlock_self]
    _ = localBlockGrad hm r lam δ ε A y i x (imageBlock hm i x) := by
          rw [imageBlock_updateImageBlock_of_ne hm hij,
            localBlockGrad_eq_of_eqOn_blockPhi hm hr lam δ ε A y i hphi]
    _ = imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) x) := by
          rw [localBlockGrad_eq_imageBlock_gradient hm lam δ hε hA y i,
            updateImageBlock_imageBlock_self]

/-- Updating a same-color block `j ≠ i` leaves the MALA proposal on block `i` invariant. -/
theorem mlwgProposal_updateImageBlock_of_same_color {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) {i j : BlockIdx n m} (hij : i ≠ j)
    (hcol : colorBlockClass i = colorBlockClass j) (x : GridSpace n) (w ξ : GridSpace m) :
    mlwgProposal hm (smoothedPosteriorPotential lam δ ε A y) τ i (updateImageBlock hm j x w) ξ =
      mlwgProposal hm (smoothedPosteriorPotential lam δ ε A y) τ i x ξ := by
  rw [mlwgProposal_def, mlwgProposal_def, imageBlock_updateImageBlock_of_ne hm hij,
    blockGrad_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y hij hcol x w]

/-- Updating a same-color block `j ≠ i` leaves the MLwG log-acceptance ratio on block `i`
invariant. -/
theorem mlwgLogAcceptRatio_updateImageBlock_of_same_color {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) {i j : BlockIdx n m} (hij : i ≠ j)
    (hcol : colorBlockClass i = colorBlockClass j) (x : GridSpace n) (w z : GridSpace m) :
    mlwgLogAcceptRatio hm (smoothedPosteriorPotential lam δ ε A y) τ i
        (updateImageBlock hm j x w) z =
      mlwgLogAcceptRatio hm (smoothedPosteriorPotential lam δ ε A y) τ i x z := by
  have hphi_x := eqOn_blockPhi_updateImageBlock_of_same_color hm hrm hij hcol x w
  have hphi_z :=
    eqOn_blockPhi_updateImageBlock_of_same_color hm hrm hij hcol (updateImageBlock hm i x z) w
  have hcomm : updateImageBlock hm i (updateImageBlock hm j x w) z =
      updateImageBlock hm j (updateImageBlock hm i x z) w :=
    (updateImageBlock_comm hm hij.symm x w z).symm
  have hpot : smoothedPosteriorPotential lam δ ε A y (updateImageBlock hm j x w) -
        smoothedPosteriorPotential lam δ ε A y
          (updateImageBlock hm i (updateImageBlock hm j x w) z) =
      smoothedPosteriorPotential lam δ ε A y x -
        smoothedPosteriorPotential lam δ ε A y (updateImageBlock hm i x z) := by
    rw [← sum_cliquePotential_eq_smoothedPosteriorPotential lam δ ε A y,
      ← sum_cliquePotential_eq_smoothedPosteriorPotential lam δ ε A y,
      ← sum_cliquePotential_eq_smoothedPosteriorPotential lam δ ε A y,
      ← sum_cliquePotential_eq_smoothedPosteriorPotential lam δ ε A y,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ blockTheta hm r i
    · rw [hcomm,
        blockClique_eq_of_eqOn_blockPhi hm hA hr y i hp hphi_x,
        blockClique_eq_of_eqOn_blockPhi hm hA hr y i hp hphi_z]
    · rw [blockClique_indep_of_notMem_blockTheta hm hA hr y i hp
          (updateImageBlock hm j x w) z,
        blockClique_indep_of_notMem_blockTheta hm hA hr y i hp x z, sub_self, sub_self]
  have hgrad_x := blockGrad_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y hij hcol x w
  have hgrad_z := blockGrad_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y hij hcol
    (updateImageBlock hm i x z) w
  rw [mlwgLogAcceptRatio_def, mlwgLogAcceptRatio_def, hpot, hcomm,
    imageBlock_updateImageBlock_of_ne hm hij, hgrad_x, hgrad_z]

/-- Updating a same-color block `j ≠ i` leaves the MLwG acceptance probability on block `i`
invariant. -/
theorem mlwgAcceptProb_updateImageBlock_of_same_color {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) {i j : BlockIdx n m} (hij : i ≠ j)
    (hcol : colorBlockClass i = colorBlockClass j) (x : GridSpace n) (w z : GridSpace m) :
    mlwgAcceptProb hm (smoothedPosteriorPotential lam δ ε A y) τ i (updateImageBlock hm j x w) z =
      mlwgAcceptProb hm (smoothedPosteriorPotential lam δ ε A y) τ i x z := by
  rw [mlwgAcceptProb_def, mlwgAcceptProb_def,
    mlwgLogAcceptRatio_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y τ hij hcol x w z]

private lemma imageBlock_mlwgBlockStep_of_same_color_step {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) {i j : BlockIdx n m} (hij : i ≠ j)
    (hcol : colorBlockClass i = colorBlockClass j) (x : GridSpace n) (ξu₁ ξu₂ : GridSpace m × ℝ) :
    imageBlock hm j (mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ j
        (mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ i x ξu₁) ξu₂) =
      imageBlock hm j (mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ j x ξu₂) := by
  let V := smoothedPosteriorPotential lam δ ε A y
  rw [mlwgBlockStep_def hm V τ i x ξu₁]
  split_ifs
  · rw [imageBlock_mlwgBlockStep_same, imageBlock_mlwgBlockStep_same,
      mlwgProposal_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y τ hij.symm hcol.symm,
      mlwgAcceptProb_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y τ hij.symm hcol.symm,
      imageBlock_updateImageBlock_of_ne hm hij.symm]
  · rfl

/-- Deterministic single-block MLwG steps at distinct same-color blocks `i ≠ j` commute exactly. -/
theorem mlwgBlockStep_comm_of_same_color {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m) (y : GridSpace n)
    (τ : ℝ) {i j : BlockIdx n m} (hij : i ≠ j) (hcol : colorBlockClass i = colorBlockClass j)
    (x : GridSpace n) (ξu₁ ξu₂ : GridSpace m × ℝ) :
    mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ j
        (mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ i x ξu₁) ξu₂ =
      mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ i
        (mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ j x ξu₂) ξu₁ := by
  set V := smoothedPosteriorPotential lam δ ε A y with hV_def
  set pi := mlwgProposal hm V τ i x ξu₁.1
  set pj := mlwgProposal hm V τ j x ξu₂.1
  set ai := mlwgAcceptProb hm V τ i x pi
  set aj := mlwgAcceptProb hm V τ j x pj
  have hpj_up : mlwgProposal hm V τ j (updateImageBlock hm i x pi) ξu₂.1 = pj :=
    mlwgProposal_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y τ hij.symm hcol.symm x pi
      ξu₂.1
  have haj_up : mlwgAcceptProb hm V τ j (updateImageBlock hm i x pi) pj = aj :=
    mlwgAcceptProb_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y τ hij.symm hcol.symm x pi
      pj
  have hpi_up : mlwgProposal hm V τ i (updateImageBlock hm j x pj) ξu₁.1 = pi :=
    mlwgProposal_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y τ hij hcol x pj ξu₁.1
  have hai_up : mlwgAcceptProb hm V τ i (updateImageBlock hm j x pj) pi = ai :=
    mlwgAcceptProb_updateImageBlock_of_same_color hm lam δ hε hA hr hrm y τ hij hcol x pj pi
  rw [mlwgBlockStep_def hm V τ i x ξu₁, mlwgBlockStep_def hm V τ j x ξu₂]
  by_cases ha : ξu₁.2 < ai <;> by_cases hb : ξu₂.2 < aj
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
      mlwgBlockStep_def hm V τ j, mlwgBlockStep_def hm V τ i, hpj_up, haj_up, hpi_up, hai_up,
      ite_eq_left_iff.mpr fun h ↦ absurd hb h, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    exact updateImageBlock_comm hm hij.symm x pj pi
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
      mlwgBlockStep_def hm V τ j, mlwgBlockStep_def hm V τ i, hpj_up, haj_up,
      ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
      mlwgBlockStep_def hm V τ j, mlwgBlockStep_def hm V τ i, hpi_up, hai_up,
      ite_eq_left_iff.mpr fun h ↦ absurd hb h, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
      mlwgBlockStep_def hm V τ j, mlwgBlockStep_def hm V τ i,
      ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private lemma measurable_gradient_smoothedPosteriorPotential {n : ℕ} (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (A : GridMat n) (y : GridSpace n) :
    Measurable (∇ (smoothedPosteriorPotential lam δ ε A y)) :=
  ((contDiff_smoothedPosteriorPotential lam δ hε A y).gradient_right (m := 0)
    (by simp)).continuous.measurable

/-- Single-block MLwG Markov kernels at distinct same-color blocks `i ≠ j` commute under kernel
composition. -/
theorem mlwgBlockKernel_comp_comm_of_same_color {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) {i j : BlockIdx n m} (hij : i ≠ j)
    (hcol : colorBlockClass i = colorBlockClass j) :
    mlwgBlockKernel hm (smoothedPosteriorPotential lam δ ε A y) τ i ∘ₖ
        mlwgBlockKernel hm (smoothedPosteriorPotential lam δ ε A y) τ j =
      mlwgBlockKernel hm (smoothedPosteriorPotential lam δ ε A y) τ j ∘ₖ
        mlwgBlockKernel hm (smoothedPosteriorPotential lam δ ε A y) τ i := by
  let V := smoothedPosteriorPotential lam δ ε A y
  have hV : Measurable V := measurable_smoothedPosteriorPotential lam δ ε A y
  have hG : Measurable (∇ V) := measurable_gradient_smoothedPosteriorPotential lam δ hε A y
  have hmi := measurable_uncurry_mlwgBlockStep hm hV hG τ i
  have hmj := measurable_uncurry_mlwgBlockStep hm hV hG τ j
  ext x s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    mlwgBlockKernel_apply_eq_map_mlwgBlockStep hm hV hG τ j x,
    mlwgBlockKernel_apply_eq_map_mlwgBlockStep hm hV hG τ i x,
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_mlwgBlockStep hm hV hG τ j x),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_mlwgBlockStep hm hV hG τ i x)]
  have heq_l : ∀ ξu₁, mlwgBlockKernel hm V τ i (mlwgBlockStep hm V τ j x ξu₁) s =
      ∫⁻ ξu₂, s.indicator 1 (mlwgBlockStep hm V τ i (mlwgBlockStep hm V τ j x ξu₁) ξu₂)
        ∂mlwgStepNoiseMeasure m := fun ξu₁ ↦ by
    rw [mlwgBlockKernel_apply_eq_map_mlwgBlockStep hm hV hG τ i, ← lintegral_indicator_one hs,
      lintegral_map (measurable_one.indicator hs) (measurable_mlwgBlockStep hm hV hG τ i _)]
  have heq_r : ∀ ξu₂, mlwgBlockKernel hm V τ j (mlwgBlockStep hm V τ i x ξu₂) s =
      ∫⁻ ξu₁, s.indicator 1 (mlwgBlockStep hm V τ j (mlwgBlockStep hm V τ i x ξu₂) ξu₁)
        ∂mlwgStepNoiseMeasure m := fun ξu₂ ↦ by
    rw [mlwgBlockKernel_apply_eq_map_mlwgBlockStep hm hV hG τ j, ← lintegral_indicator_one hs,
      lintegral_map (measurable_one.indicator hs) (measurable_mlwgBlockStep hm hV hG τ j _)]
  have hmeas_comb : Measurable (fun p : (GridSpace m × ℝ) × (GridSpace m × ℝ) ↦
      s.indicator (1 : GridSpace n → ℝ≥0∞)
        (mlwgBlockStep hm V τ i (mlwgBlockStep hm V τ j x p.1) p.2)) :=
    (measurable_one.indicator hs).comp
      (hmi.comp (((hmj.comp (measurable_const.prodMk measurable_id)).comp measurable_fst).prodMk
        measurable_snd))
  calc ∫⁻ ξu₁, mlwgBlockKernel hm V τ i (mlwgBlockStep hm V τ j x ξu₁) s ∂mlwgStepNoiseMeasure m
      = ∫⁻ ξu₁, ∫⁻ ξu₂, s.indicator 1
          (mlwgBlockStep hm V τ i (mlwgBlockStep hm V τ j x ξu₁) ξu₂)
          ∂mlwgStepNoiseMeasure m ∂mlwgStepNoiseMeasure m :=
          lintegral_congr fun ξu₁ ↦ heq_l ξu₁
    _ = ∫⁻ ξu₂, ∫⁻ ξu₁, s.indicator 1
          (mlwgBlockStep hm V τ i (mlwgBlockStep hm V τ j x ξu₁) ξu₂)
          ∂mlwgStepNoiseMeasure m ∂mlwgStepNoiseMeasure m :=
          lintegral_lintegral_swap hmeas_comb.aemeasurable
    _ = ∫⁻ ξu₂, ∫⁻ ξu₁, s.indicator 1
          (mlwgBlockStep hm V τ j (mlwgBlockStep hm V τ i x ξu₂) ξu₁)
          ∂mlwgStepNoiseMeasure m ∂mlwgStepNoiseMeasure m := by
          refine lintegral_congr fun ξu₂ ↦ lintegral_congr fun ξu₁ ↦ ?_
          rw [mlwgBlockStep_comm_of_same_color hm lam δ hε hA hr hrm y τ hij hcol x ξu₂ ξu₁]
    _ = ∫⁻ ξu₂, mlwgBlockKernel hm V τ j (mlwgBlockStep hm V τ i x ξu₂) s ∂mlwgStepNoiseMeasure m :=
          (lintegral_congr fun ξu₂ ↦ heq_r ξu₂).symm

end SameColorCommutation

/-! ### Section 3: Parallel Color Updates and Equivalence of `alg:loc_TV` and `alg:MLwG` -/

section ParallelSchedule

/-- Independent product noise measure `∏_{i ∈ S} mlwgStepNoiseMeasure m` driving simultaneous
parallel block updates across a subset `S` of blocks. -/
noncomputable def parallelSubsetNoiseMeasure (n m : ℕ) (S : Finset (BlockIdx n m)) :
    Measure (↥S → GridSpace m × ℝ) :=
  Measure.pi fun _ : ↥S ↦ mlwgStepNoiseMeasure m

/-- `parallelSubsetNoiseMeasure n m S` is a probability measure. -/
instance isProbabilityMeasure_parallelSubsetNoiseMeasure (n m : ℕ) (S : Finset (BlockIdx n m)) :
    IsProbabilityMeasure (parallelSubsetNoiseMeasure n m S) := by
  rw [parallelSubsetNoiseMeasure]; infer_instance

/-- Simultaneous parallel block update across all blocks `i ∈ S` driven by independent product
noise `ξu : ↥S → GridSpace m × ℝ`, computing every block update from the same current state `x`. -/
noncomputable def parallelSubsetStep {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (S : Finset (BlockIdx n m)) (x : GridSpace n) (ξu : ↥S → GridSpace m × ℝ) : GridSpace n :=
  WithLp.toLp 2 fun p ↦
    if h : ((blockPixelEquiv hm).symm p).1 ∈ S then
      (mlwgBlockStep hm V τ ((blockPixelEquiv hm).symm p).1 x (ξu ⟨_, h⟩)).ofLp p
    else x.ofLp p

/-- Joint measurability of `parallelSubsetStep` when `V` and `∇ V` are measurable. -/
theorem measurable_uncurry_parallelSubsetStep {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (S : Finset (BlockIdx n m)) :
    Measurable (fun q : GridSpace n × (↥S → GridSpace m × ℝ) ↦
      parallelSubsetStep hm V τ S q.1 q.2) := by
  have htoLp : Measurable (WithLp.toLp 2 : (Fin n × Fin n → ℝ) → GridSpace n) :=
    (PiLp.continuous_toLp 2 fun _ : Fin n × Fin n ↦ ℝ).measurable
  refine htoLp.comp (measurable_pi_iff.mpr fun p ↦ ?_)
  dsimp only [parallelSubsetStep]
  split_ifs with h
  · have hcoord : Measurable (fun x : GridSpace n ↦ x.ofLp p) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℝ) p).measurable
    have hstep := measurable_uncurry_mlwgBlockStep hm hV hGradV τ ((blockPixelEquiv hm).symm p).1
    have hnoise : Measurable (fun q : GridSpace n × (↥S → GridSpace m × ℝ) ↦ q.2 ⟨_, h⟩) :=
      (measurable_pi_apply (⟨((blockPixelEquiv hm).symm p).1, h⟩ : ↥S)).comp measurable_snd
    exact hcoord.comp (hstep.comp (measurable_fst.prodMk hnoise))
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℝ) p).measurable).comp measurable_fst

/-- Simultaneous parallel Markov kernel across a subset `S` of blocks. -/
noncomputable def parallelSubsetKernel {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (S : Finset (BlockIdx n m)) : Kernel (GridSpace n) (GridSpace n) :=
  Kernel.map (Kernel.id ×ₖ Kernel.const (GridSpace n) (parallelSubsetNoiseMeasure n m S))
    (fun q ↦ parallelSubsetStep hm V τ S q.1 q.2)

/-- `parallelSubsetKernel` is always s-finite. -/
instance isSFiniteKernel_parallelSubsetKernel {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (S : Finset (BlockIdx n m)) : IsSFiniteKernel (parallelSubsetKernel hm V τ S) := by
  rw [parallelSubsetKernel]; infer_instance

/-- For measurable `V` and `∇ V`, `parallelSubsetKernel` is a Markov kernel. -/
theorem isMarkovKernel_parallelSubsetKernel {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (S : Finset (BlockIdx n m)) :
    IsMarkovKernel (parallelSubsetKernel hm V τ S) := by
  rw [parallelSubsetKernel]
  exact Kernel.IsMarkovKernel.map _ (measurable_uncurry_parallelSubsetStep hm hV hGradV τ S)

private lemma parallelSubsetKernel_apply {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (S : Finset (BlockIdx n m))
    (x : GridSpace n) :
    parallelSubsetKernel hm V τ S x =
      (parallelSubsetNoiseMeasure n m S).map (parallelSubsetStep hm V τ S x) := by
  have hm_step := measurable_uncurry_parallelSubsetStep hm hV hGradV τ S
  rw [parallelSubsetKernel, Kernel.map_apply _ hm_step, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm_step measurable_prodMk_left]
  rfl

private lemma parallelSubsetStep_insert_same_color {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) {i : BlockIdx n m} {S : Finset (BlockIdx n m)}
    (hi : i ∉ S) (hcol : ∀ j ∈ S, colorBlockClass j = colorBlockClass i) (x : GridSpace n)
    (ξu : ↥(insert i S) → GridSpace m × ℝ) :
    parallelSubsetStep hm (smoothedPosteriorPotential lam δ ε A y) τ (insert i S) x ξu =
      parallelSubsetStep hm (smoothedPosteriorPotential lam δ ε A y) τ S
        (mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ i x
          (ξu ⟨i, Finset.mem_insert_self i S⟩))
        (fun q ↦ ξu ⟨q.1, Finset.mem_insert_of_mem q.2⟩) := by
  let V := smoothedPosteriorPotential lam δ ε A y
  ext p
  change (if h : ((blockPixelEquiv hm).symm p).1 ∈ insert i S then
      (mlwgBlockStep hm V τ ((blockPixelEquiv hm).symm p).1 x (ξu ⟨_, h⟩)).ofLp p
    else x.ofLp p) =
    if h : ((blockPixelEquiv hm).symm p).1 ∈ S then
      (mlwgBlockStep hm V τ ((blockPixelEquiv hm).symm p).1
        (mlwgBlockStep hm V τ i x (ξu ⟨i, Finset.mem_insert_self i S⟩))
        (ξu ⟨_, Finset.mem_insert_of_mem h⟩)).ofLp p
    else (mlwgBlockStep hm V τ i x (ξu ⟨i, Finset.mem_insert_self i S⟩)).ofLp p
  set ib := ((blockPixelEquiv hm).symm p).1
  by_cases hS : ib ∈ S
  · have hne : ib ≠ i := fun heq ↦ hi (heq ▸ hS)
    have hins : ib ∈ insert i S := Finset.mem_insert_of_mem hS
    split_ifs
    have himg := imageBlock_mlwgBlockStep_of_same_color_step hm lam δ hε hA hr hrm y τ hne.symm
      (hcol ib hS).symm x (ξu ⟨i, Finset.mem_insert_self i S⟩) (ξu ⟨ib, hins⟩)
    have hpt := congrFun (congrArg WithLp.ofLp himg) ((blockPixelEquiv hm).symm p).2
    have hpeq : blockPixelEquiv hm (ib, ((blockPixelEquiv hm).symm p).2) = p := by
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [imageBlock_apply, hpeq] at hpt
    exact hpt.symm
  · split_ifs with h1
    · have hbi : ib = i := (Finset.mem_insert.mp h1).resolve_right hS
      clear_value ib; subst hbi; rfl
    · have hbi : ib ≠ i := fun heq ↦ h1 (heq ▸ Finset.mem_insert_self i S)
      have himg := imageBlock_mlwgBlockStep_of_ne hm V τ hbi x (ξu ⟨i, Finset.mem_insert_self i S⟩)
      have hpt := congrFun (congrArg WithLp.ofLp himg) ((blockPixelEquiv hm).symm p).2
      have hpeq : blockPixelEquiv hm (ib, ((blockPixelEquiv hm).symm p).2) = p := by
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      simp only [imageBlock_apply, hpeq] at hpt
      exact hpt.symm

private lemma measurePreserving_split_insert {n m : ℕ} {i : BlockIdx n m}
    {S : Finset (BlockIdx n m)} (hi : i ∉ S) :
    MeasurePreserving
      (fun (ξu : ↥(insert i S) → GridSpace m × ℝ) ↦
        (ξu ⟨i, Finset.mem_insert_self i S⟩,
          fun q : ↥S ↦ ξu ⟨q.1, Finset.mem_insert_of_mem q.2⟩))
      (parallelSubsetNoiseMeasure n m (insert i S))
      ((mlwgStepNoiseMeasure m).prod (parallelSubsetNoiseMeasure n m S)) := by
  let α := GridSpace m × ℝ
  let T := insert i S
  let p : ↥T → Prop := fun q ↦ q.1 = i
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : ↥T ↦ mlwgStepNoiseMeasure m) p
  let q₀ : {q : ↥T // p q} := ⟨⟨i, Finset.mem_insert_self i S⟩, rfl⟩
  have h2_left : MeasurePreserving (fun f : {q : ↥T // p q} → α ↦ f q₀)
      (Measure.pi fun _ : {q : ↥T // p q} ↦ mlwgStepNoiseMeasure m) (mlwgStepNoiseMeasure m) :=
    MeasureTheory.measurePreserving_eval (fun _ : {q : ↥T // p q} ↦ mlwgStepNoiseMeasure m) q₀
  let eS : ↥S ≃ {q : ↥T // ¬ p q} :=
    { toFun := fun q ↦ ⟨⟨q.1, Finset.mem_insert_of_mem q.2⟩, fun h ↦ hi (h ▸ q.2)⟩
      invFun := fun q ↦ ⟨q.1.1, (Finset.mem_insert.mp q.1.2).resolve_left q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h2_right : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ↥S ↦ α) eS.symm)
      (Measure.pi fun _ : {q : ↥T // ¬ p q} ↦ mlwgStepNoiseMeasure m)
      (Measure.pi fun _ : ↥S ↦ mlwgStepNoiseMeasure m) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : ↥S ↦ mlwgStepNoiseMeasure m) eS.symm
  have hcomp := (h2_left.prod h2_right).comp h1
  rw [parallelSubsetNoiseMeasure, parallelSubsetNoiseMeasure]
  convert hcomp using 1
  funext ξu
  exact Prod.ext rfl (funext fun q ↦ rfl)

private lemma parallelSubsetKernel_eq_mlwgListKernel_of_same_color {n m r : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r)
    (hrm : 2 * r < m) (y : GridSpace n) (τ : ℝ) (c : Fin 2 × Fin 2) :
    ∀ (L : List (BlockIdx n m)), L.Nodup → (∀ j ∈ L, colorBlockClass j = c) →
      parallelSubsetKernel hm (smoothedPosteriorPotential lam δ ε A y) τ L.toFinset =
        mlwgListKernel hm (smoothedPosteriorPotential lam δ ε A y) τ L := by
  let V := smoothedPosteriorPotential lam δ ε A y
  have hV : Measurable V := measurable_smoothedPosteriorPotential lam δ ε A y
  have hG : Measurable (∇ V) := measurable_gradient_smoothedPosteriorPotential lam δ hε A y
  intro L hnodup hcol
  induction L with
  | nil =>
    ext x s hs
    rw [List.toFinset_nil, parallelSubsetKernel_apply hm hV hG τ ∅ x, mlwgListKernel_nil,
      Kernel.id_apply]
    have hconst : parallelSubsetStep hm V τ ∅ x = fun _ ↦ x := by
      ext ξu p; simp [parallelSubsetStep]
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  | cons i rest ih =>
    rw [List.nodup_cons] at hnodup
    have hi_not : i ∉ rest.toFinset := by rw [List.mem_toFinset]; exact hnodup.1
    have hci : colorBlockClass i = c := hcol i List.mem_cons_self
    have hrest_col : ∀ j ∈ rest.toFinset, colorBlockClass j = colorBlockClass i := fun j hj ↦
      (hcol j (List.mem_cons_of_mem i (List.mem_toFinset.mp hj))).trans hci.symm
    have ih' := ih hnodup.2 fun j hj ↦ hcol j (List.mem_cons_of_mem i hj)
    ext x s hs
    rw [List.toFinset_cons, parallelSubsetKernel_apply hm hV hG τ (insert i rest.toFinset) x,
      mlwgListKernel_cons, Kernel.comp_apply' _ _ _ hs, ← ih',
      mlwgBlockKernel_apply_eq_map_mlwgBlockStep hm hV hG τ i x,
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_mlwgBlockStep hm hV hG τ i x)]
    have hmp := measurePreserving_split_insert (n := n) (m := m) hi_not
    let split := fun (ξu : ↥(insert i rest.toFinset) → GridSpace m × ℝ) ↦
      (ξu ⟨i, Finset.mem_insert_self i rest.toFinset⟩,
        fun q : ↥rest.toFinset ↦ ξu ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
    let comb := fun (p : (GridSpace m × ℝ) × (↥rest.toFinset → GridSpace m × ℝ)) ↦
      parallelSubsetStep hm V τ rest.toFinset (mlwgBlockStep hm V τ i x p.1) p.2
    have hcomb_meas : Measurable comb :=
      (measurable_uncurry_parallelSubsetStep hm hV hG τ rest.toFinset).comp
        (((measurable_mlwgBlockStep hm hV hG τ i x).comp measurable_fst).prodMk measurable_snd)
    have hfun : parallelSubsetStep hm V τ (insert i rest.toFinset) x = comb ∘ split := by
      funext ξu
      exact parallelSubsetStep_insert_same_color hm lam δ hε hA hr hrm y τ hi_not hrest_col x ξu
    rw [hfun, ← Measure.map_map hcomb_meas hmp.measurable, hmp.map_eq,
      Measure.map_apply hcomb_meas hs, Measure.prod_apply (hcomb_meas hs)]
    refine lintegral_congr fun ξu₁ ↦ ?_
    have hms : Measurable
        (parallelSubsetStep hm V τ rest.toFinset (mlwgBlockStep hm V τ i x ξu₁)) :=
      (measurable_uncurry_parallelSubsetStep hm hV hG τ rest.toFinset).comp
        (measurable_const.prodMk measurable_id)
    rw [parallelSubsetKernel_apply hm hV hG τ rest.toFinset (mlwgBlockStep hm V τ i x ξu₁),
      Measure.map_apply hms hs]
    rfl

/-- Independent product noise measure `∏_{i ∈ 𝒰_c} mlwgStepNoiseMeasure m` for color class `c`. -/
noncomputable def parallelColorNoiseMeasure (n m : ℕ) (c : Fin 2 × Fin 2) :
    Measure (↥(colorBlockSet n m c) → GridSpace m × ℝ) :=
  parallelSubsetNoiseMeasure n m (colorBlockSet n m c)

/-- Simultaneous parallel update step across all blocks `i ∈ 𝒰_c` (`alg:loc_TV` line 668). -/
noncomputable def parallelColorStep {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (c : Fin 2 × Fin 2) (x : GridSpace n) (ξu : ↥(colorBlockSet n m c) → GridSpace m × ℝ) :
    GridSpace n :=
  parallelSubsetStep hm V τ (colorBlockSet n m c) x ξu

/-- Simultaneous parallel Markov kernel updating all blocks `i ∈ 𝒰_c` concurrently. -/
noncomputable def parallelColorKernel {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (c : Fin 2 × Fin 2) : Kernel (GridSpace n) (GridSpace n) :=
  parallelSubsetKernel hm V τ (colorBlockSet n m c)

/-- Defining formula for `parallelColorKernel`. -/
theorem parallelColorKernel_def {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (c : Fin 2 × Fin 2) :
    parallelColorKernel hm V τ c = parallelSubsetKernel hm V τ (colorBlockSet n m c) := by rfl

/-- `parallelColorKernel` is always s-finite. -/
instance isSFiniteKernel_parallelColorKernel {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (c : Fin 2 × Fin 2) : IsSFiniteKernel (parallelColorKernel hm V τ c) := by
  rw [parallelColorKernel_def]; infer_instance

/-- For measurable `V` and `∇ V`, `parallelColorKernel` is a Markov kernel. -/
theorem isMarkovKernel_parallelColorKernel {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (c : Fin 2 × Fin 2) :
    IsMarkovKernel (parallelColorKernel hm V τ c) :=
  isMarkovKernel_parallelSubsetKernel hm hV hGradV τ (colorBlockSet n m c)

/-- Exact Markov kernel identity between the simultaneous parallel update of color class `𝒰_c` and
the sequential MLwG sweep along `colorBlockList n m c`. -/
theorem parallelColorKernel_eq_mlwgListKernel {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) (c : Fin 2 × Fin 2) :
    parallelColorKernel hm (smoothedPosteriorPotential lam δ ε A y) τ c =
      mlwgListKernel hm (smoothedPosteriorPotential lam δ ε A y) τ (colorBlockList n m c) := by
  rw [parallelColorKernel_def, ← toFinset_colorBlockList n m c]
  exact parallelSubsetKernel_eq_mlwgListKernel_of_same_color hm lam δ hε hA hr hrm y τ c
    (colorBlockList n m c) (nodup_colorBlockList n m c) fun j hj ↦
      (mem_colorBlockSet n m c j).mp ((mem_colorBlockList_iff n m c j).mp hj)

/-- Local & parallel color step directly invoking `localMlwgBlockStep` on each block `i ∈ 𝒰_c`,
modeling the `forall i ∈ 𝒰_l` loop in `\label{alg:loc_TV}`. -/
noncomputable def localParallelColorStep {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ)
    (A : GridMat n) (y : GridSpace n) (τ : ℝ) (c : Fin 2 × Fin 2) (x : GridSpace n)
    (ξu : ↥(colorBlockSet n m c) → GridSpace m × ℝ) : GridSpace n :=
  WithLp.toLp 2 fun p ↦
    if h : ((blockPixelEquiv hm).symm p).1 ∈ colorBlockSet n m c then
      (localMlwgBlockStep hm r lam δ ε A y τ ((blockPixelEquiv hm).symm p).1 x (ξu ⟨_, h⟩)).ofLp p
    else x.ofLp p

/-- Local & parallel color kernel directly driven by `localParallelColorStep`. -/
noncomputable def localParallelColorKernel {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ)
    (A : GridMat n) (y : GridSpace n) (τ : ℝ) (c : Fin 2 × Fin 2) :
    Kernel (GridSpace n) (GridSpace n) :=
  Kernel.map (Kernel.id ×ₖ Kernel.const (GridSpace n) (parallelColorNoiseMeasure n m c))
    (fun q ↦ localParallelColorStep hm r lam δ ε A y τ c q.1 q.2)

/-- `localParallelColorStep` agrees identically with `parallelColorStep` on
`smoothedPosteriorPotential`. -/
theorem localParallelColorStep_eq_parallelColorStep {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (τ : ℝ)
    (c : Fin 2 × Fin 2) (x : GridSpace n) (ξu : ↥(colorBlockSet n m c) → GridSpace m × ℝ) :
    localParallelColorStep hm r lam δ ε A y τ c x ξu =
      parallelColorStep hm (smoothedPosteriorPotential lam δ ε A y) τ c x ξu := by
  ext p
  change (if h : ((blockPixelEquiv hm).symm p).1 ∈ colorBlockSet n m c then
      (localMlwgBlockStep hm r lam δ ε A y τ ((blockPixelEquiv hm).symm p).1 x (ξu ⟨_, h⟩)).ofLp p
    else x.ofLp p) =
    if h : ((blockPixelEquiv hm).symm p).1 ∈ colorBlockSet n m c then
      (mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ
        ((blockPixelEquiv hm).symm p).1 x (ξu ⟨_, h⟩)).ofLp p
    else x.ofLp p
  split_ifs with h
  · rw [localMlwgBlockStep_eq_mlwgBlockStep hm lam δ hε hA y τ]
  · rfl

/-- `localParallelColorKernel` agrees identically with `parallelColorKernel` on
`smoothedPosteriorPotential`. -/
theorem localParallelColorKernel_eq_parallelColorKernel {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (τ : ℝ)
    (c : Fin 2 × Fin 2) :
    localParallelColorKernel hm r lam δ ε A y τ c =
      parallelColorKernel hm (smoothedPosteriorPotential lam δ ε A y) τ c := by
  rw [localParallelColorKernel, parallelColorKernel_def, parallelSubsetKernel]
  congr 1; funext q
  exact localParallelColorStep_eq_parallelColorStep hm lam δ hε hA y τ c q.1 q.2

/-- Four-round parallel MLwG cycle kernel composing `parallelColorKernel` over `fourColorOrder`. -/
noncomputable def parallelMLwGCycleKernel {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) :
    Kernel (GridSpace n) (GridSpace n) :=
  fourColorOrder.foldl (fun κ c ↦ parallelColorKernel hm V τ c ∘ₖ κ) Kernel.id

/-- Defining formula for `parallelMLwGCycleKernel`. -/
theorem parallelMLwGCycleKernel_def {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) :
    parallelMLwGCycleKernel hm V τ =
      fourColorOrder.foldl (fun κ c ↦ parallelColorKernel hm V τ c ∘ₖ κ) Kernel.id := by rfl

/-- Four-round Local & Parallel MLwG cycle kernel (`\label{alg:loc_TV}`) composing
`localParallelColorKernel` over `fourColorOrder`. -/
noncomputable def localParallelMLwGCycleKernel {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ)
    (A : GridMat n) (y : GridSpace n) (τ : ℝ) : Kernel (GridSpace n) (GridSpace n) :=
  fourColorOrder.foldl (fun κ c ↦ localParallelColorKernel hm r lam δ ε A y τ c ∘ₖ κ) Kernel.id

/-- Defining formula for `localParallelMLwGCycleKernel`. -/
theorem localParallelMLwGCycleKernel_def {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ)
    (A : GridMat n) (y : GridSpace n) (τ : ℝ) :
    localParallelMLwGCycleKernel hm r lam δ ε A y τ =
      fourColorOrder.foldl
        (fun κ c ↦ localParallelColorKernel hm r lam δ ε A y τ c ∘ₖ κ) Kernel.id := by rfl

/-- `localParallelMLwGCycleKernel` equals `parallelMLwGCycleKernel` on
`smoothedPosteriorPotential`. -/
theorem localParallelMLwGCycleKernel_eq_parallelMLwGCycleKernel {n m r : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n)
    (τ : ℝ) :
    localParallelMLwGCycleKernel hm r lam δ ε A y τ =
      parallelMLwGCycleKernel hm (smoothedPosteriorPotential lam δ ε A y) τ := by
  rw [localParallelMLwGCycleKernel_def, parallelMLwGCycleKernel_def]
  simp_rw [localParallelColorKernel_eq_parallelColorKernel hm lam δ hε hA y τ]

/-- For measurable `V` and `∇ V`, `parallelMLwGCycleKernel hm V τ` is a Markov kernel. -/
theorem isMarkovKernel_parallelMLwGCycleKernel {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) :
    IsMarkovKernel (parallelMLwGCycleKernel hm V τ) := by
  rw [parallelMLwGCycleKernel_def, fourColorOrder_def]
  have h0 := isMarkovKernel_parallelColorKernel hm hV hGradV τ (0, 0)
  have h1 := isMarkovKernel_parallelColorKernel hm hV hGradV τ (1, 0)
  have h2 := isMarkovKernel_parallelColorKernel hm hV hGradV τ (0, 1)
  have h3 := isMarkovKernel_parallelColorKernel hm hV hGradV τ (1, 1)
  simp only [List.foldl_cons, List.foldl_nil, Kernel.comp_id]
  infer_instance

/-- Exact equivalence between the four-round parallel MLwG cycle kernel (`\label{alg:loc_TV}`) and
the sequential four-color MLwG sweep (`\label{alg:MLwG}`). -/
theorem parallelMLwGCycleKernel_eq_mlwgListKernel_fourColor {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) (τ : ℝ) :
    parallelMLwGCycleKernel hm (smoothedPosteriorPotential lam δ ε A y) τ =
      mlwgListKernel hm (smoothedPosteriorPotential lam δ ε A y) τ
        (fourColorOrder.map (colorBlockList n m)).flatten := by
  rw [parallelMLwGCycleKernel_def, fourColorOrder_def]
  simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, Kernel.comp_id,
    parallelColorKernel_eq_mlwgListKernel hm lam δ hε hA hr hrm y τ,
    mlwgListKernel_append, Kernel.comp_assoc]

/-- Exact equivalence between `localParallelMLwGCycleKernel` (`\label{alg:loc_TV}` using local
block potentials and gradients) and the sequential four-color MLwG sweep. -/
theorem localParallelMLwGCycleKernel_eq_mlwgListKernel_fourColor {n m r : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r)
    (hrm : 2 * r < m) (y : GridSpace n) (τ : ℝ) :
    localParallelMLwGCycleKernel hm r lam δ ε A y τ =
      mlwgListKernel hm (smoothedPosteriorPotential lam δ ε A y) τ
        (fourColorOrder.map (colorBlockList n m)).flatten :=
  (localParallelMLwGCycleKernel_eq_parallelMLwGCycleKernel hm lam δ hε hA y τ).trans
    (parallelMLwGCycleKernel_eq_mlwgListKernel_fourColor hm lam δ hε hA hr hrm y τ)

/-- Stationarity of `smoothedPosteriorMeasure` under `parallelMLwGCycleKernel` (`0 < τ`). -/
theorem invariant_parallelMLwGCycleKernel {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) {τ : ℝ} (hτ : 0 < τ) :
    (parallelMLwGCycleKernel hm (smoothedPosteriorPotential lam δ ε A y) τ).Invariant
      (smoothedPosteriorMeasure lam δ ε A y) := by
  rw [parallelMLwGCycleKernel_eq_mlwgListKernel_fourColor hm lam δ hε hA hr hrm y τ,
    smoothedPosteriorMeasure_eq_normalizedDensityMeasure]
  exact invariant_mlwgListKernel hm (measurable_smoothedPosteriorPotential lam δ ε A y)
    (measurable_gradient_smoothedPosteriorPotential lam δ hε A y) hτ _

/-- Stationarity of `smoothedPosteriorMeasure` under `localParallelMLwGCycleKernel` (`0 < τ`). -/
theorem invariant_localParallelMLwGCycleKernel {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (hrm : 2 * r < m)
    (y : GridSpace n) {τ : ℝ} (hτ : 0 < τ) :
    (localParallelMLwGCycleKernel hm r lam δ ε A y τ).Invariant
      (smoothedPosteriorMeasure lam δ ε A y) := by
  rw [localParallelMLwGCycleKernel_eq_parallelMLwGCycleKernel hm lam δ hε hA y τ]
  exact invariant_parallelMLwGCycleKernel hm lam δ hε hA hr hrm y hτ

end ParallelSchedule

end Papers.arxiv_2409_09810
