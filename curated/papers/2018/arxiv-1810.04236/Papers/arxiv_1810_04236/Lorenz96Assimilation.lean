module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kang, Liang Xu, "Sparsity-Based Kalman
   Filters for Data Assimilation", arXiv:1810.04236v1, https://arxiv.org/abs/1810.04236. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Lorenz96
import all PaperLib.Dynamics.Flow.Lorenz96
public import Papers.arxiv_1810_04236.ProgressiveEKF

/-!
# Lorenz-96 Assimilation Benchmark, Cyclic Band Sparsity, Stencil Localization, and Cost Counts

Formalization in Lean under standard Lean axioms of the Lorenz-96 data-assimilation benchmark,
cyclic diagonal-centered band sparsity patterns, RK4 stencil localization, RMSE accuracy metric,
and computational/memory comparisons (Subsections 2.3 and 3.3) from Wei Kang and Liang Xu,
*Sparsity-Based Kalman Filters for Data Assimilation* (`arXiv:1810.04236v1`,
https://arxiv.org/abs/1810.04236, CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), in `namespace Papers.arxiv_1810_04236`:

1. **Cyclic diagonal-centered band sparsity pattern (`cyclicBandPattern`)**:
   symmetry (`isSymmPattern_cyclicBandPattern`), diagonal inclusion
   (`diagSparsity_subset_cyclicBandPattern`), radius monotonicity (`cyclicBandPattern_mono`),
   exact column cardinality `2 * r + 1`, `maxColSparsity`, total pattern cardinality
   `n * (2 * r + 1)`, exact symmetric upper-triangular storage `n * (r + 1)`, and Table 2/Table 3
   memory comparisons on `ZMod 40` ($160, 240, 360 < 400$).
2. **Lorenz-96 benchmark parameters and alternating-coordinate observation operator**:
   dimensions $n = 40, m = 20$, forcing $F = 8$, step size $\Delta t = 0.025$, $N_t = 4000$,
   positive-definite covariances $P^b(0) = 0.2 I$ and $R = I$, and the even-stride observation
   operator `evenStrideObs` with `evenStrideObsMatrix * evenStrideObsMatrixᵀ = 1` and Fréchet
   derivative `hasFDerivAt_evenStrideObs`.
3. **RK4 stencil localization inside `cyclicBandPattern`**:
   exact propagation bounds for `Dynamics.lorenz96StencilNhd 4` on cyclic bands, yielding
   single-index component-evaluation exactness for `8 ≤ r` ($N_{\mathrm{sp}} \ge 17$) and
   two-index component-evaluation exactness `compEvalTwo ... (r + 8) r = compEval ... r` for all
   radii `r : ℕ`.
4. **Assimilation RMSE metric and Sparse UKF vs Progressive EKF evaluation counts**:
   `assimilationRMSE` with nonnegativity and zero-error characterization, `sparseUKFEvalCount`,
   exact benchmark counts for $n = 40$ ($600, 920$ vs $720, 1440, 2160$), and strict single-pass
   evaluation dominance `progEKFEvalCount n Nsp 1 < sparseUKFEvalCount n Nsp`.

## Main declarations

- **Cyclic band sparsity**: `cyclicBandPattern`, `cyclicBandPattern_def`,
  `mem_cyclicBandPattern_iff`, `mem_colSparsity_cyclicBandPattern_iff`,
  `isSymmPattern_cyclicBandPattern`, `diagSparsity_subset_cyclicBandPattern`,
  `cyclicBandPattern_mono`, `ncard_colSparsity_cyclicBandPattern`,
  `maxColSparsity_cyclicBandPattern`, `ncard_cyclicBandPattern`,
  `ncard_symmUpperStorage_cyclicBandPattern`,
  `ncard_symmUpperStorage_cyclicBandPattern_forty_three`,
  `ncard_symmUpperStorage_cyclicBandPattern_forty_five`,
  `ncard_symmUpperStorage_cyclicBandPattern_forty_eight`.
- **Lorenz-96 benchmark & observation operator**: `lorenz96BenchmarkDim`,
  `lorenz96BenchmarkObsDim`, `lorenz96BenchmarkForcing`, `lorenz96BenchmarkDt`,
  `lorenz96BenchmarkSteps`, `lorenz96BenchmarkInitCov`, `lorenz96BenchmarkObsCov`,
  `posDef_lorenz96BenchmarkInitCov`, `posDef_lorenz96BenchmarkObsCov`,
  `lorenz96BenchmarkInitCov_mem_cyclicBandPattern`, `evenStrideObsMatrix`, `evenStrideObs`,
  `evenStrideObs_apply`, `evenStrideObsMatrix_mul_transpose`, `hasFDerivAt_evenStrideObs`,
  `differentiable_evenStrideObs`, `contDiff_evenStrideObs`.
- **RK4 stencil localization**: `lorenz96StencilNhd_four_singleton_subset_cyclicBandPattern`,
  `lorenz96StencilNhd_four_colSparsity_subset_cyclicBandPattern`,
  `compEvalTwo_lorenz96RK4Step_singleton_cyclicBandPattern`,
  `compEvalTwo_lorenz96RK4Step_cyclicBandPattern`.
- **Assimilation RMSE & evaluation counts**: `assimilationRMSE`, `assimilationRMSE_nonneg`,
  `assimilationRMSE_self_eq_zero`, `assimilationRMSE_eq_zero_iff`, `sparseUKFEvalCount`,
  `sparseUKFEvalCount_eq`, `sparseUKFEvalCount_lorenz96_sp7`, `sparseUKFEvalCount_lorenz96_sp11`,
  `progEKFEvalCount_lorenz96_sp17_np1`, `progEKFEvalCount_lorenz96_sp17_np2`,
  `progEKFEvalCount_lorenz96_sp17_np3`, `progEKFEvalCount_one_lt_sparseUKFEvalCount`,
  `progEKFEvalCount_two_eq_sparseUKFEvalCount_add`.

## Source correspondence

- `arXiv:1810.04236v1` (`root_SparsityKF_tex_v2.tex`):
  - Subsection 2.3, Eq. (19) and diagonal-centered band sparsity (lines 288–315):
    `cyclicBandPattern`, `isSymmPattern_cyclicBandPattern`, `diagSparsity_subset_cyclicBandPattern`,
    `ncard_colSparsity_cyclicBandPattern`, `maxColSparsity_cyclicBandPattern`,
    `ncard_symmUpperStorage_cyclicBandPattern`, `lorenz96BenchmarkDim`,
    `lorenz96BenchmarkObsDim`, `lorenz96BenchmarkForcing`, `lorenz96BenchmarkDt`,
    `lorenz96BenchmarkSteps`, `lorenz96BenchmarkInitCov`, `lorenz96BenchmarkObsCov`,
    `posDef_lorenz96BenchmarkInitCov`, `posDef_lorenz96BenchmarkObsCov`,
    `lorenz96BenchmarkInitCov_mem_cyclicBandPattern`, `evenStrideObsMatrix`, `evenStrideObs`,
    `evenStrideObs_apply`, `evenStrideObsMatrix_mul_transpose`, `hasFDerivAt_evenStrideObs`.
  - Subsection 2.3, Eq. (20) RMSE metric and Table 2 (lines 312–335):
    `assimilationRMSE`, `assimilationRMSE_nonneg`, `assimilationRMSE_self_eq_zero`,
    `assimilationRMSE_eq_zero_iff`, `ncard_symmUpperStorage_cyclicBandPattern_forty_three`,
    `ncard_symmUpperStorage_cyclicBandPattern_forty_five`, `sparseUKFEvalCount`,
    `sparseUKFEvalCount_lorenz96_sp7`, `sparseUKFEvalCount_lorenz96_sp11`.
  - Subsection 2.2 & 3.2–3.3, component-based stencil evaluation and Table 3
    (lines 275, 389, 441–476): `lorenz96StencilNhd_four_singleton_subset_cyclicBandPattern`,
    `lorenz96StencilNhd_four_colSparsity_subset_cyclicBandPattern`,
    `compEvalTwo_lorenz96RK4Step_singleton_cyclicBandPattern`,
    `compEvalTwo_lorenz96RK4Step_cyclicBandPattern`,
    `ncard_symmUpperStorage_cyclicBandPattern_forty_eight`, `progEKFEvalCount_lorenz96_sp17_np1`,
    `progEKFEvalCount_lorenz96_sp17_np2`, `progEKFEvalCount_lorenz96_sp17_np3`,
    `progEKFEvalCount_one_lt_sparseUKFEvalCount`, `progEKFEvalCount_two_eq_sparseUKFEvalCount_add`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04236

open Matrix

/-! ### 1. Cyclic diagonal-centered band sparsity pattern -/

section CyclicBandPattern

/-- Local linear order on `ZMod n` induced by `ZMod.val` for upper-triangular storage counts. -/
local instance instLinearOrderZMod (n : ℕ) [NeZero n] : LinearOrder (ZMod n) :=
  LinearOrder.lift' ZMod.val (ZMod.val_injective n)

/-- Diagonal-centered cyclic band sparsity pattern of half-bandwidth `r` on `ZMod n × ZMod n`,
consisting of pairs `(i, j)` with `i = j - r + d` for some `0 ≤ d ≤ 2 * r` (bandwidth
`N_sp = 2 * r + 1` centered along `i = j`). -/
def cyclicBandPattern (n r : ℕ) : Set (ZMod n × ZMod n) :=
  {p | ∃ d : ℕ, d ≤ 2 * r ∧ p.1 = p.2 - (r : ZMod n) + (d : ZMod n)}

theorem cyclicBandPattern_def (n r : ℕ) :
    cyclicBandPattern n r =
      {p : ZMod n × ZMod n | ∃ d : ℕ, d ≤ 2 * r ∧ p.1 = p.2 - (r : ZMod n) + (d : ZMod n)} := rfl

@[simp, grind =] theorem mem_cyclicBandPattern_iff {n r : ℕ} {p : ZMod n × ZMod n} :
    p ∈ cyclicBandPattern n r ↔
      ∃ d : ℕ, d ≤ 2 * r ∧ p.1 = p.2 - (r : ZMod n) + (d : ZMod n) := Iff.rfl

@[grind =] theorem mem_colSparsity_cyclicBandPattern_iff {n r : ℕ} {j i : ZMod n} :
    i ∈ Matrix.colSparsity (cyclicBandPattern n r) j ↔
      ∃ d : ℕ, d ≤ 2 * r ∧ i = j - (r : ZMod n) + (d : ZMod n) := Iff.rfl

/-- Every cyclic diagonal-centered band pattern is symmetric: `(i, j) ∈ S → (j, i) ∈ S`. -/
theorem isSymmPattern_cyclicBandPattern (n r : ℕ) : IsSymmPattern (cyclicBandPattern n r) := by
  rintro i j ⟨d, hd, hij⟩
  dsimp only at hij ⊢
  refine ⟨2 * r - d, by omega, ?_⟩
  have hsum : ((d + (2 * r - d) : ℕ) : ZMod n) = ((2 * r : ℕ) : ZMod n) := by
    congr 1
    omega
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hsum
  have hcast : ((2 * r - d : ℕ) : ZMod n) = 2 * (r : ZMod n) - (d : ZMod n) :=
    eq_sub_of_add_eq' hsum
  rw [hij, hcast]
  ring

/-- Every cyclic band pattern `cyclicBandPattern n r` contains the diagonal
`Matrix.diagSparsity (ZMod n)`. -/
theorem diagSparsity_subset_cyclicBandPattern (n r : ℕ) :
    Matrix.diagSparsity (ZMod n) ⊆ cyclicBandPattern n r := by
  rintro ⟨i, j⟩ hij
  rw [Matrix.mem_diagSparsity_iff] at hij
  exact ⟨r, by omega, by rw [hij, sub_add_cancel]⟩

/-- Monotonicity of `cyclicBandPattern n r` in the half-bandwidth `r`. -/
theorem cyclicBandPattern_mono {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    cyclicBandPattern n r₁ ⊆ cyclicBandPattern n r₂ := by
  rintro ⟨i, j⟩ ⟨d, hd, hij⟩
  dsimp only at hij ⊢
  refine ⟨d + (r₂ - r₁), by omega, ?_⟩
  have hcast : ((d + (r₂ - r₁) : ℕ) : ZMod n) =
      (d : ZMod n) + (r₂ : ZMod n) - (r₁ : ZMod n) := by
    apply eq_sub_of_add_eq'
    rw [← Nat.cast_add, ← Nat.cast_add]
    congr 1
    omega
  rw [hij, hcast]
  ring

private lemma injOn_band_shift {n r : ℕ} (hr : 2 * r + 1 ≤ n) (j : ZMod n) :
    Set.InjOn (fun d : ℕ ↦ j - (r : ZMod n) + (d : ZMod n))
      (Finset.range (2 * r + 1) : Set ℕ) := by
  intro d₁ hd₁ d₂ hd₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
  have hcast : (d₁ : ZMod n) = (d₂ : ZMod n) := add_left_cancel heq
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hd₁ hr),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hd₂ hr)] at hval
  exact hval

/-- When `2 * r + 1 ≤ n`, every column of `cyclicBandPattern n r` has exact cardinality
`2 * r + 1`. -/
theorem ncard_colSparsity_cyclicBandPattern {n r : ℕ} (hr : 2 * r + 1 ≤ n)
    (j : ZMod n) :
    (Matrix.colSparsity (cyclicBandPattern n r) j).ncard = 2 * r + 1 := by
  let f : ℕ → ZMod n := fun d ↦ j - (r : ZMod n) + (d : ZMod n)
  have himg : Matrix.colSparsity (cyclicBandPattern n r) j =
      ((Finset.range (2 * r + 1)).image f : Set (ZMod n)) := by
    ext i
    simp only [mem_colSparsity_cyclicBandPattern_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, f]
    exact ⟨fun ⟨d, hd, hi⟩ ↦ ⟨d, hd, hi.symm⟩, fun ⟨d, hd, hi⟩ ↦ ⟨d, hd, hi.symm⟩⟩
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn (injOn_band_shift hr j),
    Finset.card_range]

/-- Maximum column sparsity $N_{\mathrm{sp}} = 2 r + 1$ of `cyclicBandPattern n r` when
`[NeZero n]` and `2 * r + 1 ≤ n`. -/
theorem maxColSparsity_cyclicBandPattern {n r : ℕ} [NeZero n] (hr : 2 * r + 1 ≤ n) :
    maxColSparsity (cyclicBandPattern n r) = 2 * r + 1 :=
  maxColSparsity_eq_of_const (ncard_colSparsity_cyclicBandPattern hr)

/-- Total number of pattern entries $n (2 r + 1)$ of `cyclicBandPattern n r` when `[NeZero n]`
and `2 * r + 1 ≤ n`. -/
theorem ncard_cyclicBandPattern {n r : ℕ} [NeZero n] (hr : 2 * r + 1 ≤ n) :
    (cyclicBandPattern n r).ncard = n * (2 * r + 1) := by
  rw [ncard_eq_card_mul_of_const (ncard_colSparsity_cyclicBandPattern hr), ZMod.card]

/-- Exact symmetric upper-triangular storage $n (r + 1)$ for `cyclicBandPattern n r` when
`[NeZero n]` and `2 * r + 1 ≤ n`. -/
theorem ncard_symmUpperStorage_cyclicBandPattern {n r : ℕ} [NeZero n] (hr : 2 * r + 1 ≤ n) :
    (symmUpperStorage (cyclicBandPattern n r)).ncard = n * (r + 1) := by
  have h2 := two_mul_ncard_symmUpperStorage_of_diagSparsity_subset
    (isSymmPattern_cyclicBandPattern n r) (diagSparsity_subset_cyclicBandPattern n r)
  have hlin : n * (2 * r + 1) + n = 2 * (n * (r + 1)) := by ring
  rw [ncard_cyclicBandPattern hr, ZMod.card, hlin] at h2
  omega

/-- Table 2 / Table 3 memory count for `n = 40`, $N_{\mathrm{sp}} = 7$ (`r = 3`): `160` upper
entries (`< 400` ensemble entries for $N_{\mathrm{ens}} = 10$). -/
theorem ncard_symmUpperStorage_cyclicBandPattern_forty_three :
    (symmUpperStorage (cyclicBandPattern 40 3)).ncard = 160 := by
  rw [ncard_symmUpperStorage_cyclicBandPattern (n := 40) (r := 3) (by decide)]

/-- Table 2 / Table 3 memory count for `n = 40`, $N_{\mathrm{sp}} = 11$ (`r = 5`): `240` upper
entries (`< 400` ensemble entries for $N_{\mathrm{ens}} = 10$). -/
theorem ncard_symmUpperStorage_cyclicBandPattern_forty_five :
    (symmUpperStorage (cyclicBandPattern 40 5)).ncard = 240 := by
  rw [ncard_symmUpperStorage_cyclicBandPattern (n := 40) (r := 5) (by decide)]

/-- Table 3 memory count for `n = 40`, $N_{\mathrm{sp}} = 17$ (`r = 8`): `360` upper entries
(`< 400` ensemble entries for $N_{\mathrm{ens}} = 10$). -/
theorem ncard_symmUpperStorage_cyclicBandPattern_forty_eight :
    (symmUpperStorage (cyclicBandPattern 40 8)).ncard = 360 := by
  rw [ncard_symmUpperStorage_cyclicBandPattern (n := 40) (r := 8) (by decide)]

end CyclicBandPattern

/-! ### 2. Lorenz-96 benchmark parameters and alternating-coordinate observation operator -/

section Lorenz96BenchmarkSetup

/-- Lorenz-96 benchmark state dimension $n = 40$ (Eq. (19)). -/
def lorenz96BenchmarkDim : ℕ := 40

theorem lorenz96BenchmarkDim_def : lorenz96BenchmarkDim = 40 := rfl

/-- Lorenz-96 benchmark observation dimension $m = 20$ (every other coordinate observed). -/
def lorenz96BenchmarkObsDim : ℕ := 20

theorem lorenz96BenchmarkObsDim_def : lorenz96BenchmarkObsDim = 20 := rfl

/-- Lorenz-96 benchmark external forcing $F = 8$ (Eq. (19)). -/
def lorenz96BenchmarkForcing : ℝ := 8

theorem lorenz96BenchmarkForcing_def : lorenz96BenchmarkForcing = 8 := rfl

/-- Lorenz-96 benchmark RK4 time step $\Delta t = 0.025 = 1 / 40$ (Eq. (19)). -/
noncomputable def lorenz96BenchmarkDt : ℝ := 1 / 40

theorem lorenz96BenchmarkDt_def : lorenz96BenchmarkDt = 1 / 40 := rfl

/-- Lorenz-96 benchmark assimilation horizon $N_t = 4000$ steps. -/
def lorenz96BenchmarkSteps : ℕ := 4000

theorem lorenz96BenchmarkSteps_def : lorenz96BenchmarkSteps = 4000 := rfl

/-- Lorenz-96 benchmark initial background error covariance $P^b(0) = 0.2 I = (1 / 5) I$. -/
noncomputable def lorenz96BenchmarkInitCov : Matrix (ZMod 40) (ZMod 40) ℝ := (1 / 5 : ℝ) • 1

theorem lorenz96BenchmarkInitCov_def :
    lorenz96BenchmarkInitCov = (1 / 5 : ℝ) • (1 : Matrix (ZMod 40) (ZMod 40) ℝ) := rfl

@[simp, grind =] theorem lorenz96BenchmarkInitCov_apply (i j : ZMod 40) :
    lorenz96BenchmarkInitCov i j = (1 / 5 : ℝ) * (1 : Matrix (ZMod 40) (ZMod 40) ℝ) i j := rfl

/-- Lorenz-96 benchmark observation error covariance $R = I_{20}$. -/
def lorenz96BenchmarkObsCov : Matrix (ZMod 20) (ZMod 20) ℝ := 1

theorem lorenz96BenchmarkObsCov_def :
    lorenz96BenchmarkObsCov = (1 : Matrix (ZMod 20) (ZMod 20) ℝ) := rfl

@[simp, grind =] theorem lorenz96BenchmarkObsCov_apply (i j : ZMod 20) :
    lorenz96BenchmarkObsCov i j = (1 : Matrix (ZMod 20) (ZMod 20) ℝ) i j := rfl

/-- The initial background error covariance $P^b(0) = 0.2 I$ is positive definite. -/
theorem posDef_lorenz96BenchmarkInitCov : lorenz96BenchmarkInitCov.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 5)

/-- The observation error covariance $R = I_{20}$ is positive definite. -/
theorem posDef_lorenz96BenchmarkObsCov : lorenz96BenchmarkObsCov.PosDef :=
  Matrix.PosDef.one

/-- For every half-bandwidth `r`, $P^b(0) = 0.2 I$ belongs to the cyclic band subspace
`Matrix.sparsitySubmodule ℝ (cyclicBandPattern 40 r)`. -/
theorem lorenz96BenchmarkInitCov_mem_cyclicBandPattern (r : ℕ) :
    lorenz96BenchmarkInitCov ∈ Matrix.sparsitySubmodule ℝ (cyclicBandPattern 40 r) :=
  Submodule.smul_mem _ _
    (Matrix.one_mem_sparsitySubmodule_of_diagSparsity_subset
      (diagSparsity_subset_cyclicBandPattern 40 r))

/-- Linear observation matrix $H \in \mathbb{R}^{20 \times 40}$ sampling every other state
coordinate $x_{2 r}$ on `ZMod 40`. -/
def evenStrideObsMatrix : Matrix (ZMod 20) (ZMod 40) ℝ :=
  Matrix.of fun r i ↦ if i.val = 2 * r.val then 1 else 0

theorem evenStrideObsMatrix_def :
    evenStrideObsMatrix = Matrix.of fun r i ↦ if i.val = 2 * r.val then 1 else 0 := rfl

@[simp, grind =] theorem evenStrideObsMatrix_apply (r : ZMod 20) (i : ZMod 40) :
    evenStrideObsMatrix r i = if i.val = 2 * r.val then 1 else 0 := rfl

/-- Alternating-coordinate observation operator $\mathcal{H}(x) = H x$ measuring every other
state variable ($m = 20$ out of $n = 40$). -/
def evenStrideObs (x : ZMod 40 → ℝ) : ZMod 20 → ℝ := evenStrideObsMatrix *ᵥ x

theorem evenStrideObs_def (x : ZMod 40 → ℝ) :
    evenStrideObs x = evenStrideObsMatrix *ᵥ x := rfl

private lemma evenStride_val_eq_iff (r : ZMod 20) (i : ZMod 40) :
    i.val = 2 * r.val ↔ i = ((2 * r.val : ℕ) : ZMod 40) := by
  have hlt : 2 * r.val < 40 := by have := ZMod.val_lt r; omega
  have hcast : (((2 * r.val : ℕ) : ZMod 40)).val = 2 * r.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact ⟨fun h ↦ ZMod.val_injective 40 (h.trans hcast.symm), fun h ↦ h ▸ hcast⟩

/-- Componentwise evaluation of `evenStrideObs`: `(evenStrideObs x) r = x (2 * r.val)`. -/
@[simp, grind =] theorem evenStrideObs_apply (x : ZMod 40 → ℝ) (r : ZMod 20) :
    evenStrideObs x r = x ((2 * r.val : ℕ) : ZMod 40) := by
  rw [evenStrideObs_def, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((2 * r.val : ℕ) : ZMod 40)]
  · rw [evenStrideObsMatrix_apply,
      ite_eq_left ((evenStride_val_eq_iff r ((2 * r.val : ℕ) : ZMod 40)).mpr rfl), one_mul]
  · intro i _ hne
    have hnot : i.val ≠ 2 * r.val := fun h ↦ hne ((evenStride_val_eq_iff r i).mp h)
    rw [evenStrideObsMatrix_apply, ite_eq_right hnot, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Row-orthonormality of the alternating-coordinate observation matrix: $H H^{\top} = I_{20}$. -/
theorem evenStrideObsMatrix_mul_transpose :
    evenStrideObsMatrix * evenStrideObsMatrixᵀ = 1 := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Finset.sum_eq_single ((2 * r₁.val : ℕ) : ZMod 40)]
  · rw [Matrix.transpose_apply, evenStrideObsMatrix_apply, evenStrideObsMatrix_apply,
      ite_eq_left ((evenStride_val_eq_iff r₁ ((2 * r₁.val : ℕ) : ZMod 40)).mpr rfl), one_mul]
    by_cases hr : r₁ = r₂
    · subst hr
      rw [ite_eq_left ((evenStride_val_eq_iff r₁ ((2 * r₁.val : ℕ) : ZMod 40)).mpr rfl),
        Matrix.one_apply_eq]
    · have hnot : ((2 * r₁.val : ℕ) : ZMod 40).val ≠ 2 * r₂.val := by
        rw [(evenStride_val_eq_iff r₁ _).mpr rfl]
        intro heq
        exact hr (ZMod.val_injective 20 (by omega))
      rw [ite_eq_right hnot, Matrix.one_apply_ne hr]
  · intro i _ hne
    have hnot : i.val ≠ 2 * r₁.val := fun h ↦ hne ((evenStride_val_eq_iff r₁ i).mp h)
    rw [evenStrideObsMatrix_apply, ite_eq_right hnot, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Exact Fréchet derivative of the linear observation operator `evenStrideObs`. -/
theorem hasFDerivAt_evenStrideObs (x : ZMod 40 → ℝ) :
    HasFDerivAt evenStrideObs (Matrix.mulVecLin evenStrideObsMatrix).toContinuousLinearMap x :=
  (Matrix.mulVecLin evenStrideObsMatrix).toContinuousLinearMap.hasFDerivAt

/-- Global Fréchet differentiability of `evenStrideObs`. -/
theorem differentiable_evenStrideObs : Differentiable ℝ evenStrideObs :=
  fun x ↦ (hasFDerivAt_evenStrideObs x).differentiableAt

/-- Arbitrary-order smoothness of `evenStrideObs`. -/
theorem contDiff_evenStrideObs {m : WithTop ℕ∞} : ContDiff ℝ m evenStrideObs :=
  (Matrix.mulVecLin evenStrideObsMatrix).toContinuousLinearMap.contDiff

end Lorenz96BenchmarkSetup

/-! ### 3. RK4 stencil localization inside `cyclicBandPattern` -/

section StencilLocalization

open PaperLib

private lemma mem_lorenz96Stencil_shift {n : ℕ} {i m : ZMod n}
    (hm : m ∈ Dynamics.lorenz96Stencil i) :
    ∃ δ : ℕ, δ ≤ 3 ∧ m = i - (2 : ZMod n) + (δ : ZMod n) := by
  rw [Dynamics.lorenz96Stencil_def] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨1, by omega, by norm_num; ring⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨3, by omega, by norm_num; ring⟩

private lemma mem_lorenz96StencilNhd_shift {n : ℕ} (k : ℕ) {S : Set (ZMod n)} {m : ZMod n}
    (hm : m ∈ Dynamics.lorenz96StencilNhd k S) :
    ∃ j ∈ S, ∃ δ : ℕ, δ ≤ 3 * k ∧ m = j - ((2 * k : ℕ) : ZMod n) + (δ : ZMod n) := by
  induction k generalizing m with
  | zero =>
    rw [Dynamics.lorenz96StencilNhd_zero] at hm
    exact ⟨m, hm, 0, by omega, by simp⟩
  | succ k ih =>
    change ∃ i ∈ Dynamics.lorenz96StencilNhd k S, m ∈ Dynamics.lorenz96Stencil i at hm
    rcases hm with ⟨i, hi, hmi⟩
    rcases ih hi with ⟨j, hjS, δ₁, hδ₁, hij⟩
    rcases mem_lorenz96Stencil_shift hmi with ⟨δ₂, hδ₂, hmi_eq⟩
    refine ⟨j, hjS, δ₁ + δ₂, by omega, ?_⟩
    rw [hmi_eq, hij]
    push_cast
    ring

/-- For half-bandwidth `8 ≤ r` (such as $r = 8$, i.e., $N_{\mathrm{sp}} = 17$), the four-step
Lorenz-96 RK4 stencil neighborhood `Dynamics.lorenz96StencilNhd 4 {j}` is contained in the
`j`-th column of `cyclicBandPattern n r`. -/
theorem lorenz96StencilNhd_four_singleton_subset_cyclicBandPattern {n r : ℕ} (hr : 8 ≤ r)
    (j : ZMod n) :
    Dynamics.lorenz96StencilNhd 4 {j} ⊆ Matrix.colSparsity (cyclicBandPattern n r) j := by
  intro m hm
  rcases mem_lorenz96StencilNhd_shift 4 hm with ⟨j', hj', δ, hδ, hm_eq⟩
  rw [Set.mem_singleton_iff] at hj'
  subst hj'
  refine ⟨δ + (r - 8), by omega, ?_⟩
  have hcast : ((δ + (r - 8) : ℕ) : ZMod n) = (δ : ZMod n) + (r : ZMod n) - (8 : ℕ) := by
    apply eq_sub_of_add_eq'
    rw [← Nat.cast_add, ← Nat.cast_add]
    congr 1
    omega
  rw [hm_eq, hcast]
  push_cast
  ring

/-- For every half-bandwidth `r : ℕ`, the four-step Lorenz-96 RK4 stencil neighborhood of column
`j` of `cyclicBandPattern n r` is contained in column `j` of `cyclicBandPattern n (r + 8)`. -/
theorem lorenz96StencilNhd_four_colSparsity_subset_cyclicBandPattern (n r : ℕ) (j : ZMod n) :
    Dynamics.lorenz96StencilNhd 4 (Matrix.colSparsity (cyclicBandPattern n r) j) ⊆
      Matrix.colSparsity (cyclicBandPattern n (r + 8)) j := by
  intro m hm
  rcases mem_lorenz96StencilNhd_shift 4 hm with ⟨i, hi, δ₁, hδ₁, hm_eq⟩
  rcases mem_colSparsity_cyclicBandPattern_iff.mp hi with ⟨δ₂, hδ₂, hi_eq⟩
  refine ⟨δ₁ + δ₂, by omega, ?_⟩
  rw [hm_eq, hi_eq]
  push_cast
  ring

/-- Single-site component-evaluation exactness for `Dynamics.lorenz96RK4Step` when `8 ≤ r`
($N_{\mathrm{sp}} \ge 17$): evaluating the `j`-th output component of `lorenz96RK4Step F dt` uses
only the input entries in `Matrix.colSparsity (cyclicBandPattern n r) j`. -/
theorem compEvalTwo_lorenz96RK4Step_singleton_cyclicBandPattern {n r : ℕ} (hr : 8 ≤ r)
    (F dt : ℝ) (j : ZMod n)
    [DecidablePred (· ∈ Matrix.colSparsity (cyclicBandPattern n r) j)]
    [DecidablePred (· ∈ ({j} : Set (ZMod n)))] (x : ZMod n → ℝ) :
    compEvalTwo (Dynamics.lorenz96RK4Step F dt)
        (Matrix.colSparsity (cyclicBandPattern n r) j) ({j} : Set (ZMod n)) x =
      compEval (Dynamics.lorenz96RK4Step F dt) ({j} : Set (ZMod n)) x := by
  refine compEvalTwo_eq_compEval_of_local (Dynamics.lorenz96RK4Step F dt) _ _ ?_ x
  intro u v huv i hi
  rcases Set.mem_singleton_iff.mp hi with rfl
  refine Dynamics.lorenz96RK4Step_congr_stencilNhd F dt ?_ (Set.mem_singleton i)
  intro m hm
  exact huv m (lorenz96StencilNhd_four_singleton_subset_cyclicBandPattern hr i hm)

/-- Columnwise two-index component-evaluation exactness for `Dynamics.lorenz96RK4Step` for
arbitrary half-bandwidth `r : ℕ` (covering $N_{\mathrm{sp}} = 7, 11, 17$): evaluating outputs on
`colSparsity (cyclicBandPattern n r) j` requires only inputs on
`colSparsity (cyclicBandPattern n (r + 8)) j`. -/
theorem compEvalTwo_lorenz96RK4Step_cyclicBandPattern (n r : ℕ) (F dt : ℝ) (j : ZMod n)
    [DecidablePred (· ∈ Matrix.colSparsity (cyclicBandPattern n (r + 8)) j)]
    [DecidablePred (· ∈ Matrix.colSparsity (cyclicBandPattern n r) j)] (x : ZMod n → ℝ) :
    compEvalTwo (Dynamics.lorenz96RK4Step F dt)
        (Matrix.colSparsity (cyclicBandPattern n (r + 8)) j)
        (Matrix.colSparsity (cyclicBandPattern n r) j) x =
      compEval (Dynamics.lorenz96RK4Step F dt)
        (Matrix.colSparsity (cyclicBandPattern n r) j) x := by
  refine compEvalTwo_eq_compEval_of_local (Dynamics.lorenz96RK4Step F dt) _ _ ?_ x
  intro u v huv i hi
  refine Dynamics.lorenz96RK4Step_congr_stencilNhd F dt ?_ hi
  intro m hm
  exact huv m (lorenz96StencilNhd_four_colSparsity_subset_cyclicBandPattern n r j hm)

end StencilLocalization

/-! ### 4. Assimilation RMSE accuracy metric and evaluation-count comparisons -/

section RMSEAndEvaluationCounts

/-- Root-mean-square estimation error across discrete steps $0, 1, \dots, N_t$ and state
coordinates $\iota$ (Eq. (20)):
$\mathrm{RMSE} = \sqrt{\frac{1}{n(N_t+1)}
\sum_{k=0}^{N_t} \|x^a(k) - x^{\mathrm{truth}}(k)\|_2^2}$. -/
noncomputable def assimilationRMSE {ι : Type*} [Fintype ι] (Nt : ℕ)
    (xa xtruth : ℕ → (ι → ℝ)) : ℝ :=
  Real.sqrt (((1 : ℝ) / ((Fintype.card ι : ℝ) * ((Nt + 1 : ℕ) : ℝ))) *
    ∑ k ∈ Finset.range (Nt + 1), ∑ i : ι, (xa k i - xtruth k i) ^ 2)

theorem assimilationRMSE_def {ι : Type*} [Fintype ι] (Nt : ℕ) (xa xtruth : ℕ → (ι → ℝ)) :
    assimilationRMSE Nt xa xtruth =
      Real.sqrt (((1 : ℝ) / ((Fintype.card ι : ℝ) * ((Nt + 1 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range (Nt + 1), ∑ i : ι, (xa k i - xtruth k i) ^ 2) := rfl

/-- `assimilationRMSE` is always nonnegative. -/
theorem assimilationRMSE_nonneg {ι : Type*} [Fintype ι] (Nt : ℕ) (xa xtruth : ℕ → (ι → ℝ)) :
    0 ≤ assimilationRMSE Nt xa xtruth :=
  Real.sqrt_nonneg _

/-- Exact recovery `xa = xtruth` yields zero `assimilationRMSE`. -/
@[simp, grind =] theorem assimilationRMSE_self_eq_zero {ι : Type*} [Fintype ι] (Nt : ℕ)
    (x : ℕ → (ι → ℝ)) :
    assimilationRMSE Nt x x = 0 := by
  simp [assimilationRMSE_def]

/-- Over a nonempty finite coordinate type `ι`, `assimilationRMSE Nt xa xtruth = 0` if and only
if `xa k = xtruth k` at every step `k ≤ Nt`. -/
theorem assimilationRMSE_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (Nt : ℕ)
    (xa xtruth : ℕ → (ι → ℝ)) :
    assimilationRMSE Nt xa xtruth = 0 ↔ ∀ k ≤ Nt, xa k = xtruth k := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNt : (0 : ℝ) < ((Nt + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos Nt)
  have hcoeff : (0 : ℝ) < (1 : ℝ) / ((Fintype.card ι : ℝ) * ((Nt + 1 : ℕ) : ℝ)) := by
    positivity
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.range (Nt + 1), ∑ i : ι, (xa k i - xtruth k i) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [assimilationRMSE_def, Real.sqrt_eq_zero (mul_nonneg hcoeff.le hsum_nonneg), mul_eq_zero,
    or_iff_right hcoeff.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨fun h k hk ↦ funext fun i ↦ ?_, fun h k hk ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp (h k hk) i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · simp [h k hk]

/-- Per-cycle scalar component evaluation count $n + 2 n N_{\mathrm{sp}}$ for the Sparse UKF
(`1` full mean propagation of $n$ components plus $2 n$ sigma points each evaluated on
$N_{\mathrm{sp}}$ components). -/
def sparseUKFEvalCount (n Nsp : ℕ) : ℕ := n + 2 * n * Nsp

theorem sparseUKFEvalCount_def (n Nsp : ℕ) : sparseUKFEvalCount n Nsp = n + 2 * n * Nsp := rfl

/-- Factored form `sparseUKFEvalCount n Nsp = n * (1 + 2 * Nsp)`. -/
theorem sparseUKFEvalCount_eq (n Nsp : ℕ) : sparseUKFEvalCount n Nsp = n * (1 + 2 * Nsp) := by
  rw [sparseUKFEvalCount_def]
  ring

/-- Table 2 Sparse UKF evaluation count for $n = 40$, $N_{\mathrm{sp}} = 7$: `600`. -/
theorem sparseUKFEvalCount_lorenz96_sp7 : sparseUKFEvalCount 40 7 = 600 := rfl

/-- Table 2 Sparse UKF evaluation count for $n = 40$, $N_{\mathrm{sp}} = 11$: `920`. -/
theorem sparseUKFEvalCount_lorenz96_sp11 : sparseUKFEvalCount 40 11 = 920 := rfl

/-- Table 3 Progressive EKF evaluation count for $n = 40$, $N_{\mathrm{sp}} = 17$, $n_p = 1$:
`720`. -/
theorem progEKFEvalCount_lorenz96_sp17_np1 : progEKFEvalCount 40 17 1 = 720 := rfl

/-- Table 3 Progressive EKF evaluation count for $n = 40$, $N_{\mathrm{sp}} = 17$, $n_p = 2$:
`1440` ($720 \times 2$). -/
theorem progEKFEvalCount_lorenz96_sp17_np2 : progEKFEvalCount 40 17 2 = 1440 := rfl

/-- Table 3 Progressive EKF evaluation count for $n = 40$, $N_{\mathrm{sp}} = 17$, $n_p = 3$:
`2160` ($720 \times 3$). -/
theorem progEKFEvalCount_lorenz96_sp17_np3 : progEKFEvalCount 40 17 3 = 2160 := rfl

/-- Single-pass Progressive EKF ($n_p = 1$) uses strictly fewer scalar component evaluations
than Sparse UKF for every positive dimension `n > 0` and column sparsity `Nsp > 0`. -/
theorem progEKFEvalCount_one_lt_sparseUKFEvalCount {n Nsp : ℕ} (hn : 0 < n) (hN : 0 < Nsp) :
    progEKFEvalCount n Nsp 1 < sparseUKFEvalCount n Nsp := by
  rw [progEKFEvalCount_def, sparseUKFEvalCount_def]
  have hpos : 0 < n * Nsp := Nat.mul_pos hn hN
  have hmul : 2 * n * Nsp = 2 * (n * Nsp) := by ring
  omega

/-- Two-pass Progressive EKF ($n_p = 2$) exceeds Sparse UKF by exactly `n` component
evaluations (e.g., `960 = 920 + 40` at $n = 40, N_{\mathrm{sp}} = 11$). -/
theorem progEKFEvalCount_two_eq_sparseUKFEvalCount_add (n Nsp : ℕ) :
    progEKFEvalCount n Nsp 2 = sparseUKFEvalCount n Nsp + n := by
  rw [progEKFEvalCount_def, sparseUKFEvalCount_def]
  ring

end RMSEAndEvaluationCounts

end Papers.arxiv_1810_04236
