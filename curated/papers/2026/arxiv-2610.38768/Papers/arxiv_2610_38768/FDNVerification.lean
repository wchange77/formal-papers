module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Karolina Prawda,
   "Structured Pruning of Feedback Delay Networks", arXiv:2610.38768 (v1),
   https://arxiv.org/abs/2610.38768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38768.FDNTransfer
public import Papers.arxiv_2610_38768.StagedOrthogonal
public import Papers.arxiv_2610_38768.CayleyCoordinates
public import Papers.arxiv_2610_38768.ModalEchoMetrics

/-!
# Delay-Line Realization, Connectivity Graphs, Non-Nestedness, and Domain Witnesses

This module connects the frequency-domain transfer function `fdnTransfer` to the time-domain
`𝔑 = ∑_i m_i` delay-line recurrence (Section II.A, Fig. 2), formalizes the `N = 4` bipartite
routing sparsity pattern (Fig. 3), the `N = 8` coupling-topology connectivity comparison (Fig. 4),
the non-nestedness of fixed-permutation staged families across depths (Section VII), and concrete
non-degenerate FDN witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `totalDelayOrder`, `IsCausalFDNTrajectory`, `hasSum_fdnDelayLine_zpow`: time-domain delay-line
  realization of order `𝔑 = ∑_i m_i` and Z-transform equivalence with `fdnTransfer`.
- `sparsityGraph4_zero_entries`: exact structural zero mask of pairwise constant-geometry routing at
  `N = 4` (Fig. 3).
- `disconnectedPairs_zero_cross_block`, `adjacentChain_zero_of_lt_dist`,
  `constGeom8_structuralSpread`: connectivity comparison at `N = 8` across independent pairs,
  adjacent chain couplings, and constant-geometry staged routing (Fig. 4).
- `not_nested_staged_families_fin_four`: non-nestedness of `L = 1` and `L = 2` staged orthogonal
  families with fixed `constGeomGather 2 2` routing at `N = 4` (Section VII).
- `hadamard4`, `hadamard4_fdn_witness`, `staged8_pairwise_and_radix4_witness`,
  `modal3_witness`: non-degenerate intended-domain FDN witnesses.

## Source correspondence

- Section II.A & Fig. 2 (`\label{fig:fdn_diagram}`): `totalDelayOrder`, `IsCausalFDNTrajectory`,
  `hasSum_fdnDelayLine_zpow`.
- Section II.B & Fig. 3 (`\label{fig:sparsity_graph}`): `sparsityGraph4_zero_entries`.
- Section II.B & Fig. 4 (`\label{fig:coupling}`): `disconnectedPairs_zero_cross_block`,
  `adjacentChain_zero_of_lt_dist`, `constGeom8_structuralSpread`.
- Section VII (`\label{sec:discussion}`): `not_nested_staged_families_fin_four`.
- Sections II–VI: `hadamard4`, `hadamard4_fdn_witness`,
  `staged8_pairwise_and_radix4_witness`, `modal3_witness`.

## Formalization notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_38768

open scoped BigOperators Matrix

/-! ### Delay-Line State-Space Realization and Z-Transform Equivalence (Section II.A, Fig. 2) -/

/-- Total delay-line state dimension `𝔑 = ∑_{i=1}^N m_i` storing all delayed samples across the
`N` channels (Section II.A). -/
def totalDelayOrder {N : ℕ} (m : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, m i

/-- Causal time-domain FDN trajectory `(x, y, s)` initialized from zero delay state (`s_i(n) = 0`
for `n < m_i`), with attenuation `Γ` preceding feedback mixing `A` (`fdnLoopMatrix A γ m`). -/
def IsCausalFDNTrajectory {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (x y : ℕ → ℝ) (s : Fin N → ℕ → ℝ) : Prop :=
  (∀ (i : Fin N) (n : ℕ), n < m i → s i n = 0) ∧
  (∀ (i : Fin N) (n : ℕ),
    s i (n + m i) = ∑ j : Fin N, fdnLoopMatrix A γ m i j * s j n + b i * x n) ∧
  (∀ n : ℕ, y n = ∑ i : Fin N, c i * s i n + d * x n)

/-- **Time-to-frequency transfer-function equivalence**: for any causal FDN trajectory driven from
zero initial state, the unilateral Z-transform `Y(z) = ∑_{n=0}^∞ y(n) z^{-n}` satisfies
`Y(z) = H(z) X(z)` wherever the series converge and `D_m(z) - A Γ` is invertible. -/
theorem hasSum_fdnDelayLine_zpow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    {m : Fin N → ℕ} {b c : Fin N → ℝ} {d : ℝ} {x y : ℕ → ℝ} {s : Fin N → ℕ → ℝ}
    (htraj : IsCausalFDNTrajectory A γ m b c d x y s) {z : ℂ} (hz : z ≠ 0)
    (hUnit : IsUnit (fdnSystemMatrix A γ m z)) {Xz : ℂ} {Sz : Fin N → ℂ}
    (hx : HasSum (fun n : ℕ ↦ (x n : ℂ) * z⁻¹ ^ n) Xz)
    (hs : ∀ i : Fin N, HasSum (fun n : ℕ ↦ (s i n : ℂ) * z⁻¹ ^ n) (Sz i)) :
    HasSum (fun n : ℕ ↦ (y n : ℂ) * z⁻¹ ^ n) (fdnTransfer A γ m b c d z * Xz) := by
  rcases htraj with ⟨hinit, hrec, hout⟩
  have hshift : ∀ i : Fin N,
      HasSum (fun n : ℕ ↦ (s i (n + m i) : ℂ) * z⁻¹ ^ n) (z ^ m i * Sz i) := by
    intro i
    have h1 : HasSum (fun n : ℕ ↦ (s i (n + m i) : ℂ) * z⁻¹ ^ (n + m i))
        (Sz i - ∑ n ∈ Finset.range (m i), (s i n : ℂ) * z⁻¹ ^ n) := by
      refine (hasSum_nat_add_iff (f := fun n : ℕ ↦ (s i n : ℂ) * z⁻¹ ^ n) (m i)).mpr ?_
      simpa [sub_add_cancel] using hs i
    have hzero_range : ∑ n ∈ Finset.range (m i), (s i n : ℂ) * z⁻¹ ^ n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [hinit i n (Finset.mem_range.mp hn)]
      simp
    rw [hzero_range, sub_zero] at h1
    have h2 := h1.mul_left (z ^ m i)
    refine h2.congr_fun fun n ↦ ?_
    have hpowz : z ^ m i ≠ 0 := pow_ne_zero _ hz
    calc
      (s i (n + m i) : ℂ) * z⁻¹ ^ n
          = (z ^ m i * (z ^ m i)⁻¹) * ((s i (n + m i) : ℂ) * z⁻¹ ^ n) := by
            rw [mul_inv_cancel₀ hpowz, one_mul]
      _ = z ^ m i * ((s i (n + m i) : ℂ) * z⁻¹ ^ (n + m i)) := by
            rw [pow_add, inv_pow]; ring
  have hrow : ∀ i : Fin N,
      z ^ m i * Sz i =
        ∑ j : Fin N, (fdnLoopMatrix A γ m i j : ℂ) * Sz j + (b i : ℂ) * Xz := by
    intro i
    have hsumj :
        HasSum
          (fun n : ℕ ↦ ∑ j : Fin N, (fdnLoopMatrix A γ m i j : ℂ) * ((s j n : ℂ) * z⁻¹ ^ n))
          (∑ j : Fin N, (fdnLoopMatrix A γ m i j : ℂ) * Sz j) :=
      hasSum_sum fun j _ ↦ (hs j).mul_left _
    have hxb : HasSum (fun n : ℕ ↦ (b i : ℂ) * ((x n : ℂ) * z⁻¹ ^ n)) ((b i : ℂ) * Xz) :=
      hx.mul_left _
    have hrhs : HasSum (fun n : ℕ ↦ (s i (n + m i) : ℂ) * z⁻¹ ^ n)
        (∑ j : Fin N, (fdnLoopMatrix A γ m i j : ℂ) * Sz j + (b i : ℂ) * Xz) := by
      refine (hsumj.add hxb).congr_fun fun n ↦ ?_
      simp only [hrec i n, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul, add_mul, mul_assoc]
    exact (hshift i).unique hrhs
  have hsys : fdnSystemMatrix A γ m z *ᵥ Sz = Xz • (Complex.ofReal ∘ b) := by
    rw [fdnSystemMatrix_def, Matrix.sub_mulVec]
    ext i
    simp only [Pi.sub_apply, delayMatrix_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hrow i]
    simp only [Matrix.map_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      fdnLoopMatrix_def, attenuationMatrix_def, Matrix.mul_diagonal, Complex.ofReal_mul]
    ring
  have hSz : Sz = Xz • (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b)) := by
    calc
      Sz = (fdnResolvent A γ m z * fdnSystemMatrix A γ m z) *ᵥ Sz := by
            rw [fdnResolvent_mul_fdnSystemMatrix hUnit, Matrix.one_mulVec]
      _ = fdnResolvent A γ m z *ᵥ (fdnSystemMatrix A γ m z *ᵥ Sz) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = fdnResolvent A γ m z *ᵥ (Xz • (Complex.ofReal ∘ b)) := by rw [hsys]
      _ = Xz • (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b)) := Matrix.mulVec_smul _ _ _
  have hy_sum :
      HasSum (fun n : ℕ ↦ (y n : ℂ) * z⁻¹ ^ n)
        (∑ i : Fin N, (c i : ℂ) * Sz i + (d : ℂ) * Xz) := by
    have hsumc :
        HasSum (fun n : ℕ ↦ ∑ i : Fin N, (c i : ℂ) * ((s i n : ℂ) * z⁻¹ ^ n))
          (∑ i : Fin N, (c i : ℂ) * Sz i) :=
      hasSum_sum fun i _ ↦ (hs i).mul_left _
    have hxd : HasSum (fun n : ℕ ↦ (d : ℂ) * ((x n : ℂ) * z⁻¹ ^ n)) ((d : ℂ) * Xz) :=
      hx.mul_left _
    refine (hsumc.add hxd).congr_fun fun n ↦ ?_
    simp only [hout n, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, add_mul, mul_assoc]
  convert hy_sum using 1
  rw [hSz, fdnTransfer_def]
  simp only [dotProduct, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Bipartite Sparsity Pattern (Fig. 3), Connectivity (Fig. 4), and Non-Nestedness -/

/-- **Bipartite routing sparsity pattern (`Fig. 3`, `sparsity_graph.tex`)**: for `N = 4, b = 2,
Q = 2` with constant-geometry gather `constGeomGather 2 2`, every single-layer operator `Φ = B P`
vanishes identically on the 8 structural blank positions `(0,1), (0,3), (1,1), (1,3), (2,0), (2,2),
(3,0), (3,2)` for every choice of `2 × 2` blocks `W`. -/
theorem sparsityGraph4_zero_entries (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    let M := stageLayerMatrix W (constGeomGather 2 2)
    M 0 1 = 0 ∧ M 0 3 = 0 ∧ M 1 1 = 0 ∧ M 1 3 = 0 ∧
    M 2 0 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 2 = 0 := by
  intro M
  have hperm0 : gatherPerm (constGeomGather 2 2) 0 = 0 := by
    apply Fin.ext
    change (gatherPerm (constGeomGather 2 2) (blockIndexEquiv 2 2 (0, 0))).1 = 0
    rw [gatherPerm_apply_block, constGeomGather_apply_val]
    simp
  have hperm1 : gatherPerm (constGeomGather 2 2) 1 = 2 := by
    apply Fin.ext
    rw [← show blockIndexEquiv 2 2 (0, 1) = 1 from Fin.ext rfl, gatherPerm_apply_block,
      constGeomGather_apply_val]
    simp
  have hperm2 : gatherPerm (constGeomGather 2 2) 2 = 1 := by
    apply Fin.ext
    rw [← show blockIndexEquiv 2 2 (1, 0) = 2 from Fin.ext rfl, gatherPerm_apply_block,
      constGeomGather_apply_val]
    simp
  have hperm3 : gatherPerm (constGeomGather 2 2) 3 = 3 := by
    apply Fin.ext
    change (gatherPerm (constGeomGather 2 2) (blockIndexEquiv 2 2 (1, 1))).1 = 3
    rw [gatherPerm_apply_block, constGeomGather_apply_val]
    simp
  have hP01 : gatherMatrix (constGeomGather 2 2) 0 1 = 0 := by rw [gatherMatrix_def]; simp [hperm0]
  have hP03 : gatherMatrix (constGeomGather 2 2) 0 3 = 0 := by rw [gatherMatrix_def]; simp [hperm0]
  have hP11 : gatherMatrix (constGeomGather 2 2) 1 1 = 0 := by rw [gatherMatrix_def]; simp [hperm1]
  have hP13 : gatherMatrix (constGeomGather 2 2) 1 3 = 0 := by rw [gatherMatrix_def]; simp [hperm1]
  have hP20 : gatherMatrix (constGeomGather 2 2) 2 0 = 0 := by rw [gatherMatrix_def]; simp [hperm2]
  have hP22 : gatherMatrix (constGeomGather 2 2) 2 2 = 0 := by rw [gatherMatrix_def]; simp [hperm2]
  have hP30 : gatherMatrix (constGeomGather 2 2) 3 0 = 0 := by rw [gatherMatrix_def]; simp [hperm3]
  have hP32 : gatherMatrix (constGeomGather 2 2) 3 2 = 0 := by rw [gatherMatrix_def]; simp [hperm3]
  have hB02 : blockDiagMatrix W 0 2 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have hB03 : blockDiagMatrix W 0 3 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have hB12 : blockDiagMatrix W 1 2 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have hB13 : blockDiagMatrix W 1 3 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have hB20 : blockDiagMatrix W 2 0 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have hB21 : blockDiagMatrix W 2 1 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have hB30 : blockDiagMatrix W 3 0 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have hB31 : blockDiagMatrix W 3 1 = 0 := blockDiagMatrix_apply_of_div_ne W (by decide)
  have entry_eq : ∀ i j : Fin (2 * 2),
      M i j =
        blockDiagMatrix W i 0 * gatherMatrix (constGeomGather 2 2) 0 j +
        blockDiagMatrix W i 1 * gatherMatrix (constGeomGather 2 2) 1 j +
        blockDiagMatrix W i 2 * gatherMatrix (constGeomGather 2 2) 2 j +
        blockDiagMatrix W i 3 * gatherMatrix (constGeomGather 2 2) 3 j := by
    intro i j
    dsimp only [M]
    rw [stageLayerMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [entry_eq, hP01, hP11, hB02, hB03]; ring
  · rw [entry_eq, hP03, hP13, hB02, hB03]; ring
  · rw [entry_eq, hP01, hP11, hB12, hB13]; ring
  · rw [entry_eq, hP03, hP13, hB12, hB13]; ring
  · rw [entry_eq, hB20, hB21, hP20, hP30]; ring
  · rw [entry_eq, hB20, hB21, hP22, hP32]; ring
  · rw [entry_eq, hB30, hB31, hP20, hP30]; ring
  · rw [entry_eq, hB30, hB31, hP22, hP32]; ring

/-- **Disconnected independent pairs (`Fig. 4(a)`)**: without cross-block routing (`π_ℓ =
blockIndexEquiv Q b`), `gatherMatrix (blockIndexEquiv Q b) = 1`, so any `L`-layer product remains
strictly block-diagonal and cannot couple distinct `b`-blocks (`k₁ ≠ k₂`) at any depth `L`. -/
theorem disconnectedPairs_zero_cross_block {Q b : ℕ} :
    {L : ℕ} →
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    {k₁ k₂ : Fin Q} → k₁ ≠ k₂ → (r j : Fin b) →
    stagedMatrix W (fun _ ↦ blockIndexEquiv Q b)
      (blockIndexEquiv Q b (k₁, r)) (blockIndexEquiv Q b (k₂, j)) = 0
  | 0, _, k₁, k₂, hk, r, j => by
      have hne : blockIndexEquiv Q b (k₁, r) ≠ blockIndexEquiv Q b (k₂, j) := fun h ↦
        hk (congrArg Prod.fst ((blockIndexEquiv Q b).injective h))
      rw [stagedMatrix_zero]
      simp [hne]
  | L + 1, W, k₁, k₂, hk, r, j => by
      have hid_perm : gatherPerm (blockIndexEquiv Q b) = 1 := by
        rw [gatherPerm_def]
        ext i; simp
      have hid_mat : gatherMatrix (blockIndexEquiv Q b) = 1 := by
        rw [gatherMatrix_def, hid_perm, Matrix.permMatrix_one]
      rw [stagedMatrix_succ, stageLayerMatrix_def, hid_mat, Matrix.mul_one, Matrix.mul_apply]
      rw [← Equiv.sum_comp (blockIndexEquiv Q b), Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk1 : k₁ = k
      · subst hk1
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [disconnectedPairs_zero_cross_block (fun ℓ ↦ W ℓ.castSucc) hk m j, mul_zero]
      · refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [blockDiagMatrix_apply_of_ne _ hk1, zero_mul]

/-- Ordered matrix product of a list of `N × N` real matrices. -/
def listMatProd {N : ℕ} : List (Matrix (Fin N) (Fin N) ℝ) → Matrix (Fin N) (Fin N) ℝ
  | [] => 1
  | M :: Ms => M * listMatProd Ms

/-- **Adjacent-coupling chain propagation bound (`Fig. 4(b)`)**: if each stage couples only
neighboring channels `|i - j| ≤ 1`, then any `L`-stage product vanishes at `(i, j)` whenever
`L < |i - j|`. -/
theorem adjacentChain_zero_of_lt_dist {N : ℕ} :
    (Ms : List (Matrix (Fin N) (Fin N) ℝ)) →
    (∀ M ∈ Ms, ∀ i j : Fin N, M i j ≠ 0 → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1) →
    ∀ i j : Fin N, Ms.length < Int.natAbs ((i : ℤ) - (j : ℤ)) →
    listMatProd Ms i j = 0
  | [], _, i, j, hdist => by
      simp only [List.length_nil] at hdist
      have hne : i ≠ j := fun h ↦ by subst h; simp at hdist
      simp [listMatProd, hne]
  | M :: Ms, hadj, i, j, hdist => by
      simp only [listMatProd, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hMik : M i k = 0
      · rw [hMik, zero_mul]
      · have hd1 : Int.natAbs ((i : ℤ) - (k : ℤ)) ≤ 1 :=
          hadj M (List.mem_cons_self ..) i k hMik
        have hd2 : Ms.length < Int.natAbs ((k : ℤ) - (j : ℤ)) := by
          simp only [List.length_cons] at hdist
          omega
        rw [adjacentChain_zero_of_lt_dist Ms
          (fun A hA ↦ hadj A (List.mem_cons_of_mem _ hA)) k j hd2, mul_zero]

/-- **Constant-geometry structural spread at `N = 8, b = 2` (`Fig. 4(c)`)**: from any output
channel, the reachable input count grows `1 → 2 → 4 → 8` across depths `L = 0, 1, 2, 3`. -/
theorem constGeom8_structuralSpread (o : Fin (4 * 2)) :
    (structuralSupport 4 2 0 o).card = 1 ∧
    (structuralSupport 4 2 1 o).card = 2 ∧
    (structuralSupport 4 2 2 o).card = 4 ∧
    (structuralSupport 4 2 3 o).card = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using structuralSupport_card (N := 8) (Q := 4) (b := 2) (a := 3) (c := 1)
      rfl rfl (by decide) (by decide) rfl rfl 0 o
  · simpa using structuralSupport_card (N := 8) (Q := 4) (b := 2) (a := 3) (c := 1)
      rfl rfl (by decide) (by decide) rfl rfl 1 o
  · simpa using structuralSupport_card (N := 8) (Q := 4) (b := 2) (a := 3) (c := 1)
      rfl rfl (by decide) (by decide) rfl rfl 2 o
  · simpa using structuralSupport_card (N := 8) (Q := 4) (b := 2) (a := 3) (c := 1)
      rfl rfl (by decide) (by decide) rfl rfl 3 o

/-- **Non-nestedness of fixed-permutation staged orthogonal families across depths (Section VII)**:
for `N = 4, b = 2, Q = 2` with repeated constant-geometry routing `π₀ = constGeomGather 2 2`, no
`L = 2` staged orthogonal matrix `(B₁ P)(B₀ P)` can equal any `L = 1` staged orthogonal matrix
`B'₀ P`, because `P` is not `2 × 2` block-diagonal. -/
theorem not_nested_staged_families_fin_four
    {W₁ : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {W₂ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hW₂ : ∀ ℓ k, W₂ ℓ k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    stagedMatrix W₂ (fun _ ↦ constGeomGather 2 2) ≠
      stagedMatrix W₁ (fun _ ↦ constGeomGather 2 2) := by
  intro heq
  set P := gatherMatrix (constGeomGather 2 2)
  have hP_orth := gatherMatrix_mem_orthogonalGroup (constGeomGather 2 2)
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hP_orth
  have hB1_orth : blockDiagMatrix (W₂ 1) ∈ Matrix.orthogonalGroup (Fin (2 * 2)) ℝ :=
    blockDiagMatrix_mem_orthogonalGroup (hW₂ 1)
  have hB0_orth : blockDiagMatrix (W₂ 0) ∈ Matrix.orthogonalGroup (Fin (2 * 2)) ℝ :=
    blockDiagMatrix_mem_orthogonalGroup (hW₂ 0)
  have hB1tB1 : (blockDiagMatrix (W₂ 1))ᵀ * blockDiagMatrix (W₂ 1) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp hB1_orth
  have hB0B0t : blockDiagMatrix (W₂ 0) * (blockDiagMatrix (W₂ 0))ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp hB0_orth
  have hS1 : stagedMatrix W₁ (fun _ ↦ constGeomGather 2 2) = blockDiagMatrix (W₁ 0) * P := by
    rw [stagedMatrix_succ, stagedMatrix_zero, stageLayerMatrix_def, Matrix.mul_one]
    rfl
  have hS2 : stagedMatrix W₂ (fun _ ↦ constGeomGather 2 2) =
      blockDiagMatrix (W₂ 1) * P * (blockDiagMatrix (W₂ 0) * P) := by
    rw [stagedMatrix_succ, stagedMatrix_succ, stagedMatrix_zero, stageLayerMatrix_def,
      stageLayerMatrix_def, Matrix.mul_one]
    rfl
  rw [hS2, hS1] at heq
  have hP_eq : P =
      blockDiagMatrix (fun k ↦ (W₂ 1 k)ᵀ * W₁ 0 k * (W₂ 0 k)ᵀ) := by
    calc
      P = ((blockDiagMatrix (W₂ 1))ᵀ * blockDiagMatrix (W₂ 1)) * P *
            ((blockDiagMatrix (W₂ 0) * P) * Pᵀ) * (blockDiagMatrix (W₂ 0))ᵀ := by
          rw [hB1tB1, Matrix.one_mul]
          simp only [Matrix.mul_assoc, hPPt, Matrix.mul_one, hB0B0t]
      _ = (blockDiagMatrix (W₂ 1))ᵀ *
            (blockDiagMatrix (W₂ 1) * P * (blockDiagMatrix (W₂ 0) * P)) *
            Pᵀ * (blockDiagMatrix (W₂ 0))ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (blockDiagMatrix (W₂ 1))ᵀ * (blockDiagMatrix (W₁ 0) * P) * Pᵀ *
            (blockDiagMatrix (W₂ 0))ᵀ := by
          rw [heq]
      _ = (blockDiagMatrix (W₂ 1))ᵀ * blockDiagMatrix (W₁ 0) * (blockDiagMatrix (W₂ 0))ᵀ := by
          simp only [Matrix.mul_assoc, hPPt, Matrix.mul_one]
      _ = blockDiagMatrix (fun k ↦ (W₂ 1 k)ᵀ * W₁ 0 k * (W₂ 0 k)ᵀ) := by
          rw [blockDiagMatrix_transpose, blockDiagMatrix_transpose, blockDiagMatrix_mul,
            blockDiagMatrix_mul]
  have h12 := congrFun (congrFun hP_eq 1) 2
  have hP12 : P 1 2 = 1 := by
    dsimp only [P]
    rw [gatherMatrix_def]
    have hperm1 : gatherPerm (constGeomGather 2 2) 1 = 2 := by
      apply Fin.ext
      rw [← show blockIndexEquiv 2 2 (0, 1) = 1 from Fin.ext rfl, gatherPerm_apply_block,
        constGeomGather_apply_val]
      simp
    simp [hperm1]
  have hB12 : blockDiagMatrix (fun k ↦ (W₂ 1 k)ᵀ * W₁ 0 k * (W₂ 0 k)ᵀ) 1 2 = 0 :=
    blockDiagMatrix_apply_of_div_ne _ (by decide)
  linarith

/-! ### Non-Degenerate Intended-Domain FDN Witnesses -/

/-- Normalized `4 × 4` Sylvester–Hadamard orthogonal feedback matrix `(1/2) H_4`. -/
noncomputable def hadamard4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![1, 1, 1, 1],
      ![1, -1, 1, -1],
      ![1, 1, -1, -1],
      ![1, -1, -1, 1]]

/-- `hadamard4` is involutive (`hadamard4 * hadamard4 = 1`) and symmetric. -/
theorem hadamard4_mul_self : hadamard4 * hadamard4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `hadamard4` belongs to the real orthogonal group `O(4)`. -/
theorem hadamard4_mem_orthogonalGroup : hadamard4 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hsymm : hadamard4ᵀ = hadamard4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamard4]
  rw [hsymm, hadamard4_mul_self]

/-- **Intended-domain FDN witness (`N = 4`)**: for the orthogonal Hadamard FDN with `γ = 1/2`,
unit delays `m = ![1, 1, 1, 1]` (total order `𝔑 = 4`), and `b = c = ![1, 0, 0, 0]`, the system
matrix is invertible on the unit circle, `H_{hadamard4}(0) = 5/3 ≠ 0`, and the default
512-bin log-spectral distance from the uncoupled identity FDN is strictly positive. -/
theorem hadamard4_fdn_witness :
    let m : Fin 4 → ℕ := ![1, 1, 1, 1]
    let b : Fin 4 → ℝ := ![1, 0, 0, 0]
    totalDelayOrder m = 4 ∧
    IsUnit (fdnSystemMatrix hadamard4 (1 / 2) m 1) ∧
    fdnFreqResponse hadamard4 (1 / 2) m b b 0 0 ≠ 0 ∧
    0 < defaultLogSpectralDistance hadamard4 1 (1 / 2) m b b := by
  intro m b
  have hm : ∀ i : Fin 4, 1 ≤ m i := fun i ↦ by fin_cases i <;> decide
  have h1_orth : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    Submonoid.one_mem _
  have hUnitH : IsUnit (fdnSystemMatrix hadamard4 (1 / 2) m 1) :=
    isUnit_fdnSystemMatrix_of_norm_eq_one hadamard4_mem_orthogonalGroup
      (by norm_num) (by norm_num) hm (by norm_num)
  have hUnitI : IsUnit (fdnSystemMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) (1 / 2) m 1) :=
    isUnit_fdnSystemMatrix_of_norm_eq_one h1_orth
      (by norm_num) (by norm_num) hm (by norm_num)
  have hinvH :
      fdnResolvent hadamard4 (1 / 2) m 1 =
        (4 / 3 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) +
          (1 / 2 : ℂ) • hadamard4.map Complex.ofReal) := by
    rw [fdnResolvent_def]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fdnSystemMatrix_def, fdnLoopMatrix_def, delayMatrix_def, attenuationMatrix_def,
        hadamard4, m, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hrespH : fdnFreqResponse hadamard4 (1 / 2) m b b 0 0 = (5 / 3 : ℂ) := by
    simp only [fdnFreqResponse_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      fdnTransfer_zero_direct, hinvH]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hadamard4, b]
    norm_num
  have hinvI :
      fdnResolvent (1 : Matrix (Fin 4) (Fin 4) ℝ) (1 / 2) m 1 =
        (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [fdnResolvent_def]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fdnSystemMatrix_def, fdnLoopMatrix_def, delayMatrix_def, attenuationMatrix_def,
        m, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have hrespI : fdnFreqResponse (1 : Matrix (Fin 4) (Fin 4) ℝ) (1 / 2) m b b 0 0 = (2 : ℂ) := by
    simp only [fdnFreqResponse_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      fdnTransfer_zero_direct, hinvI]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, b]
  have hlsd_pos : 0 < defaultLogSpectralDistance hadamard4 1 (1 / 2) m b b := by
    rw [defaultLogSpectralDistance_def, logSpectralDistance_def]
    refine Real.sqrt_pos.mpr (mul_pos (by norm_num) ?_)
    let f : Fin 512 → ℝ := fun k ↦
      (logSpectralTerm
        (fdnFreqResponse hadamard4 (1 / 2) m b b 0 (logSpectralGridFreq 512 k))
        (fdnFreqResponse 1 (1 / 2) m b b 0 (logSpectralGridFreq 512 k))
        ((10 : ℝ) ^ (-30 : ℤ))) ^ 2
    have hterm0 : 0 < f 0 := by
      dsimp only [f]
      have hfreq0 : logSpectralGridFreq 512 0 = 0 := by
        rw [logSpectralGridFreq_def]; simp
      rw [hfreq0, hrespH, hrespI, logSpectralTerm_def]
      refine sq_pos_of_ne_zero ?_
      have hne1 :
          (‖(5 / 3 : ℂ)‖ + (10 : ℝ) ^ (-30 : ℤ)) /
            (‖(2 : ℂ)‖ + (10 : ℝ) ^ (-30 : ℤ)) ≠ 1 := by
        norm_num
      have hpos_arg :
          0 < (‖(5 / 3 : ℂ)‖ + (10 : ℝ) ^ (-30 : ℤ)) /
            (‖(2 : ℂ)‖ + (10 : ℝ) ^ (-30 : ℤ)) := by
        norm_num
      have hlog_ne :
          Real.logb 10 ((‖(5 / 3 : ℂ)‖ + (10 : ℝ) ^ (-30 : ℤ)) /
            (‖(2 : ℂ)‖ + (10 : ℝ) ^ (-30 : ℤ))) ≠ 0 := by
        intro hlog0
        have hrpow :=
          (Real.logb_eq_iff_rpow_eq (b_pos := by norm_num) (b_ne_one := by norm_num)
            (hy := hpos_arg)).mp hlog0
        rw [Real.rpow_zero] at hrpow
        exact hne1 hrpow.symm
      exact mul_ne_zero (by norm_num) hlog_ne
    exact lt_of_lt_of_le hterm0
      (Finset.single_le_sum (f := f) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 512)))
  refine ⟨?_, hUnitH, ?_, hlsd_pos⟩
  · simp [totalDelayOrder, m, Fin.sum_univ_four]
  · rw [hrespH]; norm_num

/-- **Intended-domain staged FDN witness (`N = 8`)**: both the `3`-layer pairwise Givens staged
matrix (`b = 2, Q = 4, L = 3`) and the `2`-layer radix-4 Hadamard staged matrix
(`b = 4, Q = 2, L = 2`) under constant-geometry routing belong to `O(8)` and attain full
structural spread `8`. -/
theorem staged8_pairwise_and_radix4_witness :
    let Wpair : Fin 3 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ ↦ givensRotation (Real.pi / 4)
    let Wrad4 : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ _ ↦ hadamard4
    stagedMatrix Wpair (fun _ ↦ constGeomGather 4 2) ∈
      Matrix.orthogonalGroup (Fin (4 * 2)) ℝ ∧
    stagedMatrix Wrad4 (fun _ ↦ constGeomGather 2 4) ∈
      Matrix.orthogonalGroup (Fin (2 * 4)) ℝ ∧
    (∀ o : Fin (4 * 2), (structuralSupport 4 2 3 o).card = 8) ∧
    (∀ o : Fin (2 * 4), (structuralSupport 2 4 2 o).card = 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact stagedMatrix_mem_orthogonalGroup _ _ fun _ _ ↦ givensRotation_mem_orthogonalGroup _
  · exact stagedMatrix_mem_orthogonalGroup _ _ fun _ _ ↦ hadamard4_mem_orthogonalGroup
  · intro o
    simpa using structuralSupport_card (N := 8) (Q := 4) (b := 2) (a := 3) (c := 1)
      rfl rfl (by decide) (by decide) rfl rfl 3 o
  · intro o
    simpa using structuralSupport_card (N := 8) (Q := 2) (b := 4) (a := 3) (c := 2)
      rfl rfl (by decide) (by decide) rfl rfl 2 o

/-- **Intended-domain modal witness (`M = 3`)**: a 3-mode FDN with distinct stable poles
`1/2, 1/4, 1/8` and zero-sum residues `1, 1/2, -3/2` satisfies the partial-fraction Z-transform
identity and has strictly positive modal excitation spread `σ_ρ > 0`. -/
theorem modal3_witness :
    let ρ : Fin 3 → ℂ := ![1, 1 / 2, -3 / 2]
    let lam : Fin 3 → ℂ := ![1 / 2, 1 / 4, 1 / 8]
    HasSum (fun n : ℕ ↦ modalImpulseResponse ρ lam 0 n * (1 : ℂ)⁻¹ ^ n)
      (0 + ∑ i : Fin 3, ρ i * (1 - lam i * (1 : ℂ)⁻¹)⁻¹) ∧
    0 < modalExcitationSpread ρ := by
  intro ρ lam
  have hdom : ∀ i : Fin 3, ‖lam i‖ < ‖(1 : ℂ)‖ := fun i ↦ by
    fin_cases i <;> simp [lam] <;> norm_num
  have hsumρ : ∑ i : Fin 3, ρ i = 0 := by
    simp [Fin.sum_univ_three, ρ]
    norm_num
  refine ⟨hasSum_modalImpulseResponse_zpow_of_sum_residue_eq_zero ρ lam 0 1 one_ne_zero hdom
      hsumρ, ?_⟩
  rw [modalExcitationSpread_def]
  refine Real.sqrt_pos.mpr (mul_pos (by norm_num) ?_)
  have hmax : maxResidueNorm ρ = 3 / 2 := by
    rw [maxResidueNorm_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> simp [ρ] <;> norm_num
    · have h2 := norm_le_maxResidueNorm ρ 2
      rw [maxResidueNorm_def] at h2
      simpa [ρ] using h2
  have hdb0 : modalExcitationDb ρ 0 = 20 * Real.logb 10 (2 / 3) := by
    rw [modalExcitationDb_def, hmax]
    simp [ρ]
  have hdb2 : modalExcitationDb ρ 2 = 0 := by
    rw [modalExcitationDb_def, hmax]
    simp [ρ]
  have hne : modalExcitationDb ρ 0 ≠ modalExcitationDb ρ 2 := by
    rw [hdb0, hdb2]
    intro heq
    have hlog0 : Real.logb 10 (2 / 3) = 0 := by linarith
    have hrpow :=
      (Real.logb_eq_iff_rpow_eq (b_pos := by norm_num) (b_ne_one := by norm_num)
        (hy := by norm_num)).mp hlog0
    rw [Real.rpow_zero] at hrpow
    norm_num at hrpow
  set μ : ℝ := ((1 : ℝ) / (3 : ℝ)) * ∑ j : Fin 3, modalExcitationDb ρ j
  have hpos_either : 0 < (modalExcitationDb ρ 0 - μ) ^ 2 + (modalExcitationDb ρ 2 - μ) ^ 2 := by
    by_cases h0 : modalExcitationDb ρ 0 = μ
    · have h2 : modalExcitationDb ρ 2 - μ ≠ 0 := sub_ne_zero.mpr (h0 ▸ hne.symm)
      positivity
    · have h0' : modalExcitationDb ρ 0 - μ ≠ 0 := sub_ne_zero.mpr h0
      positivity
  have hle_sum :
      (modalExcitationDb ρ 0 - μ) ^ 2 + (modalExcitationDb ρ 2 - μ) ^ 2 ≤
        ∑ i : Fin 3, (modalExcitationDb ρ i - μ) ^ 2 := by
    simp only [Fin.sum_univ_three]
    linarith [sq_nonneg (modalExcitationDb ρ 1 - μ)]
  exact lt_of_lt_of_le hpos_either hle_sum

end Papers.arxiv_2610_38768
