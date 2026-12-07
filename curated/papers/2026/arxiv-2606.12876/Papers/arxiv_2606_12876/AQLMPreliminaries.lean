module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12876.MatrixPreliminaries

/-!
# AQLM Additive Codebooks, Drop-by-Drop Loss, and Storage Bitwidth Preliminaries

Additive codebook partial reconstructions, Matryoshka Drop-by-Drop training objectives and weight
schedules, model storage footprint, and Appendix C average bits per parameter (`eq:avg_bits`,
Llama-2-70B `mlp.gate_proj` benchmark) from *Multi-Bitwidth Quantization for LLMs Using Additive
Codebooks* (`arXiv:2606.12876v2`) under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace Papers.arxiv_2606_12876

/-! ### 4. AQLM Additive Codebooks, Partial Reconstructions, and Drop-by-Drop Matryoshka Loss -/

section AdditiveCodebooksAndDropByDrop

/-- One-hot codeword selection vector $b \in \{0, 1\}^{2^B} \subset \mathbb{R}^{2^B}$ picking
codeword index `idx : Fin (2 ^ B)` from a $B$-bit codebook. -/
@[expose]
def oneHotCode (B : ℕ) (idx : Fin (2 ^ B)) : Fin (2 ^ B) → ℝ := Pi.single idx 1
/-- Definitional unfolding of `oneHotCode`. -/
lemma oneHotCode_def (B : ℕ) (idx : Fin (2 ^ B)) : oneHotCode B idx = Pi.single idx 1 := rfl
/-- Coordinate evaluation of `oneHotCode B idx` at `q : Fin (2 ^ B)`. -/
theorem oneHotCode_apply (B : ℕ) (idx q : Fin (2 ^ B)) :
    oneHotCode B idx q = if q = idx then 1 else 0 := by rw [oneHotCode_def, Pi.single_apply]
/-- Evaluating `oneHotCode B idx` at `idx` yields `1`. -/
@[simp, grind =]
theorem oneHotCode_apply_self (B : ℕ) (idx : Fin (2 ^ B)) : oneHotCode B idx idx = 1 := by
  simp [oneHotCode_apply]
/-- Evaluating `oneHotCode B idx` at `q ≠ idx` yields `0`. -/
theorem oneHotCode_apply_ne (B : ℕ) {idx q : Fin (2 ^ B)} (hq : q ≠ idx) :
    oneHotCode B idx q = 0 := by simp [oneHotCode_apply, hq]
/-- Every entry of `oneHotCode B idx` belongs to $\{0, 1\}$. -/
theorem oneHotCode_eq_zero_or_one (B : ℕ) (idx q : Fin (2 ^ B)) :
    oneHotCode B idx q = 0 ∨ oneHotCode B idx q = 1 := by
  rw [oneHotCode_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
/-- The entries of `oneHotCode B idx` sum to `1`. -/
@[simp, grind =]
theorem sum_oneHotCode (B : ℕ) (idx : Fin (2 ^ B)) :
    ∑ q : Fin (2 ^ B), oneHotCode B idx q = 1 := by simp [oneHotCode_def]
/-- Multiplying a codebook matrix `C : Matrix (Fin g) (Fin (2 ^ B)) ℝ` by `oneHotCode B idx` selects
the `idx`-th codeword column of `C`. -/
@[simp, grind =]
theorem mulVec_oneHotCode {g B : ℕ} (C : Matrix (Fin g) (Fin (2 ^ B)) ℝ) (idx : Fin (2 ^ B)) :
    C *ᵥ oneHotCode B idx = fun r ↦ C r idx := by ext r; simp [oneHotCode_def]

/-- Partial reconstruction $\sum_{m < k} C_m b_{i, j, m} \in \mathbb{R}^g$ of weight group `(i, j)`
using the first `k` additive codebooks out of `M`. -/
@[expose]
def partialReconstructGroup {d_out numGroups g M B : ℕ} (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) (i : Fin d_out)
    (j : Fin numGroups) : Fin g → ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.val < k), (C m) *ᵥ (b i j m)
/-- Definitional unfolding of `partialReconstructGroup`. -/
lemma partialReconstructGroup_def {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) (i : Fin d_out)
    (j : Fin numGroups) : partialReconstructGroup C b k i j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.val < k), (C m) *ᵥ (b i j m) := rfl
/-- With `k = 0` active codebooks, the group partial reconstruction is zero. -/
@[simp, grind =]
theorem partialReconstructGroup_zero {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (i : Fin d_out)
    (j : Fin numGroups) : partialReconstructGroup C b 0 i j = 0 := by simp [partialReconstructGroup]

private lemma filter_val_lt_succ {M : ℕ} (k : Fin M) :
    Finset.univ.filter (fun m : Fin M ↦ m.val < k.val + 1) =
      insert k (Finset.univ.filter (fun m : Fin M ↦ m.val < k.val)) := by
  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff, or_comm]
private lemma not_mem_filter_val_lt {M : ℕ} (k : Fin M) :
    k ∉ Finset.univ.filter (fun m : Fin M ↦ m.val < k.val) := by simp

/-- Adding the `(k + 1)`-st codebook adds `(C k) *ᵥ (b i j k)` to the `k`-codebook group partial
reconstruction. -/
theorem partialReconstructGroup_succ {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : Fin M) (i : Fin d_out)
    (j : Fin numGroups) : partialReconstructGroup C b (k.val + 1) i j =
      partialReconstructGroup C b k.val i j + (C k) *ᵥ (b i j k) := by
  rw [partialReconstructGroup_def, filter_val_lt_succ,
    Finset.sum_insert (not_mem_filter_val_lt k), add_comm, ← partialReconstructGroup_def]
/-- When all `M` codebooks are active (`k = M`), `partialReconstructGroup` sums over all
`m : Fin M`. -/
theorem partialReconstructGroup_full {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (i : Fin d_out)
    (j : Fin numGroups) : partialReconstructGroup C b M i j = ∑ m : Fin M, (C m) *ᵥ (b i j m) := by
  rw [partialReconstructGroup_def]; congr 1; ext m; simp

/-- Full quantized weight matrix partial reconstruction $\widehat{W}^{(k)} \in
\mathbb{R}^{d_{\mathrm{out}} \times (\mathrm{numGroups} \cdot g)}$ formed by concatenating the
reconstructed groups along the input dimension `Fin numGroups × Fin g`. -/
@[expose]
def partialReconstructMatrix {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) :
    Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ :=
  Matrix.of fun i (j, r) ↦ partialReconstructGroup C b k i j r
/-- Definitional unfolding of `partialReconstructMatrix`. -/
lemma partialReconstructMatrix_def {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) :
    partialReconstructMatrix C b k =
      Matrix.of fun i (j, r) ↦ partialReconstructGroup C b k i j r := rfl
/-- Entrywise evaluation of `partialReconstructMatrix C b k` at row `i` and grouped column
`(j, r)`. -/
@[simp, grind =]
theorem partialReconstructMatrix_apply {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ))
    (k : ℕ) (i : Fin d_out) (jr : Fin numGroups × Fin g) :
    partialReconstructMatrix C b k i jr = partialReconstructGroup C b k i jr.1 jr.2 := rfl

/-- Weight matrix contribution of a single additive codebook `m : Fin M` across all output rows and
input groups. -/
@[expose]
def singleCodebookMatrix {d_out numGroups g M B : ℕ} (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (m : Fin M) :
    Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ :=
  Matrix.of fun i (j, r) ↦ ((C m) *ᵥ (b i j m)) r
/-- Definitional unfolding of `singleCodebookMatrix`. -/
lemma singleCodebookMatrix_def {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (m : Fin M) :
    singleCodebookMatrix C b m = Matrix.of fun i (j, r) ↦ ((C m) *ᵥ (b i j m)) r := rfl
/-- Entrywise evaluation of `singleCodebookMatrix C b m` at row `i` and grouped column `(j, r)`. -/
@[simp, grind =]
theorem singleCodebookMatrix_apply {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ))
    (m : Fin M) (i : Fin d_out) (jr : Fin numGroups × Fin g) :
    singleCodebookMatrix C b m i jr = ((C m) *ᵥ (b i jr.1 m)) jr.2 := rfl

/-- With `0` active codebooks, the full partial reconstruction matrix vanishes. -/
@[simp, grind =]
theorem partialReconstructMatrix_zero {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) :
    partialReconstructMatrix C b 0 = 0 := by ext i ⟨j, r⟩; simp [partialReconstructMatrix]
/-- The stage-`k` partial reconstruction matrix decomposes as the sum of the first `k` single
codebook matrices. -/
theorem partialReconstructMatrix_eq_sum {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) :
    partialReconstructMatrix C b k =
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.val < k), singleCodebookMatrix C b m := by
  ext i ⟨j, r⟩; simp [partialReconstructMatrix, partialReconstructGroup, Matrix.sum_apply]
/-- Nested Matryoshka refinement recursion: activating the `(k + 1)`-st codebook adds
`singleCodebookMatrix C b k` to the `k`-codebook reconstruction $\widehat{W}^{(k)}$. -/
theorem partialReconstructMatrix_succ {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : Fin M) :
    partialReconstructMatrix C b (k.val + 1) =
      partialReconstructMatrix C b k.val + singleCodebookMatrix C b k := by
  ext i ⟨j, r⟩; simp [partialReconstructMatrix, partialReconstructGroup_succ]
/-- Activating all `M` codebooks yields the full AQLM additive reconstruction
$\widehat{W}^{(M)} = \sum_{m=1}^M \widehat{W}_m$. -/
theorem partialReconstructMatrix_full {d_out numGroups g M B : ℕ}
    (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) :
    partialReconstructMatrix C b M = ∑ m : Fin M, singleCodebookMatrix C b m := by
  ext i ⟨j, r⟩; simp [partialReconstructMatrix, partialReconstructGroup_full, Matrix.sum_apply]

/-- Stage-`k` task-weighted distortion
$D^{(k)} = (d_{\mathrm{out}} n)^{-1} \|(W - \widehat{W}^{(k)}) X\|_F^2$ at active codebook count
`k : ℕ`. -/
@[expose]
def stageDistortion {d_out numGroups g M B n : ℕ} (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) : ℝ :=
  taskWMSE W (partialReconstructMatrix C b k) X
/-- Definitional unfolding of `stageDistortion`. -/
lemma stageDistortion_def {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) :
    stageDistortion W X C b k = taskWMSE W (partialReconstructMatrix C b k) X := rfl
/-- Stage-`k` distortion $D^{(k)}$ is always nonnegative. -/
theorem stageDistortion_nonneg {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) :
    0 ≤ stageDistortion W X C b k := taskWMSE_nonneg _ _ _
/-- Trace characterization of stage-`k` distortion:
$D^{(k)} = d_{\mathrm{out}}^{-1} \mathrm{tr}\big((W - \widehat{W}^{(k)}) (n^{-1} X X^\top)
(W - \widehat{W}^{(k)})^\top\big)$. -/
theorem stageDistortion_eq_trace {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (k : ℕ) :
    stageDistortion W X C b k = (d_out : ℝ)⁻¹ *
      ((W - partialReconstructMatrix C b k) * ((n : ℝ)⁻¹ • (X * Xᵀ)) *
        (W - partialReconstructMatrix C b k)ᵀ).trace := by
  simpa [stageDistortion] using taskWMSE_eq_trace W (partialReconstructMatrix C b k) X

/-- Drop-by-Drop Matryoshka training objective
$\mathcal{L}_{\mathrm{DbyD}} = \sum_{k=1}^M \lambda_k D^{(k)}$, where $0$-indexed `k : Fin M`
corresponds to the prefix of the first `k.val + 1` codebooks. -/
@[expose]
def dropByDropLoss {d_out numGroups g M B n : ℕ} (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (lam : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, lam k * stageDistortion W X C b (k.val + 1)
/-- Definitional unfolding of `dropByDropLoss`. -/
lemma dropByDropLoss_def {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (lam : Fin M → ℝ) :
    dropByDropLoss W X C b lam = ∑ k : Fin M, lam k * stageDistortion W X C b (k.val + 1) := rfl
/-- Trace-sum expansion of `dropByDropLoss` matching the inner loop of the Drop-by-Drop training
algorithm. -/
theorem dropByDropLoss_eq_sum_trace {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) (lam : Fin M → ℝ) :
    dropByDropLoss W X C b lam = ∑ k : Fin M, lam k * ((d_out : ℝ)⁻¹ *
      ((W - partialReconstructMatrix C b (k.val + 1)) * ((n : ℝ)⁻¹ • (X * Xᵀ)) *
        (W - partialReconstructMatrix C b (k.val + 1))ᵀ).trace) := by
  simp_rw [dropByDropLoss_def, stageDistortion_eq_trace]
/-- For nonnegative stage weights $\lambda_k \ge 0$, the Drop-by-Drop loss is nonnegative. -/
theorem dropByDropLoss_nonneg {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ)) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) : 0 ≤ dropByDropLoss W X C b lam :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (stageDistortion_nonneg W X C b (k.val + 1))

/-- Every actively supervised stage (`0 < lam k`) has its stage distortion bounded by
$(\lambda_k)^{-1} \mathcal{L}_{\mathrm{DbyD}}$. -/
theorem stageDistortion_le_div_dropByDropLoss {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ))
    {lam : Fin M → ℝ} (hlam : ∀ j, 0 ≤ lam j) {k : Fin M} (hk : 0 < lam k) :
    stageDistortion W X C b (k.val + 1) ≤ (lam k)⁻¹ * dropByDropLoss W X C b lam := by
  have hle : lam k * stageDistortion W X C b (k.val + 1) ≤ dropByDropLoss W X C b lam :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hlam j) (stageDistortion_nonneg W X C b (j.val + 1)))
      (Finset.mem_univ k)
  exact (le_inv_mul_iff₀ hk).mpr hle

/-- Under nonnegative stage weights $\lambda_k \ge 0$, the Drop-by-Drop loss vanishes if and only
if every stage with nonzero weight achieves zero stage distortion. -/
theorem dropByDropLoss_eq_zero_iff {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin M → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin M → (Fin (2 ^ B) → ℝ))
    {lam : Fin M → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    dropByDropLoss W X C b lam = 0 ↔
      ∀ k : Fin M, lam k ≠ 0 → stageDistortion W X C b (k.val + 1) = 0 := by
  rw [dropByDropLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (hlam k) (stageDistortion_nonneg W X C b (k.val + 1))]
  simp only [Finset.mem_univ, mul_eq_zero, forall_true_left]
  exact ⟨fun h k hk ↦ (h k).resolve_left hk, fun h k ↦ Or.imp_right (h k) (em (lam k = 0))⟩

/-- Uniform 5-stage Matryoshka weight schedule (`Uni`):
$\lambda_1 = \lambda_2 = \lambda_3 = \lambda_4 = \lambda_5 = 1/5 = 0.2$. -/
@[expose]
def uniWeights : Fin 5 → ℝ := fun _ ↦ (1 : ℝ) / 5
/-- Stage-3-only 5-stage Matryoshka weight schedule (`3W`):
$\lambda_3 = 1$ (at 0-based index `2 : Fin 5`) and $\lambda_k = 0$ for $k \ne 3$. -/
@[expose]
def weights3W : Fin 5 → ℝ := fun k ↦ if k.val = 2 then 1 else 0
/-- Stages 3, 4, and 5 uniform Matryoshka weight schedule (`345W`):
$\lambda_3 = \lambda_4 = \lambda_5 = 1/3$ (at 0-based indices `2, 3, 4 : Fin 5`) and
$\lambda_1 = \lambda_2 = 0$. -/
@[expose]
def weights345W : Fin 5 → ℝ := fun k ↦ if k.val ∈ ({2, 3, 4} : Finset ℕ) then (1 : ℝ) / 3 else 0
/-- Stages 3 and 5 Matryoshka weight schedule (`35W`):
$\lambda_3 = \lambda_5 = 1/2 = 0.5$ (at 0-based indices `2, 4 : Fin 5`) and
$\lambda_1 = \lambda_2 = \lambda_4 = 0$. -/
@[expose]
def weights35W : Fin 5 → ℝ := fun k ↦ if k.val = 2 ∨ k.val = 4 then (1 : ℝ) / 2 else 0
/-- Standard AQLM top-stage-only weight schedule supervising exclusively the full reconstruction
at the final index `Fin.last M`. -/
@[expose]
def aqlmTopWeights (M : ℕ) : Fin (M + 1) → ℝ := fun k ↦ if k = Fin.last M then 1 else 0

/-- All weights in `uniWeights` are nonnegative. -/
theorem uniWeights_nonneg (k : Fin 5) : 0 ≤ uniWeights k := by simp [uniWeights]
/-- All weights in `weights3W` are nonnegative. -/
theorem weights3W_nonneg (k : Fin 5) : 0 ≤ weights3W k := by
  simp only [weights3W]; split_ifs <;> norm_num
/-- All weights in `weights345W` are nonnegative. -/
theorem weights345W_nonneg (k : Fin 5) : 0 ≤ weights345W k := by
  simp only [weights345W]; split_ifs <;> norm_num
/-- All weights in `weights35W` are nonnegative. -/
theorem weights35W_nonneg (k : Fin 5) : 0 ≤ weights35W k := by
  simp only [weights35W]; split_ifs <;> norm_num
/-- All weights in `aqlmTopWeights M` are nonnegative. -/
theorem aqlmTopWeights_nonneg (M : ℕ) (k : Fin (M + 1)) : 0 ≤ aqlmTopWeights M k := by
  simp only [aqlmTopWeights]; split_ifs <;> norm_num

/-- The uniform weights `uniWeights` sum to `1`. -/
@[simp, grind =]
theorem sum_uniWeights : ∑ k : Fin 5, uniWeights k = 1 := by simp [uniWeights]
/-- The stage-3 weights `weights3W` sum to `1`. -/
@[simp, grind =]
theorem sum_weights3W : ∑ k : Fin 5, weights3W k = 1 := by
  rw [Fin.sum_univ_five]; norm_num [weights3W]
/-- The 3-4-5 stage weights `weights345W` sum to `1`. -/
@[simp, grind =]
theorem sum_weights345W : ∑ k : Fin 5, weights345W k = 1 := by
  rw [Fin.sum_univ_five]; norm_num [weights345W]
/-- The 3-5 stage weights `weights35W` sum to `1`. -/
@[simp, grind =]
theorem sum_weights35W : ∑ k : Fin 5, weights35W k = 1 := by
  rw [Fin.sum_univ_five]; norm_num [weights35W]
/-- The top-stage-only weights `aqlmTopWeights M` sum to `1`. -/
@[simp, grind =]
theorem sum_aqlmTopWeights (M : ℕ) : ∑ k : Fin (M + 1), aqlmTopWeights M k = 1 := by
  simp [aqlmTopWeights]

/-- Under `weights3W`, `dropByDropLoss` equals the 3-codebook stage distortion $D^{(3)}$. -/
theorem dropByDropLoss_weights3W {d_out numGroups g B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin 5 → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin 5 → (Fin (2 ^ B) → ℝ)) :
    dropByDropLoss W X C b weights3W = stageDistortion W X C b 3 := by
  rw [dropByDropLoss_def, Fin.sum_univ_five]; simp [weights3W]
/-- Under `weights35W`, `dropByDropLoss` is the average $\frac{1}{2} D^{(3)} + \frac{1}{2} D^{(5)}$
of the 3-codebook and 5-codebook stage distortions. -/
theorem dropByDropLoss_weights35W {d_out numGroups g B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin 5 → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin 5 → (Fin (2 ^ B) → ℝ)) :
    dropByDropLoss W X C b weights35W =
      (1 / 2 : ℝ) * stageDistortion W X C b 3 + (1 / 2 : ℝ) * stageDistortion W X C b 5 := by
  rw [dropByDropLoss_def, Fin.sum_univ_five]; simp [weights35W]
/-- Under `weights345W`, `dropByDropLoss` is the average
$\frac{1}{3} D^{(3)} + \frac{1}{3} D^{(4)} + \frac{1}{3} D^{(5)}$ of the 3-, 4-, and 5-codebook
stage distortions. -/
theorem dropByDropLoss_weights345W {d_out numGroups g B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ) (C : Fin 5 → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin 5 → (Fin (2 ^ B) → ℝ)) :
    dropByDropLoss W X C b weights345W = (1 / 3 : ℝ) * stageDistortion W X C b 3 +
      (1 / 3 : ℝ) * stageDistortion W X C b 4 + (1 / 3 : ℝ) * stageDistortion W X C b 5 := by
  rw [dropByDropLoss_def, Fin.sum_univ_five]; simp [weights345W]
/-- Under `aqlmTopWeights M`, `dropByDropLoss` reduces to the full $(M + 1)$-codebook distortion
$D^{(M+1)}$. -/
theorem dropByDropLoss_aqlmTopWeights {d_out numGroups g M B n : ℕ}
    (W : Matrix (Fin d_out) (Fin numGroups × Fin g) ℝ)
    (X : Matrix (Fin numGroups × Fin g) (Fin n) ℝ)
    (C : Fin (M + 1) → Matrix (Fin g) (Fin (2 ^ B)) ℝ)
    (b : Fin d_out → Fin numGroups → Fin (M + 1) → (Fin (2 ^ B) → ℝ)) :
    dropByDropLoss W X C b (aqlmTopWeights M) = stageDistortion W X C b (M + 1) := by
  rw [dropByDropLoss_def, Finset.sum_eq_single (Fin.last M)]
  · simp [aqlmTopWeights]
  · intro k _ hk; simp [aqlmTopWeights, hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end AdditiveCodebooksAndDropByDrop

end Papers.arxiv_2606_12876
