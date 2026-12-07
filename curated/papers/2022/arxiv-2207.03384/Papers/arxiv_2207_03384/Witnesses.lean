module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Moran Baruch, Pradip Bose,
   Alper Buyuktosunoglu, Nir Drucker, Subhankar Pal, Tomer Pelleg, Kanthi Sarpatwar, Hayim
   Shaul, Omri Soceanu, Roman Vaculin, "Efficient Pruning for Machine Learning Under Homomorphic
   Encryption", arXiv:2207.03384 (v1), https://arxiv.org/abs/2207.03384, DOI:
   https://doi.org/10.1007/978-3-031-51482-1_11. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2207_03384.Defs
public import Papers.arxiv_2207_03384.HomomorphicTiles
public import Papers.arxiv_2207_03384.Permutation
public import Papers.arxiv_2207_03384.PruningAndExpansion
public import Papers.arxiv_2207_03384.RandomPruning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses and Paper Benchmarks

Provides unconditional, non-degenerate intended-domain witnesses certifying joint satisfiability
of every structure and headline theorem across `Papers.arxiv_2207_03384`, together with concrete
benchmarks from *Efficient Pruning for Machine Learning Under Homomorphic Encryption*
(`arXiv:2207.03384v1`, Aharoni et al., 2022):

## Main results

- `fig3_network_benchmark`: concrete 4-layer square-activation network with layer widths
  `6, 4, 8, 4` (`88` weights, `22` tiles of size `2 × 2`, `54/88` zero weights, `2/22` zero tiles
  before permutation, `12/22` zero tiles after a coordinated multi-layer neuron permutation, and
  exact functional equivalence for all `x : Fin 6 → ℝ`, matching `main.tex:397`).
- `autoencoder_witness`: concrete `4 → 2 → 4` square-activation autoencoder witnessing exact MSE
  preservation under nontrivial permutation, strict zero-tile gain, and sparse tile multiplication
  soundness (`main.tex:528, 579, 601, 624-628`).
- `simdHE_exact_and_approx_witness`: concrete 4-slot exact SIMD HE (with nontrivial secret shift,
  homomorphic square activation, and rotate-and-sum) and CKKS-style approximate SIMD HE with
  nonzero noise (`main.tex:295-309, 719`).
- `p4e_vs_p3e_strict_witness`: concrete `4 × 4` mask showing strict zero-tile improvement from
  P3E to P4E (`threshold = 1`) and exact zero-tile preservation under `Expand` (`main.tex:659-677`).
- `p2t_tileAligned_and_metrics_witness`: non-degenerate `4 × 4` tile-aligned mask instantiating
  `expandMask_eq_self_of_isTileAligned` and concrete `2 × 2` tile witnessing strict P2T metric
  separation `tileMinAbs < tileAvgAbs < tileMaxAbs` (`main.tex:433, 464-470`).
- `randomPruning_bernoulli_witness`: concrete i.i.d. Bernoulli witness at `p = 9/10` showing exact
  expected zero-tile fractions `(9/10)^16` (`4 × 4`) vs. `(9/10)^64` (`8 × 8`) and strict decay
  (`main.tex:649-652`).
-/

public section

namespace Papers.arxiv_2207_03384

open scoped Matrix

/-! ### Integer-to-Real Matrix Lifting Helpers -/

/-- Lifting an integer matrix to `ℝ` via `Int.cast` preserves the zero-tile predicate. -/
private lemma isZeroTile_map_intCast_iff {M N t₁ t₂ : ℕ} (W : Matrix (Fin M) (Fin N) ℤ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroTile (W.map ((↑) : ℤ → ℝ)) t₁ t₂ bi bj ↔ IsZeroTile W t₁ t₂ bi bj := by
  rw [isZeroTile_iff_forall, isZeroTile_iff_forall]
  constructor
  · intro h r c hr hc
    have hrc := h r c hr hc
    simp only [Matrix.map_apply, Int.cast_eq_zero] at hrc
    exact hrc
  · intro h r c hr hc
    simp only [Matrix.map_apply, h r c hr hc, Int.cast_zero]

/-- Lifting an integer matrix to `ℝ` via `Int.cast` preserves `zeroTileCount`. -/
private lemma zeroTileCount_map_intCast {M N t₁ t₂ : ℕ} (W : Matrix (Fin M) (Fin N) ℤ) :
    zeroTileCount (W.map ((↑) : ℤ → ℝ)) t₁ t₂ = zeroTileCount W t₁ t₂ := by
  rw [zeroTileCount_eq_card_filter, zeroTileCount_eq_card_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isZeroTile_map_intCast_iff W b.1 b.2

/-- Lifting an integer matrix to `ℝ` commutes with `permuteMatrix`. -/
private lemma permuteMatrix_map_intCast {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) ℤ) :
    permuteMatrix σ τ (W.map ((↑) : ℤ → ℝ)) = (permuteMatrix σ τ W).map ((↑) : ℤ → ℝ) := by
  ext i j
  simp only [permuteMatrix_apply, Matrix.map_apply]

/-- Lifting an integer matrix to `ℝ` preserves `matrixNnz`. -/
private lemma matrixNnz_map_intCast {M N : ℕ} (W : Matrix (Fin M) (Fin N) ℤ) :
    matrixNnz (W.map ((↑) : ℤ → ℝ)) = matrixNnz W := by
  rw [matrixNnz_eq_card_filter, matrixNnz_eq_card_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.map_apply, ne_eq,
    Int.cast_eq_zero]

/-! ### Figure 3 Benchmark: 4-Layer Network (`6, 4, 8, 4` Neurons, `2 × 2` Tiles, `main.tex:397`)
-/

/-- Layer widths `[6, 4, 8, 4]` for the 4-layer network in Figure 3 (`main.tex:397`). -/
abbrev fig3Dims : Fin 4 → ℕ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 4

/-- Integer weight matrix of layer 0 (`4 × 6`, `10` nonzeros, `1` zero `2 × 2` tile). -/
private def fig3W0Int : Matrix (Fin 4) (Fin 6) ℤ :=
  Matrix.of fun r c =>
    if (r.val = 0 ∨ r.val = 2) ∧ ¬ (r.val = 2 ∧ (c.val = 4 ∨ c.val = 5)) then 1 else 0

/-- Integer weight matrix of layer 1 (`8 × 4`, `12` nonzeros, `0` zero `2 × 2` tiles). -/
private def fig3W1Int : Matrix (Fin 8) (Fin 4) ℤ :=
  Matrix.of fun r c =>
    if (r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6) ∧
       (c.val = 0 ∨ c.val = 2) then 1 else 0

/-- Integer weight matrix of layer 2 (`4 × 8`, `12` nonzeros, `1` zero `2 × 2` tile). -/
private def fig3W2Int : Matrix (Fin 4) (Fin 8) ℤ :=
  Matrix.of fun r c =>
    if (r.val = 0 ∨ r.val = 2) ∧
       ¬ (r.val = 2 ∧ (c.val = 5 ∨ c.val = 6 ∨ c.val = 7)) ∧
       ¬ (r.val = 0 ∧ c.val = 5) then 1 else 0

/-- Concrete 4-layer real `FCNetwork` with widths `[6, 4, 8, 4]` and `squareAct` matching the
dimensions and sparsity regime of Figure 3 (`main.tex:397, 579`). -/
noncomputable def fig3Net : FCNetwork ℝ 3 fig3Dims where
  weights
    | ⟨0, _⟩ => fig3W0Int.map ((↑) : ℤ → ℝ)
    | ⟨1, _⟩ => fig3W1Int.map ((↑) : ℤ → ℝ)
    | ⟨2, _⟩ => fig3W2Int.map ((↑) : ℤ → ℝ)
  biases
    | ⟨0, _⟩ => fun i => ((i.val : ℕ) : ℝ) + 1
    | ⟨1, _⟩ => fun i => ((i.val : ℕ) : ℝ) + 1
    | ⟨2, _⟩ => fun i => ((i.val : ℕ) : ℝ) + 1
  activations _ := squareAct

/-- Coordinated multi-layer neuron permutation for `fig3Net` packing active rows/columns into
contiguous `2 × 2` tiles. -/
def fig3Perm : ∀ k : Fin 4, Equiv.Perm (Fin (fig3Dims k))
  | ⟨0, _⟩ => (1 : Equiv.Perm (Fin 6))
  | ⟨1, _⟩ => Equiv.swap (1 : Fin 4) 2
  | ⟨2, _⟩ => Equiv.swap (1 : Fin 8) 4 * Equiv.swap (3 : Fin 8) 6
  | ⟨3, _⟩ => Equiv.swap (1 : Fin 4) 2

/-- **Figure 3 4-Layer Network Benchmark (`main.tex:397`)**:
Certifies simultaneously on `fig3Net` (`[6, 4, 8, 4]`, `2 × 2` tiles, `squareAct`):
1. `88` total weights and `22` total `2 × 2` tiles;
2. `54` pruned zero weights (`34` surviving non-zero weights, i.e., `54/88` pruning);
3. `2` zero tiles out of `22` before permutation;
4. `12` zero tiles out of `22` (strictly exceeding `7/22`) after applying `fig3Perm`;
5. Exact functional equivalence `P_out *ᵥ evalNet (permuteNet fig3Net fig3Perm) (P_in *ᵥ x) =
   evalNet fig3Net x` for every real input vector `x : Fin 6 → ℝ`. -/
theorem fig3_network_benchmark :
    networkTotalWeights fig3Dims = 88 ∧
    networkTotalTiles fig3Dims 2 2 = 22 ∧
    (∑ k : Fin 3, matrixNnz (fig3Net.weights k)) = 34 ∧
    networkZeroTileCount fig3Net 2 2 = 2 ∧
    networkZeroTileCount (permuteNet fig3Net fig3Perm) 2 2 = 12 ∧
    ∀ x : Fin (fig3Dims 0) → ℝ,
      ((fig3Perm (Fin.last 3)).permMatrix ℝ)ᵀ *ᵥ
          evalNet (permuteNet fig3Net fig3Perm) ((fig3Perm 0).permMatrix ℝ *ᵥ x) =
        evalNet fig3Net x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x => evalNet_permuteNet fig3Net fig3Perm x⟩
  · rw [networkTotalWeights_eq]
    decide
  · rw [networkTotalTiles_eq]
    simp_rw [totalTiles_eq]
    decide
  · rw [Fin.sum_univ_three]
    change matrixNnz (fig3W0Int.map ((↑) : ℤ → ℝ)) + matrixNnz (fig3W1Int.map ((↑) : ℤ → ℝ)) +
      matrixNnz (fig3W2Int.map ((↑) : ℤ → ℝ)) = 34
    rw [matrixNnz_map_intCast, matrixNnz_map_intCast, matrixNnz_map_intCast,
      matrixNnz_eq_card_filter, matrixNnz_eq_card_filter, matrixNnz_eq_card_filter]
    decide
  · rw [networkZeroTileCount_eq, Fin.sum_univ_three]
    change zeroTileCount (fig3W0Int.map ((↑) : ℤ → ℝ)) 2 2 +
      zeroTileCount (fig3W1Int.map ((↑) : ℤ → ℝ)) 2 2 +
      zeroTileCount (fig3W2Int.map ((↑) : ℤ → ℝ)) 2 2 = 2
    rw [zeroTileCount_map_intCast, zeroTileCount_map_intCast, zeroTileCount_map_intCast]
    simp_rw [zeroTileCount_eq_card_filter, isZeroTile_iff_forall]
    decide
  · rw [networkZeroTileCount_eq, Fin.sum_univ_three]
    simp only [permuteNet_weights]
    change zeroTileCount (permuteMatrix (fig3Perm 1) (fig3Perm 0) (fig3W0Int.map ((↑) : ℤ → ℝ)))
        2 2 +
      zeroTileCount (permuteMatrix (fig3Perm 2) (fig3Perm 1) (fig3W1Int.map ((↑) : ℤ → ℝ)))
        2 2 +
      zeroTileCount (permuteMatrix (fig3Perm 3) (fig3Perm 2) (fig3W2Int.map ((↑) : ℤ → ℝ)))
        2 2 = 12
    rw [permuteMatrix_map_intCast, permuteMatrix_map_intCast, permuteMatrix_map_intCast,
      zeroTileCount_map_intCast, zeroTileCount_map_intCast, zeroTileCount_map_intCast]
    simp_rw [zeroTileCount_eq_card_filter, isZeroTile_iff_forall, permuteMatrix_apply]
    decide

/-! ### Autoencoder MSE Preservation and Sparse Tile Multiplication Witness -/

/-- Layer widths `[4, 2, 4]` for a concrete 2-layer autoencoder (`main.tex:578-601`). -/
abbrev autoencDims : Fin 3 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4

/-- Integer encoder matrix (`2 × 4`) with nonzero entries on columns `{0, 2}`. -/
private def autoencEncInt : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of fun r c => if c.val = 0 ∨ c.val = 2 then (r.val : ℤ) + 1 else 0

/-- Integer decoder matrix (`4 × 2`) with nonzero entries on rows `{0, 2}`. -/
private def autoencDecInt : Matrix (Fin 4) (Fin 2) ℤ :=
  Matrix.of fun r c => if r.val = 0 ∨ r.val = 2 then (c.val : ℤ) + 1 else 0

/-- Concrete non-degenerate `4 → 2 → 4` square-activation autoencoder over `ℝ`. -/
noncomputable def autoencNet : FCNetwork ℝ 2 autoencDims where
  weights
    | ⟨0, _⟩ => autoencEncInt.map ((↑) : ℤ → ℝ)
    | ⟨1, _⟩ => autoencDecInt.map ((↑) : ℤ → ℝ)
  biases
    | ⟨0, _⟩ => fun i => ((i.val : ℕ) : ℝ)
    | ⟨1, _⟩ => fun i => ((i.val : ℕ) : ℝ) / 2
  activations _ := squareAct

/-- Non-identity autoencoder permutation swapping neurons `1 ↔ 2` in both input and output layers.
-/
def autoencPerm : ∀ k : Fin 3, Equiv.Perm (Fin (autoencDims k))
  | ⟨0, _⟩ => Equiv.swap (1 : Fin 4) 2
  | ⟨1, _⟩ => Equiv.swap (0 : Fin 2) 1
  | ⟨2, _⟩ => Equiv.swap (1 : Fin 4) 2

/-- **Non-Degenerate Autoencoder Witness (`main.tex:528, 579, 601, 624-628`)**:
Jointly witnesses on `autoencNet` (`[4, 2, 4]`, `2 × 2` tiles):
1. Strict zero-tile increase from `0` to `2` out of `4` tiles after applying `autoencPerm`;
2. Exact preservation of MSE reconstruction loss for every real input vector `x : Fin 4 → ℝ`;
3. Exact soundness of HeLayers sparse tile matrix multiplication on the permuted encoder-decoder
   product. -/
theorem autoencoder_witness :
    networkZeroTileCount autoencNet 2 2 = 0 ∧
    networkZeroTileCount (permuteNet autoencNet autoencPerm) 2 2 = 2 ∧
    (∀ x : Fin 4 → ℝ,
      mseLoss (((autoencPerm (Fin.last 2)).permMatrix ℝ)ᵀ *ᵥ
          evalNet (permuteNet autoencNet autoencPerm) ((autoencPerm 0).permMatrix ℝ *ᵥ x)) x =
        mseLoss (evalNet autoencNet x) x) ∧
    (∀ bi bj,
      let Wdec : Matrix (Fin 4) (Fin 2) ℝ := (permuteNet autoencNet autoencPerm).weights 1
      let Wenc : Matrix (Fin 2) (Fin 4) ℝ := (permuteNet autoencNet autoencPerm).weights 0
      sparseToDense (sparseBlockedTileMul
        (sparsePack Wdec 2 2) (sparsePack Wenc 2 2) bi bj) =
      tileAt (Wdec * Wenc) 2 2 bi bj) := by
  refine ⟨?_, ?_, fun x => mseLoss_permuteNet autoencNet autoencPerm x x, fun bi bj =>
    sparseToDense_sparseBlockedTileMul (t₂ := 2) Nat.zero_lt_two _ _ bi bj⟩
  · rw [networkZeroTileCount_eq, Fin.sum_univ_two]
    change zeroTileCount (autoencEncInt.map ((↑) : ℤ → ℝ)) 2 2 +
      zeroTileCount (autoencDecInt.map ((↑) : ℤ → ℝ)) 2 2 = 0
    rw [zeroTileCount_map_intCast, zeroTileCount_map_intCast]
    simp_rw [zeroTileCount_eq_card_filter, isZeroTile_iff_forall]
    decide
  · rw [networkZeroTileCount_eq, Fin.sum_univ_two]
    simp only [permuteNet_weights]
    change zeroTileCount
        (permuteMatrix (autoencPerm 1) (autoencPerm 0) (autoencEncInt.map ((↑) : ℤ → ℝ))) 2 2 +
      zeroTileCount
        (permuteMatrix (autoencPerm 2) (autoencPerm 1) (autoencDecInt.map ((↑) : ℤ → ℝ))) 2 2 = 2
    rw [permuteMatrix_map_intCast, permuteMatrix_map_intCast,
      zeroTileCount_map_intCast, zeroTileCount_map_intCast]
    simp_rw [zeroTileCount_eq_card_filter, isZeroTile_iff_forall, permuteMatrix_apply]
    decide

/-! ### SIMD HE Exact and CKKS-Approximate Witnesses (`main.tex:295-309, 719`) -/

/-- **Non-Degenerate SIMD HE Witness (`main.tex:295-309, 579, 719`)**:
Certifies both exact SIMD HE (with nontrivial 4-slot secret cyclic shift, exact homomorphic square
activation on `![1, 2, 3, 4]`, and 2-step rotate-and-sum yielding `10` in every slot) and
CKKS-style approximate SIMD HE with tolerance `1 / 100` and nonzero error `1 / 200`. -/
theorem simdHE_exact_and_approx_witness :
    let S := cyclicShiftSimdHE ℝ (2 ^ 2) (Nat.two_pow_pos 2)
    let M : Fin (2 ^ 2) → ℝ := ![1, 2, 3, 4]
    let k := S.gen
    S.ExactCorrect (Nat.two_pow_pos 2) ∧
    (∀ i, S.dec k (S.mul k (S.enc k M) (S.enc k M)) i = (M i) ^ 2) ∧
    (∀ i, S.dec k (S.rotateAndSum k (S.enc k M) 2) i = 10) ∧
    let A := boundedNoiseSimdHE 4 (by omega) (1 / 100)
    A.ApproxCorrect (fun _ => 1 / 100) ∧
    |M 0 - A.dec A.gen (A.enc A.gen M) 0| = 1 / 200 := by
  have hS : (cyclicShiftSimdHE ℝ (2 ^ 2) (Nat.two_pow_pos 2)).ExactCorrect
      (Nat.two_pow_pos 2) :=
    cyclicShiftSimdHE_exactCorrect ℝ (2 ^ 2) (Nat.two_pow_pos 2)
  have hA : (boundedNoiseSimdHE 4 (by omega) (1 / 100)).ApproxCorrect (fun _ => 1 / 100) :=
    boundedNoiseSimdHE_approxCorrect 4 (by omega) (by norm_num)
  refine ⟨hS, ?_, ?_, hA, ?_⟩
  · intro i
    rw [hS.dec_squareAct, hS.dec_enc, squareAct_apply]
  · intro i
    rw [hS.dec_rotateAndSum_pow_two]
    change ∑ j : Fin 4, (![1, 2, 3, 4] : Fin 4 → ℝ) j = 10
    rw [Fin.sum_univ_four]
    norm_num
  · rw [boundedNoiseSimdHE_dec_enc]
    change |(1 : ℝ) - (1 + (1 / 100) / 2)| = 1 / 200
    norm_num

/-! ### P4E vs. P3E and Expansion Witness (`main.tex:659-677`) -/

/-- Concrete `4 × 4` Boolean pruning mask tiled by `2 × 2` blocks with tile non-zero counts
`4, 1, 2, 0`. -/
def samplePruneMask : Matrix (Fin 4) (Fin 4) Bool :=
  Matrix.of fun r c =>
    (r.val < 2 ∧ c.val < 2) ∨ (r.val = 0 ∧ c.val = 2) ∨
      (r.val = 2 ∧ c.val = 0) ∨ (r.val = 3 ∧ c.val = 1)

/-- **Non-Degenerate P4E vs. P3E & Expand Witness (`main.tex:477-483, 659-677`)**:
On `samplePruneMask` (`4 × 4` matrix, `2 × 2` tiles, threshold `N = 1`), P3 and P3E have `1` zero
tile while P4 and P4E strictly increase zero tiles to `2`, and `Expand` preserves zero tiles while
making every non-zero tile complete. -/
theorem p4e_vs_p3e_strict_witness :
    zeroMaskTileCount samplePruneMask 2 2 = 1 ∧
    zeroMaskTileCount (expandMask samplePruneMask 2 2 (by omega) (by omega)) 2 2 = 1 ∧
    zeroMaskTileCount (prunePackMask samplePruneMask 2 2 1 (by omega) (by omega)) 2 2 = 2 ∧
    zeroMaskTileCount
      (expandMask (prunePackMask samplePruneMask 2 2 1 (by omega) (by omega))
        2 2 (by omega) (by omega)) 2 2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zeroMaskTileCount_eq_card_filter]; decide
  · rw [zeroMaskTileCount_expandMask, zeroMaskTileCount_eq_card_filter]; decide
  · rw [zeroMaskTileCount_prunePackMask_eq]
    simp_rw [tileMaskNnz_eq_card_filter]
    decide
  · rw [zeroMaskTileCount_expandMask, zeroMaskTileCount_prunePackMask_eq]
    simp_rw [tileMaskNnz_eq_card_filter]
    decide

/-! ### P2T Tile-Aligned Mask & Tile Metric Witness (`main.tex:433, 464-470`) -/

/-- Concrete `4 × 4` non-constant tile-aligned mask (`2 × 2` tiles: top two tiles `true`, bottom
two tiles `false`). -/
def sampleTileAlignedMask : Matrix (Fin 4) (Fin 4) Bool :=
  Matrix.of fun r _ => r.val < 2

/-- Entrywise formula for `sampleTileAlignedMask`. -/
theorem sampleTileAlignedMask_apply (r c : Fin 4) :
    sampleTileAlignedMask r c = decide (r.val < 2) := by
  rfl

/-- Concrete `2 × 2` real tile with entries `0, 2, 4, 6` and distinct P2T metrics `0 < 3 < 6`. -/
noncomputable def sampleP2TTile : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c => ((2 * (r.val * 2 + c.val) : ℕ) : ℝ)

/-- Entrywise formula for `sampleP2TTile`. -/
theorem sampleP2TTile_apply (r c : Fin 2) :
    sampleP2TTile r c = ((2 * (r.val * 2 + c.val) : ℕ) : ℝ) := by
  rfl

/-- **Non-Degenerate P2T Tile-Aligned & Metrics Witness (`main.tex:433, 464-470`)**:
Certifies simultaneously:
1. `sampleTileAlignedMask` is non-constant (`true` at `(0, 0)` and `false` at `(2, 0)`), satisfies
   `IsTileAlignedMask sampleTileAlignedMask 2 2`, and instantiates
   `expandMask_eq_self_of_isTileAligned` to `expandMask sampleTileAlignedMask 2 2 ... =
   sampleTileAlignedMask`;
2. On `sampleP2TTile`, the P2T metrics satisfy `tileMinAbs = 0 < tileAvgAbs = 3 < tileMaxAbs = 6`.
-/
theorem p2t_tileAligned_and_metrics_witness :
    sampleTileAlignedMask 0 0 = true ∧
    sampleTileAlignedMask 2 0 = false ∧
    IsTileAlignedMask sampleTileAlignedMask 2 2 ∧
    expandMask sampleTileAlignedMask 2 2 (by omega) (by omega) = sampleTileAlignedMask ∧
    tileMinAbs (by omega) (by omega) sampleP2TTile = 0 ∧
    tileAvgAbs sampleP2TTile = 3 ∧
    tileMaxAbs (by omega) (by omega) sampleP2TTile = 6 ∧
    tileMinAbs (by omega) (by omega) sampleP2TTile < tileAvgAbs sampleP2TTile ∧
    tileAvgAbs sampleP2TTile < tileMaxAbs (by omega) (by omega) sampleP2TTile := by
  have haligned : IsTileAlignedMask sampleTileAlignedMask 2 2 := by
    rw [isTileAlignedMask_iff]
    intro bi bj r₁ r₂ c₁ c₂ hr₁ hc₁ hr₂ hc₂
    simp only [sampleTileAlignedMask_apply]
    fin_cases bi <;> fin_cases r₁ <;> fin_cases r₂ <;> decide +revert
  have hmin : tileMinAbs (by omega) (by omega) sampleP2TTile = 0 := by
    rw [tileMinAbs_eq]
    apply le_antisymm
    · refine le_trans (Finset.inf'_le (fun p : Fin 2 × Fin 2 => |sampleP2TTile p.1 p.2|)
        (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))) ?_
      simp only [sampleP2TTile_apply]
      norm_num
    · apply Finset.le_inf'
      intro p _
      exact abs_nonneg _
  have havg : tileAvgAbs sampleP2TTile = 3 := by
    rw [tileAvgAbs_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sampleP2TTile_apply]
    norm_num
  have hmax : tileMaxAbs (by omega) (by omega) sampleP2TTile = 6 := by
    rw [tileMaxAbs_eq]
    apply le_antisymm
    · apply Finset.sup'_le
      intro p _
      rcases p with ⟨r, c⟩
      fin_cases r <;> fin_cases c <;> simp only [sampleP2TTile_apply] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' (fun p : Fin 2 × Fin 2 => |sampleP2TTile p.1 p.2|)
        (Finset.mem_univ ((1 : Fin 2), (1 : Fin 2))))
      simp only [sampleP2TTile_apply]
      norm_num
  refine ⟨by simp only [sampleTileAlignedMask_apply]; decide,
    by simp only [sampleTileAlignedMask_apply]; decide, haligned,
    expandMask_eq_self_of_isTileAligned sampleTileAlignedMask (by omega) (by omega) haligned,
    hmin, havg, hmax, ?_, ?_⟩ <;> linarith

/-! ### Uniform Random Pruning Bernoulli Witness (`main.tex:649-652`) -/

/-- **Non-Degenerate Uniform Random Pruning Witness (`main.tex:649-652, 686`)**:
On the concrete product Bernoulli probability space with weight-pruning rate `p = 9 / 10` (90%
pruning, matching `main.tex:649-650`), the expected fraction of zero tiles equals `(9 / 10) ^ 16`
for `4 × 4` tiles and `(9 / 10) ^ 64` for `8 × 8` tiles, with strict decay as tile size grows. -/
theorem randomPruning_bernoulli_witness :
    let p : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
    (∫ ω, (zeroTileCount (bernoulliMatrix ω) 4 4 : ℝ)
        ∂(bernoulliMatrixMeasure (2 * 4) (2 * 4) p)) /
        (totalTiles (2 * 4) (2 * 4) 4 4 : ℝ) = (9 / 10 : ℝ) ^ 16 ∧
    (∫ ω, (zeroTileCount (bernoulliMatrix ω) 8 8 : ℝ)
        ∂(bernoulliMatrixMeasure (2 * 8) (2 * 8) p)) /
        (totalTiles (2 * 8) (2 * 8) 8 8 : ℝ) = (9 / 10 : ℝ) ^ 64 ∧
    (9 / 10 : ℝ) ^ 64 < (9 / 10 : ℝ) ^ 16 := by
  let p : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · exact bernoulliMatrix_expected_zeroTileFraction (B₁ := 2) (B₂ := 2) (t₁ := 4) (t₂ := 4)
      (by omega) (by omega) (by omega) (by omega) p
  · exact bernoulliMatrix_expected_zeroTileFraction (B₁ := 2) (B₂ := 2) (t₁ := 8) (t₂ := 8)
      (by omega) (by omega) (by omega) (by omega) p
  · exact zeroTileProb_strictAnti (by norm_num) (by norm_num) (m := 4) (n := 4) (m' := 8) (n' := 8)
      (by omega)

end Papers.arxiv_2207_03384
