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
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2207_03384.Defs
public import Papers.arxiv_2207_03384.Permutation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pruning, Packing-Aware Pruning (`Prune^pack`), Expansion (`Expand`), and Neuron-Pruning Bounds

Formalizes Section 4.1 (`main.tex:418-488`), Section 6.1 (`main.tex:659-677`), and Section 6.2
(`main.tex:691-693`) of *Efficient Pruning for Machine Learning Under Homomorphic Encryption*
(`arXiv:2207.03384v1`, Aharoni et al., 2022).

## Main definitions

- `expandMask`: the `Expand` operator re-enabling all entries inside non-zero tiles while keeping
  every zero tile disabled (`main.tex:477-479, 674-677`).
- `prunePackMask`: P4/P4E threshold packing-aware pruning zeroing tiles with at most `threshold`
  active entries (`main.tex:482-483, 616, 661`).
- `tileMinAbs`, `tileAvgAbs`, `tileMaxAbs`, `IsTileAlignedMask`: P2T tile reduction criteria and
  tile-aligned pruning masks (`main.tex:433, 464-471`).

## Main results

- `zeroMaskTileCount_expandMask`: `Expand` leaves the set and count of zero tiles strictly
  invariant (`main.tex:478-479`).
- `expandMask_dichotomy`: after `Expand`, every tile is either a zero tile or a complete tile
  (`main.tex:677`).
- `expandMask_greatest_same_zeroTiles`, `sInf_loss_expandMask_le`: `Expand` is a closure operator
  yielding the largest mask with identical zero tiles, so optimal retraining loss can only improve.
- `p4e_zeroMaskTileCount_ge_p3e`: P4E preserves P4's zero tiles and achieves at least as many zero
  tiles as P3E (`main.tex:348-350, 699-700`).
- `tileMinAbs_le_tileAvgAbs`, `tileAvgAbs_le_tileMaxAbs`, `expandMask_eq_self_of_isTileAligned`:
  P2T metric ordering and fixed-point property under expansion (`main.tex:433, 470`).
- `neuronPrune_permute_zeroTileCount_ge`, `neuronPrune_permute_boundary_only_partial`,
  `multiLayer_neuronPrune_permute_zeroTileCount_ge`: optimal clustering permutations for single-
  and multi-layer neuron pruning, proving that after permutation only right/bottom boundary tiles
  can remain partially zero (`main.tex:691-693`).
-/

public section

namespace Papers.arxiv_2207_03384

open scoped Matrix

/-! ### Expansion Operator (`Expand`, `main.tex:477-479, 674-677`) -/

/-- The HE-PEx `Expand` operator on a pruning mask: re-enables every entry inside every non-zero
tile while keeping every zero tile disabled (`main.tex:477-479, 674-677`). -/
def expandMask {M N : ℕ} (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) : Matrix (Fin M) (Fin N) Bool :=
  Matrix.of fun i j =>
    !decide (IsZeroMaskTile mask t₁ t₂
      ⟨i.val / t₁, div_lt_ceilDiv i.isLt ht₁⟩
      ⟨j.val / t₂, div_lt_ceilDiv j.isLt ht₂⟩)

/-- Entrywise formula for `expandMask` at tile-offset coordinates `(bi * t₁ + r, bj * t₂ + c)`. -/
theorem expandMask_apply_tile {M N t₁ t₂ : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) (r : Fin t₁) (c : Fin t₂)
    (hr : bi.val * t₁ + r.val < M) (hc : bj.val * t₂ + c.val < N) :
    expandMask mask t₁ t₂ ht₁ ht₂ ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ =
      !decide (IsZeroMaskTile mask t₁ t₂ bi bj) := by
  unfold expandMask
  simp only [Matrix.of_apply]
  have hbi : (⟨(bi.val * t₁ + r.val) / t₁, div_lt_ceilDiv hr ht₁⟩ : Fin (ceilDiv M t₁)) = bi := by
    apply Fin.ext
    dsimp only
    rw [mul_comm, Nat.mul_add_div ht₁, Nat.div_eq_of_lt r.isLt, add_zero]
  have hbj : (⟨(bj.val * t₂ + c.val) / t₂, div_lt_ceilDiv hc ht₂⟩ : Fin (ceilDiv N t₂)) = bj := by
    apply Fin.ext
    dsimp only
    rw [mul_comm, Nat.mul_add_div ht₂, Nat.div_eq_of_lt c.isLt, add_zero]
  rw [hbi, hbj]

/-- `Expand` preserves the zero-tile predicate identically on every tile (`main.tex:478-479`). -/
theorem isZeroMaskTile_expandMask_iff {M N t₁ t₂ : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroMaskTile (expandMask mask t₁ t₂ ht₁ ht₂) t₁ t₂ bi bj ↔
      IsZeroMaskTile mask t₁ t₂ bi bj := by
  constructor
  · intro hexp
    have hr0 : bi.val * t₁ + (⟨0, ht₁⟩ : Fin t₁).val < M := by
      simpa only [add_zero] using (lt_ceilDiv_iff ht₁).mp bi.isLt
    have hc0 : bj.val * t₂ + (⟨0, ht₂⟩ : Fin t₂).val < N := by
      simpa only [add_zero] using (lt_ceilDiv_iff ht₂).mp bj.isLt
    have h0 := hexp ⟨0, ht₁⟩ ⟨0, ht₂⟩ hr0 hc0
    rw [expandMask_apply_tile mask ht₁ ht₂ bi bj ⟨0, ht₁⟩ ⟨0, ht₂⟩ hr0 hc0,
      Bool.not_eq_false', decide_eq_true_eq] at h0
    exact h0
  · intro hzero r c hr hc
    rw [expandMask_apply_tile mask ht₁ ht₂ bi bj r c hr hc, decide_eq_true hzero]
    rfl

/-- `Expand` leaves the exact count of zero tiles unchanged (`main.tex:478-479, 675-676`). -/
theorem zeroMaskTileCount_expandMask {M N t₁ t₂ : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    zeroMaskTileCount (expandMask mask t₁ t₂ ht₁ ht₂) t₁ t₂ = zeroMaskTileCount mask t₁ t₂ := by
  rw [zeroMaskTileCount_eq_card_filter, zeroMaskTileCount_eq_card_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isZeroMaskTile_expandMask_iff mask ht₁ ht₂ b.1 b.2

/-- **Tile Dichotomy After Expansion (`main.tex:677`)**:
After applying `Expand`, every tile `(bi, bj)` is either a zero tile (all entries `false`) or a
complete tile (all in-bounds entries `true`). -/
theorem expandMask_dichotomy {M N t₁ t₂ : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroMaskTile (expandMask mask t₁ t₂ ht₁ ht₂) t₁ t₂ bi bj ∨
      ∀ (r : Fin t₁) (c : Fin t₂) (hr : bi.val * t₁ + r.val < M) (hc : bj.val * t₂ + c.val < N),
        expandMask mask t₁ t₂ ht₁ ht₂
          ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ = true := by
  by_cases hz : IsZeroMaskTile mask t₁ t₂ bi bj
  · exact Or.inl ((isZeroMaskTile_expandMask_iff mask ht₁ ht₂ bi bj).mpr hz)
  · right
    intro r c hr hc
    rw [expandMask_apply_tile mask ht₁ ht₂ bi bj r c hr hc, decide_eq_false hz]
    rfl

/-- Extensivity of `expandMask`: every entry active in `mask` remains active after expansion. -/
theorem expandMask_extensive {M N t₁ t₂ : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (i : Fin M) (j : Fin N) (h : mask i j = true) :
    expandMask mask t₁ t₂ ht₁ ht₂ i j = true := by
  unfold expandMask
  simp only [Matrix.of_apply, Bool.not_eq_true', decide_eq_false_iff_not]
  intro hz
  have hi : i.val / t₁ * t₁ + i.val % t₁ = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val t₁
  have hj : j.val / t₂ * t₂ + j.val % t₂ = j.val := by
    rw [mul_comm]; exact Nat.div_add_mod j.val t₂
  have hfalse := hz ⟨i.val % t₁, Nat.mod_lt _ ht₁⟩ ⟨j.val % t₂, Nat.mod_lt _ ht₂⟩
    (hi.symm ▸ i.isLt) (hj.symm ▸ j.isLt)
  have hEq : mask ⟨i.val / t₁ * t₁ + i.val % t₁, hi.symm ▸ i.isLt⟩
      ⟨j.val / t₂ * t₂ + j.val % t₂, hj.symm ▸ j.isLt⟩ = mask i j := by
    congr 1 <;> exact Fin.ext (by assumption)
  rw [hEq, h] at hfalse
  exact Bool.noConfusion hfalse

/-- Monotonicity of `expandMask` under entrywise mask inclusion. -/
theorem expandMask_mono {M N t₁ t₂ : ℕ} {mask₁ mask₂ : Matrix (Fin M) (Fin N) Bool}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hle : ∀ i j, mask₁ i j = true → mask₂ i j = true) (i : Fin M) (j : Fin N)
    (h : expandMask mask₁ t₁ t₂ ht₁ ht₂ i j = true) :
    expandMask mask₂ t₁ t₂ ht₁ ht₂ i j = true := by
  unfold expandMask at h ⊢
  simp only [Matrix.of_apply, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro hz₂
  apply h
  intro r c hr hc
  cases hval : mask₁ ⟨i.val / t₁ * t₁ + r.val, hr⟩ ⟨j.val / t₂ * t₂ + c.val, hc⟩ with
  | false => rfl
  | true =>
    have h2 := hle _ _ hval
    rw [hz₂ r c hr hc] at h2
    exact Bool.noConfusion h2

/-- Idempotence of `expandMask`: expanding an already-expanded mask is the identity. -/
theorem expandMask_idem {M N t₁ t₂ : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    expandMask (expandMask mask t₁ t₂ ht₁ ht₂) t₁ t₂ ht₁ ht₂ =
      expandMask mask t₁ t₂ ht₁ ht₂ := by
  ext i j
  unfold expandMask
  simp only [Matrix.of_apply]
  congr 1
  exact decide_eq_decide.mpr (isZeroMaskTile_expandMask_iff mask ht₁ ht₂ _ _)

/-- **Maximality of `Expand`**: `expandMask mask` is the largest pruning mask that preserves all
zero tiles of `mask`. -/
theorem expandMask_greatest_same_zeroTiles {M N t₁ t₂ : ℕ}
    (mask mask' : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hzero : ∀ bi bj, IsZeroMaskTile mask t₁ t₂ bi bj → IsZeroMaskTile mask' t₁ t₂ bi bj)
    (i : Fin M) (j : Fin N) (h : mask' i j = true) :
    expandMask mask t₁ t₂ ht₁ ht₂ i j = true := by
  unfold expandMask
  simp only [Matrix.of_apply, Bool.not_eq_true', decide_eq_false_iff_not]
  intro hz
  have hz' := hzero _ _ hz
  have hi : i.val / t₁ * t₁ + i.val % t₁ = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val t₁
  have hj : j.val / t₂ * t₂ + j.val % t₂ = j.val := by
    rw [mul_comm]; exact Nat.div_add_mod j.val t₂
  have hfalse := hz' ⟨i.val % t₁, Nat.mod_lt _ ht₁⟩ ⟨j.val % t₂, Nat.mod_lt _ ht₂⟩
    (hi.symm ▸ i.isLt) (hj.symm ▸ j.isLt)
  have hEq : mask' ⟨i.val / t₁ * t₁ + i.val % t₁, hi.symm ▸ i.isLt⟩
      ⟨j.val / t₂ * t₂ + j.val % t₂, hj.symm ▸ j.isLt⟩ = mask' i j := by
    congr 1 <;> exact Fin.ext (by assumption)
  rw [hEq, h] at hfalse
  exact Bool.noConfusion hfalse

/-- Every weight matrix feasible under `mask` remains feasible under `expandMask mask`
(`main.tex:479, 675`). -/
theorem applyMask_expandMask_of_applyMask {R : Type*} [Zero R] {M N t₁ t₂ : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (W : Matrix (Fin M) (Fin N) R) (hW : applyMask mask W = W) :
    applyMask (expandMask mask t₁ t₂ ht₁ ht₂) W = W := by
  ext i j
  rw [applyMask_apply]
  cases hm : mask i j with
  | true =>
    simp only [expandMask_extensive mask ht₁ ht₂ i j hm, ↓reduceIte]
  | false =>
    have h0 := congr_fun (congr_fun hW i) j
    rw [applyMask_apply] at h0
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at h0
    split_ifs
    · rfl
    · exact h0

/-- **Retraining Loss Recuperation (`main.tex:479, 675-676`)**:
Because `expandMask` enlarges the feasible weight set without adding any active tile, the infimum
retraining loss over `expandMask`-masked weights is at most the infimum loss over `mask`-masked
weights for any bounded-below loss function `L`. -/
theorem sInf_loss_expandMask_le {R : Type*} [Zero R] {M N t₁ t₂ : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (L : Matrix (Fin M) (Fin N) R → ℝ)
    (hbdd : BddBelow (L '' {W | applyMask (expandMask mask t₁ t₂ ht₁ ht₂) W = W})) :
    sInf (L '' {W | applyMask (expandMask mask t₁ t₂ ht₁ ht₂) W = W}) ≤
      sInf (L '' {W | applyMask mask W = W}) := by
  refine csInf_le_csInf hbdd ?_ ?_
  · refine ⟨L 0, 0, ?_, rfl⟩
    ext i j
    rw [applyMask_apply]
    split_ifs <;> rfl
  · rintro y ⟨W, hW, rfl⟩
    exact ⟨W, applyMask_expandMask_of_applyMask mask ht₁ ht₂ W hW, rfl⟩

/-! ### Packing-Aware Pruning (`Prune^pack`: P4/P4E and P2T, `main.tex:464-483, 659-663`) -/

/-- P4/P4E packing-aware threshold pruning (`main.tex:482-483, 616, 661`): zeroes out every tile
containing at most `threshold` active entries, leaving all denser tiles unchanged. -/
def prunePackMask {M N : ℕ} (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ threshold : ℕ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) : Matrix (Fin M) (Fin N) Bool :=
  Matrix.of fun i j =>
    if tileMaskNnz mask t₁ t₂
        ⟨i.val / t₁, div_lt_ceilDiv i.isLt ht₁⟩
        ⟨j.val / t₂, div_lt_ceilDiv j.isLt ht₂⟩ ≤ threshold then
      false
    else
      mask i j

/-- Entrywise formula for `prunePackMask` inside tile `(bi, bj)`. -/
theorem prunePackMask_apply_tile {M N t₁ t₂ threshold : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) (r : Fin t₁) (c : Fin t₂)
    (hr : bi.val * t₁ + r.val < M) (hc : bj.val * t₂ + c.val < N) :
    prunePackMask mask t₁ t₂ threshold ht₁ ht₂
        ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ =
      if tileMaskNnz mask t₁ t₂ bi bj ≤ threshold then
        false
      else
        mask ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ := by
  unfold prunePackMask
  simp only [Matrix.of_apply]
  have hbi : (⟨(bi.val * t₁ + r.val) / t₁, div_lt_ceilDiv hr ht₁⟩ : Fin (ceilDiv M t₁)) = bi := by
    apply Fin.ext
    dsimp only
    rw [mul_comm, Nat.mul_add_div ht₁, Nat.div_eq_of_lt r.isLt, add_zero]
  have hbj : (⟨(bj.val * t₂ + c.val) / t₂, div_lt_ceilDiv hc ht₂⟩ : Fin (ceilDiv N t₂)) = bj := by
    apply Fin.ext
    dsimp only
    rw [mul_comm, Nat.mul_add_div ht₂, Nat.div_eq_of_lt c.isLt, add_zero]
  rw [hbi, hbj]

/-- A tile becomes a zero tile after `prunePackMask` iff its original active-entry count was at
most `threshold` (`main.tex:616, 661`). -/
theorem isZeroMaskTile_prunePackMask_iff {M N t₁ t₂ threshold : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroMaskTile (prunePackMask mask t₁ t₂ threshold ht₁ ht₂) t₁ t₂ bi bj ↔
      tileMaskNnz mask t₁ t₂ bi bj ≤ threshold := by
  constructor
  · intro hz
    by_contra hgt
    have hpos : tileMaskNnz mask t₁ t₂ bi bj ≠ 0 := by omega
    have hnotz : ¬ IsZeroMaskTile mask t₁ t₂ bi bj :=
      fun h => hpos ((tileMaskNnz_eq_zero_iff mask t₁ t₂ bi bj).mpr h)
    rw [isZeroMaskTile_iff_forall] at hnotz
    push Not at hnotz
    rcases hnotz with ⟨r, c, hr, hc, hne⟩
    have hpr := hz r c hr hc
    rw [prunePackMask_apply_tile mask ht₁ ht₂ bi bj r c hr hc] at hpr
    simp only [hgt, ↓reduceIte] at hpr
    exact hne hpr
  · intro hle r c hr hc
    rw [prunePackMask_apply_tile mask ht₁ ht₂ bi bj r c hr hc]
    simp only [hle, ↓reduceIte]

/-- Exact zero-tile count after P4/P4E threshold pruning (`main.tex:616, 661`). -/
theorem zeroMaskTileCount_prunePackMask_eq {M N t₁ t₂ threshold : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    zeroMaskTileCount (prunePackMask mask t₁ t₂ threshold ht₁ ht₂) t₁ t₂ =
      (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
        tileMaskNnz mask t₁ t₂ b.1 b.2 ≤ threshold).card := by
  rw [zeroMaskTileCount_eq_card_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isZeroMaskTile_prunePackMask_iff mask ht₁ ht₂ b.1 b.2

/-- Monotonicity of `prunePackMask` zero-tile count with respect to the threshold `N`
(`main.tex:616, 661`). -/
theorem zeroMaskTileCount_prunePackMask_mono {M N t₁ t₂ th₁ th₂ : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hle : th₁ ≤ th₂) :
    zeroMaskTileCount (prunePackMask mask t₁ t₂ th₁ ht₁ ht₂) t₁ t₂ ≤
      zeroMaskTileCount (prunePackMask mask t₁ t₂ th₂ ht₁ ht₂) t₁ t₂ := by
  rw [zeroMaskTileCount_prunePackMask_eq, zeroMaskTileCount_prunePackMask_eq]
  refine Finset.card_le_card fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  omega

/-- **P4E vs. P3E Zero-Tile Dominance (`main.tex:348-350, 699-700`)**:
Applying `Prune^pack` followed by `Expand` (P4E) yields the exact same zero-tile count as P4 and
at least as many zero tiles as P3/P3E. -/
theorem p4e_zeroMaskTileCount_ge_p3e {M N t₁ t₂ threshold : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    zeroMaskTileCount (expandMask mask t₁ t₂ ht₁ ht₂) t₁ t₂ ≤
      zeroMaskTileCount
        (expandMask (prunePackMask mask t₁ t₂ threshold ht₁ ht₂) t₁ t₂ ht₁ ht₂) t₁ t₂ := by
  rw [zeroMaskTileCount_expandMask, zeroMaskTileCount_expandMask,
    zeroMaskTileCount_eq_card_filter, zeroMaskTileCount_prunePackMask_eq]
  refine Finset.card_le_card fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  have h0 : tileMaskNnz mask t₁ t₂ b.1 b.2 = 0 :=
    (tileMaskNnz_eq_zero_iff mask t₁ t₂ b.1 b.2).mpr hb
  omega

/-- P2T tile average magnitude metric (`T-Avg`, `main.tex:433, 466`). -/
noncomputable def tileAvgAbs {t₁ t₂ : ℕ} (T : Matrix (Fin t₁) (Fin t₂) ℝ) : ℝ :=
  (∑ p : Fin t₁ × Fin t₂, |T p.1 p.2|) / ((t₁ * t₂ : ℕ) : ℝ)

/-- Defining formula for `tileAvgAbs`. -/
theorem tileAvgAbs_eq {t₁ t₂ : ℕ} (T : Matrix (Fin t₁) (Fin t₂) ℝ) :
    tileAvgAbs T = (∑ p : Fin t₁ × Fin t₂, |T p.1 p.2|) / ((t₁ * t₂ : ℕ) : ℝ) := by
  rfl

/-- P2T tile maximum magnitude metric (`T-Max`, `main.tex:433, 466`). -/
noncomputable def tileMaxAbs {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (T : Matrix (Fin t₁) (Fin t₂) ℝ) : ℝ :=
  Finset.univ.sup'
    ⟨(⟨0, ht₁⟩, ⟨0, ht₂⟩), Finset.mem_univ _⟩
    (fun p : Fin t₁ × Fin t₂ => |T p.1 p.2|)

/-- Defining formula for `tileMaxAbs`. -/
theorem tileMaxAbs_eq {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (T : Matrix (Fin t₁) (Fin t₂) ℝ) :
    tileMaxAbs ht₁ ht₂ T =
      Finset.univ.sup'
        ⟨(⟨0, ht₁⟩, ⟨0, ht₂⟩), Finset.mem_univ _⟩
        (fun p : Fin t₁ × Fin t₂ => |T p.1 p.2|) := by
  rfl

/-- P2T tile minimum magnitude metric (`T-Min`, `main.tex:433, 466`). -/
noncomputable def tileMinAbs {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (T : Matrix (Fin t₁) (Fin t₂) ℝ) : ℝ :=
  Finset.univ.inf'
    ⟨(⟨0, ht₁⟩, ⟨0, ht₂⟩), Finset.mem_univ _⟩
    (fun p : Fin t₁ × Fin t₂ => |T p.1 p.2|)

/-- Defining formula for `tileMinAbs`. -/
theorem tileMinAbs_eq {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (T : Matrix (Fin t₁) (Fin t₂) ℝ) :
    tileMinAbs ht₁ ht₂ T =
      Finset.univ.inf'
        ⟨(⟨0, ht₁⟩, ⟨0, ht₂⟩), Finset.mem_univ _⟩
        (fun p : Fin t₁ × Fin t₂ => |T p.1 p.2|) := by
  rfl

/-- P2T metric inequality: `T-Min ≤ T-Avg` on every non-empty tile (`main.tex:433, 466`). -/
theorem tileMinAbs_le_tileAvgAbs {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (T : Matrix (Fin t₁) (Fin t₂) ℝ) :
    tileMinAbs ht₁ ht₂ T ≤ tileAvgAbs T := by
  unfold tileMinAbs tileAvgAbs
  have hpos : (0 : ℝ) < ((t₁ * t₂ : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  let hne : (Finset.univ : Finset (Fin t₁ × Fin t₂)).Nonempty :=
    ⟨(⟨0, ht₁⟩, ⟨0, ht₂⟩), Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne (fun p : Fin t₁ × Fin t₂ => |T p.1 p.2|)
  have hcard : (Finset.univ : Finset (Fin t₁ × Fin t₂)).card = t₁ * t₂ := by
    simp [Fintype.card_prod]
  calc m * ((t₁ * t₂ : ℕ) : ℝ)
      = ∑ _p : Fin t₁ × Fin t₂, m := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ ∑ p : Fin t₁ × Fin t₂, |T p.1 p.2| :=
        Finset.sum_le_sum fun p _ => Finset.inf'_le _ (Finset.mem_univ p)

/-- P2T metric inequality: `T-Avg ≤ T-Max` on every non-empty tile (`main.tex:433, 466`). -/
theorem tileAvgAbs_le_tileMaxAbs {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (T : Matrix (Fin t₁) (Fin t₂) ℝ) :
    tileAvgAbs T ≤ tileMaxAbs ht₁ ht₂ T := by
  unfold tileMaxAbs tileAvgAbs
  have hpos : (0 : ℝ) < ((t₁ * t₂ : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  let hne : (Finset.univ : Finset (Fin t₁ × Fin t₂)).Nonempty :=
    ⟨(⟨0, ht₁⟩, ⟨0, ht₂⟩), Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne (fun p : Fin t₁ × Fin t₂ => |T p.1 p.2|)
  have hcard : (Finset.univ : Finset (Fin t₁ × Fin t₂)).card = t₁ * t₂ := by
    simp [Fintype.card_prod]
  calc ∑ p : Fin t₁ × Fin t₂, |T p.1 p.2|
      ≤ ∑ _p : Fin t₁ × Fin t₂, M :=
        Finset.sum_le_sum fun p _ => Finset.le_sup' (fun q : Fin t₁ × Fin t₂ => |T q.1 q.2|)
          (Finset.mem_univ p)
    _ = M * ((t₁ * t₂ : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- A pruning mask is *tile-aligned* (as produced by P2T `prune^pack`, `main.tex:464-470`) if it is
constant within every `t₁ × t₂` tile. -/
@[expose] def IsTileAlignedMask {M N : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (t₁ t₂ : ℕ) : Prop :=
  ∀ (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂))
    (r₁ r₂ : Fin t₁) (c₁ c₂ : Fin t₂)
    (hr₁ : bi.val * t₁ + r₁.val < M) (hc₁ : bj.val * t₂ + c₁.val < N)
    (hr₂ : bi.val * t₁ + r₂.val < M) (hc₂ : bj.val * t₂ + c₂.val < N),
    mask ⟨bi.val * t₁ + r₁.val, hr₁⟩ ⟨bj.val * t₂ + c₁.val, hc₁⟩ =
      mask ⟨bi.val * t₁ + r₂.val, hr₂⟩ ⟨bj.val * t₂ + c₂.val, hc₂⟩

/-- Decidability of `IsTileAlignedMask`. -/
instance instDecidableIsTileAlignedMask {M N : ℕ} (mask : Matrix (Fin M) (Fin N) Bool)
    (t₁ t₂ : ℕ) : Decidable (IsTileAlignedMask mask t₁ t₂) :=
  inferInstanceAs (Decidable (∀ (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂))
    (r₁ r₂ : Fin t₁) (c₁ c₂ : Fin t₂)
    (hr₁ : bi.val * t₁ + r₁.val < M) (hc₁ : bj.val * t₂ + c₁.val < N)
    (hr₂ : bi.val * t₁ + r₂.val < M) (hc₂ : bj.val * t₂ + c₂.val < N),
    mask ⟨bi.val * t₁ + r₁.val, hr₁⟩ ⟨bj.val * t₂ + c₁.val, hc₁⟩ =
      mask ⟨bi.val * t₁ + r₂.val, hr₂⟩ ⟨bj.val * t₂ + c₂.val, hc₂⟩))

/-- Characterization of `IsTileAlignedMask` as tilewise constancy. -/
theorem isTileAlignedMask_iff {M N : ℕ} (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ) :
    IsTileAlignedMask mask t₁ t₂ ↔
      ∀ (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂))
        (r₁ r₂ : Fin t₁) (c₁ c₂ : Fin t₂)
        (hr₁ : bi.val * t₁ + r₁.val < M) (hc₁ : bj.val * t₂ + c₁.val < N)
        (hr₂ : bi.val * t₁ + r₂.val < M) (hc₂ : bj.val * t₂ + c₂.val < N),
        mask ⟨bi.val * t₁ + r₁.val, hr₁⟩ ⟨bj.val * t₂ + c₁.val, hc₁⟩ =
          mask ⟨bi.val * t₁ + r₂.val, hr₂⟩ ⟨bj.val * t₂ + c₂.val, hc₂⟩ := by
  rfl

/-- Every expanded mask `expandMask mask t₁ t₂ ht₁ ht₂` is tile-aligned (`main.tex:477-479`). -/
theorem isTileAlignedMask_expandMask {M N t₁ t₂ : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    IsTileAlignedMask (expandMask mask t₁ t₂ ht₁ ht₂) t₁ t₂ := by
  intro bi bj r₁ r₂ c₁ c₂ hr₁ hc₁ hr₂ hc₂
  rw [expandMask_apply_tile mask ht₁ ht₂ bi bj r₁ c₁ hr₁ hc₁,
    expandMask_apply_tile mask ht₁ ht₂ bi bj r₂ c₂ hr₂ hc₂]

/-- P2T expansion invariance (`main.tex:470`): because P2T prunes complete tiles, every tile-aligned
mask is already a fixed point of `expandMask`. -/
theorem expandMask_eq_self_of_isTileAligned {M N t₁ t₂ : ℕ}
    (mask : Matrix (Fin M) (Fin N) Bool) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (haligned : IsTileAlignedMask mask t₁ t₂) :
    expandMask mask t₁ t₂ ht₁ ht₂ = mask := by
  ext i j
  have hi : i.val / t₁ * t₁ + i.val % t₁ = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val t₁
  have hj : j.val / t₂ * t₂ + j.val % t₂ = j.val := by
    rw [mul_comm]; exact Nat.div_add_mod j.val t₂
  let bi : Fin (ceilDiv M t₁) := ⟨i.val / t₁, div_lt_ceilDiv i.isLt ht₁⟩
  let bj : Fin (ceilDiv N t₂) := ⟨j.val / t₂, div_lt_ceilDiv j.isLt ht₂⟩
  let r : Fin t₁ := ⟨i.val % t₁, Nat.mod_lt _ ht₁⟩
  let c : Fin t₂ := ⟨j.val % t₂, Nat.mod_lt _ ht₂⟩
  have hr : bi.val * t₁ + r.val < M := hi.symm ▸ i.isLt
  have hc : bj.val * t₂ + c.val < N := hj.symm ▸ j.isLt
  have hiEq : (⟨bi.val * t₁ + r.val, hr⟩ : Fin M) = i := Fin.ext hi
  have hjEq : (⟨bj.val * t₂ + c.val, hc⟩ : Fin N) = j := Fin.ext hj
  rw [← hiEq, ← hjEq, expandMask_apply_tile mask ht₁ ht₂ bi bj r c hr hc]
  cases hval : mask ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ with
  | false =>
    have hz : IsZeroMaskTile mask t₁ t₂ bi bj := by
      intro r' c' hr' hc'
      rw [haligned bi bj r' r c' c hr' hc' hr hc, hval]
    rw [decide_eq_true hz]
    rfl
  | true =>
    have hnz : ¬ IsZeroMaskTile mask t₁ t₂ bi bj := fun hz => by
      have hfalse := hz r c hr hc
      rw [hval] at hfalse
      exact Bool.noConfusion hfalse
    rw [decide_eq_false hnz]
    rfl

/-! ### Neuron Pruning + Permutation Optimality (`main.tex:388, 691-693`) -/

/-- Constructive permutation packing any subset `S : Finset (Fin n)` into the prefix
`{i : Fin n | i.val < S.card}`. -/
theorem exists_perm_pack_finset {n : ℕ} (S : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, σ i ∈ S ↔ i.val < S.card := by
  have hcompl : Sᶜ.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e₁ : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let e₂ : Fin (n - S.card) ≃ ↥(Sᶜ) := (Sᶜ.orderIsoOfFin hcompl).toEquiv
  have hadd : S.card + (n - S.card) = n :=
    Nat.add_sub_of_le (le_trans (Finset.card_le_univ S) (by simp))
  let eSum : Fin S.card ⊕ Fin (n - S.card) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hadd)
  let eSplit : ↥S ⊕ ↥(Sᶜ) ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x =>
        if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp only [Sum.elim_inl, hx, ↓reduceDIte]
        · have hnx : x ∉ S := Finset.mem_compl.mp hx
          simp only [Sum.elim_inr, hnx, ↓reduceDIte]
      right_inv := by
        intro x
        by_cases hx : x ∈ S <;> simp [hx] }
  let σ : Equiv.Perm (Fin n) := (eSum.symm.trans (Equiv.sumCongr e₁ e₂)).trans eSplit
  refine ⟨σ, fun i => ?_⟩
  have hmem : ∀ s : Fin S.card ⊕ Fin (n - S.card),
      eSplit ((Equiv.sumCongr e₁ e₂) s) ∈ S ↔ Sum.isLeft s = true := by
    rintro (a | b)
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.isLeft_inl, iff_true]
      exact (e₁ a).2
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.isLeft_inr, Bool.false_eq_true, iff_false]
      exact Finset.mem_compl.mp (e₂ b).2
  change eSplit ((Equiv.sumCongr e₁ e₂) (eSum.symm i)) ∈ S ↔ i.val < S.card
  rw [hmem]
  by_cases hi : i.val < S.card
  · have hleft : eSum (Sum.inl ⟨i.val, hi⟩) = i := by
      apply Fin.ext
      simp [eSum, finSumFinEquiv_apply_left]
    have hsymm : eSum.symm i = Sum.inl ⟨i.val, hi⟩ := eSum.symm_apply_eq.mpr hleft.symm
    simp [hsymm, hi]
  · have hge : S.card ≤ i.val := Nat.le_of_not_lt hi
    have hsub : i.val - S.card < n - S.card := by omega
    have hright : eSum (Sum.inr ⟨i.val - S.card, hsub⟩) = i := by
      apply Fin.ext
      have hval : (eSum (Sum.inr ⟨i.val - S.card, hsub⟩)).val = S.card + (i.val - S.card) := by
        simp [eSum, finSumFinEquiv_apply_right]
      omega
    have hsymm : eSum.symm i = Sum.inr ⟨i.val - S.card, hsub⟩ :=
      eSum.symm_apply_eq.mpr hright.symm
    simp [hsymm, hi]

/-- Helper bounding `zeroTileCount` from below whenever `(σ, τ)` pack surviving rows `S_R` and
surviving columns `S_C` into prefixes. -/
private lemma zeroTileCount_ge_of_pack_perms {R : Type*} [CommRing R] [DecidableEq R]
    {M N t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (W : Matrix (Fin M) (Fin N) R) (S_R : Finset (Fin M)) (S_C : Finset (Fin N))
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N))
    (hσ : ∀ i : Fin M, σ i ∈ S_R ↔ i.val < S_R.card)
    (hτ : ∀ j : Fin N, τ j ∈ S_C ↔ j.val < S_C.card)
    (hpruned : ∀ i j, (i ∉ S_R ∨ j ∉ S_C) → W i j = 0) :
    (∀ bi bj, ceilDiv S_R.card t₁ ≤ bi.val ∨ ceilDiv S_C.card t₂ ≤ bj.val →
      IsZeroTile (permuteMatrix σ τ W) t₁ t₂ bi bj) ∧
    totalTiles M N t₁ t₂ - totalTiles S_R.card S_C.card t₁ t₂ ≤
      zeroTileCount (permuteMatrix σ τ W) t₁ t₂ := by
  have hout_zero : ∀ bi bj, ceilDiv S_R.card t₁ ≤ bi.val ∨ ceilDiv S_C.card t₂ ≤ bj.val →
      IsZeroTile (permuteMatrix σ τ W) t₁ t₂ bi bj := by
    intro bi bj hout
    rw [isZeroTile_iff_forall]
    intro r c hr hc
    rw [permuteMatrix_apply]
    apply hpruned
    rcases hout with hbi | hbj
    · left
      rw [hσ]
      have hge := le_trans (le_ceilDiv_mul S_R.card ht₁) (Nat.mul_le_mul_right t₁ hbi)
      dsimp only; omega
    · right
      rw [hτ]
      have hge := le_trans (le_ceilDiv_mul S_C.card ht₂) (Nat.mul_le_mul_right t₂ hbj)
      dsimp only; omega
  refine ⟨hout_zero, ?_⟩
  have hactive_le : activeTileCount (permuteMatrix σ τ W) t₁ t₂ ≤
      totalTiles S_R.card S_C.card t₁ t₂ := by
    rw [activeTileCount_eq_card_filter, totalTiles_eq]
    let Box : Finset (Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂)) :=
      Finset.univ.filter fun b => b.1.val < ceilDiv S_R.card t₁ ∧ b.2.val < ceilDiv S_C.card t₂
    have hsub : (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
        ¬ IsZeroTile (permuteMatrix σ τ W) t₁ t₂ b.1 b.2) ⊆ Box := by
      intro b hb
      simp only [Box, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      by_contra hnot
      exact hb (hout_zero b.1 b.2 (by omega))
    have hMle : ceilDiv S_R.card t₁ ≤ ceilDiv M t₁ :=
      ceilDiv_mono (le_trans (Finset.card_le_univ S_R) (by simp))
    have hNle : ceilDiv S_C.card t₂ ≤ ceilDiv N t₂ :=
      ceilDiv_mono (le_trans (Finset.card_le_univ S_C) (by simp))
    have hBox_card : Box.card ≤
        (Finset.univ : Finset (Fin (ceilDiv S_R.card t₁) × Fin (ceilDiv S_C.card t₂))).card := by
      refine Finset.card_le_card_of_surjOn
        (fun p : Fin (ceilDiv S_R.card t₁) × Fin (ceilDiv S_C.card t₂) =>
          (⟨p.1.val, lt_of_lt_of_le p.1.isLt hMle⟩, ⟨p.2.val, lt_of_lt_of_le p.2.isLt hNle⟩)) ?_
      intro b hb
      have ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
      refine ⟨(⟨b.1.val, hb1⟩, ⟨b.2.val, hb2⟩), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    have hcard_univ : (Finset.univ : Finset (Fin (ceilDiv S_R.card t₁) ×
        Fin (ceilDiv S_C.card t₂))).card = ceilDiv S_R.card t₁ * ceilDiv S_C.card t₂ := by
      simp [Fintype.card_prod]
    calc (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
          ¬ IsZeroTile (permuteMatrix σ τ W) t₁ t₂ b.1 b.2).card
        ≤ Box.card := Finset.card_le_card hsub
      _ ≤ ceilDiv S_R.card t₁ * ceilDiv S_C.card t₂ := by rwa [hcard_univ] at hBox_card
  have hpart := zeroTileCount_add_activeTileCount (permuteMatrix σ τ W) t₁ t₂
  omega

/-- **Single-Layer Neuron Pruning + Permutation Zero-Tile Bound (`main.tex:691-693`)**:
If an `M × N` weight matrix `W` has surviving output neurons `S_R` and surviving input neurons
`S_C` (all pruned rows/columns are zero), then permuting `S_R` and `S_C` to the top-left corner
guarantees at least `totalTiles M N t₁ t₂ - totalTiles S_R.card S_C.card t₁ t₂` zero tiles. -/
theorem neuronPrune_permute_zeroTileCount_ge {R : Type*} [CommRing R] [DecidableEq R]
    {M N t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (W : Matrix (Fin M) (Fin N) R) (S_R : Finset (Fin M)) (S_C : Finset (Fin N))
    (hpruned : ∀ i j, (i ∉ S_R ∨ j ∉ S_C) → W i j = 0) :
    ∃ (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)),
      (∀ bi bj, ceilDiv S_R.card t₁ ≤ bi.val ∨ ceilDiv S_C.card t₂ ≤ bj.val →
        IsZeroTile (permuteMatrix σ τ W) t₁ t₂ bi bj) ∧
      totalTiles M N t₁ t₂ - totalTiles S_R.card S_C.card t₁ t₂ ≤
        zeroTileCount (permuteMatrix σ τ W) t₁ t₂ := by
  rcases exists_perm_pack_finset S_R with ⟨σ, hσ⟩
  rcases exists_perm_pack_finset S_C with ⟨τ, hτ⟩
  exact ⟨σ, τ, zeroTileCount_ge_of_pack_perms ht₁ ht₂ W S_R S_C σ τ hσ hτ hpruned⟩

/-- **Boundary-Only Partial Tiles After Neuron Pruning & Permutation (`main.tex:692`)**:
If all surviving entries `(i ∈ S_R, j ∈ S_C)` are non-zero and `σ, τ` pack `S_R, S_C` to the
top-left prefix, then every strictly interior active tile (`bi < S_R.card / t₁`,
`bj < S_C.card / t₂`) is 100% dense (`tileNnz = t₁ * t₂`), so any partially-zero tile
(`0 < tileNnz < t₁ * t₂`) can lie ONLY on the bottom or right active boundary edge. -/
theorem neuronPrune_permute_boundary_only_partial {R : Type*} [CommRing R] [DecidableEq R]
    {M N t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (W : Matrix (Fin M) (Fin N) R) (S_R : Finset (Fin M)) (S_C : Finset (Fin N))
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N))
    (hσ : ∀ i : Fin M, σ i ∈ S_R ↔ i.val < S_R.card)
    (hτ : ∀ j : Fin N, τ j ∈ S_C ↔ j.val < S_C.card)
    (hpruned : ∀ i j, (i ∉ S_R ∨ j ∉ S_C) → W i j = 0)
    (hsurv : ∀ i ∈ S_R, ∀ j ∈ S_C, W i j ≠ 0)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂))
    (hpos : 0 < tileNnz (permuteMatrix σ τ W) t₁ t₂ bi bj)
    (hlt : tileNnz (permuteMatrix σ τ W) t₁ t₂ bi bj < t₁ * t₂) :
    (bi.val = S_R.card / t₁ ∧ ¬ t₁ ∣ S_R.card) ∨
      (bj.val = S_C.card / t₂ ∧ ¬ t₂ ∣ S_C.card) := by
  have hSR_le : S_R.card ≤ M := le_trans (Finset.card_le_univ S_R) (by simp)
  have hSC_le : S_C.card ≤ N := le_trans (Finset.card_le_univ S_C) (by simp)
  -- First show `(bi, bj)` must lie inside the `ceilDiv S_R.card t₁ × ceilDiv S_C.card t₂` box.
  have hbi_lt : bi.val < ceilDiv S_R.card t₁ := by
    by_contra hge
    have hz : IsZeroTile (permuteMatrix σ τ W) t₁ t₂ bi bj := by
      rw [isZeroTile_iff_forall]
      intro r c hr hc
      rw [permuteMatrix_apply]
      apply hpruned
      left
      rw [hσ]
      have hmul : S_R.card ≤ bi.val * t₁ :=
        le_trans (le_ceilDiv_mul S_R.card ht₁) (Nat.mul_le_mul_right t₁ (by omega))
      dsimp only; omega
    have h0 := (tileNnz_eq_zero_iff (permuteMatrix σ τ W) t₁ t₂ bi bj).mpr hz
    omega
  have hbj_lt : bj.val < ceilDiv S_C.card t₂ := by
    by_contra hge
    have hz : IsZeroTile (permuteMatrix σ τ W) t₁ t₂ bi bj := by
      rw [isZeroTile_iff_forall]
      intro r c hr hc
      rw [permuteMatrix_apply]
      apply hpruned
      right
      rw [hτ]
      have hmul : S_C.card ≤ bj.val * t₂ :=
        le_trans (le_ceilDiv_mul S_C.card ht₂) (Nat.mul_le_mul_right t₂ (by omega))
      dsimp only; omega
    have h0 := (tileNnz_eq_zero_iff (permuteMatrix σ τ W) t₁ t₂ bi bj).mpr hz
    omega
  -- Next show `(bi, bj)` cannot be strictly interior (`bi < S_R.card / t₁ ∧ bj < S_C.card / t₂`).
  have hnot_int : ¬ (bi.val < S_R.card / t₁ ∧ bj.val < S_C.card / t₂) := by
    rintro ⟨hbi_int, hbj_int⟩
    have hfull : tileNnz (permuteMatrix σ τ W) t₁ t₂ bi bj = t₁ * t₂ := by
      rw [tileNnz_eq_card_filter]
      have hall : (Finset.univ.filter fun p : Fin t₁ × Fin t₂ =>
          tileAt (permuteMatrix σ τ W) t₁ t₂ bi bj p.1 p.2 ≠ 0) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro p _
        have hbi_mul : (bi.val + 1) * t₁ ≤ S_R.card := by
          calc (bi.val + 1) * t₁ ≤ (S_R.card / t₁) * t₁ := Nat.mul_le_mul_right t₁ hbi_int
            _ ≤ S_R.card := Nat.div_mul_le_self S_R.card t₁
        have hbj_mul : (bj.val + 1) * t₂ ≤ S_C.card := by
          calc (bj.val + 1) * t₂ ≤ (S_C.card / t₂) * t₂ := Nat.mul_le_mul_right t₂ hbj_int
            _ ≤ S_C.card := Nat.div_mul_le_self S_C.card t₂
        have hr_SR : bi.val * t₁ + p.1.val < S_R.card := by
          have := p.1.isLt; rw [Nat.add_one_mul] at hbi_mul; omega
        have hc_SC : bj.val * t₂ + p.2.val < S_C.card := by
          have := p.2.isLt; rw [Nat.add_one_mul] at hbj_mul; omega
        have hr : bi.val * t₁ + p.1.val < M := lt_of_lt_of_le hr_SR hSR_le
        have hc : bj.val * t₂ + p.2.val < N := lt_of_lt_of_le hc_SC hSC_le
        rw [tileAt_apply_of_lt _ _ _ _ _ _ _ hr hc, permuteMatrix_apply]
        exact hsurv _ ((hσ _).mpr hr_SR) _ ((hτ _).mpr hc_SC)
      rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  by_cases hbi_ge : S_R.card / t₁ ≤ bi.val
  · left
    have hndvd : ¬ t₁ ∣ S_R.card := fun hdvd => by
      rw [ceilDiv_of_dvd ht₁ hdvd] at hbi_lt
      omega
    have heq := ceilDiv_eq_div_add_one ht₁ hndvd
    exact ⟨by omega, hndvd⟩
  · right
    have hbj_ge : S_C.card / t₂ ≤ bj.val := by omega
    have hndvd : ¬ t₂ ∣ S_C.card := fun hdvd => by
      rw [ceilDiv_of_dvd ht₂ hdvd] at hbj_lt
      omega
    have heq := ceilDiv_eq_div_add_one ht₂ hndvd
    exact ⟨by omega, hndvd⟩

/-- **Multi-Layer Neuron Pruning + Permutation Theorem (`main.tex:691-693`)**:
For an `L`-layer `FCNetwork` where layer `k` retains surviving neurons `S k`, there exists a
single coordinated multi-layer neuron permutation `π` simultaneously preserving exact network
inference (via `evalNet_permuteNet`) and achieving at least
`∑ k, (totalTiles (dims (k+1)) (dims k) t₁ t₂ - totalTiles (S (k+1)).card (S k).card t₁ t₂)`
zero tiles across all layers. -/
theorem multiLayer_neuronPrune_permute_zeroTileCount_ge {R : Type*} [CommRing R] [DecidableEq R]
    {L t₁ t₂ : ℕ} {dims : Fin (L + 1) → ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (net : FCNetwork R L dims) (S : ∀ k : Fin (L + 1), Finset (Fin (dims k)))
    (hpruned : ∀ (k : Fin L) (i : Fin (dims k.succ)) (j : Fin (dims k.castSucc)),
      (i ∉ S k.succ ∨ j ∉ S k.castSucc) → net.weights k i j = 0) :
    ∃ π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)),
      (∀ x, ((π (Fin.last L)).permMatrix R)ᵀ *ᵥ
          evalNet (permuteNet net π) ((π 0).permMatrix R *ᵥ x) = evalNet net x) ∧
      ∑ k : Fin L,
        (totalTiles (dims k.succ) (dims k.castSucc) t₁ t₂ -
          totalTiles (S k.succ).card (S k.castSucc).card t₁ t₂) ≤
        networkZeroTileCount (permuteNet net π) t₁ t₂ := by
  have hex : ∀ k : Fin (L + 1), ∃ σ : Equiv.Perm (Fin (dims k)),
      ∀ i : Fin (dims k), σ i ∈ S k ↔ i.val < (S k).card :=
    fun k => exists_perm_pack_finset (S k)
  choose π hπ using hex
  refine ⟨π, fun x => evalNet_permuteNet net π x, ?_⟩
  rw [networkZeroTileCount_eq]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [permuteNet_weights]
  exact (zeroTileCount_ge_of_pack_perms ht₁ ht₂ (net.weights k) (S k.succ) (S k.castSucc)
    (π k.succ) (π k.castSucc) (hπ k.succ) (hπ k.castSucc) (hpruned k)).2

end Papers.arxiv_2207_03384
