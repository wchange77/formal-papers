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
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Core Definitions for HE-PEx Tile Tensors, Pruning Masks, and FC Networks

Shared foundational definitions for the Lean 4 formalization of *Efficient Pruning for Machine
Learning Under Homomorphic Encryption* (`arXiv:2207.03384v1`, Aharoni et al., 2022).

## Main definitions

- `ceilDiv`: ceiling division `⌈n / t⌉` giving tile counts along each dimension (`main.tex:225`).
- `totalTiles`, `tileCapacity`: 2D tile count and 3D ciphertext capacity (`main.tex:225, 605`).
- `tileAt`, `unpackTiles`: zero-padded tile-tensor packing and unpacking (`main.tex:324-339`).
- `IsZeroTile`, `tileNnz`, `zeroTileCount`, `activeTileCount`: zero-tile predicates and counts
  (`main.tex:234, 339, 624-625`).
- `applyMask`, `supportMask`, `IsZeroMaskTile`, `tileMaskNnz`, `zeroMaskTileCount`: pruning masks
  and mask-level zero-tile predicates (`main.tex:418-488`).
- `FCNetwork`, `evalLayer`, `evalNet`, `squareAct`, `mseLoss`: multi-layer fully connected neural
  networks, HE-friendly square activation, and autoencoder MSE loss (`main.tex:520-528, 578-601`).

## Main results

- `unpackTiles_tileAt`: lossless round-trip recovery of any matrix from its tile tensor.
- `zeroTileCount_add_activeTileCount`: partition of `totalTiles` into zero and active tiles.
- `zeroTileCount_transpose`: invariance of zero-tile count under matrix transposition with swapped
  tile dimensions (`main.tex:516`).
- `mseLoss_comp_perm`: exact invariance of autoencoder MSE loss under coordinate permutations
  (`main.tex:528, 601`).
-/

public section

namespace Papers.arxiv_2207_03384

open scoped Matrix

/-! ### Ceiling Division and Tile Grid Geometry -/

/-- Ceiling division `⌈n / t⌉` for natural numbers, giving the number of tiles of width `t` needed
to cover an axis of length `n` (`main.tex:225`). -/
@[expose] def ceilDiv (n t : ℕ) : ℕ :=
  (n + t - 1) / t

/-- Covering zero elements requires zero tiles. -/
@[simp] theorem ceilDiv_zero_left {t : ℕ} (ht : 0 < t) : ceilDiv 0 t = 0 := by
  unfold ceilDiv
  exact Nat.div_eq_of_lt (by omega)

/-- Ceiling division is positive whenever the covered dimension is positive. -/
theorem ceilDiv_pos {n t : ℕ} (hn : 0 < n) (ht : 0 < t) : 0 < ceilDiv n t := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) ht

/-- Every index `i < n` maps to a tile index `i / t < ceilDiv n t`. -/
theorem div_lt_ceilDiv {i n t : ℕ} (hi : i < n) (ht : 0 < t) : i / t < ceilDiv n t := by
  unfold ceilDiv
  have hmod : (n + t - 1) % t < t := Nat.mod_lt _ ht
  have hdiv : t * ((n + t - 1) / t) + (n + t - 1) % t = n + t - 1 := Nat.div_add_mod _ _
  exact Nat.div_lt_of_lt_mul (by omega)

/-- The tiled grid covers the full dimension: `n ≤ ceilDiv n t * t`. -/
theorem le_ceilDiv_mul (n : ℕ) {t : ℕ} (ht : 0 < t) : n ≤ ceilDiv n t * t := by
  unfold ceilDiv
  have hdiv : t * ((n + t - 1) / t) + (n + t - 1) % t = n + t - 1 := Nat.div_add_mod _ _
  have hmod : (n + t - 1) % t < t := Nat.mod_lt _ ht
  have hcomm : (n + t - 1) / t * t = t * ((n + t - 1) / t) := Nat.mul_comm _ _
  omega

/-- Exact division agrees with `ceilDiv` when `t ∣ n`. -/
theorem ceilDiv_of_dvd {n t : ℕ} (ht : 0 < t) (hdvd : t ∣ n) : ceilDiv n t = n / t := by
  rcases hdvd with ⟨k, rfl⟩
  unfold ceilDiv
  rcases k with _ | k
  · simp [Nat.div_eq_of_lt (show t - 1 < t by omega)]
  · have h1 : t * (k + 1) + t - 1 = (t - 1) + t * (k + 1) := by omega
    rw [h1, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (show t - 1 < t by omega),
      Nat.mul_div_cancel_left _ ht, zero_add]

/-- Exact ceiling division for a product `k * t` with `0 < t`. -/
@[simp] theorem ceilDiv_mul_right (k : ℕ) {t : ℕ} (ht : 0 < t) : ceilDiv (k * t) t = k := by
  rw [ceilDiv_of_dvd ht (dvd_mul_left t k), Nat.mul_div_cancel _ ht]

/-- Ceiling division is monotone in the numerator. -/
@[gcongr] theorem ceilDiv_mono {n₁ n₂ t : ℕ} (h : n₁ ≤ n₂) : ceilDiv n₁ t ≤ ceilDiv n₂ t := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- Ceiling division is at least `n / t`. -/
theorem div_le_ceilDiv (n : ℕ) {t : ℕ} (ht : 0 < t) : n / t ≤ ceilDiv n t := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- When `t ∤ n`, `ceilDiv n t = n / t + 1`. -/
theorem ceilDiv_eq_div_add_one {n t : ℕ} (ht : 0 < t) (hndvd : ¬ t ∣ n) :
    ceilDiv n t = n / t + 1 := by
  have hmod_pos : 0 < n % t := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hmod_lt : n % t < t := Nat.mod_lt n ht
  have hdiv : t * (n / t) + n % t = n := Nat.div_add_mod n t
  unfold ceilDiv
  have hrew : n + t - 1 = (n % t - 1) + t * (n / t + 1) := by
    have hmul : t * (n / t + 1) = t * (n / t) + t := Nat.mul_succ t (n / t)
    omega
  rw [hrew, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]

/-- A tile index `b` is strictly below `ceilDiv n t` iff `b * t < n`. -/
theorem lt_ceilDiv_iff {b n t : ℕ} (ht : 0 < t) : b < ceilDiv n t ↔ b * t < n := by
  constructor
  · intro hb
    by_contra h
    push Not at h
    have h1 : n + t - 1 < (b + 1) * t := by
      calc n + t - 1 ≤ b * t + t - 1 := by omega
        _ < b * t + t := by omega
        _ = (b + 1) * t := by ring
    have h2 : (n + t - 1) / t < b + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    unfold ceilDiv at hb
    omega
  · intro hbt
    have hle : b * t + t ≤ n + t - 1 := by omega
    have h1 : b + 1 ≤ (n + t - 1) / t := by
      have := Nat.div_le_div_right (c := t) hle
      rwa [show b * t + t = (b + 1) * t by ring, Nat.mul_div_cancel _ ht] at this
    unfold ceilDiv
    omega

/-- Total number of `t₁ × t₂` tiles required to pack an `M × N` matrix (`main.tex:225`). -/
def totalTiles (M N t₁ t₂ : ℕ) : ℕ :=
  ceilDiv M t₁ * ceilDiv N t₂

/-- Explicit formula for `totalTiles`. -/
theorem totalTiles_eq (M N t₁ t₂ : ℕ) :
    totalTiles M N t₁ t₂ = ceilDiv M t₁ * ceilDiv N t₂ := by
  rfl

/-- Total tile count is symmetric under transposing both matrix and tile shapes. -/
theorem totalTiles_swap (M N t₁ t₂ : ℕ) :
    totalTiles N M t₂ t₁ = totalTiles M N t₁ t₂ := by
  simp only [totalTiles, mul_comm]

/-- Total tile count is monotone in both matrix dimensions. -/
@[gcongr] theorem totalTiles_mono {M₁ M₂ N₁ N₂ t₁ t₂ : ℕ} (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    totalTiles M₁ N₁ t₁ t₂ ≤ totalTiles M₂ N₂ t₁ t₂ :=
  Nat.mul_le_mul (ceilDiv_mono hM) (ceilDiv_mono hN)

/-- Capacity (number of SIMD ciphertext slots) of a 3D tile tensor `[t₁, t₂, t₃]`
(`main.tex:331-335, 605`). -/
def tileCapacity (t₁ t₂ t₃ : ℕ) : ℕ :=
  t₁ * t₂ * t₃

/-- Explicit formula for `tileCapacity`. -/
theorem tileCapacity_eq (t₁ t₂ t₃ : ℕ) : tileCapacity t₁ t₂ t₃ = t₁ * t₂ * t₃ := by
  rfl

/-- Concrete tile-count check from `main.tex:225`: a `25 × 25` grayscale image packs into `49`
tiles of shape `4 × 4`. -/
theorem example_image_25x25_tileCount : totalTiles 25 25 4 4 = 49 := by
  decide

/-- Concrete CKKS tile-capacity conservation from `main.tex:605, 717`: all four experimental
shapes `[2,2,4096]`, `[4,4,1024]`, `[8,8,256]`, `[16,16,64]` share slot capacity `16384`. -/
theorem example_ckks_tileCapacity_conservation :
    tileCapacity 2 2 4096 = 16384 ∧
    tileCapacity 4 4 1024 = 16384 ∧
    tileCapacity 8 8 256 = 16384 ∧
    tileCapacity 16 16 64 = 16384 := by
  decide

/-! ### Tile-Tensor Packing, Unpacking, and Zero-Tile Counts -/

section TileTensor

variable {R : Type*} {M N : ℕ}

/-- Extract the `(bi, bj)` tile of shape `t₁ × t₂` from an `M × N` matrix `W`, zero-padding any
out-of-bounds slots at the right or bottom boundary (`main.tex:324-339, 465`). -/
def tileAt [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) : Matrix (Fin t₁) (Fin t₂) R :=
  Matrix.of fun r c =>
    if h : bi.val * t₁ + r.val < M ∧ bj.val * t₂ + c.val < N then
      W ⟨bi.val * t₁ + r.val, h.1⟩ ⟨bj.val * t₂ + c.val, h.2⟩
    else
      0

/-- Entry formula for `tileAt` when the coordinate is in bounds. -/
theorem tileAt_apply_of_lt [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) (r : Fin t₁) (c : Fin t₂)
    (hr : bi.val * t₁ + r.val < M) (hc : bj.val * t₂ + c.val < N) :
    tileAt W t₁ t₂ bi bj r c = W ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ := by
  simp only [tileAt, Matrix.of_apply, hr, hc, and_self, ↓reduceDIte]

/-- Entry formula for `tileAt` when either coordinate is out of bounds (zero-padded). -/
theorem tileAt_apply_of_not_lt [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) (r : Fin t₁) (c : Fin t₂)
    (h : ¬ (bi.val * t₁ + r.val < M ∧ bj.val * t₂ + c.val < N)) :
    tileAt W t₁ t₂ bi bj r c = 0 := by
  simp only [tileAt, Matrix.of_apply, h, ↓reduceDIte]

/-- Extracting any tile from the zero matrix yields the zero tile. -/
@[simp] theorem tileAt_zero [Zero R] (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileAt (0 : Matrix (Fin M) (Fin N) R) t₁ t₂ bi bj = 0 := by
  ext r c
  by_cases h : bi.val * t₁ + r.val < M ∧ bj.val * t₂ + c.val < N
  · rw [tileAt_apply_of_lt _ _ _ _ _ _ _ h.1 h.2]; rfl
  · rw [tileAt_apply_of_not_lt _ _ _ _ _ _ _ h]; rfl

/-- Tile extraction commutes with matrix addition. -/
theorem tileAt_add [AddZeroClass R] (A B : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileAt (A + B) t₁ t₂ bi bj = tileAt A t₁ t₂ bi bj + tileAt B t₁ t₂ bi bj := by
  ext r c
  by_cases h : bi.val * t₁ + r.val < M ∧ bj.val * t₂ + c.val < N
  · rw [Matrix.add_apply, tileAt_apply_of_lt _ _ _ _ _ _ _ h.1 h.2,
      tileAt_apply_of_lt _ _ _ _ _ _ _ h.1 h.2, tileAt_apply_of_lt _ _ _ _ _ _ _ h.1 h.2,
      Matrix.add_apply]
  · rw [Matrix.add_apply, tileAt_apply_of_not_lt _ _ _ _ _ _ _ h,
      tileAt_apply_of_not_lt _ _ _ _ _ _ _ h, tileAt_apply_of_not_lt _ _ _ _ _ _ _ h, add_zero]

/-- Tile extraction commutes with matrix transposition, swapping tile dimensions and indices
(`main.tex:516`). -/
theorem tileAt_transpose [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bj : Fin (ceilDiv N t₂)) (bi : Fin (ceilDiv M t₁)) :
    tileAt Wᵀ t₂ t₁ bj bi = (tileAt W t₁ t₂ bi bj)ᵀ := by
  ext c r
  rw [Matrix.transpose_apply]
  by_cases h : bi.val * t₁ + r.val < M ∧ bj.val * t₂ + c.val < N
  · rw [tileAt_apply_of_lt _ _ _ _ _ _ _ h.2 h.1, tileAt_apply_of_lt _ _ _ _ _ _ _ h.1 h.2,
      Matrix.transpose_apply]
  · have h' : ¬ (bj.val * t₂ + c.val < N ∧ bi.val * t₁ + r.val < M) :=
      fun ⟨hc, hr⟩ => h ⟨hr, hc⟩
    rw [tileAt_apply_of_not_lt _ _ _ _ _ _ _ h', tileAt_apply_of_not_lt _ _ _ _ _ _ _ h]

/-- Unpack a grid of `t₁ × t₂` tiles back into an `M × N` matrix (`main.tex:324-339`). -/
def unpackTiles (t₁ t₂ : ℕ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (tiles : Fin (ceilDiv M t₁) → Fin (ceilDiv N t₂) → Matrix (Fin t₁) (Fin t₂) R) :
    Matrix (Fin M) (Fin N) R :=
  Matrix.of fun i j =>
    tiles ⟨i.val / t₁, div_lt_ceilDiv i.isLt ht₁⟩
      ⟨j.val / t₂, div_lt_ceilDiv j.isLt ht₂⟩
      ⟨i.val % t₁, Nat.mod_lt _ ht₁⟩
      ⟨j.val % t₂, Nat.mod_lt _ ht₂⟩

/-- Tile packing followed by unpacking recovers every entry of `W` losslessly (`main.tex:324-339`).
-/
theorem unpackTiles_tileAt [Zero R] (W : Matrix (Fin M) (Fin N) R)
    {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    unpackTiles t₁ t₂ ht₁ ht₂ (tileAt W t₁ t₂) = W := by
  ext i j
  simp only [unpackTiles, Matrix.of_apply]
  have hi : i.val / t₁ * t₁ + i.val % t₁ = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val t₁
  have hj : j.val / t₂ * t₂ + j.val % t₂ = j.val := by
    rw [mul_comm]; exact Nat.div_add_mod j.val t₂
  have hlt : i.val / t₁ * t₁ + i.val % t₁ < M ∧ j.val / t₂ * t₂ + j.val % t₂ < N :=
    ⟨hi.symm ▸ i.isLt, hj.symm ▸ j.isLt⟩
  rw [tileAt_apply_of_lt W t₁ t₂ _ _ _ _ hlt.1 hlt.2]
  congr 1 <;> exact Fin.ext (by assumption)

/-- A tile `(bi, bj)` is a *zero tile* iff every entry of the tile vanishes (`main.tex:234, 339`).
-/
@[expose] def IsZeroTile [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) : Prop :=
  tileAt W t₁ t₂ bi bj = 0

/-- Decidability of `IsZeroTile` for types with decidable equality. -/
instance instDecidableIsZeroTile [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R)
    (t₁ t₂ : ℕ) (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    Decidable (IsZeroTile W t₁ t₂ bi bj) :=
  inferInstanceAs (Decidable (tileAt W t₁ t₂ bi bj = 0))

/-- Characterization of `IsZeroTile` as vanishing of `tileAt`. -/
theorem isZeroTile_iff_tileAt_eq_zero [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroTile W t₁ t₂ bi bj ↔ tileAt W t₁ t₂ bi bj = 0 := by
  rfl

/-- Entrywise characterization of `IsZeroTile`. -/
theorem isZeroTile_iff_forall [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroTile W t₁ t₂ bi bj ↔
      ∀ (r : Fin t₁) (c : Fin t₂) (hr : bi.val * t₁ + r.val < M)
        (hc : bj.val * t₂ + c.val < N),
        W ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ = 0 := by
  constructor
  · intro h r c hr hc
    have hrc := congr_fun (congr_fun h r) c
    rwa [tileAt_apply_of_lt _ _ _ _ _ _ _ hr hc] at hrc
  · intro h
    ext r c
    by_cases hlt : bi.val * t₁ + r.val < M ∧ bj.val * t₂ + c.val < N
    · rw [tileAt_apply_of_lt _ _ _ _ _ _ _ hlt.1 hlt.2]
      exact h r c hlt.1 hlt.2
    · rw [tileAt_apply_of_not_lt _ _ _ _ _ _ _ hlt]
      rfl

/-- Every tile of the zero matrix is a zero tile. -/
@[simp] theorem isZeroTile_zero [Zero R] (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroTile (0 : Matrix (Fin M) (Fin N) R) t₁ t₂ bi bj :=
  tileAt_zero t₁ t₂ bi bj

/-- Transposition preserves the zero-tile predicate with swapped tile shape and coordinates. -/
theorem isZeroTile_transpose_iff [Zero R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bj : Fin (ceilDiv N t₂)) (bi : Fin (ceilDiv M t₁)) :
    IsZeroTile Wᵀ t₂ t₁ bj bi ↔ IsZeroTile W t₁ t₂ bi bj := by
  simp only [IsZeroTile, tileAt_transpose, Matrix.transpose_eq_zero]

/-- Number of non-zero entries in tile `(bi, bj)` of `W` (`main.tex:483, 616`). -/
def tileNnz [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) : ℕ :=
  (Finset.univ.filter fun p : Fin t₁ × Fin t₂ => tileAt W t₁ t₂ bi bj p.1 p.2 ≠ 0).card

/-- A tile has zero non-zero entries iff it is a zero tile. -/
theorem tileNnz_eq_zero_iff [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileNnz W t₁ t₂ bi bj = 0 ↔ IsZeroTile W t₁ t₂ bi bj := by
  unfold tileNnz IsZeroTile
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext r c
    have hrc := h (Finset.mem_univ (r, c))
    rw [Matrix.zero_apply]
    simpa only [not_not] using hrc
  · intro h p _
    simp only [not_not]
    exact congr_fun (congr_fun h p.1) p.2

/-- The number of non-zeros in a `t₁ × t₂` tile is at most `t₁ * t₂`. -/
theorem tileNnz_le_mul [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileNnz W t₁ t₂ bi bj ≤ t₁ * t₂ := by
  calc tileNnz W t₁ t₂ bi bj
      ≤ (Finset.univ : Finset (Fin t₁ × Fin t₂)).card := Finset.card_filter_le _ _
    _ = t₁ * t₂ := by simp [Fintype.card_prod]

/-- Cardinality formula for `tileNnz`. -/
theorem tileNnz_eq_card_filter [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileNnz W t₁ t₂ bi bj =
      (Finset.univ.filter fun p : Fin t₁ × Fin t₂ => tileAt W t₁ t₂ bi bj p.1 p.2 ≠ 0).card := by
  rfl

/-- Number of zero tiles in an `M × N` matrix `W` tiled with shape `t₁ × t₂`
(`main.tex:397, 506`). -/
def zeroTileCount [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
    IsZeroTile W t₁ t₂ b.1 b.2).card

/-- Cardinality formula for `zeroTileCount`. -/
theorem zeroTileCount_eq_card_filter [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    zeroTileCount W t₁ t₂ =
      (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
        IsZeroTile W t₁ t₂ b.1 b.2).card := by
  rfl

/-- Number of active (non-zero) tiles requiring ciphertext allocation and HE evaluation
(`main.tex:478-479, 624-625`). -/
def activeTileCount [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
    ¬ IsZeroTile W t₁ t₂ b.1 b.2).card

/-- Cardinality formula for `activeTileCount`. -/
theorem activeTileCount_eq_card_filter [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    activeTileCount W t₁ t₂ =
      (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
        ¬ IsZeroTile W t₁ t₂ b.1 b.2).card := by
  rfl

/-- Zero tiles and active tiles partition the total tile grid. -/
theorem zeroTileCount_add_activeTileCount [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    zeroTileCount W t₁ t₂ + activeTileCount W t₁ t₂ = totalTiles M N t₁ t₂ := by
  unfold zeroTileCount activeTileCount totalTiles
  rw [Finset.card_filter_add_card_filter_not]
  simp [Fintype.card_prod]

/-- The zero-tile count never exceeds the total number of tiles. -/
theorem zeroTileCount_le_totalTiles [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    zeroTileCount W t₁ t₂ ≤ totalTiles M N t₁ t₂ := by
  have h := zeroTileCount_add_activeTileCount W t₁ t₂
  omega

/-- All tiles of the zero matrix are zero tiles. -/
@[simp] theorem zeroTileCount_zero [Zero R] [DecidableEq R] (M N t₁ t₂ : ℕ) :
    zeroTileCount (0 : Matrix (Fin M) (Fin N) R) t₁ t₂ = totalTiles M N t₁ t₂ := by
  unfold zeroTileCount totalTiles
  simp [Fintype.card_prod]

/-- The zero matrix has zero active tiles. -/
@[simp] theorem activeTileCount_zero [Zero R] [DecidableEq R] (M N t₁ t₂ : ℕ) :
    activeTileCount (0 : Matrix (Fin M) (Fin N) R) t₁ t₂ = 0 := by
  have h := zeroTileCount_add_activeTileCount (0 : Matrix (Fin M) (Fin N) R) t₁ t₂
  rw [zeroTileCount_zero] at h
  omega

/-- Transposing a matrix swaps tile dimensions while preserving the exact number of zero tiles
(`main.tex:516`). -/
theorem zeroTileCount_transpose [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    zeroTileCount Wᵀ t₂ t₁ = zeroTileCount W t₁ t₂ := by
  unfold zeroTileCount
  refine Finset.card_bij (fun b _ => (b.2, b.1)) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (isZeroTile_transpose_iff W t₁ t₂ b.1 b.2).mp hb
  · intro b₁ _ b₂ _ h
    cases b₁; cases b₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro b hb
    refine ⟨(b.2, b.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (isZeroTile_transpose_iff W t₁ t₂ b.2 b.1).mpr hb

/-- Pointwise comparison of zero tiles yields monotonicity of `zeroTileCount`. -/
theorem zeroTileCount_le_of_imp [Zero R] [DecidableEq R]
    {W₁ W₂ : Matrix (Fin M) (Fin N) R} {t₁ t₂ : ℕ}
    (h : ∀ bi bj, IsZeroTile W₁ t₁ t₂ bi bj → IsZeroTile W₂ t₁ t₂ bi bj) :
    zeroTileCount W₁ t₁ t₂ ≤ zeroTileCount W₂ t₁ t₂ := by
  unfold zeroTileCount
  refine Finset.card_le_card fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact h b.1 b.2 hb

/-! ### Pruning Masks and Mask-Level Zero Tiles -/

/-- Apply a Boolean pruning mask entrywise to a weight matrix (`main.tex:455, 675`). -/
def applyMask [Zero R] (mask : Matrix (Fin M) (Fin N) Bool) (W : Matrix (Fin M) (Fin N) R) :
    Matrix (Fin M) (Fin N) R :=
  Matrix.of fun i j => if mask i j then W i j else 0

/-- Entry formula for `applyMask`. -/
theorem applyMask_apply [Zero R] (mask : Matrix (Fin M) (Fin N) Bool)
    (W : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    applyMask mask W i j = if mask i j then W i j else 0 := by
  rfl

/-- Applying the same mask twice is idempotent. -/
theorem applyMask_applyMask [Zero R] (mask : Matrix (Fin M) (Fin N) Bool)
    (W : Matrix (Fin M) (Fin N) R) :
    applyMask mask (applyMask mask W) = applyMask mask W := by
  ext i j
  simp only [applyMask_apply]
  cases mask i j <;> simp

/-- Binary support mask of a weight matrix (`true` at non-zero entries, `false` at zero entries,
matching `main.tex:517`). -/
def supportMask [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) :
    Matrix (Fin M) (Fin N) Bool :=
  Matrix.of fun i j => decide (W i j ≠ 0)

/-- Entry formula for `supportMask`. -/
theorem supportMask_apply [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R)
    (i : Fin M) (j : Fin N) :
    supportMask W i j = decide (W i j ≠ 0) := by
  rfl

/-- Applying a matrix's own support mask leaves the matrix unchanged. -/
theorem applyMask_supportMask [Zero R] [DecidableEq R] (W : Matrix (Fin M) (Fin N) R) :
    applyMask (supportMask W) W = W := by
  ext i j
  simp only [applyMask_apply, supportMask_apply]
  by_cases h : W i j = 0 <;> simp [h]

/-- A tile `(bi, bj)` of a Boolean pruning mask is a *zero mask tile* iff every in-bounds entry
in that tile is masked out (`false`). -/
@[expose] def IsZeroMaskTile (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) : Prop :=
  ∀ (r : Fin t₁) (c : Fin t₂) (hr : bi.val * t₁ + r.val < M) (hc : bj.val * t₂ + c.val < N),
    mask ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ = false

/-- Decidability of `IsZeroMaskTile`. -/
instance instDecidableIsZeroMaskTile (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    Decidable (IsZeroMaskTile mask t₁ t₂ bi bj) :=
  inferInstanceAs (Decidable (∀ (r : Fin t₁) (c : Fin t₂) (hr : bi.val * t₁ + r.val < M)
    (hc : bj.val * t₂ + c.val < N),
    mask ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ = false))

/-- Entrywise characterization of `IsZeroMaskTile`. -/
theorem isZeroMaskTile_iff_forall (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroMaskTile mask t₁ t₂ bi bj ↔
      ∀ (r : Fin t₁) (c : Fin t₂) (hr : bi.val * t₁ + r.val < M) (hc : bj.val * t₂ + c.val < N),
        mask ⟨bi.val * t₁ + r.val, hr⟩ ⟨bj.val * t₂ + c.val, hc⟩ = false := by
  rfl

/-- Number of active (`true`) entries of a Boolean mask inside tile `(bi, bj)`. -/
def tileMaskNnz (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) : ℕ :=
  (Finset.univ.filter fun p : Fin t₁ × Fin t₂ =>
    if h : bi.val * t₁ + p.1.val < M ∧ bj.val * t₂ + p.2.val < N then
      mask ⟨bi.val * t₁ + p.1.val, h.1⟩ ⟨bj.val * t₂ + p.2.val, h.2⟩ = true
    else False).card

/-- A mask tile has zero active entries iff it is a zero mask tile. -/
theorem tileMaskNnz_eq_zero_iff (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileMaskNnz mask t₁ t₂ bi bj = 0 ↔ IsZeroMaskTile mask t₁ t₂ bi bj := by
  unfold tileMaskNnz IsZeroMaskTile
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h r c hr hc
    have hrc := h (Finset.mem_univ (r, c))
    rw [dite_eq_left_of_eq_true (eq_true ⟨hr, hc⟩)] at hrc
    exact Bool.eq_false_iff.mpr hrc
  · intro h p _
    by_cases hlt : bi.val * t₁ + p.1.val < M ∧ bj.val * t₂ + p.2.val < N
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact Bool.eq_false_iff.mp (h p.1 p.2 hlt.1 hlt.2)
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      exact id

/-- Number of zero tiles in a Boolean pruning mask. -/
def zeroMaskTileCount (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
    IsZeroMaskTile mask t₁ t₂ b.1 b.2).card

/-- Cardinality formula for `zeroMaskTileCount`. -/
theorem zeroMaskTileCount_eq_card_filter (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ) :
    zeroMaskTileCount mask t₁ t₂ =
      (Finset.univ.filter fun b : Fin (ceilDiv M t₁) × Fin (ceilDiv N t₂) =>
        IsZeroMaskTile mask t₁ t₂ b.1 b.2).card := by
  rfl

/-- Cardinality formula for `tileMaskNnz`. -/
theorem tileMaskNnz_eq_card_filter (mask : Matrix (Fin M) (Fin N) Bool) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileMaskNnz mask t₁ t₂ bi bj =
      (Finset.univ.filter fun p : Fin t₁ × Fin t₂ =>
        if h : bi.val * t₁ + p.1.val < M ∧ bj.val * t₂ + p.2.val < N then
          mask ⟨bi.val * t₁ + p.1.val, h.1⟩ ⟨bj.val * t₂ + p.2.val, h.2⟩ = true
        else False).card := by
  rfl

/-- A zero tile in `mask` forces a zero tile in `applyMask mask W` for any weights `W` (including
after retraining under the mask, `main.tex:675`). -/
theorem isZeroTile_applyMask_of_isZeroMaskTile [Zero R] (mask : Matrix (Fin M) (Fin N) Bool)
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂))
    (h : IsZeroMaskTile mask t₁ t₂ bi bj) :
    IsZeroTile (applyMask mask W) t₁ t₂ bi bj := by
  rw [isZeroTile_iff_forall]
  intro r c hr hc
  rw [applyMask_apply, h r c hr hc]
  rfl

/-- Applying `mask` guarantees at least as many zero tiles as `mask` itself has. -/
theorem zeroMaskTileCount_le_zeroTileCount_applyMask [Zero R] [DecidableEq R]
    (mask : Matrix (Fin M) (Fin N) Bool) (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    zeroMaskTileCount mask t₁ t₂ ≤ zeroTileCount (applyMask mask W) t₁ t₂ := by
  unfold zeroMaskTileCount zeroTileCount
  refine Finset.card_le_card fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact isZeroTile_applyMask_of_isZeroMaskTile mask W t₁ t₂ b.1 b.2 hb

/-- Zero-mask tiles of `supportMask W` coincide identically with zero tiles of `W`. -/
theorem isZeroMaskTile_supportMask_iff [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    IsZeroMaskTile (supportMask W) t₁ t₂ bi bj ↔ IsZeroTile W t₁ t₂ bi bj := by
  rw [isZeroTile_iff_forall]
  constructor
  · intro h r c hr hc
    have hrc := h r c hr hc
    simp only [supportMask_apply, decide_eq_false_iff_not, not_not] at hrc
    exact hrc
  · intro h r c hr hc
    simp only [supportMask_apply, decide_eq_false_iff_not, not_not]
    exact h r c hr hc

/-- `supportMask W` has the exact same number of zero tiles as `W`. -/
theorem zeroMaskTileCount_supportMask [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ) :
    zeroMaskTileCount (supportMask W) t₁ t₂ = zeroTileCount W t₁ t₂ := by
  unfold zeroMaskTileCount zeroTileCount
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isZeroMaskTile_supportMask_iff W t₁ t₂ b.1 b.2

/-- Non-zero counts of `supportMask W` coincide with `tileNnz W`. -/
theorem tileMaskNnz_supportMask [Zero R] [DecidableEq R]
    (W : Matrix (Fin M) (Fin N) R) (t₁ t₂ : ℕ)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) :
    tileMaskNnz (supportMask W) t₁ t₂ bi bj = tileNnz W t₁ t₂ bi bj := by
  unfold tileMaskNnz tileNnz
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hlt : bi.val * t₁ + p.1.val < M ∧ bj.val * t₂ + p.2.val < N
  · rw [dite_eq_left_of_eq_true (eq_true hlt), tileAt_apply_of_lt _ _ _ _ _ _ _ hlt.1 hlt.2,
      supportMask_apply, decide_eq_true_eq]
  · rw [dite_eq_right_of_eq_false (eq_false hlt), tileAt_apply_of_not_lt _ _ _ _ _ _ _ hlt]
    simp

end TileTensor

/-! ### Multi-Layer Fully Connected Neural Networks and Autoencoder Loss -/

section FCNetworks

/-- A multi-layer fully connected neural network with `L` layers and layer widths `dims 0, ...,
dims L` over a scalar type `R` (`main.tex:520-528, 578-589`). Layer `k` maps `Fin (dims k) → R`
to `Fin (dims (k + 1)) → R` via `v ↦ act k (W k *ᵥ v + b k)`. -/
@[ext] structure FCNetwork (R : Type*) (L : ℕ) (dims : Fin (L + 1) → ℕ) where
  /-- Weight matrix of layer `k`, with rows indexed by output neurons `dims (k + 1)` and columns
  indexed by input neurons `dims k` (matching `W_{AB}` and `W_{BC}ᵀ` in `main.tex:523`). -/
  weights : ∀ k : Fin L, Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) R
  /-- Bias vector of layer `k` (`main.tex:453`). -/
  biases : ∀ k : Fin L, Fin (dims k.succ) → R
  /-- Elementwise activation function applied after layer `k` (e.g. `squareAct`,
  `main.tex:579, 865`). -/
  activations : Fin L → (R → R)

/-- HE-friendly square activation `x ↦ x ^ 2` used in the non-interactive autoencoders of
`main.tex:579, 865`. -/
def squareAct {R : Type*} [Monoid R] (x : R) : R :=
  x ^ 2

/-- Evaluation of `squareAct`. -/
theorem squareAct_apply {R : Type*} [Monoid R] (x : R) : squareAct x = x ^ 2 := by
  rfl

/-- Evaluate a single fully connected layer with weight matrix `W`, bias `b`, and elementwise
activation `act`. -/
def evalLayer {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) R) (b : Fin m → R) (act : R → R) (x : Fin n → R) : Fin m → R :=
  fun i => act ((W *ᵥ x) i + b i)

/-- Entrywise formula for `evalLayer`. -/
theorem evalLayer_apply {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) R) (b : Fin m → R) (act : R → R) (x : Fin n → R) (i : Fin m) :
    evalLayer W b act x i = act ((W *ᵥ x) i + b i) := by
  rfl

/-- Evaluate the first `k` layers (`k ≤ L`) of an `L`-layer fully connected network. -/
def evalNetPrefix {R : Type*} [NonUnitalNonAssocSemiring R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) :
    (k : ℕ) → (hk : k ≤ L) → (Fin (dims 0) → R) → (Fin (dims ⟨k, Nat.lt_succ_of_le hk⟩) → R)
  | 0, _, x => x
  | k + 1, hk, x =>
    let prev := evalNetPrefix net k (Nat.le_of_succ_le hk) x
    let idx : Fin L := ⟨k, hk⟩
    evalLayer (net.weights idx) (net.biases idx) (net.activations idx) prev

/-- Zero-layer prefix evaluation is the identity. -/
@[simp] theorem evalNetPrefix_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    {L : ℕ} {dims : Fin (L + 1) → ℕ} (net : FCNetwork R L dims) (x : Fin (dims 0) → R) :
    evalNetPrefix net 0 (Nat.zero_le L) x = x := by rfl

/-- Recursive step equation for `evalNetPrefix`. -/
theorem evalNetPrefix_succ {R : Type*} [NonUnitalNonAssocSemiring R]
    {L : ℕ} {dims : Fin (L + 1) → ℕ} (net : FCNetwork R L dims)
    {k : ℕ} (hk : k + 1 ≤ L) (x : Fin (dims 0) → R) :
    evalNetPrefix net (k + 1) hk x =
      evalLayer (net.weights ⟨k, hk⟩) (net.biases ⟨k, hk⟩) (net.activations ⟨k, hk⟩)
        (evalNetPrefix net k (Nat.le_of_succ_le hk) x) := by rfl

/-- Full forward-pass inference of an `L`-layer fully connected neural network (`main.tex:520-528`).
-/
def evalNet {R : Type*} [NonUnitalNonAssocSemiring R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (x : Fin (dims 0) → R) : Fin (dims (Fin.last L)) → R :=
  evalNetPrefix net L le_rfl x

/-- Equation relating `evalNet` to `evalNetPrefix`. -/
theorem evalNet_eq_prefix {R : Type*} [NonUnitalNonAssocSemiring R]
    {L : ℕ} {dims : Fin (L + 1) → ℕ} (net : FCNetwork R L dims) (x : Fin (dims 0) → R) :
    evalNet net x = evalNetPrefix net L le_rfl x := by rfl

/-- Total number of scalar weights across all layers of an `FCNetwork`. -/
def networkTotalWeights {L : ℕ} (dims : Fin (L + 1) → ℕ) : ℕ :=
  ∑ k : Fin L, dims k.succ * dims k.castSucc

/-- Explicit formula for `networkTotalWeights`. -/
theorem networkTotalWeights_eq {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    networkTotalWeights dims = ∑ k : Fin L, dims k.succ * dims k.castSucc := by
  rfl

/-- Total number of `t₁ × t₂` tiles across all layers of an `FCNetwork`. -/
def networkTotalTiles {L : ℕ} (dims : Fin (L + 1) → ℕ) (t₁ t₂ : ℕ) : ℕ :=
  ∑ k : Fin L, totalTiles (dims k.succ) (dims k.castSucc) t₁ t₂

/-- Explicit formula for `networkTotalTiles`. -/
theorem networkTotalTiles_eq {L : ℕ} (dims : Fin (L + 1) → ℕ) (t₁ t₂ : ℕ) :
    networkTotalTiles dims t₁ t₂ =
      ∑ k : Fin L, totalTiles (dims k.succ) (dims k.castSucc) t₁ t₂ := by
  rfl

/-- Total number of zero tiles across all weight matrices of an `FCNetwork`. -/
def networkZeroTileCount {R : Type*} [Zero R] [DecidableEq R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (t₁ t₂ : ℕ) : ℕ :=
  ∑ k : Fin L, zeroTileCount (net.weights k) t₁ t₂

/-- Explicit formula for `networkZeroTileCount`. -/
theorem networkZeroTileCount_eq {R : Type*} [Zero R] [DecidableEq R]
    {L : ℕ} {dims : Fin (L + 1) → ℕ} (net : FCNetwork R L dims) (t₁ t₂ : ℕ) :
    networkZeroTileCount net t₁ t₂ = ∑ k : Fin L, zeroTileCount (net.weights k) t₁ t₂ := by rfl

/-- Total network zero-tile count never exceeds total network tiles. -/
theorem networkZeroTileCount_le_totalTiles {R : Type*} [Zero R] [DecidableEq R]
    {L : ℕ} {dims : Fin (L + 1) → ℕ} (net : FCNetwork R L dims) (t₁ t₂ : ℕ) :
    networkZeroTileCount net t₁ t₂ ≤ networkTotalTiles dims t₁ t₂ :=
  Finset.sum_le_sum fun k _ => zeroTileCount_le_totalTiles (net.weights k) t₁ t₂

/-- Mean-square error (MSE) reconstruction loss between two `d`-dimensional vectors
(`main.tex:601`). Guard `0 < d` in theorems to prevent totalized division by zero. -/
noncomputable def mseLoss {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (x i - y i) ^ 2) / (d : ℝ)

/-- Defining formula for `mseLoss`. -/
theorem mseLoss_eq {d : ℕ} (x y : Fin d → ℝ) :
    mseLoss x y = (∑ i : Fin d, (x i - y i) ^ 2) / (d : ℝ) := by
  rfl

/-- MSE loss is always nonnegative. -/
theorem mseLoss_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ mseLoss x y := by
  unfold mseLoss
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg d)

/-- MSE loss vanishes on identical vectors. -/
@[simp] theorem mseLoss_self {d : ℕ} (x : Fin d → ℝ) : mseLoss x x = 0 := by
  simp [mseLoss]

/-- MSE loss is symmetric. -/
theorem mseLoss_comm {d : ℕ} (x y : Fin d → ℝ) : mseLoss x y = mseLoss y x := by
  unfold mseLoss
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- MSE loss is invariant under simultaneously permuting coordinates of both vectors
(`main.tex:528, 601`). -/
theorem mseLoss_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x y : Fin d → ℝ) :
    mseLoss (x ∘ σ) (y ∘ σ) = mseLoss x y := by
  unfold mseLoss
  congr 1
  exact Equiv.sum_comp σ (fun i => (x i - y i) ^ 2)

end FCNetworks

end Papers.arxiv_2207_03384
