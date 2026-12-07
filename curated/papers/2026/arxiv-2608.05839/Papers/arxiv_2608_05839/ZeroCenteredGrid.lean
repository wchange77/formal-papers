module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Zero-Centered Grid Indexing, Spatial Domain, and Modular Torus Identification

Formalization of the grid indexing and domain foundations from Section 2 ("Discrete U-Net") of
Alexander Auras, Martin Burger, Samira Kabri, Michael Moeller, and Michael Schopf-Kuester,
*A neural operator view on U-Nets for inverse imaging problems* (`arXiv:2608.05839v1`):

1. **Zero-centered index sets**: `centeredIndexFinset n` ($[n] := \{-\lfloor n/2 \rfloor, \dots,
   \lceil n/2 \rceil - 1\}$) and `centeredBoxFinset n` ($[n]^2$), cardinalities, monotonicity, and
   $a \in [n] \iff -1/2 \le a/n < 1/2$ for $n > 0$.
2. **Euclidean grid points and spatial domain**: `gridPoint n j` ($j/n \in \mathbb{R}^2$),
   `omegaSet` ($\Omega = (-0.5, 0.5)^2$), `omegaHalfOpenSet`, `closedOmegaSet`, `omegaOpen`, and
   `sampleGrid`.
3. **Modular torus equivalence**: `centeredEquivZMod n` and `centeredBoxEquivZMod n` identifying
   $[n] \simeq \mathbb{Z}/n\mathbb{Z}$ and $[n]^2 \simeq (\mathbb{Z}/n\mathbb{Z})^2$, with
   `toZModGrid`, `ofZModGrid`, and sum-conversion lemmas.

## Main declarations

* `Papers.arxiv_2608_05839.centeredIndexFinset`, `Papers.arxiv_2608_05839.centeredBoxFinset`,
  `Papers.arxiv_2608_05839.card_centeredIndexFinset`,
  `Papers.arxiv_2608_05839.card_centeredBoxFinset`,
  `Papers.arxiv_2608_05839.mem_centeredIndexFinset_iff_div_mem_Ico`
* `Papers.arxiv_2608_05839.gridPoint`, `Papers.arxiv_2608_05839.omegaSet`,
  `Papers.arxiv_2608_05839.omegaOpen`, `Papers.arxiv_2608_05839.closedOmegaSet`,
  `Papers.arxiv_2608_05839.interior_closedOmegaSet`, `Papers.arxiv_2608_05839.sampleGrid`
* `Papers.arxiv_2608_05839.centeredEquivZMod`, `Papers.arxiv_2608_05839.centeredBoxEquivZMod`,
  `Papers.arxiv_2608_05839.toZModGrid`, `Papers.arxiv_2608_05839.ofZModGrid`,
  `Papers.arxiv_2608_05839.sum_centeredBoxFinset_eq_sum_zmod`,
  `Papers.arxiv_2608_05839.sum_zmod_prod_eq_sum_centeredBoxFinset`

## Source correspondence

* `main.tex` (Section 2):
  - Zero-centered index set $[n]$: `centeredIndexFinset`, `centeredBoxFinset`.
  - Equidistant grid sampling $u^n = (u(i/n))_{i \in [n]^2}$ on $\Omega = (-0.5, 0.5)^2$:
    `gridPoint`, `omegaSet`, `omegaOpen`, `sampleGrid`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_05839

/-! ### 1. Zero-Centered Index Sets `[n]` and `[n]^2` -/

section CenteredIndex

/-- The zero-centered index finset $[n] := \{-\lfloor n/2 \rfloor, \dots, \lceil n/2 \rceil - 1\}$
of cardinality $n$. -/
def centeredIndexFinset (n : ℕ) : Finset ℤ :=
  Finset.Ico (-((n / 2 : ℕ) : ℤ)) (((n + 1) / 2 : ℕ) : ℤ)

/-- The two-dimensional zero-centered grid index finset $[n]^2 = [n] \times [n]$. -/
def centeredBoxFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  centeredIndexFinset n ×ˢ centeredIndexFinset n
theorem centeredIndexFinset_def (n : ℕ) :
    centeredIndexFinset n = Finset.Ico (-((n / 2 : ℕ) : ℤ)) (((n + 1) / 2 : ℕ) : ℤ) := by rfl
theorem centeredBoxFinset_def (n : ℕ) :
    centeredBoxFinset n = centeredIndexFinset n ×ˢ centeredIndexFinset n := by rfl
@[simp, grind =] theorem mem_centeredIndexFinset (n : ℕ) (a : ℤ) :
    a ∈ centeredIndexFinset n ↔ -((n / 2 : ℕ) : ℤ) ≤ a ∧ a < (((n + 1) / 2 : ℕ) : ℤ) :=
  Finset.mem_Ico
@[simp, grind =] theorem mem_centeredBoxFinset (n : ℕ) (j : ℤ × ℤ) :
    j ∈ centeredBoxFinset n ↔ j.1 ∈ centeredIndexFinset n ∧ j.2 ∈ centeredIndexFinset n :=
  Finset.mem_product

@[simp] theorem centeredIndexFinset_zero : centeredIndexFinset 0 = ∅ := by ext a; simp
@[simp] theorem centeredBoxFinset_zero : centeredBoxFinset 0 = ∅ := by ext j; simp

/-- The zero-centered index finset `[n]` has cardinality `n`. -/
@[simp] theorem card_centeredIndexFinset (n : ℕ) : (centeredIndexFinset n).card = n := by
  rw [centeredIndexFinset_def, Int.card_Ico]; omega

/-- The two-dimensional zero-centered grid `[n]^2` has cardinality `n ^ 2`. -/
@[simp] theorem card_centeredBoxFinset (n : ℕ) : (centeredBoxFinset n).card = n ^ 2 := by
  rw [centeredBoxFinset_def, Finset.card_product, card_centeredIndexFinset, sq]

/-- The origin `0` belongs to `centeredIndexFinset n` whenever `0 < n`. -/
theorem zero_mem_centeredIndexFinset {n : ℕ} (hn : 0 < n) :
    (0 : ℤ) ∈ centeredIndexFinset n := by rw [mem_centeredIndexFinset]; omega

/-- The origin `(0, 0)` belongs to `centeredBoxFinset n` whenever `0 < n`. -/
theorem zero_mem_centeredBoxFinset {n : ℕ} (hn : 0 < n) :
    ((0 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset n :=
  (mem_centeredBoxFinset n _).mpr ⟨zero_mem_centeredIndexFinset hn, zero_mem_centeredIndexFinset hn⟩

/-- Zero-centered index sets are monotone with respect to resolution. -/
theorem centeredIndexFinset_mono {m n : ℕ} (hmn : m ≤ n) :
    centeredIndexFinset m ⊆ centeredIndexFinset n := by
  intro a ha; rw [mem_centeredIndexFinset] at ha ⊢; omega

/-- Two-dimensional zero-centered boxes are monotone with respect to resolution. -/
theorem centeredBoxFinset_mono {m n : ℕ} (hmn : m ≤ n) :
    centeredBoxFinset m ⊆ centeredBoxFinset n :=
  Finset.product_subset_product (centeredIndexFinset_mono hmn) (centeredIndexFinset_mono hmn)

/-- For `n > 0`, an integer `a` lies in `[n]` if and only if `a / n ∈ [-1/2, 1/2)`. -/
theorem mem_centeredIndexFinset_iff_div_mem_Ico {n : ℕ} (hn : 0 < n) {a : ℤ} :
    a ∈ centeredIndexFinset n ↔ (-1 / 2 : ℝ) ≤ (a : ℝ) / n ∧ (a : ℝ) / n < 1 / 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mem_centeredIndexFinset, le_div_iff₀ hnR, div_lt_iff₀ hnR]
  have hlo : -((n / 2 : ℕ) : ℤ) ≤ a ↔ (-1 / 2 : ℝ) * (n : ℝ) ≤ (a : ℝ) := by
    have hmul : (-(n : ℝ)) ≤ 2 * (a : ℝ) ↔ (-1 / 2 : ℝ) * (n : ℝ) ≤ (a : ℝ) := by
      constructor <;> intro h <;> linarith
    have hint : -((n / 2 : ℕ) : ℤ) ≤ a ↔ -(n : ℤ) ≤ 2 * a := by omega
    rw [hint, ← hmul]; exact_mod_cast Iff.rfl
  have hhi : a < (((n + 1) / 2 : ℕ) : ℤ) ↔ (a : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by
    have hmul : 2 * (a : ℝ) < (n : ℝ) ↔ (a : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by
      constructor <;> intro h <;> linarith
    have hint : a < (((n + 1) / 2 : ℕ) : ℤ) ↔ 2 * a < (n : ℤ) := by omega
    rw [hint, ← hmul]; exact_mod_cast Iff.rfl
  exact and_congr hlo hhi

/-- Every `a ∈ centeredIndexFinset n` satisfies `-(n / 2) ≤ a ≤ (n - 1) / 2`. -/
theorem neg_half_le_and_le_half_pred_of_mem_centeredIndexFinset {n : ℕ} {a : ℤ}
    (ha : a ∈ centeredIndexFinset n) :
    -(n : ℝ) / 2 ≤ (a : ℝ) ∧ (a : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
  rw [mem_centeredIndexFinset] at ha
  have h1 : -(n : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (show -(n : ℤ) ≤ 2 * a by omega)
  have h2 : 2 * (a : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * a ≤ ((n - 1 : ℕ) : ℤ) by omega)
  exact ⟨by linarith, by linarith⟩

/-- Every `a ∈ centeredIndexFinset n` satisfies `|(a : ℝ)| ≤ n / 2`. -/
theorem abs_cast_le_half_of_mem_centeredIndexFinset {n : ℕ} {a : ℤ}
    (ha : a ∈ centeredIndexFinset n) : |(a : ℝ)| ≤ (n : ℝ) / 2 := by
  rw [mem_centeredIndexFinset] at ha
  have h1 : -(n : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (show -(n : ℤ) ≤ 2 * a by omega)
  have h2 : 2 * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * a ≤ (n : ℤ) by omega)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every `a ∈ centeredIndexFinset n` satisfies `|(a : ℝ) / n| ≤ 1 / 2`. -/
theorem abs_div_le_half_of_mem_centeredIndexFinset {n : ℕ} {a : ℤ}
    (ha : a ∈ centeredIndexFinset n) : |(a : ℝ) / n| ≤ 1 / 2 := by
  by_cases hn : n = 0
  · subst hn; simp at ha
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hnR]
    linarith [abs_cast_le_half_of_mem_centeredIndexFinset ha]

/-- Integer absolute value bound `2 * a.natAbs ≤ n` for `a ∈ centeredIndexFinset n`. -/
theorem two_mul_natAbs_le_of_mem_centeredIndexFinset {n : ℕ} {a : ℤ}
    (ha : a ∈ centeredIndexFinset n) : 2 * a.natAbs ≤ n := by
  rw [mem_centeredIndexFinset] at ha; omega

/-- Distinct elements of `centeredIndexFinset n` differ by strictly less than `n`. -/
theorem natAbs_sub_lt_of_mem_centeredIndexFinset {n : ℕ} {a b : ℤ}
    (ha : a ∈ centeredIndexFinset n) (hb : b ∈ centeredIndexFinset n) :
    (a - b).natAbs < n := by
  rw [mem_centeredIndexFinset] at ha hb; omega

end CenteredIndex

/-! ### 2. Euclidean Grid Points and Spatial Domain $\Omega = (-0.5, 0.5)^2$ -/

section GridAndDomain

/-- The canonical spatial grid point $j / n \in \mathbb{R}^2$ associated with index
$j \in \mathbb{Z}^2$ and resolution $n \in \mathbb{N}$ (totalized to $0$ when $n = 0$). -/
noncomputable def gridPoint (n : ℕ) (j : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((j.1 : ℝ) / n), ((j.2 : ℝ) / n)]
theorem gridPoint_def (n : ℕ) (j : ℤ × ℤ) :
    gridPoint n j = WithLp.toLp 2 ![((j.1 : ℝ) / n), ((j.2 : ℝ) / n)] := by rfl
@[simp, grind =] theorem gridPoint_apply_zero (n : ℕ) (j : ℤ × ℤ) :
    gridPoint n j 0 = (j.1 : ℝ) / n := by rfl
@[simp, grind =] theorem gridPoint_apply_one (n : ℕ) (j : ℤ × ℤ) :
    gridPoint n j 1 = (j.2 : ℝ) / n := by rfl
@[simp] theorem gridPoint_zero_index (n : ℕ) : gridPoint n (0, 0) = 0 := by
  ext k; fin_cases k <;> simp

/-- Additivity of `gridPoint` in the integer grid index. -/
theorem gridPoint_add (n : ℕ) (i j : ℤ × ℤ) :
    gridPoint n (i + j) = gridPoint n i + gridPoint n j := by
  ext k; fin_cases k <;> simp [add_div]

/-- Subtractivity of `gridPoint` in the integer grid index. -/
theorem gridPoint_sub (n : ℕ) (i j : ℤ × ℤ) :
    gridPoint n (i - j) = gridPoint n i - gridPoint n j := by
  ext k; fin_cases k <;> simp [sub_div]

/-- Negation of the integer grid index negates `gridPoint`. -/
theorem gridPoint_neg (n : ℕ) (j : ℤ × ℤ) : gridPoint n (-j) = -gridPoint n j := by
  ext k; fin_cases k <;> simp [neg_div]

/-- Integer scalar multiplication on the grid index scales `gridPoint`. -/
theorem gridPoint_smul (n : ℕ) (c : ℤ) (j : ℤ × ℤ) :
    gridPoint n (c • j) = (c : ℝ) • gridPoint n j := by
  ext k; fin_cases k <;> simp [mul_div_assoc]

/-- Rescaling both index and resolution by a nonzero natural factor `l` preserves `gridPoint`. -/
theorem gridPoint_mul_left {l n : ℕ} (hl : l ≠ 0) (j : ℤ × ℤ) :
    gridPoint (l * n) ((l : ℤ) * j.1, (l : ℤ) * j.2) = gridPoint n j := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  ext k; fin_cases k <;> simp [mul_div_mul_left _ _ hlR]

/-- Shifting a grid index by `(z.1 * n, z.2 * n)` translates `gridPoint n j` by `(z.1, z.2)`. -/
theorem gridPoint_add_mul_period {n : ℕ} (hn : n ≠ 0) (j z : ℤ × ℤ) :
    gridPoint n (j.1 + z.1 * n, j.2 + z.2 * n) =
      gridPoint n j + WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext k; fin_cases k <;> simp [add_div, mul_div_cancel_right₀ _ hnR]

/-- Squared Euclidean norm of `gridPoint n j`. -/
theorem norm_sq_gridPoint (n : ℕ) (j : ℤ × ℤ) :
    ‖gridPoint n j‖ ^ 2 = ((j.1 : ℝ) / n) ^ 2 + ((j.2 : ℝ) / n) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- For `n > 0`, `gridPoint n` is injective in the integer index. -/
theorem gridPoint_eq_iff {n : ℕ} (hn : 0 < n) {i j : ℤ × ℤ} :
    gridPoint n i = gridPoint n j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 : (i.1 : ℝ) / n = (j.1 : ℝ) / n := by
    simpa [gridPoint_apply_zero] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 : (i.2 : ℝ) / n = (j.2 : ℝ) / n := by
    simpa [gridPoint_apply_one] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  have hfst : i.1 = j.1 := Int.cast_injective <| by field_simp at h0; exact h0
  have hsnd : i.2 = j.2 := Int.cast_injective <| by field_simp at h1; exact h1
  exact Prod.ext hfst hsnd

/-- The open spatial domain $\Omega = (-0.5, 0.5)^2 \subseteq \mathbb{R}^2$. -/
def omegaSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}
/-- The half-open spatial box $[-0.5, 0.5)^2 \subseteq \mathbb{R}^2$ matching $[n]^2$. -/
def omegaHalfOpenSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)}
/-- The closed spatial box $[-0.5, 0.5]^2 \subseteq \mathbb{R}^2$. -/
def closedOmegaSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
theorem omegaSet_def :
    omegaSet = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)} := by rfl
theorem omegaHalfOpenSet_def :
    omegaHalfOpenSet = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)} := by rfl
theorem closedOmegaSet_def :
    closedOmegaSet = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by rfl
@[simp, grind =] theorem mem_omegaSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ omegaSet ↔ x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
  Iff.rfl
@[simp, grind =] theorem mem_omegaHalfOpenSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ omegaHalfOpenSet ↔
      x 0 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) :=
  Iff.rfl
@[simp, grind =] theorem mem_closedOmegaSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedOmegaSet ↔
      x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  Iff.rfl
theorem omegaSet_subset_omegaHalfOpenSet : omegaSet ⊆ omegaHalfOpenSet :=
  fun _ hx ↦ ⟨Set.Ioo_subset_Ico_self hx.1, Set.Ioo_subset_Ico_self hx.2⟩
theorem omegaHalfOpenSet_subset_closedOmegaSet : omegaHalfOpenSet ⊆ closedOmegaSet :=
  fun _ hx ↦ ⟨Set.Ico_subset_Icc_self hx.1, Set.Ico_subset_Icc_self hx.2⟩
theorem omegaSet_subset_closedOmegaSet : omegaSet ⊆ closedOmegaSet :=
  omegaSet_subset_omegaHalfOpenSet.trans omegaHalfOpenSet_subset_closedOmegaSet

/-- The spatial domain `Ω = (-0.5, 0.5)^2` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_omegaSet : IsOpen omegaSet :=
  IsOpen.inter ((isOpen_Ioo).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    ((isOpen_Ioo).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- The closed spatial box `[-0.5, 0.5]^2` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_closedOmegaSet : IsClosed closedOmegaSet :=
  IsClosed.inter ((isClosed_Icc).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    ((isClosed_Icc).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma abs_coord_lt_half_of_ball_subset {x : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball x ε ⊆ closedOmegaSet) (k : Fin 2) :
    x k ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  let δ : ℝ := ε / 2
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single k δ)
  have hnorm : ‖v‖ < ε := by
    have hvsq : ‖v‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases k <;> simp [v, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hle : ‖v‖ ≤ δ := le_of_sq_le_sq hvsq.le (by positivity)
    have hδlt : δ < ε := half_lt_self hε
    linarith
  have hp : x + v ∈ closedOmegaSet :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hnorm)
  have hm : x - v ∈ closedOmegaSet :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm)
  have hp_k : (x + v) k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    fin_cases k <;> [exact (mem_closedOmegaSet.mp hp).1; exact (mem_closedOmegaSet.mp hp).2]
  have hm_k : (x - v) k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    fin_cases k <;> [exact (mem_closedOmegaSet.mp hm).1; exact (mem_closedOmegaSet.mp hm).2]
  have hvk : v k = δ := by simp [v]
  have hp_val : x k + δ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by simpa [PiLp.add_apply, hvk] using hp_k
  have hm_val : x k - δ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by simpa [PiLp.sub_apply, hvk] using hm_k
  have hδ : 0 < δ := half_pos hε
  exact ⟨by linarith [hm_val.1], by linarith [hp_val.2]⟩

/-- The topological interior of `[-0.5, 0.5]^2` is `(-0.5, 0.5)^2`. -/
theorem interior_closedOmegaSet : interior closedOmegaSet = omegaSet := by
  refine Set.Subset.antisymm ?_ (interior_maximal omegaSet_subset_closedOmegaSet isOpen_omegaSet)
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball x ε ⊆ closedOmegaSet := hball.trans interior_subset
  exact ⟨abs_coord_lt_half_of_ball_subset hε hsub 0, abs_coord_lt_half_of_ball_subset hε hsub 1⟩

/-- The open spatial domain $\Omega = (-0.5, 0.5)^2$ bundled as an open set. -/
def omegaOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨omegaSet, isOpen_omegaSet⟩

@[simp] theorem coe_omegaOpen : (omegaOpen : Set (EuclideanSpace ℝ (Fin 2))) = omegaSet := by rfl
@[simp] theorem mem_omegaOpen {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ omegaOpen ↔ x ∈ omegaSet := Iff.rfl

/-- For `n > 0`, `gridPoint n j ∈ [-0.5, 0.5)^2` if and only if `j ∈ centeredBoxFinset n`. -/
theorem gridPoint_mem_omegaHalfOpenSet_iff {n : ℕ} (hn : 0 < n) {j : ℤ × ℤ} :
    gridPoint n j ∈ omegaHalfOpenSet ↔ j ∈ centeredBoxFinset n := by
  rw [mem_omegaHalfOpenSet, mem_centeredBoxFinset, mem_centeredIndexFinset_iff_div_mem_Ico hn,
    mem_centeredIndexFinset_iff_div_mem_Ico hn]
  rfl

/-- Every index `j ∈ centeredBoxFinset n` maps into `[-0.5, 0.5]^2`. -/
theorem gridPoint_mem_closedOmegaSet_of_mem_centeredBoxFinset {n : ℕ} {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset n) : gridPoint n j ∈ closedOmegaSet := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hj
  · exact omegaHalfOpenSet_subset_closedOmegaSet ((gridPoint_mem_omegaHalfOpenSet_iff hn).mpr hj)

/-- Sampling `u : EuclideanSpace ℝ (Fin 2) → α` on the grid of resolution `n`. -/
noncomputable def sampleGrid {α : Type*} (u : EuclideanSpace ℝ (Fin 2) → α) (n : ℕ) :
    (ℤ × ℤ) → α := fun j ↦ u (gridPoint n j)
theorem sampleGrid_def {α : Type*} (u : EuclideanSpace ℝ (Fin 2) → α) (n : ℕ) :
    sampleGrid u n = fun j ↦ u (gridPoint n j) := by rfl
@[simp, grind =] theorem sampleGrid_apply {α : Type*} (u : EuclideanSpace ℝ (Fin 2) → α)
    (n : ℕ) (j : ℤ × ℤ) : sampleGrid u n j = u (gridPoint n j) := by rfl

end GridAndDomain

/-! ### 3. Canonical Equivalence Between `[n]`, `[n]^2`, and `ZMod n` -/

section ZModEquivalence

/-- Canonical equivalence between `{a : ℤ // a ∈ centeredIndexFinset n}` and `ZMod n` for
`[NeZero n]`. -/
def centeredEquivZMod (n : ℕ) [NeZero n] : {a : ℤ // a ∈ centeredIndexFinset n} ≃ ZMod n where
  toFun a := (a.1 : ZMod n)
  invFun z := ⟨if z.val < (n + 1) / 2 then (z.val : ℤ) else (z.val : ℤ) - n, by
    have hlt : z.val < n := ZMod.val_lt z
    rw [mem_centeredIndexFinset]
    split_ifs <;> omega⟩
  left_inv a := by
    apply Subtype.ext
    have hltz : (a.1 : ZMod n).val < n := ZMod.val_lt _
    have hmem : (if (a.1 : ZMod n).val < (n + 1) / 2 then ((a.1 : ZMod n).val : ℤ)
        else ((a.1 : ZMod n).val : ℤ) - n) ∈ centeredIndexFinset n := by
      rw [mem_centeredIndexFinset]; split_ifs <;> omega
    have hcast : ((if (a.1 : ZMod n).val < (n + 1) / 2 then ((a.1 : ZMod n).val : ℤ)
        else ((a.1 : ZMod n).val : ℤ) - n : ℤ) : ZMod n) = (a.1 : ZMod n) := by
      split_ifs
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_self, sub_zero]
    exact Int.eq_of_sub_eq_zero <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_eq_intCast_iff_dvd_sub a.1 _ n).1 hcast.symm)
      (natAbs_sub_lt_of_mem_centeredIndexFinset hmem a.2)
  right_inv z := by
    dsimp only
    split_ifs
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, sub_zero]

@[simp, grind =] theorem centeredEquivZMod_apply (n : ℕ) [NeZero n]
    (a : {a : ℤ // a ∈ centeredIndexFinset n}) : centeredEquivZMod n a = (a.1 : ZMod n) := by rfl

theorem centeredEquivZMod_symm_val (n : ℕ) [NeZero n] (z : ZMod n) :
    ((centeredEquivZMod n).symm z).1 =
      if z.val < (n + 1) / 2 then (z.val : ℤ) else (z.val : ℤ) - n := by
  rfl

@[simp] theorem intCast_centeredEquivZMod_symm_eq (n : ℕ) [NeZero n] (z : ZMod n) :
    (((centeredEquivZMod n).symm z).1 : ZMod n) = z := by
  rw [centeredEquivZMod_symm_val]
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

theorem centeredEquivZMod_symm_mem (n : ℕ) [NeZero n] (z : ZMod n) :
    ((centeredEquivZMod n).symm z).1 ∈ centeredIndexFinset n :=
  ((centeredEquivZMod n).symm z).2

/-- Unique-representative characterization of `(centeredEquivZMod n).symm z`. -/
theorem eq_centeredEquivZMod_symm_iff (n : ℕ) [NeZero n] {a : ℤ} {z : ZMod n} :
    a = ((centeredEquivZMod n).symm z).1 ↔ a ∈ centeredIndexFinset n ∧ (a : ZMod n) = z := by
  refine ⟨?_, fun ⟨ha, hz⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨centeredEquivZMod_symm_mem n z, intCast_centeredEquivZMod_symm_eq n z⟩
  · have hEq : (a : ZMod n) = (((centeredEquivZMod n).symm z).1 : ZMod n) :=
      hz.trans (intCast_centeredEquivZMod_symm_eq n z).symm
    exact Int.eq_of_sub_eq_zero <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ a n).1 hEq.symm)
      (natAbs_sub_lt_of_mem_centeredIndexFinset ha (centeredEquivZMod_symm_mem n z))

/-- Membership in `centeredIndexFinset n` characterizes fixed points of the modular round-trip. -/
theorem mem_centeredIndexFinset_iff_eq_centeredEquivZMod (n : ℕ) [NeZero n] {a : ℤ} :
    a ∈ centeredIndexFinset n ↔ a = ((centeredEquivZMod n).symm (a : ZMod n)).1 := by
  rw [eq_centeredEquivZMod_symm_iff]; exact ⟨fun ha ↦ ⟨ha, rfl⟩, fun h ↦ h.1⟩

/-- Every `a ∈ centeredIndexFinset n` is fixed by `(centeredEquivZMod n).symm ∘ Int.cast`. -/
theorem centeredEquivZMod_symm_intCast_eq_self {n : ℕ} [NeZero n] {a : ℤ}
    (ha : a ∈ centeredIndexFinset n) : ((centeredEquivZMod n).symm (a : ZMod n)).1 = a :=
  ((mem_centeredIndexFinset_iff_eq_centeredEquivZMod n).mp ha).symm

/-- Shifting by a multiple of `n` preserves the centered representative modulo `n`. -/
theorem centeredEquivZMod_symm_add_mul_period (n : ℕ) [NeZero n] (a k : ℤ) :
    ((centeredEquivZMod n).symm ((a + k * n : ℤ) : ZMod n)).1 =
      ((centeredEquivZMod n).symm (a : ZMod n)).1 := by
  have hcast : ((a + k * n : ℤ) : ZMod n) = (a : ZMod n) := by push_cast; simp
  rw [hcast]

/-- The centered representative of `(a : ZMod n)` differs from `a` by an integer multiple of `n`. -/
theorem exists_mul_period_eq_centeredEquivZMod_symm (n : ℕ) [NeZero n] (a : ℤ) :
    ∃ k : ℤ, ((centeredEquivZMod n).symm (a : ZMod n)).1 = a + k * n := by
  have hdvd : (n : ℤ) ∣ ((centeredEquivZMod n).symm (a : ZMod n)).1 - a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub a _ n).1
      (intCast_centeredEquivZMod_symm_eq n (a : ZMod n)).symm
  obtain ⟨k, hk⟩ := hdvd; exact ⟨k, by linarith⟩

/-- `centeredEquivZMod n` sends `0` to `0 : ZMod n`. -/
theorem centeredEquivZMod_zero (n : ℕ) [NeZero n] :
    centeredEquivZMod n ⟨0, zero_mem_centeredIndexFinset (NeZero.pos n)⟩ = 0 := by simp

@[simp] theorem centeredEquivZMod_symm_zero (n : ℕ) [NeZero n] :
    ((centeredEquivZMod n).symm 0).1 = 0 := by
  simpa using centeredEquivZMod_symm_intCast_eq_self (zero_mem_centeredIndexFinset (NeZero.pos n))

/-- Canonical two-dimensional equivalence `{j : ℤ × ℤ // j ∈ centeredBoxFinset n} ≃ ZMod n × ZMod n`
for `[NeZero n]`. -/
def centeredBoxEquivZMod (n : ℕ) [NeZero n] :
    {j : ℤ × ℤ // j ∈ centeredBoxFinset n} ≃ ZMod n × ZMod n where
  toFun j := ((j.1.1 : ZMod n), (j.1.2 : ZMod n))
  invFun q :=
    ⟨(((centeredEquivZMod n).symm q.1).1, ((centeredEquivZMod n).symm q.2).1),
      (mem_centeredBoxFinset n _).mpr
        ⟨centeredEquivZMod_symm_mem n q.1, centeredEquivZMod_symm_mem n q.2⟩⟩
  left_inv j := Subtype.ext <| Prod.ext
    (centeredEquivZMod_symm_intCast_eq_self ((mem_centeredBoxFinset n j.1).mp j.2).1)
    (centeredEquivZMod_symm_intCast_eq_self ((mem_centeredBoxFinset n j.1).mp j.2).2)
  right_inv q := Prod.ext (intCast_centeredEquivZMod_symm_eq n q.1)
    (intCast_centeredEquivZMod_symm_eq n q.2)

@[simp, grind =] theorem centeredBoxEquivZMod_apply (n : ℕ) [NeZero n]
    (j : {j : ℤ × ℤ // j ∈ centeredBoxFinset n}) :
    centeredBoxEquivZMod n j = ((j.1.1 : ZMod n), (j.1.2 : ZMod n)) := by rfl
@[simp] theorem centeredBoxEquivZMod_symm_fst (n : ℕ) [NeZero n] (q : ZMod n × ZMod n) :
    ((centeredBoxEquivZMod n).symm q).1.1 = ((centeredEquivZMod n).symm q.1).1 := by rfl
@[simp] theorem centeredBoxEquivZMod_symm_snd (n : ℕ) [NeZero n] (q : ZMod n × ZMod n) :
    ((centeredBoxEquivZMod n).symm q).1.2 = ((centeredEquivZMod n).symm q.2).1 := by rfl
theorem centeredBoxEquivZMod_symm_eq (n : ℕ) [NeZero n] (q : ZMod n × ZMod n) :
    ((centeredBoxEquivZMod n).symm q).1 =
      (((centeredEquivZMod n).symm q.1).1, ((centeredEquivZMod n).symm q.2).1) := by rfl
theorem centeredBoxEquivZMod_symm_mem (n : ℕ) [NeZero n] (q : ZMod n × ZMod n) :
    ((centeredBoxEquivZMod n).symm q).1 ∈ centeredBoxFinset n :=
  ((centeredBoxEquivZMod n).symm q).2
theorem centeredBoxEquivZMod_symm_intCast_eq_self {n : ℕ} [NeZero n] {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset n) :
    ((centeredBoxEquivZMod n).symm ((j.1 : ZMod n), (j.2 : ZMod n))).1 = j := by
  have hmem := (mem_centeredBoxFinset n j).mp hj
  exact Prod.ext (centeredEquivZMod_symm_intCast_eq_self hmem.1)
    (centeredEquivZMod_symm_intCast_eq_self hmem.2)

/-- Reindexing a sum over `centeredIndexFinset n` to a sum over `ZMod n`. -/
theorem sum_centeredIndexFinset_eq_sum_zmod {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : ℤ → M) :
    ∑ a ∈ centeredIndexFinset n, f a = ∑ z : ZMod n, f ((centeredEquivZMod n).symm z).1 := by
  rw [← Finset.sum_coe_sort (centeredIndexFinset n)]
  exact Fintype.sum_equiv (centeredEquivZMod n)
    (fun a ↦ f a.1) (fun z ↦ f ((centeredEquivZMod n).symm z).1)
    fun a ↦ by simp [centeredEquivZMod_symm_intCast_eq_self a.2]

/-- Reindexing a sum over `ZMod n` to a sum over `centeredIndexFinset n`. -/
theorem sum_zmod_eq_sum_centeredIndexFinset {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (g : ZMod n → M) :
    ∑ z : ZMod n, g z = ∑ a ∈ centeredIndexFinset n, g (a : ZMod n) := by
  rw [← Finset.sum_coe_sort (centeredIndexFinset n)]
  exact Fintype.sum_equiv (centeredEquivZMod n).symm
    g (fun a : {a : ℤ // a ∈ centeredIndexFinset n} ↦ g (a.1 : ZMod n))
    fun z ↦ by simp

/-- Reindexing a sum over `centeredBoxFinset n` to a sum over `ZMod n × ZMod n`. -/
theorem sum_centeredBoxFinset_eq_sum_zmod {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : (ℤ × ℤ) → M) :
    ∑ j ∈ centeredBoxFinset n, f j =
      ∑ q : ZMod n × ZMod n, f ((centeredBoxEquivZMod n).symm q).1 := by
  rw [← Finset.sum_coe_sort (centeredBoxFinset n)]
  exact Fintype.sum_equiv (centeredBoxEquivZMod n)
    (fun j ↦ f j.1) (fun q ↦ f ((centeredBoxEquivZMod n).symm q).1)
    fun j ↦ by simp [centeredBoxEquivZMod_symm_intCast_eq_self j.2]

/-- Reindexing a sum over `ZMod n × ZMod n` to a sum over `centeredBoxFinset n`. -/
theorem sum_zmod_prod_eq_sum_centeredBoxFinset {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (g : ZMod n × ZMod n → M) :
    ∑ q : ZMod n × ZMod n, g q =
      ∑ j ∈ centeredBoxFinset n, g ((j.1 : ZMod n), (j.2 : ZMod n)) := by
  rw [← Finset.sum_coe_sort (centeredBoxFinset n)]
  exact Fintype.sum_equiv (centeredBoxEquivZMod n).symm
    g (fun j : {j : ℤ × ℤ // j ∈ centeredBoxFinset n} ↦ g ((j.1.1 : ZMod n), (j.1.2 : ZMod n)))
    fun q ↦ by simp

/-- Restriction of `u : (ℤ × ℤ) → α` to `ZMod n × ZMod n` via `(centeredBoxEquivZMod n).symm`. -/
def toZModGrid {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) : ZMod n × ZMod n → α :=
  fun q ↦ u ((centeredBoxEquivZMod n).symm q).1
theorem toZModGrid_def {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α) :
    toZModGrid n u = fun q ↦ u ((centeredBoxEquivZMod n).symm q).1 := by rfl
@[simp, grind =] theorem toZModGrid_apply {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α)
    (q : ZMod n × ZMod n) : toZModGrid n u q = u ((centeredBoxEquivZMod n).symm q).1 := by rfl
theorem toZModGrid_intCast_of_mem {α : Type*} (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → α)
    {j : ℤ × ℤ} (hj : j ∈ centeredBoxFinset n) :
    toZModGrid n u ((j.1 : ZMod n), (j.2 : ZMod n)) = u j := by
  rw [toZModGrid_apply, centeredBoxEquivZMod_symm_intCast_eq_self hj]

/-- Embedding `X : ZMod n × ZMod n → α` into `(ℤ × ℤ) → α` by zero-padding off `[n]^2`. -/
def ofZModGrid {α : Type*} [Zero α] (n : ℕ) (X : ZMod n × ZMod n → α) (j : ℤ × ℤ) : α :=
  if j ∈ centeredBoxFinset n then X ((j.1 : ZMod n), (j.2 : ZMod n)) else 0
theorem ofZModGrid_def {α : Type*} [Zero α] (n : ℕ) (X : ZMod n × ZMod n → α) :
    ofZModGrid n X =
      fun j ↦ if j ∈ centeredBoxFinset n then X ((j.1 : ZMod n), (j.2 : ZMod n)) else 0 := by rfl
@[simp, grind =] theorem ofZModGrid_apply {α : Type*} [Zero α] (n : ℕ)
    (X : ZMod n × ZMod n → α) (j : ℤ × ℤ) :
    ofZModGrid n X j =
      if j ∈ centeredBoxFinset n then X ((j.1 : ZMod n), (j.2 : ZMod n)) else 0 := by rfl
theorem ofZModGrid_of_mem {α : Type*} [Zero α] (n : ℕ) (X : ZMod n × ZMod n → α) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset n) :
    ofZModGrid n X j = X ((j.1 : ZMod n), (j.2 : ZMod n)) := by
  simp only [ofZModGrid_apply, hj, ↓reduceIte]
theorem ofZModGrid_of_notMem {α : Type*} [Zero α] (n : ℕ) (X : ZMod n × ZMod n → α)
    {j : ℤ × ℤ} (hj : j ∉ centeredBoxFinset n) : ofZModGrid n X j = 0 := by
  simp only [ofZModGrid_apply, hj, ↓reduceIte]
@[simp] theorem toZModGrid_ofZModGrid {α : Type*} [Zero α] (n : ℕ) [NeZero n]
    (X : ZMod n × ZMod n → α) : toZModGrid n (ofZModGrid n X) = X := by
  ext q; simp [centeredBoxEquivZMod_symm_mem n q]

/-- Summing `toZModGrid n u` over `ZMod n × ZMod n` equals summing `u` over `centeredBoxFinset n`.
-/
theorem sum_toZModGrid {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (u : (ℤ × ℤ) → M) :
    ∑ q : ZMod n × ZMod n, toZModGrid n u q = ∑ j ∈ centeredBoxFinset n, u j := by
  simp_rw [toZModGrid_apply]; exact (sum_centeredBoxFinset_eq_sum_zmod n u).symm

/-- Summing `ofZModGrid n X` over `centeredBoxFinset n` equals summing `X` over `ZMod n × ZMod n`.
-/
theorem sum_ofZModGrid {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (X : ZMod n × ZMod n → M) :
    ∑ j ∈ centeredBoxFinset n, ofZModGrid n X j = ∑ q : ZMod n × ZMod n, X q := by
  rw [sum_zmod_prod_eq_sum_centeredBoxFinset]
  exact Finset.sum_congr rfl fun j hj ↦ ofZModGrid_of_mem n X hj

end ZModEquivalence

/-! ### 4. Concrete Grid Sanity Checks -/

section SanityChecks

/-- Concrete enumeration of the odd centered index set `[3] = {-1, 0, 1}`. -/
theorem centeredIndexFinset_three : centeredIndexFinset 3 = {-1, 0, 1} := by
  rw [centeredIndexFinset_def]; decide

/-- Concrete enumeration of the even centered index set `[4] = {-2, -1, 0, 1}`. -/
theorem centeredIndexFinset_four : centeredIndexFinset 4 = {-2, -1, 0, 1} := by
  rw [centeredIndexFinset_def]; decide

/-- Concrete representative check for `(centeredEquivZMod 4).symm` at residue `3`. -/
theorem centeredEquivZMod_four_symm_three :
    ((centeredEquivZMod 4).symm (3 : ZMod 4)).1 = -1 := by
  rw [centeredEquivZMod_symm_val]; decide

end SanityChecks

end Papers.arxiv_2608_05839
