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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2207_03384.Defs
public import Papers.arxiv_2207_03384.Permutation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Zero-Tile Scaling Under Uniform Random Pruning (`p ^ (m * n)`)

Formalizes the probabilistic analysis of uniform random pruning in Sections 6.1 and 6.2
(`main.tex:651-653, 686-687`) of *Efficient Pruning for Machine Learning Under Homomorphic
Encryption* (`arXiv:2207.03384v1`, Aharoni et al., 2022).

## Main definitions

- `bernoulliMatrixMeasure`: explicit product Bernoulli probability measure on `M × N` real weight
  matrices where each entry is zero with probability `p ∈ [0, 1]` and `1` with probability `1 - p`.
- `bernoulliMatrix`: coordinate projection viewing an outcome `ω : Fin M × Fin N → ℝ` as a matrix.

## Main results

- `prob_allZeroTile_eq_pow`, `probReal_allZeroTile_eq_pow`: for an `m × n` tile with mutually
  independent entries each zero with probability `p`, the probability of an all-zero tile is
  exactly `p ^ (m * n)` (`main.tex:651-652`).
- `zeroTileProb_anti`, `zeroTileProb_strictAnti`: the zero-tile probability decreases monotonically
  (and strictly for `0 < p < 1`) as tile area `m * n` grows (`main.tex:652`).
- `probReal_isZeroTile_matrix_eq_pow`, `expected_zeroTileFraction_eq_pow`: for a tiled
  `(B₁ * t₁) × (B₂ * t₂)` random matrix, every tile is zero with probability `p ^ (t₁ * t₂)` and
  the expected fraction of zero tiles equals `p ^ (t₁ * t₂)` (`main.tex:686`).
- `probReal_isZeroTile_fixedPerm_eq`: any fixed (data-independent) row/column permutation preserves
  the exact zero-tile probability `p ^ (t₁ * t₂)` (`main.tex:687`).
- `bernoulliMatrix_expected_zeroTileFraction`: unconditional instantiation of the expected
  zero-tile fraction law on the concrete product Bernoulli space `bernoulliMatrixMeasure`.
-/

public section

namespace Papers.arxiv_2207_03384

open MeasureTheory ProbabilityTheory

/-! ### Exact Zero-Tile Probability Law (`main.tex:651-653`) -/

/-- **Zero-Tile Probability Law (`main.tex:651-652`)**:
If the entries of an `m × n` tile are mutually independent random variables each taking value `0`
with probability `p ≥ 0`, then the probability that the entire tile is zero equals
`ENNReal.ofReal (p ^ (m * n))`. -/
theorem prob_allZeroTile_eq_pow {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [Zero R] [MeasurableSingletonClass R]
    {μ : Measure Ω} {m n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (X : Fin m × Fin n → Ω → R)
    (hindep : iIndepFun X μ)
    (hprob : ∀ e : Fin m × Fin n, μ {ω | X e ω = 0} = ENNReal.ofReal p) :
    μ {ω | ∀ i : Fin m, ∀ j : Fin n, X (i, j) ω = 0} = ENNReal.ofReal (p ^ (m * n)) := by
  have hset : {ω | ∀ i : Fin m, ∀ j : Fin n, X (i, j) ω = 0} =
      ⋂ e : Fin m × Fin n, X e ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.forall]
  rw [hset, hindep.meas_iInter (fun e => ⟨{0}, measurableSet_singleton 0, rfl⟩)]
  have hterm : ∀ e : Fin m × Fin n, μ (X e ⁻¹' {0}) = ENNReal.ofReal p := hprob
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hp]

/-- Real-valued zero-tile probability law (`main.tex:651-652`):
`μ.real {ω | ∀ i j, X (i, j) ω = 0} = p ^ (m * n)`. -/
theorem probReal_allZeroTile_eq_pow {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [Zero R] [MeasurableSingletonClass R]
    {μ : Measure Ω} {m n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (X : Fin m × Fin n → Ω → R)
    (hindep : iIndepFun X μ)
    (hprob : ∀ e : Fin m × Fin n, μ {ω | X e ω = 0} = ENNReal.ofReal p) :
    μ.real {ω | ∀ i : Fin m, ∀ j : Fin n, X (i, j) ω = 0} = p ^ (m * n) := by
  rw [Measure.real, prob_allZeroTile_eq_pow hp X hindep hprob,
    ENNReal.toReal_ofReal (pow_nonneg hp _)]

/-- Monotonicity of zero-tile probability in tile area (`main.tex:652`): larger tile area
`m' * n' ≥ m * n` yields a smaller or equal zero-tile probability when `0 ≤ p ≤ 1`. -/
theorem zeroTileProb_anti {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m n m' n' : ℕ} (hle : m * n ≤ m' * n') :
    p ^ (m' * n') ≤ p ^ (m * n) :=
  pow_le_pow_of_le_one hp0 hp1 hle

/-- Strict decay of zero-tile probability in tile area (`main.tex:652`): for `0 < p < 1`, strictly
larger tile area `m * n < m' * n'` strictly reduces the zero-tile probability. -/
theorem zeroTileProb_strictAnti {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m n m' n' : ℕ} (hlt : m * n < m' * n') :
    p ^ (m' * n') < p ^ (m * n) :=
  pow_lt_pow_right_of_lt_one₀ hp0 hp1 hlt

/-! ### Expected Zero-Tile Fraction Across a Tiled Random Matrix (`main.tex:686-687`) -/

/-- Coordinate map embedding a tile `(bi, bj)` into a `(B₁ * t₁) × (B₂ * t₂)` matrix. -/
private def tileCoord {B₁ B₂ t₁ t₂ : ℕ}
    (bi : Fin B₁) (bj : Fin B₂) (q : Fin t₁ × Fin t₂) :
    Fin (B₁ * t₁) × Fin (B₂ * t₂) :=
  (⟨bi.val * t₁ + q.1.val, by
      have h1 : (bi.val + 1) * t₁ ≤ B₁ * t₁ := Nat.mul_le_mul_right t₁ bi.isLt
      have h2 := q.1.isLt
      rw [Nat.add_one_mul] at h1; omega⟩,
   ⟨bj.val * t₂ + q.2.val, by
      have h1 : (bj.val + 1) * t₂ ≤ B₂ * t₂ := Nat.mul_le_mul_right t₂ bj.isLt
      have h2 := q.2.isLt
      rw [Nat.add_one_mul] at h1; omega⟩)

/-- `tileCoord bi bj` is injective for fixed tile `(bi, bj)`. -/
private lemma tileCoord_injective {B₁ B₂ t₁ t₂ : ℕ} (bi : Fin B₁) (bj : Fin B₂) :
    Function.Injective (tileCoord bi bj : Fin t₁ × Fin t₂ → Fin (B₁ * t₁) × Fin (B₂ * t₂)) := by
  intro q₁ q₂ h
  have h1 : bi.val * t₁ + q₁.1.val = bi.val * t₁ + q₂.1.val := congrArg (fun p => p.1.val) h
  have h2 : bj.val * t₂ + q₁.2.val = bj.val * t₂ + q₂.2.val := congrArg (fun p => p.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- For a random `(B₁ * t₁) × (B₂ * t₂)` matrix with mutually independent entries each zero with
probability `p ≥ 0`, every tile `(bi, bj)` is a zero tile with probability
`ENNReal.ofReal (p ^ (t₁ * t₂))` (`main.tex:651-652, 686`). -/
theorem prob_isZeroTile_matrix_eq_pow {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [Zero R] [MeasurableSingletonClass R]
    {μ : Measure Ω} {B₁ B₂ t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    {p : ℝ} (hp : 0 ≤ p)
    (W : Ω → Matrix (Fin (B₁ * t₁)) (Fin (B₂ * t₂)) R)
    (hindep : iIndepFun (fun e : Fin (B₁ * t₁) × Fin (B₂ * t₂) => fun ω => W ω e.1 e.2) μ)
    (hprob : ∀ i j, μ {ω | W ω i j = 0} = ENNReal.ofReal p)
    (bi : Fin (ceilDiv (B₁ * t₁) t₁)) (bj : Fin (ceilDiv (B₂ * t₂) t₂)) :
    μ {ω | IsZeroTile (W ω) t₁ t₂ bi bj} = ENNReal.ofReal (p ^ (t₁ * t₂)) := by
  let bi' : Fin B₁ := bi.cast (ceilDiv_mul_right B₁ ht₁)
  let bj' : Fin B₂ := bj.cast (ceilDiv_mul_right B₂ ht₂)
  have hsub_indep : iIndepFun (fun q : Fin t₁ × Fin t₂ =>
      fun ω => W ω (tileCoord bi' bj' q).1 (tileCoord bi' bj' q).2) μ :=
    hindep.precomp (tileCoord_injective bi' bj')
  have hset : {ω | IsZeroTile (W ω) t₁ t₂ bi bj} =
      {ω | ∀ r : Fin t₁, ∀ c : Fin t₂,
        W ω (tileCoord bi' bj' (r, c)).1 (tileCoord bi' bj' (r, c)).2 = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isZeroTile_iff_forall]
    constructor
    · intro h r c
      have hr : bi.val * t₁ + r.val < B₁ * t₁ := (tileCoord bi' bj' (r, c)).1.isLt
      have hc : bj.val * t₂ + c.val < B₂ * t₂ := (tileCoord bi' bj' (r, c)).2.isLt
      exact h r c hr hc
    · intro h r c hr hc
      exact h r c
  rw [hset]
  exact prob_allZeroTile_eq_pow hp _ hsub_indep (fun q => hprob _ _)

/-- Real-valued version of `prob_isZeroTile_matrix_eq_pow`. -/
theorem probReal_isZeroTile_matrix_eq_pow {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [Zero R] [MeasurableSingletonClass R]
    {μ : Measure Ω} {B₁ B₂ t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    {p : ℝ} (hp : 0 ≤ p)
    (W : Ω → Matrix (Fin (B₁ * t₁)) (Fin (B₂ * t₂)) R)
    (hindep : iIndepFun (fun e : Fin (B₁ * t₁) × Fin (B₂ * t₂) => fun ω => W ω e.1 e.2) μ)
    (hprob : ∀ i j, μ {ω | W ω i j = 0} = ENNReal.ofReal p)
    (bi : Fin (ceilDiv (B₁ * t₁) t₁)) (bj : Fin (ceilDiv (B₂ * t₂) t₂)) :
    μ.real {ω | IsZeroTile (W ω) t₁ t₂ bi bj} = p ^ (t₁ * t₂) := by
  rw [Measure.real, prob_isZeroTile_matrix_eq_pow ht₁ ht₂ hp W hindep hprob bi bj,
    ENNReal.toReal_ofReal (pow_nonneg hp _)]

/-- **Expected Zero-Tile Count (`main.tex:686`)**:
For a random `(B₁ * t₁) × (B₂ * t₂)` matrix with mutually independent measurable entries each zero
with probability `p ≥ 0`, the expected number of zero tiles equals `(B₁ * B₂) * p ^ (t₁ * t₂)`. -/
theorem expected_zeroTileCount_eq {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [Zero R] [DecidableEq R] [MeasurableSingletonClass R]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B₁ B₂ t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    {p : ℝ} (hp : 0 ≤ p)
    (W : Ω → Matrix (Fin (B₁ * t₁)) (Fin (B₂ * t₂)) R)
    (hmeas : ∀ i j, Measurable fun ω => W ω i j)
    (hindep : iIndepFun (fun e : Fin (B₁ * t₁) × Fin (B₂ * t₂) => fun ω => W ω e.1 e.2) μ)
    (hprob : ∀ i j, μ {ω | W ω i j = 0} = ENNReal.ofReal p) :
    ∫ ω, (zeroTileCount (W ω) t₁ t₂ : ℝ) ∂μ = ((B₁ * B₂ : ℕ) : ℝ) * p ^ (t₁ * t₂) := by
  have hsum : ∀ ω, (zeroTileCount (W ω) t₁ t₂ : ℝ) =
      ∑ b : Fin (ceilDiv (B₁ * t₁) t₁) × Fin (ceilDiv (B₂ * t₂) t₂),
        Set.indicator {ω' | IsZeroTile (W ω') t₁ t₂ b.1 b.2} (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [zeroTileCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : IsZeroTile (W ω) t₁ t₂ b.1 b.2
    · simp [Set.indicator_of_mem, h]
    · simp [Set.indicator_of_notMem, h]
  have hmeas_tile : ∀ b : Fin (ceilDiv (B₁ * t₁) t₁) × Fin (ceilDiv (B₂ * t₂) t₂),
      MeasurableSet {ω | IsZeroTile (W ω) t₁ t₂ b.1 b.2} := by
    intro b
    let bi' : Fin B₁ := b.1.cast (ceilDiv_mul_right B₁ ht₁)
    let bj' : Fin B₂ := b.2.cast (ceilDiv_mul_right B₂ ht₂)
    have hset : {ω | IsZeroTile (W ω) t₁ t₂ b.1 b.2} =
        ⋂ q : Fin t₁ × Fin t₂,
          (fun ω => W ω (tileCoord bi' bj' q).1 (tileCoord bi' bj' q).2) ⁻¹' {0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, isZeroTile_iff_forall, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, Prod.forall]
      constructor
      · intro h r c
        exact h r c (tileCoord bi' bj' (r, c)).1.isLt (tileCoord bi' bj' (r, c)).2.isLt
      · intro h r c hr hc
        exact h r c
    rw [hset]
    exact MeasurableSet.iInter fun q => hmeas _ _ (measurableSet_singleton 0)
  simp_rw [hsum]
  rw [integral_finsetSum _ fun b _ => (integrable_const (1 : ℝ)).indicator (hmeas_tile b)]
  have hterm : ∀ b : Fin (ceilDiv (B₁ * t₁) t₁) × Fin (ceilDiv (B₂ * t₂) t₂),
      ∫ ω, Set.indicator {ω' | IsZeroTile (W ω') t₁ t₂ b.1 b.2} (fun _ => (1 : ℝ)) ω ∂μ =
        p ^ (t₁ * t₂) := by
    intro b
    rw [integral_indicator_const (1 : ℝ) (hmeas_tile b), smul_eq_mul, mul_one]
    exact probReal_isZeroTile_matrix_eq_pow ht₁ ht₂ hp W hindep hprob b.1 b.2
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ceilDiv_mul_right B₁ ht₁, ceilDiv_mul_right B₂ ht₂, nsmul_eq_mul]

/-- **Expected Zero-Tile Fraction Scaling Law (`main.tex:686`)**:
Under uniform independent weight pruning at rate `p`, the expected fraction of zero tiles of shape
`t₁ × t₂` equals exactly `p ^ (t₁ * t₂)`. -/
theorem expected_zeroTileFraction_eq_pow {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [Zero R] [DecidableEq R] [MeasurableSingletonClass R]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B₁ B₂ t₁ t₂ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    {p : ℝ} (hp : 0 ≤ p)
    (W : Ω → Matrix (Fin (B₁ * t₁)) (Fin (B₂ * t₂)) R)
    (hmeas : ∀ i j, Measurable fun ω => W ω i j)
    (hindep : iIndepFun (fun e : Fin (B₁ * t₁) × Fin (B₂ * t₂) => fun ω => W ω e.1 e.2) μ)
    (hprob : ∀ i j, μ {ω | W ω i j = 0} = ENNReal.ofReal p) :
    (∫ ω, (zeroTileCount (W ω) t₁ t₂ : ℝ) ∂μ) /
        (totalTiles (B₁ * t₁) (B₂ * t₂) t₁ t₂ : ℝ) =
      p ^ (t₁ * t₂) := by
  rw [expected_zeroTileCount_eq ht₁ ht₂ hp W hmeas hindep hprob, totalTiles_eq,
    ceilDiv_mul_right B₁ ht₁, ceilDiv_mul_right B₂ ht₂]
  have hpos : (0 : ℝ) < ((B₁ * B₂ : ℕ) : ℝ) := by positivity
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

/-- **Fixed-Permutation Invariance Under Uniform Random Pruning (`main.tex:687`)**:
Applying any data-independent row/column permutation `(σ, τ)` to a uniformly randomly pruned
weight matrix preserves the exact `p ^ (t₁ * t₂)` zero-tile probability for every tile. -/
theorem probReal_isZeroTile_fixedPerm_eq {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [CommRing R] [MeasurableSingletonClass R]
    {μ : Measure Ω} {B₁ B₂ t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    {p : ℝ} (hp : 0 ≤ p)
    (W : Ω → Matrix (Fin (B₁ * t₁)) (Fin (B₂ * t₂)) R)
    (hindep : iIndepFun (fun e : Fin (B₁ * t₁) × Fin (B₂ * t₂) => fun ω => W ω e.1 e.2) μ)
    (hprob : ∀ i j, μ {ω | W ω i j = 0} = ENNReal.ofReal p)
    (σ : Equiv.Perm (Fin (B₁ * t₁))) (τ : Equiv.Perm (Fin (B₂ * t₂)))
    (bi : Fin (ceilDiv (B₁ * t₁) t₁)) (bj : Fin (ceilDiv (B₂ * t₂) t₂)) :
    μ.real {ω | IsZeroTile (permuteMatrix σ τ (W ω)) t₁ t₂ bi bj} = p ^ (t₁ * t₂) := by
  have hindep' : iIndepFun (fun e : Fin (B₁ * t₁) × Fin (B₂ * t₂) =>
      fun ω => permuteMatrix σ τ (W ω) e.1 e.2) μ := by
    let g : Fin (B₁ * t₁) × Fin (B₂ * t₂) → Fin (B₁ * t₁) × Fin (B₂ * t₂) :=
      fun e => (σ e.1, τ e.2)
    have hinj : Function.Injective g := by
      intro e₁ e₂ heq
      simp only [g, Prod.mk.injEq] at heq
      exact Prod.ext (σ.injective heq.1) (τ.injective heq.2)
    have hpre : iIndepFun (fun e : Fin (B₁ * t₁) × Fin (B₂ * t₂) =>
        fun ω => W ω (g e).1 (g e).2) μ :=
      iIndepFun.precomp (g := g) hinj hindep
    convert hpre using 1
    funext e ω
    exact permuteMatrix_apply σ τ (W ω) e.1 e.2
  have hprob' : ∀ i j, μ {ω | permuteMatrix σ τ (W ω) i j = 0} = ENNReal.ofReal p := by
    intro i j
    simp_rw [permuteMatrix_apply]
    exact hprob (σ i) (τ j)
  exact probReal_isZeroTile_matrix_eq_pow ht₁ ht₂ hp (fun ω => permuteMatrix σ τ (W ω))
    hindep' hprob' bi bj

/-! ### Concrete Non-Degenerate Bernoulli Product Space Witness -/

/-- Product Bernoulli probability measure on `Fin M × Fin N → ℝ` in which every matrix coordinate
is independently `0` with probability `p ∈ [0, 1]` and `1` with probability `1 - p`. -/
noncomputable def bernoulliMatrixMeasure (M N : ℕ) (p : unitInterval) :
    Measure (Fin M × Fin N → ℝ) :=
  Measure.pi fun _ : Fin M × Fin N => bernoulliMeasure (0 : ℝ) (1 : ℝ) p

/-- Defining formula for `bernoulliMatrixMeasure`. -/
theorem bernoulliMatrixMeasure_eq (M N : ℕ) (p : unitInterval) :
    bernoulliMatrixMeasure M N p =
      Measure.pi fun _ : Fin M × Fin N => bernoulliMeasure (0 : ℝ) (1 : ℝ) p := by
  rfl

/-- View an outcome `ω : Fin M × Fin N → ℝ` as an `M × N` real matrix. -/
def bernoulliMatrix {M N : ℕ} (ω : Fin M × Fin N → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j => ω (i, j)

/-- Entrywise formula for `bernoulliMatrix`. -/
theorem bernoulliMatrix_apply {M N : ℕ} (ω : Fin M × Fin N → ℝ) (i : Fin M) (j : Fin N) :
    bernoulliMatrix ω i j = ω (i, j) := by
  rfl

/-- `bernoulliMatrixMeasure` is a genuine probability measure. -/
instance instIsProbabilityMeasureBernoulliMatrix (M N : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliMatrixMeasure M N p) := by
  unfold bernoulliMatrixMeasure
  infer_instance

/-- Under `bernoulliMatrixMeasure`, the matrix entries are mutually independent. -/
theorem bernoulliMatrix_iIndepFun (M N : ℕ) (p : unitInterval) :
    iIndepFun (fun e : Fin M × Fin N => fun ω => bernoulliMatrix ω e.1 e.2)
      (bernoulliMatrixMeasure M N p) := by
  have hfun : (fun e : Fin M × Fin N => fun ω : Fin M × Fin N → ℝ => bernoulliMatrix ω e.1 e.2) =
      (fun e : Fin M × Fin N => fun ω : Fin M × Fin N → ℝ => id (ω e)) := by
    funext ⟨i, j⟩ ω
    rfl
  rw [hfun]
  exact iIndepFun_pi (μ := fun _ : Fin M × Fin N => bernoulliMeasure (0 : ℝ) (1 : ℝ) p)
    (X := fun _ : Fin M × Fin N => (id : ℝ → ℝ))
    (fun _ => measurable_id.aemeasurable)

/-- Under `bernoulliMatrixMeasure`, each matrix entry equals `0` with probability `p`. -/
theorem bernoulliMatrix_entry_zero_prob (M N : ℕ) (p : unitInterval) (i : Fin M) (j : Fin N) :
    bernoulliMatrixMeasure M N p {ω | bernoulliMatrix ω i j = 0} = ENNReal.ofReal (p : ℝ) := by
  have heval : MeasurePreserving (Function.eval (i, j))
      (bernoulliMatrixMeasure M N p) (bernoulliMeasure (0 : ℝ) (1 : ℝ) p) :=
    measurePreserving_eval (fun _ : Fin M × Fin N => bernoulliMeasure (0 : ℝ) (1 : ℝ) p) (i, j)
  have hpre : {ω : Fin M × Fin N → ℝ | bernoulliMatrix ω i j = 0} =
      Function.eval (i, j) ⁻¹' {0} := rfl
  rw [hpre, heval.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 0) rfl
    (by simp : (1 : ℝ) ∉ ({0} : Set ℝ))]
  rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
  rfl

/-- Unconditional instantiation of `expected_zeroTileFraction_eq_pow` on the concrete product
Bernoulli matrix space `bernoulliMatrixMeasure` (`main.tex:651-653, 686`). -/
theorem bernoulliMatrix_expected_zeroTileFraction {B₁ B₂ t₁ t₂ : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (p : unitInterval) :
    (∫ ω, (zeroTileCount (bernoulliMatrix ω) t₁ t₂ : ℝ)
        ∂(bernoulliMatrixMeasure (B₁ * t₁) (B₂ * t₂) p)) /
        (totalTiles (B₁ * t₁) (B₂ * t₂) t₁ t₂ : ℝ) =
      (p : ℝ) ^ (t₁ * t₂) := by
  exact expected_zeroTileFraction_eq_pow hB₁ hB₂ ht₁ ht₂ p.2.1 bernoulliMatrix
    (fun i j => measurable_pi_apply (i, j))
    (bernoulliMatrix_iIndepFun (B₁ * t₁) (B₂ * t₂) p)
    (bernoulliMatrix_entry_zero_prob (B₁ * t₁) (B₂ * t₂) p)

end Papers.arxiv_2207_03384
