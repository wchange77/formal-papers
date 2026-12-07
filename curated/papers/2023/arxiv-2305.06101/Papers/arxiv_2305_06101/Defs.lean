module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2305.06101v2,
   https://arxiv.org/abs/2305.06101, DOI: https://doi.org/10.1109/tit.2024.3425808. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Definitions for Quantized Linear Computation Protocols

Formalizes quantized coefficient families, linear-encoding computation protocols over `ℝ`,
systematic storage, linear decoding, encoding matrix row-span interfaces, and asymptotic and
universal feasibility predicates under standard Lean axioms (`arXiv:2305.06101v2`, Section II.A).

## Main declarations

* `Papers.«arxiv-2305.06101».pmOneSet`, `Papers.«arxiv-2305.06101».pmOneFinset`,
  `Papers.«arxiv-2305.06101».twoValuedVectors`, `Papers.«arxiv-2305.06101».coeffVectors`:
  coefficient sets and quantized query-vector families.
* `Papers.«arxiv-2305.06101».LinearCompProtocol`, `Papers.«arxiv-2305.06101».AccessProtocol`,
  `Papers.«arxiv-2305.06101».TwoValuedProtocol`: linear-encoding computation protocols over `ℝ`.
* `Papers.«arxiv-2305.06101».LinearCompProtocol.IsSystematic`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.HasLinearDecoding`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.HasAllOnesServer`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.encodeMatrix`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.encodeRow`,
  `Papers.«arxiv-2305.06101».appendAllOnes`: systematicity, linear decoding, encoding matrix
  row-span interface, and all-ones server extension.
* `Papers.«arxiv-2305.06101».IsFeasibleFamily`, `Papers.«arxiv-2305.06101».IsFeasible`,
  `Papers.«arxiv-2305.06101».IsTwoValuedFeasible`,
  `Papers.«arxiv-2305.06101».IsSystematicFeasible`,
  `Papers.«arxiv-2305.06101».IsLinearDecFeasible`,
  `Papers.«arxiv-2305.06101».IsUniversalFeasible`,
  `Papers.«arxiv-2305.06101».IsSystematicUniversalFeasible`: asymptotic and universal feasibility.

## Source correspondence

Section II.A (`\label{section:problemstatement}`, lines 312–330) of
`Acess_full.tex` (`arXiv:2305.06101v2`):
* Coefficient families `F_A` and `F_2`: `coeffVectors`, `twoValuedVectors`, `pmOneSet`.
* `A`-protocols, systematic storage, and linear decoding: `LinearCompProtocol`, `AccessProtocol`,
  `TwoValuedProtocol`, `LinearCompProtocol.IsSystematic`, `LinearCompProtocol.HasLinearDecoding`.
* Definition 1 (lines 324–326) and universal protocol discussion (lines 327–330):
  `IsFeasibleFamily`, `IsFeasible`, `IsTwoValuedFeasible`, `IsSystematicFeasible`,
  `IsLinearDecFeasible`, `IsUniversalFeasible`, `IsSystematicUniversalFeasible`.
-/

public section

namespace Papers.arxiv_2305_06101

/-! ### 1. Coefficient sets and vector families -/

/-- The binary sign coefficient set `{-1, 1} ⊆ ℝ`. -/
def pmOneSet : Set ℝ := {-1, 1}

/-- Definitional expansion of `pmOneSet`. -/
theorem pmOneSet_def : pmOneSet = {-1, 1} := by rfl

@[simp, grind =]
theorem mem_pmOneSet {x : ℝ} : x ∈ pmOneSet ↔ x = -1 ∨ x = 1 := by simp [pmOneSet]

/-- Zero does not belong to `pmOneSet`. -/
theorem zero_notMem_pmOneSet : (0 : ℝ) ∉ pmOneSet := by simp

/-- The binary sign coefficient finset `{-1, 1} : Finset ℝ`. -/
noncomputable def pmOneFinset : Finset ℝ := {-1, 1}

/-- Definitional expansion of `pmOneFinset`. -/
theorem pmOneFinset_def : pmOneFinset = {-1, 1} := by rfl

@[simp]
theorem coe_pmOneFinset : (pmOneFinset : Set ℝ) = pmOneSet := by simp [pmOneFinset, pmOneSet]

@[simp]
theorem card_pmOneFinset : pmOneFinset.card = 2 := by
  rw [pmOneFinset]; exact Finset.card_pair (by norm_num)

/-- Vectors in `Fin k → ℝ` taking at most two real values. -/
def twoValuedVectors (k : ℕ) : Set (Fin k → ℝ) := {w | ∃ a b : ℝ, ∀ j, w j = a ∨ w j = b}

/-- Definitional expansion of `twoValuedVectors`. -/
theorem twoValuedVectors_def (k : ℕ) :
    twoValuedVectors k = {w | ∃ a b : ℝ, ∀ j, w j = a ∨ w j = b} := by rfl

@[simp, grind =]
theorem mem_twoValuedVectors {k : ℕ} {w : Fin k → ℝ} :
    w ∈ twoValuedVectors k ↔ ∃ a b : ℝ, ∀ j, w j = a ∨ w j = b := by rfl

/-- Vectors in `Fin k → ℝ` with all entries in `A`. -/
def coeffVectors (A : Set ℝ) (k : ℕ) : Set (Fin k → ℝ) := {w | ∀ j, w j ∈ A}

/-- Definitional expansion of `coeffVectors`. -/
theorem coeffVectors_def (A : Set ℝ) (k : ℕ) : coeffVectors A k = {w | ∀ j, w j ∈ A} := by rfl

@[simp, grind =]
theorem mem_coeffVectors {A : Set ℝ} {k : ℕ} {w : Fin k → ℝ} :
    w ∈ coeffVectors A k ↔ ∀ j, w j ∈ A := by rfl

/-- Monotonicity of `coeffVectors` in `A`. -/
theorem coeffVectors_mono {A₁ A₂ : Set ℝ} (hA : A₁ ⊆ A₂) (k : ℕ) :
    coeffVectors A₁ k ⊆ coeffVectors A₂ k := fun _ hw j ↦ hA (hw j)

/-- Every vector with entries in `{a, b}` is two-valued. -/
theorem coeffVectors_pair_subset_twoValuedVectors (a b : ℝ) (k : ℕ) :
    coeffVectors ({a, b} : Set ℝ) k ⊆ twoValuedVectors k := fun _ hw ↦ ⟨a, b, fun j ↦ hw j⟩

/-- Every vector in `coeffVectors pmOneSet k` is two-valued. -/
theorem coeffVectors_pmOneSet_subset_twoValuedVectors (k : ℕ) :
    coeffVectors pmOneSet k ⊆ twoValuedVectors k := by
  simpa [pmOneSet_def] using coeffVectors_pair_subset_twoValuedVectors (-1) 1 k

/-- `twoValuedVectors k` is the union of `coeffVectors {a, b} k` over all pairs `a, b : ℝ`. -/
theorem twoValuedVectors_eq_iUnion_pair (k : ℕ) :
    twoValuedVectors k = ⋃ (a : ℝ) (b : ℝ), coeffVectors ({a, b} : Set ℝ) k := by
  ext w; simp

/-- `twoValuedVectors k` coincides with the union of `coeffVectors {a, b} k` over distinct pairs
`a ≠ b` in `ℝ`. -/
theorem twoValuedVectors_eq_biUnion_ne (k : ℕ) :
    twoValuedVectors k = ⋃ (a : ℝ) (b : ℝ) (_ : a ≠ b), coeffVectors ({a, b} : Set ℝ) k := by
  ext w
  simp only [mem_twoValuedVectors, Set.mem_iUnion, mem_coeffVectors, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨a, b, hw⟩ ↦ ?_, fun ⟨a, b, _, hw⟩ ↦ ⟨a, b, hw⟩⟩
  by_cases hab : a = b
  · subst hab
    exact ⟨a, a + 1, by linarith, fun j ↦ Or.inl ((hw j).elim id id)⟩
  · exact ⟨a, b, hab, hw⟩

/-! ### 2. Linear computation protocols and linear-algebra interface -/

/-- A quantized linear computation protocol over `ℝ` for query vectors `w ∈ W ⊆ ℝ^k`, storing
`n` linearly encoded server values and accessing at most `l` servers per query. -/
structure LinearCompProtocol (k : ℕ) (W : Set (Fin k → ℝ)) (n l : ℕ) where
  /-- Linear encoding map from `Fin k → ℝ` to `Fin n → ℝ`. -/
  encode : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  /-- Queried server subset determined by `w ∈ W`. -/
  query : {w : Fin k → ℝ // w ∈ W} → Finset (Fin n)
  /-- Access bound `(query w).card ≤ l`. -/
  card_query_le : ∀ w, (query w).card ≤ l
  /-- Decoding map from downloaded entries to `ℝ`. -/
  decode : (w : {w : Fin k → ℝ // w ∈ W}) → (query w → ℝ) → ℝ
  /-- Correctness: decoding the queried entries of `encode x` returns `∑ j, w j * x j`. -/
  correct : ∀ (w : {w : Fin k → ℝ // w ∈ W}) (x : Fin k → ℝ),
    decode w (fun i ↦ encode x i.1) = ∑ j, w.1 j * x j

/-- An `A`-protocol supporting all coefficient vectors in `coeffVectors A k`. -/
abbrev AccessProtocol (A : Set ℝ) (k n l : ℕ) := LinearCompProtocol k (coeffVectors A k) n l

/-- A two-valued protocol supporting all vectors in `twoValuedVectors k`. -/
abbrev TwoValuedProtocol (k n l : ℕ) := LinearCompProtocol k (twoValuedVectors k) n l

/-- A protocol is systematic if every coordinate `x j` is stored uncoded at a distinct server. -/
def LinearCompProtocol.IsSystematic {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : Prop :=
  ∃ emb : Fin k ↪ Fin n, ∀ (x : Fin k → ℝ) (j : Fin k), P.encode x (emb j) = x j

/-- Definitional expansion of `LinearCompProtocol.IsSystematic`. -/
theorem LinearCompProtocol.isSystematic_def {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : P.IsSystematic =
      (∃ emb : Fin k ↪ Fin n, ∀ (x : Fin k → ℝ) (j : Fin k), P.encode x (emb j) = x j) := by rfl

@[simp, grind =]
theorem LinearCompProtocol.isSystematic_iff {k n l : ℕ} {W : Set (Fin k → ℝ)}
    {P : LinearCompProtocol k W n l} : P.IsSystematic ↔
      ∃ emb : Fin k ↪ Fin n, ∀ (x : Fin k → ℝ) (j : Fin k), P.encode x (emb j) = x j := by rfl

/-- A systematic protocol uses at least `k` servers. -/
theorem LinearCompProtocol.IsSystematic.le_nodes {k n l : ℕ} {W : Set (Fin k → ℝ)}
    {P : LinearCompProtocol k W n l} (hP : P.IsSystematic) : k ≤ n := by
  obtain ⟨emb, _⟩ := hP; simpa using Fintype.card_le_of_embedding emb

/-- A protocol has linear decoding if every decoded output is a linear combination of the
queried entries of `P.encode x`. -/
def LinearCompProtocol.HasLinearDecoding {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : Prop :=
  ∀ (w : {w // w ∈ W}), ∃ μ : Fin n → ℝ, (∀ i, i ∉ P.query w → μ i = 0) ∧
    ∀ x : Fin k → ℝ, P.decode w (fun i ↦ P.encode x i.1) = ∑ i ∈ P.query w, μ i * P.encode x i

/-- Definitional expansion of `LinearCompProtocol.HasLinearDecoding`. -/
theorem LinearCompProtocol.hasLinearDecoding_def {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : P.HasLinearDecoding =
      (∀ (w : {w // w ∈ W}), ∃ μ : Fin n → ℝ, (∀ i, i ∉ P.query w → μ i = 0) ∧
        ∀ x : Fin k → ℝ,
          P.decode w (fun i ↦ P.encode x i.1) = ∑ i ∈ P.query w, μ i * P.encode x i) := by rfl

@[simp, grind =]
theorem LinearCompProtocol.hasLinearDecoding_iff {k n l : ℕ} {W : Set (Fin k → ℝ)}
    {P : LinearCompProtocol k W n l} : P.HasLinearDecoding ↔
      ∀ (w : {w // w ∈ W}), ∃ μ : Fin n → ℝ, (∀ i, i ∉ P.query w → μ i = 0) ∧
        ∀ x : Fin k → ℝ,
          P.decode w (fun i ↦ P.encode x i.1) = ∑ i ∈ P.query w, μ i * P.encode x i := by rfl

/-- A protocol already stores the all-ones sum `∑ j, x j` if some server `idx : Fin n` encodes
`∑ j, x j` for all `x`. -/
def LinearCompProtocol.HasAllOnesServer {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : Prop :=
  ∃ idx : Fin n, ∀ x : Fin k → ℝ, P.encode x idx = ∑ j : Fin k, x j

/-- Definitional expansion of `LinearCompProtocol.HasAllOnesServer`. -/
theorem LinearCompProtocol.hasAllOnesServer_def {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) :
    P.HasAllOnesServer = (∃ idx : Fin n, ∀ x : Fin k → ℝ, P.encode x idx = ∑ j : Fin k, x j) := by
  rfl

@[simp, grind =]
theorem LinearCompProtocol.hasAllOnesServer_iff {k n l : ℕ} {W : Set (Fin k → ℝ)}
    {P : LinearCompProtocol k W n l} :
    P.HasAllOnesServer ↔ ∃ idx : Fin n, ∀ x : Fin k → ℝ, P.encode x idx = ∑ j : Fin k, x j := by
  rfl

/-- The `n × k` encoding matrix of `P`, with entry `(i, j)` given by `P.encode (Pi.single j 1) i`.
-/
def LinearCompProtocol.encodeMatrix {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ P.encode (Pi.single j 1) i

@[simp, grind =]
theorem LinearCompProtocol.encodeMatrix_apply {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (i : Fin n) (j : Fin k) :
    P.encodeMatrix i j = P.encode (Pi.single j 1) i := by rfl

/-- The `i`-th row of `P.encodeMatrix`. -/
def LinearCompProtocol.encodeRow {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (i : Fin n) : Fin k → ℝ := P.encodeMatrix i

@[simp, grind =]
theorem LinearCompProtocol.encodeRow_apply {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (i : Fin n) (j : Fin k) :
    P.encodeRow i j = P.encode (Pi.single j 1) i := by rfl

/-- Equality between `P.encodeRow i` and row `i` of `P.encodeMatrix`. -/
theorem LinearCompProtocol.encodeRow_eq {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (i : Fin n) : P.encodeRow i = P.encodeMatrix i := by rfl

/-- `P.encode x i` equals the dot product of row `i` of `P.encodeMatrix` with `x`. -/
theorem LinearCompProtocol.encode_apply_eq_sum_encodeMatrix {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (x : Fin k → ℝ) (i : Fin n) :
    P.encode x i = ∑ j : Fin k, P.encodeMatrix i j * x j := by
  have hx : x = ∑ j : Fin k, x j • Pi.single j (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, Finset.sum_apply, mul_comm]

/-- Under linear decoding, each `w ∈ W` is a linear combination of the queried rows of
`P.encodeMatrix`. -/
theorem LinearCompProtocol.HasLinearDecoding.exists_coeff_sum_eq {k n l : ℕ} {W : Set (Fin k → ℝ)}
    {P : LinearCompProtocol k W n l} (hP : P.HasLinearDecoding) (w : {w // w ∈ W}) :
    ∃ μ : Fin n → ℝ, (∀ i, i ∉ P.query w → μ i = 0) ∧
      ∀ j : Fin k, ∑ i ∈ P.query w, μ i * P.encodeMatrix i j = w.1 j := by
  obtain ⟨μ, hsupp, hdec⟩ := hP w
  refine ⟨μ, hsupp, fun j ↦ ?_⟩
  have h1 := hdec (Pi.single j 1); have h2 := P.correct w (Pi.single j 1); rw [h1] at h2
  simpa [LinearCompProtocol.encodeMatrix_apply, Pi.single_apply] using h2

/-- Under linear decoding, every `w ∈ W` belongs to `Submodule.span ℝ` of the queried rows of
`P.encodeMatrix`. -/
theorem LinearCompProtocol.HasLinearDecoding.mem_span_encodeRow {k n l : ℕ} {W : Set (Fin k → ℝ)}
    {P : LinearCompProtocol k W n l} (hP : P.HasLinearDecoding) (w : {w // w ∈ W}) :
    w.1 ∈ Submodule.span ℝ (P.encodeRow '' (P.query w : Set (Fin n))) := by
  obtain ⟨μ, _, hμ⟩ := hP.exists_coeff_sum_eq w
  have hw : w.1 = ∑ i ∈ P.query w, μ i • P.encodeRow i := by
    ext j; simp [Finset.sum_apply, LinearCompProtocol.encodeRow_apply, ← hμ j]
  rw [hw]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Appends a server storing `∑ j, x j` at `Fin.last n` to a linear encoder `enc`. -/
def appendAllOnes {k n : ℕ} (enc : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := Fin.snoc (enc x) (∑ j, x j)
  map_add' x y := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Finset.sum_add_distrib]
  map_smul' c x := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Finset.mul_sum]

@[simp]
theorem appendAllOnes_castSucc {k n : ℕ} (enc : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x : Fin k → ℝ) (i : Fin n) : appendAllOnes enc x (Fin.castSucc i) = enc x i := by
  simp [appendAllOnes]

@[simp]
theorem appendAllOnes_last {k n : ℕ} (enc : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x : Fin k → ℝ) : appendAllOnes enc x (Fin.last n) = ∑ j, x j := by
  simp [appendAllOnes]

/-! ### 3. Asymptotic and universal feasibility -/

/-- Asymptotic feasibility of `(α, β)` for a query-vector family `W`. -/
def IsFeasibleFamily (W : ∀ k, Set (Fin k → ℝ)) (α β : ℝ) : Prop :=
  ∃ (k n l : ℕ → ℕ), StrictMono k ∧
    (∀ i, Nonempty (LinearCompProtocol (k i) (W (k i)) (n i) (l i))) ∧
    Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))

/-- Definitional expansion of `IsFeasibleFamily`. -/
theorem isFeasibleFamily_def (W : ∀ k, Set (Fin k → ℝ)) (α β : ℝ) :
    IsFeasibleFamily W α β = (∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, Nonempty (LinearCompProtocol (k i) (W (k i)) (n i) (l i))) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β))) := by rfl

theorem isFeasibleFamily_iff {W : ∀ k, Set (Fin k → ℝ)} {α β : ℝ} :
    IsFeasibleFamily W α β ↔ ∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, Nonempty (LinearCompProtocol (k i) (W (k i)) (n i) (l i))) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β)) := by rfl

/-- `(α, β)` is `A`-feasible if it is feasible for `coeffVectors A`. -/
def IsFeasible (A : Set ℝ) (α β : ℝ) : Prop := IsFeasibleFamily (coeffVectors A) α β

/-- Definitional expansion of `IsFeasible`. -/
theorem isFeasible_def (A : Set ℝ) (α β : ℝ) :
    IsFeasible A α β = IsFeasibleFamily (coeffVectors A) α β := by rfl

theorem isFeasible_iff {A : Set ℝ} {α β : ℝ} :
    IsFeasible A α β ↔ IsFeasibleFamily (coeffVectors A) α β := by rfl

/-- `(α, β)` is two-valued feasible if it is feasible for `twoValuedVectors`. -/
def IsTwoValuedFeasible (α β : ℝ) : Prop := IsFeasibleFamily twoValuedVectors α β

/-- Definitional expansion of `IsTwoValuedFeasible`. -/
theorem isTwoValuedFeasible_def (α β : ℝ) :
    IsTwoValuedFeasible α β = IsFeasibleFamily twoValuedVectors α β := by rfl

theorem isTwoValuedFeasible_iff {α β : ℝ} :
    IsTwoValuedFeasible α β ↔ IsFeasibleFamily twoValuedVectors α β := by rfl

/-- Systematic `A`-feasibility witnessed by systematic `AccessProtocol A` instances. -/
def IsSystematicFeasible (A : Set ℝ) (α β : ℝ) : Prop :=
  ∃ (k n l : ℕ → ℕ), StrictMono k ∧
    (∀ i, ∃ P : AccessProtocol A (k i) (n i) (l i), P.IsSystematic) ∧
    Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))

/-- Definitional expansion of `IsSystematicFeasible`. -/
theorem isSystematicFeasible_def (A : Set ℝ) (α β : ℝ) :
    IsSystematicFeasible A α β = (∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ P : AccessProtocol A (k i) (n i) (l i), P.IsSystematic) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β))) := by rfl

theorem isSystematicFeasible_iff {A : Set ℝ} {α β : ℝ} :
    IsSystematicFeasible A α β ↔ ∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ P : AccessProtocol A (k i) (n i) (l i), P.IsSystematic) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β)) := by rfl

/-- Systematic `A`-feasibility implies `A`-feasibility. -/
theorem IsSystematicFeasible.isFeasible {A : Set ℝ} {α β : ℝ}
    (h : IsSystematicFeasible A α β) : IsFeasible A α β := by
  rcases h with ⟨k, n, l, hk, hP, hlim⟩
  exact ⟨k, n, l, hk, fun i ↦ ⟨(hP i).choose⟩, hlim⟩

/-- Linear-decoding `A`-feasibility witnessed by linearly-decodable `AccessProtocol A` instances. -/
def IsLinearDecFeasible (A : Set ℝ) (α β : ℝ) : Prop :=
  ∃ (k n l : ℕ → ℕ), StrictMono k ∧
    (∀ i, ∃ P : AccessProtocol A (k i) (n i) (l i), P.HasLinearDecoding) ∧
    Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))

/-- Definitional expansion of `IsLinearDecFeasible`. -/
theorem isLinearDecFeasible_def (A : Set ℝ) (α β : ℝ) :
    IsLinearDecFeasible A α β = (∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ P : AccessProtocol A (k i) (n i) (l i), P.HasLinearDecoding) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β))) := by rfl

theorem isLinearDecFeasible_iff {A : Set ℝ} {α β : ℝ} :
    IsLinearDecFeasible A α β ↔ ∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ P : AccessProtocol A (k i) (n i) (l i), P.HasLinearDecoding) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (α, β)) := by rfl

/-- Linear-decoding `A`-feasibility implies `A`-feasibility. -/
theorem IsLinearDecFeasible.isFeasible {A : Set ℝ} {α β : ℝ}
    (h : IsLinearDecFeasible A α β) : IsFeasible A α β := by
  rcases h with ⟨k, n, l, hk, hP, hlim⟩
  exact ⟨k, n, l, hk, fun i ↦ ⟨(hP i).choose⟩, hlim⟩

/-- Universal protocol feasibility: one shared sequence of linear encoders `enc i` (independent of
`A`) achieves redundancy ratio `α` and access ratio `β A` for every `A : Finset ℝ`. -/
def IsUniversalFeasible (α : ℝ) (β : Finset ℝ → ℝ) : Prop :=
  ∃ (k n : ℕ → ℕ) (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)),
    StrictMono k ∧ Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
    ∀ A : Finset ℝ, ∃ l : ℕ → ℕ,
      (∀ i, ∃ P : AccessProtocol (A : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
      Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (β A))

/-- Definitional expansion of `IsUniversalFeasible`. -/
theorem isUniversalFeasible_def (α : ℝ) (β : Finset ℝ → ℝ) :
    IsUniversalFeasible α β = (∃ (k n : ℕ → ℕ)
      (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)), StrictMono k ∧
      Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
      ∀ A : Finset ℝ, ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol (A : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (β A))) := by rfl

theorem isUniversalFeasible_iff {α : ℝ} {β : Finset ℝ → ℝ} :
    IsUniversalFeasible α β ↔ ∃ (k n : ℕ → ℕ)
      (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)), StrictMono k ∧
      Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
      ∀ A : Finset ℝ, ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol (A : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (β A)) := by rfl

/-- Systematic universal feasibility: one shared sequence of systematic encoders `enc i`
supports every `A : Finset ℝ` with redundancy ratio `α` and access ratio `β A`. -/
def IsSystematicUniversalFeasible (α : ℝ) (β : Finset ℝ → ℝ) : Prop :=
  ∃ (k n : ℕ → ℕ) (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)),
    StrictMono k ∧ (∀ i, ∃ emb : Fin (k i) ↪ Fin (n i), ∀ x j, enc i x (emb j) = x j) ∧
    Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
    ∀ A : Finset ℝ, ∃ l : ℕ → ℕ,
      (∀ i, ∃ P : AccessProtocol (A : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
      Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (β A))

/-- Definitional expansion of `IsSystematicUniversalFeasible`. -/
theorem isSystematicUniversalFeasible_def (α : ℝ) (β : Finset ℝ → ℝ) :
    IsSystematicUniversalFeasible α β = (∃ (k n : ℕ → ℕ)
      (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)), StrictMono k ∧
      (∀ i, ∃ emb : Fin (k i) ↪ Fin (n i), ∀ x j, enc i x (emb j) = x j) ∧
      Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
      ∀ A : Finset ℝ, ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol (A : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (β A))) := by rfl

theorem isSystematicUniversalFeasible_iff {α : ℝ} {β : Finset ℝ → ℝ} :
    IsSystematicUniversalFeasible α β ↔ ∃ (k n : ℕ → ℕ)
      (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)), StrictMono k ∧
      (∀ i, ∃ emb : Fin (k i) ↪ Fin (n i), ∀ x j, enc i x (emb j) = x j) ∧
      Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
      ∀ A : Finset ℝ, ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol (A : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (β A)) := by rfl

/-- Systematic universal feasibility implies universal feasibility. -/
theorem IsSystematicUniversalFeasible.isUniversalFeasible {α : ℝ} {β : Finset ℝ → ℝ}
    (h : IsSystematicUniversalFeasible α β) : IsUniversalFeasible α β := by
  rcases h with ⟨k, n, enc, hk, _, hn, hA⟩; exact ⟨k, n, enc, hk, hn, hA⟩

/-- Universal feasibility specializes to `(A : Set ℝ)`-feasibility at `(α, β A)`. -/
theorem IsUniversalFeasible.isFeasible {α : ℝ} {β : Finset ℝ → ℝ} (A : Finset ℝ)
    (h : IsUniversalFeasible α β) : IsFeasible (A : Set ℝ) α (β A) := by
  rcases h with ⟨k, n, enc, hk, hn, hA⟩; rcases hA A with ⟨l, hP, hl⟩
  exact ⟨k, n, l, hk, fun i ↦ ⟨(hP i).choose⟩, hn.prodMk_nhds hl⟩

/-- Systematic universal feasibility specializes to systematic `(A : Set ℝ)`-feasibility. -/
theorem IsSystematicUniversalFeasible.isSystematicFeasible {α : ℝ} {β : Finset ℝ → ℝ}
    (A : Finset ℝ) (h : IsSystematicUniversalFeasible α β) :
    IsSystematicFeasible (A : Set ℝ) α (β A) := by
  rcases h with ⟨k, n, enc, hk, hemb, hn, hA⟩; rcases hA A with ⟨l, hP, hl⟩
  refine ⟨k, n, l, hk, fun i ↦ ?_, hn.prodMk_nhds hl⟩
  obtain ⟨P, hPenc⟩ := hP i; obtain ⟨emb, he⟩ := hemb i
  exact ⟨P, ⟨emb, fun x j ↦ by simpa [hPenc] using he x j⟩⟩

end Papers.arxiv_2305_06101
