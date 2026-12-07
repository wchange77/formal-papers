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

public import Papers.arxiv_2409_09810.BlockPartition
public import Papers.arxiv_2409_09810.FiniteDifferences

/-!
# Grid Locality, PSF Block Sparsity, and Diagonal Block Dominance

Cardinal grid adjacency, Chebyshev neighborhood frames, finite-difference block-boundary and
extended-block pixel counts, PSF/Moore block sparsity, and `c`-diagonal block dominance for
Bayesian image deblurring on `n × n` Euclidean pixel grids.

## Main declarations

* `Papers.«arxiv-2409.09810».AreGridNeighbors`,
  `Papers.«arxiv-2409.09810».IsWithinChebyshevRadius`: cardinal (`ℓ₁ = 1`) grid adjacency (`≤ 4`
  neighbors) and Chebyshev (`ℓ_∞ ≤ r`) neighborhood frames (`≤ (2r + 1)²` sites).
* `Papers.«arxiv-2409.09810».vertBoundaryPixels`,
  `Papers.«arxiv-2409.09810».horizBoundaryPixels`,
  `Papers.«arxiv-2409.09810».blockBoundaryPixels`,
  `Papers.«arxiv-2409.09810».blockActivePixels`: finite-difference block-boundary (`≤ 2m`),
  active-pixel overlap bounds (`≤ m` for cardinal neighbors, `≤ 1` for diagonal Moore neighbors,
  `0` outside Chebyshev radius `1`, total off-diagonal sum `≤ 8m`), and active extended-block
  count `≤ (m + 2)²`.
* `Papers.«arxiv-2409.09810».HasPSFLocality`,
  `Papers.«arxiv-2409.09810».HasMooreBlockSparsity`: pixel-level PSF Chebyshev locality and Moore
  (`3 × 3`) block sparsity, implying radius-`2` sparsity of `Aᵀ * A`, uniform block norm bounds
  `≤ 9 * CA²`, and column norm bounds `≤ 3 * CA`.
* `Papers.«arxiv-2409.09810».IsBlockDiagDominant`: `c`-diagonal block dominance, proving
  `c * ‖x‖² ≤ ⟪x, C x⟫_ℝ`, `isBlockDiagDominant_of_isSymm`, diagonal entry bounds, and nontrivial
  positive/negative witnesses.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 2.1 (line 263) and Section 5
  (`\label{lem:cond_one_pixel}`, lines 521–546): PSF Chebyshev frames of radius `r` and `2r`.
* Section 3 (`\label{def:local}`, lines 428–437): `c`-diagonal block dominance.
* Appendix A.1 (`\label{eq:Pf_ctr1}`–`\label{eq:pf_ref2}`, lines 999–1005, and
  `\label{eq:phi_Hess_bound}`–`\label{eq:diag_dominant}`, lines 1079–1131): `(m + 2)²` active
  pixels per block and off-diagonal block coupling pixel counts.

## Formalization notes

* In the proof of `\label{lem:PoisGrad}` (lines 1079–1092 of `arXiv:2409.09810`), for anti-diagonal
  Moore neighbor blocks `i = (c₀, r₀ + 1)` and `j = (c₀ + 1, r₀)`, the mixed outer-product term in
  `\label{eq:phi_Hess}` at the corner pixel `(c₀ m + m - 1, r₀ m + m - 1)` need not vanish, whereas
  cardinal neighbor blocks share at most `m` (rather than `2m`) active boundary pixels. Summing over
  all `k ≠ j` gives at most `4m + 4 ≤ 8m` shared active pixels
  (`sum_card_blockActivePixels_inter_le`), preserving the off-diagonal Hessian row bound
  `32 m δ ε^{-1/2}` in `\label{eq:diag_dominant}`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_09810

section GridLocality

/-- Cardinal (`ℓ₁`-distance `1`) adjacency on `Fin k × Fin k`. -/
def AreGridNeighbors {k : ℕ} (i j : Fin k × Fin k) : Prop :=
  |(i.1 : ℤ) - j.1| + |(i.2 : ℤ) - j.2| = 1

/-- Computable decidability for `AreGridNeighbors`. -/
instance instDecidableAreGridNeighbors {k : ℕ} (i j : Fin k × Fin k) :
    Decidable (AreGridNeighbors i j) :=
  inferInstanceAs (Decidable (|(i.1 : ℤ) - j.1| + |(i.2 : ℤ) - j.2| = 1))

/-- Defining formula for `AreGridNeighbors`. -/
theorem areGridNeighbors_def {k : ℕ} (i j : Fin k × Fin k) :
    AreGridNeighbors i j = (|(i.1 : ℤ) - j.1| + |(i.2 : ℤ) - j.2| = 1) := by rfl

@[simp, grind =] theorem areGridNeighbors_iff {k : ℕ} (i j : Fin k × Fin k) :
    AreGridNeighbors i j ↔ |(i.1 : ℤ) - j.1| + |(i.2 : ℤ) - j.2| = 1 := by rfl

/-- Symmetry of `AreGridNeighbors`. -/
theorem AreGridNeighbors.symm {k : ℕ} {i j : Fin k × Fin k} (h : AreGridNeighbors i j) :
    AreGridNeighbors j i := by
  rw [areGridNeighbors_iff] at h ⊢; rwa [abs_sub_comm (j.1 : ℤ), abs_sub_comm (j.2 : ℤ)]

/-- Commutativity of `AreGridNeighbors`. -/
theorem areGridNeighbors_comm {k : ℕ} (i j : Fin k × Fin k) :
    AreGridNeighbors i j ↔ AreGridNeighbors j i := ⟨AreGridNeighbors.symm, AreGridNeighbors.symm⟩

/-- `AreGridNeighbors` is irreflexive on `Fin k × Fin k`. -/
theorem areGridNeighbors_irrefl {k : ℕ} (i : Fin k × Fin k) : ¬ AreGridNeighbors i i := by
  simp [AreGridNeighbors]

/-- Cardinal grid neighbors are distinct sites. -/
theorem AreGridNeighbors.ne {k : ℕ} {i j : Fin k × Fin k} (h : AreGridNeighbors i j) : i ≠ j :=
  fun heq ↦ areGridNeighbors_irrefl i (heq ▸ h)

/-- Positive witness for `AreGridNeighbors` on `Fin 2 × Fin 2`. -/
theorem exists_areGridNeighbors_fin_two :
    ∃ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), AreGridNeighbors p.1 p.2 := ⟨((0, 0), (0, 1)), by simp⟩

/-- Negative witness for `AreGridNeighbors` on `Fin 2 × Fin 2`. -/
theorem exists_not_areGridNeighbors_fin_two :
    ∃ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ¬ AreGridNeighbors p.1 p.2 :=
  ⟨((0, 0), (1, 1)), by simp⟩

/-- Every grid site in `Fin k × Fin k` has at most `4` cardinal neighbors. -/
theorem card_areGridNeighbors_le_four {k : ℕ} (i : Fin k × Fin k) :
    (Finset.univ.filter (AreGridNeighbors i)).card ≤ 4 := by
  let dirs : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  have hdirs : dirs.card ≤ 4 := by
    dsimp only [dirs]
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (by simp) 1)
  refine (Finset.card_le_card_of_injOn
    (fun j : Fin k × Fin k ↦ ((i.1 : ℤ) - j.1, (i.2 : ℤ) - j.2)) ?_ ?_).trans hdirs
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      areGridNeighbors_iff, ← Int.natCast_natAbs] at hj
    have hcases : ((i.1 : ℤ) - j.1 = 1 ∧ (i.2 : ℤ) - j.2 = 0) ∨
        ((i.1 : ℤ) - j.1 = -1 ∧ (i.2 : ℤ) - j.2 = 0) ∨
        ((i.1 : ℤ) - j.1 = 0 ∧ (i.2 : ℤ) - j.2 = 1) ∨
        ((i.1 : ℤ) - j.1 = 0 ∧ (i.2 : ℤ) - j.2 = -1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [dirs, h1, h2]
  · intro j₁ _ j₂ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Chebyshev (`ℓ_∞`) neighborhood relation of radius `r` on `Fin k × Fin k`. -/
def IsWithinChebyshevRadius {k : ℕ} (r : ℕ) (p q : Fin k × Fin k) : Prop :=
  |(p.1 : ℤ) - q.1| ≤ r ∧ |(p.2 : ℤ) - q.2| ≤ r

/-- Computable decidability for `IsWithinChebyshevRadius`. -/
instance instDecidableIsWithinChebyshevRadius {k : ℕ} (r : ℕ) (p q : Fin k × Fin k) :
    Decidable (IsWithinChebyshevRadius r p q) :=
  inferInstanceAs (Decidable (|(p.1 : ℤ) - q.1| ≤ r ∧ |(p.2 : ℤ) - q.2| ≤ r))

/-- Defining formula for `IsWithinChebyshevRadius`. -/
theorem isWithinChebyshevRadius_def {k : ℕ} (r : ℕ) (p q : Fin k × Fin k) :
    IsWithinChebyshevRadius r p q = (|(p.1 : ℤ) - q.1| ≤ r ∧ |(p.2 : ℤ) - q.2| ≤ r) := by rfl

@[simp, grind =] theorem isWithinChebyshevRadius_iff {k : ℕ} (r : ℕ) (p q : Fin k × Fin k) :
    IsWithinChebyshevRadius r p q ↔ |(p.1 : ℤ) - q.1| ≤ r ∧ |(p.2 : ℤ) - q.2| ≤ r := by rfl

/-- `IsWithinChebyshevRadius` is reflexive for every radius `r`. -/
theorem isWithinChebyshevRadius_refl {k : ℕ} (r : ℕ) (p : Fin k × Fin k) :
    IsWithinChebyshevRadius r p p := by simp

/-- Symmetry of `IsWithinChebyshevRadius`. -/
theorem IsWithinChebyshevRadius.symm {k r : ℕ} {p q : Fin k × Fin k}
    (h : IsWithinChebyshevRadius r p q) : IsWithinChebyshevRadius r q p := by
  rw [isWithinChebyshevRadius_iff] at h ⊢; rwa [abs_sub_comm (q.1 : ℤ), abs_sub_comm (q.2 : ℤ)]

/-- Commutativity of `IsWithinChebyshevRadius`. -/
theorem isWithinChebyshevRadius_comm {k : ℕ} (r : ℕ) (p q : Fin k × Fin k) :
    IsWithinChebyshevRadius r p q ↔ IsWithinChebyshevRadius r q p :=
  ⟨IsWithinChebyshevRadius.symm, IsWithinChebyshevRadius.symm⟩

/-- Triangle inequality for `IsWithinChebyshevRadius` with additive radii `r₁ + r₂`. -/
theorem IsWithinChebyshevRadius.trans_add {k r₁ r₂ : ℕ} {p q s : Fin k × Fin k}
    (h₁ : IsWithinChebyshevRadius r₁ p q) (h₂ : IsWithinChebyshevRadius r₂ q s) :
    IsWithinChebyshevRadius (r₁ + r₂) p s := by
  rw [isWithinChebyshevRadius_iff] at h₁ h₂ ⊢
  push_cast
  simp only [← Int.natCast_natAbs] at h₁ h₂ ⊢
  omega

/-- Monotonicity of `IsWithinChebyshevRadius` in the radius. -/
theorem IsWithinChebyshevRadius.mono {k r₁ r₂ : ℕ} {p q : Fin k × Fin k}
    (hr : r₁ ≤ r₂) (h : IsWithinChebyshevRadius r₁ p q) : IsWithinChebyshevRadius r₂ p q := by
  rw [isWithinChebyshevRadius_iff] at h ⊢
  exact ⟨h.1.trans (by exact_mod_cast hr), h.2.trans (by exact_mod_cast hr)⟩

/-- Cardinal grid neighbors lie within Chebyshev radius `1`. -/
theorem AreGridNeighbors.isWithinChebyshevRadius_one {k : ℕ} {i j : Fin k × Fin k}
    (h : AreGridNeighbors i j) : IsWithinChebyshevRadius 1 i j := by
  simp only [areGridNeighbors_iff, ← Int.natCast_natAbs] at h
  simp only [isWithinChebyshevRadius_iff, ← Int.natCast_natAbs]; omega

/-- Positive witness for `IsWithinChebyshevRadius 1` on `Fin 4 × Fin 4`. -/
theorem exists_isWithinChebyshevRadius_one_fin_four :
    ∃ p : (Fin 4 × Fin 4) × (Fin 4 × Fin 4), IsWithinChebyshevRadius 1 p.1 p.2 :=
  ⟨((0, 0), (1, 1)), by simp⟩

/-- Negative witness for `IsWithinChebyshevRadius 1` on `Fin 4 × Fin 4`. -/
theorem exists_not_isWithinChebyshevRadius_one_fin_four :
    ∃ p : (Fin 4 × Fin 4) × (Fin 4 × Fin 4), ¬ IsWithinChebyshevRadius 1 p.1 p.2 :=
  ⟨((0, 0), (2, 0)), by simp⟩

/-- Every Chebyshev ball of radius `r` in `Fin k × Fin k` contains at most `(2 * r + 1) ^ 2`
grid points. -/
theorem card_isWithinChebyshevRadius_le {k : ℕ} (r : ℕ) (i : Fin k × Fin k) :
    (Finset.univ.filter (IsWithinChebyshevRadius r i)).card ≤ (2 * r + 1) ^ 2 := by
  let f : Fin k × Fin k → Fin (2 * r + 1) × Fin (2 * r + 1) := fun j ↦
    if hj : IsWithinChebyshevRadius r i j then
      (⟨((j.1 : ℤ) - i.1 + r).toNat, by
          simp only [isWithinChebyshevRadius_iff, ← Int.natCast_natAbs] at hj; omega⟩,
       ⟨((j.2 : ℤ) - i.2 + r).toNat, by
          simp only [isWithinChebyshevRadius_iff, ← Int.natCast_natAbs] at hj; omega⟩)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq (by simp [sq])
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  dsimp only [f] at heq; simp only [hj₁, hj₂, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
  simp only [isWithinChebyshevRadius_iff, ← Int.natCast_natAbs] at hj₁ hj₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every Moore neighborhood (`IsWithinChebyshevRadius 1`) contains at most `9` grid sites. -/
theorem card_isWithinChebyshevRadius_one_le {k : ℕ} (i : Fin k × Fin k) :
    (Finset.univ.filter (IsWithinChebyshevRadius 1 i)).card ≤ 9 := by
  simpa using card_isWithinChebyshevRadius_le 1 i

/-- Every radius-`2` Chebyshev ball contains at most `25` grid sites. -/
theorem card_isWithinChebyshevRadius_two_le {k : ℕ} (i : Fin k × Fin k) :
    (Finset.univ.filter (IsWithinChebyshevRadius 2 i)).card ≤ 25 := by
  simpa using card_isWithinChebyshevRadius_le 2 i

/-! ### Finite-Difference Block-Boundary and Extended-Block Pixel Counts -/

/-- Pixels `α` whose vertical finite-difference row touches both block `i` and block `j`. -/
noncomputable def vertBoundaryPixels {n m : ℕ} (hm : m ∣ n)
    (i j : Fin (n / m) × Fin (n / m)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun α ↦
    imageBlock hm i (WithLp.toLp 2 (vertDiff n α)) ≠ 0 ∧
      imageBlock hm j (WithLp.toLp 2 (vertDiff n α)) ≠ 0

@[simp] theorem mem_vertBoundaryPixels {n m : ℕ} (hm : m ∣ n)
    (i j : Fin (n / m) × Fin (n / m)) (α : Fin n × Fin n) :
    α ∈ vertBoundaryPixels hm i j ↔
      imageBlock hm i (WithLp.toLp 2 (vertDiff n α)) ≠ 0 ∧
        imageBlock hm j (WithLp.toLp 2 (vertDiff n α)) ≠ 0 := by
  simp [vertBoundaryPixels]

/-- Pixels `α` whose horizontal finite-difference row touches both block `i` and block `j`. -/
noncomputable def horizBoundaryPixels {n m : ℕ} (hm : m ∣ n)
    (i j : Fin (n / m) × Fin (n / m)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun α ↦
    imageBlock hm i (WithLp.toLp 2 (horizDiff n α)) ≠ 0 ∧
      imageBlock hm j (WithLp.toLp 2 (horizDiff n α)) ≠ 0

@[simp] theorem mem_horizBoundaryPixels {n m : ℕ} (hm : m ∣ n)
    (i j : Fin (n / m) × Fin (n / m)) (α : Fin n × Fin n) :
    α ∈ horizBoundaryPixels hm i j ↔
      imageBlock hm i (WithLp.toLp 2 (horizDiff n α)) ≠ 0 ∧
        imageBlock hm j (WithLp.toLp 2 (horizDiff n α)) ≠ 0 := by
  simp [horizBoundaryPixels]

/-- Union of vertical and horizontal block-boundary pixels between blocks `i` and `j`. -/
noncomputable def blockBoundaryPixels {n m : ℕ} (hm : m ∣ n)
    (i j : Fin (n / m) × Fin (n / m)) : Finset (Fin n × Fin n) :=
  vertBoundaryPixels hm i j ∪ horizBoundaryPixels hm i j

@[simp] theorem mem_blockBoundaryPixels {n m : ℕ} (hm : m ∣ n)
    (i j : Fin (n / m) × Fin (n / m)) (α : Fin n × Fin n) :
    α ∈ blockBoundaryPixels hm i j ↔
      α ∈ vertBoundaryPixels hm i j ∨ α ∈ horizBoundaryPixels hm i j := by
  simp [blockBoundaryPixels]

/-- Pixels `α` whose vertical or horizontal finite-difference row touches block `j`. -/
noncomputable def blockActivePixels {n m : ℕ} (hm : m ∣ n)
    (j : Fin (n / m) × Fin (n / m)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun α ↦
    imageBlock hm j (WithLp.toLp 2 (vertDiff n α)) ≠ 0 ∨
      imageBlock hm j (WithLp.toLp 2 (horizDiff n α)) ≠ 0

@[simp] theorem mem_blockActivePixels {n m : ℕ} (hm : m ∣ n)
    (j : Fin (n / m) × Fin (n / m)) (α : Fin n × Fin n) :
    α ∈ blockActivePixels hm j ↔
      imageBlock hm j (WithLp.toLp 2 (vertDiff n α)) ≠ 0 ∨
        imageBlock hm j (WithLp.toLp 2 (horizDiff n α)) ≠ 0 := by
  simp [blockActivePixels]

private lemma vertDiff_imageBlock_ne_zero_bounds {n m : ℕ} (hm : m ∣ n)
    {k : Fin (n / m) × Fin (n / m)} {α : Fin n × Fin n}
    (hne : imageBlock hm k (WithLp.toLp 2 (vertDiff n α)) ≠ 0) :
    k.1.1 * m ≤ α.1.1 ∧ α.1.1 < (k.1.1 + 1) * m ∧
      k.2.1 * m ≤ α.2.1 + 1 ∧ α.2.1 < (k.2.1 + 1) * m ∧
      (α.2.1 < k.2.1 * m → α.2.1 + 1 = k.2.1 * m) := by
  have hex : ∃ u : Fin m × Fin m, vertDiff n α (blockPixelEquiv hm (k, u)) ≠ 0 := by
    by_contra hall
    refine hne ?_
    ext u
    rw [imageBlock_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
    exact not_not.mp (not_exists.mp hall u)
  obtain ⟨u, hu⟩ := hex
  rw [vertDiff_apply, finDiff1D_apply] at hu
  by_cases h1 : α.1 = (blockPixelEquiv hm (k, u)).1
  · simp only [h1, ↓reduceIte] at hu
    have hc : α.1.1 = k.1.1 * m + u.1.1 := by
      simpa [blockPixelEquiv_apply] using congr_arg Fin.val h1
    have hr : α.2.1 = k.2.1 * m + u.2.1 ∨ α.2.1 + 1 = k.2.1 * m + u.2.1 := by
      by_cases h2 : α.2 = (blockPixelEquiv hm (k, u)).2
      · left; simpa [blockPixelEquiv_apply] using congr_arg Fin.val h2
      · by_cases h3 : α.2.1 + 1 = (blockPixelEquiv hm (k, u)).2.1
        · right; simpa [blockPixelEquiv_apply] using h3
        · simp only [h2, h3, ↓reduceIte] at hu; exact absurd rfl hu
    have := u.1.2; have := u.2.2
    have : (k.1.1 + 1) * m = k.1.1 * m + m := by ring
    have : (k.2.1 + 1) * m = k.2.1 * m + m := by ring
    omega
  · simp only [h1, ↓reduceIte] at hu; exact absurd rfl hu

private lemma imageBlock_horizDiff_ne_zero_iff_swap {n m : ℕ} (hm : m ∣ n)
    (k : Fin (n / m) × Fin (n / m)) (α : Fin n × Fin n) :
    imageBlock hm k (WithLp.toLp 2 (horizDiff n α)) ≠ 0 ↔
      imageBlock hm k.swap (WithLp.toLp 2 (vertDiff n α.swap)) ≠ 0 := by
  have hzero : ∀ (M : Fin n × Fin n → ℝ) (b : Fin (n / m) × Fin (n / m)),
      imageBlock hm b (WithLp.toLp 2 M) = 0 ↔ ∀ u, M (blockPixelEquiv hm (b, u)) = 0 :=
    fun M b ↦ ⟨fun h u ↦ by
        have hu := congr_fun (congr_arg WithLp.ofLp h) u
        rwa [imageBlock_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] at hu,
      fun h ↦ by
        ext u
        rw [imageBlock_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
        exact h u⟩
  rw [ne_eq, ne_eq, hzero, hzero]
  refine not_congr ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have hswap := h u.swap
    have hsw : blockPixelEquiv hm (k, u.swap) = (blockPixelEquiv hm (k.swap, u)).swap := by
      ext <;> simp
    rw [hsw, horizDiff_eq_vertDiff_swap] at hswap
    simpa using hswap
  · have hsw : blockPixelEquiv hm (k, u) = (blockPixelEquiv hm (k.swap, u.swap)).swap := by
      ext <;> simp
    rw [hsw, horizDiff_eq_vertDiff_swap]
    simpa using h u.swap

private lemma mem_blockActivePixels_bounds {n m : ℕ} (hm : m ∣ n)
    {k : Fin (n / m) × Fin (n / m)} {α : Fin n × Fin n}
    (hα : α ∈ blockActivePixels hm k) :
    k.1.1 * m ≤ α.1.1 + 1 ∧ α.1.1 < (k.1.1 + 1) * m ∧
      k.2.1 * m ≤ α.2.1 + 1 ∧ α.2.1 < (k.2.1 + 1) * m ∧
      (α.1.1 < k.1.1 * m → k.2.1 * m ≤ α.2.1) ∧
      (α.2.1 < k.2.1 * m → k.1.1 * m ≤ α.1.1) := by
  rw [mem_blockActivePixels, imageBlock_horizDiff_ne_zero_iff_swap] at hα
  rcases hα with hv | hh
  · obtain ⟨h1, h2, h3, h4, _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hv
    exact ⟨by omega, h2, h3, h4, fun hlt ↦ by omega, fun _ ↦ h1⟩
  · obtain ⟨h1, h2, h3, h4, _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hh
    dsimp at h1 h2 h3 h4
    exact ⟨h3, h4, by omega, h2, fun _ ↦ h1, fun hlt ↦ by omega⟩

private lemma horizBoundaryPixels_eq_map_swap {n m : ℕ} (hm : m ∣ n)
    (i j : Fin (n / m) × Fin (n / m)) :
    horizBoundaryPixels hm i j =
      (vertBoundaryPixels hm i.swap j.swap).map ⟨Prod.swap, Prod.swap_injective⟩ := by
  classical
  ext α
  simp only [mem_horizBoundaryPixels, mem_vertBoundaryPixels, Finset.mem_map,
    Function.Embedding.coeFn_mk, imageBlock_horizDiff_ne_zero_iff_swap]
  exact ⟨fun h ↦ ⟨α.swap, h, Prod.swap_swap α⟩, by rintro ⟨β, hβ, rfl⟩; simpa using hβ⟩

private lemma vertBoundaryPixels_mem_areGridNeighbors {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) {α : Fin n × Fin n}
    (hα : α ∈ vertBoundaryPixels hm i j) : AreGridNeighbors i j := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rcases zero_dvd_iff.mp hm with rfl; exact α.1.elim0
    · exact hpos
  rw [mem_vertBoundaryPixels] at hα
  obtain ⟨hci1, hci2, hri1, hri2, _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hα.1
  obtain ⟨hcj1, hcj2, hrj1, hrj2, _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hα.2
  have hc_eq : i.1.1 = j.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right m (show i.1.1 + 1 ≤ j.1.1 by omega); omega
    · have := Nat.mul_le_mul_right m (show j.1.1 + 1 ≤ i.1.1 by omega); omega
  have hr_ne : i.2.1 ≠ j.2.1 := fun h ↦ hij (Prod.ext (Fin.ext hc_eq) (Fin.ext h))
  rw [areGridNeighbors_iff]
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · have hnot2 : ¬ (i.2.1 + 2 ≤ j.2.1) := fun h2 ↦ by
      have := Nat.mul_le_mul_right m h2
      have : (i.2.1 + 2) * m = (i.2.1 + 1) * m + m := by ring
      omega
    have hj_eq : j.2.1 = i.2.1 + 1 := by omega
    rw [hc_eq, hj_eq]; push_cast; norm_num
  · have hnot2 : ¬ (j.2.1 + 2 ≤ i.2.1) := fun h2 ↦ by
      have := Nat.mul_le_mul_right m h2
      have : (j.2.1 + 2) * m = (j.2.1 + 1) * m + m := by ring
      omega
    have hi_eq : i.2.1 = j.2.1 + 1 := by omega
    rw [hc_eq, hi_eq]; push_cast; norm_num

/-- Distinct blocks `i ≠ j` that are not cardinal grid neighbors share zero directional
finite-difference boundary pixels. -/
theorem blockBoundaryPixels_eq_empty_of_not_areGridNeighbors {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) (hnot : ¬ AreGridNeighbors i j) :
    blockBoundaryPixels hm i j = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ hnot ?_
  rw [mem_blockBoundaryPixels] at hα
  rcases hα with hv | hh
  · exact vertBoundaryPixels_mem_areGridNeighbors hm hij hv
  · rw [horizBoundaryPixels_eq_map_swap, Finset.mem_map] at hh
    rcases hh with ⟨β, hβ, _⟩
    have hswap_ne : i.swap ≠ j.swap := fun h ↦ hij (Prod.swap_injective h)
    have hadj := vertBoundaryPixels_mem_areGridNeighbors hm hswap_ne hβ
    rw [areGridNeighbors_iff] at hadj ⊢; dsimp at hadj; linarith

private lemma card_vertBoundaryPixels_le {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) :
    (vertBoundaryPixels hm i j).card ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rcases zero_dvd_iff.mp hm with rfl; exact i.1.elim0
  refine (Finset.card_le_card_of_injOn
    (fun α : Fin n × Fin n ↦ (⟨α.1.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq (by simp)
  intro α₁ hα₁ α₂ hα₂ heq
  simp only [Finset.mem_coe, mem_vertBoundaryPixels] at hα₁ hα₂
  obtain ⟨hc1i, hc2i, hr1i, hr2i, _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hα₁.1
  obtain ⟨_, _, hr1j, hr2j, _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hα₁.2
  obtain ⟨hc1i', hc2i', hr1i', hr2i', _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hα₂.1
  obtain ⟨_, _, hr1j', hr2j', _⟩ := vertDiff_imageBlock_ne_zero_bounds hm hα₂.2
  have hmod : α₁.1.1 % m = α₂.1.1 % m := Fin.mk.inj heq
  have hc_eq_ij : i.1.1 = j.1.1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right m (show i.1.1 + 1 ≤ j.1.1 by omega); omega
    · have := Nat.mul_le_mul_right m (show j.1.1 + 1 ≤ i.1.1 by omega); omega
  have hmi : (i.1.1 + 1) * m = i.1.1 * m + m := by ring
  have hrem : ∀ a : ℕ, i.1.1 * m ≤ a → a < (i.1.1 + 1) * m → a % m = a - i.1.1 * m := by
    intro a ha1 ha2
    conv_lhs => rw [show a = (a - i.1.1 * m) + i.1.1 * m by omega]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hc_eq : α₁.1.1 = α₂.1.1 := by
    have := hrem α₁.1.1 hc1i hc2i; have := hrem α₂.1.1 hc1i' hc2i'; omega
  have hr_ne : i.2.1 ≠ j.2.1 := fun h ↦ hij (Prod.ext (Fin.ext hc_eq_ij) (Fin.ext h))
  have hr_eq : α₁.2.1 = α₂.2.1 := by
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · have := Nat.mul_le_mul_right m (show i.2.1 + 1 ≤ j.2.1 by omega); omega
    · have := Nat.mul_le_mul_right m (show j.2.1 + 1 ≤ i.2.1 by omega); omega
  exact Prod.ext (Fin.ext hc_eq) (Fin.ext hr_eq)

/-- Between any two distinct blocks `i ≠ j`, at most `2 * m` pixels have directional
finite-difference rows coupling `i` and `j`. -/
theorem card_blockBoundaryPixels_le_two_mul {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) :
    (blockBoundaryPixels hm i j).card ≤ 2 * m := by
  have hswap_ne : i.swap ≠ j.swap := fun h ↦ hij (Prod.swap_injective h)
  calc (blockBoundaryPixels hm i j).card
      ≤ (vertBoundaryPixels hm i j).card + (horizBoundaryPixels hm i j).card :=
      Finset.card_union_le _ _
    _ = (vertBoundaryPixels hm i j).card + (vertBoundaryPixels hm i.swap j.swap).card := by
      rw [horizBoundaryPixels_eq_map_swap, Finset.card_map]
    _ ≤ m + m := Nat.add_le_add (card_vertBoundaryPixels_le hm hij)
      (card_vertBoundaryPixels_le hm hswap_ne)
    _ = 2 * m := (two_mul m).symm

/-- Blocks outside Chebyshev radius `1` share zero active finite-difference pixels. -/
theorem blockActivePixels_inter_eq_empty_of_not_chebyshev_one {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hnot : ¬ IsWithinChebyshevRadius 1 i j) :
    blockActivePixels hm i ∩ blockActivePixels hm j = ∅ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rcases zero_dvd_iff.mp hm with rfl; exact i.1.elim0
  refine Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ hnot ?_
  obtain ⟨hi_c1, hi_c2, hi_r1, hi_r2, _, _⟩ :=
    mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα).1
  obtain ⟨hj_c1, hj_c2, hj_r1, hj_r2, _, _⟩ :=
    mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα).2
  clear hα
  rw [isWithinChebyshevRadius_iff, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
  have hcoord : ∀ (a b p : ℕ), a * m ≤ p + 1 → p < (a + 1) * m →
      b * m ≤ p + 1 → p < (b + 1) * m → Int.natAbs ((a : ℤ) - b) ≤ 1 := by
    intro a b p ha1 ha2 hb1 hb2
    have ham : (a + 1) * m = a * m + m := by ring
    have hbm : (b + 1) * m = b * m + m := by ring
    by_contra hgt
    rcases (by omega : a + 2 ≤ b ∨ b + 2 ≤ a) with hle | hle
    · have := Nat.mul_le_mul_right m hle
      have : (a + 2) * m = a * m + m + m := by ring
      omega
    · have := Nat.mul_le_mul_right m hle
      have : (b + 2) * m = b * m + m + m := by ring
      omega
  exact ⟨by exact_mod_cast hcoord i.1.1 j.1.1 α.1.1 hi_c1 hi_c2 hj_c1 hj_c2,
    by exact_mod_cast hcoord i.2.1 j.2.1 α.2.1 hi_r1 hi_r2 hj_r1 hj_r2⟩

private lemma mem_blockActivePixels_swap {n m : ℕ} (hm : m ∣ n)
    (k : Fin (n / m) × Fin (n / m)) (α : Fin n × Fin n) :
    α ∈ blockActivePixels hm k ↔ α.swap ∈ blockActivePixels hm k.swap := by
  rw [mem_blockActivePixels, mem_blockActivePixels, imageBlock_horizDiff_ne_zero_iff_swap hm k α,
    imageBlock_horizDiff_ne_zero_iff_swap hm k.swap α.swap, Prod.swap_swap, Prod.swap_swap, or_comm]

private lemma card_blockActivePixels_inter_le_of_col_succ {n m : ℕ} (hm : m ∣ n) (hm_pos : 0 < m)
    {i j : Fin (n / m) × Fin (n / m)} (hc_eq : i.1.1 = j.1.1) (hr : j.2.1 = i.2.1 + 1) :
    (blockActivePixels hm i ∩ blockActivePixels hm j).card ≤ m := by
  classical
  refine (Finset.card_le_card_of_injOn
    (fun α : Fin n × Fin n ↦ (⟨α.1.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq (by simp)
  intro α₁ hα₁ α₂ hα₂ heq
  have hi1 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₁).1
  have hj1 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₁).2
  have hi2 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₂).1
  have hj2 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₂).2
  clear hα₁ hα₂
  rcases hi1 with ⟨_, hi1_c2, _, hi1_r2, _, _⟩
  rcases hj1 with ⟨_, _, hj1_r1, _, _, hj1_imp2⟩
  rcases hi2 with ⟨_, hi2_c2, _, hi2_r2, _, _⟩
  rcases hj2 with ⟨_, _, hj2_r1, _, _, hj2_imp2⟩
  have hmod : α₁.1.1 % m = α₂.1.1 % m := Fin.mk.inj heq
  clear heq
  have hmi : (i.1.1 + 1) * m = i.1.1 * m + m := by ring
  have hrem : ∀ a : ℕ, i.1.1 * m ≤ a → a < (i.1.1 + 1) * m → a % m = a - i.1.1 * m := by
    intro a ha1 ha2
    conv_lhs => rw [show a = (a - i.1.1 * m) + i.1.1 * m by omega]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hr] at hj1_r1 hj2_r1 hj1_imp2 hj2_imp2
  have hr1 : α₁.2.1 + 1 = (i.2.1 + 1) * m := by omega
  have hr2 : α₂.2.1 + 1 = (i.2.1 + 1) * m := by omega
  have hc1_ge : i.1.1 * m ≤ α₁.1.1 := hc_eq ▸ hj1_imp2 (by omega)
  have hc2_ge : i.1.1 * m ≤ α₂.1.1 := hc_eq ▸ hj2_imp2 (by omega)
  have := hrem α₁.1.1 hc1_ge hi1_c2; have := hrem α₂.1.1 hc2_ge hi2_c2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Cardinal neighbor blocks `AreGridNeighbors i j` share at most `m` active finite-difference
pixels. -/
theorem card_blockActivePixels_inter_le_of_areGridNeighbors {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hadj : AreGridNeighbors i j) :
    (blockActivePixels hm i ∩ blockActivePixels hm j).card ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rcases zero_dvd_iff.mp hm with rfl; exact i.1.elim0
  rw [areGridNeighbors_iff, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at hadj
  by_cases hc_eq : i.1.1 = j.1.1
  · rcases (by omega : j.2.1 = i.2.1 + 1 ∨ i.2.1 = j.2.1 + 1) with hr | hr
    · exact card_blockActivePixels_inter_le_of_col_succ hm hm_pos hc_eq hr
    · rw [Finset.inter_comm]
      exact card_blockActivePixels_inter_le_of_col_succ hm hm_pos hc_eq.symm hr
  · have hr_eq : i.2.1 = j.2.1 := by omega
    have hmap : blockActivePixels hm i ∩ blockActivePixels hm j =
        (blockActivePixels hm i.swap ∩ blockActivePixels hm j.swap).map
          ⟨Prod.swap, Prod.swap_injective⟩ := by
      ext α
      simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨α.swap, ⟨(mem_blockActivePixels_swap hm i α).mp h1,
        (mem_blockActivePixels_swap hm j α).mp h2⟩, Prod.swap_swap α⟩, ?_⟩
      rintro ⟨β, ⟨h1, h2⟩, rfl⟩
      exact ⟨(mem_blockActivePixels_swap hm i β.swap).mpr (by simpa using h1),
        (mem_blockActivePixels_swap hm j β.swap).mpr (by simpa using h2)⟩
    rw [hmap, Finset.card_map]
    rcases (by omega : j.1.1 = i.1.1 + 1 ∨ i.1.1 = j.1.1 + 1) with hc | hc
    · exact card_blockActivePixels_inter_le_of_col_succ hm hm_pos hr_eq hc
    · rw [Finset.inter_comm]
      exact card_blockActivePixels_inter_le_of_col_succ hm hm_pos hr_eq.symm hc

/-- Distinct non-cardinal blocks `i ≠ j` share at most `1` active finite-difference pixel. -/
theorem card_blockActivePixels_inter_le_one_of_not_areGridNeighbors {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) (hnot : ¬ AreGridNeighbors i j) :
    (blockActivePixels hm i ∩ blockActivePixels hm j).card ≤ 1 := by
  by_cases hcheb : IsWithinChebyshevRadius 1 i j
  · rw [isWithinChebyshevRadius_iff, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at hcheb
    rw [areGridNeighbors_iff, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at hnot
    have hne_ij : ¬ (i.1.1 = j.1.1 ∧ i.2.1 = j.2.1) := fun ⟨h1, h2⟩ ↦
      hij (Prod.ext (Fin.ext h1) (Fin.ext h2))
    have hdiag : (j.1.1 = i.1.1 + 1 ∨ i.1.1 = j.1.1 + 1) ∧
        (j.2.1 = i.2.1 + 1 ∨ i.2.1 = j.2.1 + 1) := by omega
    refine Finset.card_le_one.mpr fun α₁ hα₁ α₂ hα₂ ↦ ?_
    have hi1 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₁).1
    have hj1 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₁).2
    have hi2 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₂).1
    have hj2 := mem_blockActivePixels_bounds hm (Finset.mem_inter.mp hα₂).2
    clear hα₁ hα₂
    rcases hi1 with ⟨hi1_c1, hi1_c2, hi1_r1, hi1_r2, _, _⟩
    rcases hj1 with ⟨hj1_c1, hj1_c2, hj1_r1, hj1_r2, _, _⟩
    rcases hi2 with ⟨hi2_c1, hi2_c2, hi2_r1, hi2_r2, _, _⟩
    rcases hj2 with ⟨hj2_c1, hj2_c2, hj2_r1, hj2_r2, _, _⟩
    have hc_eq : α₁.1.1 = α₂.1.1 := by
      rcases hdiag.1 with hc | hc
      · rw [hc] at hj1_c1 hj2_c1; omega
      · rw [hc] at hi1_c1 hi2_c1; omega
    have hr_eq : α₁.2.1 = α₂.2.1 := by
      rcases hdiag.2 with hr | hr
      · rw [hr] at hj1_r1 hj2_r1; omega
      · rw [hr] at hi1_r1 hi2_r1; omega
    exact Prod.ext (Fin.ext hc_eq) (Fin.ext hr_eq)
  · rw [blockActivePixels_inter_eq_empty_of_not_chebyshev_one hm hcheb]; simp

/-- Total off-diagonal active-pixel overlap sum `∑ k ∈ univ.erase j, |(active j ∩ active k)| ≤ 8m`
for `0 < m`. -/
theorem sum_card_blockActivePixels_inter_le {n m : ℕ} (hm : m ∣ n) (hm_pos : 0 < m)
    (j : Fin (n / m) × Fin (n / m)) :
    ∑ k ∈ Finset.univ.erase j, (blockActivePixels hm j ∩ blockActivePixels hm k).card ≤ 8 * m := by
  classical
  let N_card := Finset.univ.filter (AreGridNeighbors j)
  let N_diag := (Finset.univ.filter (IsWithinChebyshevRadius 1 j)).filter
    (fun k ↦ k ≠ j ∧ ¬ AreGridNeighbors j k)
  have hsub : ∀ k ∈ Finset.univ.erase j,
      (blockActivePixels hm j ∩ blockActivePixels hm k).card ≤
        (if k ∈ N_card then m else 0) + (if k ∈ N_diag then 1 else 0) := by
    intro k hk
    have hkj : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    by_cases hadj : AreGridNeighbors j k
    · have hk_card : k ∈ N_card := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hadj⟩
      simp only [hk_card, ↓reduceIte]
      exact (card_blockActivePixels_inter_le_of_areGridNeighbors hm hadj).trans
        (Nat.le_add_right _ _)
    · have hnot_card : k ∉ N_card := fun h ↦ hadj (Finset.mem_filter.mp h).2
      by_cases hcheb : IsWithinChebyshevRadius 1 j k
      · have hk_diag : k ∈ N_diag := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hcheb⟩, hkj.symm, hadj⟩
        simp only [hnot_card, hk_diag, ↓reduceIte, zero_add]
        exact card_blockActivePixels_inter_le_one_of_not_areGridNeighbors hm hkj hadj
      · rw [blockActivePixels_inter_eq_empty_of_not_chebyshev_one hm hcheb]
        simp
  have hdiag_le : N_diag.card ≤ 9 :=
    (Finset.card_filter_le _ _).trans (card_isWithinChebyshevRadius_one_le j)
  -- Even sharper: `j ∉ N_diag`, and `N_card ⊆ filter (Cheb 1 j) \ {j}`, or even simpler:
  -- `N_diag` has `|(j.1 : ℤ) - k.1| = 1` AND `|(j.2 : ℤ) - k.2| = 1`, which has at most `4` points!
  have hdiag_four : N_diag.card ≤ 4 := by
    let corners : Finset (ℤ × ℤ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}
    have hc4 : corners.card ≤ 4 := by
      dsimp only [corners]
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (by simp) 1)
    refine (Finset.card_le_card_of_injOn
      (fun k : Fin (n / m) × Fin (n / m) ↦ ((j.1 : ℤ) - k.1, (j.2 : ℤ) - k.2)) ?_ ?_).trans hc4
    · intro k hk
      simp only [Finset.mem_coe, N_diag, Finset.mem_filter, Finset.mem_univ, true_and,
        isWithinChebyshevRadius_iff, areGridNeighbors_iff, ← Int.natCast_natAbs] at hk
      have hjk_ne : ¬ (j.1.1 = k.1.1 ∧ j.2.1 = k.2.1) := fun ⟨h1, h2⟩ ↦
        hk.2.1 (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
      have hcases : ((j.1 : ℤ) - k.1 = 1 ∨ (j.1 : ℤ) - k.1 = -1) ∧
          ((j.2 : ℤ) - k.2 = 1 ∨ (j.2 : ℤ) - k.2 = -1) := by omega
      rcases hcases with ⟨h1 | h1, h2 | h2⟩ <;> simp [corners, h1, h2]
    · intro k₁ _ k₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  calc ∑ k ∈ Finset.univ.erase j, (blockActivePixels hm j ∩ blockActivePixels hm k).card
      ≤ ∑ k ∈ Finset.univ.erase j,
          ((if k ∈ N_card then m else 0) + (if k ∈ N_diag then 1 else 0)) :=
        Finset.sum_le_sum hsub
    _ ≤ ∑ k : Fin (n / m) × Fin (n / m),
          ((if k ∈ N_card then m else 0) + (if k ∈ N_diag then 1 else 0)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = N_card.card * m + N_diag.card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.univ_inter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    _ ≤ 4 * m + 4 := Nat.add_le_add (Nat.mul_le_mul_right m (card_areGridNeighbors_le_four j))
        hdiag_four
    _ ≤ 8 * m := by omega

/-- For every block `j`, at most `(m + 2) ^ 2` pixels `α` have a vertical or horizontal
finite-difference row touching block `j`. -/
theorem card_blockActivePixels_le {n m : ℕ} (hm : m ∣ n) (j : Fin (n / m) × Fin (n / m)) :
    (blockActivePixels hm j).card ≤ (m + 2) ^ 2 := by
  classical
  have hbounds : ∀ α ∈ blockActivePixels hm j,
      j.1.1 * m ≤ α.1.1 + 1 ∧ α.1.1 + 1 - j.1.1 * m < m + 2 ∧
        j.2.1 * m ≤ α.2.1 + 1 ∧ α.2.1 + 1 - j.2.1 * m < m + 2 := by
    intro α hα
    have hb := mem_blockActivePixels_bounds hm hα
    have hmj1 : (j.1.1 + 1) * m = j.1.1 * m + m := by ring
    have hmj2 : (j.2.1 + 1) * m = j.2.1 * m + m := by ring
    omega
  refine (Finset.card_le_card_of_injOn
    (fun α : Fin n × Fin n ↦
      if hα : α ∈ blockActivePixels hm j then
        ((⟨α.1.1 + 1 - j.1.1 * m, (hbounds α hα).2.1⟩,
          ⟨α.2.1 + 1 - j.2.1 * m, (hbounds α hα).2.2.2⟩) : Fin (m + 2) × Fin (m + 2))
      else (0, 0))
    (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq (by simp [sq])
  intro α₁ hα₁ α₂ hα₂ heq
  simp only [Finset.mem_coe] at hα₁ hα₂
  simp only [hα₁, hα₂, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
  have hb1 := hbounds α₁ hα₁; have hb2 := hbounds α₂ hα₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-! ### PSF Chebyshev Locality and Moore Block Sparsity -/

/-- Discrete PSF Chebyshev locality of radius `r`: `A p q = 0` whenever pixels `p` and `q` are at
Chebyshev distance strictly greater than `r`. -/
def HasPSFLocality {n : ℕ} (r : ℕ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) : Prop :=
  ∀ p q, ¬ IsWithinChebyshevRadius r p q → A p q = 0

/-- Defining formula for `HasPSFLocality`. -/
theorem hasPSFLocality_def {n : ℕ} (r : ℕ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    HasPSFLocality r A = (∀ p q, ¬ IsWithinChebyshevRadius r p q → A p q = 0) := by rfl

@[simp, grind =] theorem hasPSFLocality_iff {n : ℕ} (r : ℕ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    HasPSFLocality r A ↔ ∀ p q, ¬ IsWithinChebyshevRadius r p q → A p q = 0 := by rfl

/-- Positive witness for `HasPSFLocality 1` on `4 × 4` pixel grids. -/
theorem exists_hasPSFLocality_one_fin_four :
    ∃ A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ, HasPSFLocality 1 A :=
  ⟨1, fun p q hpq ↦ if h : p = q then absurd (h ▸ isWithinChebyshevRadius_refl 1 p) hpq
    else Matrix.one_apply_ne h⟩

/-- Negative witness for `HasPSFLocality 1` on `4 × 4` pixel grids. -/
theorem exists_not_hasPSFLocality_one_fin_four :
    ∃ A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ, ¬ HasPSFLocality 1 A := by
  refine ⟨Matrix.of fun _ _ ↦ 1, fun h ↦ ?_⟩; have h0 := h (0, 0) (2, 0) (by simp); norm_num at h0

/-- Moore (`3 × 3`, Chebyshev radius `1`) block sparsity of an `n² × n²` operator `A` across `m × m`
blocks. -/
def HasMooreBlockSparsity {n m : ℕ} (hm : m ∣ n)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) : Prop :=
  ∀ i j, ¬ IsWithinChebyshevRadius 1 i j → matrixBlock hm A i j = 0

/-- Defining formula for `HasMooreBlockSparsity`. -/
theorem hasMooreBlockSparsity_def {n m : ℕ} (hm : m ∣ n)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    HasMooreBlockSparsity hm A =
      (∀ i j, ¬ IsWithinChebyshevRadius 1 i j → matrixBlock hm A i j = 0) := by rfl

@[simp, grind =] theorem hasMooreBlockSparsity_iff {n m : ℕ} (hm : m ∣ n)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    HasMooreBlockSparsity hm A ↔
      ∀ i j, ¬ IsWithinChebyshevRadius 1 i j → matrixBlock hm A i j = 0 := by rfl

/-- Positive witness for `HasMooreBlockSparsity` on `6 × 6` images with `2 × 2` blocks. -/
theorem exists_hasMooreBlockSparsity_six_two :
    ∃ A : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ,
      HasMooreBlockSparsity (by decide : 2 ∣ 6) A :=
  ⟨1, fun i j hij ↦ if h : i = j then absurd (h ▸ isWithinChebyshevRadius_refl 1 i) hij
    else matrixBlock_one_of_ne _ h⟩

/-- Negative witness for `HasMooreBlockSparsity` on `6 × 6` images with `2 × 2` blocks. -/
theorem exists_not_hasMooreBlockSparsity_six_two :
    ∃ A : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ,
      ¬ HasMooreBlockSparsity (by decide : 2 ∣ 6) A := by
  refine ⟨Matrix.of fun _ _ ↦ 1, fun h ↦ ?_⟩
  have hentry := congr_fun (congr_fun (h (0, 0) (2, 0) (by simp)) (0, 0)) (0, 0); simp at hentry

/-- Pixel-level PSF Chebyshev locality of radius `r ≤ m` (in particular when `2 * r < m`) implies
Moore (`3 × 3`) block sparsity across `m × m` blocks. -/
theorem HasPSFLocality.hasMooreBlockSparsity {n m r : ℕ} (hm : m ∣ n)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    (hA : HasPSFLocality r A) (hr : r ≤ m) : HasMooreBlockSparsity hm A := by
  intro i j hij; ext u v; rw [matrixBlock_apply, Matrix.zero_apply]
  refine hA _ _ fun hpq ↦ hij ?_
  rw [isWithinChebyshevRadius_iff] at hpq ⊢
  have hp1 : (blockPixelEquiv hm (i, u)).1.1 = i.1.1 * m + u.1.1 :=
    (blockPixelEquiv_def hm (i, u)).1
  have hp2 : (blockPixelEquiv hm (i, u)).2.1 = i.2.1 * m + u.2.1 :=
    (blockPixelEquiv_def hm (i, u)).2
  have hq1 : (blockPixelEquiv hm (j, v)).1.1 = j.1.1 * m + v.1.1 :=
    (blockPixelEquiv_def hm (j, v)).1
  have hq2 : (blockPixelEquiv hm (j, v)).2.1 = j.2.1 * m + v.2.1 :=
    (blockPixelEquiv_def hm (j, v)).2
  rw [hp1, hp2, hq1, hq2] at hpq
  have hcoord : ∀ (a b c d : ℕ), c < m → d < m →
      |((a * m + c : ℕ) : ℤ) - (b * m + d : ℕ)| ≤ r → |(a : ℤ) - b| ≤ 1 := by
    intro a b c d hc hd hab; simp only [← Int.natCast_natAbs] at hab ⊢; by_contra hgt
    rcases (by omega : a + 2 ≤ b ∨ b + 2 ≤ a) with hle | hle
    · have := Nat.mul_le_mul_right m hle; have : (a + 2) * m = a * m + m + m := by ring
      omega
    · have := Nat.mul_le_mul_right m hle; have : (b + 2) * m = b * m + m + m := by ring
      omega
  exact ⟨hcoord i.1.1 j.1.1 u.1.1 v.1.1 u.1.2 v.1.2 hpq.1,
    hcoord i.2.1 j.2.1 u.2.1 v.2.1 u.2.2 v.2.2 hpq.2⟩

/-- Under Moore block sparsity of `A`, the normal operator `Aᵀ * A` has radius-`2` Chebyshev block
sparsity (`matrixBlock hm (Aᵀ * A) i j = 0` whenever `¬ IsWithinChebyshevRadius 2 i j`). -/
theorem HasMooreBlockSparsity.matrixBlock_transpose_mul_self_eq_zero {n m : ℕ} (hm : m ∣ n)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hA : HasMooreBlockSparsity hm A)
    {i j : Fin (n / m) × Fin (n / m)} (hij : ¬ IsWithinChebyshevRadius 2 i j) :
    matrixBlock hm (Aᵀ * A) i j = 0 := by
  rw [matrixBlock_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [matrixBlock_transpose]
  by_cases hki : IsWithinChebyshevRadius 1 k i
  · rw [hA k j (fun hkj ↦ hij (hki.symm.trans_add hkj)), mul_zero]
  · rw [hA k i hki, Matrix.transpose_zero, zero_mul]

/-- Euclidean operator norm is invariant under matrix transposition. -/
theorem norm_toEuclideanCLM_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  have hstar : Mᵀ = star M := by ext; simp [Matrix.star_apply]
  rw [hstar, map_star, norm_star]

/-- Under Moore block sparsity and uniform block operator-norm bound `CA`, every `(i, j)` block of
`Aᵀ * A` has Euclidean operator norm at most `9 * CA ^ 2`. -/
theorem HasMooreBlockSparsity.norm_matrixBlock_transpose_mul_self_le {n m : ℕ} (hm : m ∣ n)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {CA : ℝ} (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (i j : Fin (n / m) × Fin (n / m)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i j)‖ ≤ 9 * CA ^ 2 := by
  have hCA : 0 ≤ CA := (norm_nonneg _).trans (hbound i j)
  let S := Finset.univ.filter (IsWithinChebyshevRadius 1 i)
  have hsum : matrixBlock hm (Aᵀ * A) i j =
      ∑ k ∈ S, (matrixBlock hm A k i)ᵀ * matrixBlock hm A k j := by
    rw [matrixBlock_mul]; simp_rw [matrixBlock_transpose]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
    have hki : ¬ IsWithinChebyshevRadius 1 k i := fun h ↦
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.symm⟩)
    rw [hA k i hki, Matrix.transpose_zero, zero_mul]
  rw [hsum, map_sum]
  calc ‖∑ k ∈ S, Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixBlock hm A k i)ᵀ * matrixBlock hm A k j)‖
      ≤ ∑ k ∈ S,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixBlock hm A k i)ᵀ * matrixBlock hm A k j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, CA ^ 2 := Finset.sum_le_sum fun k _ ↦ by
      rw [map_mul, sq]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_toEuclideanCLM_transpose]
      exact mul_le_mul (hbound k i) (hbound k j) (norm_nonneg _) hCA
    _ = (S.card : ℝ) * CA ^ 2 := by simp
    _ ≤ 9 * CA ^ 2 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_isWithinChebyshevRadius_one_le i) (sq_nonneg CA)

/-- Under Moore block sparsity and uniform block operator-norm bound `CA`, every column of `A` has
Euclidean `ℓ₂` norm at most `3 * CA`. -/
theorem HasMooreBlockSparsity.norm_col_le {n m : ℕ} (hm : m ∣ n)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {CA : ℝ} (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (p : Fin n × Fin n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single p 1)‖ ≤ 3 * CA := by
  let j := ((blockPixelEquiv hm).symm p).1
  let v := ((blockPixelEquiv hm).symm p).2
  have hp : blockPixelEquiv hm (j, v) = p := by
    simpa [j, v] using (blockPixelEquiv hm).apply_symm_apply p
  have hCA : 0 ≤ CA := (norm_nonneg _).trans (hbound j j)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← hp, ← embedImageBlock_single hm j v 1, ← sum_norm_imageBlock_sq hm]
  let S := Finset.univ.filter (IsWithinChebyshevRadius 1 j)
  have hblk : ∀ i : Fin (n / m) × Fin (n / m),
      imageBlock hm i (Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (embedImageBlock hm j (EuclideanSpace.single v 1))) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A i j) (EuclideanSpace.single v 1) := by
    intro i; rw [imageBlock_toEuclideanCLM_eq_sum hm, Finset.sum_eq_single j
      (fun k _ hkj ↦ by rw [imageBlock_embedImageBlock_of_ne hm hkj, map_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), imageBlock_embedImageBlock_same]
  simp_rw [hblk]
  have hsub : ∑ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A i j)
      (EuclideanSpace.single v 1)‖ ^ 2 =
      ∑ i ∈ S, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A i j)
        (EuclideanSpace.single v 1)‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hij : ¬ IsWithinChebyshevRadius 1 i j := fun h ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.symm⟩)
    rw [hA i j hij, map_zero, zero_apply, norm_zero]; norm_num
  rw [hsub]
  have hv_norm : ‖(EuclideanSpace.single v (1 : ℝ))‖ ≤ 1 := by rw [PiLp.norm_single, norm_one]
  calc ∑ i ∈ S, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A i j)
        (EuclideanSpace.single v 1)‖ ^ 2
      ≤ ∑ _i ∈ S, CA ^ 2 := Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) hCA).mpr <|
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul (hbound i j) hv_norm (norm_nonneg _) hCA).trans_eq (mul_one CA)
    _ = (S.card : ℝ) * CA ^ 2 := by simp
    _ ≤ (3 * CA) ^ 2 := by
      have hcard : (S.card : ℝ) ≤ 9 := by exact_mod_cast card_isWithinChebyshevRadius_one_le j
      nlinarith [sq_nonneg CA]

end GridLocality

/-! ### Diagonal Block Dominance (`c`-Diagonal Block Dominance) -/

section BlockDominance

/-- A matrix `C` is `c`-diagonally block-dominant with respect to `m × m` blocks (`m ∣ n`) if
`0 < c`, `C` is positive definite, and there exists a symmetric comparison matrix `M` on the block
grid with `C_{ii} - M_{ii} I ⪰ 0`, `‖C_{ij}‖ ≤ M_{ij}` (`i ≠ j`), and
`∑_{j ≠ i} M_{ij} + c ≤ M_{ii}`. -/
def IsBlockDiagDominant {n m : ℕ} (hm : m ∣ n) (c : ℝ)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) : Prop :=
  0 < c ∧ C.PosDef ∧
    ∃ M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ, M.IsSymm ∧
      (∀ i, (matrixBlock hm C i i - M i i • 1).PosSemidef) ∧
      (∀ i j, i ≠ j → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j)‖ ≤ M i j) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, M i j + c ≤ M i i)

/-- Defining formula for `IsBlockDiagDominant`. -/
theorem isBlockDiagDominant_def {n m : ℕ} (hm : m ∣ n) (c : ℝ)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    IsBlockDiagDominant hm c C = (0 < c ∧ C.PosDef ∧
      ∃ M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ, M.IsSymm ∧
        (∀ i, (matrixBlock hm C i i - M i i • 1).PosSemidef) ∧
        (∀ i j, i ≠ j → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j)‖ ≤ M i j) ∧
        (∀ i, ∑ j ∈ Finset.univ.erase i, M i j + c ≤ M i i)) := by rfl

@[simp, grind =] theorem isBlockDiagDominant_iff {n m : ℕ} (hm : m ∣ n) (c : ℝ)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    IsBlockDiagDominant hm c C ↔ 0 < c ∧ C.PosDef ∧
      ∃ M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ, M.IsSymm ∧
        (∀ i, (matrixBlock hm C i i - M i i • 1).PosSemidef) ∧
        (∀ i j, i ≠ j → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j)‖ ≤ M i j) ∧
        (∀ i, ∑ j ∈ Finset.univ.erase i, M i j + c ≤ M i i) := by rfl

/-- Every diagonal comparison entry `M i i` with `(matrixBlock hm C i i - M i i • 1).PosSemidef` is
bounded above by the block operator norm `‖toEuclideanCLM (matrixBlock hm C i i)‖` when `0 < m`. -/
theorem diag_le_opNorm_matrixBlock {n m : ℕ} (hm : m ∣ n) (hm_pos : 0 < m)
    {C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {μ : ℝ} {i : Fin (n / m) × Fin (n / m)}
    (hpsd : (matrixBlock hm C i i - μ • 1).PosSemidef) :
    μ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i)‖ := by
  let u₀ : Fin m × Fin m := (⟨0, hm_pos⟩, ⟨0, hm_pos⟩)
  let e := EuclideanSpace.single u₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hnn := hpsd.dotProduct_mulVec_nonneg e.ofLp
  have hinner := Matrix.inner_toEuclideanCLM (matrixBlock hm C i i - μ • 1) e e
  rw [star_trivial, ← hinner] at hnn
  simp only [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
    mul_one] at hnn
  have hcs : ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i) e⟫_ℝ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i)‖ := by
    calc ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i) e⟫_ℝ
        ≤ ‖e‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i) e‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖e‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i)‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg e)
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i)‖ := by rw [he_norm]; ring
  linarith

private lemma inner_ge_of_block_comparison {n m : ℕ} (hm : m ∣ n) {c : ℝ}
    {C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ} (hMsym : M.IsSymm)
    (hdiag : ∀ i, (matrixBlock hm C i i - M i i • 1).PosSemidef)
    (hoff : ∀ i j, i ≠ j → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j)‖ ≤ M i j)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, M i j + c ≤ M i i)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    c * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) C x⟫_ℝ := by
  let xb := fun i ↦ imageBlock hm i x
  have hdiag_lb : ∀ i, M i i * ‖xb i‖ ^ 2 ≤
      ⟪xb i, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i) (xb i)⟫_ℝ := fun i ↦ by
    have hpsd := (hdiag i).dotProduct_mulVec_nonneg (xb i).ofLp
    have hinner := Matrix.inner_toEuclideanCLM (matrixBlock hm C i i - M i i • 1) (xb i) (xb i)
    rw [star_trivial, ← hinner] at hpsd
    simp only [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hpsd
    linarith
  have hoff_lb : ∀ i, ∀ j ∈ Finset.univ.erase i,
      -((1 / 2 : ℝ) * M i j * ‖xb i‖ ^ 2 + (1 / 2 : ℝ) * M i j * ‖xb j‖ ^ 2) ≤
        ⟪xb i, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j) (xb j)⟫_ℝ := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hMij : 0 ≤ M i j := (norm_nonneg _).trans (hoff i j hij)
    have hcs : |⟪xb i, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j) (xb j)⟫_ℝ| ≤
        M i j * (‖xb i‖ * ‖xb j‖) := by
      calc |⟪xb i, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j) (xb j)⟫_ℝ|
          ≤ ‖xb i‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j) (xb j)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖xb i‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j)‖ * ‖xb j‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j)‖ * (‖xb i‖ * ‖xb j‖) := by ring
        _ ≤ M i j * (‖xb i‖ * ‖xb j‖) :=
          mul_le_mul_of_nonneg_right (hoff i j hij) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [sq_nonneg (‖xb i‖ - ‖xb j‖), neg_le_of_abs_le hcs]
  have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, M i j * ‖xb j‖ ^ 2 =
      ∑ i, (∑ j ∈ Finset.univ.erase i, M i j) * ‖xb i‖ ^ 2 := by
    have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, M i j * ‖xb j‖ ^ 2 =
        ∑ j, if j = i then 0 else M i j * ‖xb j‖ ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else M i j * ‖xb j‖ ^ 2)
        (Finset.mem_univ i)]; simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_erase.mp hj).1).symm
    have h2 : ∀ j, ∑ i, (if j = i then 0 else M i j * ‖xb j‖ ^ 2) =
        (∑ i ∈ Finset.univ.erase j, M j i) * ‖xb j‖ ^ 2 := fun j ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if j = i then 0 else M i j * ‖xb j‖ ^ 2)
        (Finset.mem_univ j), Finset.sum_mul]; simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : j ≠ i := (Finset.mem_erase.mp hi).1.symm
      have hsym : M i j = M j i := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym j) i
      simp [hij, hsym]
    simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [h2]
  have hexpand : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) C x⟫_ℝ =
      ∑ i, ⟪xb i, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i i) (xb i)⟫_ℝ +
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          ⟪xb i, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j) (xb j)⟫_ℝ := by
    rw [inner_eq_sum_inner_imageBlock hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [imageBlock_toEuclideanCLM_eq_sum hm, inner_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [hexpand, ← sum_norm_imageBlock_sq hm x, Finset.mul_sum]
  have hsum_off : -(∑ i, (∑ j ∈ Finset.univ.erase i, M i j) * ‖xb i‖ ^ 2) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        ⟪xb i, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j) (xb j)⟫_ℝ := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum (hoff_lb i))
    simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul]
    linarith [congr_arg (fun t : ℝ ↦ (1 / 2 : ℝ) * t) hswap]
  have hsum_diag := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiag_lb i
  have hsum_c : ∑ i, c * ‖xb i‖ ^ 2 ≤
      ∑ i, M i i * ‖xb i‖ ^ 2 - ∑ i, (∑ j ∈ Finset.univ.erase i, M i j) * ‖xb i‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by have := hdom i; nlinarith [sq_nonneg ‖xb i‖]
  linarith

/-- Global quadratic lower bound `c * ‖x‖ ^ 2 ≤ ⟪x, C x⟫_ℝ` for any `c`-diagonally block-dominant
matrix `C` (block-Gershgorin / Young's inequality). -/
theorem IsBlockDiagDominant.inner_ge {n m : ℕ} {hm : m ∣ n} {c : ℝ}
    {C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    (hC : IsBlockDiagDominant hm c C) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    c * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) C x⟫_ℝ := by
  rcases hC with ⟨_, _, M, hMsym, hdiag, hoff, hdom⟩
  exact inner_ge_of_block_comparison hm hMsym hdiag hoff hdom x

/-- Symmetry of `C`, `0 < c`, and the symmetric comparison-matrix block inequalities automatically
imply `C.PosDef` and hence `IsBlockDiagDominant hm c C`. -/
theorem isBlockDiagDominant_of_isSymm {n m : ℕ} (hm : m ∣ n) {c : ℝ}
    {C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hc : 0 < c) (hCsym : C.IsSymm)
    {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ} (hMsym : M.IsSymm)
    (hdiag : ∀ i, (matrixBlock hm C i i - M i i • 1).PosSemidef)
    (hoff : ∀ i j, i ≠ j → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j)‖ ≤ M i j)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, M i j + c ≤ M i i) :
    IsBlockDiagDominant hm c C := by
  have hCherm : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hCsym
  refine ⟨hc, Matrix.PosDef.of_dotProduct_mulVec_pos hCherm fun v hv ↦ ?_, M, hMsym, hdiag, hoff,
    hdom⟩
  let x : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congr_arg WithLp.ofLp h0))
  have hlb := inner_ge_of_block_comparison hm hMsym hdiag hoff hdom x
  have hinner := Matrix.inner_toEuclideanCLM C x x
  rw [star_trivial]; change 0 < x.ofLp ⬝ᵥ C *ᵥ x.ofLp; rw [← hinner]
  exact lt_of_lt_of_le (mul_pos hc hx_pos) hlb

/-- Positive witness for `IsBlockDiagDominant` on `4 × 4` images with `2 × 2` blocks. -/
theorem exists_isBlockDiagDominant_four_two :
    ∃ C : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ,
      IsBlockDiagDominant (by decide : 2 ∣ 4) 1 C := by
  let hm : 2 ∣ 4 := by decide
  let M : Matrix (Fin (4 / 2) × Fin (4 / 2)) (Fin (4 / 2) × Fin (4 / 2)) ℝ := (2 : ℝ) • 1
  refine ⟨(2 : ℝ) • 1, isBlockDiagDominant_of_isSymm hm zero_lt_one
    (Matrix.isSymm_one.smul 2) (Matrix.isSymm_one.smul 2) (M := M) ?_ ?_ ?_⟩
  · intro i; simp [M, Matrix.PosSemidef.zero]
  · intro i j hij
    rw [matrixBlock_smul, matrixBlock_one_of_ne hm hij, smul_zero, map_zero, norm_zero]
    simp [M, Matrix.one_apply_ne hij]
  · intro i
    have herase : ∑ j ∈ Finset.univ.erase i, M i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [M, Matrix.one_apply_ne (Finset.mem_erase.mp hj).1.symm]
    rw [herase]; simp [M]

/-- Negative witness for `IsBlockDiagDominant` on `4 × 4` images with `2 × 2` blocks. -/
theorem exists_not_isBlockDiagDominant_four_two :
    ∃ C : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ,
      ¬ IsBlockDiagDominant (by decide : 2 ∣ 4) 1 C := by
  refine ⟨0, fun h ↦ ?_⟩
  have hge := h.inner_ge (EuclideanSpace.single (0, 0) 1); simp [PiLp.norm_single] at hge; linarith

end BlockDominance

end Papers.arxiv_2409_09810
