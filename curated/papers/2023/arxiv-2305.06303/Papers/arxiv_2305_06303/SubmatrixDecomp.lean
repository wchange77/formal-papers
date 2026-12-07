module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Myna Vajha, Vinayak
   Ramkumar, P. Vijay Kumar, "Explicit Information-Debt-Optimal Streaming Codes With Small
   Memory", arXiv:2305.06303 (v1), https://arxiv.org/abs/2305.06303. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06303.DominantPerm
public import Mathlib.Data.Finset.Order
import Mathlib.Data.Fintype.Card

/-!
# Submatrix Decomposition Strategy for Dominant Permutations

This module formalizes Definition 3, Remark 2, Figure 1, and Example 1 / Figure 2 from
Section II.D of M. Nikhil Krishnan, Myna Vajha, Vinayak Ramkumar, and P. Vijay Kumar, *Explicit
Information-Debt-Optimal Streaming Codes With Small Memory* (`arXiv:2305.06303v1`).

## Main declarations

* `Papers.arxiv_2305_06303.rowSubmatrix`, `Papers.arxiv_2305_06303.colSubmatrix`,
  `Papers.arxiv_2305_06303.blockSubmatrix`, `Papers.arxiv_2305_06303.IsDominantSubmatrix`,
  `Papers.arxiv_2305_06303.IsConstrainedDominantSubmatrix`,
  `Papers.arxiv_2305_06303.IsLiteralDominantSubmatrix`,
  `Papers.arxiv_2305_06303.IsLiteralConstrainedDominantSubmatrix`: dominant submatrices,
  constrained dominant submatrices, literal Definition 3 predicates, and the strengthened
  formulation.
* `Papers.arxiv_2305_06303.hasDominantPerm_of_constrained_submatrix_decomposition`,
  `Papers.arxiv_2305_06303.hasDominantPerm_of_submatrix_decomposition`,
  `Papers.arxiv_2305_06303.hasDominantPerm_of_thickCol_constrained_decomposition`:
  the submatrix decomposition strategy and its constrained and thick-column specializations.
* `Papers.arxiv_2305_06303.thickColEmb`, `Papers.arxiv_2305_06303.thickCol`:
  contiguous thick-column partition of `Fin (ℓ * k)`.
* `Papers.arxiv_2305_06303.fig1Matrix`, `Papers.arxiv_2305_06303.fig2Matrix`:
  the $4 \times 4$ benchmark matrices of Figure 1 and Example 1 / Figure 2, together with both
  direct proofs and submatrix-decomposition proofs of their dominant permutations and dominant sums.
* `Papers.arxiv_2305_06303.rem2CexM`, `Papers.arxiv_2305_06303.rem2_literalDef3_counterexample`:
  counterexample refuting Remark 2 under literal Definition 3 (`IsLiteralDominantSubmatrix`).

## Source correspondence

* Definition 3 (lines 324–326) & Example 1 (lines 344–357): `IsLiteralDominantSubmatrix`,
  `IsLiteralConstrainedDominantSubmatrix`, and strengthened formulations `IsDominantSubmatrix`,
  `IsConstrainedDominantSubmatrix`.
* Remark 2 (Section II.D, lines 328–330):
  `hasDominantPerm_of_constrained_submatrix_decomposition`,
  `hasDominantPerm_of_submatrix_decomposition`,
  `hasDominantPerm_of_thickCol_constrained_decomposition`, and counterexample
  `rem2_literalDef3_counterexample`.
* Figure 1 (`\label{fig:dominant_perm}`, lines 332–342): `fig1Matrix`, `isDominantPerm_fig1Matrix`,
  `dominantSum_fig1Matrix`, `hasDominantPerm_fig1Matrix_via_decomp`.
* Example 1 & Figure 2 (`\label{ex:constrained_dom}`, `\label{fig:dominant_perm_2}`,
  lines 344–357): `fig2Matrix`, `isDominantPerm_fig2Matrix`, `dominantSum_fig2Matrix`,
  `hasDominantPerm_fig2Matrix_via_decomp`.
-/

public section

namespace Papers.arxiv_2305_06303

private theorem natCast_withBot_lt_iff {a b : ℕ} :
    (a : WithBot ℕ) < (b : WithBot ℕ) ↔ a < b := by
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]

private theorem natCast_withBot_inj {a b : ℕ} :
    (a : WithBot ℕ) = (b : WithBot ℕ) ↔ a = b := by
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_inj]

/-! ### Dominant Submatrices and Constrained Dominant Submatrices -/

/-- The $y \times y$ submatrix $M(B, :)$ of an $x \times y$ matrix $M$ obtained by restricting to a
$y$-element row subset $B \subseteq \mathrm{Fin}\ x$ in increasing row order. -/
def rowSubmatrix {x y : ℕ} (M : Matrix (Fin x) (Fin y) (WithBot ℕ))
    (B : Finset (Fin x)) (hB : B.card = y) : Matrix (Fin y) (Fin y) (WithBot ℕ) :=
  M.submatrix (B.orderEmbOfFin hB) id

@[simp]
theorem rowSubmatrix_apply {x y : ℕ} (M : Matrix (Fin x) (Fin y) (WithBot ℕ))
    (B : Finset (Fin x)) (hB : B.card = y) (i j : Fin y) :
    rowSubmatrix M B hB i j = M (B.orderEmbOfFin hB i) j := by rfl

/-- The $x \times y$ submatrix $M(:, A)$ of an $x \times x$ matrix $M$ obtained by restricting to a
$y$-element column subset $A \subseteq \mathrm{Fin}\ x$ in increasing column order. -/
def colSubmatrix {x y : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (A : Finset (Fin x)) (hA : A.card = y) : Matrix (Fin x) (Fin y) (WithBot ℕ) :=
  M.submatrix id (A.orderEmbOfFin hA)

@[simp]
theorem colSubmatrix_apply {x y : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (A : Finset (Fin x)) (hA : A.card = y) (i : Fin x) (j : Fin y) :
    colSubmatrix M A hA i j = M i (A.orderEmbOfFin hA j) := by rfl

/-- The $y \times y$ submatrix $M(B, A)$ of an $x \times x$ matrix $M$ obtained by restricting to a
$y$-element row subset $B$ and a $y$-element column subset $A$ in increasing index order. -/
def blockSubmatrix {x y : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (B A : Finset (Fin x)) (hB : B.card = y) (hA : A.card = y) :
    Matrix (Fin y) (Fin y) (WithBot ℕ) :=
  rowSubmatrix (colSubmatrix M A hA) B hB

@[simp]
theorem blockSubmatrix_apply {x y : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (B A : Finset (Fin x)) (hB : B.card = y) (hA : A.card = y) (i j : Fin y) :
    blockSubmatrix M B A hB hA i j = M (B.orderEmbOfFin hB i) (A.orderEmbOfFin hA j) := by rfl

/-- Given a family of admissible $y$-element row subsets $F$, the $y \times y$ submatrix
$M(B, :)$ is the constrained dominant submatrix of $M$ relative to $F$ if $B \in F$, $M(B, :)$
possesses a dominant permutation, and its dominant sum strictly exceeds the permutation sums of
every other admissible $y \times y$ submatrix $M(B', :)$ with $B' \in F \setminus \{B\}$. -/
def IsConstrainedDominantSubmatrix {x y : ℕ} (M : Matrix (Fin x) (Fin y) (WithBot ℕ))
    (F : Set (Finset (Fin x))) (B : Finset (Fin x)) (hB : B.card = y) : Prop :=
  B ∈ F ∧ HasDominantPerm (rowSubmatrix M B hB) ∧
    ∀ (B' : Finset (Fin x)) (hB' : B'.card = y),
      B' ∈ F → B' ≠ B → ∀ σ' : Equiv.Perm (Fin y),
        permSum (rowSubmatrix M B' hB') σ' < ↑(dominantSum (rowSubmatrix M B hB))

theorem isConstrainedDominantSubmatrix_iff {x y : ℕ}
    (M : Matrix (Fin x) (Fin y) (WithBot ℕ)) (F : Set (Finset (Fin x)))
    (B : Finset (Fin x)) (hB : B.card = y) :
    IsConstrainedDominantSubmatrix M F B hB ↔
      B ∈ F ∧ HasDominantPerm (rowSubmatrix M B hB) ∧
        ∀ (B' : Finset (Fin x)) (hB' : B'.card = y),
          B' ∈ F → B' ≠ B → ∀ σ' : Equiv.Perm (Fin y),
            permSum (rowSubmatrix M B' hB') σ' < ↑(dominantSum (rowSubmatrix M B hB)) :=
  Iff.rfl

theorem IsConstrainedDominantSubmatrix.mem {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {F : Set (Finset (Fin x))}
    {B : Finset (Fin x)} {hB : B.card = y}
    (h : IsConstrainedDominantSubmatrix M F B hB) : B ∈ F :=
  h.1

theorem IsConstrainedDominantSubmatrix.hasDominantPerm {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {F : Set (Finset (Fin x))}
    {B : Finset (Fin x)} {hB : B.card = y}
    (h : IsConstrainedDominantSubmatrix M F B hB) :
    HasDominantPerm (rowSubmatrix M B hB) :=
  h.2.1

/-- If $M(B, :)$ is a constrained dominant submatrix relative to $F$, then its dominant sum
strictly exceeds the dominant sum of any other admissible submatrix $M(B', :)$ that possesses a
dominant permutation. -/
theorem IsConstrainedDominantSubmatrix.dominantSum_lt {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {F : Set (Finset (Fin x))}
    {B : Finset (Fin x)} {hB : B.card = y}
    (h : IsConstrainedDominantSubmatrix M F B hB)
    {B' : Finset (Fin x)} (hB' : B'.card = y) (hF' : B' ∈ F) (hne : B' ≠ B)
    (hdom' : HasDominantPerm (rowSubmatrix M B' hB')) :
    dominantSum (rowSubmatrix M B' hB') < dominantSum (rowSubmatrix M B hB) := by
  rcases (hasDominantPerm_iff _).mp hdom' with ⟨σ', hσ'⟩
  have hlt := h.2.2 B' hB' hF' hne σ'
  rw [hσ'.permSum_eq_dominantSum, natCast_withBot_lt_iff] at hlt
  exact hlt

/-- Criterion for `IsConstrainedDominantSubmatrix` when every other admissible $y \times y$
submatrix $M(B', :)$ with $B' \in F$ possesses a dominant permutation with strictly smaller
dominant sum. -/
theorem IsConstrainedDominantSubmatrix.of_dominantSum_lt {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {F : Set (Finset (Fin x))}
    {B : Finset (Fin x)} {hB : B.card = y}
    (hBF : B ∈ F) (hdom : HasDominantPerm (rowSubmatrix M B hB))
    (hlt : ∀ (B' : Finset (Fin x)) (hB' : B'.card = y), B' ∈ F → B' ≠ B →
      HasDominantPerm (rowSubmatrix M B' hB') ∧
        dominantSum (rowSubmatrix M B' hB') < dominantSum (rowSubmatrix M B hB)) :
    IsConstrainedDominantSubmatrix M F B hB := by
  refine ⟨hBF, hdom, fun B' hB' hF' hne σ' ↦ ?_⟩
  rcases hlt B' hB' hF' hne with ⟨hdom', hsum_lt⟩
  rcases (hasDominantPerm_iff _).mp hdom' with ⟨σ₀, hσ₀⟩
  refine lt_of_le_of_lt (hσ₀.le σ') ?_
  rw [hσ₀.permSum_eq_dominantSum, natCast_withBot_lt_iff]
  exact hsum_lt

/-- The $y \times y$ submatrix $M(B, :)$ is the (unconstrained) dominant submatrix of an
$x \times y$ matrix $M$ if $M(B, :)$ possesses a dominant permutation and its dominant sum strictly
exceeds the permutation sums of every other $y \times y$ submatrix $M(B', :)$ with $B' \neq B$. -/
def IsDominantSubmatrix {x y : ℕ} (M : Matrix (Fin x) (Fin y) (WithBot ℕ))
    (B : Finset (Fin x)) (hB : B.card = y) : Prop :=
  HasDominantPerm (rowSubmatrix M B hB) ∧
    ∀ (B' : Finset (Fin x)) (hB' : B'.card = y),
      B' ≠ B → ∀ σ' : Equiv.Perm (Fin y),
        permSum (rowSubmatrix M B' hB') σ' < ↑(dominantSum (rowSubmatrix M B hB))

/-- `IsDominantSubmatrix` is equivalent to `IsConstrainedDominantSubmatrix` with `F = Set.univ`. -/
theorem isDominantSubmatrix_iff_constrained_univ {x y : ℕ}
    (M : Matrix (Fin x) (Fin y) (WithBot ℕ)) (B : Finset (Fin x)) (hB : B.card = y) :
    IsDominantSubmatrix M B hB ↔ IsConstrainedDominantSubmatrix M Set.univ B hB := by
  simp [IsDominantSubmatrix, IsConstrainedDominantSubmatrix]

theorem IsDominantSubmatrix.dominantSum_lt {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {B : Finset (Fin x)} {hB : B.card = y}
    (h : IsDominantSubmatrix M B hB)
    {B' : Finset (Fin x)} (hB' : B'.card = y) (hne : B' ≠ B)
    (hdom' : HasDominantPerm (rowSubmatrix M B' hB')) :
    dominantSum (rowSubmatrix M B' hB') < dominantSum (rowSubmatrix M B hB) :=
  ((isDominantSubmatrix_iff_constrained_univ M B hB).mp h).dominantSum_lt hB' trivial hne hdom'

theorem IsDominantSubmatrix.of_dominantSum_lt {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {B : Finset (Fin x)} {hB : B.card = y}
    (hdom : HasDominantPerm (rowSubmatrix M B hB))
    (hlt : ∀ (B' : Finset (Fin x)) (hB' : B'.card = y), B' ≠ B →
      HasDominantPerm (rowSubmatrix M B' hB') ∧
        dominantSum (rowSubmatrix M B' hB') < dominantSum (rowSubmatrix M B hB)) :
    IsDominantSubmatrix M B hB := by
  rw [isDominantSubmatrix_iff_constrained_univ]
  exact IsConstrainedDominantSubmatrix.of_dominantSum_lt trivial hdom (fun B' hB' _ ↦ hlt B' hB')

/-- Literal constrained Definition 3: compares `dominantSum` only among admissible $y \times y$
submatrices $M(B', :)$ ($B' \in F$) that themselves possess a dominant permutation. Remark 2 fails
under this unguarded literal condition (`rem2_literalDef3_counterexample`);
`IsConstrainedDominantSubmatrix` gives the strengthened sufficient condition. -/
def IsLiteralConstrainedDominantSubmatrix {x y : ℕ}
    (M : Matrix (Fin x) (Fin y) (WithBot ℕ)) (F : Set (Finset (Fin x)))
    (B : Finset (Fin x)) (hB : B.card = y) : Prop :=
  B ∈ F ∧ HasDominantPerm (rowSubmatrix M B hB) ∧
    ∀ (B' : Finset (Fin x)) (hB' : B'.card = y),
      B' ∈ F → B' ≠ B → HasDominantPerm (rowSubmatrix M B' hB') →
        dominantSum (rowSubmatrix M B' hB') < dominantSum (rowSubmatrix M B hB)

/-- Literal Definition 3 (`iDOS_explicit_arXiv.tex:324–326`): $M(B, :)$ possesses a dominant
permutation and yields the strictly largest `dominantSum` among all $y \times y$ submatrices
$M(B', :)$ that possess a dominant permutation. Remark 2 fails under this literal condition
(`rem2_literalDef3_counterexample`); `IsDominantSubmatrix` gives the strengthened sufficient
condition. -/
def IsLiteralDominantSubmatrix {x y : ℕ} (M : Matrix (Fin x) (Fin y) (WithBot ℕ))
    (B : Finset (Fin x)) (hB : B.card = y) : Prop :=
  HasDominantPerm (rowSubmatrix M B hB) ∧
    ∀ (B' : Finset (Fin x)) (hB' : B'.card = y),
      B' ≠ B → HasDominantPerm (rowSubmatrix M B' hB') →
        dominantSum (rowSubmatrix M B' hB') < dominantSum (rowSubmatrix M B hB)

theorem isLiteralDominantSubmatrix_iff_constrained_univ {x y : ℕ}
    (M : Matrix (Fin x) (Fin y) (WithBot ℕ)) (B : Finset (Fin x)) (hB : B.card = y) :
    IsLiteralDominantSubmatrix M B hB ↔ IsLiteralConstrainedDominantSubmatrix M Set.univ B hB := by
  simp [IsLiteralDominantSubmatrix, IsLiteralConstrainedDominantSubmatrix]

theorem IsConstrainedDominantSubmatrix.toLiteral {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {F : Set (Finset (Fin x))}
    {B : Finset (Fin x)} {hB : B.card = y}
    (h : IsConstrainedDominantSubmatrix M F B hB) :
    IsLiteralConstrainedDominantSubmatrix M F B hB :=
  ⟨h.mem, h.hasDominantPerm, fun _ hB' hF' hne hdom' ↦ h.dominantSum_lt hB' hF' hne hdom'⟩

theorem IsDominantSubmatrix.toLiteral {x y : ℕ}
    {M : Matrix (Fin x) (Fin y) (WithBot ℕ)} {B : Finset (Fin x)} {hB : B.card = y}
    (h : IsDominantSubmatrix M B hB) :
    IsLiteralDominantSubmatrix M B hB :=
  ⟨h.1, fun _ hB' hne hdom' ↦ h.dominantSum_lt hB' hne hdom'⟩

/-! ### Submatrix Decomposition Strategy -/

private theorem orderEmbOfFin_eq_of_eq {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hs : s.card = k) (ht : t.card = k) (hst : s = t) :
    s.orderEmbOfFin hs = t.orderEmbOfFin ht := by
  subst hst
  rfl

private theorem rowSubmatrix_eq_of_eq {x y : ℕ}
    (M : Matrix (Fin x) (Fin y) (WithBot ℕ))
    {B₁ B₂ : Finset (Fin x)} (hB₁ : B₁.card = y) (hB₂ : B₂.card = y) (hB : B₁ = B₂) :
    rowSubmatrix M B₁ hB₁ = rowSubmatrix M B₂ hB₂ := by
  subst hB
  rfl

private theorem blockSubmatrix_eq_of_row_eq {x y : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    {B₁ B₂ A : Finset (Fin x)} (hB₁ : B₁.card = y) (hB₂ : B₂.card = y) (hA : A.card = y)
    (hB : B₁ = B₂) :
    blockSubmatrix M B₁ A hB₁ hA = blockSubmatrix M B₂ A hB₂ hA := by
  subst hB
  rfl

/-- Canonical equivalence `(Σ r : Fin l, Fin (y r)) ≃ Fin x` induced by a partition
`A : Fin l → Finset (Fin x)` of `Fin x` into subsets of cardinalities `y r`. -/
private noncomputable def equivSigmaOfPartition {l x : ℕ} (A : Fin l → Finset (Fin x))
    (y : Fin l → ℕ) (hA : ∀ r : Fin l, (A r).card = y r)
    (hdisj : ∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂))
    (hcov : ∀ j : Fin x, ∃ r : Fin l, j ∈ A r) :
    (Σ r : Fin l, Fin (y r)) ≃ Fin x := by
  refine Equiv.ofBijective (fun p ↦ (A p.1).orderEmbOfFin (hA p.1) p.2) ⟨?_, ?_⟩
  · rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    dsimp at heq
    have hm₁ : (A r₁).orderEmbOfFin (hA r₁) j₁ ∈ A r₁ :=
      Finset.orderEmbOfFin_mem (A r₁) (hA r₁) j₁
    have hm₂ : (A r₁).orderEmbOfFin (hA r₁) j₁ ∈ A r₂ := by
      rw [heq]
      exact Finset.orderEmbOfFin_mem (A r₂) (hA r₂) j₂
    have hr : r₁ = r₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj r₁ r₂ hne) hm₁ hm₂
    subst hr
    exact Sigma.ext rfl (heq_of_eq ((A r₁).orderEmbOfFin (hA r₁) |>.injective heq))
  · intro z
    rcases hcov z with ⟨r, hz⟩
    have hrange : z ∈ Set.range ((A r).orderEmbOfFin (hA r)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    rcases hrange with ⟨j, rfl⟩
    exact ⟨⟨r, j⟩, rfl⟩

/-- If `A` partitions `Fin x` with `(A r).card = y r` and `B` is a pairwise disjoint family of
subsets of `Fin x` with `(B r).card = y r`, then `B` also covers `Fin x`. -/
private theorem cover_of_disjoint_eq_card {l x : ℕ}
    (A B : Fin l → Finset (Fin x)) (y : Fin l → ℕ)
    (hA : ∀ r : Fin l, (A r).card = y r)
    (hA_disj : ∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂))
    (hA_cov : ∀ j : Fin x, ∃ r : Fin l, j ∈ A r)
    (hB : ∀ r : Fin l, (B r).card = y r)
    (hB_disj : ∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂)) :
    ∀ i : Fin x, ∃ r : Fin l, i ∈ B r := by
  have hA_univ : Finset.univ.biUnion A = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hA_cov j
  have hA_sum : ∑ r : Fin l, (A r).card = (Finset.univ : Finset (Fin x)).card := by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ hA_disj r₁ r₂ hne), hA_univ]
  have hB_card : (Finset.univ.biUnion B).card = (Finset.univ : Finset (Fin x)).card := by
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ hB_disj r₁ r₂ hne)]
    exact (Finset.sum_congr rfl fun r _ ↦ by rw [hB r, hA r]).trans hA_sum
  have hB_univ : Finset.univ.biUnion B = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq hB_card.symm)
  intro i
  have hi : i ∈ Finset.univ.biUnion B := by rw [hB_univ]; exact Finset.mem_univ i
  simpa using hi

/-- Any permutation `σ : Equiv.Perm (Fin x)` restricts on a `y`-element column subset `A` to a
local permutation `τ : Equiv.Perm (Fin y)` between `A` and `A.image σ`. -/
private noncomputable def localPermOfImage {x y : ℕ} (σ : Equiv.Perm (Fin x))
    (A : Finset (Fin x)) (hA : A.card = y) :
    Equiv.Perm (Fin y) := by
  have hB' : (A.image σ).card = y := by
    rw [Finset.card_image_of_injective A σ.injective, hA]
  let eA := A.orderEmbOfFin hA
  let eB' := (A.image σ).orderEmbOfFin hB'
  have hmem : ∀ j : Fin y, σ (eA j) ∈ Set.range eB' := by
    intro j
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem σ (Finset.orderEmbOfFin_mem A hA j)
  let f : Fin y → Fin y := fun j ↦ (hmem j).choose
  have hf : ∀ j : Fin y, eB' (f j) = σ (eA j) := fun j ↦ (hmem j).choose_spec
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 : eB' (f j₁) = eB' (f j₂) := congrArg eB' heq
    rw [hf j₁, hf j₂] at h1
    exact eA.injective (σ.injective h1)
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)

private theorem localPermOfImage_spec {x y : ℕ} (σ : Equiv.Perm (Fin x))
    (A : Finset (Fin x)) (hA : A.card = y) (j : Fin y) :
    (A.image σ).orderEmbOfFin
      (by rw [Finset.card_image_of_injective A σ.injective, hA])
      (localPermOfImage σ A hA j) = σ (A.orderEmbOfFin hA j) := by
  have hB' : (A.image σ).card = y := by
    rw [Finset.card_image_of_injective A σ.injective, hA]
  have hmem : ∀ j : Fin y, σ (A.orderEmbOfFin hA j) ∈
      Set.range ((A.image σ).orderEmbOfFin hB') := by
    intro j
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem σ (Finset.orderEmbOfFin_mem A hA j)
  exact (hmem j).choose_spec

/-- The sum of `M (σ j) j` over `j ∈ A` equals `permSum` of the block submatrix
`M(A.image σ, A)` along `localPermOfImage σ A hA`. -/
private theorem sum_columnBlock_eq_permSum_localPermOfImage {x y : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) (σ : Equiv.Perm (Fin x))
    (A : Finset (Fin x)) (hA : A.card = y) :
    ∑ j ∈ A, M (σ j) j =
      permSum (blockSubmatrix M (A.image σ) A
        (by rw [Finset.card_image_of_injective A σ.injective, hA]) hA)
        (localPermOfImage σ A hA) := by
  have hmap : A = Finset.univ.map (A.orderEmbOfFin hA).toEmbedding := by
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
  conv_lhs => rw [hmap, Finset.sum_map]
  rw [permSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RelEmbedding.coe_toEmbedding, blockSubmatrix_apply,
    localPermOfImage_spec σ A hA j]

/-- Constrained Submatrix Decomposition Theorem: if the columns of an $x \times x$ exponent matrix
$M$ are partitioned into blocks $A_0, \ldots, A_{l-1}$ of sizes $y_0, \ldots, y_{l-1}$, every
finite-sum permutation $\sigma$ maps each $A_r$ into an admissible row-subset family $F_r$, and the
constrained dominant submatrices $M(B_r, A_r)$ relative to $F_r$ occupy pairwise disjoint row
subsets $B_0, \ldots, B_{l-1}$, then $M$ possesses a dominant permutation $\sigma^*$ satisfying
$\sigma^*(A_r) = B_r$ for all $r$ and $\mathrm{dominantSum}(M) = \sum_{r=0}^{l-1} s_r$. -/
theorem hasDominantPerm_of_constrained_submatrix_decomposition {l x : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (A B : Fin l → Finset (Fin x)) (y : Fin l → ℕ)
    (F : Fin l → Set (Finset (Fin x)))
    (hA : ∀ r : Fin l, (A r).card = y r)
    (hA_disj : ∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂))
    (hA_cov : ∀ j : Fin x, ∃ r : Fin l, j ∈ A r)
    (hB : ∀ r : Fin l, (B r).card = y r)
    (hB_disj : ∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂))
    (hF_adm : ∀ σ : Equiv.Perm (Fin x), permSum M σ ≠ ⊥ → ∀ r : Fin l, (A r).image σ ∈ F r)
    (hdom : ∀ r : Fin l,
      IsConstrainedDominantSubmatrix (colSubmatrix M (A r) (hA r)) (F r) (B r) (hB r)) :
    ∃ σ : Equiv.Perm (Fin x),
      IsDominantPerm M σ ∧
      (∀ r : Fin l, (A r).image σ = B r) ∧
      dominantSum M = ∑ r : Fin l, dominantSum (blockSubmatrix M (B r) (A r) (hB r) (hA r)) := by
  classical
  have hB_cov : ∀ i : Fin x, ∃ r : Fin l, i ∈ B r :=
    cover_of_disjoint_eq_card A B y hA hA_disj hA_cov hB hB_disj
  let eDom := equivSigmaOfPartition A y hA hA_disj hA_cov
  let eCod := equivSigmaOfPartition B y hB hB_disj hB_cov
  let τ : ∀ r : Fin l, Equiv.Perm (Fin (y r)) :=
    fun r ↦ ((hasDominantPerm_iff _).mp (hdom r).2.1).choose
  have hτ : ∀ r : Fin l, IsDominantPerm (blockSubmatrix M (B r) (A r) (hB r) (hA r)) (τ r) :=
    fun r ↦ ((hasDominantPerm_iff _).mp (hdom r).2.1).choose_spec
  let σ : Equiv.Perm (Fin x) :=
    eDom.symm.trans ((Equiv.Perm.sigmaCongrRight τ).trans eCod)
  have hσ_apply : ∀ (r : Fin l) (j : Fin (y r)),
      σ ((A r).orderEmbOfFin (hA r) j) = (B r).orderEmbOfFin (hB r) (τ r j) := by
    intro r j
    have heDom : eDom ⟨r, j⟩ = (A r).orderEmbOfFin (hA r) j := rfl
    rw [← heDom]
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hσ_image : ∀ r : Fin l, (A r).image σ = B r := by
    intro r
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hrange : w ∈ Set.range ((A r).orderEmbOfFin (hA r)) := by
        rw [Finset.range_orderEmbOfFin]
        exact hw
      rcases hrange with ⟨j, rfl⟩
      rw [hσ_apply r j]
      exact Finset.orderEmbOfFin_mem (B r) (hB r) (τ r j)
    · intro hz
      have hrange : z ∈ Set.range ((B r).orderEmbOfFin (hB r)) := by
        rw [Finset.range_orderEmbOfFin]
        exact hz
      rcases hrange with ⟨i, rfl⟩
      refine ⟨(A r).orderEmbOfFin (hA r) ((τ r).symm i),
        Finset.orderEmbOfFin_mem (A r) (hA r) _, ?_⟩
      rw [hσ_apply r ((τ r).symm i), Equiv.apply_symm_apply]
  have hA_biUnion : Finset.univ.biUnion A = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hA_cov j
  have hpermSum_decomp : ∀ π : Equiv.Perm (Fin x),
      permSum M π = ∑ r : Fin l, ∑ j ∈ A r, M (π j) j := by
    intro π
    rw [permSum_def, ← hA_biUnion,
      Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ hA_disj r₁ r₂ hne)]
  have hσ_block : ∀ r : Fin l,
      ∑ j ∈ A r, M (σ j) j =
        ↑(dominantSum (blockSubmatrix M (B r) (A r) (hB r) (hA r))) := by
    intro r
    have hmap : A r = Finset.univ.map ((A r).orderEmbOfFin (hA r)).toEmbedding := by
      ext z
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
    conv_lhs => rw [hmap, Finset.sum_map]
    have hsum : ∑ j : Fin (y r), M (σ ((A r).orderEmbOfFin (hA r) j))
        ((A r).orderEmbOfFin (hA r) j) =
        permSum (blockSubmatrix M (B r) (A r) (hB r) (hA r)) (τ r) := by
      rw [permSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hσ_apply r j, blockSubmatrix_apply]
    change ∑ j : Fin (y r), M (σ ((A r).orderEmbOfFin (hA r) j))
      ((A r).orderEmbOfFin (hA r) j) = _
    rw [hsum, (hτ r).permSum_eq_dominantSum]
  have hσ_permSum : permSum M σ =
      ↑(∑ r : Fin l, dominantSum (blockSubmatrix M (B r) (A r) (hB r) (hA r))) := by
    rw [hpermSum_decomp σ, coe_sum_withBot]
    exact Finset.sum_congr rfl fun r _ ↦ hσ_block r
  have hσ_dom : IsDominantPerm M σ := by
    rw [isDominantPerm_iff]
    refine ⟨by rw [hσ_permSum]; exact WithBot.coe_ne_bot, fun π hπ ↦ ?_⟩
    by_cases hπ_bot : permSum M π = ⊥
    · rw [hπ_bot, hσ_permSum]
      exact WithBot.bot_lt_coe _
    · have hadm : ∀ r : Fin l, (A r).image π ∈ F r := hF_adm π hπ_bot
      have hle : ∀ r : Fin l, ∑ j ∈ A r, M (π j) j ≤ ∑ j ∈ A r, M (σ j) j := by
        intro r
        rw [sum_columnBlock_eq_permSum_localPermOfImage M π (A r) (hA r), hσ_block r]
        by_cases hBr : (A r).image π = B r
        · have hcard' : ((A r).image π).card = y r := by
            rw [Finset.card_image_of_injective (A r) π.injective, hA r]
          rw [blockSubmatrix_eq_of_row_eq M hcard' (hB r) (hA r) hBr,
            ← (hτ r).permSum_eq_dominantSum]
          exact (hτ r).le _
        · exact le_of_lt ((hdom r).2.2 ((A r).image π)
            (by rw [Finset.card_image_of_injective (A r) π.injective, hA r])
            (hadm r) hBr (localPermOfImage π (A r) (hA r)))
      have hex_diff : ∃ r₀ : Fin l, ∑ j ∈ A r₀, M (π j) j < ∑ j ∈ A r₀, M (σ j) j := by
        have hex_j : ∃ z : Fin x, π z ≠ σ z := by
          by_contra hall
          push Not at hall
          exact hπ (Equiv.ext hall)
        rcases hex_j with ⟨z, hz⟩
        rcases hA_cov z with ⟨r₀, hzr₀⟩
        refine ⟨r₀, ?_⟩
        rw [sum_columnBlock_eq_permSum_localPermOfImage M π (A r₀) (hA r₀), hσ_block r₀]
        by_cases hBr₀ : (A r₀).image π = B r₀
        · have hcard' : ((A r₀).image π).card = y r₀ := by
            rw [Finset.card_image_of_injective (A r₀) π.injective, hA r₀]
          rw [blockSubmatrix_eq_of_row_eq M hcard' (hB r₀) (hA r₀) hBr₀,
            ← (hτ r₀).permSum_eq_dominantSum]
          refine (hτ r₀).lt_of_ne ?_
          intro hloc_eq
          have hrange : z ∈ Set.range ((A r₀).orderEmbOfFin (hA r₀)) := by
            rw [Finset.range_orderEmbOfFin]
            exact hzr₀
          rcases hrange with ⟨j₀, rfl⟩
          have hspec := localPermOfImage_spec π (A r₀) (hA r₀) j₀
          have hemb_eq : ((A r₀).image π).orderEmbOfFin hcard'
              (localPermOfImage π (A r₀) (hA r₀) j₀) =
              (B r₀).orderEmbOfFin (hB r₀) (τ r₀ j₀) := by
            rw [hloc_eq, orderEmbOfFin_eq_of_eq hcard' (hB r₀) hBr₀]
          rw [hemb_eq, ← hσ_apply r₀ j₀] at hspec
          exact hz hspec.symm
        · exact (hdom r₀).2.2 ((A r₀).image π)
            (by rw [Finset.card_image_of_injective (A r₀) π.injective, hA r₀])
            (hadm r₀) hBr₀ (localPermOfImage π (A r₀) (hA r₀))
      rcases hex_diff with ⟨r₀, hr₀_lt⟩
      rw [hpermSum_decomp π, hpermSum_decomp σ]
      refine sum_withBot_lt_sum_of_le_of_lt Finset.univ
        (fun r ↦ ∑ j ∈ A r, M (π j) j)
        (fun r ↦ ∑ j ∈ A r, M (σ j) j)
        (fun r _ ↦ by rw [hσ_block r]; exact WithBot.coe_ne_bot)
        (fun r _ ↦ hle r)
        (Finset.mem_univ r₀) hr₀_lt
  refine ⟨σ, hσ_dom, hσ_image, ?_⟩
  have hcoe : (↑(dominantSum M) : WithBot ℕ) =
      ↑(∑ r : Fin l, dominantSum (blockSubmatrix M (B r) (A r) (hB r) (hA r))) := by
    rw [← hσ_dom.permSum_eq_dominantSum, hσ_permSum]
  exact natCast_withBot_inj.mp hcoe

/-- Unconstrained Submatrix Decomposition Theorem: if the columns of $M$ are partitioned into
$A_0, \ldots, A_{l-1}$ and the dominant submatrices $M(B_r, A_r)$ occupy pairwise disjoint row
subsets $B_0, \ldots, B_{l-1}$, then $M$ possesses a dominant permutation $\sigma^*$ satisfying
$\sigma^*(A_r) = B_r$ for all $r$ and $\mathrm{dominantSum}(M) = \sum_{r=0}^{l-1} s_r$. -/
theorem hasDominantPerm_of_submatrix_decomposition {l x : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (A B : Fin l → Finset (Fin x)) (y : Fin l → ℕ)
    (hA : ∀ r : Fin l, (A r).card = y r)
    (hA_disj : ∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂))
    (hA_cov : ∀ j : Fin x, ∃ r : Fin l, j ∈ A r)
    (hB : ∀ r : Fin l, (B r).card = y r)
    (hB_disj : ∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂))
    (hdom : ∀ r : Fin l,
      IsDominantSubmatrix (colSubmatrix M (A r) (hA r)) (B r) (hB r)) :
    ∃ σ : Equiv.Perm (Fin x),
      IsDominantPerm M σ ∧
      (∀ r : Fin l, (A r).image σ = B r) ∧
      dominantSum M = ∑ r : Fin l, dominantSum (blockSubmatrix M (B r) (A r) (hB r) (hA r)) :=
  hasDominantPerm_of_constrained_submatrix_decomposition M A B y (fun _ ↦ Set.univ)
    hA hA_disj hA_cov hB hB_disj (fun _ _ _ ↦ trivial)
    (fun r ↦ (isDominantSubmatrix_iff_constrained_univ _ _ _).mp (hdom r))

/-! ### Thick-Column Partition of $\mathrm{Fin}(\ell k)$ -/

/-- Order embedding of `Fin k` into the $r$-th thick block $[r k, (r + 1) k)$ of `Fin (ℓ * k)`. -/
def thickColEmb (ℓ k : ℕ) (r : Fin ℓ) : Fin k ↪o Fin (ℓ * k) where
  toFun j := ⟨r.val * k + j.val, by
    calc r.val * k + j.val < r.val * k + k := Nat.add_lt_add_left j.isLt (r.val * k)
    _ = (r.val + 1) * k := by ring
    _ ≤ ℓ * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt r.isLt)⟩
  inj' j₁ j₂ heq := Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))
  map_rel_iff' := by
    intro j₁ j₂
    change r.val * k + j₁.val ≤ r.val * k + j₂.val ↔ j₁.val ≤ j₂.val
    omega

@[simp]
theorem thickColEmb_val (ℓ k : ℕ) (r : Fin ℓ) (j : Fin k) :
    (thickColEmb ℓ k r j).val = r.val * k + j.val := by rfl

/-- The $r$-th thick column (or row block) $\{j \in \mathrm{Fin}(\ell k) \mid r k \le j < (r+1)k\}$
of width $k$. -/
def thickCol (ℓ k : ℕ) (r : Fin ℓ) : Finset (Fin (ℓ * k)) :=
  Finset.univ.map (thickColEmb ℓ k r).toEmbedding

/-- Membership in `thickCol ℓ k r` is equivalent to $r k \le j < (r + 1) k$. -/
theorem mem_thickCol_iff (ℓ k : ℕ) (r : Fin ℓ) (j : Fin (ℓ * k)) :
    j ∈ thickCol ℓ k r ↔ r.val * k ≤ j.val ∧ j.val < (r.val + 1) * k := by
  simp only [thickCol, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Nat.le_add_right _ _, ?_⟩
    calc r.val * k + i.val < r.val * k + k := Nat.add_lt_add_left i.isLt _
    _ = (r.val + 1) * k := by ring
  · rintro ⟨hlo, hhi⟩
    rw [Nat.add_mul, Nat.one_mul] at hhi
    have hlt : j.val - r.val * k < k := by omega
    refine ⟨⟨j.val - r.val * k, hlt⟩, Fin.ext ?_⟩
    change r.val * k + (j.val - r.val * k) = j.val
    omega

@[simp]
theorem card_thickCol (ℓ k : ℕ) (r : Fin ℓ) :
    (thickCol ℓ k r).card = k := by
  simp [thickCol]

/-- The canonical order embedding `(thickCol ℓ k r).orderEmbOfFin` agrees with `thickColEmb`. -/
@[simp]
theorem thickCol_orderEmbOfFin (ℓ k : ℕ) (r : Fin ℓ) :
    (thickCol ℓ k r).orderEmbOfFin (card_thickCol ℓ k r) = thickColEmb ℓ k r :=
  (Finset.orderEmbOfFin_unique' (card_thickCol ℓ k r) (fun i ↦ by simp [thickCol])).symm

theorem thickCol_orderEmbOfFin_apply_val (ℓ k : ℕ) (r : Fin ℓ) (j : Fin k) :
    ((thickCol ℓ k r).orderEmbOfFin (card_thickCol ℓ k r) j).val = r.val * k + j.val := by
  rw [thickCol_orderEmbOfFin, thickColEmb_val]

/-- Distinct thick columns are disjoint. -/
theorem thickCol_disjoint (ℓ k : ℕ) {r₁ r₂ : Fin ℓ} (h : r₁ ≠ r₂) :
    Disjoint (thickCol ℓ k r₁) (thickCol ℓ k r₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_thickCol_iff] at hj₁ hj₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
  · have hle : (r₁.val + 1) * k ≤ r₂.val * k := Nat.mul_le_mul_right k hlt
    omega
  · have hle : (r₂.val + 1) * k ≤ r₁.val * k := Nat.mul_le_mul_right k hgt
    omega

/-- The $\ell$ thick columns cover $\mathrm{Fin}(\ell k)$. -/
theorem thickCol_cover (ℓ k : ℕ) (j : Fin (ℓ * k)) :
    ∃ r : Fin ℓ, j ∈ thickCol ℓ k r := by
  have hk0 : 0 < k := by
    by_contra hk
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact Nat.not_lt_zero j.val (by simpa using j.isLt)
  have hr_lt : j.val / k < ℓ := Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm])
  refine ⟨⟨j.val / k, hr_lt⟩, ?_⟩
  rw [mem_thickCol_iff]
  dsimp
  refine ⟨Nat.div_mul_le_self j.val k, ?_⟩
  calc j.val = (j.val / k) * k + j.val % k := by
        rw [Nat.mul_comm (j.val / k) k]
        exact (Nat.div_add_mod j.val k).symm
  _ < (j.val / k) * k + k := Nat.add_lt_add_left (Nat.mod_lt j.val hk0) _
  _ = (j.val / k + 1) * k := by ring

/-- Constrained Submatrix Decomposition for $\ell$ thick columns of width $k$. -/
theorem hasDominantPerm_of_thickCol_constrained_decomposition {ℓ k : ℕ}
    (M : Matrix (Fin (ℓ * k)) (Fin (ℓ * k)) (WithBot ℕ))
    (B : Fin ℓ → Finset (Fin (ℓ * k)))
    (F : Fin ℓ → Set (Finset (Fin (ℓ * k))))
    (hB : ∀ r : Fin ℓ, (B r).card = k)
    (hB_disj : ∀ r₁ r₂ : Fin ℓ, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂))
    (hF_adm : ∀ σ : Equiv.Perm (Fin (ℓ * k)), permSum M σ ≠ ⊥ →
      ∀ r : Fin ℓ, (thickCol ℓ k r).image σ ∈ F r)
    (hdom : ∀ r : Fin ℓ,
      IsConstrainedDominantSubmatrix
        (colSubmatrix M (thickCol ℓ k r) (card_thickCol ℓ k r))
        (F r) (B r) (hB r)) :
    ∃ σ : Equiv.Perm (Fin (ℓ * k)),
      IsDominantPerm M σ ∧
      (∀ r : Fin ℓ, (thickCol ℓ k r).image σ = B r) ∧
      dominantSum M = ∑ r : Fin ℓ, dominantSum
        (blockSubmatrix M (B r) (thickCol ℓ k r) (hB r) (card_thickCol ℓ k r)) :=
  hasDominantPerm_of_constrained_submatrix_decomposition M (thickCol ℓ k) B (fun _ ↦ k) F
    (card_thickCol ℓ k) (fun _ _ h ↦ thickCol_disjoint ℓ k h) (thickCol_cover ℓ k)
    hB hB_disj hF_adm hdom

/-! ### Benchmark Matrices: Figure 1 and Example 1 / Figure 2 -/

/-- The $4 \times 4$ exponent matrix from Figure 1 illustrating the unconstrained submatrix
decomposition strategy. -/
def fig1Matrix : Matrix (Fin 4) (Fin 4) (WithBot ℕ) :=
  Matrix.of ![![(6 : WithBot ℕ), 3, 0, 0],
              ![4, 2, 1, 2],
              ![0, 0, 3, 6],
              ![2, 1, 2, 4]]

/-- The dominant permutation $\sigma^* = (1, 2, 4, 3)$ ($0$-indexed: `(0, 1, 3, 2)`, swapping
indices `2` and `3`) of `fig1Matrix`. -/
def fig1Perm : Equiv.Perm (Fin 4) :=
  Equiv.swap (2 : Fin 4) (3 : Fin 4)

/-- The permutation sum of `fig1Matrix` at `fig1Perm` is `16`. -/
theorem permSum_fig1Matrix_fig1Perm :
    permSum fig1Matrix fig1Perm = (16 : WithBot ℕ) := by
  rw [permSum_def]
  decide

/-- `fig1Perm` is the dominant permutation of `fig1Matrix`. -/
theorem isDominantPerm_fig1Matrix :
    IsDominantPerm fig1Matrix fig1Perm := by
  rw [isDominantPerm_iff]
  simp_rw [permSum_def]
  decide

/-- `fig1Matrix` possesses a dominant permutation. -/
theorem hasDominantPerm_fig1Matrix :
    HasDominantPerm fig1Matrix :=
  isDominantPerm_fig1Matrix.hasDominantPerm

/-- The dominant sum of `fig1Matrix` is `16`. -/
theorem dominantSum_fig1Matrix :
    dominantSum fig1Matrix = 16 := by
  have h := isDominantPerm_fig1Matrix.permSum_eq_dominantSum
  rw [permSum_fig1Matrix_fig1Perm] at h
  exact (natCast_withBot_inj.mp h).symm

private theorem orderEmbOfFin_pair {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (hcard : ({a, b} : Finset α).card = 2) :
    ({a, b} : Finset α).orderEmbOfFin hcard 0 = a ∧
      ({a, b} : Finset α).orderEmbOfFin hcard 1 = b := by
  have hmem0 := Finset.orderEmbOfFin_mem ({a, b} : Finset α) hcard 0
  have hmem1 := Finset.orderEmbOfFin_mem ({a, b} : Finset α) hcard 1
  have hlt : ({a, b} : Finset α).orderEmbOfFin hcard 0 <
      ({a, b} : Finset α).orderEmbOfFin hcard 1 :=
    (({a, b} : Finset α).orderEmbOfFin hcard).strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
  rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;>
    simp_all [lt_asymm]

private theorem permSum_fin_two (N : Matrix (Fin 2) (Fin 2) (WithBot ℕ))
    (σ : Equiv.Perm (Fin 2)) :
    permSum N σ = N 0 0 + N 1 1 ∨ permSum N σ = N 1 0 + N 0 1 := by
  rw [permSum_def, Fin.sum_univ_two]
  have h0_cases : (σ 0).val = 0 ∨ (σ 0).val = 1 := by omega
  have h1_cases : (σ 1).val = 0 ∨ (σ 1).val = 1 := by omega
  rcases h0_cases with h0v | h0v <;> rcases h1_cases with h1v | h1v
  · have h0 : σ 0 = 0 := Fin.ext h0v
    have h1 : σ 1 = 0 := Fin.ext h1v
    exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · have h0 : σ 0 = 0 := Fin.ext h0v
    have h1 : σ 1 = 1 := Fin.ext h1v
    left; simp [h0, h1]
  · have h0 : σ 0 = 1 := Fin.ext h0v
    have h1 : σ 1 = 0 := Fin.ext h1v
    right; simp [h0, h1]
  · have h0 : σ 0 = 1 := Fin.ext h0v
    have h1 : σ 1 = 1 := Fin.ext h1v
    exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

private theorem blockSubmatrix_fin2_eq {M : Matrix (Fin 4) (Fin 4) (WithBot ℕ)}
    {r : Fin 2} {a b : Fin 4} (hab : a < b) (hB : ({a, b} : Finset (Fin 4)).card = 2)
    (C : Matrix (Fin 2) (Fin 2) (WithBot ℕ))
    (hc0 : M a (thickColEmb 2 2 r 0) = C 0 0 ∧ M a (thickColEmb 2 2 r 1) = C 0 1)
    (hc1 : M b (thickColEmb 2 2 r 0) = C 1 0 ∧ M b (thickColEmb 2 2 r 1) = C 1 1) :
    blockSubmatrix M {a, b} (thickCol 2 2 r) hB (card_thickCol 2 2 r) = C := by
  have hp := orderEmbOfFin_pair hab hB
  have hemb : ∀ j : Fin 2,
      (thickCol 2 2 r).orderEmbOfFin (card_thickCol 2 2 r) j = thickColEmb 2 2 r j :=
    fun j ↦ Fin.ext (thickCol_orderEmbOfFin_apply_val 2 2 r j)
  ext i j
  rw [blockSubmatrix_apply, hemb j]
  fin_cases i <;> fin_cases j <;> simp [hp.1, hp.2, hc0, hc1]

private theorem blockSubmatrix_fin2_dominantSum {M : Matrix (Fin 4) (Fin 4) (WithBot ℕ)}
    {B A : Finset (Fin 4)} {hB : B.card = 2} {hA : A.card = 2}
    {C : Matrix (Fin 2) (Fin 2) (WithBot ℕ)} (hC : blockSubmatrix M B A hB hA = C)
    (σ : Equiv.Perm (Fin 2)) (hdom : IsDominantPerm C σ) (s : ℕ)
    (hs : permSum C σ = (s : WithBot ℕ)) :
    dominantSum (blockSubmatrix M B A hB hA) = s := by
  rw [hC]
  have h := hdom.permSum_eq_dominantSum
  rw [hs] at h
  exact (natCast_withBot_inj.mp h).symm

private theorem isConstrainedDominantSubmatrix_fin4_thickCol
    (M : Matrix (Fin 4) (Fin 4) (WithBot ℕ)) (r : Fin 2)
    (P : Set (Finset (Fin 4))) (B : Finset (Fin 4)) (hB : B.card = 2) (hPB : B ∈ P)
    (C : Matrix (Fin 2) (Fin 2) (WithBot ℕ))
    (hC : blockSubmatrix M B (thickCol 2 2 r) hB (card_thickCol 2 2 r) = C)
    (σ : Equiv.Perm (Fin 2)) (hdom : IsDominantPerm C σ) (s : ℕ)
    (hs : permSum C σ = (s : WithBot ℕ))
    (hlt : ∀ a b : Fin 4, a < b → ({a, b} : Finset (Fin 4)) ∈ P → {a, b} ≠ B →
      M a (thickColEmb 2 2 r 0) + M b (thickColEmb 2 2 r 1) < (s : WithBot ℕ) ∧
      M b (thickColEmb 2 2 r 0) + M a (thickColEmb 2 2 r 1) < (s : WithBot ℕ)) :
    IsConstrainedDominantSubmatrix
      (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) P B hB := by
  have hdomB : HasDominantPerm (rowSubmatrix
      (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) B hB) := by
    change HasDominantPerm (blockSubmatrix M B (thickCol 2 2 r) hB (card_thickCol 2 2 r))
    rw [hC]
    exact hdom.hasDominantPerm
  have hsum : dominantSum (rowSubmatrix
      (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) B hB) = s :=
    blockSubmatrix_fin2_dominantSum hC σ hdom s hs
  refine ⟨hPB, hdomB, fun B' hB' hPB' hne σ' ↦ ?_⟩
  rw [hsum]
  rcases Finset.card_eq_two.mp hB' with ⟨a, b, hab, rfl⟩
  have hpair : ∀ (x y : Fin 4), x < y → ∀ (hc : ({x, y} : Finset (Fin 4)).card = 2),
      ({x, y} : Finset (Fin 4)) ∈ P → {x, y} ≠ B → permSum (rowSubmatrix
        (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) {x, y} hc) σ' <
        (s : WithBot ℕ) := by
    intro x y hxy hc hPxy hnexy
    have hp := orderEmbOfFin_pair hxy hc
    have hb := hlt x y hxy hPxy hnexy
    have hemb : ∀ j : Fin 2,
        (thickCol 2 2 r).orderEmbOfFin (card_thickCol 2 2 r) j = thickColEmb 2 2 r j :=
      fun j ↦ Fin.ext (thickCol_orderEmbOfFin_apply_val 2 2 r j)
    rcases permSum_fin_two (rowSubmatrix
        (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) {x, y} hc) σ' with hσ' | hσ'
    · rw [hσ', rowSubmatrix_apply, rowSubmatrix_apply, hp.1, hp.2,
        colSubmatrix_apply, colSubmatrix_apply, hemb 0, hemb 1]
      exact hb.1
    · rw [hσ', rowSubmatrix_apply, rowSubmatrix_apply, hp.1, hp.2,
        colSubmatrix_apply, colSubmatrix_apply, hemb 0, hemb 1]
      exact hb.2
  rcases lt_or_gt_of_ne hab with hxy | hyx
  · exact hpair a b hxy hB' hPB' hne
  · have hcomm : ({a, b} : Finset (Fin 4)) = {b, a} := Finset.pair_comm a b
    have hB'' : ({b, a} : Finset (Fin 4)).card = 2 := by rwa [← hcomm]
    rw [rowSubmatrix_eq_of_eq _ hB' hB'' hcomm]
    exact hpair b a hyx hB'' (hcomm ▸ hPB') (hcomm ▸ hne)

private theorem fig1_block0_eq :
    blockSubmatrix fig1Matrix ({0, 1} : Finset (Fin 4)) (thickCol 2 2 0)
      (by decide) (card_thickCol 2 2 0) =
      Matrix.of ![![(6 : WithBot ℕ), 3], ![4, 2]] :=
  blockSubmatrix_fin2_eq (by decide) (by decide) _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

private theorem fig1_block1_eq :
    blockSubmatrix fig1Matrix ({2, 3} : Finset (Fin 4)) (thickCol 2 2 1)
      (by decide) (card_thickCol 2 2 1) =
      Matrix.of ![![(3 : WithBot ℕ), 6], ![2, 4]] :=
  blockSubmatrix_fin2_eq (by decide) (by decide) _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- On the first thick column `{0, 1}` of `fig1Matrix`, rows `{0, 1}` form its dominant
submatrix. -/
theorem isDominantSubmatrix_fig1Matrix_left :
    IsDominantSubmatrix
      (colSubmatrix fig1Matrix (thickCol 2 2 0) (card_thickCol 2 2 0))
      ({0, 1} : Finset (Fin 4)) (by decide) := by
  rw [isDominantSubmatrix_iff_constrained_univ]
  refine isConstrainedDominantSubmatrix_fin4_thickCol fig1Matrix 0 Set.univ {0, 1}
    (by decide) trivial _ fig1_block0_eq 1
    (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
    (by rw [permSum_def]; decide) ?_
  intro a b hab _ hne
  fin_cases a <;> fin_cases b <;> revert hne hab <;> decide

/-- On the second thick column `{2, 3}` of `fig1Matrix`, rows `{2, 3}` form its dominant
submatrix. -/
theorem isDominantSubmatrix_fig1Matrix_right :
    IsDominantSubmatrix
      (colSubmatrix fig1Matrix (thickCol 2 2 1) (card_thickCol 2 2 1))
      ({2, 3} : Finset (Fin 4)) (by decide) := by
  rw [isDominantSubmatrix_iff_constrained_univ]
  refine isConstrainedDominantSubmatrix_fin4_thickCol fig1Matrix 1 Set.univ {2, 3}
    (by decide) trivial _ fig1_block1_eq (Equiv.swap 0 1)
    (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
    (by rw [permSum_def]; decide) ?_
  intro a b hab _ hne
  fin_cases a <;> fin_cases b <;> revert hne hab <;> decide

/-- Remark 2 submatrix decomposition derivation for Figure 1 (`fig1Matrix`). -/
theorem hasDominantPerm_fig1Matrix_via_decomp :
    ∃ σ : Equiv.Perm (Fin 4),
      IsDominantPerm fig1Matrix σ ∧
      (thickCol 2 2 0).image σ = ({0, 1} : Finset (Fin 4)) ∧
      (thickCol 2 2 1).image σ = ({2, 3} : Finset (Fin 4)) ∧
      dominantSum fig1Matrix = 16 := by
  let B : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  have hB : ∀ r : Fin 2, (B r).card = 2 := by
    intro r
    fin_cases r <;> decide
  have hB_disj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂) := by
    intro r₁ r₂ hne
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all [B]
  have hdom : ∀ r : Fin 2,
      IsDominantSubmatrix
        (colSubmatrix fig1Matrix (thickCol 2 2 r) (card_thickCol 2 2 r))
        (B r) (hB r) := by
    intro r
    fin_cases r
    · exact isDominantSubmatrix_fig1Matrix_left
    · exact isDominantSubmatrix_fig1Matrix_right
  rcases hasDominantPerm_of_submatrix_decomposition (l := 2) fig1Matrix (thickCol 2 2) B
      (fun _ ↦ 2) (card_thickCol 2 2) (fun _ _ h ↦ thickCol_disjoint 2 2 h) (thickCol_cover 2 2)
      hB hB_disj hdom with ⟨σ, hσ, himg, hsum⟩
  refine ⟨σ, hσ, himg 0, himg 1, ?_⟩
  have h0 : dominantSum (blockSubmatrix fig1Matrix (B 0) (thickCol 2 2 0) (hB 0)
      (card_thickCol 2 2 0)) = 8 := by
    change dominantSum (blockSubmatrix fig1Matrix ({0, 1} : Finset (Fin 4))
      (thickCol 2 2 0) (by decide) (card_thickCol 2 2 0)) = 8
    exact blockSubmatrix_fin2_dominantSum fig1_block0_eq 1
      (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
      (by rw [permSum_def]; decide)
  have h1 : dominantSum (blockSubmatrix fig1Matrix (B 1) (thickCol 2 2 1) (hB 1)
      (card_thickCol 2 2 1)) = 8 := by
    change dominantSum (blockSubmatrix fig1Matrix ({2, 3} : Finset (Fin 4))
      (thickCol 2 2 1) (by decide) (card_thickCol 2 2 1)) = 8
    exact blockSubmatrix_fin2_dominantSum fig1_block1_eq (Equiv.swap 0 1)
      (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
      (by rw [permSum_def]; decide)
  rw [hsum, Fin.sum_univ_two, h0, h1]

/-- The $4 \times 4$ exponent matrix from Example 1 / Figure 2 illustrating the constrained
submatrix decomposition strategy in the presence of $-\infty$ (`⊥`) entries. -/
def fig2Matrix : Matrix (Fin 4) (Fin 4) (WithBot ℕ) :=
  Matrix.of ![![(0 : WithBot ℕ), 0, ⊥, ⊥],
              ![4, 2, 1, 2],
              ![2, 1, 2, 4],
              ![0, 0, 3, 6]]

/-- The dominant permutation $\sigma^* = (2, 1, 3, 4)$ ($0$-indexed: `(1, 0, 2, 3)`, swapping
indices `0` and `1`) of `fig2Matrix`. -/
def fig2Perm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) (1 : Fin 4)

/-- The permutation sum of `fig2Matrix` at `fig2Perm` is `12`. -/
theorem permSum_fig2Matrix_fig2Perm :
    permSum fig2Matrix fig2Perm = (12 : WithBot ℕ) := by
  rw [permSum_def]
  decide

/-- `fig2Perm` is the dominant permutation of `fig2Matrix`. -/
theorem isDominantPerm_fig2Matrix :
    IsDominantPerm fig2Matrix fig2Perm := by
  rw [isDominantPerm_iff]
  simp_rw [permSum_def]
  decide

/-- `fig2Matrix` possesses a dominant permutation. -/
theorem hasDominantPerm_fig2Matrix :
    HasDominantPerm fig2Matrix :=
  isDominantPerm_fig2Matrix.hasDominantPerm

/-- The dominant sum of `fig2Matrix` is `12`. -/
theorem dominantSum_fig2Matrix :
    dominantSum fig2Matrix = 12 := by
  have h := isDominantPerm_fig2Matrix.permSum_eq_dominantSum
  rw [permSum_fig2Matrix_fig2Perm] at h
  exact (natCast_withBot_inj.mp h).symm

private theorem fig2_block0_eq :
    blockSubmatrix fig2Matrix ({0, 1} : Finset (Fin 4)) (thickCol 2 2 0)
      (by decide) (card_thickCol 2 2 0) =
      Matrix.of ![![(0 : WithBot ℕ), 0], ![4, 2]] :=
  blockSubmatrix_fin2_eq (by decide) (by decide) _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

private theorem fig2_block1_eq :
    blockSubmatrix fig2Matrix ({2, 3} : Finset (Fin 4)) (thickCol 2 2 1)
      (by decide) (card_thickCol 2 2 1) =
      Matrix.of ![![(2 : WithBot ℕ), 4], ![3, 6]] :=
  blockSubmatrix_fin2_eq (by decide) (by decide) _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- On the first thick column `{0, 1}` of `fig2Matrix`, rows `{0, 1}` form the constrained
dominant submatrix relative to `{B | (0 : Fin 4) ∈ B}`. -/
theorem isConstrainedDominantSubmatrix_fig2Matrix_left :
    IsConstrainedDominantSubmatrix
      (colSubmatrix fig2Matrix (thickCol 2 2 0) (card_thickCol 2 2 0))
      {B : Finset (Fin 4) | (0 : Fin 4) ∈ B}
      ({0, 1} : Finset (Fin 4)) (by decide) := by
  refine isConstrainedDominantSubmatrix_fin4_thickCol fig2Matrix 0
    {B : Finset (Fin 4) | (0 : Fin 4) ∈ B} {0, 1} (by decide) (by decide) _
    fig2_block0_eq (Equiv.swap 0 1)
    (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 4
    (by rw [permSum_def]; decide) ?_
  intro a b hab hmem hne
  have hmem0 : (0 : Fin 4) ∈ ({a, b} : Finset (Fin 4)) := hmem
  fin_cases a <;> fin_cases b <;> revert hmem0 hne hab <;> decide

/-- On the second thick column `{2, 3}` of `fig2Matrix`, rows `{2, 3}` form the dominant
submatrix. -/
theorem isDominantSubmatrix_fig2Matrix_right :
    IsDominantSubmatrix
      (colSubmatrix fig2Matrix (thickCol 2 2 1) (card_thickCol 2 2 1))
      ({2, 3} : Finset (Fin 4)) (by decide) := by
  rw [isDominantSubmatrix_iff_constrained_univ]
  refine isConstrainedDominantSubmatrix_fin4_thickCol fig2Matrix 1 Set.univ {2, 3}
    (by decide) trivial _ fig2_block1_eq 1
    (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
    (by rw [permSum_def]; decide) ?_
  intro a b hab _ hne
  fin_cases a <;> fin_cases b <;> revert hne hab <;> decide

/-- Constrained submatrix decomposition derivation for Example 1 / Figure 2 (`fig2Matrix`),
using Remark 1 (`subset_image_of_compl_eq_bot`) on row `0`. -/
theorem hasDominantPerm_fig2Matrix_via_decomp :
    ∃ σ : Equiv.Perm (Fin 4),
      IsDominantPerm fig2Matrix σ ∧
      (thickCol 2 2 0).image σ = ({0, 1} : Finset (Fin 4)) ∧
      (thickCol 2 2 1).image σ = ({2, 3} : Finset (Fin 4)) ∧
      dominantSum fig2Matrix = 12 := by
  let B : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  let F : Fin 2 → Set (Finset (Fin 4)) := ![{S | (0 : Fin 4) ∈ S}, Set.univ]
  have hB : ∀ r : Fin 2, (B r).card = 2 := by
    intro r
    fin_cases r <;> decide
  have hB_disj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂) := by
    intro r₁ r₂ hne
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all [B]
  have hF_adm : ∀ σ : Equiv.Perm (Fin 4), permSum fig2Matrix σ ≠ ⊥ →
      ∀ r : Fin 2, (thickCol 2 2 r).image σ ∈ F r := by
    intro σ hσ r
    fin_cases r
    · simp only [F]
      have hbot : ∀ i ∈ ({0} : Finset (Fin 4)), ∀ j ∉ thickCol 2 2 0, fig2Matrix i j = ⊥ := by
        intro i hi j hj
        rw [Finset.mem_singleton.mp hi]
        fin_cases j <;> revert hj <;> decide
      exact subset_image_of_compl_eq_bot hσ hbot (Finset.mem_singleton_self 0)
    · simp [F]
  have hdom : ∀ r : Fin 2,
      IsConstrainedDominantSubmatrix
        (colSubmatrix fig2Matrix (thickCol 2 2 r) (card_thickCol 2 2 r))
        (F r) (B r) (hB r) := by
    intro r
    fin_cases r
    · exact isConstrainedDominantSubmatrix_fig2Matrix_left
    · exact (isDominantSubmatrix_iff_constrained_univ _ _ _).mp
        isDominantSubmatrix_fig2Matrix_right
  rcases hasDominantPerm_of_thickCol_constrained_decomposition (ℓ := 2) (k := 2) fig2Matrix B F
      hB hB_disj hF_adm hdom with ⟨σ, hσ, himg, hsum⟩
  refine ⟨σ, hσ, himg 0, himg 1, ?_⟩
  have h0 : dominantSum (blockSubmatrix fig2Matrix (B 0) (thickCol 2 2 0) (hB 0)
      (card_thickCol 2 2 0)) = 4 := by
    change dominantSum (blockSubmatrix fig2Matrix ({0, 1} : Finset (Fin 4))
      (thickCol 2 2 0) (by decide) (card_thickCol 2 2 0)) = 4
    exact blockSubmatrix_fin2_dominantSum fig2_block0_eq (Equiv.swap 0 1)
      (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 4
      (by rw [permSum_def]; decide)
  have h1 : dominantSum (blockSubmatrix fig2Matrix (B 1) (thickCol 2 2 1) (hB 1)
      (card_thickCol 2 2 1)) = 8 := by
    change dominantSum (blockSubmatrix fig2Matrix ({2, 3} : Finset (Fin 4))
      (thickCol 2 2 1) (by decide) (card_thickCol 2 2 1)) = 8
    exact blockSubmatrix_fin2_dominantSum fig2_block1_eq 1
      (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
      (by rw [permSum_def]; decide)
  rw [hsum, Fin.sum_univ_two, h0, h1]

/-! ### Counterexample to Remark 2 under Literal Definition 3 -/

private theorem not_hasDominantPerm_of_fin2_tie {N : Matrix (Fin 2) (Fin 2) (WithBot ℕ)}
    (htie : N 0 0 + N 1 1 = N 1 0 + N 0 1) : ¬ HasDominantPerm N := by
  rw [hasDominantPerm_iff]
  rintro ⟨σ, hσ⟩
  have hsum : ∀ π : Equiv.Perm (Fin 2), permSum N π = N 0 0 + N 1 1 := fun π ↦ by
    rcases permSum_fin_two N π with h | h
    · exact h
    · exact h.trans htie.symm
  by_cases h1 : σ = 1
  · have hlt := hσ.lt_of_ne (by rw [h1]; decide : Equiv.swap (0 : Fin 2) 1 ≠ σ)
    rw [hsum, hsum] at hlt
    exact lt_irrefl _ hlt
  · have hlt := hσ.lt_of_ne (Ne.symm h1)
    rw [hsum, hsum] at hlt
    exact lt_irrefl _ hlt

private theorem isLiteralDominantSubmatrix_fin4_thickCol
    (M : Matrix (Fin 4) (Fin 4) (WithBot ℕ)) (r : Fin 2)
    (B : Finset (Fin 4)) (hB : B.card = 2)
    (C : Matrix (Fin 2) (Fin 2) (WithBot ℕ))
    (hC : blockSubmatrix M B (thickCol 2 2 r) hB (card_thickCol 2 2 r) = C)
    (σ : Equiv.Perm (Fin 2)) (hdom : IsDominantPerm C σ) (s : ℕ)
    (hs : permSum C σ = (s : WithBot ℕ))
    (hlt : ∀ a b : Fin 4, a < b → ({a, b} : Finset (Fin 4)) ≠ B →
      M a (thickColEmb 2 2 r 0) + M b (thickColEmb 2 2 r 1) =
          M b (thickColEmb 2 2 r 0) + M a (thickColEmb 2 2 r 1) ∨
        (M a (thickColEmb 2 2 r 0) + M b (thickColEmb 2 2 r 1) < (s : WithBot ℕ) ∧
          M b (thickColEmb 2 2 r 0) + M a (thickColEmb 2 2 r 1) < (s : WithBot ℕ))) :
    IsLiteralDominantSubmatrix
      (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) B hB := by
  have hdomB : HasDominantPerm (rowSubmatrix
      (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) B hB) := by
    change HasDominantPerm (blockSubmatrix M B (thickCol 2 2 r) hB (card_thickCol 2 2 r))
    rw [hC]
    exact hdom.hasDominantPerm
  have hsum : dominantSum (rowSubmatrix
      (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) B hB) = s :=
    blockSubmatrix_fin2_dominantSum hC σ hdom s hs
  refine ⟨hdomB, fun B' hB' hne hdom' ↦ ?_⟩
  rw [hsum]
  rcases Finset.card_eq_two.mp hB' with ⟨a, b, hab, rfl⟩
  have hpair : ∀ (x y : Fin 4), x < y → ∀ (hc : ({x, y} : Finset (Fin 4)).card = 2),
      {x, y} ≠ B →
      HasDominantPerm (rowSubmatrix
        (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) {x, y} hc) →
      dominantSum (rowSubmatrix
        (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) {x, y} hc) < s := by
    intro x y hxy hc hnexy hdomxy
    have hp := orderEmbOfFin_pair hxy hc
    have hemb : ∀ j : Fin 2,
        (thickCol 2 2 r).orderEmbOfFin (card_thickCol 2 2 r) j = thickColEmb 2 2 r j :=
      fun j ↦ Fin.ext (thickCol_orderEmbOfFin_apply_val 2 2 r j)
    let N := rowSubmatrix
      (colSubmatrix M (thickCol 2 2 r) (card_thickCol 2 2 r)) {x, y} hc
    have hN00 : N 0 0 = M x (thickColEmb 2 2 r 0) := by
      simp [N, rowSubmatrix_apply, colSubmatrix_apply, hp.1, hemb 0]
    have hN01 : N 0 1 = M x (thickColEmb 2 2 r 1) := by
      simp [N, rowSubmatrix_apply, colSubmatrix_apply, hp.1, hemb 1]
    have hN10 : N 1 0 = M y (thickColEmb 2 2 r 0) := by
      simp [N, rowSubmatrix_apply, colSubmatrix_apply, hp.2, hemb 0]
    have hN11 : N 1 1 = M y (thickColEmb 2 2 r 1) := by
      simp [N, rowSubmatrix_apply, colSubmatrix_apply, hp.2, hemb 1]
    rcases hlt x y hxy hnexy with htie | ⟨hb1, hb2⟩
    · exfalso
      apply not_hasDominantPerm_of_fin2_tie (N := N) _ hdomxy
      simpa [hN00, hN01, hN10, hN11] using htie
    · rcases (hasDominantPerm_iff N).mp hdomxy with ⟨σ', hσ'⟩
      have hlt_bot : permSum N σ' < (s : WithBot ℕ) := by
        rcases permSum_fin_two N σ' with hσ'0 | hσ'1
        · rwa [hσ'0, hN00, hN11]
        · rwa [hσ'1, hN10, hN01]
      rw [hσ'.permSum_eq_dominantSum, natCast_withBot_lt_iff] at hlt_bot
      exact hlt_bot
  rcases lt_or_gt_of_ne hab with hxy | hyx
  · exact hpair a b hxy hB' hne hdom'
  · have hcomm : ({a, b} : Finset (Fin 4)) = {b, a} := Finset.pair_comm a b
    have hB'' : ({b, a} : Finset (Fin 4)).card = 2 := by rwa [← hcomm]
    rw [rowSubmatrix_eq_of_eq _ hB' hB'' hcomm] at hdom' ⊢
    exact hpair b a hyx hB'' (hcomm ▸ hne) hdom'

/-- Counterexample $4 \times 4$ matrix demonstrating that Remark 2 fails under literal
Definition 3 (`IsLiteralDominantSubmatrix`): on column blocks `{0, 1}` and `{2, 3}`, rows
`{0, 2}` and `{1, 3}` are literal dominant submatrices (with `{0, 1}` and `{1, 2}` disqualified
only by $11 = 11$ diagonal ties), yet `rem2CexM` has no dominant permutation because
`(0, 1, 3, 2)`, `(1, 0, 3, 2)`, and `(3, 0, 2, 1)` all tie at `18`. -/
def rem2CexM : Matrix (Fin 4) (Fin 4) (WithBot ℕ) :=
  Matrix.of ![![(5 : WithBot ℕ), 7, 0, 0],
              ![4, 6, 5, 7],
              ![1, 0, 4, 6],
              ![0, 0, 1, 0]]

private theorem rem2CexM_block0_eq :
    blockSubmatrix rem2CexM ({0, 2} : Finset (Fin 4)) (thickCol 2 2 0)
      (by decide) (card_thickCol 2 2 0) =
      Matrix.of ![![(5 : WithBot ℕ), 7], ![1, 0]] :=
  blockSubmatrix_fin2_eq (by decide) (by decide) _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

private theorem rem2CexM_block1_eq :
    blockSubmatrix rem2CexM ({1, 3} : Finset (Fin 4)) (thickCol 2 2 1)
      (by decide) (card_thickCol 2 2 1) =
      Matrix.of ![![(5 : WithBot ℕ), 7], ![1, 0]] :=
  blockSubmatrix_fin2_eq (by decide) (by decide) _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- On the first column block `{0, 1}` of `rem2CexM`, rows `{0, 2}` form a literal dominant
submatrix (`IsLiteralDominantSubmatrix`). -/
theorem isLiteralDominantSubmatrix_rem2CexM_left :
    IsLiteralDominantSubmatrix
      (colSubmatrix rem2CexM (thickCol 2 2 0) (card_thickCol 2 2 0))
      ({0, 2} : Finset (Fin 4)) (by decide) := by
  refine isLiteralDominantSubmatrix_fin4_thickCol rem2CexM 0 {0, 2} (by decide) _
    rem2CexM_block0_eq (Equiv.swap 0 1)
    (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
    (by rw [permSum_def]; decide) ?_
  intro a b hab hne
  fin_cases a <;> fin_cases b <;> revert hne hab <;> decide

/-- On the second column block `{2, 3}` of `rem2CexM`, rows `{1, 3}` form a literal dominant
submatrix (`IsLiteralDominantSubmatrix`). -/
theorem isLiteralDominantSubmatrix_rem2CexM_right :
    IsLiteralDominantSubmatrix
      (colSubmatrix rem2CexM (thickCol 2 2 1) (card_thickCol 2 2 1))
      ({1, 3} : Finset (Fin 4)) (by decide) := by
  refine isLiteralDominantSubmatrix_fin4_thickCol rem2CexM 1 {1, 3} (by decide) _
    rem2CexM_block1_eq (Equiv.swap 0 1)
    (by rw [isDominantPerm_iff]; simp_rw [permSum_def]; decide) 8
    (by rw [permSum_def]; decide) ?_
  intro a b hab hne
  fin_cases a <;> fin_cases b <;> revert hne hab <;> decide

/-- The matrix `rem2CexM` possesses no dominant permutation: permutations
`Equiv.swap 2 3` and `Equiv.swap 0 1 * Equiv.swap 2 3` both achieve permutation sum `18`. -/
theorem not_hasDominantPerm_rem2CexM : ¬ HasDominantPerm rem2CexM := by
  rw [hasDominantPerm_iff]
  rintro ⟨σ, hσ⟩
  rw [isDominantPerm_iff] at hσ
  simp_rw [permSum_def] at hσ
  revert hσ σ
  decide

/-- Formal counterexample to Remark 2 under literal Definition 3
(`iDOS_explicit_arXiv.tex:324–330`): `rem2CexM` admits literal dominant submatrices on `{0, 2}`
and `{1, 3}` for the column partition `{0, 1}, {2, 3}` whose row blocks are disjoint, yet
`¬ HasDominantPerm rem2CexM`. -/
theorem rem2_literalDef3_counterexample :
    IsLiteralDominantSubmatrix
        (colSubmatrix rem2CexM (thickCol 2 2 0) (card_thickCol 2 2 0))
        ({0, 2} : Finset (Fin 4)) (by decide) ∧
      IsLiteralDominantSubmatrix
        (colSubmatrix rem2CexM (thickCol 2 2 1) (card_thickCol 2 2 1))
        ({1, 3} : Finset (Fin 4)) (by decide) ∧
      Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} ∧
      ¬ HasDominantPerm rem2CexM :=
  ⟨isLiteralDominantSubmatrix_rem2CexM_left,
    isLiteralDominantSubmatrix_rem2CexM_right,
    by decide,
    not_hasDominantPerm_rem2CexM⟩

end Papers.arxiv_2305_06303
