module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_06621.OptimalityAndSparsity

/-!
# Systematic Two-Burst Parity-Check Family and Construction I Row Reduction (`arXiv:2405.06621`)

Formalization of the systematic parity-check matrix family $\mathcal{H}(n, b)$, column Hamming
weight and total nonzero entry count, row-and-column reversal symmetry, and explicit invertible row
reduction of Construction I to systematic form $[P' \mid I_{b+1}] \in \mathcal{H}(n, b)$ from
Section IV of Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, *On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures*,
`extended_v1.tex` (`arXiv:2405.06621v1`, lines 440–455).

## Main declarations

* `Papers.arxiv_2405_06621.InSystematicTwoBurstPCMFamily`:
  the family $\mathcal{H}(n, b)$ of $(b + 1) \times n$ parity-check matrices in systematic form
  $[P \mid I_{b+1}]$ of $[n, n - (b + 1)]$ $(b, 1)$-codes.
* `Papers.arxiv_2405_06621.colWeight`, `Papers.arxiv_2405_06621.matrixNnz`:
  column Hamming weight and total nonzero entry count of a matrix.
* `Papers.arxiv_2405_06621.revMatrix`, `Papers.arxiv_2405_06621.matrixNnz_revMatrix`,
  `Papers.arxiv_2405_06621.revMatrix_left_systematic`,
  `Papers.arxiv_2405_06621.isTwoBurstRecoverable_revMatrix`:
  row-and-column reversal transformation mapping systematic $[P \mid I_{b+1}]$ matrices to
  left-systematic $[I_{b+1} \mid P'']$ matrices while preserving $(b, 1)$ recoverability and
  nonzero entry count.
* `Papers.arxiv_2405_06621.constructionOneRowOp`,
  `Papers.arxiv_2405_06621.constructionOneSystematicMatrix`,
  `Papers.arxiv_2405_06621.constructionOneSystematicMatrix_apply_last`,
  `Papers.arxiv_2405_06621.isUnit_constructionOneRowOp`,
  `Papers.arxiv_2405_06621.constructionOneSystematicMatrix_in_family`:
  explicit invertible row operation on Construction I producing a systematic parity-check matrix
  $H' \in \mathcal{H}(n, b)$.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`, lines 440–455):
  * Family $\mathcal{H}(n, b)$ (line 440): `InSystematicTwoBurstPCMFamily`.
  * Row-and-column reversal (line 448): `revMatrix`, `matrixNnz_revMatrix`,
    `revMatrix_left_systematic`, `isTwoBurstRecoverable_revMatrix`.
  * Row reduction of Construction I to systematic form (lines 444, 454–455):
    `constructionOneRowOp`, `constructionOneSystematicMatrix`,
    `constructionOneSystematicMatrix_in_family`.

## Formalization Notes

* In the proof of Theorem 5 (lines 454–455), the row operation $H(0, :) \mapsto H(0, :) - H(b, :)$
  places $I_{b+1}$ in the first $b + 1$ columns (requiring column/row reversal to enter
  $\mathcal{H}(n, b)$), whereas direct row elimination on the last $b + 1$ columns
  (`constructionOneRowOp`) produces the systematic matrix $H' \in \mathcal{H}(n, b)$ directly.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open PaperLib.InformationTheory
open scoped Matrix

/-! ### 1. Systematic family `H(n, b)`, nonzero entry count, and reversal symmetry -/

section SparsityMatrix

/-- The set `H(n, b)` of `(b + 1) × n` parity-check matrices in systematic form `[P | I_{b+1}]`
of `[n, n - (b + 1)]` `(b, 1)`-codes over a field `F` (`extended_v1.tex`, line 440). -/
def InSystematicTwoBurstPCMFamily {F : Type*} [Field F] (b n : ℕ)
    (H : Matrix (Fin (b + 1)) (Fin n) F) : Prop :=
  Module.finrank F H.checkedBy = n - (b + 1) ∧
    IsTwoBurstRecoverable b 1 H.checkedBy ∧
    ∀ (r : Fin (b + 1)) (c : Fin (b + 1)) {hc : n - (b + 1) + c.1 < n},
      H r ⟨n - (b + 1) + c.1, hc⟩ = if r = c then 1 else 0

/-- Explicit unfolding equation for `InSystematicTwoBurstPCMFamily`. -/
theorem inSystematicTwoBurstPCMFamily_def {F : Type*} [Field F] (b n : ℕ)
    (H : Matrix (Fin (b + 1)) (Fin n) F) :
    InSystematicTwoBurstPCMFamily b n H =
      (Module.finrank F H.checkedBy = n - (b + 1) ∧
        IsTwoBurstRecoverable b 1 H.checkedBy ∧
        ∀ (r : Fin (b + 1)) (c : Fin (b + 1)) {hc : n - (b + 1) + c.1 < n},
          H r ⟨n - (b + 1) + c.1, hc⟩ = if r = c then 1 else 0) := rfl

/-- Hamming weight (number of nonzero entries) of column `j` of a matrix `H`. -/
def colWeight {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (H : Matrix (Fin m) (Fin n) α) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun r : Fin m ↦ H r j ≠ 0).card

/-- Explicit unfolding equation for `colWeight`. -/
theorem colWeight_def {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (H : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colWeight H j = (Finset.univ.filter fun r : Fin m ↦ H r j ≠ 0).card := rfl

/-- Total number of nonzero entries of a matrix `H`. -/
def matrixNnz {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (H : Matrix (Fin m) (Fin n) α) : ℕ :=
  ∑ j : Fin n, colWeight H j

/-- Explicit unfolding equation for `matrixNnz`. -/
theorem matrixNnz_def {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (H : Matrix (Fin m) (Fin n) α) :
    matrixNnz H = ∑ j : Fin n, colWeight H j := rfl

/-- Row-and-column reversal `H''(i, j) = H(b - i, n - 1 - j)` (`extended_v1.tex`, line 448). -/
def revMatrix {b n : ℕ} {α : Type*} (H : Matrix (Fin (b + 1)) (Fin n) α) :
    Matrix (Fin (b + 1)) (Fin n) α :=
  Matrix.of fun r c ↦ H ⟨b - r.1, by omega⟩ ⟨n - 1 - c.1, by omega⟩

/-- Explicit unfolding equation for `revMatrix`. -/
theorem revMatrix_def {b n : ℕ} {α : Type*} (H : Matrix (Fin (b + 1)) (Fin n) α) :
    revMatrix H = Matrix.of fun r c ↦ H ⟨b - r.1, by omega⟩ ⟨n - 1 - c.1, by omega⟩ := rfl

@[simp, grind =]
theorem revMatrix_apply {b n : ℕ} {α : Type*} (H : Matrix (Fin (b + 1)) (Fin n) α)
    (r : Fin (b + 1)) (c : Fin n) :
    revMatrix H r c = H ⟨b - r.1, by omega⟩ ⟨n - 1 - c.1, by omega⟩ := rfl

/-- Row-and-column reversal is involutive. -/
theorem revMatrix_revMatrix {b n : ℕ} {α : Type*}
    (H : Matrix (Fin (b + 1)) (Fin n) α) :
    revMatrix (revMatrix H) = H := by
  ext r c
  have hr : b - (b - r.1) = r.1 := by have := r.2; omega
  have hc : n - 1 - (n - 1 - c.1) = c.1 := by have := c.2; omega
  simp [hr, hc]

/-- Column weight of `revMatrix H` at column `j` equals `colWeight H ⟨n - 1 - j.1, _⟩`. -/
theorem colWeight_revMatrix {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (H : Matrix (Fin (b + 1)) (Fin n) α) (j : Fin n) :
    colWeight (revMatrix H) j = colWeight H ⟨n - 1 - j.1, by omega⟩ := by
  simp only [colWeight_def]
  refine Finset.card_bij (fun (r : Fin (b + 1)) _ ↦ (⟨b - r.1, by omega⟩ : Fin (b + 1)))
    ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa [revMatrix_apply] using hr
  · intro r₁ _ r₂ _ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    have := r₁.2; have := r₂.2
    exact Fin.ext (by omega)
  · intro r' hr'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
    refine ⟨⟨b - r'.1, by omega⟩, ?_, ?_⟩
    · have hsub : b - (b - r'.1) = r'.1 := by have := r'.2; omega
      simpa [revMatrix_apply, hsub] using hr'
    · apply Fin.ext; dsimp only; have := r'.2; omega

/-- Row-and-column reversal preserves total nonzero entry count (`matrixNnz`). -/
theorem matrixNnz_revMatrix {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (H : Matrix (Fin (b + 1)) (Fin n) α) :
    matrixNnz (revMatrix H) = matrixNnz H := by
  simp only [matrixNnz_def, colWeight_revMatrix]
  refine Finset.sum_bij (fun (j : Fin n) _ ↦ (⟨n - 1 - j.1, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro j₁ _ j₂ _ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    have := j₁.2; have := j₂.2
    exact Fin.ext (by omega)
  · intro j' _
    refine ⟨⟨n - 1 - j'.1, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext; dsimp only; have := j'.2; omega

/-- If the last `b + 1` columns of `H` form `I_{b+1}`, then the first `b + 1` columns of
`revMatrix H` form `I_{b+1}`. -/
theorem revMatrix_left_systematic {F : Type*} [Field F] {b n : ℕ} (hbn : b + 1 ≤ n)
    {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hI : ∀ (r : Fin (b + 1)) (c : Fin (b + 1)) {hc : n - (b + 1) + c.1 < n},
      H r ⟨n - (b + 1) + c.1, hc⟩ = if r = c then 1 else 0)
    (r c : Fin (b + 1)) :
    revMatrix H r (Fin.castLE hbn c) = if r = c then 1 else 0 := by
  rw [revMatrix_apply]
  have hc_eq : (⟨n - 1 - (Fin.castLE hbn c).1, by omega⟩ : Fin n) =
      ⟨n - (b + 1) + (b - c.1), by have := c.2; omega⟩ := by
    apply Fin.ext; simp only [Fin.val_castLE]; have := c.2; omega
  rw [hc_eq, hI ⟨b - r.1, by omega⟩ ⟨b - c.1, by omega⟩]
  have hrc : ((⟨b - r.1, by omega⟩ : Fin (b + 1)) = ⟨b - c.1, by omega⟩) ↔ r = c := by
    simp only [Fin.ext_iff]
    have := r.2; have := c.2
    omega
  by_cases h : r = c
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hrc.mpr h) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hrc.mp hp) h,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Reversing columns preserves `(b, 1)` two-burst recoverability. -/
theorem isTwoBurstRecoverable_revMatrix {F : Type*} [Field F] {b n : ℕ}
    {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hrec : IsTwoBurstRecoverable b 1 H.checkedBy) :
    IsTwoBurstRecoverable b 1 (revMatrix H).checkedBy := by
  rintro E ⟨i₁, i₂, hsub⟩
  rw [isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  let revIdx : Fin n → Fin n := fun j ↦ ⟨n - 1 - j.1, by omega⟩
  have hrev_inj : Function.Injective revIdx := fun j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [revIdx] at hv
    have := j₁.2; have := j₂.2
    exact Fin.ext (by omega)
  let E' : Set (Fin n) := revIdx '' E
  have hburst_rev : ∀ i L : ℕ, ∃ i' : ℕ, revIdx '' burstSet n i L ⊆ burstSet n i' L := by
    intro i L
    by_cases hempty : (burstSet n i L).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hempty
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) x₀.2
      refine ⟨n - min n (i + L), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simp only [mem_burstSet_iff, revIdx] at hx ⊢
      have hx_lt : x.1 < min n (i + L) := lt_min x.2 hx.2
      exact ⟨by omega, by omega⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.image_empty]
      exact ⟨0, Set.empty_subset _⟩
  obtain ⟨j₁, hj₁⟩ := hburst_rev i₁ b
  obtain ⟨j₂, hj₂⟩ := hburst_rev i₂ 1
  have hpat' : IsTwoBurstPattern n b 1 E' :=
    ⟨j₁, j₂, (Set.image_mono hsub).trans ((Set.image_union _ _ _).subset.trans
      (Set.union_subset_union hj₁ hj₂))⟩
  have hli' : LinearIndepOn F H.col E' := hrec.linearIndepOn_col hpat'
  rw [linearIndepOn_iff'] at hli' ⊢
  intro t g hts hsum i hi
  have himg_sub : ((t.image revIdx : Finset (Fin n)) : Set (Fin n)) ⊆ E' := by
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hts hx, rfl⟩
  let g' : Fin n → F := fun y ↦ g ⟨n - 1 - y.1, by omega⟩
  have hrev_inv : ∀ x : Fin n, (⟨n - 1 - (revIdx x).1, by omega⟩ : Fin n) = x := fun x ↦
    Fin.ext (by dsimp only [revIdx]; have := x.2; omega)
  have hsum' : ∑ y ∈ t.image revIdx, g' y • H.col y = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hrev_inj h)]
    ext r
    have hr := congrFun hsum ⟨b - r.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, revMatrix_apply,
      Pi.zero_apply] at hr
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply, g',
      revIdx]
    convert hr using 2 with x
    have hsub : b - (b - r.1) = r.1 := by have := r.2; omega
    have hr_eq : (⟨b - (b - r.1), by omega⟩ : Fin (b + 1)) = r := Fin.ext hsub
    rw [hr_eq, hrev_inv x]
  have hgi' : g' (revIdx i) = 0 := hli' (t.image revIdx) g' himg_sub hsum' (revIdx i)
    (Finset.mem_image_of_mem _ hi)
  dsimp only [g'] at hgi'
  rwa [hrev_inv i] at hgi'

/-! ### 2. Row reduction of Construction I to systematic form -/

/-- Invertible `(b + 1) × (b + 1)` row-operation matrix eliminating the last `b + 1` columns of
`constructionOneParityCheck b 1 n α` to `I_{b+1}`. -/
def constructionOneRowOp {F : Type*} [Field F] (b n : ℕ) (α : F) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) F :=
  let H := constructionOneParityCheck b 1 n α
  let c₀ := n - (b + 1)
  let r₀ : Fin (b + 1) :=
    if hb : 0 < b then ⟨c₀ % b, lt_of_lt_of_le (Nat.mod_lt c₀ hb) (Nat.le_succ b)⟩ else 0
  let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  let β₀ : F := if hc : c₀ < n then H rBot ⟨c₀, hc⟩ else 0
  let β₁ : F := if hc : c₀ + b < n then H rBot ⟨c₀ + b, hc⟩ else 0
  let dInv : F := (β₁ - β₀)⁻¹
  let rMod : Fin b → Fin (b + 1) := fun k ↦ ⟨(c₀ + k.1) % b, by
    have hk := k.2; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_succ b)⟩
  let γ : Fin b → F := fun k ↦ if hc : c₀ + k.1 < n then H rBot ⟨c₀ + k.1, hc⟩ else 0
  Matrix.of fun r s ↦
    if r.1 = 0 then
      (if s = r₀ then β₁ * dInv else 0) +
        (if s = rBot then -dInv else 0) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
          if s = rMod k then dInv * γ k else 0
    else if hr : r.1 < b then
      if s = rMod ⟨r.1, hr⟩ then 1 else 0
    else
      (if s = r₀ then -β₀ * dInv else 0) +
        (if s = rBot then dInv else 0) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
          if s = rMod k then dInv * γ k else 0

/-- Explicit unfolding equation for `constructionOneRowOp`. -/
theorem constructionOneRowOp_def {F : Type*} [Field F] (b n : ℕ) (α : F) :
    constructionOneRowOp b n α =
      let H := constructionOneParityCheck b 1 n α
      let c₀ := n - (b + 1)
      let r₀ : Fin (b + 1) :=
        if hb : 0 < b then ⟨c₀ % b, lt_of_lt_of_le (Nat.mod_lt c₀ hb) (Nat.le_succ b)⟩ else 0
      let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
      let β₀ : F := if hc : c₀ < n then H rBot ⟨c₀, hc⟩ else 0
      let β₁ : F := if hc : c₀ + b < n then H rBot ⟨c₀ + b, hc⟩ else 0
      let dInv : F := (β₁ - β₀)⁻¹
      let rMod : Fin b → Fin (b + 1) := fun k ↦ ⟨(c₀ + k.1) % b, by
        have hk := k.2; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_succ b)⟩
      let γ : Fin b → F := fun k ↦ if hc : c₀ + k.1 < n then H rBot ⟨c₀ + k.1, hc⟩ else 0
      Matrix.of fun r s ↦
        if r.1 = 0 then
          (if s = r₀ then β₁ * dInv else 0) +
            (if s = rBot then -dInv else 0) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
              if s = rMod k then dInv * γ k else 0
        else if hr : r.1 < b then
          if s = rMod ⟨r.1, hr⟩ then 1 else 0
        else
          (if s = r₀ then -β₀ * dInv else 0) +
            (if s = rBot then dInv else 0) -
            ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
              if s = rMod k then dInv * γ k else 0 := rfl

/-- Systematic parity-check matrix
`H' = constructionOneRowOp b n α * constructionOneParityCheck b 1 n α`
obtained by row reduction of Construction I (`extended_v1.tex`, lines 444, 454–455). -/
def constructionOneSystematicMatrix {F : Type*} [Field F] (b n : ℕ) (α : F) :
    Matrix (Fin (b + 1)) (Fin n) F :=
  constructionOneRowOp b n α * constructionOneParityCheck b 1 n α

/-- Explicit unfolding equation for `constructionOneSystematicMatrix`. -/
theorem constructionOneSystematicMatrix_def {F : Type*} [Field F] (b n : ℕ) (α : F) :
    constructionOneSystematicMatrix b n α =
      constructionOneRowOp b n α * constructionOneParityCheck b 1 n α := rfl

section ConstructionOneSystematicProps

lemma constructionOne_bottom_diff_ne_zero {F : Type*} [Field F] {b n : ℕ} {α : F}
    (hb : 1 ≤ b) (hbn : b + 1 ≤ n)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b - 1))) :
    let H := constructionOneParityCheck b 1 n α
    let c₀ := n - (b + 1)
    let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
    H rBot ⟨c₀ + b, by omega⟩ - H rBot ⟨c₀, by omega⟩ ≠ 0 := by
  dsimp only
  set H := constructionOneParityCheck b 1 n α
  set c₀ := n - (b + 1)
  set rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  have h1_ge : b ≤ c₀ + b := by omega
  have hβ₁ : H rBot ⟨c₀ + b, by omega⟩ = α ^ ((c₀ + b) / b - 1) := by
    dsimp only [H]
    rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl h1_ge]
    simp [rBot, Nat.mod_one]
  by_cases hc₀ : c₀ < b
  · have hβ₀ : H rBot ⟨c₀, by omega⟩ = 0 := by
      dsimp only [H]
      rw [constructionOneParityCheck_apply_ge_lt b 1 n α le_rfl hc₀]
    have hdiv1 : (c₀ + b) / b = 1 := by
      rw [Nat.add_div_right c₀ (by omega : 0 < b), Nat.div_eq_of_lt hc₀]
    rw [hβ₁, hβ₀, hdiv1, Nat.sub_self, pow_zero, sub_zero]
    exact one_ne_zero
  · have hc₀_ge : b ≤ c₀ := by omega
    have hβ₀ : H rBot ⟨c₀, by omega⟩ = α ^ (c₀ / b - 1) := by
      dsimp only [H]
      rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl hc₀_ge]
      simp [rBot, Nat.mod_one]
    have hdiv_succ : (c₀ + b) / b = c₀ / b + 1 := Nat.add_div_right c₀ (by omega : 0 < b)
    have hdiv_lt : (c₀ + b) / b < ceilDiv n b := lt_ceilDiv_of_lt (by omega) (by omega)
    have hpos0 : 1 ≤ c₀ / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hc₀_ge)
    have hi0 : c₀ / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by simp only [Set.mem_Iio]; omega
    have hi1 : (c₀ + b) / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by simp only [Set.mem_Iio]; omega
    have hne_pow : α ^ (c₀ / b - 1) ≠ α ^ ((c₀ + b) / b - 1) := fun heq ↦ by
      have hidx := hαinj hi0 hi1 heq
      omega
    rw [hβ₁, hβ₀]
    exact sub_ne_zero.mpr (Ne.symm hne_pow)

lemma constructionOneSystematicMatrix_apply_eq {F : Type*} [Field F] {b n : ℕ}
    (hb : 1 ≤ b) (hbn : b + 1 ≤ n) (α : F) (r : Fin (b + 1)) (c : Fin n) :
    let H := constructionOneParityCheck b 1 n α
    let c₀ := n - (b + 1)
    let r₀ : Fin (b + 1) := ⟨c₀ % b, lt_of_lt_of_le (Nat.mod_lt c₀ (by omega)) (Nat.le_succ b)⟩
    let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
    let β₀ : F := H rBot ⟨c₀, by omega⟩
    let β₁ : F := H rBot ⟨c₀ + b, by omega⟩
    let dInv : F := (β₁ - β₀)⁻¹
    let rMod : Fin b → Fin (b + 1) := fun k ↦
      ⟨(c₀ + k.1) % b, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_succ b)⟩
    let γ : Fin b → F := fun k ↦ H rBot ⟨c₀ + k.1, by have := k.2; omega⟩
    constructionOneSystematicMatrix b n α r c =
      if r.1 = 0 then
        (β₁ * dInv) * H r₀ c + (-dInv) * H rBot c +
          ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1), (dInv * γ k) * H (rMod k) c
      else if hr : r.1 < b then
        H (rMod ⟨r.1, hr⟩) c
      else
        (-β₀ * dInv) * H r₀ c + dInv * H rBot c -
          ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1), (dInv * γ k) * H (rMod k) c := by
  dsimp only
  rw [constructionOneSystematicMatrix_def, Matrix.mul_apply, constructionOneRowOp_def]
  dsimp only
  have hb_pos : 0 < b := by omega
  have hc₀_lt : n - (b + 1) < n := by omega
  have hc₁_lt : n - (b + 1) + b < n := by omega
  have hck_lt : ∀ k : Fin b, n - (b + 1) + k.1 < n := fun k ↦ by have := k.2; omega
  simp only [Matrix.of_apply, dite_eq_left hb_pos, dite_eq_left hc₀_lt, dite_eq_left hc₁_lt]
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceIte, add_mul, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
      Finset.sum_ite_eq' Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq' Finset.univ]
    simp [dite_eq_left (hck_lt k)]
  · by_cases hrb : r.1 < b
    · simp only [hr0, ↓reduceIte, dite_eq_left hrb, ite_mul, zero_mul, one_mul,
        Finset.sum_ite_eq' Finset.univ, Finset.mem_univ]
    · simp only [hr0, ↓reduceIte, dite_eq_right hrb, sub_mul, add_mul, Finset.sum_mul, ite_mul,
        zero_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
        Finset.sum_ite_eq' Finset.univ]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ]
      simp [dite_eq_left (hck_lt k)]

/-- The last `b + 1` columns of `constructionOneSystematicMatrix b n α` equal `I_{b+1}`. -/
theorem constructionOneSystematicMatrix_apply_last {F : Type*} [Field F] {b n : ℕ}
    (hb : 1 ≤ b) (hbn : b + 1 ≤ n) {α : F}
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b - 1)))
    (r c : Fin (b + 1)) {hc : n - (b + 1) + c.1 < n} :
    constructionOneSystematicMatrix b n α r ⟨n - (b + 1) + c.1, hc⟩ =
      if r = c then 1 else 0 := by
  have hb_pos : 0 < b := by omega
  have hd_ne := constructionOne_bottom_diff_ne_zero hb hbn hαinj
  dsimp only at hd_ne
  rw [constructionOneSystematicMatrix_apply_eq hb hbn]
  dsimp only
  set H := constructionOneParityCheck b 1 n α
  set c₀ := n - (b + 1)
  set r₀ : Fin (b + 1) := ⟨c₀ % b, lt_of_lt_of_le (Nat.mod_lt c₀ hb_pos) (Nat.le_succ b)⟩
  set rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  set β₀ : F := H rBot ⟨c₀, by omega⟩
  set β₁ : F := H rBot ⟨c₀ + b, by omega⟩
  set dInv : F := (β₁ - β₀)⁻¹
  set rMod : Fin b → Fin (b + 1) := fun k ↦
    ⟨(c₀ + k.1) % b, lt_of_lt_of_le (Nat.mod_lt _ hb_pos) (Nat.le_succ b)⟩
  set γ : Fin b → F := fun k ↦ H rBot ⟨c₀ + k.1, by have := k.2; omega⟩
  set col : Fin n := ⟨c₀ + c.1, hc⟩
  have hmod_eq : ∀ k : Fin b, ((c₀ + k.1) % b = (c₀ + c.1) % b) ↔ k.1 = c.1 % b := by
    intro k
    have hk := k.2
    have h1 : (c₀ + k.1) % b = (c₀ % b + k.1 % b) % b := Nat.add_mod _ _ _
    have h2 : (c₀ + c.1) % b = (c₀ % b + c.1 % b) % b := Nat.add_mod _ _ _
    rw [h1, h2, Nat.mod_eq_of_lt hk]
    constructor
    · intro heq
      have hz : ((c₀ % b + k.1 : ℕ) : ZMod b) = ((c₀ % b + c.1 % b : ℕ) : ZMod b) :=
        (ZMod.natCast_eq_natCast_iff' _ _ b).mpr heq
      push_cast at hz
      have hzc : (k.1 : ZMod b) = (c.1 % b : ZMod b) := add_left_cancel hz
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ b).mp hzc
      rwa [Nat.mod_eq_of_lt hk, Nat.mod_mod] at hm
    · intro heq; rw [heq]
  have hHr₀ : H r₀ col = if c.1 = 0 ∨ c.1 = b then 1 else 0 := by
    dsimp only [H]
    rw [constructionOneParityCheck_apply_lt b 1 n α (Nat.mod_lt c₀ hb_pos) col]
    dsimp only [r₀, col]
    have h0 := hmod_eq ⟨0, hb_pos⟩
    dsimp only at h0
    rw [Nat.add_zero] at h0
    simp only [h0]
    have hc_le : c.1 ≤ b := Nat.lt_succ_iff.mp c.2
    by_cases hcb : c.1 = 0 ∨ c.1 = b
    · rcases hcb with h0' | hb'
      · simp [h0']
      · simp [hb', Nat.mod_self]
    · have hlt : 0 < c.1 ∧ c.1 < b := by omega
      have h0c : (0 : ℕ) ≠ c.1 := by omega
      have hc0 : c ≠ 0 := fun h ↦ by subst h; exact Nat.lt_irrefl 0 hlt.1
      simp [Nat.mod_eq_of_lt hlt.2, h0c, hc0, show c.1 ≠ b by omega]
  have hHrMod : ∀ k : Fin b, H (rMod k) col = if k.1 = c.1 % b then 1 else 0 := by
    intro k
    have hrk : (rMod k).1 < b := Nat.mod_lt _ hb_pos
    dsimp only [H]
    rw [constructionOneParityCheck_apply_lt b 1 n α hrk col]
    dsimp only [rMod, col]
    simp only [hmod_eq k]
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceIte]
    by_cases hc0 : c.1 = 0
    · have hrc : r = c := Fin.ext (hr0.trans hc0.symm)
      have hcol_eq : col = ⟨c₀, by omega⟩ := Fin.ext (by dsimp only [col]; omega)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc h, hHr₀]
      simp only [hc0, true_or, ↓reduceIte, mul_one]
      have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
          (dInv * γ k) * H (rMod k) col = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [hHrMod k]
        simp [hc0, show k.1 ≠ 0 by omega]
      rw [hsum0, add_zero, hcol_eq]
      have hgoal : β₁ * dInv + -dInv * β₀ = 1 := by
        dsimp only [dInv]; field_simp [hd_ne]; ring
      exact hgoal
    · by_cases hcb : c.1 = b
      · have hrc : r ≠ c := fun h ↦ by have hv := congrArg Fin.val h; omega
        have hcol_eq : col = ⟨c₀ + b, by omega⟩ := Fin.ext (by dsimp only [col]; omega)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc, hHr₀]
        simp only [hcb, or_true, ↓reduceIte, mul_one]
        have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
            (dInv * γ k) * H (rMod k) col = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [hHrMod k]
          simp [hcb, Nat.mod_self, show k.1 ≠ 0 by omega]
        rw [hsum0, add_zero, hcol_eq]
        have hgoal : β₁ * dInv + -dInv * β₁ = 0 := by ring
        exact hgoal
      · have hrc : r ≠ c := fun h ↦ by have hv := congrArg Fin.val h; omega
        have hc_lt_b : c.1 < b := by have := c.2; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc, hHr₀]
        simp only [hc0, hcb, or_self, ↓reduceIte, mul_zero, zero_add]
        let kc : Fin b := ⟨c.1, hc_lt_b⟩
        rw [Finset.sum_eq_single kc]
        · rw [hHrMod kc]
          simp only [kc, Nat.mod_eq_of_lt hc_lt_b, ↓reduceIte, mul_one]
          change -dInv * H rBot col + dInv * H rBot col = 0
          ring
        · intro k _ hkne
          rw [hHrMod k]
          have hne_val : k.1 ≠ c.1 % b := by
            rw [Nat.mod_eq_of_lt hc_lt_b]
            exact fun h ↦ hkne (Fin.ext h)
          simp [hne_val]
        · intro hnot
          exfalso
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, kc] at hnot
          omega
  · by_cases hrb : r.1 < b
    · simp only [hr0, ↓reduceIte, dite_eq_left hrb]
      rw [hHrMod ⟨r.1, hrb⟩]
      have hiff : r.1 = c.1 % b ↔ r = c := by
        constructor
        · intro h
          by_cases hcb : c.1 = b
          · rw [hcb, Nat.mod_self] at h; exact absurd h hr0
          · have hc_lt : c.1 < b := by have := c.2; omega
            rw [Nat.mod_eq_of_lt hc_lt] at h
            exact Fin.ext h
        · intro h; rw [h, Nat.mod_eq_of_lt (by have := c.2; omega)]
      by_cases h : r = c
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr h) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mp hp) h,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    · simp only [hr0, ↓reduceIte, dite_eq_right hrb]
      have hrb_eq : r.1 = b := by have := r.2; omega
      by_cases hc0 : c.1 = 0
      · have hrc : r ≠ c := fun h ↦ by have hv := congrArg Fin.val h; omega
        have hcol_eq : col = ⟨c₀, by omega⟩ := Fin.ext (by dsimp only [col]; omega)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc, hHr₀]
        simp only [hc0, true_or, ↓reduceIte, mul_one]
        have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
            (dInv * γ k) * H (rMod k) col = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [hHrMod k]
          simp [hc0, show k.1 ≠ 0 by omega]
        rw [hsum0, sub_zero, hcol_eq]
        have hgoal : -β₀ * dInv + dInv * β₀ = 0 := by ring
        exact hgoal
      · by_cases hcb : c.1 = b
        · have hrc : r = c := Fin.ext (hrb_eq.trans hcb.symm)
          have hcol_eq : col = ⟨c₀ + b, by omega⟩ := Fin.ext (by dsimp only [col]; omega)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc h, hHr₀]
          simp only [hcb, or_true, ↓reduceIte, mul_one]
          have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
              (dInv * γ k) * H (rMod k) col = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [hHrMod k]
            simp [hcb, Nat.mod_self, show k.1 ≠ 0 by omega]
          rw [hsum0, sub_zero, hcol_eq]
          have hgoal : -β₀ * dInv + dInv * β₁ = 1 := by
            dsimp only [dInv]; field_simp [hd_ne]; ring
          exact hgoal
        · have hrc : r ≠ c := fun h ↦ by have hv := congrArg Fin.val h; omega
          have hc_lt_b : c.1 < b := by have := c.2; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc, hHr₀]
          simp only [hc0, hcb, or_self, ↓reduceIte, mul_zero, zero_add]
          let kc : Fin b := ⟨c.1, hc_lt_b⟩
          rw [Finset.sum_eq_single kc]
          · rw [hHrMod kc]
            simp only [kc, Nat.mod_eq_of_lt hc_lt_b, ↓reduceIte, mul_one]
            change dInv * H rBot col - dInv * H rBot col = 0
            ring
          · intro k _ hkne
            rw [hHrMod k]
            have hne_val : k.1 ≠ c.1 % b := by
              rw [Nat.mod_eq_of_lt hc_lt_b]
              exact fun h ↦ hkne (Fin.ext h)
            simp [hne_val]
          · intro hnot
            exfalso
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, kc] at hnot
            omega

/-- `constructionOneRowOp b n α` is invertible (`IsUnit`) whenever `1 ≤ b`, `b + 1 ≤ n`,
and `j ↦ α ^ j` is injective on `Set.Iio (ceilDiv n b - 1)`. -/
theorem isUnit_constructionOneRowOp {F : Type*} [Field F] {b n : ℕ}
    (hb : 1 ≤ b) (hbn : b + 1 ≤ n) {α : F}
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b - 1))) :
    IsUnit (constructionOneRowOp b n α) := by
  let lastCol : Fin (b + 1) → Fin n := fun c ↦ ⟨n - (b + 1) + c.1, by have := c.2; omega⟩
  have hmul : constructionOneRowOp b n α *
      (constructionOneParityCheck b 1 n α).submatrix id lastCol = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsys := constructionOneSystematicMatrix_apply_last hb hbn hαinj r c
      (hc := by have := c.2; omega)
    rw [constructionOneSystematicMatrix_def, Matrix.mul_apply] at hsys
    simpa [Matrix.submatrix_apply, lastCol] using hsys
  exact ⟨⟨_, _, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- `constructionOneSystematicMatrix b n α` belongs to `InSystematicTwoBurstPCMFamily b n` and
is row-equivalent to Construction I (`extended_v1.tex`, line 444). -/
theorem constructionOneSystematicMatrix_in_family {F : Type*} [Field F] {b n : ℕ}
    (hb : 1 ≤ b) (hbn : b + 1 ≤ n) {α : F} (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b - 1))) :
    ∃ P : Matrix (Fin (b + 1)) (Fin (b + 1)) F,
      IsUnit P ∧
      P * constructionOneParityCheck b 1 n α = constructionOneSystematicMatrix b n α ∧
      InSystematicTwoBurstPCMFamily b n (constructionOneSystematicMatrix b n α) := by
  have hunit := isUnit_constructionOneRowOp hb hbn hαinj
  have hcode : (constructionOneSystematicMatrix b n α).checkedBy = constructionOneCode b 1 n α := by
    rw [constructionOneSystematicMatrix_def, constructionOneCode_def]
    exact Matrix.checkedBy_mul_of_isUnit hunit _
  refine ⟨constructionOneRowOp b n α, hunit, rfl, ?_, ?_, ?_⟩
  · rw [hcode]
    exact finrank_constructionOneCode le_rfl hb (one_dvd b) hbn hα0 hαinj
  · rw [hcode]
    exact isTwoBurstRecoverable_constructionOneCode le_rfl hb (one_dvd b) hα0 hαinj
  · intro r c hc
    exact constructionOneSystematicMatrix_apply_last hb hbn hαinj r c

end ConstructionOneSystematicProps

end SparsityMatrix

end Papers.arxiv_2405_06621
