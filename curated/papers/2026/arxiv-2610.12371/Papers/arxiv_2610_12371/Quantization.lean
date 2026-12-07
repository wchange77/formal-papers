module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Bounds, Linear Quantization, and Logarithmic-Scaling Quantization

Formalizes pointwise bound admissibility (`IsInBounds`), linear-scaling quantization, and
multiscale logarithmic-scaling quantization with precision capping and lossless fallback from
Sections 2.3 and A.1–A.2 of Gorski, Liang, Guo, and Wang (`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.IsInBounds`: pointwise bound condition
  `L x < f' x < U x ∨ f' x = f x`.
- `Papers.arxiv_2610_12371.abs_sub_le_of_isInBounds`: global error bound `|f' x - f x| ≤ ξ`
  from `f x - ξ ≤ L x` and `U x ≤ f x + ξ`.
- `Papers.arxiv_2610_12371.linearQuantIndex`,
  `Papers.arxiv_2610_12371.linearQuantReconstruct`,
  `Papers.arxiv_2610_12371.abs_linearQuantReconstruct_sub_le`: standard linear-scaling
  quantization with error bound `ξ`.
- `Papers.arxiv_2610_12371.logQuantWidth`, `Papers.arxiv_2610_12371.logQuantReconstruct`,
  `Papers.arxiv_2610_12371.logQuantEncode`, `Papers.arxiv_2610_12371.logQuantDecode`,
  `Papers.arxiv_2610_12371.logQuantDecode_logQuantEncode`: single-integer logarithmic-scaling
  encoding `a_x = n_x * 2^(P - p_x)` and exact reconstruction identity.
- `Papers.arxiv_2610_12371.logQuantize`, `Papers.arxiv_2610_12371.logQuantizeWithPrec`,
  `Papers.arxiv_2610_12371.accuracyIndexLe`, `Papers.arxiv_2610_12371.logQuantizeLoopBy`,
  `Papers.arxiv_2610_12371.isInBounds_logQuantize`,
  `Papers.arxiv_2610_12371.abs_logQuantize_sub_le`: multiscale logarithmic-scaling quantization
  procedures (minimal-magnitude tie-breaking for initial quantization and minimal-error selection
  for re-quantization), termination in at most `P + 1` steps, and pointwise in-bounds guarantee.
- `Papers.arxiv_2610_12371.tightenLowerBound`,
  `Papers.arxiv_2610_12371.tightenUpperBound`,
  `Papers.arxiv_2610_12371.isInBounds_of_isInBounds_tightenBounds`: precision-refinement
  bound tightening used during iterative star correction.
-/

@[expose] public section

namespace Papers.arxiv_2610_12371

section InBounds

variable {V : Type*}

/-- A point `x` is *in-bounds* for reconstructed field `f'` relative to ground truth `f` and
prescribed bounds `(L, U)` if `L x < f' x < U x` or `f' x = f x` is stored losslessly. -/
def IsInBounds (L U f f' : V → ℝ) (x : V) : Prop :=
  (L x < f' x ∧ f' x < U x) ∨ f' x = f x

/-- Definitional equation for `IsInBounds`. -/
theorem isInBounds_def (L U f f' : V → ℝ) (x : V) :
    IsInBounds L U f f' x ↔ (L x < f' x ∧ f' x < U x) ∨ f' x = f x :=
  Iff.rfl

/-- Characterization of `IsInBounds`. -/
@[simp, grind =]
theorem isInBounds_iff {L U f f' : V → ℝ} {x : V} :
    IsInBounds L U f f' x ↔ (L x < f' x ∧ f' x < U x) ∨ f' x = f x :=
  Iff.rfl

/-- The exact ground-truth value `f x` is always in-bounds. -/
theorem isInBounds_self (L U f : V → ℝ) (x : V) : IsInBounds L U f f x :=
  Or.inr rfl

/-- If `L x ≥ f x - ξ` and `U x ≤ f x + ξ` with `0 ≤ ξ`, any in-bounds point satisfies
`|f' x - f x| ≤ ξ`. -/
theorem abs_sub_le_of_isInBounds {L U f f' : V → ℝ} {ξ : ℝ} {x : V}
    (hξ : 0 ≤ ξ) (hL : f x - ξ ≤ L x) (hU : U x ≤ f x + ξ)
    (hin : IsInBounds L U f f' x) : |f' x - f x| ≤ ξ := by
  rcases hin with ⟨h1, h2⟩ | heq
  · exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · simpa [heq] using hξ

/-- Monotonicity of `IsInBounds` under widening the lower and upper bounds. -/
theorem IsInBounds.mono {L L' U U' f f' : V → ℝ} {x : V}
    (hL : L x ≤ L' x) (hU : U' x ≤ U x) (hin : IsInBounds L' U' f f' x) :
    IsInBounds L U f f' x := by
  rcases hin with ⟨h1, h2⟩ | heq
  · exact Or.inl ⟨lt_of_le_of_lt hL h1, lt_of_lt_of_le h2 hU⟩
  · exact Or.inr heq

/-- Tightening bounds does not prevent exact ground-truth values from remaining in-bounds. -/
theorem isInBounds_tight_eq {L U f f' : V → ℝ} {x : V}
    (hL : L x = f x) (hU : U x = f x) (hin : IsInBounds L U f f' x) : f' x = f x := by
  rcases hin with ⟨h1, h2⟩ | heq
  · linarith
  · exact heq

end InBounds

section LinearQuantization

/-- Linear-scaling quantization index `n_x = ⌊(f - g + ξ) / (2ξ)⌋` mapping predictor `g`
into the quantization interval of width `2ξ` around `f`. -/
noncomputable def linearQuantIndex (f g ξ : ℝ) : ℤ :=
  ⌊(f - g + ξ) / (2 * ξ)⌋

/-- Definitional equation for `linearQuantIndex`. -/
theorem linearQuantIndex_def (f g ξ : ℝ) :
    linearQuantIndex f g ξ = ⌊(f - g + ξ) / (2 * ξ)⌋ :=
  rfl

/-- Linear-scaling quantization reconstruction `g + n * (2ξ)`. -/
def linearQuantReconstruct (g ξ : ℝ) (n : ℤ) : ℝ :=
  g + (n : ℝ) * (2 * ξ)

/-- Definitional equation for `linearQuantReconstruct`. -/
theorem linearQuantReconstruct_def (g ξ : ℝ) (n : ℤ) :
    linearQuantReconstruct g ξ n = g + (n : ℝ) * (2 * ξ) :=
  rfl

/-- For `0 < ξ`, linear-scaling quantization reconstructs `f` within global error bound `ξ`. -/
theorem abs_linearQuantReconstruct_sub_le {f g ξ : ℝ} (hξ : 0 < ξ) :
    |linearQuantReconstruct g ξ (linearQuantIndex f g ξ) - f| ≤ ξ := by
  rw [linearQuantReconstruct_def, linearQuantIndex_def]
  set q : ℝ := (f - g + ξ) / (2 * ξ)
  have h2ξ : 0 < 2 * ξ := by positivity
  have hlo : (⌊q⌋ : ℝ) ≤ q := Int.floor_le q
  have hhi : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
  have hmul_lo : (⌊q⌋ : ℝ) * (2 * ξ) ≤ f - g + ξ := by
    have := mul_le_mul_of_nonneg_right hlo h2ξ.le
    simpa [q, div_mul_cancel₀ _ h2ξ.ne'] using this
  have hmul_hi : f - g + ξ < ((⌊q⌋ : ℝ) + 1) * (2 * ξ) := by
    have := mul_lt_mul_of_pos_right hhi h2ξ
    simpa [q, div_mul_cancel₀ _ h2ξ.ne'] using this
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end LinearQuantization

section LogarithmicQuantization

/-- Quantization interval width `2ξ / 2^p` at precision level `p`. -/
noncomputable def logQuantWidth (ξ : ℝ) (p : ℕ) : ℝ :=
  2 * ξ / (2 : ℝ) ^ p

/-- Definitional equation for `logQuantWidth`. -/
theorem logQuantWidth_def (ξ : ℝ) (p : ℕ) :
    logQuantWidth ξ p = 2 * ξ / (2 : ℝ) ^ p :=
  rfl

/-- At precision `0`, `logQuantWidth ξ 0 = 2 * ξ`. -/
@[simp]
theorem logQuantWidth_zero (ξ : ℝ) : logQuantWidth ξ 0 = 2 * ξ := by
  simp [logQuantWidth]

/-- Candidate reconstructed value `g + n * (2ξ / 2^p)` at precision `p` and index `n`. -/
noncomputable def logQuantReconstruct (g ξ : ℝ) (p : ℕ) (n : ℤ) : ℝ :=
  g + (n : ℝ) * logQuantWidth ξ p

/-- Definitional equation for `logQuantReconstruct`. -/
theorem logQuantReconstruct_def (g ξ : ℝ) (p : ℕ) (n : ℤ) :
    logQuantReconstruct g ξ p n = g + (n : ℝ) * logQuantWidth ξ p :=
  rfl

/-- Single-integer encoding `a_x = n_x * 2^(P - p_x)` for logarithmic-scaling quantization. -/
def logQuantEncode (P p : ℕ) (n : ℤ) : ℤ :=
  n * (2 : ℤ) ^ (P - p)

/-- Definitional equation for `logQuantEncode`. -/
theorem logQuantEncode_def (P p : ℕ) (n : ℤ) :
    logQuantEncode P p n = n * (2 : ℤ) ^ (P - p) :=
  rfl

/-- Decoder reconstruction formula `g + a_x * (2ξ) / 2^P` from the single stored integer `a_x`. -/
noncomputable def logQuantDecode (g ξ : ℝ) (P : ℕ) (a : ℤ) : ℝ :=
  g + (a : ℝ) * (2 * ξ) / (2 : ℝ) ^ P

/-- Definitional equation for `logQuantDecode`. -/
theorem logQuantDecode_def (g ξ : ℝ) (P : ℕ) (a : ℤ) :
    logQuantDecode g ξ P a = g + (a : ℝ) * (2 * ξ) / (2 : ℝ) ^ P :=
  rfl

/-- For `p ≤ P`, decoding `logQuantEncode P p n` recovers `logQuantReconstruct g ξ p n`
exactly. -/
theorem logQuantDecode_logQuantEncode {g ξ : ℝ} {p P : ℕ} (hp : p ≤ P) (n : ℤ) :
    logQuantDecode g ξ P (logQuantEncode P p n) = logQuantReconstruct g ξ p n := by
  rw [logQuantDecode_def, logQuantEncode_def, logQuantReconstruct_def, logQuantWidth_def]
  have hpow : (2 : ℝ) ^ P = (2 : ℝ) ^ (P - p) * (2 : ℝ) ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hp]
  push_cast
  rw [hpow]
  have h1 : (2 : ℝ) ^ (P - p) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [h1, h2]

/-- Total order on quantization indices prioritizing minimal magnitude `|a|`. -/
def quantIndexLe (a b : ℤ) : Prop :=
  |a| < |b| ∨ (|a| = |b| ∧ a ≤ b)

instance : DecidableRel quantIndexLe := fun a b ↦
  inferInstanceAs (Decidable (|a| < |b| ∨ (|a| = |b| ∧ a ≤ b)))

instance : Std.Antisymm quantIndexLe where
  antisymm a b hab hba := by
    dsimp [quantIndexLe] at hab hba
    omega

instance : IsTrans ℤ quantIndexLe where
  trans a b c hab hbc := by
    dsimp [quantIndexLe] at hab hbc ⊢
    omega

instance : Std.Total quantIndexLe where
  total a b := by
    dsimp [quantIndexLe]
    omega

/-- Total order on quantization indices prioritizing smallest reconstruction error
`|logQuantReconstruct g ξ p n - f|`, breaking ties by minimal index magnitude (`quantIndexLe`). -/
def accuracyIndexLe (f g ξ : ℝ) (p : ℕ) (a b : ℤ) : Prop :=
  |logQuantReconstruct g ξ p a - f| < |logQuantReconstruct g ξ p b - f| ∨
    (|logQuantReconstruct g ξ p a - f| = |logQuantReconstruct g ξ p b - f| ∧ quantIndexLe a b)

instance (f g ξ : ℝ) (p : ℕ) : Std.Antisymm (accuracyIndexLe f g ξ p) where
  antisymm a b hab hba := by
    rcases hab with hlt | ⟨heq, ha⟩ <;> rcases hba with hlt' | ⟨heq', hb⟩
    · exact absurd (hlt.trans hlt') (lt_irrefl _)
    · exact absurd (heq' ▸ hlt) (lt_irrefl _)
    · exact absurd (heq ▸ hlt') (lt_irrefl _)
    · exact Std.Antisymm.antisymm a b ha hb

instance (f g ξ : ℝ) (p : ℕ) : IsTrans ℤ (accuracyIndexLe f g ξ p) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, ha⟩ <;> rcases hbc with h2 | ⟨e2, hb⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, IsTrans.trans a b c ha hb⟩

instance (f g ξ : ℝ) (p : ℕ) : Std.Total (accuracyIndexLe f g ξ p) where
  total a b := by
    rcases lt_trichotomy |logQuantReconstruct g ξ p a - f|
        |logQuantReconstruct g ξ p b - f| with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Std.Total.total (r := quantIndexLe) a b with ha | hb
      · exact Or.inl (Or.inr ⟨h, ha⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hb⟩)
    · exact Or.inr (Or.inl h)

/-- Sorted list of admissible quantization indices `n` at precision `p` ordered by `r`. -/
noncomputable def logQuantAdmissibleListBy (r : ℤ → ℤ → Prop) [Std.Antisymm r]
    [IsTrans ℤ r] [Std.Total r] (L U f g ξ : ℝ) (p : ℕ) : List ℤ := by
  classical
  let w := logQuantWidth ξ p
  let lo : ℤ := ⌊(L - g) / w⌋ - 1
  let hi : ℤ := ⌈(U - g) / w⌉ + 1
  exact ((Finset.Icc lo hi).sort r).filter fun n ↦
    let v := logQuantReconstruct g ξ p n
    decide (L < v ∧ v < U ∧ |v - f| ≤ ξ)

/-- Sorted list of admissible quantization indices `n` at precision `p` ordered by minimal
magnitude `|n|`. -/
noncomputable def logQuantAdmissibleList (L U f g ξ : ℝ) (p : ℕ) : List ℤ :=
  logQuantAdmissibleListBy quantIndexLe L U f g ξ p

private lemma pairwise_logQuantAdmissibleListBy (r : ℤ → ℤ → Prop) [Std.Antisymm r]
    [IsTrans ℤ r] [Std.Total r] (L U f g ξ : ℝ) (p : ℕ) :
    List.Pairwise r (logQuantAdmissibleListBy r L U f g ξ p) := by
  classical
  dsimp [logQuantAdmissibleListBy]
  exact (Finset.pairwise_sort _ r).filter _

private lemma mem_logQuantAdmissibleListBy_iff (r : ℤ → ℤ → Prop) [Std.Antisymm r]
    [IsTrans ℤ r] [Std.Total r] {L U f g ξ : ℝ} {p : ℕ} {n : ℤ} (hξ : 0 < ξ) :
    n ∈ logQuantAdmissibleListBy r L U f g ξ p ↔
      L < logQuantReconstruct g ξ p n ∧ logQuantReconstruct g ξ p n < U ∧
        |logQuantReconstruct g ξ p n - f| ≤ ξ := by
  classical
  dsimp [logQuantAdmissibleListBy]
  rw [List.mem_filter, Finset.mem_sort, Finset.mem_Icc, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨hL, hU, herr⟩
    refine ⟨⟨?_, ?_⟩, hL, hU, herr⟩
    · have hw : 0 < logQuantWidth ξ p := div_pos (by positivity) (by positivity)
      have hdiv : (L - g) / logQuantWidth ξ p < (n : ℝ) := by
        rw [div_lt_iff₀ hw]
        rw [logQuantReconstruct_def] at hL
        linarith
      have hfl : (⌊(L - g) / logQuantWidth ξ p⌋ : ℝ) ≤ (L - g) / logQuantWidth ξ p :=
        Int.floor_le _
      have hlt : (⌊(L - g) / logQuantWidth ξ p⌋ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfl hdiv
      exact_mod_cast (by linarith : (⌊(L - g) / logQuantWidth ξ p⌋ : ℝ) - 1 ≤ n)
    · have hw : 0 < logQuantWidth ξ p := div_pos (by positivity) (by positivity)
      have hdiv : (n : ℝ) < (U - g) / logQuantWidth ξ p := by
        rw [lt_div_iff₀ hw]
        rw [logQuantReconstruct_def] at hU
        linarith
      have hce : (U - g) / logQuantWidth ξ p ≤ (⌈(U - g) / logQuantWidth ξ p⌉ : ℝ) :=
        Int.le_ceil _
      have hlt : (n : ℝ) < (⌈(U - g) / logQuantWidth ξ p⌉ : ℝ) := lt_of_lt_of_le hdiv hce
      exact_mod_cast (by linarith : (n : ℝ) ≤ (⌈(U - g) / logQuantWidth ξ p⌉ : ℝ) + 1)

/-- Multiscale precision search from precision `p` up to `P` using per-level candidate order
`r p`, returning `(finalPrec, value)`. If no admissible reconstruction exists up to precision `P`,
returns `(P + 1, f)` (lossless). -/
noncomputable def logQuantizeLoopBy (r : ℕ → ℤ → ℤ → Prop)
    [∀ q, Std.Antisymm (r q)] [∀ q, IsTrans ℤ (r q)] [∀ q, Std.Total (r q)]
    (L U f g ξ : ℝ) (P p : ℕ) : ℕ × ℝ :=
  if hp : p ≤ P then
    match logQuantAdmissibleListBy (r p) L U f g ξ p with
    | n :: _ => (p, logQuantReconstruct g ξ p n)
    | [] => logQuantizeLoopBy r L U f g ξ P (p + 1)
  else
    (P + 1, f)
termination_by P + 1 - p
decreasing_by omega

/-- Multiscale precision search from precision `p` up to `P` prioritizing minimal index
magnitude (`quantIndexLe`), returning `(finalPrec, value)`. If no admissible reconstruction
exists up to precision `P`, returns `(P + 1, f)` (lossless). -/
noncomputable def logQuantizeLoop (L U f g ξ : ℝ) (P p : ℕ) : ℕ × ℝ :=
  logQuantizeLoopBy (fun _ ↦ quantIndexLe) L U f g ξ P p

/-- Full logarithmic-scaling quantization returning `(finalPrec, value)`. -/
noncomputable def logQuantizeWithPrec (L U f g ξ : ℝ) (P : ℕ) : ℕ × ℝ :=
  logQuantizeLoop L U f g ξ P 0

/-- Logarithmic-scaling quantization value `f'(x)` for a vertex. -/
noncomputable def logQuantize (L U f g ξ : ℝ) (P : ℕ) : ℝ :=
  (logQuantizeWithPrec L U f g ξ P).2

/-- Definitional equation for `logQuantize`. -/
theorem logQuantize_def (L U f g ξ : ℝ) (P : ℕ) :
    logQuantize L U f g ξ P = (logQuantizeWithPrec L U f g ξ P).2 :=
  rfl

private lemma logQuantizeLoopBy_spec (r : ℕ → ℤ → ℤ → Prop)
    [∀ q, Std.Antisymm (r q)] [∀ q, IsTrans ℤ (r q)] [∀ q, Std.Total (r q)]
    (L U f g ξ : ℝ) (P p : ℕ) :
    let res := logQuantizeLoopBy r L U f g ξ P p
    ((L < res.2 ∧ res.2 < U) ∨ res.2 = f) ∧
      (res.1 ≤ P ∨ res.2 = f) ∧
      (res.1 ≤ P → ∃ n ∈ logQuantAdmissibleListBy (r res.1) L U f g ξ res.1,
        res.2 = logQuantReconstruct g ξ res.1 n ∧
        ∀ m ∈ logQuantAdmissibleListBy (r res.1) L U f g ξ res.1, r res.1 n m) ∧
      (p ≤ P + 1 → p ≤ res.1) ∧
      res.1 ≤ P + 1 ∧
      (P < res.1 → res.1 = P + 1 ∧ res.2 = f) := by
  classical
  rw [logQuantizeLoopBy]
  split_ifs with hp
  · cases hlist : logQuantAdmissibleListBy (r p) L U f g ξ p with
    | nil =>
      have ih := logQuantizeLoopBy_spec r L U f g ξ P (p + 1)
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun _ ↦ le_trans (Nat.le_succ p) (ih.2.2.2.1 (by omega)),
        ih.2.2.2.2.1, ih.2.2.2.2.2⟩
    | cons n rest =>
      have hmem : n ∈ logQuantAdmissibleListBy (r p) L U f g ξ p := by simp [hlist]
      have hmem' := hmem
      dsimp [logQuantAdmissibleListBy] at hmem'
      rw [List.mem_filter, decide_eq_true_eq] at hmem'
      have hpw : List.Pairwise (r p) (n :: rest) :=
        hlist ▸ pairwise_logQuantAdmissibleListBy (r p) L U f g ξ p
      have hmin : ∀ m ∈ logQuantAdmissibleListBy (r p) L U f g ξ p, r p n m := by
        intro m hm
        rw [hlist, List.mem_cons] at hm
        rcases hm with rfl | hm_rest
        · rcases Std.Total.total (r := r p) m m with h | h <;> exact h
        · exact (List.pairwise_cons.mp hpw).1 m hm_rest
      refine ⟨Or.inl ⟨hmem'.2.1, hmem'.2.2.1⟩, Or.inl hp, fun _ ↦ ⟨n, hmem, rfl, hmin⟩,
        fun _ ↦ le_rfl, Nat.le_succ_of_le hp, fun hgt ↦ by dsimp at hgt; omega⟩
  · refine ⟨Or.inr rfl, Or.inr rfl, fun hle ↦ by dsimp at hle; omega,
      fun hle ↦ by dsimp; omega, le_rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
termination_by P + 1 - p
decreasing_by omega

/-- Any call to `logQuantizeLoopBy` returns a value satisfying `(L < v ∧ v < U) ∨ v = f`. -/
theorem isInBounds_logQuantizeLoopBy (r : ℕ → ℤ → ℤ → Prop)
    [∀ q, Std.Antisymm (r q)] [∀ q, IsTrans ℤ (r q)] [∀ q, Std.Total (r q)]
    (L U f g ξ : ℝ) (P p : ℕ) :
    (L < (logQuantizeLoopBy r L U f g ξ P p).2 ∧
        (logQuantizeLoopBy r L U f g ξ P p).2 < U) ∨
      (logQuantizeLoopBy r L U f g ξ P p).2 = f :=
  (logQuantizeLoopBy_spec r L U f g ξ P p).1

/-- Calling `logQuantizeLoopBy` from precision `p ≤ P + 1` returns a precision `≥ p`. -/
theorem le_fst_logQuantizeLoopBy {r : ℕ → ℤ → ℤ → Prop}
    [∀ q, Std.Antisymm (r q)] [∀ q, IsTrans ℤ (r q)] [∀ q, Std.Total (r q)]
    {L U f g ξ : ℝ} {P p : ℕ} (hp : p ≤ P + 1) :
    p ≤ (logQuantizeLoopBy r L U f g ξ P p).1 :=
  (logQuantizeLoopBy_spec r L U f g ξ P p).2.2.2.1 hp

/-- Calling `logQuantizeLoopBy` returns a precision at most `P + 1`. -/
theorem fst_le_logQuantizeLoopBy (r : ℕ → ℤ → ℤ → Prop)
    [∀ q, Std.Antisymm (r q)] [∀ q, IsTrans ℤ (r q)] [∀ q, Std.Total (r q)]
    (L U f g ξ : ℝ) (P p : ℕ) :
    (logQuantizeLoopBy r L U f g ξ P p).1 ≤ P + 1 :=
  (logQuantizeLoopBy_spec r L U f g ξ P p).2.2.2.2.1

/-- Whenever `logQuantizeLoopBy` returns precision `> P`, it outputs `(P + 1, f)` (lossless). -/
theorem logQuantizeLoopBy_eq_of_gt {r : ℕ → ℤ → ℤ → Prop}
    [∀ q, Std.Antisymm (r q)] [∀ q, IsTrans ℤ (r q)] [∀ q, Std.Total (r q)]
    {L U f g ξ : ℝ} {P p : ℕ} (hgt : P < (logQuantizeLoopBy r L U f g ξ P p).1) :
    (logQuantizeLoopBy r L U f g ξ P p).1 = P + 1 ∧
      (logQuantizeLoopBy r L U f g ξ P p).2 = f :=
  (logQuantizeLoopBy_spec r L U f g ξ P p).2.2.2.2.2 hgt

/-- When `logQuantizeLoopBy (accuracyIndexLe f g ξ)` succeeds at precision `p' ≤ P` with `0 < ξ`,
it selects an admissible quantization index minimizing reconstruction error `|v - f|`. -/
theorem logQuantizeLoopBy_accuracy_optimal {L U f g ξ : ℝ} (hξ : 0 < ξ) (P p : ℕ)
    (hle : (logQuantizeLoopBy (accuracyIndexLe f g ξ) L U f g ξ P p).1 ≤ P) :
    let res := logQuantizeLoopBy (accuracyIndexLe f g ξ) L U f g ξ P p
    ∃ n : ℤ,
      res.2 = logQuantReconstruct g ξ res.1 n ∧
      L < res.2 ∧ res.2 < U ∧ |res.2 - f| ≤ ξ ∧
      ∀ m : ℤ, L < logQuantReconstruct g ξ res.1 m → logQuantReconstruct g ξ res.1 m < U →
        |logQuantReconstruct g ξ res.1 m - f| ≤ ξ →
        |res.2 - f| ≤ |logQuantReconstruct g ξ res.1 m - f| := by
  obtain ⟨n, hmem, heq, hmin⟩ :=
    (logQuantizeLoopBy_spec (accuracyIndexLe f g ξ) L U f g ξ P p).2.2.1 hle
  have hmem' := (mem_logQuantAdmissibleListBy_iff _ hξ).mp hmem
  refine ⟨n, heq, heq ▸ hmem'.1, heq ▸ hmem'.2.1, heq ▸ hmem'.2.2, fun m hmL hmU hmerr ↦ ?_⟩
  have hm_mem :=
    (mem_logQuantAdmissibleListBy_iff
      (accuracyIndexLe f g ξ (logQuantizeLoopBy (accuracyIndexLe f g ξ) L U f g ξ P p).1) hξ).mpr
      ⟨hmL, hmU, hmerr⟩
  rcases hmin m hm_mem with hlt | ⟨heq_err, _⟩
  · exact heq ▸ hlt.le
  · exact heq ▸ heq_err.le

/-- Any call to `logQuantizeLoop` returns a value satisfying `(L < v ∧ v < U) ∨ v = f`. -/
theorem isInBounds_logQuantizeLoop (L U f g ξ : ℝ) (P p : ℕ) :
    (L < (logQuantizeLoop L U f g ξ P p).2 ∧ (logQuantizeLoop L U f g ξ P p).2 < U) ∨
      (logQuantizeLoop L U f g ξ P p).2 = f :=
  isInBounds_logQuantizeLoopBy (fun _ ↦ quantIndexLe) L U f g ξ P p

/-- Calling `logQuantizeLoop` from precision `p ≤ P + 1` returns a precision `≥ p`. -/
theorem le_fst_logQuantizeLoop {L U f g ξ : ℝ} {P p : ℕ} (hp : p ≤ P + 1) :
    p ≤ (logQuantizeLoop L U f g ξ P p).1 :=
  le_fst_logQuantizeLoopBy hp

/-- Calling `logQuantizeLoop` returns a precision at most `P + 1`. -/
theorem fst_le_logQuantizeLoop (L U f g ξ : ℝ) (P p : ℕ) :
    (logQuantizeLoop L U f g ξ P p).1 ≤ P + 1 :=
  fst_le_logQuantizeLoopBy (fun _ ↦ quantIndexLe) L U f g ξ P p

/-- Whenever `logQuantizeLoop` returns precision `> P`, it outputs `(P + 1, f)` (lossless). -/
theorem logQuantizeLoop_eq_of_gt {L U f g ξ : ℝ} {P p : ℕ}
    (hgt : P < (logQuantizeLoop L U f g ξ P p).1) :
    (logQuantizeLoop L U f g ξ P p).1 = P + 1 ∧ (logQuantizeLoop L U f g ξ P p).2 = f :=
  logQuantizeLoopBy_eq_of_gt hgt

/-- Logarithmic-scaling quantization always terminates and produces an in-bounds value. -/
theorem isInBounds_logQuantize {V : Type*} (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) :
    IsInBounds L U f (fun y ↦ logQuantize (L y) (U y) (f y) (g y) ξ P) x :=
  (logQuantizeLoopBy_spec (fun _ ↦ quantIndexLe) (L x) (U x) (f x) (g x) ξ P 0).1

/-- If `f x - ξ ≤ L x` and `U x ≤ f x + ξ` with `0 ≤ ξ`, logarithmic-scaling quantization
satisfies the global error bound `|logQuantize ... - f x| ≤ ξ`. -/
theorem abs_logQuantize_sub_le {L U f g ξ : ℝ} (hξ : 0 ≤ ξ)
    (hL : f - ξ ≤ L) (hU : U ≤ f + ξ) (P : ℕ) :
    |logQuantize L U f g ξ P - f| ≤ ξ := by
  have hspec := (logQuantizeLoopBy_spec (fun _ ↦ quantIndexLe) L U f g ξ P 0).1
  rcases hspec with ⟨h1, h2⟩ | heq
  · have h1' : L < logQuantize L U f g ξ P := h1
    have h2' : logQuantize L U f g ξ P < U := h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · simpa [logQuantize, logQuantizeWithPrec, logQuantizeLoop, heq] using hξ

/-- When logarithmic-scaling quantization succeeds at precision `p ≤ P` with `0 < ξ`,
it outputs a valid quantized candidate of minimal index magnitude `|n|` within error `ξ`. -/
theorem logQuantizeWithPrec_le_spec {L U f g ξ : ℝ} (hξ : 0 < ξ) (P : ℕ)
    (hle : (logQuantizeWithPrec L U f g ξ P).1 ≤ P) :
    ∃ n : ℤ,
      (logQuantizeWithPrec L U f g ξ P).2 =
        logQuantReconstruct g ξ (logQuantizeWithPrec L U f g ξ P).1 n ∧
      L < (logQuantizeWithPrec L U f g ξ P).2 ∧
      (logQuantizeWithPrec L U f g ξ P).2 < U ∧
      |(logQuantizeWithPrec L U f g ξ P).2 - f| ≤ ξ ∧
      ∀ m : ℤ, L < logQuantReconstruct g ξ (logQuantizeWithPrec L U f g ξ P).1 m →
        logQuantReconstruct g ξ (logQuantizeWithPrec L U f g ξ P).1 m < U →
        |logQuantReconstruct g ξ (logQuantizeWithPrec L U f g ξ P).1 m - f| ≤ ξ →
        |n| ≤ |m| := by
  obtain ⟨n, hmem, heq, hmin⟩ :=
    (logQuantizeLoopBy_spec (fun _ ↦ quantIndexLe) L U f g ξ P 0).2.2.1 hle
  have hmem' := (mem_logQuantAdmissibleListBy_iff _ hξ).mp hmem
  refine ⟨n, heq, heq ▸ hmem'.1, heq ▸ hmem'.2.1, heq ▸ hmem'.2.2, fun m hmL hmU hmerr ↦ ?_⟩
  have hm_mem := (mem_logQuantAdmissibleListBy_iff quantIndexLe hξ).mpr ⟨hmL, hmU, hmerr⟩
  rcases hmin m hm_mem with hlt | ⟨heq_abs, _⟩
  · exact hlt.le
  · exact heq_abs.le

/-- When precision exceeds `P`, logarithmic-scaling quantization stores `f` losslessly. -/
theorem logQuantizeWithPrec_lossless {L U f g ξ : ℝ} (P : ℕ)
    (hgt : P < (logQuantizeWithPrec L U f g ξ P).1) :
    (logQuantizeWithPrec L U f g ξ P).2 = f := by
  rcases (logQuantizeLoopBy_spec (fun _ ↦ quantIndexLe) L U f g ξ P 0).2.1 with hle | heq
  · exact False.elim (not_le_of_gt hgt hle)
  · exact heq

/-- If `0 < ξ` and `n : ℤ` is admissible at precision `0` and minimal under `quantIndexLe` among
all integers admissible at precision `0`, then `logQuantizeWithPrec L U f g ξ P` terminates at
precision `0` with value `logQuantReconstruct g ξ 0 n`. -/
theorem logQuantizeWithPrec_eq_zero_of_min {L U f g ξ : ℝ} (hξ : 0 < ξ) (P : ℕ) (n : ℤ)
    (hL : L < logQuantReconstruct g ξ 0 n) (hU : logQuantReconstruct g ξ 0 n < U)
    (herr : |logQuantReconstruct g ξ 0 n - f| ≤ ξ)
    (hmin : ∀ m : ℤ, L < logQuantReconstruct g ξ 0 m → logQuantReconstruct g ξ 0 m < U →
      |logQuantReconstruct g ξ 0 m - f| ≤ ξ → quantIndexLe n m) :
    logQuantizeWithPrec L U f g ξ P = (0, logQuantReconstruct g ξ 0 n) := by
  rw [logQuantizeWithPrec, logQuantizeLoop, logQuantizeLoopBy, dite_eq_left (Nat.zero_le P)]
  have hmem : n ∈ logQuantAdmissibleListBy quantIndexLe L U f g ξ 0 :=
    (mem_logQuantAdmissibleListBy_iff _ hξ).mpr ⟨hL, hU, herr⟩
  cases hlist : logQuantAdmissibleListBy quantIndexLe L U f g ξ 0 with
  | nil =>
    rw [hlist] at hmem
    simp at hmem
  | cons hd tl =>
    have hhd_mem : hd ∈ logQuantAdmissibleListBy quantIndexLe L U f g ξ 0 := by
      simp [hlist]
    have hhd := (mem_logQuantAdmissibleListBy_iff _ hξ).mp hhd_mem
    have hle₁ : quantIndexLe n hd := hmin hd hhd.1 hhd.2.1 hhd.2.2
    have hle₂ : quantIndexLe hd n := by
      rw [hlist] at hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact Or.inr ⟨rfl, le_rfl⟩
      · have hpw := pairwise_logQuantAdmissibleListBy quantIndexLe L U f g ξ 0
        rw [hlist] at hpw
        exact (List.pairwise_cons.mp hpw).1 n htl
    have heq : hd = n := Std.Antisymm.antisymm hd n hle₂ hle₁
    simp [heq]

/-- Tightened lower bound `max (L x) (f x - ξ / 2^p)` used during iterative star correction. -/
noncomputable def tightenLowerBound {V : Type*} (L f : V → ℝ) (ξ : ℝ) (p : ℕ) (x : V) : ℝ :=
  max (L x) (f x - ξ / (2 : ℝ) ^ p)

/-- Definitional equation for `tightenLowerBound`. -/
theorem tightenLowerBound_def {V : Type*} (L f : V → ℝ) (ξ : ℝ) (p : ℕ) (x : V) :
    tightenLowerBound L f ξ p x = max (L x) (f x - ξ / (2 : ℝ) ^ p) :=
  rfl

/-- Tightened upper bound `min (U x) (f x + ξ / 2^p)` used during iterative star correction. -/
noncomputable def tightenUpperBound {V : Type*} (U f : V → ℝ) (ξ : ℝ) (p : ℕ) (x : V) : ℝ :=
  min (U x) (f x + ξ / (2 : ℝ) ^ p)

/-- Definitional equation for `tightenUpperBound`. -/
theorem tightenUpperBound_def {V : Type*} (U f : V → ℝ) (ξ : ℝ) (p : ℕ) (x : V) :
    tightenUpperBound U f ξ p x = min (U x) (f x + ξ / (2 : ℝ) ^ p) :=
  rfl

/-- Any point in-bounds for the tightened bounds at precision `p` remains in-bounds for `(L, U)`. -/
theorem isInBounds_of_isInBounds_tightenBounds {V : Type*} {L U f f' : V → ℝ}
    {ξ : ℝ} {p : ℕ} {x : V}
    (hin : IsInBounds (tightenLowerBound L f ξ p) (tightenUpperBound U f ξ p) f f' x) :
    IsInBounds L U f f' x :=
  hin.mono (le_max_left _ _) (min_le_left _ _)

/-- Any point in-bounds for the tightened bounds at precision `p` satisfies
`|f' x - f x| ≤ ξ / 2^p`. -/
theorem abs_sub_le_of_isInBounds_tightenBounds {V : Type*} {L U f f' : V → ℝ}
    {ξ : ℝ} (hξ : 0 ≤ ξ) (p : ℕ) {x : V}
    (hin : IsInBounds (tightenLowerBound L f ξ p) (tightenUpperBound U f ξ p) f f' x) :
    |f' x - f x| ≤ ξ / (2 : ℝ) ^ p := by
  have hnonneg : 0 ≤ ξ / (2 : ℝ) ^ p := by positivity
  exact abs_sub_le_of_isInBounds hnonneg (le_max_right _ _) (min_le_right _ _) hin

end LogarithmicQuantization

end Papers.arxiv_2610_12371
