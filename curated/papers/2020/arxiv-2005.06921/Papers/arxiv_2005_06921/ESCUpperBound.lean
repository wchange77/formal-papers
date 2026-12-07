module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myna Vajha, Vinayak Ramkumar, Mayank
   Jhamtani, P. Vijay Kumar, "On the Performance Analysis of Streaming Codes over the
   Gilbert-Elliott Channel", arXiv:2005.06921 (v1), https://arxiv.org/abs/2005.06921v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06921.Defs
public import Papers.arxiv_2005_06921.WindowProbabilities
public import Papers.arxiv_2005_06921.BlockCodeBounds

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ESC Upper Bounds over the Gilbert–Elliott Channel (`arXiv:2005.06921v1`)

Formalization of Section 5 (, lines 583–659) of Myna Vajha, Vinayak
Ramkumar, Mayank Jhamtani, and P. Vijay Kumar, *On the Performance Analysis of Streaming Codes
over the Gilbert-Elliott Channel* (`arXiv:2005.06921v1`), using standard Lean axioms:

- **Simple ESC bounds**: `randOrBurstSet_subset_aepSet`,
  `aepSet_subset_preimage_randOrBurstSet`, and `simple_esc_bounds` proving
  $P_{\mathrm{rand,burst}}(\tau + 1, a, b) \le P_{\mathrm{ESC}}(n, a, b, \tau) \le
  P_{\mathrm{rand,burst}}(n, a, b)$ for $\tau + 1 \le n$.
- **Tractable AEP subset $\hat{U}$ (`\eqref{eq:subsetburstrandom}`)**: `uBISet`, `uBSet`,
  `uAISet`, `uASet`, `uHatSet`, `escUpperBoundProb` ($P_{\mathrm{ESC},\hat{U}}$), disjointness
  (`disjoint_uBISet_of_ne`, `disjoint_uAISet_of_ne`, `disjoint_patternWeight_le_uAISet`,
  `disjoint_uASet_uBSet`), `escUpperBoundProb_eq_sum`, and window-matrix formulas
  `measureReal_uBISet_eq_windowMat`, `measureReal_uAISet_eq_sum_windowMat`.
- **Improved ESC upper bound**: `randOrBurstSet_subset_uHatSet`,
  `uHatSet_subset_aepSet`, and `esc_improved_upper_bound` under $a \le \tau$ and $n \le \tau + b$.

## Source correspondence

In `GE_rev_v11_full.tex` (Section 5, lines 583–659):
-  (lines 585–607): `randOrBurstSet_subset_aepSet`,
  `aepSet_subset_preimage_randOrBurstSet`, `simple_esc_bounds`.
- `\eqref{eq:subsetburstrandom}` (lines 610–618): `uBISet`, `uBSet`, `uAISet`, `uASet`,
  `uHatSet`, `escUpperBoundProb`, disjointness lemmas, `escUpperBoundProb_eq_sum`.
- Line 739 remark: `measureReal_uBISet_eq_windowMat`, `measureReal_uAISet_eq_sum_windowMat`.
-  (lines 627–659): `randOrBurstSet_subset_uHatSet`,
  `uHatSet_subset_aepSet`, `esc_improved_upper_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators ENNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Private window, matrix, and partition helpers -/

private lemma windowWeight_castLE {n τ : ℕ} (hτn : τ + 1 ≤ n) (e : Fin n → Fin 2) :
    windowWeight (fun i : Fin (τ + 1) ↦ e (Fin.castLE hτn i)) 0 (τ + 1) =
      windowWeight e 0 (τ + 1) := by
  let e' : Fin (τ + 1) → Fin 2 := fun i ↦ e (Fin.castLE hτn i)
  rw [windowWeight_def, windowWeight_def]
  refine Finset.card_bij (fun i _ ↦ Fin.castLE hτn i) (fun i hi ↦ ?_)
    (fun i₁ _ i₂ _ h ↦ Fin.castLE_injective hτn h) (fun j hj ↦ ?_)
  · rw [mem_windowErasureFinset_iff] at hi ⊢; exact ⟨Nat.zero_le _, hi.2.1, hi.2.2⟩
  · rw [mem_windowErasureFinset_iff] at hj
    exact ⟨⟨j.1, hj.2.1⟩, (mem_windowErasureFinset_iff e' 0 (τ + 1) _).mpr
      ⟨Nat.zero_le _, hj.2.1, hj.2.2⟩, rfl⟩

private lemma windowSpan_castLE {n τ : ℕ} (hτn : τ + 1 ≤ n) (e : Fin n → Fin 2) :
    windowSpan (fun i : Fin (τ + 1) ↦ e (Fin.castLE hτn i)) 0 (τ + 1) =
      windowSpan e 0 (τ + 1) := by
  let e' : Fin (τ + 1) → Fin 2 := fun i ↦ e (Fin.castLE hτn i)
  let S' := windowErasureFinset e' 0 (τ + 1)
  let S := windowErasureFinset e 0 (τ + 1)
  have hmem : ∀ i : Fin (τ + 1), i ∈ S' ↔ Fin.castLE hτn i ∈ S := fun i ↦ by
    simp [S', S, mem_windowErasureFinset_iff, e']
  change windowSpan e' 0 (τ + 1) = windowSpan e 0 (τ + 1)
  rw [windowSpan_def, windowSpan_def]; change (if h : S'.Nonempty then _ else 0) = _
  by_cases hne' : S'.Nonempty
  · have hne : S.Nonempty := let ⟨i, hi⟩ := hne'; ⟨Fin.castLE hτn i, (hmem i).mp hi⟩
    rw [dite_eq_left_of_eq_true (eq_true hne'), dite_eq_left_of_eq_true (eq_true hne)]
    have hlo : (⟨(S.min' hne).1, ((mem_windowErasureFinset_iff e 0 (τ + 1) _).mp
        (S.min'_mem hne)).2.1⟩ : Fin (τ + 1)) ∈ S' := (hmem _).mpr <| by
      rw [show Fin.castLE hτn ⟨(S.min' hne).1, _⟩ = S.min' hne from Fin.ext rfl]
      exact S.min'_mem hne
    have hhi : (⟨(S.max' hne).1, ((mem_windowErasureFinset_iff e 0 (τ + 1) _).mp
        (S.max'_mem hne)).2.1⟩ : Fin (τ + 1)) ∈ S' := (hmem _).mpr <| by
      rw [show Fin.castLE hτn ⟨(S.max' hne).1, _⟩ = S.max' hne from Fin.ext rfl]
      exact S.max'_mem hne
    have hmin : (S'.min' hne').1 = (S.min' hne).1 := le_antisymm
      (Fin.le_def.mp (S'.min'_le _ hlo))
      (Fin.le_def.mp (S.min'_le _ ((hmem _).mp (S'.min'_mem hne'))))
    have hmax : (S'.max' hne').1 = (S.max' hne).1 := le_antisymm
      (Fin.le_def.mp (S.le_max' _ ((hmem _).mp (S'.max'_mem hne'))))
      (Fin.le_def.mp (S'.le_max' _ hhi))
    rw [hmin, hmax]
  · have hne : ¬ S.Nonempty := fun ⟨j, hj⟩ ↦ hne'
      ⟨⟨j.1, ((mem_windowErasureFinset_iff e 0 (τ + 1) j).mp hj).2.1⟩, (hmem _).mpr <| by
        rw [show Fin.castLE hτn ⟨j.1, _⟩ = j from Fin.ext rfl]; exact hj⟩
    rw [dite_eq_right_of_eq_false (eq_false hne'), dite_eq_right_of_eq_false (eq_false hne)]

private lemma windowWeight_singleton_eq_one_iff {n : ℕ} (e : Fin n → Fin 2) {i : ℕ}
    (hi : i < n) : windowWeight e i (i + 1) = 1 ↔ e ⟨i, hi⟩ = 1 := by
  rw [windowWeight_succ_right e le_rfl hi, windowWeight_zero_of_ge e le_rfl, zero_add]
  split_ifs with h <;> simp [h]

private lemma windowWeight_singleton_eq_zero_iff {n : ℕ} (e : Fin n → Fin 2) {i : ℕ}
    (hi : i < n) : windowWeight e i (i + 1) = 0 ↔ e ⟨i, hi⟩ = 0 := by
  rw [windowWeight_succ_right e le_rfl hi, windowWeight_zero_of_ge e le_rfl, zero_add]
  have hlt := (e ⟨i, hi⟩).2
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h0 ↦ absurd (h0 ▸ h) (by decide)⟩
  · refine ⟨fun _ ↦ Fin.ext (by have : (e ⟨i, hi⟩).1 ≠ 1 := fun hv ↦ h (Fin.ext hv); omega),
      fun _ ↦ rfl⟩

private lemma windowWeight_eq_len_forall {n : ℕ} (e : Fin n → Fin 2) {i₀ m : ℕ}
    (hw : windowWeight e i₀ (i₀ + m) = m) :
    ∀ k : Fin n, i₀ ≤ k.1 → k.1 < i₀ + m → e k = 1 := by
  intro k hki hkm; by_contra hne
  have hk0 : windowWeight e k.1 (k.1 + 1) = 0 := by
    rw [windowWeight_succ_right e le_rfl k.2, windowWeight_zero_of_ge e le_rfl, zero_add,
      Fin.eta, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have h1 := windowWeight_split e hki (by omega : k.1 ≤ i₀ + m)
  have h2 := windowWeight_split e (by omega : k.1 ≤ k.1 + 1) (by omega : k.1 + 1 ≤ i₀ + m)
  have h3 := windowWeight_le_sub e i₀ k.1; have h4 := windowWeight_le_sub e (k.1 + 1) (i₀ + m)
  omega

private lemma sum_windowErasureCountMat_Icc_zero_eq (ch : GilbertElliottChannel) (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m, windowErasureCountMat ch m k) = ch.transMatrix ^ m := by
  rw [← GilbertElliottChannel.sum_stepProd_eq_transMatrix_pow]
  simp_rw [windowErasureCountMat_eq_sum_stepProd]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hw_le : patternWeight e ≤ m := by rw [patternWeight_def]; exact windowWeight_le_card e 0 m
  rw [Finset.sum_eq_single (patternWeight e)]
  · simp
  · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk
  · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw_le⟩) h

private lemma ones_dotProduct_transMatrix_pow_mulVec (ch : GilbertElliottChannel) (m : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    ![1, 1] ⬝ᵥ ((ch.transMatrix ^ m * M) *ᵥ v) = ![1, 1] ⬝ᵥ (M *ᵥ v) := by
  have hvec : (![1, 1] : Fin 2 → ℝ) ᵥ* ch.transMatrix ^ m = ![1, 1] := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, ch.ones_vecMul_transMatrix]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]

private lemma windowErasureCountMat_full_erasure (ch : GilbertElliottChannel) (m : ℕ) :
    windowErasureCountMat ch m m = ch.stepMatrix 1 ^ m := by
  have hprod : ch.stepProd (fun _ : Fin m ↦ 1) = ch.stepMatrix 1 ^ m := by
    induction m with
    | zero => rw [GilbertElliottChannel.stepProd_zero, pow_zero]
    | succ m ih => rw [GilbertElliottChannel.stepProd_succ_last, show Fin.init
        (fun _ : Fin (m + 1) ↦ (1 : Fin 2)) = (fun _ : Fin m ↦ 1) from rfl, ih, pow_succ']
  rw [windowErasureCountMat_eq_sum_stepProd, Finset.sum_eq_single (fun _ : Fin m ↦ 1)]
  · have hpw : patternWeight (fun _ : Fin m ↦ (1 : Fin 2)) = m := by
      rw [patternWeight_def, windowWeight_eq_sum]; simp
    simp [hpw, hprod]
  · intro e _ he
    have hne : patternWeight e ≠ m := fun hpw ↦ he <| funext fun i ↦ windowWeight_eq_len_forall e
      (by simpa [patternWeight_def] using hpw) i (Nat.zero_le _) (by simp)
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma foldl5_mul {α : Type*} [Monoid α] (f : Fin 5 → α) :
    Fin.foldl 5 (fun acc j ↦ f j * acc) 1 = f 4 * f 3 * f 2 * f 1 * f 0 := by
  rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last,
    Fin.foldl_succ_last, Fin.foldl_zero]
  change f 4 * (f 3 * (f 2 * (f 1 * (f 0 * 1)))) = _
  simp [mul_assoc]

private lemma foldl6_mul {α : Type*} [Monoid α] (f : Fin 6 → α) :
    Fin.foldl 6 (fun acc j ↦ f j * acc) 1 = f 5 * (f 4 * f 3 * f 2 * f 1 * f 0) := by
  rw [Fin.foldl_succ_last, foldl5_mul (fun j : Fin 5 ↦ f j.castSucc)]; rfl

/-! ### Section 5.1: Simple ESC bounds -/

section SimpleESCBounds

/-- Every pattern of weight at most `a` or burst span at most `b` is `(a, b, τ)`-admissible. -/
theorem randOrBurstSet_subset_aepSet (n a b τ : ℕ) :
    randOrBurstSet n a b ⊆ aepSet n a b τ := by
  intro e he; rw [mem_randOrBurstSet_iff] at he; rw [mem_aepSet_iff, isAEP_def]; intro s hs
  rcases he with hw | hspan
  · left; rw [patternWeight_def] at hw
    exact (windowWeight_mono e (Nat.zero_le s) (by omega)).trans hw
  · right; rw [patternSpan_def] at hspan
    exact (windowSpan_mono e (Nat.zero_le s) (by omega)).trans hspan

/-- Restricting any `(a, b, τ)`-admissible pattern of length `n ≥ τ + 1` to its first `τ + 1`
coordinates yields a pattern in `randOrBurstSet (τ + 1) a b`. -/
theorem aepSet_subset_preimage_randOrBurstSet {n a b τ : ℕ} (hτn : τ + 1 ≤ n) :
    aepSet n a b τ ⊆
      (fun e (i : Fin (τ + 1)) ↦ e (Fin.castLE hτn i)) ⁻¹' randOrBurstSet (τ + 1) a b := by
  intro e he; rw [mem_aepSet_iff, isAEP_def] at he
  have h0 := he 0 (by omega); simp only [Nat.zero_add] at h0
  rw [Set.mem_preimage, mem_randOrBurstSet_iff, patternWeight_def, patternSpan_def,
    windowWeight_castLE hτn e, windowSpan_castLE hτn e]
  exact h0

/-- Simple ESC bounds: for `τ + 1 ≤ n`,
$P_{\mathrm{rand,burst}}(\tau + 1, a, b) \le P_{\mathrm{ESC}}(n, a, b, \tau) \le
P_{\mathrm{rand,burst}}(n, a, b)$. -/
theorem simple_esc_bounds (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n a b τ : ℕ} (hτn : τ + 1 ≤ n) :
    randBurstBlockErasureProb ch hαβ (τ + 1) a b ≤ escBlockErasureProb ch hαβ n a b τ ∧
      escBlockErasureProb ch hαβ n a b τ ≤ randBurstBlockErasureProb ch hαβ n a b := by
  refine ⟨?_, ?_⟩
  · rw [randBurstBlockErasureProb_def, escBlockErasureProb_def, blockErasureProb_def,
      blockErasureProb_def]
    refine sub_le_sub_left ?_ 1
    let slice : (Fin n → Fin 2) → (Fin (τ + 1) → Fin 2) :=
      fun e i ↦ e ⟨0 + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 0) (by omega)⟩
    have hslice_eq : (fun e (i : Fin (τ + 1)) ↦ e (Fin.castLE hτn i)) = slice := by
      funext e i; exact congrArg e (Fin.ext (Nat.zero_add i.1).symm)
    rw [← ch.stationaryErasureWindowMeasure_map_slice hαβ (n := n) (s := 0) (m := τ + 1)
        (by omega), Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    change _ ≤ (ch.stationaryErasureWindowMeasure hαβ n).real (slice ⁻¹' _)
    rw [← hslice_eq]; exact measureReal_mono (aepSet_subset_preimage_randOrBurstSet hτn)
  · rw [escBlockErasureProb_def, randBurstBlockErasureProb_def]
    exact blockErasureProb_anti ch hαβ (randOrBurstSet_subset_aepSet n a b τ)

end SimpleESCBounds

/-! ### Section 5.2: Tractable AEP subset $\hat{U}$ (`\eqref{eq:subsetburstrandom}`) -/

section SubsetUHat

/-- Block $U_{B, i_0, b'}$ in `\eqref{eq:subsetburstrandom}` (0-indexed with $i_0 = i - 1$). -/
def uBISet (n a τ i₀ b' : ℕ) : Set (Fin n → Fin 2) :=
  {e | windowWeight e 0 i₀ = 0 ∧ (∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1) ∧
    (∃ hb : i₀ + b' - 1 < n, e ⟨i₀ + b' - 1, hb⟩ = 1) ∧
    windowWeight e (i₀ + b') (min (i₀ + b' + τ + 1 - a) n) = 0 ∧
    a < windowWeight e i₀ (i₀ + b')}

/-- Definitional unfolding of `uBISet`. -/
lemma uBISet_def (n a τ i₀ b' : ℕ) : uBISet n a τ i₀ b' =
    {e | windowWeight e 0 i₀ = 0 ∧ (∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1) ∧
      (∃ hb : i₀ + b' - 1 < n, e ⟨i₀ + b' - 1, hb⟩ = 1) ∧
      windowWeight e (i₀ + b') (min (i₀ + b' + τ + 1 - a) n) = 0 ∧
      a < windowWeight e i₀ (i₀ + b')} := by rfl

@[simp]
theorem mem_uBISet_iff {n a τ i₀ b' : ℕ} {e : Fin n → Fin 2} : e ∈ uBISet n a τ i₀ b' ↔
    windowWeight e 0 i₀ = 0 ∧ (∃ hi : i₀ < n, e ⟨i₀, hi⟩ = 1) ∧
      (∃ hb : i₀ + b' - 1 < n, e ⟨i₀ + b' - 1, hb⟩ = 1) ∧
      windowWeight e (i₀ + b') (min (i₀ + b' + τ + 1 - a) n) = 0 ∧
      a < windowWeight e i₀ (i₀ + b') := Iff.rfl

/-- Union $U_B = \bigcup_{i_0 < n - a} \bigcup_{b' = a + 1}^{\min(n - i_0, b)} U_{B, i_0, b'}$
in `\eqref{eq:subsetburstrandom}`. -/
def uBSet (n a b τ : ℕ) : Set (Fin n → Fin 2) :=
  ⋃ i₀ ∈ Finset.range (n - a), ⋃ b' ∈ Finset.Icc (a + 1) (min (n - i₀) b), uBISet n a τ i₀ b'

/-- Definitional unfolding of `uBSet`. -/
lemma uBSet_def (n a b τ : ℕ) : uBSet n a b τ = ⋃ i₀ ∈ Finset.range (n - a),
    ⋃ b' ∈ Finset.Icc (a + 1) (min (n - i₀) b), uBISet n a τ i₀ b' := by rfl

@[simp]
theorem mem_uBSet_iff {n a b τ : ℕ} {e : Fin n → Fin 2} : e ∈ uBSet n a b τ ↔
    ∃ i₀ ∈ Finset.range (n - a),
      ∃ b' ∈ Finset.Icc (a + 1) (min (n - i₀) b), e ∈ uBISet n a τ i₀ b' := by
  simp only [uBSet_def, Set.mem_iUnion, exists_prop]

/-- Block $U_{A, i_0, b'}$ in `\eqref{eq:subsetburstrandom}` (0-indexed with $i_0 = i - 1$). -/
def uAISet (n a τ i₀ b' : ℕ) : Set (Fin n → Fin 2) :=
  {e | windowWeight e 0 i₀ = 0 ∧ windowWeight e i₀ (i₀ + b') = b' ∧
    (∃ h : i₀ + b' < n, e ⟨i₀ + b', h⟩ = 0) ∧
    windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) ≤ a - b' ∧
    a < windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) + b' + windowWeight e (i₀ + τ + 1) n ∧
    windowWeight e (i₀ + τ + 1) n ≤ b'}

/-- Definitional unfolding of `uAISet`. -/
lemma uAISet_def (n a τ i₀ b' : ℕ) : uAISet n a τ i₀ b' =
    {e | windowWeight e 0 i₀ = 0 ∧ windowWeight e i₀ (i₀ + b') = b' ∧
      (∃ h : i₀ + b' < n, e ⟨i₀ + b', h⟩ = 0) ∧
      windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) ≤ a - b' ∧
      a < windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) + b' + windowWeight e (i₀ + τ + 1) n ∧
      windowWeight e (i₀ + τ + 1) n ≤ b'} := by rfl

@[simp]
theorem mem_uAISet_iff {n a τ i₀ b' : ℕ} {e : Fin n → Fin 2} : e ∈ uAISet n a τ i₀ b' ↔
    windowWeight e 0 i₀ = 0 ∧ windowWeight e i₀ (i₀ + b') = b' ∧
      (∃ h : i₀ + b' < n, e ⟨i₀ + b', h⟩ = 0) ∧
      windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) ≤ a - b' ∧
      a < windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) + b' + windowWeight e (i₀ + τ + 1) n ∧
      windowWeight e (i₀ + τ + 1) n ≤ b' := Iff.rfl

/-- Union $U_A = \{e \mid w(e_1^n) \le a\} \cup \bigcup_{i_0 < n - \tau - 1} \bigcup_{b'=0}^a
U_{A, i_0, b'}$ in `\eqref{eq:subsetburstrandom}`. -/
def uASet (n a τ : ℕ) : Set (Fin n → Fin 2) :=
  {e | patternWeight e ≤ a} ∪
    ⋃ i₀ ∈ Finset.range (n - τ - 1), ⋃ b' ∈ Finset.Icc 0 a, uAISet n a τ i₀ b'

/-- Definitional unfolding of `uASet`. -/
lemma uASet_def (n a τ : ℕ) : uASet n a τ = {e | patternWeight e ≤ a} ∪
    ⋃ i₀ ∈ Finset.range (n - τ - 1), ⋃ b' ∈ Finset.Icc 0 a, uAISet n a τ i₀ b' := by rfl

@[simp]
theorem mem_uASet_iff {n a τ : ℕ} {e : Fin n → Fin 2} : e ∈ uASet n a τ ↔ patternWeight e ≤ a ∨
    ∃ i₀ ∈ Finset.range (n - τ - 1), ∃ b' ∈ Finset.Icc 0 a, e ∈ uAISet n a τ i₀ b' := by
  simp only [uASet_def, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]

/-- Tractable AEP subset $\hat{U} = U_A \cup U_B$ in `\eqref{eq:subsetburstrandom}`. -/
def uHatSet (n a b τ : ℕ) : Set (Fin n → Fin 2) := uASet n a τ ∪ uBSet n a b τ

/-- Definitional unfolding of `uHatSet`. -/
lemma uHatSet_def (n a b τ : ℕ) : uHatSet n a b τ = uASet n a τ ∪ uBSet n a b τ := by rfl

@[simp]
theorem mem_uHatSet_iff {n a b τ : ℕ} {e : Fin n → Fin 2} :
    e ∈ uHatSet n a b τ ↔ e ∈ uASet n a τ ∨ e ∈ uBSet n a b τ := Iff.rfl

/-- Improved ESC upper bound $P_{\mathrm{ESC}, \hat{U}}(n, a, b, \tau) =
1 - \mathbb{P}(\hat{U})$. -/
def escUpperBoundProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) : ℝ := blockErasureProb ch hαβ (uHatSet n a b τ)

/-- Definitional unfolding of `escUpperBoundProb`. -/
lemma escUpperBoundProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b τ : ℕ) :
    escUpperBoundProb ch hαβ n a b τ = blockErasureProb ch hαβ (uHatSet n a b τ) := by rfl

private lemma eq_of_first_erasure {n : ℕ} {e : Fin n → Fin 2} {i₁ i₂ : ℕ}
    (hw₁ : windowWeight e 0 i₁ = 0) (hi₁ : ∃ h : i₁ < n, e ⟨i₁, h⟩ = 1)
    (hw₂ : windowWeight e 0 i₂ = 0) (hi₂ : ∃ h : i₂ < n, e ⟨i₂, h⟩ = 1) : i₁ = i₂ := by
  rcases hi₁ with ⟨h1, he1⟩; rcases hi₂ with ⟨h2, he2⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd he1 ((windowWeight_eq_zero_iff e 0 i₂).mp hw₂ ⟨i₁, h1⟩ (Nat.zero_le _) hlt)
  · rfl
  · exact absurd he2 ((windowWeight_eq_zero_iff e 0 i₁).mp hw₁ ⟨i₂, h2⟩ (Nat.zero_le _) hgt)

private lemma uBISet_disjoint_of_lt {n a b τ i b₁ b₂ : ℕ} (hbτ : b ≤ τ)
    (ha1 : a + 1 ≤ b₁) (hb2 : b₂ ≤ b) (hlt : b₁ < b₂) :
    Disjoint (uBISet n a τ i b₁) (uBISet n a τ i b₂) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [mem_uBISet_iff] at h1 h2
  rcases h1 with ⟨_, _, _, hzero, _⟩; rcases h2 with ⟨_, _, ⟨hb₂, he₂⟩, _, _⟩
  exact (windowWeight_eq_zero_iff e (i + b₁) (min (i + b₁ + τ + 1 - a) n)).mp hzero
    ⟨i + b₂ - 1, hb₂⟩ (by change i + b₁ ≤ i + b₂ - 1; omega)
    (by change i + b₂ - 1 < min (i + b₁ + τ + 1 - a) n; rw [lt_min_iff]; exact ⟨by omega, hb₂⟩)
    he₂

/-- Pairwise disjointness of distinct blocks $U_{B, i_1, b_1}$ and $U_{B, i_2, b_2}$ when
`b ≤ τ`. -/
theorem disjoint_uBISet_of_ne {n a b τ i₁ i₂ b₁ b₂ : ℕ} (hbτ : b ≤ τ)
    (hb₁ : b₁ ∈ Finset.Icc (a + 1) (min (n - i₁) b))
    (hb₂ : b₂ ∈ Finset.Icc (a + 1) (min (n - i₂) b))
    (hne : (i₁, b₁) ≠ (i₂, b₂)) : Disjoint (uBISet n a τ i₁ b₁) (uBISet n a τ i₂ b₂) := by
  rw [Finset.mem_Icc, le_min_iff] at hb₁ hb₂
  by_cases hi_eq : i₁ = i₂
  · subst hi_eq
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg (i₁, ·) h)) with hlt | hgt
    · exact uBISet_disjoint_of_lt hbτ hb₁.1 hb₂.2.2 hlt
    · exact (uBISet_disjoint_of_lt hbτ hb₂.1 hb₁.2.2 hgt).symm
  · rw [Set.disjoint_left]; intro e h1 h2; rw [mem_uBISet_iff] at h1 h2
    exact hi_eq (eq_of_first_erasure h1.1 h1.2.1 h2.1 h2.2.1)

private lemma uAISet_pos_right {n a τ i b' : ℕ} {e : Fin n → Fin 2}
    (he : e ∈ uAISet n a τ i b') : 1 ≤ b' := by
  rw [mem_uAISet_iff] at he; rcases he with ⟨_, _, _, hx, hsum, hy⟩
  by_contra hb0; have hb : b' = 0 := by omega
  subst hb; omega

/-- Pairwise disjointness of distinct blocks $U_{A, i_1, b_1}$ and $U_{A, i_2, b_2}$. -/
theorem disjoint_uAISet_of_ne {n a τ i₁ i₂ b₁ b₂ : ℕ} (hne : (i₁, b₁) ≠ (i₂, b₂)) :
    Disjoint (uAISet n a τ i₁ b₁) (uAISet n a τ i₂ b₂) := by
  rw [Set.disjoint_left]; intro e h1 h2
  have hb1 := uAISet_pos_right h1; have hb2 := uAISet_pos_right h2
  rw [mem_uAISet_iff] at h1 h2
  rcases h1 with ⟨hw01, hwb1, ⟨hh1, he01⟩, _⟩; rcases h2 with ⟨hw02, hwb2, ⟨hh2, he02⟩, _⟩
  have he1 := windowWeight_eq_len_forall e hwb1; have he2 := windowWeight_eq_len_forall e hwb2
  have hi_eq : i₁ = i₂ := eq_of_first_erasure hw01
    ⟨by omega, he1 ⟨i₁, by omega⟩ le_rfl (by change i₁ < i₁ + b₁; omega)⟩
    hw02 ⟨by omega, he2 ⟨i₂, by omega⟩ le_rfl (by change i₂ < i₂ + b₂; omega)⟩
  subst hi_eq
  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg (i₁, ·) h)) with hlt | hgt
  · exact absurd (he2 ⟨i₁ + b₁, hh1⟩ (by change i₁ ≤ i₁ + b₁; omega)
      (by change i₁ + b₁ < i₁ + b₂; omega)) (he01 ▸ by decide)
  · exact absurd (he1 ⟨i₁ + b₂, hh2⟩ (by change i₁ ≤ i₁ + b₂; omega)
      (by change i₁ + b₂ < i₁ + b₁; omega)) (he02 ▸ by decide)

/-- Every block $U_{A, i_0, b'}$ with `b' ≤ τ` is disjoint from `{e | patternWeight e ≤ a}`. -/
theorem disjoint_patternWeight_le_uAISet {n a τ i₀ b' : ℕ} (hb' : b' ≤ τ) :
    Disjoint {e : Fin n → Fin 2 | patternWeight e ≤ a} (uAISet n a τ i₀ b') := by
  rw [Set.disjoint_left]; intro e hwa hu
  rw [Set.mem_ofPred_eq] at hwa; rw [mem_uAISet_iff] at hu
  rcases hu with ⟨_, hwb, _, _, hsum, _⟩
  have hm1 : b' ≤ windowWeight e 0 (i₀ + b') := by
    simpa [hwb] using windowWeight_mono e (Nat.zero_le i₀) (le_refl (i₀ + b'))
  have hm2 := windowWeight_mono e (by omega : i₀ + b' ≤ i₀ + b' + 1) (le_refl (i₀ + τ + 1))
  have hsp1 := windowWeight_split e (Nat.zero_le (i₀ + b')) (by omega : i₀ + b' ≤ i₀ + τ + 1)
  by_cases hn : i₀ + τ + 1 ≤ n
  · have hsp2 := windowWeight_split e (Nat.zero_le (i₀ + τ + 1)) hn
    rw [patternWeight_def] at hwa; omega
  · have hw0 : windowWeight e (i₀ + τ + 1) n = 0 := windowWeight_zero_of_ge e (by omega)
    have hle_tot : windowWeight e 0 (i₀ + τ + 1) ≤ patternWeight e := by
      rw [patternWeight_def, windowWeight_def, windowWeight_def]
      exact Finset.card_le_card fun j hj ↦ (mem_windowErasureFinset_iff _ _ _ _).mpr
        ⟨Nat.zero_le _, j.2, ((mem_windowErasureFinset_iff _ _ _ _).mp hj).2.2⟩
    omega

/-- $U_A$ and $U_B$ are disjoint when `b ≤ τ`. -/
theorem disjoint_uASet_uBSet {n a b τ : ℕ} (hbτ : b ≤ τ) :
    Disjoint (uASet n a τ) (uBSet n a b τ) := by
  rw [Set.disjoint_left]; intro e hA hB; rw [mem_uASet_iff] at hA; rw [mem_uBSet_iff] at hB
  rcases hB with ⟨i₂, _, b₂, hb₂, hB2⟩; rw [Finset.mem_Icc, le_min_iff] at hb₂
  rw [mem_uBISet_iff] at hB2; rcases hB2 with ⟨hw02, hi2, _, _, hgt_a⟩
  rcases hA with hwa | ⟨i₁, _, b₁, hb₁, hA1⟩
  · have hm : windowWeight e i₂ (i₂ + b₂) ≤ patternWeight e := by
      rw [patternWeight_def]; exact windowWeight_mono e (Nat.zero_le _) (by omega)
    omega
  · have hb1 := uAISet_pos_right hA1; rw [Finset.mem_Icc] at hb₁; rw [mem_uAISet_iff] at hA1
    rcases hA1 with ⟨hw01, hwb1, ⟨hh1, he01⟩, hx1, _, _⟩
    have hi_eq : i₁ = i₂ := eq_of_first_erasure hw01 ⟨by omega,
      windowWeight_eq_len_forall e hwb1 ⟨i₁, by omega⟩ le_rfl (by change i₁ < i₁ + b₁; omega)⟩
      hw02 hi2
    subst hi_eq
    have hsplit : windowWeight e i₁ (i₁ + b₂) = windowWeight e i₁ (i₁ + b₁) +
        windowWeight e (i₁ + b₁) (i₁ + b₁ + 1) + windowWeight e (i₁ + b₁ + 1) (i₁ + b₂) := by
      rw [windowWeight_split e (by omega : i₁ ≤ i₁ + b₁) (by omega),
        windowWeight_split e (by omega : i₁ + b₁ ≤ i₁ + b₁ + 1) (by omega), ← add_assoc]
    have hmid := (windowWeight_singleton_eq_zero_iff e hh1).mpr he01
    have htail := windowWeight_mono e (le_refl (i₁ + b₁ + 1)) (by omega : i₁ + b₂ ≤ i₁ + τ + 1)
    omega

private lemma measureReal_biUnion_pair {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Finset ℕ) (T : ℕ → Finset ℕ) (F : ℕ → ℕ → Set α)
    (hdisj : ∀ i₁ ∈ S, ∀ i₂ ∈ S, ∀ b₁ ∈ T i₁, ∀ b₂ ∈ T i₂,
      (i₁, b₁) ≠ (i₂, b₂) → Disjoint (F i₁ b₁) (F i₂ b₂)) :
    μ.real (⋃ i ∈ S, ⋃ b' ∈ T i, F i b') = ∑ i ∈ S, ∑ b' ∈ T i, μ.real (F i b') := by
  have houter : (S : Set ℕ).PairwiseDisjoint (fun i ↦ ⋃ b' ∈ T i, F i b') := by
    intro i₁ hi₁ i₂ hi₂ hne; change Disjoint (⋃ b' ∈ T i₁, F i₁ b') (⋃ b' ∈ T i₂, F i₂ b')
    rw [Set.disjoint_iUnion₂_left]; intro b₁ hb₁; rw [Set.disjoint_iUnion₂_right]; intro b₂ hb₂
    exact hdisj i₁ hi₁ i₂ hi₂ b₁ hb₁ b₂ hb₂ (fun h ↦ hne (congrArg Prod.fst h))
  have hinner : ∀ i ∈ S, (T i : Set ℕ).PairwiseDisjoint (fun b' ↦ F i b') :=
    fun i hi b₁ hb₁ b₂ hb₂ hne ↦ hdisj i hi i hi b₁ hb₁ b₂ hb₂ (fun h ↦ hne (congrArg Prod.snd h))
  rw [Measure.real, measure_biUnion_finset houter (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [measure_biUnion_finset (hinner i hi) (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl

/-- Additive disjoint-union expansion of $P_{\mathrm{ESC}, \hat{U}}(n, a, b, \tau)$ for
`a ≤ τ` and `b ≤ τ`. -/
theorem escUpperBoundProb_eq_sum (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n a b τ : ℕ} (haτ : a ≤ τ) (hbτ : b ≤ τ) :
    escUpperBoundProb ch hαβ n a b τ = randBlockErasureProb ch hαβ n a -
        (∑ i₀ ∈ Finset.range (n - τ - 1), ∑ b' ∈ Finset.Icc 0 a,
          (ch.stationaryErasureWindowMeasure hαβ n).real (uAISet n a τ i₀ b')) -
        (∑ i₀ ∈ Finset.range (n - a), ∑ b' ∈ Finset.Icc (a + 1) (min (n - i₀) b),
          (ch.stationaryErasureWindowMeasure hαβ n).real (uBISet n a τ i₀ b')) := by
  have hdisjA_base : Disjoint {e : Fin n → Fin 2 | patternWeight e ≤ a}
      (⋃ i₀ ∈ Finset.range (n - τ - 1), ⋃ b' ∈ Finset.Icc 0 a, uAISet n a τ i₀ b') := by
    simp only [Set.disjoint_iUnion_right]; intro i₀ _ b' hb'
    exact disjoint_patternWeight_le_uAISet ((Finset.mem_Icc.mp hb').2.trans haτ)
  rw [escUpperBoundProb_def, blockErasureProb_def, uHatSet_def,
    measureReal_union (disjoint_uASet_uBSet hbτ) MeasurableSet.of_discrete
      (measure_ne_top _ _) (measure_ne_top _ _),
    uASet_def, measureReal_union hdisjA_base MeasurableSet.of_discrete
      (measure_ne_top _ _) (measure_ne_top _ _),
    uBSet_def, measureReal_biUnion_pair _ (Finset.range (n - τ - 1)) (fun _ ↦ Finset.Icc 0 a)
      (uAISet n a τ) (fun _ _ _ _ _ _ _ _ hne ↦ disjoint_uAISet_of_ne hne),
    measureReal_biUnion_pair _ (Finset.range (n - a))
      (fun i₀ ↦ Finset.Icc (a + 1) (min (n - i₀) b)) (uBISet n a τ)
      (fun _ _ _ _ _ hb₁ _ hb₂ hne ↦ disjoint_uBISet_of_ne hbτ hb₁ hb₂ hne),
    randBlockErasureProb_def, blockErasureProb_def]
  ring

/-- Polynomial-time window-matrix formula for $\mathbb{P}(U_{B, i_0, b'})$ when `a ≤ τ`,
`2 ≤ b'`, and `i₀ + b' ≤ n`. -/
theorem measureReal_uBISet_eq_windowMat (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n a τ i₀ b' : ℕ}
    (haτ : a ≤ τ) (hb2 : 2 ≤ b') (hib : i₀ + b' ≤ n) :
    let r := min (i₀ + b' + τ + 1 - a) n
    let M := ∑ k ∈ Finset.Icc (a - 1) (b' - 2), windowErasureCountMat ch (b' - 2) k
    (ch.stationaryErasureWindowMeasure hαβ n).real (uBISet n a τ i₀ b') = ![1, 1] ⬝ᵥ
      ((ch.stepMatrix 0 ^ (r - (i₀ + b')) * ch.stepMatrix 1 * M * ch.stepMatrix 1 *
        ch.stepMatrix 0 ^ i₀) *ᵥ ch.stationaryVec) := by
  dsimp only; let r := min (i₀ + b' + τ + 1 - a) n
  let M := ∑ k ∈ Finset.Icc (a - 1) (b' - 2), windowErasureCountMat ch (b' - 2) k
  let p : Fin 7 → ℕ := ![0, i₀, i₀ + 1, i₀ + b' - 1, i₀ + b', r, n]
  let W : Fin 6 → Finset ℕ :=
    ![{0}, {1}, Finset.Icc (a - 1) (b' - 2), {1}, {0}, Finset.Icc 0 (n - r)]
  have hle_r : i₀ + b' ≤ r := le_min (by omega) hib; have hr_le : r ≤ n := min_le_right _ _
  have hp_mono : Monotone p := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> dsimp [p] at hjk ⊢ <;> omega
  have hsp : ∀ e : Fin n → Fin 2, windowWeight e i₀ (i₀ + 1) = 1 →
      windowWeight e (i₀ + b' - 1) (i₀ + b') = 1 →
      windowWeight e i₀ (i₀ + b') = 1 + windowWeight e (i₀ + 1) (i₀ + b' - 1) + 1 :=
    fun e h1 h3 ↦ by
      rw [windowWeight_split e (by omega : i₀ ≤ i₀ + 1) (by omega),
        windowWeight_split e (by omega : i₀ + 1 ≤ i₀ + b' - 1) (by omega), h1, h3, add_assoc]
  have hset : uBISet n a τ i₀ b' =
      {e : Fin n → Fin 2 | ∀ j : Fin 6, windowWeight e (p j.castSucc) (p j.succ) ∈ W j} := by
    ext e; simp only [mem_uBISet_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨h0, ⟨hi, hei⟩, ⟨hb, heb⟩, hr, hwt⟩ j
      have h1 := (windowWeight_singleton_eq_one_iff e hi).mpr hei
      have h3 : windowWeight e (i₀ + b' - 1) (i₀ + b') = 1 := by
        rw [show i₀ + b' = i₀ + b' - 1 + 1 from by omega]
        exact (windowWeight_singleton_eq_one_iff e hb).mpr heb
      have hsp' := hsp e h1 h3
      have hw_le := (windowWeight_le_sub e (i₀ + 1) (i₀ + b' - 1)).trans_eq
        (by omega : i₀ + b' - 1 - (i₀ + 1) = b' - 2)
      fin_cases j <;>
        first | simpa [p, W] using h0 | simpa [p, W] using h1 | simpa [p, W] using h3 |
          simpa [p, W] using hr |
          (change windowWeight e (i₀ + 1) (i₀ + b' - 1) ∈ Finset.Icc (a - 1) (b' - 2)
           rw [Finset.mem_Icc]; omega) |
          (change windowWeight e r n ∈ Finset.Icc 0 (n - r)
           rw [Finset.mem_Icc]; exact ⟨Nat.zero_le _, windowWeight_le_sub _ _ _⟩)
    · intro h
      have hj1 : windowWeight e i₀ (i₀ + 1) = 1 := by simpa [p, W] using h 1
      have hj2 : windowWeight e (i₀ + 1) (i₀ + b' - 1) ∈ Finset.Icc (a - 1) (b' - 2) := by
        simpa [p, W] using h 2
      have hj3 : windowWeight e (i₀ + b' - 1) (i₀ + b') = 1 := by simpa [p, W] using h 3
      have hsp' := hsp e hj1 hj3; rw [Finset.mem_Icc] at hj2
      have hstep : i₀ + b' - 1 + 1 = i₀ + b' := by omega
      exact ⟨by simpa [p, W] using h 0,
        ⟨by omega, (windowWeight_singleton_eq_one_iff e _).mp hj1⟩,
        ⟨by omega, (windowWeight_singleton_eq_one_iff e _).mp (hstep ▸ hj3)⟩,
        by simpa [p, W] using h 4, by omega⟩
  rw [hset, prob_forall_windowWeight_mem_eq_prod ch hαβ (n := n) p hp_mono rfl rfl W]
  let F : Fin 6 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j ↦ ∑ k ∈ W j, windowErasureCountMat ch (p j.succ - p j.castSucc) k
  have hfold : Fin.foldl 6 (fun acc j ↦ F j * acc) 1 =
      ch.transMatrix ^ (n - r) * (ch.stepMatrix 0 ^ (r - (i₀ + b')) * ch.stepMatrix 1 * M *
        ch.stepMatrix 1 * ch.stepMatrix 0 ^ i₀) := by
    have hW0 : F 0 = ch.stepMatrix 0 ^ i₀ := by simp [F, p, W, windowErasureCountMat_zero_erasure]
    have hW1 : F 1 = ch.stepMatrix 1 := by
      change ∑ k ∈ ({1} : Finset ℕ), windowErasureCountMat ch ((i₀ + 1) - i₀) k = _
      rw [Finset.sum_singleton, Nat.add_sub_cancel_left]; exact windowErasureCountMat_one ch 1
    have hW2 : F 2 = M := by
      change ∑ k ∈ Finset.Icc (a - 1) (b' - 2),
        windowErasureCountMat ch ((i₀ + b' - 1) - (i₀ + 1)) k = _
      rw [show i₀ + b' - 1 - (i₀ + 1) = b' - 2 from by omega]
    have hW3 : F 3 = ch.stepMatrix 1 := by
      change ∑ k ∈ ({1} : Finset ℕ), windowErasureCountMat ch ((i₀ + b') - (i₀ + b' - 1)) k = _
      rw [Finset.sum_singleton, show i₀ + b' - (i₀ + b' - 1) = 1 from by omega]
      exact windowErasureCountMat_one ch 1
    have hW4 : F 4 = ch.stepMatrix 0 ^ (r - (i₀ + b')) := by
      change ∑ k ∈ ({0} : Finset ℕ), windowErasureCountMat ch (r - (i₀ + b')) k = _
      rw [Finset.sum_singleton, windowErasureCountMat_zero_erasure]
    have hW5 : F 5 = ch.transMatrix ^ (n - r) := by
      change ∑ k ∈ Finset.Icc 0 (n - r), windowErasureCountMat ch (n - r) k = _
      exact sum_windowErasureCountMat_Icc_zero_eq ch (n - r)
    rw [foldl6_mul F, hW0, hW1, hW2, hW3, hW4, hW5]
  change ![1, 1] ⬝ᵥ (Fin.foldl 6 (fun acc j ↦ F j * acc) 1 *ᵥ ch.stationaryVec) = _
  rw [hfold, ones_dotProduct_transMatrix_pow_mulVec]

/-- Polynomial-time window-matrix sum formula for $\mathbb{P}(U_{A, i_0, b'})$ when `a ≤ τ`,
`b' ≤ a`, and `i₀ + τ + 1 < n`. -/
theorem measureReal_uAISet_eq_sum_windowMat (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n a τ i₀ b' : ℕ}
    (haτ : a ≤ τ) (hb'a : b' ≤ a) (hiτ : i₀ + τ + 1 < n) :
    (ch.stationaryErasureWindowMeasure hαβ n).real (uAISet n a τ i₀ b') =
      ∑ x ∈ Finset.Icc 0 (a - b'), ![1, 1] ⬝ᵥ
        (((∑ y ∈ Finset.Icc (a + 1 - x - b') b', windowErasureCountMat ch (n - (i₀ + τ + 1)) y) *
          windowErasureCountMat ch (τ - b') x * ch.stepMatrix 0 *
          ch.stepMatrix 1 ^ b' * ch.stepMatrix 0 ^ i₀) *ᵥ ch.stationaryVec) := by
  let S : ℕ → Set (Fin n → Fin 2) := fun x ↦
    {e | e ∈ uAISet n a τ i₀ b' ∧ windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) = x}
  have hunion : uAISet n a τ i₀ b' = ⋃ x ∈ Finset.Icc 0 (a - b'), S x := by
    ext e; simp only [Set.mem_iUnion, Finset.mem_Icc, Nat.zero_le, true_and, Set.mem_ofPred_eq, S]
    exact ⟨fun he ↦ ⟨_, (mem_uAISet_iff.mp he).2.2.2.1, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  have hdisj : (Finset.Icc 0 (a - b') : Set ℕ).PairwiseDisjoint S := fun _ _ _ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro e hx1 hx2
    rw [Set.mem_ofPred_eq] at hx1 hx2; exact hne (hx1.2.symm.trans hx2.2)
  rw [hunion, Measure.real, measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Finset.mem_Icc] at hx
  let p : Fin 6 → ℕ := ![0, i₀, i₀ + b', i₀ + b' + 1, i₀ + τ + 1, n]
  let W : Fin 5 → Finset ℕ := ![{0}, {b'}, {0}, {x}, Finset.Icc (a + 1 - x - b') b']
  have hp_mono : Monotone p := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> dsimp [p] at hjk ⊢ <;> omega
  have hib_lt : i₀ + b' < n := by omega
  have hS : S x =
      {e : Fin n → Fin 2 | ∀ j : Fin 5, windowWeight e (p j.castSucc) (p j.succ) ∈ W j} := by
    ext e; simp only [Set.mem_ofPred_eq, mem_uAISet_iff, S]; constructor
    · rintro ⟨⟨h0, h1, ⟨h_ex, he0⟩, h3, hsum, h4⟩, hwx⟩ j
      have hmid := (windowWeight_singleton_eq_zero_iff e h_ex).mpr he0
      fin_cases j <;>
        first | simpa [p, W] using h0 | simpa [p, W] using h1 | simpa [p, W] using hmid |
          simpa [p, W] using hwx |
          (change windowWeight e (i₀ + τ + 1) n ∈ Finset.Icc (a + 1 - x - b') b'
           rw [Finset.mem_Icc]; rw [hwx] at hsum; exact ⟨by omega, h4⟩)
    · intro h
      have hj2 : windowWeight e (i₀ + b') (i₀ + b' + 1) = 0 := by simpa [p, W] using h 2
      have hj3 : windowWeight e (i₀ + b' + 1) (i₀ + τ + 1) = x := by simpa [p, W] using h 3
      have hj4 : windowWeight e (i₀ + τ + 1) n ∈ Finset.Icc (a + 1 - x - b') b' := by
        simpa [p, W] using h 4
      rw [Finset.mem_Icc] at hj4
      exact ⟨⟨by simpa [p, W] using h 0, by simpa [p, W] using h 1,
        ⟨hib_lt, (windowWeight_singleton_eq_zero_iff e hib_lt).mp hj2⟩,
        by omega, by rw [hj3]; omega, hj4.2⟩, hj3⟩
  have hprob := prob_forall_windowWeight_mem_eq_prod ch hαβ (n := n) p hp_mono rfl rfl W
  rw [← hS] at hprob; change (ch.stationaryErasureWindowMeasure hαβ n).real (S x) = _
  rw [hprob]
  let F : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j ↦ ∑ k ∈ W j, windowErasureCountMat ch (p j.succ - p j.castSucc) k
  have hfold : Fin.foldl 5 (fun acc j ↦ F j * acc) 1 =
      (∑ y ∈ Finset.Icc (a + 1 - x - b') b', windowErasureCountMat ch (n - (i₀ + τ + 1)) y) *
        windowErasureCountMat ch (τ - b') x * ch.stepMatrix 0 *
        ch.stepMatrix 1 ^ b' * ch.stepMatrix 0 ^ i₀ := by
    have hW0 : F 0 = ch.stepMatrix 0 ^ i₀ := by simp [F, p, W, windowErasureCountMat_zero_erasure]
    have hW1 : F 1 = ch.stepMatrix 1 ^ b' := by
      change ∑ k ∈ ({b'} : Finset ℕ), windowErasureCountMat ch ((i₀ + b') - i₀) k = _
      rw [Finset.sum_singleton, Nat.add_sub_cancel_left, windowErasureCountMat_full_erasure]
    have hW2 : F 2 = ch.stepMatrix 0 := by
      change ∑ k ∈ ({0} : Finset ℕ), windowErasureCountMat ch ((i₀ + b' + 1) - (i₀ + b')) k = _
      rw [Finset.sum_singleton, Nat.add_sub_cancel_left]; exact windowErasureCountMat_one ch 0
    have hW3 : F 3 = windowErasureCountMat ch (τ - b') x := by
      change ∑ k ∈ ({x} : Finset ℕ), windowErasureCountMat ch ((i₀ + τ + 1) - (i₀ + b' + 1)) k = _
      rw [Finset.sum_singleton, show i₀ + τ + 1 - (i₀ + b' + 1) = τ - b' from by omega]
    have hW4 : F 4 = ∑ y ∈ Finset.Icc (a + 1 - x - b') b',
        windowErasureCountMat ch (n - (i₀ + τ + 1)) y := rfl
    rw [foldl5_mul F, hW0, hW1, hW2, hW3, hW4]
  change ![1, 1] ⬝ᵥ (Fin.foldl 5 (fun acc j ↦ F j * acc) 1 *ᵥ ch.stationaryVec) = _
  rw [hfold]

end SubsetUHat

/-! ### Section 5.3: Improved ESC upper bound -/

section ImprovedUpperBound

/-- Unconditional inclusion $R_A \cup R_B \subseteq \hat{U}$. -/
theorem randOrBurstSet_subset_uHatSet (n a b τ : ℕ) :
    randOrBurstSet n a b ⊆ uHatSet n a b τ := by
  intro e he; rw [mem_randOrBurstSet_iff] at he; rw [mem_uHatSet_iff]
  by_cases hwa : patternWeight e ≤ a
  · exact Or.inl (mem_uASet_iff.mpr (Or.inl hwa))
  · right; rcases he with hwa' | hspan; · exact absurd hwa' hwa
    have hpos : 0 < patternWeight e := by omega
    let S := windowErasureFinset e 0 n
    have hne : S.Nonempty := by rwa [← Finset.card_pos, ← windowWeight_def, ← patternWeight_def]
    let imin := S.min' hne; let imax := S.max' hne
    have hmin := (mem_windowErasureFinset_iff e 0 n _).mp (S.min'_mem hne)
    have hmax := (mem_windowErasureFinset_iff e 0 n _).mp (S.max'_mem hne)
    have hmin_le : imin.1 ≤ imax.1 := Fin.le_def.mp (S.min'_le _ (S.max'_mem hne))
    let i₀ := imin.1; let b' := imax.1 - imin.1 + 1
    have hspan_eq : patternSpan e = b' := by
      rw [patternSpan_def, windowSpan_def, dite_eq_left_of_eq_true (eq_true hne)]
    have hw0 : windowWeight e 0 i₀ = 0 := (windowWeight_eq_zero_iff e 0 i₀).mpr fun j _ hji hej ↦
      absurd (Fin.le_def.mp (S.min'_le j ((mem_windowErasureFinset_iff e 0 n j).mpr
        ⟨Nat.zero_le _, j.2, hej⟩))) (by omega)
    have hwtail : windowWeight e (i₀ + b') (min (i₀ + b' + τ + 1 - a) n) = 0 :=
      (windowWeight_eq_zero_iff _ _ _).mpr fun j hji _ hej ↦ absurd (Fin.le_def.mp (S.le_max' j
        ((mem_windowErasureFinset_iff e 0 n j).mpr ⟨Nat.zero_le _, j.2, hej⟩))) (by omega)
    have hwin_eq : windowWeight e i₀ (i₀ + b') = patternWeight e := by
      rw [patternWeight_def]
      refine le_antisymm (windowWeight_mono e (Nat.zero_le _) (by omega)) ?_
      rw [windowWeight_def, windowWeight_def]; refine Finset.card_le_card fun j hj ↦ ?_
      rw [mem_windowErasureFinset_iff] at hj ⊢
      have hj_m := (mem_windowErasureFinset_iff e 0 n j).mpr hj
      exact ⟨Fin.le_def.mp (S.min'_le j hj_m),
        by have := Fin.le_def.mp (S.le_max' j hj_m); omega, hj.2.2⟩
    have hb'_le : b' ≤ n - i₀ := by have := imax.2; omega
    have hsub := (windowWeight_le_sub e i₀ (i₀ + b')).trans_eq (by omega : i₀ + b' - i₀ = b')
    rw [mem_uBSet_iff]; refine ⟨i₀, Finset.mem_range.mpr (by omega), b',
      Finset.mem_Icc.mpr ⟨by omega, le_min hb'_le (hspan_eq ▸ hspan)⟩, ?_⟩
    rw [mem_uBISet_iff]
    exact ⟨hw0, ⟨imin.2, by simpa [i₀] using hmin.2.2⟩,
      ⟨by omega, by rw [show (⟨i₀ + b' - 1, by omega⟩ : Fin n) = imax from
        Fin.ext (by change i₀ + b' - 1 = imax.1; omega)]; exact hmax.2.2⟩,
      hwtail, by omega⟩

/-- Inclusion $\hat{U} \subseteq \mathrm{AEP}$ when `a ≤ τ` and `n ≤ τ + b` (in particular under
`a ≤ τ`, `b ≤ τ`, `τ + 1 ≤ n ≤ τ + b`). -/
theorem uHatSet_subset_aepSet {n a b τ : ℕ} (haτ : a ≤ τ) (hnτb : n ≤ τ + b) :
    uHatSet n a b τ ⊆ aepSet n a b τ := by
  intro e he; rw [mem_uHatSet_iff] at he; rw [mem_aepSet_iff, isAEP_def]; intro s hs
  rcases he with hA | hB
  · rw [mem_uASet_iff] at hA; rcases hA with hwa | ⟨i₀, hi₀, b', hb', huA⟩
    · left; rw [patternWeight_def] at hwa
      exact (windowWeight_mono e (Nat.zero_le s) (by omega)).trans hwa
    · left; rw [Finset.mem_range] at hi₀; rw [Finset.mem_Icc] at hb'
      rw [mem_uAISet_iff] at huA; rcases huA with ⟨hw0, hwb', ⟨hh0, he0⟩, hx, _, hy⟩
      have hmid0 := (windowWeight_singleton_eq_zero_iff e hh0).mpr he0
      by_cases hs1 : s ≤ i₀
      · have hm := windowWeight_mono e (Nat.zero_le s) (by omega : s + τ + 1 ≤ i₀ + τ + 1)
        rw [windowWeight_split e (Nat.zero_le (i₀ + b' + 1)) (by omega),
          windowWeight_split e (Nat.zero_le (i₀ + b')) (by omega),
          windowWeight_split e (Nat.zero_le i₀) (by omega)] at hm
        omega
      · by_cases hs2 : s < i₀ + b'
        · have h := windowWeight_split e (by omega : s ≤ i₀ + τ + 1) (by omega : _ ≤ s + τ + 1)
          rw [windowWeight_split e (by omega : s ≤ i₀ + b' + 1)
              (by omega : i₀ + b' + 1 ≤ i₀ + τ + 1),
            windowWeight_split e (by omega : s ≤ i₀ + b')
              (by omega : i₀ + b' ≤ i₀ + b' + 1)] at h
          have hwl := windowWeight_le_sub e s (i₀ + b')
          have hwr := windowWeight_le_sub e (i₀ + τ + 1) (s + τ + 1); omega
        · have hm := windowWeight_mono e (by omega : i₀ + b' ≤ s) (by omega : s + τ + 1 ≤ n)
          have h := windowWeight_split e (by omega : i₀ + b' ≤ i₀ + τ + 1)
            (by omega : i₀ + τ + 1 ≤ n)
          rw [windowWeight_split e (by omega : i₀ + b' ≤ i₀ + b' + 1)
            (by omega : i₀ + b' + 1 ≤ i₀ + τ + 1)] at h; omega
  · rw [mem_uBSet_iff] at hB; rcases hB with ⟨i₀, _, b', hb', huB⟩
    rw [Finset.mem_Icc, le_min_iff] at hb'; rw [mem_uBISet_iff] at huB
    rcases huB with ⟨hw0, _, _, hwtail, _⟩; let z := i₀ + b' + τ + 1 - a
    have hleft : ∀ j : Fin n, j.1 < i₀ → e j ≠ 1 :=
      fun j hlt ↦ (windowWeight_eq_zero_iff e 0 i₀).mp hw0 j (Nat.zero_le _) hlt
    by_cases hzn : n ≤ z
    · right; rw [min_eq_right hzn] at hwtail
      exact (windowSpan_mono e (Nat.zero_le s) (by omega : s + τ + 1 ≤ n)).trans
        (le_trans (windowSpan_le_of_subset_Ico e (s₀ := i₀) fun j _ _ hej ↦ ⟨not_lt.mp fun hlt ↦
          hleft j hlt hej, not_le.mp fun hge ↦ (windowWeight_eq_zero_iff e (i₀ + b') n).mp hwtail
            j hge j.2 hej⟩) hb'.2.2)
    · rw [min_eq_left (by omega : z ≤ n)] at hwtail
      by_cases hs1 : s ≤ i₀ + b' - a
      · right; exact le_trans (windowSpan_le_of_subset_Ico e (s₀ := i₀) fun j _ hjs hej ↦
          ⟨not_lt.mp fun hlt ↦ hleft j hlt hej, not_le.mp fun hge ↦
            (windowWeight_eq_zero_iff e (i₀ + b') z).mp hwtail j hge (by omega) hej⟩) hb'.2.2
      · by_cases hs2 : s < i₀ + b'
        · left; have h := windowWeight_split e (by omega : s ≤ z) (by omega : z ≤ s + τ + 1)
          rw [windowWeight_split e (by omega : s ≤ i₀ + b') (by omega : i₀ + b' ≤ z)] at h
          have hwl := windowWeight_le_sub e s (i₀ + b')
          have hwr := windowWeight_le_sub e z (s + τ + 1); omega
        · right; exact le_trans (windowSpan_le_of_subset_Ico e (s₀ := z) fun j hsj hjs hej ↦
            ⟨not_lt.mp fun hlt ↦ (windowWeight_eq_zero_iff e (i₀ + b') z).mp hwtail j
              (by omega) hlt hej, by omega⟩) (by omega : s + τ + 1 - z ≤ b)

/-- Improved ESC upper bound: for `a ≤ τ` and `n ≤ τ + b`,
$P_{\mathrm{ESC}}(n, a, b, \tau) \le P_{\mathrm{ESC}, \hat{U}}(n, a, b, \tau) \le
P_{\mathrm{rand,burst}}(n, a, b)$. -/
theorem esc_improved_upper_bound (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n a b τ : ℕ} (haτ : a ≤ τ) (hnτb : n ≤ τ + b) :
    escBlockErasureProb ch hαβ n a b τ ≤ escUpperBoundProb ch hαβ n a b τ ∧
      escUpperBoundProb ch hαβ n a b τ ≤ randBurstBlockErasureProb ch hαβ n a b := by
  rw [escBlockErasureProb_def, escUpperBoundProb_def, randBurstBlockErasureProb_def]
  exact ⟨blockErasureProb_anti ch hαβ (uHatSet_subset_aepSet haτ hnτb),
    blockErasureProb_anti ch hαβ (randOrBurstSet_subset_uHatSet n a b τ)⟩

end ImprovedUpperBound

end Papers.arxiv_2005_06921
