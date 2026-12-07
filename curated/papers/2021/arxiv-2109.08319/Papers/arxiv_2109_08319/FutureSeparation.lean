module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Cimatti, Luca Geatti, Nicola
   Gigante, Angelo Montanari, Stefano Tonetta, "Expressiveness of Extended Bounded Response
   LTL", arXiv:2109.08319, https://arxiv.org/abs/2109.08319, DOI:
   https://doi.org/10.4204/EPTCS.346.10. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08319.CanonicalForm

import Mathlib.Tactic.Push

/-!
# Strict Separation of `LTLEBR` from `SafetyLTL` and `LTLEBRP` (`arXiv:2109.08319`, §4)

This module formalizes Sections 4.1 and 4.3 of `arXiv:2109.08319` (`main.tex:786-859, 965-1460`):

1. **The separating formula `φ_G = G(p₁ ∨ G p₂)` (`phiG`) and witness traces `^{i,k}σ^j`
   (`witnessSeq`)**:
   - **Remark 1 (`rem_phiG_natural`, `main.tex:801-810`)**: `σ ⊨ φ_G` iff no `¬p₂` occurs at or
     after a `¬p₁`.
   - **Remark 2 (`rem_values_ijk_membership`, `main.tex:820-825`)**: membership of `^{i,k}σ^j` in
     `L(φ_G)` according to `i, k < j` vs. `i ≥ j ∨ k ≥ j` (under `i ≠ j, k ≠ j, p₁ ≠ p₂`).
2. **Case 1 counterexamples & sharp repairs for Lemmas 2–4 (`main.tex:1011-1319`)**:
   Because an inclusive interval `σ_{[n-d, n]}` has `d + 1` states, the literal bounds
   `j ≥ i + d, k ≥ j + d` fail at `d = 1, i = 1, j = 2, k = 3`
   (`counterexample_lem_futureltlebrmapping`, `counterexample_lem_ltlbpunrec`,
   `counterexample_lem_canonfutureltlunreac`). Under the sharp bounds `i ≥ d` (or
   `i ≥ m_ψ + d_ψ`), `j ≥ i + d + 1`, `k ≥ j + d + 1`, we prove all three lemmas
   (`lem_futureltlebrmapping`, `lem_ltlbpunrec`, `lem_canonfutureltlunreac`).
3. **Full-`LTLEBR` barrier indistinguishability, Theorem 3, and Corollary 1**:
   Using the exact nested canonical form `semLTLEBR_eq_semNestedCanLTLEBR` from `CanonicalForm`,
   we prove that even arbitrarily nested `LTLEBR` formulas cannot distinguish `^{i,i}σ^j` from
   `^{i,k}σ^j` for large `i < j < k` (`ltlebr_indistinguishable`), yielding:
   - `phiG_not_mem_semLTLEBR`: `L(φ_G) ∉ ⟦LTLEBR⟧` whenever `p₁ ≠ p₂`.
   - **Theorem 3 (`th_futureltlebrvssafetyltl`, `main.tex:1414-1453`)**:
     `⟦LTLEBR⟧ ⊂ ⟦Safety-LTL⟧` for every `[Nonempty AP]` (using `φ_G` for `|AP| ≥ 2` and
     `G(p ∨ X G p)` for `|AP| = 1`).
   - **Corollary 1 (`cor_futureltlebrvsltlebr`, `main.tex:1456-1459`)**:
     `⟦LTLEBR⟧ ⊂ ⟦LTLEBRP⟧` for every `[Nonempty AP]`.

## Main definitions

* `phiG`, `witnessSeq`, `phiGOne`

## Main results

* `rem_phiG_natural`, `rem_values_ijk_membership`
* `counterexample_lem_futureltlebrmapping`, `lem_futureltlebrmapping`
* `counterexample_lem_ltlbpunrec`, `lem_ltlbpunrec`
* `counterexample_lem_canonfutureltlunreac`, `lem_canonfutureltlunreac`
* `ltlebr_indistinguishable`, `phiG_not_mem_semLTLEBR`, `phiGOne_not_mem_semLTLEBR`
* `th_futureltlebrvssafetyltl`, `cor_futureltlebrvsltlebr`
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe u

variable {AP : Type u}

/-! ### Part 1: `φ_G`, Witness Traces `^{i,k}σ^j`, Remark 1, and Remark 2 -/

/-- The separating `Safety-LTL` formula `φ_G := G(p₁ ∨ G p₂)` (`main.tex:795`). -/
def phiG (p₁ p₂ : AP) : SafetyLTL AP :=
  .globally (.or (.atom p₁) (.globally (.atom p₂)))

/-- Characterization of `φ_G`: `σ ∈ L(φ_G)` iff no position with `¬p₂` occurs at or after a
position with `¬p₁`. -/
theorem mem_lang_phiG_iff (p₁ p₂ : AP) (σ : ωSequence (Set AP)) :
    σ ∈ (phiG p₁ p₂).lang ↔ ¬ ∃ i j : ℕ, j ≤ i ∧ p₁ ∉ σ j ∧ p₂ ∉ σ i := by
  rw [SafetyLTL.mem_lang_iff, LTLP.models_iff]
  simp only [phiG, SafetyLTL.toLTLP_globally, SafetyLTL.toLTLP_or, SafetyLTL.toLTLP_atom,
    LTLP.sat_globally, LTLP.sat_or, LTLP.sat_atom, Nat.zero_le, forall_true_left]
  constructor
  · rintro h ⟨i, j, hji, hp₁, hp₂⟩
    rcases h j with h1 | h2
    · exact hp₁ h1
    · exact hp₂ (h2 i hji)
  · intro h j
    by_cases hp₁ : p₁ ∈ σ j
    · exact Or.inl hp₁
    · right
      intro i hji
      by_contra hp₂
      exact h ⟨i, j, hji, hp₁, hp₂⟩

/-- **Remark 1 (`rem:phiGnaturallang`, `main.tex:801-810`)**: every model of `φ_G` contains no
pair `j ≤ i` with `σ_j ⊨ ¬p₁` and `σ_i ⊨ ¬p₂`. -/
theorem rem_phiG_natural (p₁ p₂ : AP) (σ : ωSequence (Set AP)) :
    σ ∈ (phiG p₁ p₂).lang → ¬ ∃ i j : ℕ, j ≤ i ∧ p₁ ∉ σ j ∧ p₂ ∉ σ i :=
  (mem_lang_phiG_iff p₁ p₂ σ).1

/-- The witness state sequence `^{i,k}σ^j` (`main.tex:972-983`): `{p₁}` at indices `i` and `k`,
`{p₂}` at index `j`, and `{p₁, p₂}` everywhere else (intended for `i ≠ j` and `k ≠ j`). -/
def witnessSeq (p₁ p₂ : AP) (i j k : ℕ) : ωSequence (Set AP) :=
  ωSequence.mk fun h =>
    if h = i ∨ h = k then {p₁}
    else if h = j then {p₂}
    else {p₁, p₂}

/-- **Remark 2 (`rem:valuesijkmembership`, `main.tex:820-825`)**, positive direction:
if `i < j` and `k < j`, then `^{i,k}σ^j ⊨ φ_G`. -/
theorem rem_values_ijk_membership_pos {p₁ p₂ : AP} {i j k : ℕ} (hij : i < j) (hkj : k < j) :
    witnessSeq p₁ p₂ i j k ∈ (phiG p₁ p₂).lang := by
  rw [mem_lang_phiG_iff]
  rintro ⟨a, b, hba, hp₁, hp₂⟩
  dsimp only [witnessSeq, ωSequence.get_fun] at hp₁ hp₂
  have hbj : b = j := by
    split_ifs at hp₁ with h1 h2
    · exact absurd rfl hp₁
    · exact h2
    · exact absurd (Or.inl rfl) hp₁
  subst hbj
  split_ifs at hp₂ with h1 h2
  · rcases h1 with rfl | rfl <;> omega
  · exact absurd rfl hp₂
  · exact absurd (Or.inr rfl) hp₂

/-- **Remark 2 (`rem:valuesijkmembership`, `main.tex:820-825`)**, negative direction:
under `p₁ ≠ p₂` and the well-definedness conditions `i ≠ j`, `k ≠ j` (`main.tex:972`),
if `j ≤ i` or `j ≤ k`, then `^{i,k}σ^j ⊭ φ_G`. -/
theorem rem_values_ijk_membership_neg {p₁ p₂ : AP} (hne : p₁ ≠ p₂) {i j k : ℕ}
    (hij : i ≠ j) (hkj : k ≠ j) (hge : j ≤ i ∨ j ≤ k) :
    witnessSeq p₁ p₂ i j k ∉ (phiG p₁ p₂).lang := by
  rw [mem_lang_phiG_iff]
  push Not
  have hp₁j : p₁ ∉ witnessSeq p₁ p₂ i j k j := by
    dsimp only [witnessSeq, ωSequence.get_fun]
    have hnot : ¬ (j = i ∨ j = k) := by
      rintro (h | h)
      · exact hij h.symm
      · exact hkj h.symm
    simp [hnot, hne]
  rcases hge with hji | hjk
  · refine ⟨i, j, hji, hp₁j, ?_⟩
    simp [witnessSeq, hne.symm]
  · refine ⟨k, j, hjk, hp₁j, ?_⟩
    simp [witnessSeq, hne.symm]

/-- Combined **Remark 2 (`rem:valuesijkmembership`, `main.tex:820-825`)**. -/
theorem rem_values_ijk_membership {p₁ p₂ : AP} (hne : p₁ ≠ p₂) {i j k : ℕ}
    (hij : i ≠ j) (hkj : k ≠ j) :
    witnessSeq p₁ p₂ i j k ∈ (phiG p₁ p₂).lang ↔ i < j ∧ k < j := by
  constructor
  · intro h
    by_contra hnot
    have hge : j ≤ i ∨ j ≤ k := by omega
    exact rem_values_ijk_membership_neg hne hij hkj hge h
  · rintro ⟨h1, h2⟩
    exact rem_values_ijk_membership_pos h1 h2

/-! ### Part 2: Counterexamples and Sharp Repairs for Lemmas 2, 3, and 4 (`main.tex:1011-1319`) -/

private theorem witnessSeq_window_lt {p₁ p₂ : AP} {d i j k n : ℕ} (hn : n < k) :
    (witnessSeq p₁ p₂ i j k).extract (n - d) (n + 1) =
      (witnessSeq p₁ p₂ i j i).extract (n - d) (n + 1) := by
  apply List.ext_getElem (by simp [ωSequence.length_extract])
  intro t h1 _
  rw [ωSequence.length_extract] at h1
  rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
  dsimp only [witnessSeq, ωSequence.get_fun]
  have htk : n - d + t ≠ k := by omega
  by_cases hti : n - d + t = i <;> simp [hti, htk]

private theorem witnessSeq_window_mid {p₁ p₂ : AP} {d i j k n : ℕ}
    (hi : d ≤ i) (hj : i + d + 1 ≤ j) (hk : j + d + 1 ≤ k) (hn1 : k ≤ n) (hn2 : n ≤ k + d) :
    (witnessSeq p₁ p₂ i j k).extract (n - d) (n + 1) =
      (witnessSeq p₁ p₂ i j i).extract ((n - k + i) - d) ((n - k + i) + 1) := by
  apply List.ext_getElem (by simp only [ωSequence.length_extract]; omega)
  intro t h1 _
  rw [ωSequence.length_extract] at h1
  rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
  dsimp only [witnessSeq, ωSequence.get_fun]
  have h1ni : n - d + t ≠ i := by omega
  have h1nj : n - d + t ≠ j := by omega
  have h2nj : n - k + i - d + t ≠ j := by omega
  have hiff : n - d + t = k ↔ n - k + i - d + t = i := by omega
  by_cases htk : n - d + t = k
  · have hti : n - k + i - d + t = i := hiff.1 htk
    simp [htk, hti]
  · have hti : n - k + i - d + t ≠ i := fun h => htk (hiff.2 h)
    simp [h1ni, htk, h1nj, hti, h2nj]

private theorem witnessSeq_window_gt {p₁ p₂ : AP} {d i j k n m : ℕ}
    (hij : i < j) (hjk : j < k) (hn : k + d < n) (hm : j + d < m) :
    (witnessSeq p₁ p₂ i j k).extract (n - d) (n + 1) =
      (witnessSeq p₁ p₂ i j i).extract (m - d) (m + 1) := by
  apply List.ext_getElem (by simp only [ωSequence.length_extract]; omega)
  intro t h1 _
  rw [ωSequence.length_extract] at h1
  rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
  dsimp only [witnessSeq, ωSequence.get_fun]
  have h1a : n - d + t ≠ i := by omega
  have h1b : n - d + t ≠ k := by omega
  have h1c : n - d + t ≠ j := by omega
  have h2a : m - d + t ≠ i := by omega
  have h2b : m - d + t ≠ j := by omega
  simp [h1a, h1b, h1c, h2a, h2b]

/-- **Public counterexample to the literal bounds of Lemma 2 (`lem:futureltlebrmapping`,
`main.tex:1011-1028`)**: at `d = 1, i = 1, j = 2, k = 3` (which satisfy `d ≤ i`, `i + d ≤ j`,
`j + d ≤ k`), the `2`-state window `[{p₂}, {p₁}]` ending at `n' = 3` in `^{1,3}σ^2` never occurs
in `^{1,1}σ^2`. -/
theorem counterexample_lem_futureltlebrmapping {p₁ p₂ : AP} (hne : p₁ ≠ p₂) :
    let d := 1
    let i := 1
    let j := 2
    let k := 3
    (d ≤ i ∧ i + d ≤ j ∧ j + d ≤ k ∧ i ≠ j ∧ k ≠ j) ∧
      ∃ n' : ℕ, ∀ n : ℕ,
        (witnessSeq p₁ p₂ i j k).extract (n' - d) (n' + 1) ≠
          (witnessSeq p₁ p₂ i j i).extract (n - d) (n + 1) := by
  refine ⟨by omega, 3, fun n heq => ?_⟩
  change (witnessSeq p₁ p₂ 1 2 3).extract 2 4 =
    (witnessSeq p₁ p₂ 1 2 1).extract (n - 1) (n + 1) at heq
  have hlen := congrArg List.length heq
  simp only [ωSequence.length_extract] at hlen
  have hn : 1 ≤ n := by omega
  have hlenL : ((witnessSeq p₁ p₂ 1 2 3).extract 2 4).length = 2 := by
    rw [ωSequence.length_extract]
  have hlenR : ((witnessSeq p₁ p₂ 1 2 1).extract (n - 1) (n + 1)).length = 2 := by
    rw [ωSequence.length_extract]; omega
  have h1 := congrArg (fun l => l[1]?) heq
  have h0 := congrArg (fun l => l[0]?) heq
  rw [List.getElem?_eq_getElem (by omega : 1 < _),
    List.getElem?_eq_getElem (by omega : 1 < _),
    ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)] at h1
  rw [List.getElem?_eq_getElem (by omega : 0 < _),
    List.getElem?_eq_getElem (by omega : 0 < _),
    ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)] at h0
  simp only [Option.some.injEq] at h1 h0
  have hn_eq : n - 1 + 1 = n := by omega
  rw [hn_eq] at h1
  have h1L : (witnessSeq p₁ p₂ 1 2 3) (2 + 1) = {p₁} := by simp [witnessSeq]
  have h0L : (witnessSeq p₁ p₂ 1 2 3) (2 + 0) = {p₂} := by simp [witnessSeq]
  rw [h1L] at h1
  rw [h0L] at h0
  have hn1 : n = 1 := by
    dsimp only [witnessSeq, ωSequence.get_fun] at h1
    simp only [or_self] at h1
    split_ifs at h1 with ha hb
    · exact ha
    · have : p₁ ∈ ({p₂} : Set AP) := h1 ▸ Set.mem_singleton p₁
      exact absurd (Set.mem_singleton_iff.1 this) hne
    · have : p₂ ∈ ({p₁} : Set AP) := h1.symm ▸ Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂)
      exact absurd (Set.mem_singleton_iff.1 this) hne.symm
  subst hn1
  have h0R : (witnessSeq p₁ p₂ 1 2 1) (1 - 1 + 0) = {p₁, p₂} := by simp [witnessSeq]
  rw [h0R] at h0
  have : p₁ ∈ ({p₂} : Set AP) := h0.symm ▸ Set.mem_insert p₁ {p₂}
  exact hne (Set.mem_singleton_iff.1 this)

/-- **Case 1 sharp repair of Lemma 2 (`lem:futureltlebrmapping`, `main.tex:1011-1028`)**:
for every `d : ℕ` and all `i ≥ d`, `j ≥ i + d + 1`, `k ≥ j + d + 1`, `^{i,k}σ^j` and `^{i,i}σ^j`
have the exact same set of inclusive `d`-windows `σ_{[n-d, n]}`. -/
theorem lem_futureltlebrmapping (p₁ p₂ : AP) {d i j k : ℕ}
    (hi : d ≤ i) (hj : i + d + 1 ≤ j) (hk : j + d + 1 ≤ k) :
    (∀ n' : ℕ, ∃ n : ℕ,
      (witnessSeq p₁ p₂ i j k).extract (n' - d) (n' + 1) =
        (witnessSeq p₁ p₂ i j i).extract (n - d) (n + 1)) ∧
    (∀ n : ℕ, ∃ n' : ℕ,
      (witnessSeq p₁ p₂ i j i).extract (n - d) (n + 1) =
        (witnessSeq p₁ p₂ i j k).extract (n' - d) (n' + 1)) := by
  constructor
  · intro n'
    by_cases h1 : n' < k
    · exact ⟨n', witnessSeq_window_lt h1⟩
    · by_cases h2 : n' ≤ k + d
      · exact ⟨n' - k + i, witnessSeq_window_mid hi hj hk (by omega) h2⟩
      · exact ⟨n', witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega)⟩
  · intro n
    by_cases h1 : n < k
    · exact ⟨n, (witnessSeq_window_lt h1).symm⟩
    · exact ⟨n + d + 1, (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega)).symm⟩

/-- **Public counterexample to the literal bounds of Lemma 3 (`lem:ltlbpunrec`,
`main.tex:1108-1121`)**: at `d = 1, i = 1, j = 2, k = 3`, the depth-`1` bounded-past release
formula `⊥ R ¬(¬p₂ ∧ Y(¬p₁))` holds on `^{1,1}σ^2` and fails on `^{1,3}σ^2`. -/
theorem counterexample_lem_ltlbpunrec {p₁ p₂ : AP} (hne : p₁ ≠ p₂) :
    ∃ α β : LTLBP AP,
      let d := max α.depth β.depth
      d = 1 ∧
        let i := 1
        let j := 2
        let k := 3
        (d ≤ i ∧ i + d ≤ j ∧ j + d ≤ k) ∧
          LTLP.models (witnessSeq p₁ p₂ i j i) (.release α.toLTLP β.toLTLP) ∧
          ¬ LTLP.models (witnessSeq p₁ p₂ i j k) (.release α.toLTLP β.toLTLP) := by
  let α : LTLBP AP := .not (.or (.atom p₁) (.not (.atom p₁)))
  let β : LTLBP AP := .not (.and (.not (.atom p₂)) (.yesterday (.not (.atom p₁))))
  have hd : max α.depth β.depth = 1 := by simp [α, β]
  refine ⟨α, β, hd, by omega, ?_, ?_⟩
  · rw [LTLP.models_iff, LTLP.sat_release]
    left
    intro n _
    simp only [β, LTLBP.toLTLP_not, LTLBP.toLTLP_and, LTLBP.toLTLP_yesterday, LTLBP.toLTLP_atom,
      LTLP.sat_not, LTLP.sat_and, LTLP.sat_yesterday, LTLP.sat_atom]
    rintro ⟨hp₂, _, hp₁⟩
    dsimp only [witnessSeq, ωSequence.get_fun] at hp₂ hp₁
    have hn1 : n = 1 := by
      split_ifs at hp₂ with h1 h2
      · rcases h1 with rfl | rfl <;> rfl
      · exact absurd rfl hp₂
      · exact absurd (Or.inr rfl) hp₂
    subst hn1
    simp only [Nat.sub_self, show ¬ ((0 : ℕ) = 1 ∨ (0 : ℕ) = 1) by omega, ↓reduceIte,
      show (0 : ℕ) ≠ 2 by omega] at hp₁
    exact hp₁ (Or.inl rfl)
  · rw [LTLP.models_iff, LTLP.sat_release]
    rintro (hG | ⟨n, _, hαn, _⟩)
    · have h3 := hG 3 (Nat.zero_le 3)
      simp only [β, LTLBP.toLTLP_not, LTLBP.toLTLP_and, LTLBP.toLTLP_yesterday, LTLBP.toLTLP_atom,
        LTLP.sat_not, LTLP.sat_and, LTLP.sat_yesterday, LTLP.sat_atom] at h3
      apply h3
      refine ⟨?_, by omega, ?_⟩
      · simp [witnessSeq, hne.symm]
      · simp [witnessSeq, hne]
    · simp [α, LTLBP.toLTLP_not, LTLBP.toLTLP_or, LTLBP.toLTLP_atom, LTLP.sat_or, em] at hαn

/-- Sharp Lemma 3 generalized to an arbitrary starting time `r` (`r + d ≤ i`, `i + d + 1 ≤ j`,
`j + d + 1 ≤ k`), directly supporting Lemma 4 without trace truncation. -/
theorem lem_ltlbpunrec_at (p₁ p₂ : AP) (α β : LTLBP AP) {r d i j k : ℕ}
    (hd : max α.depth β.depth ≤ d) (hi : r + d ≤ i) (hj : i + d + 1 ≤ j) (hk : j + d + 1 ≤ k) :
    LTLP.sat (witnessSeq p₁ p₂ i j i) r (.release α.toLTLP β.toLTLP) ↔
      LTLP.sat (witnessSeq p₁ p₂ i j k) r (.release α.toLTLP β.toLTLP) := by
  have hdα : α.depth ≤ d := le_trans (le_max_left _ _) hd
  have hdβ : β.depth ≤ d := le_trans (le_max_right _ _) hd
  have hi0 : d ≤ i := by omega
  simp only [LTLP.sat_release]
  constructor
  · rintro (hG | ⟨n, hrn, hαn, hβ⟩)
    · left
      intro n' hrn'
      by_cases h1 : n' < k
      · exact (ltlbp_congr_window hdβ (witnessSeq_window_lt h1)).2 (hG n' hrn')
      · by_cases h2 : n' ≤ k + d
        · exact (ltlbp_congr_window hdβ (witnessSeq_window_mid hi0 hj hk (by omega) h2)).2
            (hG (n' - k + i) (by omega))
        · exact (ltlbp_congr_window hdβ
            (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).2 (hG n' hrn')
    · right
      by_cases h1 : n < k
      · refine ⟨n, hrn, (ltlbp_congr_window hdα (witnessSeq_window_lt h1)).2 hαn,
          fun m hm1 hm2 => ?_⟩
        exact (ltlbp_congr_window hdβ (witnessSeq_window_lt (by omega))).2 (hβ m hm1 hm2)
      · refine ⟨k + d + 1, by omega, ?_, fun m hm1 hm2 => ?_⟩
        · exact (ltlbp_congr_window hdα
            (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).2 hαn
        · by_cases hm_k : m < k
          · exact (ltlbp_congr_window hdβ (witnessSeq_window_lt hm_k)).2 (hβ m hm1 (by omega))
          · by_cases hm_kd : m ≤ k + d
            · exact (ltlbp_congr_window hdβ (witnessSeq_window_mid hi0 hj hk (by omega) hm_kd)).2
                (hβ (m - k + i) (by omega) (by omega))
            · exact (ltlbp_congr_window hdβ
                (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).2
                (hβ n hrn le_rfl)
  · rintro (hG | ⟨n, hrn, hαn, hβ⟩)
    · left
      intro n hrn
      by_cases h1 : n < k
      · exact (ltlbp_congr_window hdβ (witnessSeq_window_lt h1)).1 (hG n hrn)
      · exact (ltlbp_congr_window hdβ
          (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).1
          (hG (n + d + 1) (by omega))
    · right
      by_cases h1 : n < k
      · refine ⟨n, hrn, (ltlbp_congr_window hdα (witnessSeq_window_lt h1)).1 hαn,
          fun m hm1 hm2 => ?_⟩
        exact (ltlbp_congr_window hdβ (witnessSeq_window_lt (by omega))).1 (hβ m hm1 hm2)
      · by_cases h2 : n ≤ k + d
        · refine ⟨n - k + i, by omega,
            (ltlbp_congr_window hdα (witnessSeq_window_mid hi0 hj hk (by omega) h2)).1 hαn,
            fun m hm1 hm2 => ?_⟩
          exact (ltlbp_congr_window hdβ (witnessSeq_window_lt (by omega))).1 (hβ m hm1 (by omega))
        · refine ⟨n, hrn,
            (ltlbp_congr_window hdα
              (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).1 hαn,
            fun m hm1 hm2 => ?_⟩
          by_cases hm_k : m < k
          · exact (ltlbp_congr_window hdβ (witnessSeq_window_lt hm_k)).1 (hβ m hm1 hm2)
          · exact (ltlbp_congr_window hdβ
              (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).1
              (hβ n hrn le_rfl)

/-- **Case 1 sharp repair of Lemma 3 (`lem:ltlbpunrec`, `main.tex:1108-1121`)**:
for any `α, β : LTLBP AP` with `d = max α.depth β.depth`, `^{i,i}σ^j ⊨ α R β ↔ ^{i,k}σ^j ⊨ α R β`
whenever `i ≥ d`, `j ≥ i + d + 1`, and `k ≥ j + d + 1`. -/
theorem lem_ltlbpunrec (p₁ p₂ : AP) (α β : LTLBP AP) {i j k : ℕ}
    (hi : max α.depth β.depth ≤ i) (hj : i + max α.depth β.depth + 1 ≤ j)
    (hk : j + max α.depth β.depth + 1 ≤ k) :
    LTLP.models (witnessSeq p₁ p₂ i j i) (.release α.toLTLP β.toLTLP) ↔
      LTLP.models (witnessSeq p₁ p₂ i j k) (.release α.toLTLP β.toLTLP) := by
  rw [LTLP.models_iff, LTLP.models_iff]
  exact lem_ltlbpunrec_at p₁ p₂ α β le_rfl (by omega) hj hk

/-- **Public counterexample to the literal bounds of Lemma 4 (`lem:canonfutureltlunreac`,
`main.tex:1307-1319`)**: at `m_ψ = 0, d_ψ = 1, i = 1, j = 2, k = 3`, the `CanLTLEBR` formula
`G(¬(¬p₂ ∧ Y(¬p₁)))` holds on `^{1,1}σ^2` and fails on `^{1,3}σ^2`. -/
theorem counterexample_lem_canonfutureltlunreac {p₁ p₂ : AP} (hne : p₁ ≠ p₂) :
    ∃ ψ : CanLTLEBR AP,
      ψ.nextDepth = 0 ∧ ψ.pastDepth = 1 ∧
        let i := 1
        let j := 2
        let k := 3
        (ψ.nextDepth + ψ.pastDepth ≤ i ∧ i + ψ.pastDepth ≤ j ∧ j + ψ.pastDepth ≤ k) ∧
          witnessSeq p₁ p₂ i j i ∈ ψ.lang ∧
          witnessSeq p₁ p₂ i j k ∉ ψ.lang := by
  let β : LTLBP AP := .not (.and (.not (.atom p₂)) (.yesterday (.not (.atom p₁))))
  let ψ : CanLTLEBR AP := .globally 0 β
  have hm : ψ.nextDepth = 0 := by simp [ψ]
  have hd : ψ.pastDepth = 1 := by simp [ψ, β]
  refine ⟨ψ, hm, hd, by omega, ?_, ?_⟩
  · rw [CanLTLEBR.mem_lang_iff, LTLP.models_iff]
    simp only [ψ, CanLTLEBR.toLTLP_globally, LTLP.sat_nextIter, Nat.zero_add, LTLP.sat_globally,
      β, LTLBP.toLTLP_not, LTLBP.toLTLP_and, LTLBP.toLTLP_yesterday, LTLBP.toLTLP_atom,
      LTLP.sat_not, LTLP.sat_and, LTLP.sat_yesterday, LTLP.sat_atom]
    rintro n _ ⟨hp₂, _, hp₁⟩
    dsimp only [witnessSeq, ωSequence.get_fun] at hp₂ hp₁
    have hn1 : n = 1 := by
      split_ifs at hp₂ with h1 h2
      · rcases h1 with rfl | rfl <;> rfl
      · exact absurd rfl hp₂
      · exact absurd (Or.inr rfl) hp₂
    subst hn1
    simp only [Nat.sub_self, show ¬ ((0 : ℕ) = 1 ∨ (0 : ℕ) = 1) by omega, ↓reduceIte,
      show (0 : ℕ) ≠ 2 by omega] at hp₁
    exact hp₁ (Or.inl rfl)
  · rw [CanLTLEBR.mem_lang_iff, LTLP.models_iff]
    simp only [ψ, CanLTLEBR.toLTLP_globally, LTLP.sat_nextIter, Nat.zero_add, LTLP.sat_globally,
      β, LTLBP.toLTLP_not, LTLBP.toLTLP_and, LTLBP.toLTLP_yesterday, LTLBP.toLTLP_atom,
      LTLP.sat_not, LTLP.sat_and, LTLP.sat_yesterday, LTLP.sat_atom]
    intro h
    apply h 3 (Nat.zero_le 3)
    refine ⟨?_, by omega, ?_⟩
    · simp [witnessSeq, hne.symm]
    · simp [witnessSeq, hne]

/-- **Case 1 sharp repair of Lemma 4 (`lem:canonfutureltlunreac`, `main.tex:1307-1319`)**:
for every `ψ : CanLTLEBR AP`, `^{i,i}σ^j ⊨ ψ ↔ ^{i,k}σ^j ⊨ ψ` whenever
`i ≥ ψ.nextDepth + ψ.pastDepth`, `j ≥ i + ψ.pastDepth + 1`, and `k ≥ j + ψ.pastDepth + 1`. -/
theorem lem_canonfutureltlunreac (p₁ p₂ : AP) (ψ : CanLTLEBR AP) {i j k : ℕ}
    (hi : ψ.nextDepth + ψ.pastDepth ≤ i) (hj : i + ψ.pastDepth + 1 ≤ j)
    (hk : j + ψ.pastDepth + 1 ≤ k) :
    witnessSeq p₁ p₂ i j i ∈ ψ.lang ↔ witnessSeq p₁ p₂ i j k ∈ ψ.lang := by
  rw [CanLTLEBR.mem_lang_iff, CanLTLEBR.mem_lang_iff, LTLP.models_iff, LTLP.models_iff]
  induction ψ with
  | past r α =>
    simp only [CanLTLEBR.nextDepth_past, CanLTLEBR.pastDepth_past] at hi hj hk
    simp only [CanLTLEBR.toLTLP_past, LTLP.sat_nextIter, Nat.zero_add]
    exact (ltlbp_congr_window le_rfl (witnessSeq_window_lt (by omega))).symm
  | globally r α =>
    simp only [CanLTLEBR.nextDepth_globally, CanLTLEBR.pastDepth_globally] at hi hj hk
    simp only [CanLTLEBR.toLTLP_globally, LTLP.sat_nextIter, Nat.zero_add, LTLP.sat_globally]
    have hi0 : α.depth ≤ i := by omega
    constructor
    · intro h n' hrn'
      by_cases h1 : n' < k
      · exact (ltlbp_congr_window le_rfl (witnessSeq_window_lt h1)).2 (h n' hrn')
      · by_cases h2 : n' ≤ k + α.depth
        · exact (ltlbp_congr_window le_rfl (witnessSeq_window_mid hi0 hj hk (by omega) h2)).2
            (h (n' - k + i) (by omega))
        · exact (ltlbp_congr_window le_rfl
            (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).2 (h n' hrn')
    · intro h n hrn
      by_cases h1 : n < k
      · exact (ltlbp_congr_window le_rfl (witnessSeq_window_lt h1)).1 (h n hrn)
      · exact (ltlbp_congr_window le_rfl
          (witnessSeq_window_gt (by omega) (by omega) (by omega) (by omega))).1
          (h (n + α.depth + 1) (by omega))
  | release r α β =>
    simp only [CanLTLEBR.nextDepth_release, CanLTLEBR.pastDepth_release] at hi hj hk
    simp only [CanLTLEBR.toLTLP_release, LTLP.sat_nextIter, Nat.zero_add]
    exact lem_ltlbpunrec_at p₁ p₂ α β le_rfl hi hj hk
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [CanLTLEBR.nextDepth_and, CanLTLEBR.pastDepth_and] at hi hj hk
    simp only [CanLTLEBR.toLTLP_and, LTLP.sat_and]
    exact and_congr
      (ih₁ (by omega) (by omega) (by omega))
      (ih₂ (by omega) (by omega) (by omega))
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [CanLTLEBR.nextDepth_or, CanLTLEBR.pastDepth_or] at hi hj hk
    simp only [CanLTLEBR.toLTLP_or, LTLP.sat_or]
    exact or_congr
      (ih₁ (by omega) (by omega) (by omega))
      (ih₂ (by omega) (by omega) (by omega))

/-! ### Part 3: Full-`LTLEBR` Barrier Indistinguishability (`ReleaseChain` & `NestedCanLTLEBR`) -/

private def bfoLook : BoundedFutureOnly AP → ℕ
  | .atom _ => 0
  | .not ψ => bfoLook ψ
  | .or ψ₁ ψ₂ => max (bfoLook ψ₁) (bfoLook ψ₂)
  | .next ψ => 1 + bfoLook ψ
  | .boundedUntil _ b ψ₁ ψ₂ => b + max (bfoLook ψ₁) (bfoLook ψ₂)

private theorem sat_bfo_congr (ψ : BoundedFutureOnly AP) :
    ∀ {σ₁ σ₂ : ωSequence (Set AP)} {t₁ t₂ : ℕ},
      (∀ δ ≤ bfoLook ψ, σ₁ (t₁ + δ) = σ₂ (t₂ + δ)) →
      (LTLP.sat σ₁ t₁ ψ.toLTLP ↔ LTLP.sat σ₂ t₂ ψ.toLTLP) := by
  induction ψ with
  | atom p =>
    intro σ₁ σ₂ t₁ t₂ h
    have h0 := h 0 le_rfl
    simp only [Nat.add_zero] at h0
    simp only [BoundedFutureOnly.toLTLP_atom, LTLP.sat_atom, h0]
  | not ψ ih =>
    intro σ₁ σ₂ t₁ t₂ h
    simp only [BoundedFutureOnly.toLTLP_not, LTLP.sat_not]
    exact not_congr (ih h)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro σ₁ σ₂ t₁ t₂ h
    simp only [BoundedFutureOnly.toLTLP_or, LTLP.sat_or]
    exact or_congr
      (ih₁ fun δ hδ => h δ (le_trans hδ (le_max_left _ _)))
      (ih₂ fun δ hδ => h δ (le_trans hδ (le_max_right _ _)))
  | next ψ ih =>
    intro σ₁ σ₂ t₁ t₂ h
    simp only [BoundedFutureOnly.toLTLP_next, LTLP.sat_next]
    refine ih fun δ hδ => ?_
    have h' := h (1 + δ) (by dsimp only [bfoLook]; omega)
    simpa [Nat.add_assoc] using h'
  | boundedUntil a b ψ₁ ψ₂ ih₁ ih₂ =>
    intro σ₁ σ₂ t₁ t₂ h
    simp only [BoundedFutureOnly.toLTLP_boundedUntil, sat_boundedUntilToLTLP]
    refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun hib => ?_
    refine and_congr ?_ ?_
    · refine ih₂ fun δ hδ => ?_
      have h' := h (i + δ) (by dsimp only [bfoLook]; omega)
      simpa [Nat.add_assoc] using h'
    · refine forall_congr' fun j => imp_congr_right fun hji => ?_
      refine ih₁ fun δ hδ => ?_
      have h' := h (j + δ) (by dsimp only [bfoLook]; omega)
      simpa [Nat.add_assoc] using h'

private def rcBase : ReleaseChain AP → BoundedFutureOnly AP
  | .base β => β
  | .cons _ _ tail => rcBase tail

private def rcShift : ReleaseChain AP → ℕ
  | .base _ => 0
  | .cons _ s tail => s + rcShift tail

private def rcMaxLook : ReleaseChain AP → ℕ
  | .base β => bfoLook β
  | .cons ψ _ tail => max (bfoLook ψ) (rcMaxLook tail)

private theorem bfoLook_rcBase_le (c : ReleaseChain AP) : bfoLook (rcBase c) ≤ rcMaxLook c := by
  induction c with
  | base _ => exact le_rfl
  | cons _ _ _ ih => exact le_trans ih (le_max_right _ _)

private theorem sat_rc_of_globally_base (c : ReleaseChain AP) (σ : ωSequence (Set AP)) :
    ∀ t : ℕ, (∀ u ≥ t + rcShift c, LTLP.sat σ u (rcBase c).toLTLP) →
      LTLP.sat σ t c.toLTLP := by
  induction c with
  | base β =>
    intro t h
    rw [ReleaseChain.toLTLP_base]
    exact h t (by dsimp only [rcShift]; omega)
  | cons ψ s tail ih =>
    intro t h
    rw [ReleaseChain.toLTLP_cons, LTLP.sat_release]
    left
    intro m hm
    rw [LTLP.sat_nextIter]
    refine ih (m + s) fun u hu => h u ?_
    dsimp only [rcShift]
    omega

private theorem sat_rcBase_of_rc (c : ReleaseChain AP) (σ : ωSequence (Set AP)) :
    ∀ t : ℕ, LTLP.sat σ t c.toLTLP → LTLP.sat σ (t + rcShift c) (rcBase c).toLTLP := by
  induction c with
  | base β =>
    intro t h
    simpa [rcShift, rcBase] using h
  | cons ψ s tail ih =>
    intro t h
    rw [ReleaseChain.toLTLP_cons, LTLP.sat_release] at h
    have htail : LTLP.sat σ (t + s) tail.toLTLP := by
      rcases h with hG | ⟨_, htk, _, hβ⟩
      · simpa [LTLP.sat_nextIter] using hG t le_rfl
      · simpa [LTLP.sat_nextIter] using hβ t le_rfl htk
    have hbase := ih (t + s) htail
    simpa [rcShift, rcBase, Nat.add_assoc] using hbase

/-- **Barrier congruence lemma for arbitrary nested release chains**: if `rcBase c` fails at some
barrier position `u₀ ≥ t + rcShift c` in `σ₁`, and `σ₁` agrees with `σ₂` on `[0, u₀ + rcMaxLook c]`,
then `σ₁, t ⊨ c ↔ σ₂, t ⊨ c`. -/
private theorem sat_rc_congr_of_fail (c : ReleaseChain AP) :
    ∀ {σ₁ σ₂ : ωSequence (Set AP)} {t u₀ : ℕ},
      t + rcShift c ≤ u₀ →
      ¬ LTLP.sat σ₁ u₀ (rcBase c).toLTLP →
      (∀ x ≤ u₀ + rcMaxLook c, σ₁ x = σ₂ x) →
      (LTLP.sat σ₁ t c.toLTLP ↔ LTLP.sat σ₂ t c.toLTLP) := by
  induction c with
  | base β =>
    intro σ₁ σ₂ t u₀ htu _ hpref
    simp only [ReleaseChain.toLTLP_base]
    dsimp only [rcShift, rcMaxLook] at htu hpref
    exact sat_bfo_congr β fun δ hδ => hpref (t + δ) (by omega)
  | cons ψ s tail ih =>
    intro σ₁ σ₂ t u₀ htu hfail hpref
    have hfail₂ : ¬ LTLP.sat σ₂ u₀ (rcBase tail).toLTLP := by
      have hbl := bfoLook_rcBase_le tail
      have hiff := sat_bfo_congr (rcBase tail) (σ₁ := σ₁) (σ₂ := σ₂) (t₁ := u₀) (t₂ := u₀)
        (fun δ hδ => hpref (u₀ + δ) (by dsimp only [rcMaxLook]; omega))
      exact fun h => hfail (hiff.2 h)
    have hdir : ∀ {τ₁ τ₂ : ωSequence (Set AP)},
        ¬ LTLP.sat τ₁ u₀ (rcBase tail).toLTLP →
        (∀ x ≤ u₀ + rcMaxLook (ReleaseChain.cons ψ s tail), τ₁ x = τ₂ x) →
        LTLP.sat τ₁ t (ReleaseChain.cons ψ s tail).toLTLP →
        LTLP.sat τ₂ t (ReleaseChain.cons ψ s tail).toLTLP := by
      intro τ₁ τ₂ hf₁ hpr hsat
      set B := u₀ - (s + rcShift tail)
      have hB_ge : t ≤ B := by dsimp only [rcShift] at htu; omega
      have hB_eq : B + s + rcShift tail = u₀ := by dsimp only [rcShift] at htu; omega
      have htail_fail : ¬ LTLP.sat τ₁ (B + s) tail.toLTLP := fun ht =>
        hf₁ (by simpa [hB_eq] using sat_rcBase_of_rc tail τ₁ (B + s) ht)
      rw [ReleaseChain.toLTLP_cons, LTLP.sat_release] at hsat ⊢
      rcases hsat with hG | ⟨v, htv, hψv, hβ⟩
      · exact absurd (by simpa [LTLP.sat_nextIter] using hG B hB_ge) htail_fail
      · have hvB : v < B := by
          by_contra hge
          exact htail_fail (by simpa [LTLP.sat_nextIter] using hβ B hB_ge (by omega))
        right
        refine ⟨v, htv, ?_, fun w htw hwv => ?_⟩
        · exact (sat_bfo_congr ψ fun δ hδ =>
            hpr (v + δ) (by dsimp only [rcMaxLook]; omega)).1 hψv
        · rw [LTLP.sat_nextIter]
          have hw1 : LTLP.sat τ₁ (w + s) tail.toLTLP := by
            simpa [LTLP.sat_nextIter] using hβ w htw hwv
          exact (ih (σ₁ := τ₁) (σ₂ := τ₂) (t := w + s) (u₀ := u₀) (by omega) hf₁
            (fun x hx => hpr x (by dsimp only [rcMaxLook]; omega))).1 hw1
    exact ⟨hdir hfail hpref, hdir hfail₂ (fun x hx => (hpref x hx).symm)⟩

private def nestedRadius : NestedCanLTLEBR AP → ℕ
  | .bounded r ψ => r + bfoLook ψ + 1
  | .globally r ψ => r + bfoLook ψ + 1
  | .chain r c => r + rcShift c + rcMaxLook c + 1
  | .and φ₁ φ₂ => max (nestedRadius φ₁) (nestedRadius φ₂)
  | .or φ₁ φ₂ => max (nestedRadius φ₁) (nestedRadius φ₂)

private theorem witnessSeq_fwd_window_2_to_1 {p₁ p₂ : AP} {r L i j k u : ℕ}
    (hi : r + L < i) (hj : i + L < j) (hk : j + L < k) (hu : r ≤ u) :
    ∃ u' ≥ r, ∀ δ ≤ L, witnessSeq p₁ p₂ i j k (u + δ) = witnessSeq p₁ p₂ i j i (u' + δ) := by
  by_cases h1 : u + L < k
  · refine ⟨u, hu, fun δ hδ => ?_⟩
    dsimp only [witnessSeq, ωSequence.get_fun]
    have hnk : u + δ ≠ k := by omega
    by_cases hni : u + δ = i <;> simp [hni, hnk]
  · by_cases h2 : u ≤ k
    · refine ⟨u - (k - i), by omega, fun δ hδ => ?_⟩
      dsimp only [witnessSeq, ωSequence.get_fun]
      have h1ni : u + δ ≠ i := by omega
      have h1nj : u + δ ≠ j := by omega
      have h2nj : u - (k - i) + δ ≠ j := by omega
      have hiff : u + δ = k ↔ u - (k - i) + δ = i := by omega
      by_cases htk : u + δ = k
      · simp [htk, hiff.1 htk]
      · have hti : u - (k - i) + δ ≠ i := fun h => htk (hiff.2 h)
        simp [h1ni, htk, h1nj, hti, h2nj]
    · refine ⟨r, le_rfl, fun δ hδ => ?_⟩
      dsimp only [witnessSeq, ωSequence.get_fun]
      have h1a : u + δ ≠ i := by omega
      have h1b : u + δ ≠ k := by omega
      have h1c : u + δ ≠ j := by omega
      have h2a : r + δ ≠ i := by omega
      have h2b : r + δ ≠ j := by omega
      simp [h1a, h1b, h1c, h2a, h2b]

private theorem witnessSeq_fwd_window_1_to_2 {p₁ p₂ : AP} {r L i j k u : ℕ}
    (hi : r + L < i) (hj : i + L < j) (hk : j + L < k) (hu : r ≤ u) :
    ∃ u' ≥ r, ∀ δ ≤ L, witnessSeq p₁ p₂ i j i (u + δ) = witnessSeq p₁ p₂ i j k (u' + δ) := by
  by_cases h1 : u + L < k
  · refine ⟨u, hu, fun δ hδ => ?_⟩
    dsimp only [witnessSeq, ωSequence.get_fun]
    have hnk : u + δ ≠ k := by omega
    by_cases hni : u + δ = i <;> simp [hni, hnk]
  · refine ⟨r, le_rfl, fun δ hδ => ?_⟩
    dsimp only [witnessSeq, ωSequence.get_fun]
    have h1a : u + δ ≠ i := by omega
    have h1b : u + δ ≠ j := by omega
    have h2a : r + δ ≠ i := by omega
    have h2b : r + δ ≠ k := by omega
    have h2c : r + δ ≠ j := by omega
    simp [h1a, h1b, h2a, h2b, h2c]

private theorem nestedCan_indistinguishable_witnessSeq (p₁ p₂ : AP) (φ : NestedCanLTLEBR AP)
    {i j k : ℕ} (hi : nestedRadius φ ≤ i) (hj : i + nestedRadius φ ≤ j)
    (hk : j + nestedRadius φ ≤ k) :
    witnessSeq p₁ p₂ i j i ∈ φ.lang ↔ witnessSeq p₁ p₂ i j k ∈ φ.lang := by
  rw [NestedCanLTLEBR.mem_lang_iff, NestedCanLTLEBR.mem_lang_iff,
    LTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff, LTLP.models_iff, LTLP.models_iff]
  induction φ with
  | bounded r ψ =>
    dsimp only [nestedRadius] at hi hj hk
    simp only [NestedCanLTLEBR.toLTLEBR_bounded, LTLEBR.toLTLP_future, FutureOnly.sat_nextIter,
      Nat.zero_add, FutureOnly.toLTLP_bounded]
    refine sat_bfo_congr ψ fun δ hδ => ?_
    dsimp only [witnessSeq, ωSequence.get_fun]
    have hnk : r + δ ≠ k := by omega
    by_cases hni : r + δ = i <;> simp [hni, hnk]
  | globally r ψ =>
    dsimp only [nestedRadius] at hi hj hk
    simp only [NestedCanLTLEBR.toLTLEBR_globally, LTLEBR.toLTLP_future, FutureOnly.sat_nextIter,
      Nat.zero_add, FutureOnly.toLTLP_globally, FutureOnly.toLTLP_bounded, LTLP.sat_globally]
    constructor
    · intro h u hu
      obtain ⟨u', hu', hwin⟩ := witnessSeq_fwd_window_2_to_1 (p₁ := p₁) (p₂ := p₂)
        (r := r) (L := bfoLook ψ) (i := i) (j := j) (k := k) (u := u)
        (by omega) (by omega) (by omega) hu
      exact (sat_bfo_congr ψ hwin).2 (h u' hu')
    · intro h u hu
      obtain ⟨u', hu', hwin⟩ := witnessSeq_fwd_window_1_to_2 (p₁ := p₁) (p₂ := p₂)
        (r := r) (L := bfoLook ψ) (i := i) (j := j) (k := k) (u := u)
        (by omega) (by omega) (by omega) hu
      exact (sat_bfo_congr ψ hwin).2 (h u' hu')
  | chain r c =>
    dsimp only [nestedRadius] at hi hj hk
    simp only [NestedCanLTLEBR.toLTLEBR_chain, LTLEBR.toLTLP_future, FutureOnly.sat_nextIter,
      Nat.zero_add, ReleaseChain.toLTLP_eq]
    by_cases hall : ∀ u ≥ r + rcShift c, LTLP.sat (witnessSeq p₁ p₂ i j i) u (rcBase c).toLTLP
    · have hall₂ : ∀ u ≥ r + rcShift c, LTLP.sat (witnessSeq p₁ p₂ i j k) u (rcBase c).toLTLP := by
        intro u hu
        obtain ⟨u', hu', hwin⟩ := witnessSeq_fwd_window_2_to_1 (p₁ := p₁) (p₂ := p₂)
          (r := r + rcShift c) (L := rcMaxLook c) (i := i) (j := j) (k := k) (u := u)
          (by omega) (by omega) (by omega) hu
        exact (sat_bfo_congr (rcBase c) fun δ hδ =>
          hwin δ (le_trans hδ (bfoLook_rcBase_le c))).2 (hall u' hu')
      exact ⟨fun _ => sat_rc_of_globally_base c _ r hall₂,
        fun _ => sat_rc_of_globally_base c _ r hall⟩
    · push Not at hall
      obtain ⟨u, hu, hfail⟩ := hall
      have ⟨u₀, hu₀_ge, hu₀_le, hfail₀⟩ :
          ∃ u₀, r + rcShift c ≤ u₀ ∧ u₀ ≤ j ∧
            ¬ LTLP.sat (witnessSeq p₁ p₂ i j i) u₀ (rcBase c).toLTLP := by
        by_cases huj : u ≤ j
        · exact ⟨u, hu, huj, hfail⟩
        · refine ⟨r + rcShift c, le_rfl, by omega, fun hsat => hfail ?_⟩
          refine (sat_bfo_congr (rcBase c) fun δ hδ => ?_).1 hsat
          have hbl := bfoLook_rcBase_le c
          dsimp only [witnessSeq, ωSequence.get_fun]
          have h1a : r + rcShift c + δ ≠ i := by omega
          have h1b : r + rcShift c + δ ≠ j := by omega
          have h2a : u + δ ≠ i := by omega
          have h2b : u + δ ≠ j := by omega
          simp [h1a, h1b, h2a, h2b]
      refine sat_rc_congr_of_fail c hu₀_ge hfail₀ fun x hx => ?_
      dsimp only [witnessSeq, ωSequence.get_fun]
      have hxk : x ≠ k := by omega
      by_cases hxi : x = i <;> simp [hxi, hxk]
  | and φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [nestedRadius] at hi hj hk
    simp only [NestedCanLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and, LTLP.sat_and]
    exact and_congr
      (ih₁ (by omega) (by omega) (by omega))
      (ih₂ (by omega) (by omega) (by omega))
  | or φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [nestedRadius] at hi hj hk
    simp only [NestedCanLTLEBR.toLTLEBR_or, LTLEBR.toLTLP_or, LTLP.sat_or]
    exact or_congr
      (ih₁ (by omega) (by omega) (by omega))
      (ih₂ (by omega) (by omega) (by omega))

/-- **Full-`LTLEBR` indistinguishability**: every formula `χ : LTLEBR AP` (including arbitrarily
nested releases) admits a radius `R` such that `^{i,i}σ^j ∈ L(χ) ↔ ^{i,k}σ^j ∈ L(χ)` whenever
`i ≥ R`, `j ≥ i + R`, and `k ≥ j + R`. -/
theorem ltlebr_indistinguishable (p₁ p₂ : AP) (χ : LTLEBR AP) :
    ∃ R : ℕ, ∀ i j k : ℕ, R ≤ i → i + R ≤ j → j + R ≤ k →
      (witnessSeq p₁ p₂ i j i ∈ χ.lang ↔ witnessSeq p₁ p₂ i j k ∈ χ.lang) := by
  refine ⟨nestedRadius χ.toNestedCan, fun i j k hi hj hk => ?_⟩
  rw [← χ.lang_toNestedCan]
  exact nestedCan_indistinguishable_witnessSeq p₁ p₂ χ.toNestedCan hi hj hk

/-- **Undefinability of `φ_G` in full `LTLEBR` (`main.tex:786-787, 1420-1453`)**:
for any two distinct atomic propositions `p₁ ≠ p₂`, `L(φ_G) ∉ ⟦LTLEBR⟧`. -/
theorem phiG_not_mem_semLTLEBR {p₁ p₂ : AP} (hne : p₁ ≠ p₂) :
    (phiG p₁ p₂).lang ∉ semLTLEBR AP := by
  rw [mem_semLTLEBR_iff]
  rintro ⟨χ, hχ⟩
  obtain ⟨R, hR⟩ := ltlebr_indistinguishable p₁ p₂ χ
  let i := R + 1
  let j := i + R + 1
  let k := j + R + 1
  have hind := hR i j k (by omega) (by omega) (by omega)
  rw [← hχ] at hind
  have hyes : witnessSeq p₁ p₂ i j i ∈ (phiG p₁ p₂).lang :=
    rem_values_ijk_membership_pos (by omega) (by omega)
  have hno : witnessSeq p₁ p₂ i j k ∉ (phiG p₁ p₂).lang :=
    rem_values_ijk_membership_neg hne (by omega) (by omega) (Or.inr (by omega))
  exact hno (hind.1 hyes)

/-! ### Part 4: Single-Atom Separation Witness (`|AP| = 1`), Theorem 3, and Corollary 1 -/

/-- Single-atom `Safety-LTL` separating formula `G(p ∨ X G p)` ("`¬p` holds at most once"),
establishing strict separation even over a singleton alphabet `|AP| = 1`. -/
def phiGOne (p : AP) : SafetyLTL AP :=
  .globally (.or (.atom p) (.next (.globally (.atom p))))

private def oneAtomTrace1 (p : AP) (i : ℕ) : ωSequence (Set AP) :=
  ωSequence.mk fun t => if t = i then ∅ else {p}

private def oneAtomTrace2 (p : AP) (i k : ℕ) : ωSequence (Set AP) :=
  ωSequence.mk fun t => if t = i ∨ t = k then ∅ else {p}

private theorem mem_lang_phiGOne_trace1 (p : AP) (i : ℕ) :
    oneAtomTrace1 p i ∈ (phiGOne p).lang := by
  rw [SafetyLTL.mem_lang_iff, LTLP.models_iff]
  simp only [phiGOne, SafetyLTL.toLTLP_globally, SafetyLTL.toLTLP_or, SafetyLTL.toLTLP_next,
    SafetyLTL.toLTLP_atom, LTLP.sat_globally, LTLP.sat_or, LTLP.sat_next, LTLP.sat_atom,
    Nat.zero_le, forall_true_left]
  intro t
  by_cases hti : t = i
  · right
    intro s hs
    dsimp only [oneAtomTrace1, ωSequence.get_fun]
    have hsi : s ≠ i := by omega
    simp [hsi]
  · left
    simp [oneAtomTrace1, hti]

private theorem not_mem_lang_phiGOne_trace2 (p : AP) {i k : ℕ} (hik : i < k) :
    oneAtomTrace2 p i k ∉ (phiGOne p).lang := by
  rw [SafetyLTL.mem_lang_iff, LTLP.models_iff]
  simp only [phiGOne, SafetyLTL.toLTLP_globally, SafetyLTL.toLTLP_or, SafetyLTL.toLTLP_next,
    SafetyLTL.toLTLP_atom, LTLP.sat_globally, LTLP.sat_or, LTLP.sat_next, LTLP.sat_atom,
    Nat.zero_le, forall_true_left]
  intro h
  rcases h i with h1 | h2
  · simp [oneAtomTrace2] at h1
  · have hk := h2 k (by omega)
    simp [oneAtomTrace2] at hk

private theorem oneAtom_fwd_window_2_to_1 {p : AP} {r L i k u : ℕ}
    (hi : r + L < i) (hk : i + L < k) (hu : r ≤ u) :
    ∃ u' ≥ r, ∀ δ ≤ L, oneAtomTrace2 p i k (u + δ) = oneAtomTrace1 p i (u' + δ) := by
  by_cases h1 : u + L < k
  · refine ⟨u, hu, fun δ hδ => ?_⟩
    dsimp only [oneAtomTrace2, oneAtomTrace1, ωSequence.get_fun]
    have hnk : u + δ ≠ k := by omega
    by_cases hni : u + δ = i <;> simp [hni, hnk]
  · by_cases h2 : u ≤ k
    · refine ⟨u - (k - i), by omega, fun δ hδ => ?_⟩
      dsimp only [oneAtomTrace2, oneAtomTrace1, ωSequence.get_fun]
      have h1ni : u + δ ≠ i := by omega
      have hiff : u + δ = k ↔ u - (k - i) + δ = i := by omega
      by_cases htk : u + δ = k
      · simp [htk, hiff.1 htk]
      · have hti : u - (k - i) + δ ≠ i := fun h => htk (hiff.2 h)
        simp [h1ni, htk, hti]
    · refine ⟨r, le_rfl, fun δ hδ => ?_⟩
      dsimp only [oneAtomTrace2, oneAtomTrace1, ωSequence.get_fun]
      have h1a : u + δ ≠ i := by omega
      have h1b : u + δ ≠ k := by omega
      have h2a : r + δ ≠ i := by omega
      simp [h1a, h1b, h2a]

private theorem oneAtom_fwd_window_1_to_2 {p : AP} {r L i k u : ℕ}
    (hi : r + L < i) (hk : i + L < k) (hu : r ≤ u) :
    ∃ u' ≥ r, ∀ δ ≤ L, oneAtomTrace1 p i (u + δ) = oneAtomTrace2 p i k (u' + δ) := by
  by_cases h1 : u + L < k
  · refine ⟨u, hu, fun δ hδ => ?_⟩
    dsimp only [oneAtomTrace1, oneAtomTrace2, ωSequence.get_fun]
    have hnk : u + δ ≠ k := by omega
    by_cases hni : u + δ = i <;> simp [hni, hnk]
  · refine ⟨r, le_rfl, fun δ hδ => ?_⟩
    dsimp only [oneAtomTrace1, oneAtomTrace2, ωSequence.get_fun]
    have h1a : u + δ ≠ i := by omega
    have h2a : r + δ ≠ i := by omega
    have h2b : r + δ ≠ k := by omega
    simp [h1a, h2a, h2b]

private theorem nestedCan_indistinguishable_oneAtom (p : AP) (φ : NestedCanLTLEBR AP)
    {i k : ℕ} (hi : nestedRadius φ ≤ i) (hk : i + nestedRadius φ ≤ k) :
    oneAtomTrace1 p i ∈ φ.lang ↔ oneAtomTrace2 p i k ∈ φ.lang := by
  rw [NestedCanLTLEBR.mem_lang_iff, NestedCanLTLEBR.mem_lang_iff,
    LTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff, LTLP.models_iff, LTLP.models_iff]
  induction φ with
  | bounded r ψ =>
    dsimp only [nestedRadius] at hi hk
    simp only [NestedCanLTLEBR.toLTLEBR_bounded, LTLEBR.toLTLP_future, FutureOnly.sat_nextIter,
      Nat.zero_add, FutureOnly.toLTLP_bounded]
    refine sat_bfo_congr ψ fun δ hδ => ?_
    dsimp only [oneAtomTrace1, oneAtomTrace2, ωSequence.get_fun]
    have hnk : r + δ ≠ k := by omega
    by_cases hni : r + δ = i <;> simp [hni, hnk]
  | globally r ψ =>
    dsimp only [nestedRadius] at hi hk
    simp only [NestedCanLTLEBR.toLTLEBR_globally, LTLEBR.toLTLP_future, FutureOnly.sat_nextIter,
      Nat.zero_add, FutureOnly.toLTLP_globally, FutureOnly.toLTLP_bounded, LTLP.sat_globally]
    constructor
    · intro h u hu
      obtain ⟨u', hu', hwin⟩ := oneAtom_fwd_window_2_to_1 (p := p) (r := r) (L := bfoLook ψ)
        (i := i) (k := k) (u := u) (by omega) (by omega) hu
      exact (sat_bfo_congr ψ hwin).2 (h u' hu')
    · intro h u hu
      obtain ⟨u', hu', hwin⟩ := oneAtom_fwd_window_1_to_2 (p := p) (r := r) (L := bfoLook ψ)
        (i := i) (k := k) (u := u) (by omega) (by omega) hu
      exact (sat_bfo_congr ψ hwin).2 (h u' hu')
  | chain r c =>
    dsimp only [nestedRadius] at hi hk
    simp only [NestedCanLTLEBR.toLTLEBR_chain, LTLEBR.toLTLP_future, FutureOnly.sat_nextIter,
      Nat.zero_add, ReleaseChain.toLTLP_eq]
    by_cases hall : ∀ u ≥ r + rcShift c, LTLP.sat (oneAtomTrace1 p i) u (rcBase c).toLTLP
    · have hall₂ : ∀ u ≥ r + rcShift c, LTLP.sat (oneAtomTrace2 p i k) u (rcBase c).toLTLP := by
        intro u hu
        obtain ⟨u', hu', hwin⟩ := oneAtom_fwd_window_2_to_1 (p := p) (r := r + rcShift c)
          (L := rcMaxLook c) (i := i) (k := k) (u := u) (by omega) (by omega) hu
        exact (sat_bfo_congr (rcBase c) fun δ hδ =>
          hwin δ (le_trans hδ (bfoLook_rcBase_le c))).2 (hall u' hu')
      exact ⟨fun _ => sat_rc_of_globally_base c _ r hall₂,
        fun _ => sat_rc_of_globally_base c _ r hall⟩
    · push Not at hall
      obtain ⟨u, hu, hfail⟩ := hall
      have ⟨u₀, hu₀_ge, hu₀_le, hfail₀⟩ :
          ∃ u₀, r + rcShift c ≤ u₀ ∧ u₀ ≤ i ∧
            ¬ LTLP.sat (oneAtomTrace1 p i) u₀ (rcBase c).toLTLP := by
        by_cases hui : u ≤ i
        · exact ⟨u, hu, hui, hfail⟩
        · refine ⟨r + rcShift c, le_rfl, by omega, fun hsat => hfail ?_⟩
          refine (sat_bfo_congr (rcBase c) fun δ hδ => ?_).1 hsat
          have hbl := bfoLook_rcBase_le c
          dsimp only [oneAtomTrace1, ωSequence.get_fun]
          have h1a : r + rcShift c + δ ≠ i := by omega
          have h2a : u + δ ≠ i := by omega
          simp [h1a, h2a]
      refine sat_rc_congr_of_fail c hu₀_ge hfail₀ fun x hx => ?_
      dsimp only [oneAtomTrace1, oneAtomTrace2, ωSequence.get_fun]
      have hxk : x ≠ k := by omega
      by_cases hxi : x = i <;> simp [hxi, hxk]
  | and φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [nestedRadius] at hi hk
    simp only [NestedCanLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and, LTLP.sat_and]
    exact and_congr (ih₁ (by omega) (by omega)) (ih₂ (by omega) (by omega))
  | or φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [nestedRadius] at hi hk
    simp only [NestedCanLTLEBR.toLTLEBR_or, LTLEBR.toLTLP_or, LTLP.sat_or]
    exact or_congr (ih₁ (by omega) (by omega)) (ih₂ (by omega) (by omega))

/-- For any atomic proposition `p`, `L(G(p ∨ X G p)) ∉ ⟦LTLEBR⟧`. -/
theorem phiGOne_not_mem_semLTLEBR (p : AP) : (phiGOne p).lang ∉ semLTLEBR AP := by
  rw [mem_semLTLEBR_iff]
  rintro ⟨χ, hχ⟩
  let R := nestedRadius χ.toNestedCan
  let i := R + 1
  let k := i + R + 1
  have hind := nestedCan_indistinguishable_oneAtom p χ.toNestedCan (i := i) (k := k)
    (by omega) (by omega)
  rw [χ.lang_toNestedCan, ← hχ] at hind
  exact not_mem_lang_phiGOne_trace2 p (by omega) (hind.1 (mem_lang_phiGOne_trace1 p i))

/-- **Theorem 3 (`th:futureltlebrvssafetyltl`, `main.tex:1414-1453`)**:
`⟦LTLEBR⟧ ⊂ ⟦Safety-LTL⟧` for every nonempty set of atomic propositions `AP` (using `φ_G`
when `|AP| ≥ 2` and `G(p ∨ X G p)` when `|AP| = 1`). -/
theorem th_futureltlebrvssafetyltl [Nonempty AP] :
    semLTLEBR AP ⊂ semSafetyLTL AP := by
  refine ⟨semLTLEBR_subset_semSafetyLTL, fun hsub => ?_⟩
  by_cases hnt : Nontrivial AP
  · obtain ⟨p₁, p₂, hne⟩ := hnt
    exact phiG_not_mem_semLTLEBR hne (hsub ((mem_semSafetyLTL_iff _).2 ⟨phiG p₁ p₂, rfl⟩))
  · obtain ⟨p⟩ := ‹Nonempty AP›
    exact phiGOne_not_mem_semLTLEBR p (hsub ((mem_semSafetyLTL_iff _).2 ⟨phiGOne p, rfl⟩))

/-- **Corollary 1 (`cor:futureltlebrvsltlebr`, `main.tex:1456-1459`)**:
`⟦LTLEBR⟧ ⊂ ⟦LTLEBRP⟧` for every nonempty set of atomic propositions `AP`. -/
theorem cor_futureltlebrvsltlebr [Nonempty AP] :
    semLTLEBR AP ⊂ semLTLEBRP AP := by
  rw [semLTLEBRP_eq_semSafetyLTL]
  exact th_futureltlebrvssafetyltl

/-! ### Part 5: Concrete Intended-Domain Non-Vacuity Witnesses (`Fin 2`) -/

/-- Non-degenerate concrete instantiation of all headline expressiveness results on `Fin 2`. -/
theorem witness_expressiveness_fin2 :
    semLTLEBRP (Fin 2) = semSafetyLTL (Fin 2) ∧
    semLTLEBRP (Fin 2) = SafetySF (Set (Fin 2)) ∧
    semLTLEBR (Fin 2) ⊂ semSafetyLTL (Fin 2) ∧
    semLTLEBR (Fin 2) ⊂ semLTLEBRP (Fin 2) ∧
    semLTLEBR (Fin 2) ≠ semCanLTLEBR (Fin 2) ∧
    witnessSeq (0 : Fin 2) 1 1 3 2 ∈ (phiG (0 : Fin 2) 1).lang ∧
    witnessSeq (0 : Fin 2) 1 1 2 3 ∉ (phiG (0 : Fin 2) 1).lang :=
  ⟨semLTLEBRP_eq_semSafetyLTL, semLTLEBRP_eq_safetySF,
    th_futureltlebrvssafetyltl, cor_futureltlebrvsltlebr,
    not_semLTLEBR_eq_semCanLTLEBR,
    rem_values_ijk_membership_pos (by decide) (by decide),
    rem_values_ijk_membership_neg (by decide) (by decide) (by decide) (Or.inr (by decide))⟩

end Papers.arxiv_2109_08319
