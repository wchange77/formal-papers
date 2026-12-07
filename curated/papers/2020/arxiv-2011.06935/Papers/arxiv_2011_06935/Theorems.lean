module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishfaq Hussain, Janibul Bashir,
   "Mathematical Analysis of Path MTU Discovery With New Generation Networks", arXiv:2011.06935
   (v2), https://arxiv.org/abs/2011.06935. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06935.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorems 1--5 on PMTUD Time Wastage (`arXiv:2011.06935v2`, Section V)

This module formalizes Theorems 1, 2, 3, 4, and 5 from Section V of Ishfaq Hussain and Janibul
Bashir, *"Mathematical Analysis of Path MTU Discovery With New Generation Networks"*
(`arXiv:2011.06935v2`), inside `namespace Papers.arxiv_2011_06935`.

## Main declarations

- **Theorem 1 (Section V-A, worst-case total time wastage)**:
  - `theorem_1_sum_formula`: `∑ k ∈ Icc 1 n, singleDropWastage d k = worstCaseWastage n d`.
  - `theorem_1_closed_form`: `worstCaseWastage n d = (n(n + 1)/2)(^p T_d + ^p T'_d) + n T_f`.
  - `theorem_1_worstCasePath`: `networkWastage (worstCasePath n) d = worstCaseWastage n d`.
  - `theorem_1_isMax`: for every path `path : PmtudPath n` and `NonnegDelays d`,
    `networkWastage path d ≤ worstCaseWastage n d`.
- **Theorem 2 (Section V-B, single intermediate node truncation)**:
  - `theorem_2_singleDropPath`: for `1 ≤ n₁ ≤ n`,
    `networkWastage (singleDropPath n n₁ hn₁) d = n₁ (^p T_d + ^p T'_d) + T_f`.
  - `theorem_2_seq`, `theorem_2_cases_1_to_6`: single-drop formula and explicit evaluations for
    `n₁ = 1, 2, 3, 4, 5, 6`.
- **Theorem 3 (Section V-B, general multi-node truncation)**:
  - `theorem_3_formula`: `seqDropWastage d drops = (∑ i, drops i)(^p T_d + ^p T'_d) + a T_f`.
  - `theorem_3_two_nodes`, `theorem_3_multiDropPath`, `theorem_3_anyPath`: 2-node case,
    realization for any `StrictDropSeq n a drops`, and characterization for arbitrary paths.
- **Theorem 4 (Section V-C, equality of minimum and maximum time wastage at `a = n`)**:
  - `strictMono_fin_Icc_eq`: any `StrictDropSeq n n drops` forces `drops i = i.1 + 1`.
  - `theorem_4_formula`, `theorem_4_network`: when `a = n` nodes drop consecutively, total time
    wastage equals `worstCaseWastage n d`.
- **Theorem 5 (Section V-C, lower and upper bounds on total time wastage)**:
  - `theorem_5_seq`, `theorem_5_global_min_max`, `theorem_5_network`: for `a ≥ 1` drops at
    `1 ≤ n_1 < ... < n_a ≤ n` and `NonnegDelays d`,
    `n_1 (^p T_d + ^p T'_d) + T_f ≤ ^p T_w ≤ S_n (^p T_d + ^p T'_d) + n T_f`.

## Source correspondence

- `math.tex` (`arXiv:2011.06935v2`, Section V):
  - Theorem 1 (lines 130--164, Equations (12)--(20)): `theorem_1_sum_formula`,
    `theorem_1_closed_form`, `theorem_1_worstCasePath`, `theorem_1_isMax`.
  - Theorem 2 (lines 195--236, Equations (21)--(29)): `theorem_2_singleDropPath`, `theorem_2_seq`,
    `theorem_2_cases_1_to_6`.
  - Theorem 3 (lines 261--283, Equations (30)--(32)): `theorem_3_formula`,
    `theorem_3_sum_expanded`, `theorem_3_two_nodes`, `theorem_3_multiDropPath`, `theorem_3_anyPath`.
  - Theorem 4 (lines 286--313, Equations (33)--(35)): `strictMono_fin_Icc_eq`,
    `theorem_4_formula`, `theorem_4_network`.
  - Theorem 5 (lines 314--338, Equations (36)--(40)): `theorem_5_seq`, `theorem_5_global_min_max`,
    `theorem_5_network`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for clarified hypotheses (such as
`a ≥ 1` in Theorem 5) and verified discrepancies in Corollaries 1 and 2 and Section VI.
-/

public section

namespace Papers.arxiv_2011_06935

/-! ### 1. Worst-Case Total Time Wastage -/

/-- Summing single-drop time wastage across all intermediate nodes `1, ..., n` yields
`worstCaseWastage n d`. -/
theorem theorem_1_sum_formula (n : ℕ) (d : HopDelays) :
    (∑ k ∈ Finset.Icc 1 n, singleDropWastage d k) = worstCaseWastage n d := by
  simp only [singleDropWastage_eq, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, worstCaseWastage_eq, triangular_eq]
  have hcast : (∑ i ∈ Finset.Icc 1 n, (i : ℝ)) =
      ((∑ k ∈ Finset.Icc 1 n, k : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]

/-- Closed-form polynomial expression for worst-case time wastage:
`(n(n + 1) / 2)(^P T_D + ^P T'_D) + n T_F`. -/
theorem theorem_1_closed_form (n : ℕ) (d : HopDelays) :
    worstCaseWastage n d =
      ((n : ℝ) * ((n : ℝ) + 1) / 2) * (d.fwdDelay + d.icmpDelay) + (n : ℝ) * d.fragDelay := by
  rw [worstCaseWastage_eq, triangular_cast_real]

/-- On `worstCasePath n`, PMTUD drops at all `n` intermediate nodes and incurs time wastage
`worstCaseWastage n d`. -/
theorem theorem_1_worstCasePath (n : ℕ) (d : HopDelays) :
    networkWastage (worstCasePath n) d = worstCaseWastage n d := by
  rw [worstCasePath_eq, networkWastage_dropSetPath]
  have hsum : (∑ m ∈ (Finset.univ : Finset (Fin n)), singleDropWastage d (m.1 + 1)) =
      ∑ k ∈ Finset.Icc 1 n, singleDropWastage d k := by
    refine Finset.sum_nbij (fun m : Fin n => m.1 + 1) ?_ ?_ ?_ ?_
    · intro m _
      simp only [Finset.mem_Icc]
      omega
    · intro m₁ _ m₂ _ h
      dsimp only at h
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.coe_Icc, Set.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro m _
      rfl
  rw [hsum, theorem_1_sum_formula]

private theorem singleDropWastage_nonneg {d : HopDelays} (hd : NonnegDelays d) (k : ℕ) :
    0 ≤ singleDropWastage d k := by
  rw [singleDropWastage_eq]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg k) hd.roundTrip_nonneg) hd.2.2

private theorem listDropWastage_eq_sum_toFinset (d : HopDelays) :
    ∀ l : List ℕ, l.Nodup →
      listDropWastage d l = ∑ k ∈ l.toFinset, singleDropWastage d k
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    have hnot : x ∉ xs.toFinset := by simpa using hnd.1
    rw [listDropWastage_cons, listDropWastage_eq_sum_toFinset d xs hnd.2,
      List.toFinset_cons, Finset.sum_insert hnot]

/-- Under nonnegative hop and fragmentation delays, no `n`-node path configuration incurs more
PMTUD time wastage than `worstCaseWastage n d`. -/
theorem theorem_1_isMax {n : ℕ} (path : PmtudPath n) {d : HopDelays} (hd : NonnegDelays d) :
    networkWastage path d ≤ worstCaseWastage n d := by
  rw [networkWastage_eq]
  have hnd : (pmtudExecute path).Nodup := (pmtudExecute_pairwise path).nodup
  have hlist : listDropWastage d (pmtudExecute path) =
      ∑ k ∈ (pmtudExecute path).toFinset, singleDropWastage d k :=
    listDropWastage_eq_sum_toFinset d (pmtudExecute path) hnd
  rw [hlist, ← theorem_1_sum_formula n d]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [List.mem_toFinset] at hk
    exact Finset.mem_Icc.mpr (pmtudExecute_bounds path k hk)
  · intro k _ _
    exact singleDropWastage_nonneg hd k

/-! ### 2. Single Intermediate Node Truncation -/

/-- When a packet is truncated by a single intermediate node `n₁` (`1 ≤ n₁ ≤ n`) along
`singleDropPath n n₁ hn₁`, the network time wastage equals `n₁ (^P T_D + ^P T'_D) + T_F`. -/
theorem theorem_2_singleDropPath (n n₁ : ℕ) (hn₁ : 1 ≤ n₁ ∧ n₁ ≤ n) (d : HopDelays) :
    networkWastage (singleDropPath n n₁ hn₁) d =
      (n₁ : ℝ) * (d.fwdDelay + d.icmpDelay) + d.fragDelay := by
  rw [networkWastage_eq, pmtudExecute_singleDropPath]
  simp only [listDropWastage_cons, listDropWastage_nil, singleDropWastage_eq, add_zero]

/-- For a single drop at node `n₁`, sequence time wastage equals
`n₁ (^P T_D + ^P T'_D) + T_F`. -/
theorem theorem_2_seq (n₁ : ℕ) (d : HopDelays) :
    seqDropWastage d (fun _ : Fin 1 => n₁) =
      (n₁ : ℝ) * (d.fwdDelay + d.icmpDelay) + d.fragDelay := by
  rw [seqDropWastage_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, singleDropWastage_eq]

/-- Explicit single-node time wastage evaluations for intermediate positions
`n₁ = 1, 2, 3, 4, 5, 6`. -/
theorem theorem_2_cases_1_to_6 (d : HopDelays) :
    singleDropWastage d 1 = (d.fwdDelay + d.icmpDelay) + d.fragDelay ∧
    singleDropWastage d 2 = 2 * (d.fwdDelay + d.icmpDelay) + d.fragDelay ∧
    singleDropWastage d 3 = 3 * (d.fwdDelay + d.icmpDelay) + d.fragDelay ∧
    singleDropWastage d 4 = 4 * (d.fwdDelay + d.icmpDelay) + d.fragDelay ∧
    singleDropWastage d 5 = 5 * (d.fwdDelay + d.icmpDelay) + d.fragDelay ∧
    singleDropWastage d 6 = 6 * (d.fwdDelay + d.icmpDelay) + d.fragDelay := by
  simp only [singleDropWastage_eq]
  norm_num

/-! ### 3. Multi-Node Truncation -/

/-- Factored time-wastage formula for `a` drops at positions `drops : Fin a → ℕ`:
`^P T_W = (∑ i, drops i)(^P T_D + ^P T'_D) + a T_F`. -/
theorem theorem_3_formula {a : ℕ} (drops : Fin a → ℕ) (d : HopDelays) :
    seqDropWastage d drops =
      (∑ i : Fin a, (drops i : ℝ)) * (d.fwdDelay + d.icmpDelay) + (a : ℝ) * d.fragDelay := by
  simp only [seqDropWastage_eq, singleDropWastage_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Expanded sum form for `a` drops at positions `drops : Fin a → ℕ`:
`^P T_W = (∑ i, drops i (^P T_D + ^P T'_D)) + a T_F`. -/
theorem theorem_3_sum_expanded {a : ℕ} (drops : Fin a → ℕ) (d : HopDelays) :
    seqDropWastage d drops =
      (∑ i : Fin a, (drops i : ℝ) * (d.fwdDelay + d.icmpDelay)) + (a : ℝ) * d.fragDelay := by
  rw [theorem_3_formula, Finset.sum_mul]

/-- Time wastage for two dropping nodes `n₁, n₂` equals
`(n₁ + n₂)(^P T_D + ^P T'_D) + 2 T_F`. -/
theorem theorem_3_two_nodes (n₁ n₂ : ℕ) (d : HopDelays) :
    listDropWastage d [n₁, n₂] =
      ((n₁ : ℝ) + (n₂ : ℝ)) * (d.fwdDelay + d.icmpDelay) + 2 * d.fragDelay := by
  simp only [listDropWastage_cons, listDropWastage_nil, singleDropWastage_eq]
  ring

/-- For any strictly increasing drop sequence `1 ≤ n_1 < ... < n_a ≤ n`, `multiDropPath` incurs
time wastage `(∑ i, drops i (^P T_D + ^P T'_D)) + a T_F`. -/
theorem theorem_3_multiDropPath {n a : ℕ} (drops : Fin a → ℕ) (hdrops : StrictDropSeq n a drops)
    (d : HopDelays) :
    networkWastage (multiDropPath n a drops hdrops) d =
      (∑ i : Fin a, (drops i : ℝ) * (d.fwdDelay + d.icmpDelay)) + (a : ℝ) * d.fragDelay := by
  rw [networkWastage_eq, pmtudExecute_multiDropPath, listDropWastage_ofFn, theorem_3_sum_expanded]

/-- For any `path : PmtudPath n`, `networkWastage path d` equals the multi-drop sum over
`pmtudExecute path`. -/
theorem theorem_3_anyPath {n : ℕ} (path : PmtudPath n) (d : HopDelays) :
    networkWastage path d =
      (∑ i : Fin (pmtudExecute path).length,
        ((pmtudExecute path)[i] : ℝ) * (d.fwdDelay + d.icmpDelay)) +
        ((pmtudExecute path).length : ℝ) * d.fragDelay := by
  rw [networkWastage_eq, ← theorem_3_sum_expanded, ← listDropWastage_ofFn]
  congr 1
  exact (List.ofFn_getElem (xs := pmtudExecute path)).symm

/-! ### 4. Equality of Minimum and Maximum Time Wastage When All `n` Nodes Drop -/

private theorem strictMono_fin_lower {n : ℕ} (drops : Fin n → ℕ)
    (h1 : ∀ i : Fin n, 1 ≤ drops i) (hmono : StrictMono drops) :
    ∀ k : ℕ, (hk : k < n) → k + 1 ≤ drops ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact h1 ⟨0, hk⟩
  | succ m ih =>
    intro hm
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hih := ih hm'
    have hlt : drops ⟨m, hm'⟩ < drops ⟨m + 1, hm⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    omega

private theorem strictMono_fin_upper_gap {n : ℕ} (drops : Fin n → ℕ)
    (hn : ∀ i : Fin n, drops i ≤ n) (hmono : StrictMono drops) :
    ∀ d k : ℕ, (hk : k < n) → k + d = n - 1 → drops ⟨k, hk⟩ + d ≤ n := by
  intro d
  induction d with
  | zero =>
    intro k hk _
    simpa using hn ⟨k, hk⟩
  | succ m ih =>
    intro k hk hsum
    have hk1 : k + 1 < n := by omega
    have hih := ih (k + 1) hk1 (by omega)
    have hlt : drops ⟨k, hk⟩ < drops ⟨k + 1, hk1⟩ :=
      hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

/-- Any strictly increasing sequence `1 ≤ n_1 < n_2 < ... < n_n ≤ n` of length `n` in
`{1, ..., n}` satisfies `n_i = i + 1` for every `i : Fin n`. -/
theorem strictMono_fin_Icc_eq {n : ℕ} (drops : Fin n → ℕ) (hdrops : StrictDropSeq n n drops) :
    ∀ i : Fin n, drops i = i.1 + 1 := by
  rintro ⟨i, hi⟩
  have hlo : i + 1 ≤ drops ⟨i, hi⟩ :=
    strictMono_fin_lower drops (fun j => (hdrops.1 j).1) hdrops.2 i hi
  have hsub : i + (n - 1 - i) = n - 1 := by omega
  have hhi : drops ⟨i, hi⟩ + (n - 1 - i) ≤ n :=
    strictMono_fin_upper_gap drops (fun j => (hdrops.1 j).2) hdrops.2 (n - 1 - i) i hi hsub
  dsimp only
  omega

/-- When all `n` intermediate nodes drop the packet consecutively (`1 ≤ n_1 < ... < n_n ≤ n`),
sequence time wastage equals `worstCaseWastage n d`. -/
theorem theorem_4_formula {n : ℕ} (drops : Fin n → ℕ) (hdrops : StrictDropSeq n n drops)
    (d : HopDelays) :
    seqDropWastage d drops = worstCaseWastage n d := by
  have hcongr : drops = fun i : Fin n => i.1 + 1 := funext (strictMono_fin_Icc_eq drops hdrops)
  rw [hcongr, ← listDropWastage_ofFn, ← pmtudExecute_worstCasePath, ← networkWastage_eq,
    theorem_1_worstCasePath]

/-- If a path with `n` intermediate nodes experiences `n` packet drops during PMTUD, its network
time wastage equals `worstCaseWastage n d`. -/
theorem theorem_4_network {n : ℕ} (path : PmtudPath n) (hlen : (pmtudExecute path).length = n)
    (d : HopDelays) :
    networkWastage path d = worstCaseWastage n d := by
  let drops : Fin n → ℕ := fun i => (pmtudExecute path)[i.1]'(by omega)
  have hdrops : StrictDropSeq n n drops := by
    refine ⟨fun i => pmtudExecute_bounds path _ (List.getElem_mem _), fun a b hab => ?_⟩
    exact List.pairwise_iff_getElem.mp (pmtudExecute_pairwise path) a.1 b.1
      (by omega) (by omega) hab
  have hlist : pmtudExecute path = List.ofFn drops := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [drops]
  rw [networkWastage_eq, hlist, listDropWastage_ofFn]
  exact theorem_4_formula drops hdrops d

/-! ### 5. Lower and Upper Bounds on Total Time Wastage -/

/-- For `a ≥ 1` drops at strictly increasing positions `1 ≤ n_1 < ... < n_a ≤ n` and nonnegative
delays, `singleDropWastage d n_1 ≤ seqDropWastage d drops ≤ worstCaseWastage n d`. -/
theorem theorem_5_seq {n a : ℕ} (ha : 0 < a) (drops : Fin a → ℕ)
    (hdrops : StrictDropSeq n a drops) {d : HopDelays} (hd : NonnegDelays d) :
    singleDropWastage d (drops ⟨0, ha⟩) ≤ seqDropWastage d drops ∧
      seqDropWastage d drops ≤ worstCaseWastage n d := by
  have hnet : seqDropWastage d drops = networkWastage (multiDropPath n a drops hdrops) d := by
    rw [networkWastage_eq, pmtudExecute_multiDropPath, listDropWastage_ofFn]
  refine ⟨?_, ?_⟩
  · rw [seqDropWastage_eq]
    exact Finset.single_le_sum (fun i _ => singleDropWastage_nonneg hd (drops i))
      (Finset.mem_univ (⟨0, ha⟩ : Fin a))
  · rw [hnet]
    exact theorem_1_isMax (multiDropPath n a drops hdrops) hd

/-- Global best-case to worst-case sandwich when `a ≥ 1` and delays are nonnegative:
`singleDropWastage d 1 ≤ singleDropWastage d n_1 ≤ seqDropWastage d drops ≤ worstCaseWastage n d`.
-/
theorem theorem_5_global_min_max {n a : ℕ} (ha : 0 < a) (drops : Fin a → ℕ)
    (hdrops : StrictDropSeq n a drops) {d : HopDelays} (hd : NonnegDelays d) :
    singleDropWastage d 1 ≤ singleDropWastage d (drops ⟨0, ha⟩) ∧
      singleDropWastage d (drops ⟨0, ha⟩) ≤ seqDropWastage d drops ∧
      seqDropWastage d drops ≤ worstCaseWastage n d := by
  have h5 := theorem_5_seq ha drops hdrops hd
  refine ⟨?_, h5.1, h5.2⟩
  simp only [singleDropWastage_eq, Nat.cast_one, one_mul, add_le_add_iff_right]
  have h1 : (1 : ℝ) ≤ (drops ⟨0, ha⟩ : ℝ) := by
    exact_mod_cast (hdrops.1 ⟨0, ha⟩).1
  exact le_mul_of_one_le_left hd.roundTrip_nonneg h1

/-- For any path `path : PmtudPath n` experiencing at least one drop (`pmtudExecute path ≠ []`)
under nonnegative delays, `networkWastage path d` lies between the first-drop single wastage and
`worstCaseWastage n d`. -/
theorem theorem_5_network {n : ℕ} (path : PmtudPath n) (hne : pmtudExecute path ≠ [])
    {d : HopDelays} (hd : NonnegDelays d) :
    singleDropWastage d ((pmtudExecute path).head hne) ≤ networkWastage path d ∧
      networkWastage path d ≤ worstCaseWastage n d := by
  have ha : 0 < (pmtudExecute path).length := List.length_pos_of_ne_nil hne
  let drops : Fin (pmtudExecute path).length → ℕ := fun i => (pmtudExecute path)[i]
  have hdrops : StrictDropSeq n (pmtudExecute path).length drops := pmtudExecute_strictDropSeq path
  have hseq : networkWastage path d = seqDropWastage d drops := by
    rw [networkWastage_eq, ← listDropWastage_ofFn]
    congr 1
    exact (List.ofFn_getElem (xs := pmtudExecute path)).symm
  have hhead : (pmtudExecute path).head hne = drops ⟨0, ha⟩ := by
    simp [drops, List.head_eq_getElem]
  rw [hseq, hhead]
  exact theorem_5_seq ha drops hdrops hd

end Papers.arxiv_2011_06935
