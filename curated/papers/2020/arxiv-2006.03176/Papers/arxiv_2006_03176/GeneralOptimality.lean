module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Vaidya, Eric Knorr, Tim Kraska,
   Michael Mitzenmacher, "Partitioned Learned Bloom Filter", arXiv:2006.03176,
   https://arxiv.org/abs/2006.03176. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_03176.DynamicProgramming

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 and Exact Global Optimality Under Monotone Likelihood Ratio

This module formalizes Section 3.3.3 (`main.tex:434–463`) and Appendix C (`main.tex:730–788`,
Algorithm 3 `appendix:alg:sol_gen`) of Vaidya, Knorr, Kraska, and Mitzenmacher,
*Partitioned Learned Bloom Filters* (`arXiv:2006.03176`):

- Repaired Algorithm 3 (`algSolGeneralSpace`, `algSolGeneralPartition`, `algSolGeneralFPR`),
  which enumerates all valid rightmost-region start indices `i ∈ {k - 1, ..., N - 1}` (0-based),
  runs `ThresMaxDivDP` (`dpPartition`) for `k - 1` regions on the prefix `[0, i)`, appends
  the last region `[i, N)`, runs Algorithm 1 (`optimalFPR`), and selects the split minimizing
  backup Bloom filter space.
- Exact `O(N^3 k)` complexity bound (`algSolGeneralWork_le`, `main.tex:741`).
- **Main Theorem (`algSolGeneral_optimal_of_mlr`)**: under monotone nondecreasing likelihood
  ratio `g r₁ / h r₁ ≤ g r₂ / h r₂` for `r₁ ≤ r₂`, Algorithm 3 is **exactly globally optimal**
  for the discrete general optimization problem over ALL `k`-region partitions
  `P : DiscretePartition N k` and ALL general-feasible FPR vectors `f ∈ (0, 1]^k`
  (`main.tex:454–462, 732`).
- **Formalization note & compiling counterexample
  (`algSolGeneral_literal_comparison_counterexample`)**: in Algorithm 3 (`main.tex:761, 774`),
  `MinSpaceUsed` is initialized to `∞` and updated under the reversed condition
  `MinSpaceUsed < SpaceUsed(G_dis, H_dis, t, f)`. Since `∞ < s` is false for every finite real
  `s`, the literal branch never triggers; even with finite initialization, `<` selects the
  strictly suboptimal maximum-space split rather than the minimum-space split.

## Main definitions

- `algSolGeneralCandPartition`, `algSolGeneralCandSpace`: candidate partition and backup space
  for a given rightmost-region boundary `i`.
- `algSolGeneralSpace`, `algSolGeneralPartition`, `algSolGeneralFPR`: repaired Algorithm 3.
- `algSolGeneralWork`: exact DP transition count across all outer iterations of Algorithm 3.

## Main results

- `algSolGeneralWork_le`: `algSolGeneralWork N k ≤ N ^ 3 * k` (`main.tex:741`).
- `algSolGeneral_feasible`: Algorithm 3 produces a general-feasible FPR vector achieving
  exact target FPR `F`.
- `algSolGeneral_optimal_of_mlr`: exact global optimality of Algorithm 3 under monotone
  likelihood ratio (`main.tex:454–462, 732`).
- `algSolGeneral_literal_comparison_counterexample`: counterexample to literal
  `MinSpaceUsed < SpaceUsed` (`main.tex:761, 774`).
-/

public section

namespace Papers.arxiv_2006_03176

open scoped BigOperators

/-! ### Repaired Algorithm 3 (`appendix:alg:sol_gen`, `main.tex:730–788`) -/

/-- Candidate `(k + 1)`-region partition evaluated by Algorithm 3 at rightmost-region start index
`i` (`k ≤ i < N`, `k ≥ 1`): runs `dpPartition` on `[0, i)` for `k` regions and appends `[i, N)`
(`main.tex:770–771`). -/
noncomputable def algSolGeneralCandPartition {N : ℕ} (g h : Fin N → ℝ) (k i : ℕ)
    (hk : 1 ≤ k) (hi1 : k ≤ i) (hi2 : i < N) : DiscretePartition N (k + 1) :=
  (dpPartition g h i k hk hi1).snoc hi2

/-- Optimal constrained backup space achieved by a discrete partition `P : DiscretePartition N k`
when paired with Algorithm 1 (`optimalFPR`). -/
noncomputable def partitionOptSpace {N k : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ)
    (P : DiscretePartition N k) : ℝ :=
  backupSpace S_size c (P.regionSum g) (optimalFPR (P.regionSum g) (P.regionSum h) F)

/-- Candidate backup space evaluated by Algorithm 3 at split `i` (`main.tex:772–774`). -/
noncomputable def algSolGeneralCandSpace {N : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ)
    (k i : ℕ) (hk : 1 ≤ k) (hi1 : k ≤ i) (hi2 : i < N) : ℝ :=
  partitionOptSpace S_size c g h F (algSolGeneralCandPartition g h k i hk hi1 hi2)

/-- Minimum backup space found by repaired Algorithm 3 across all valid rightmost-region start
indices `i ∈ {k - 1, ..., N - 1}` (`main.tex:765–784`, with repaired `<` direction). -/
noncomputable def algSolGeneralSpace {N : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ) :
    (k : ℕ) → 1 ≤ k → k ≤ N → ℝ
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, hkN => partitionOptSpace S_size c g h F (DiscretePartition.single (by omega))
  | k + 2, _, hkN =>
    let I := Finset.Icc (k + 1) (N - 1)
    have hne : I.Nonempty := ⟨k + 1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
    I.inf' hne fun i ↦
      if hi : k + 1 ≤ i ∧ i < N then
        algSolGeneralCandSpace S_size c g h F (k + 1) i (Nat.succ_pos k) hi.1 hi.2
      else
        0

/-- Achievability: Algorithm 3 returns a concrete partition achieving `algSolGeneralSpace`. -/
theorem exists_algSolGeneralPartition {N : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N),
      ∃ P : DiscretePartition N k,
        partitionOptSpace S_size c g h F P = algSolGeneralSpace S_size c g h F k hk hkN
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, hkN => ⟨DiscretePartition.single (by omega), rfl⟩
  | k + 2, _, hkN => by
    let I := Finset.Icc (k + 1) (N - 1)
    have hne : I.Nonempty := ⟨k + 1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
    obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' hne fun i ↦
      if hi : k + 1 ≤ i ∧ i < N then
        algSolGeneralCandSpace S_size c g h F (k + 1) i (Nat.succ_pos k) hi.1 hi.2
      else
        0
    have hi1 : k + 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
    have hi2 : i < N := by have := (Finset.mem_Icc.mp hi_mem).2; omega
    refine ⟨algSolGeneralCandPartition g h (k + 1) i (Nat.succ_pos k) hi1 hi2, ?_⟩
    have hcond : k + 1 ≤ i ∧ i < N := ⟨hi1, hi2⟩
    have hlhs : (if hi : k + 1 ≤ i ∧ i < N then
        algSolGeneralCandSpace S_size c g h F (k + 1) i (Nat.succ_pos k) hi.1 hi.2 else 0) =
        partitionOptSpace S_size c g h F
          (algSolGeneralCandPartition g h (k + 1) i (Nat.succ_pos k) hi1 hi2) := by
      simp only [hcond]
      rfl
    unfold algSolGeneralSpace
    dsimp only
    exact hlhs.symm.trans hi_eq.symm

/-- Partition returned by repaired Algorithm 3 (`main.tex:780–784`). -/
noncomputable def algSolGeneralPartition {N : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) : DiscretePartition N k :=
  Classical.choose (exists_algSolGeneralPartition S_size c g h F k hk hkN)

/-- Per-region FPR vector returned by repaired Algorithm 3 (`main.tex:783–784`). -/
noncomputable def algSolGeneralFPR {N : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) : Fin k → ℝ :=
  let P := algSolGeneralPartition S_size c g h F k hk hkN
  optimalFPR (P.regionSum g) (P.regionSum h) F

/-- The space of `(algSolGeneralPartition, algSolGeneralFPR)` equals `algSolGeneralSpace`. -/
theorem backupSpace_algSolGeneral_eq {N : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    backupSpace S_size c ((algSolGeneralPartition S_size c g h F k hk hkN).regionSum g)
        (algSolGeneralFPR S_size c g h F k hk hkN) =
      algSolGeneralSpace S_size c g h F k hk hkN :=
  Classical.choose_spec (exists_algSolGeneralPartition S_size c g h F k hk hkN)

/-- Every candidate boundary `i ∈ [k, N - 1]` provides an upper bound on `algSolGeneralSpace`. -/
theorem algSolGeneralSpace_le_cand {N : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ)
    (k i : ℕ) (hk : 1 ≤ k) (hi1 : k ≤ i) (hi2 : i < N) :
    algSolGeneralSpace S_size c g h F (k + 1) (by omega) (by omega) ≤
      algSolGeneralCandSpace S_size c g h F k i hk hi1 hi2 := by
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k' =>
    unfold algSolGeneralSpace
    dsimp only
    have hi_mem : i ∈ Finset.Icc (k' + 1) (N - 1) := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
    have hle :
        (Finset.Icc (k' + 1) (N - 1)).inf'
          ⟨k' + 1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
          (fun r ↦ if hr : k' + 1 ≤ r ∧ r < N then
            algSolGeneralCandSpace S_size c g h F (k' + 1) r (Nat.succ_pos k') hr.1 hr.2
          else 0) ≤
        (if hr : k' + 1 ≤ i ∧ i < N then
          algSolGeneralCandSpace S_size c g h F (k' + 1) i (Nat.succ_pos k') hr.1 hr.2
        else 0) := Finset.inf'_le _ hi_mem
    have hcond : k' + 1 ≤ i ∧ i < N := ⟨hi1, hi2⟩
    simp only [hcond] at hle
    exact hle

/-- Algorithm 3 always produces a general-feasible solution achieving exact overall FPR `F`. -/
theorem algSolGeneral_feasible {N k : ℕ} {S_size c F : ℝ} {g h : Fin N → ℝ}
    (hk : 1 ≤ k) (hkN : k ≤ N) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ r, 0 < g r) (hh : ∀ r, 0 < h r)
    (hsumg : ∑ r : Fin N, g r = 1) (hsumh : ∑ r : Fin N, h r = 1) :
    let P := algSolGeneralPartition S_size c g h F k hk hkN
    let f := algSolGeneralFPR S_size c g h F k hk hkN
    IsGeneralFeasible (P.regionSum h) F f ∧ overallFPR (P.regionSum h) f = F := by
  intro P f
  have hPg : ∀ i, 0 < P.regionSum g i := P.regionSum_pos hg
  have hPh : ∀ i, 0 < P.regionSum h i := P.regionSum_pos hh
  have hPg_sum : ∑ i, P.regionSum g i = 1 := by rw [P.sum_regionSum, hsumg]
  have hPh_sum : ∑ i, P.regionSum h i = 1 := by rw [P.sum_regionSum, hsumh]
  obtain ⟨_, _, _, _, hbudget⟩ := optimalFPR_spec hF0 hF1 hPg hPh hPg_sum hPh_sum
  exact ⟨optimalFPR_feasible hF0 hF1 hPg hPh hPg_sum hPh_sum, hbudget⟩

/-- Exact DP transition work across all outer iterations of Algorithm 3 (`main.tex:741`). -/
def algSolGeneralWork (N k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc (k - 1) (N - 1), dpTransitionCount i (k - 1)

/-- `O(N^3 k)` worst-case complexity bound for Algorithm 3 (`main.tex:741`). -/
theorem algSolGeneralWork_le (N k : ℕ) :
    algSolGeneralWork N k ≤ N ^ 3 * k := by
  unfold algSolGeneralWork
  by_cases hN0 : N = 0
  · subst hN0
    have hzero : ∀ i ∈ Finset.Icc (k - 1) (0 - 1), dpTransitionCount i (k - 1) = 0 := by
      intro i hi
      have hi0 : i = 0 := by have := (Finset.mem_Icc.mp hi).2; omega
      subst hi0
      have := dpTransitionCount_le 0 (k - 1)
      omega
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _
  have hterm : ∀ i ∈ Finset.Icc (k - 1) (N - 1), dpTransitionCount i (k - 1) ≤ N ^ 2 * k := by
    intro i hi
    have hiN : i ≤ N := by have := (Finset.mem_Icc.mp hi).2; omega
    calc
      dpTransitionCount i (k - 1) ≤ i ^ 2 * (k - 1) := dpTransitionCount_le i (k - 1)
      _ ≤ N ^ 2 * k := Nat.mul_le_mul (Nat.pow_le_pow_left hiN 2) (Nat.sub_le k 1)
  calc
    ∑ i ∈ Finset.Icc (k - 1) (N - 1), dpTransitionCount i (k - 1) ≤
        ∑ _i ∈ Finset.Icc (k - 1) (N - 1), (N ^ 2 * k) := Finset.sum_le_sum hterm
    _ = (Finset.Icc (k - 1) (N - 1)).card * (N ^ 2 * k) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * (N ^ 2 * k) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [Nat.card_Icc]
      omega
    _ = N ^ 3 * k := by ring

/-! ### Helper Lemmas for Exact Global Optimality Under MLR -/

private theorem finite_discretePartition (N k : ℕ) : Finite (DiscretePartition N k) := by
  refine Finite.of_injective
    (fun P : DiscretePartition N k ↦ fun j : Fin (k + 1) ↦
      (⟨P.cut j, Nat.lt_succ_of_le (P.cut_le j)⟩ : Fin (N + 1))) ?_
  intro P₁ P₂ heq
  ext j
  exact congrArg Fin.val (congrFun heq j)

private theorem exists_global_min_partition {N k : ℕ} (S_size c : ℝ) (g h : Fin N → ℝ) (F : ℝ)
    (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∃ PStar : DiscretePartition N k, ∀ P : DiscretePartition N k,
      partitionOptSpace S_size c g h F PStar ≤ partitionOptSpace S_size c g h F P := by
  have : Finite (DiscretePartition N k) := finite_discretePartition N k
  let _inst : Fintype (DiscretePartition N k) := Fintype.ofFinite (DiscretePartition N k)
  have hne : (Finset.univ : Finset (DiscretePartition N k)).Nonempty :=
    ⟨DiscretePartition.singletonPrefix hk hkN, Finset.mem_univ _⟩
  obtain ⟨PStar, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (partitionOptSpace S_size c g h F) hne
  exact ⟨PStar, fun P ↦ hmin P (Finset.mem_univ P)⟩

/-- Extract the prefix of `P : DiscretePartition N k` consisting of its first `m` regions
(for `1 ≤ m ≤ k`), giving a `DiscretePartition (P.cut ⟨m, _⟩) m`. -/
private def takePrefixPart {N k : ℕ} (P : DiscretePartition N k) (m : ℕ) (hm : m ≤ k) :
    DiscretePartition (P.cut ⟨m, Nat.lt_succ_of_le hm⟩) m where
  cut j := P.cut ⟨j.val, by omega⟩
  cut_zero := P.cut_zero
  cut_last := rfl
  strictMono := fun _ _ hab ↦ P.strictMono hab

private theorem takePrefixPart_regionSumOn_eq {N k : ℕ} (P : DiscretePartition N k)
    (m : ℕ) (hm : m ≤ k) (w : Fin N → ℝ) (j : Fin k) (hj : j.val < m) :
    (takePrefixPart P m hm).regionSumOn w ⟨j.val, hj⟩ = P.regionSum w j := by
  rw [DiscretePartition.regionSumOn_eq, DiscretePartition.regionSum_eq]
  congr 1

/-- Shift a single interior cut `mIdx.castSucc` (`0 < mIdx.val`) of `P : DiscretePartition N k`
left by 1 (from `P.cut mIdx.castSucc` to `P.cut mIdx.castSucc - 1`), given that the preceding
region has length `≥ 2`. -/
private def shiftCutLeft {N k : ℕ} (P : DiscretePartition N k) (mIdx : Fin k)
    (hm0 : 0 < mIdx.val)
    (hlen : P.cut ⟨mIdx.val - 1, by omega⟩ + 1 < P.cut mIdx.castSucc) :
    DiscretePartition N k where
  cut j := if j = mIdx.castSucc then P.cut mIdx.castSucc - 1 else P.cut j
  cut_zero := by
    have hne : (0 : Fin (k + 1)) ≠ mIdx.castSucc := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_castSucc] at this; omega
    simp only [hne, ↓reduceIte, P.cut_zero]
  cut_last := by
    have hne : Fin.last k ≠ mIdx.castSucc := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at this
      have := mIdx.isLt; omega
    simp only [hne, ↓reduceIte, P.cut_last]
  strictMono := by
    intro a b hab
    have hlt_ab : a.val < b.val := hab
    by_cases ha : a = mIdx.castSucc
    · subst ha
      have hb : b ≠ mIdx.castSucc := ne_of_gt hab
      simp only [↓reduceIte, hb]
      have hgt := P.strictMono hab
      omega
    · by_cases hb : b = mIdx.castSucc
      · subst hb
        simp only [ha, ↓reduceIte]
        have hale : a ≤ ⟨mIdx.val - 1, by omega⟩ := by
          change a.val ≤ mIdx.val - 1
          simp only [Fin.val_castSucc] at hlt_ab
          omega
        have hle := P.strictMono.monotone hale
        omega
      · simp only [ha, hb, ↓reduceIte]
        exact P.strictMono hab

/-- Every segment `s : Fin N` lies in a unique region `r : Fin k` of `P : DiscretePartition N k`
(`P.cut r.castSucc ≤ s.val < P.cut r.succ`). -/
private theorem exists_unique_region {N k : ℕ} (P : DiscretePartition N k) (s : Fin N) :
    ∃ r : Fin k, P.cut r.castSucc ≤ s.val ∧ s.val < P.cut r.succ := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 := P.cut_zero
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, P.cut_last] at h1
    exact absurd s.isLt (by omega)
  have hne : (Finset.univ.filter fun r : Fin k ↦ s.val < P.cut r.succ).Nonempty := by
    refine ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
      ext; simp only [Fin.val_succ, Fin.val_last]; omega
    rw [hlast, P.cut_last]
    exact s.isLt
  let r := (Finset.univ.filter fun r : Fin k ↦ s.val < P.cut r.succ).min' hne
  refine ⟨r, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
  by_cases hr0 : r.val = 0
  · have : r.castSucc = 0 := Fin.ext (by simp [hr0])
    rw [this, P.cut_zero]
    exact Nat.zero_le _
  · let q : Fin k := ⟨r.val - 1, by omega⟩
    have hqlt : q < r := by change r.val - 1 < r.val; omega
    have hqnot : q ∉ Finset.univ.filter (fun j : Fin k ↦ s.val < P.cut j.succ) := fun hmem ↦
      not_lt_of_ge (Finset.min'_le _ q hmem) hqlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hqnot
    have hqsucc : q.succ = r.castSucc := Fin.ext (by simp [q]; omega)
    rw [← hqsucc]
    exact hqnot

/-- Region index of segment `s : Fin N` in partition `P : DiscretePartition N k`. -/
private noncomputable def regionIdxOf {N k : ℕ} (P : DiscretePartition N k) (s : Fin N) : Fin k :=
  Classical.choose (exists_unique_region P s)

private theorem regionIdxOf_spec {N k : ℕ} (P : DiscretePartition N k) (s : Fin N) :
    P.cut (regionIdxOf P s).castSucc ≤ s.val ∧ s.val < P.cut (regionIdxOf P s).succ :=
  Classical.choose_spec (exists_unique_region P s)

private theorem regionIdxOf_eq_iff {N k : ℕ} (P : DiscretePartition N k) (s : Fin N) (i : Fin k) :
    regionIdxOf P s = i ↔ P.cut i.castSucc ≤ s.val ∧ s.val < P.cut i.succ := by
  constructor
  · rintro rfl; exact regionIdxOf_spec P s
  · intro hi
    have hr := regionIdxOf_spec P s
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (regionIdxOf P s).succ ≤ i.castSucc := by
        change (regionIdxOf P s).val + 1 ≤ i.val
        have : (regionIdxOf P s).val < i.val := hlt
        omega
      have := P.strictMono.monotone hle
      omega
    · have hle : i.succ ≤ (regionIdxOf P s).castSucc := by
        change i.val + 1 ≤ (regionIdxOf P s).val
        have : i.val < (regionIdxOf P s).val := hgt
        omega
      have := P.strictMono.monotone hle
      omega

/-- Fiberwise expansion: summing `P.regionSum w i * ψ i` over regions `i : Fin k` equals summing
`w s * ψ (regionIdxOf P s)` over individual segments `s : Fin N`. -/
private theorem sum_regionSum_mul {N k : ℕ} (P : DiscretePartition N k)
    (w : Fin N → ℝ) (ψ : Fin k → ℝ) :
    ∑ i : Fin k, P.regionSum w i * ψ i = ∑ s : Fin N, w s * ψ (regionIdxOf P s) := by
  have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin k))) (g := regionIdxOf P)
    (f := fun s ↦ w s * ψ (regionIdxOf P s)) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DiscretePartition.regionSum_eq, intervalSum_eq_sum, Finset.sum_mul]
  have hfilt :
      Finset.univ.filter (fun s : Fin N ↦ P.cut i.castSucc ≤ s.val ∧ s.val < P.cut i.succ) =
      Finset.univ.filter (fun s : Fin N ↦ regionIdxOf P s = i) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, regionIdxOf_eq_iff]
  rw [hfilt]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [(Finset.mem_filter.mp hs).2]

/-- Key Boundary Lemma: at a globally optimal `k`-region partition `PStar` with water-filling
multiplier `αStar`, if region `mIdx` (`0 < mIdx.val`) is capped (`f* mIdx = 1`) and the
preceding region `prev = mIdx - 1` is uncapped (`f* prev < 1`), then the last segment
`cCut - 1` of region `prev` MUST satisfy `αStar * (g (cCut - 1) / h (cCut - 1)) < 1`. -/
private theorem boundary_segment_ratio_lt_of_optimal {N k : ℕ} {S_size c F αStar : ℝ}
    {g h : Fin N → ℝ} (hS : 0 < S_size) (hc : 0 < c) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ r, 0 < g r) (hh : ∀ r, 0 < h r)
    (hsumg : ∑ r : Fin N, g r = 1) (hsumh : ∑ r : Fin N, h r = 1)
    (PStar : DiscretePartition N k)
    (hmin : ∀ P : DiscretePartition N k,
      partitionOptSpace S_size c g h F PStar ≤ partitionOptSpace S_size c g h F P)
    (hα_pos : 0 < αStar)
    (hα_min : ∀ i, optimalFPR (PStar.regionSum g) (PStar.regionSum h) F i =
      min 1 (αStar * (PStar.regionSum g i / PStar.regionSum h i)))
    (hbudget : overallFPR (PStar.regionSum h)
      (optimalFPR (PStar.regionSum g) (PStar.regionSum h) F) = F)
    (mIdx : Fin k) (hm0 : 0 < mIdx.val)
    (hcap : optimalFPR (PStar.regionSum g) (PStar.regionSum h) F mIdx = 1)
    (huncap : optimalFPR (PStar.regionSum g) (PStar.regionSum h) F ⟨mIdx.val - 1, by omega⟩ < 1) :
    let cCut := PStar.cut mIdx.castSucc
    have hcpos : 0 < cCut := by
      have h0 : PStar.cut 0 < PStar.cut mIdx.castSucc :=
        PStar.strictMono (by change 0 < mIdx.val; exact hm0)
      rw [PStar.cut_zero] at h0
      exact h0
    have hclt : cCut - 1 < N := lt_of_lt_of_le (Nat.sub_lt hcpos Nat.one_pos) (PStar.cut_le _)
    αStar * (g ⟨cCut - 1, hclt⟩ / h ⟨cCut - 1, hclt⟩) < 1 := by
  intro cCut hcpos hclt
  by_contra hge
  push Not at hge
  let prev : Fin k := ⟨mIdx.val - 1, by omega⟩
  let gStar := PStar.regionSum g
  let hStar := PStar.regionSum h
  let fStar := optimalFPR gStar hStar F
  let sSeg : Fin N := ⟨cCut - 1, hclt⟩
  let a : ℝ := g sSeg
  let b : ℝ := h sSeg
  have ha_pos : 0 < a := hg sSeg
  have hb_pos : 0 < b := hh sSeg
  have hprev_succ : prev.succ = mIdx.castSucc := Fin.ext (by simp [prev]; omega)
  have hprev_cut_lt : PStar.cut prev.castSucc < cCut := by
    have := PStar.strictMono (Fin.castSucc_lt_succ (i := prev))
    rwa [hprev_succ] at this
  have hprev_len : PStar.cut prev.castSucc + 1 < cCut := by
    by_contra hnot
    have heq_cut : PStar.cut prev.castSucc = cCut - 1 := by omega
    have hcut_eq : PStar.cut mIdx.castSucc = (cCut - 1) + 1 := by omega
    have hg_eq : gStar prev = a := by
      dsimp only [gStar]
      rw [DiscretePartition.regionSum_eq, hprev_succ, heq_cut, hcut_eq]
      exact intervalSum_singleton g hclt
    have hh_eq : hStar prev = b := by
      dsimp only [hStar]
      rw [DiscretePartition.regionSum_eq, hprev_succ, heq_cut, hcut_eq]
      exact intervalSum_singleton h hclt
    have hf1 : fStar prev = 1 := by
      change optimalFPR (PStar.regionSum g) (PStar.regionSum h) F prev = 1
      rw [hα_min prev]
      exact min_eq_left (by rwa [show PStar.regionSum g prev = a from hg_eq,
        show PStar.regionSum h prev = b from hh_eq])
    exact ne_of_lt huncap hf1
  have hprev_cut_cast : PStar.cut ⟨mIdx.val - 1, by omega⟩ + 1 < PStar.cut mIdx.castSucc :=
    hprev_len
  let Pnew := shiftCutLeft PStar mIdx hm0 hprev_cut_cast
  let gNew := Pnew.regionSum g
  let hNew := Pnew.regionSum h
  let fNew := optimalFPR gNew hNew F
  have hgNew_pos : ∀ j, 0 < gNew j := Pnew.regionSum_pos hg
  have hhNew_pos : ∀ j, 0 < hNew j := Pnew.regionSum_pos hh
  have hsum_gNew : ∑ j, gNew j = 1 := by rw [Pnew.sum_regionSum, hsumg]
  have hsum_hNew : ∑ j, hNew j = 1 := by rw [Pnew.sum_regionSum, hsumh]
  obtain ⟨αNew, hαNew_pos, hαNew_min, _, hNew_budget⟩ :=
    optimalFPR_spec hF0 hF1 hgNew_pos hhNew_pos hsum_gNew hsum_hNew
  have hprev_ne_mIdx : prev ≠ mIdx := fun heq ↦ by
    have := congrArg Fin.val heq; simp only [prev] at this; omega
  have hmass_eq : ∀ w : Fin N → ℝ,
      Pnew.regionSum w prev + w sSeg = PStar.regionSum w prev ∧
      Pnew.regionSum w mIdx = PStar.regionSum w mIdx + w sSeg ∧
      ∀ j : Fin k, j ≠ prev → j ≠ mIdx → Pnew.regionSum w j = PStar.regionSum w j := by
    intro w
    refine ⟨?_, ?_, ?_⟩
    · rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq]
      have h1 : Pnew.cut prev.castSucc = PStar.cut prev.castSucc := by
        unfold Pnew shiftCutLeft
        have hne : prev.castSucc ≠ mIdx.castSucc := fun h ↦ hprev_ne_mIdx (Fin.castSucc_inj.mp h)
        simp only [hne, ↓reduceIte]
      have h2 : Pnew.cut prev.succ = cCut - 1 := by
        unfold Pnew shiftCutLeft
        simp only [hprev_succ, ↓reduceIte]
        rfl
      rw [h1, h2, hprev_succ, ← intervalSum_singleton w hclt,
        intervalSum_add w (by omega) (by omega), show cCut - 1 + 1 = cCut by omega]
    · rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq]
      have h1 : Pnew.cut mIdx.castSucc = cCut - 1 := by
        unfold Pnew shiftCutLeft
        simp only [↓reduceIte]
        rfl
      have h2 : Pnew.cut mIdx.succ = PStar.cut mIdx.succ := by
        unfold Pnew shiftCutLeft
        have hne : mIdx.succ ≠ mIdx.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
        simp only [hne, ↓reduceIte]
      have hle_succ : (cCut - 1) + 1 ≤ PStar.cut mIdx.succ := by
        have := PStar.strictMono (Fin.castSucc_lt_succ (i := mIdx))
        change cCut < PStar.cut mIdx.succ at this
        omega
      have hcut_eq : PStar.cut mIdx.castSucc = (cCut - 1) + 1 := by omega
      rw [h1, h2, hcut_eq, ← intervalSum_singleton w hclt, add_comm]
      exact (intervalSum_add w (by omega) hle_succ).symm
    · intro j hj1 hj2
      rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq]
      have hne1 : j.castSucc ≠ mIdx.castSucc := fun h ↦ hj2 (Fin.castSucc_inj.mp h)
      have hne2 : j.succ ≠ mIdx.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at this
        exact hj1 (Fin.ext (by simp [prev]; omega))
      unfold Pnew shiftCutLeft
      simp only [hne1, hne2, ↓reduceIte]
  obtain ⟨hgNew_prev, hgNew_mIdx, hgNew_other⟩ := hmass_eq g
  obtain ⟨hhNew_prev, hhNew_mIdx, hhNew_other⟩ := hmass_eq h
  change gNew prev + a = gStar prev at hgNew_prev
  change gNew mIdx = gStar mIdx + a at hgNew_mIdx
  change ∀ j : Fin k, j ≠ prev → j ≠ mIdx → gNew j = gStar j at hgNew_other
  change hNew prev + b = hStar prev at hhNew_prev
  change hNew mIdx = hStar mIdx + b at hhNew_mIdx
  change ∀ j : Fin k, j ≠ prev → j ≠ mIdx → hNew j = hStar j at hhNew_other
  have hb_le_αa : b ≤ αStar * a := by
    have h1 := mul_le_mul_of_nonneg_right hge (le_of_lt hb_pos)
    have h2 : αStar * (a / b) * b = αStar * a := by
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      field_simp
    linarith
  have hfprev_eq : fStar prev = αStar * (gStar prev / hStar prev) := by
    change optimalFPR (PStar.regionSum g) (PStar.regionSum h) F prev = _
    rw [hα_min prev]
    have hlt : αStar * (gStar prev / hStar prev) < 1 := by
      by_contra hge1
      push Not at hge1
      have : fStar prev = 1 := by
        change optimalFPR (PStar.regionSum g) (PStar.regionSum h) F prev = 1
        rw [hα_min prev, min_eq_left hge1]
      exact ne_of_lt huncap this
    exact min_eq_right (le_of_lt hlt)
  have hαA_lt_B : αStar * gNew prev < hNew prev := by
    have hlt1 : αStar * (gStar prev / hStar prev) < 1 := by rwa [← hfprev_eq]
    have hhprev_pos : 0 < hStar prev := PStar.regionSum_pos hh prev
    have h1 : αStar * gStar prev < hStar prev := by
      have := mul_lt_mul_of_pos_right hlt1 hhprev_pos
      have h2 : αStar * (gStar prev / hStar prev) * hStar prev = αStar * gStar prev := by
        have hne : hStar prev ≠ 0 := ne_of_gt hhprev_pos
        field_simp
      linarith
    have hga : gNew prev + a = gStar prev := hgNew_prev
    have hhb : hNew prev + b = hStar prev := hhNew_prev
    nlinarith
  have hαm_ge : hStar mIdx ≤ αStar * gStar mIdx := by
    have hge1 : 1 ≤ αStar * (gStar mIdx / hStar mIdx) := by
      by_contra hlt1
      push Not at hlt1
      have : fStar mIdx = αStar * (gStar mIdx / hStar mIdx) := by
        change optimalFPR (PStar.regionSum g) (PStar.regionSum h) F mIdx = _
        rw [hα_min mIdx, min_eq_right (le_of_lt hlt1)]
      have hcap' : fStar mIdx = 1 := hcap
      linarith
    have hhm_pos : 0 < hStar mIdx := PStar.regionSum_pos hh mIdx
    have := mul_le_mul_of_nonneg_right hge1 (le_of_lt hhm_pos)
    have h2 : αStar * (gStar mIdx / hStar mIdx) * hStar mIdx = αStar * gStar mIdx := by
      have hne : hStar mIdx ≠ 0 := ne_of_gt hhm_pos
      field_simp
    linarith
  -- Step 1: Prove αStar ≤ αNew by monotonicity of the water-filling budget function M(α)
  have hα_le : αStar ≤ αNew := by
    by_contra hlt_α
    push Not at hlt_α
    let M : ℝ → ℝ := fun α ↦ ∑ j : Fin k, hNew j * min 1 (α * (gNew j / hNew j))
    have hM_new : M αNew = F := by
      dsimp only [M]
      rw [← hNew_budget, overallFPR_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hαNew_min j]
    have hM_lt : M αNew < M αStar := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨prev, Finset.mem_univ prev, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hhNew_pos j))
        exact min_le_min_left 1 (mul_le_mul_of_nonneg_right (le_of_lt hlt_α)
          (le_of_lt (div_pos (hgNew_pos j) (hhNew_pos j))))
      · have hratio_lt1 : αStar * (gNew prev / hNew prev) < 1 := by
          rw [show αStar * (gNew prev / hNew prev) = αStar * gNew prev / hNew prev by ring,
            div_lt_one (hhNew_pos prev)]
          exact hαA_lt_B
        have hratio_new_lt1 : αNew * (gNew prev / hNew prev) < 1 := by
          have := mul_lt_mul_of_pos_right hlt_α (div_pos (hgNew_pos prev) (hhNew_pos prev))
          linarith
        rw [min_eq_right (le_of_lt hratio_new_lt1), min_eq_right (le_of_lt hratio_lt1)]
        have h1 : hNew prev * (αNew * (gNew prev / hNew prev)) = αNew * gNew prev := by
          have hne : hNew prev ≠ 0 := ne_of_gt (hhNew_pos prev)
          field_simp
        have h2 : hNew prev * (αStar * (gNew prev / hNew prev)) = αStar * gNew prev := by
          have hne : hNew prev ≠ 0 := ne_of_gt (hhNew_pos prev)
          field_simp
        rw [h1, h2]
        exact mul_lt_mul_of_pos_right hlt_α (hgNew_pos prev)
    have hM_star_le : M αStar ≤ F := by
      have hterm_prev :
          hNew prev * min 1 (αStar * (gNew prev / hNew prev)) = αStar * gNew prev := by
        have hratio_lt1 : αStar * (gNew prev / hNew prev) < 1 := by
          rw [show αStar * (gNew prev / hNew prev) = αStar * gNew prev / hNew prev by ring,
            div_lt_one (hhNew_pos prev)]
          exact hαA_lt_B
        rw [min_eq_right (le_of_lt hratio_lt1)]
        have hne : hNew prev ≠ 0 := ne_of_gt (hhNew_pos prev)
        field_simp
      have hterm_mIdx :
          hNew mIdx * min 1 (αStar * (gNew mIdx / hNew mIdx)) = hStar mIdx + b := by
        have hge1 : 1 ≤ αStar * (gNew mIdx / hNew mIdx) := by
          rw [show αStar * (gNew mIdx / hNew mIdx) = αStar * gNew mIdx / hNew mIdx by ring,
            one_le_div (hhNew_pos mIdx)]
          have h1 : gNew mIdx = gStar mIdx + a := hgNew_mIdx
          have h2 : hNew mIdx = hStar mIdx + b := hhNew_mIdx
          nlinarith
        rw [min_eq_left hge1, mul_one]
        exact hhNew_mIdx
      have hstar_prev : hStar prev * fStar prev = αStar * gNew prev + αStar * a := by
        rw [hfprev_eq]
        have hne : hStar prev ≠ 0 := ne_of_gt (PStar.regionSum_pos hh prev)
        have h1 : hStar prev * (αStar * (gStar prev / hStar prev)) = αStar * gStar prev := by
          field_simp
        rw [h1, ← hgNew_prev]
        ring
      have hstar_mIdx : hStar mIdx * fStar mIdx = hStar mIdx := by
        have hcap' : fStar mIdx = 1 := hcap
        rw [hcap', mul_one]
      have hdiff_M : M αStar - F = b - αStar * a := by
        rw [← hbudget, overallFPR_eq_sum]
        dsimp only [M]
        rw [← Finset.sum_sub_distrib]
        have hmem_mIdx : mIdx ∈ Finset.univ.erase prev :=
          Finset.mem_erase.mpr ⟨hprev_ne_mIdx.symm, Finset.mem_univ mIdx⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ prev),
          ← Finset.add_sum_erase _ _ hmem_mIdx]
        have hzero : ∑ j ∈ (Finset.univ.erase prev).erase mIdx,
            (hNew j * min 1 (αStar * (gNew j / hNew j)) - hStar j * fStar j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          rw [hgNew_other j hj.2 hj.1, hhNew_other j hj.2 hj.1]
          have hfj : fStar j = min 1 (αStar * (gStar j / hStar j)) := hα_min j
          rw [hfj, sub_self]
        rw [hzero, add_zero, hterm_prev, hterm_mIdx, hstar_prev, hstar_mIdx]
        ring
      linarith
    linarith
  -- Step 2: Apply waterfilling_lagrangian_le on Pnew at fTest = fStar
  have hfStar_bounds := (optimalFPR_feasible hF0 hF1 (PStar.regionSum_pos hg)
    (PStar.regionSum_pos hh) (by rw [PStar.sum_regionSum, hsumg])
    (by rw [PStar.sum_regionSum, hsumh]))
  have hlag := waterfilling_lagrangian_le hαNew_pos hgNew_pos hhNew_pos hαNew_min
    hfStar_bounds.pos hfStar_bounds.le_one
  rw [hNew_budget] at hlag
  have hfpr_diff : F - overallFPR hNew fStar = -(b * (1 - fStar prev)) := by
    rw [← hbudget, overallFPR_eq_sum, overallFPR_eq_sum, ← Finset.sum_sub_distrib]
    have hmem_mIdx : mIdx ∈ Finset.univ.erase prev :=
      Finset.mem_erase.mpr ⟨hprev_ne_mIdx.symm, Finset.mem_univ mIdx⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ prev),
      ← Finset.add_sum_erase _ _ hmem_mIdx]
    have hzero : ∑ j ∈ (Finset.univ.erase prev).erase mIdx,
        (hStar j * fStar j - hNew j * fStar j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      rw [hhNew_other j hj.2 hj.1, sub_self]
    have hcap' : fStar mIdx = 1 := hcap
    rw [hzero, add_zero]
    change hStar prev * fStar prev - hNew prev * fStar prev +
        (hStar mIdx * fStar mIdx - hNew mIdx * fStar mIdx) = _
    rw [← hhNew_prev, hhNew_mIdx, hcap']
    ring
  have hobj_diff :
      (∑ j : Fin k, gNew j * Real.log (1 / fStar j)) =
        (∑ j : Fin k, gStar j * Real.log (1 / fStar j)) - a * Real.log (1 / fStar prev) := by
    have hmem_mIdx : mIdx ∈ Finset.univ.erase prev :=
      Finset.mem_erase.mpr ⟨hprev_ne_mIdx.symm, Finset.mem_univ mIdx⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ prev),
      ← Finset.add_sum_erase _ _ hmem_mIdx,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ gStar j * Real.log (1 / fStar j))
        (Finset.mem_univ prev),
      ← Finset.add_sum_erase (Finset.univ.erase prev)
        (fun j ↦ gStar j * Real.log (1 / fStar j)) hmem_mIdx]
    have hrest : ∑ j ∈ (Finset.univ.erase prev).erase mIdx, gNew j * Real.log (1 / fStar j) =
        ∑ j ∈ (Finset.univ.erase prev).erase mIdx, gStar j * Real.log (1 / fStar j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      rw [hgNew_other j hj.2 hj.1]
    have hcap' : fStar mIdx = 1 := hcap
    rw [hrest, hcap', div_one, Real.log_one, mul_zero, mul_zero, ← hgNew_prev]
    ring
  rw [hfpr_diff, hobj_diff] at hlag
  have hstrict_log : 1 - fStar prev < Real.log (1 / fStar prev) := by
    have hf0 : 0 < fStar prev := hfStar_bounds.pos prev
    have hlt := Real.log_lt_sub_one_of_pos hf0 (ne_of_lt huncap)
    rw [one_div, Real.log_inv]
    linarith
  have h1mf_pos : 0 < 1 - fStar prev := by linarith [huncap]
  have hb_div_le : b / αNew ≤ a := by
    rw [div_le_iff₀ hαNew_pos]
    nlinarith
  have hstrict_lhs : 0 < a * Real.log (1 / fStar prev) - b * (1 - fStar prev) / αNew := by
    have h1 : a * (1 - fStar prev) < a * Real.log (1 / fStar prev) :=
      mul_lt_mul_of_pos_left hstrict_log ha_pos
    have h2 : b * (1 - fStar prev) / αNew ≤ a * (1 - fStar prev) := by
      have := mul_le_mul_of_nonneg_right hb_div_le (le_of_lt h1mf_pos)
      have hrew : b / αNew * (1 - fStar prev) = b * (1 - fStar prev) / αNew := by ring
      linarith
    linarith
  have hneg_div : -(b * (1 - fStar prev)) / αNew = -(b * (1 - fStar prev) / αNew) := neg_div _ _
  have hsum_lt : ∑ j : Fin k, gNew j * Real.log (1 / fNew j) <
      ∑ j : Fin k, gStar j * Real.log (1 / fStar j) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 0 < S_size * c / Real.log 2 := by positivity
  have hspace_lt :
      partitionOptSpace S_size c g h F Pnew < partitionOptSpace S_size c g h F PStar := by
    unfold partitionOptSpace
    rw [backupSpace_eq_mul_sum_log, backupSpace_eq_mul_sum_log]
    exact mul_lt_mul_of_pos_left hsum_lt hcoeff
  exact not_lt_of_ge (hmin Pnew) hspace_lt

/-! ### Centerpiece Theorem: Exact Global Optimality of Algorithm 3 Under MLR -/

/-- **Main Optimality Theorem for Algorithm 3 (Section 3.3.3 & Appendix C,
`main.tex:454–462, 732`)**:
Under monotone nondecreasing likelihood ratio `g r₁ / h r₁ ≤ g r₂ / h r₂` for `r₁ ≤ r₂`,
repaired Algorithm 3 achieves the **exact global minimum** backup Bloom filter space over ALL
`k`-region discrete partitions `P : DiscretePartition N k` and ALL general-feasible per-region
false positive rate vectors `f ∈ (0, 1]^k` with `overallFPR (P.regionSum h) f ≤ F`. -/
theorem algSolGeneral_optimal_of_mlr {N k : ℕ} {S_size c F : ℝ} {g h : Fin N → ℝ}
    (hk : 1 ≤ k) (hkN : k ≤ N) (hS : 0 ≤ S_size) (hc : 0 < c) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ r, 0 < g r) (hh : ∀ r, 0 < h r)
    (hsumg : ∑ r : Fin N, g r = 1) (hsumh : ∑ r : Fin N, h r = 1)
    (hmlr : ∀ r₁ r₂ : Fin N, r₁ ≤ r₂ → g r₁ / h r₁ ≤ g r₂ / h r₂)
    (P : DiscretePartition N k) (f : Fin k → ℝ)
    (hf : IsGeneralFeasible (P.regionSum h) F f) :
    algSolGeneralSpace S_size c g h F k hk hkN ≤ backupSpace S_size c (P.regionSum g) f := by
  -- Reduce to proving algSolGeneralSpace ≤ partitionOptSpace PStar for a global minimizer PStar
  obtain ⟨PStar, hPStar_min⟩ := exists_global_min_partition S_size c g h F hk hkN
  have hle_P : partitionOptSpace S_size c g h F PStar ≤ backupSpace S_size c (P.regionSum g) f := by
    calc
      partitionOptSpace S_size c g h F PStar ≤ partitionOptSpace S_size c g h F P := hPStar_min P
      _ ≤ backupSpace S_size c (P.regionSum g) f :=
        backupSpace_optimalFPR_le hS hc hF0 hF1 (P.regionSum_pos hg) (P.regionSum_pos hh)
          (by rw [P.sum_regionSum, hsumg]) (by rw [P.sum_regionSum, hsumh]) hf
  suffices hmain : algSolGeneralSpace S_size c g h F k hk hkN ≤
      partitionOptSpace S_size c g h F PStar from le_trans hmain hle_P
  -- Handle trivial edge cases: S_size = 0, F = 1, or k = 1
  by_cases hS0 : S_size = 0
  · subst hS0
    rw [← backupSpace_algSolGeneral_eq]
    unfold partitionOptSpace
    rw [backupSpace_eq_mul_sum, backupSpace_eq_mul_sum]
    simp
  have hSpos : 0 < S_size := lt_of_le_of_ne hS (Ne.symm hS0)
  by_cases hFeq1 : F = 1
  · subst hFeq1
    rw [← backupSpace_algSolGeneral_eq]
    let Q := algSolGeneralPartition S_size c g h 1 k hk hkN
    have h1_feas : IsGeneralFeasible (Q.regionSum h) 1 (fun _ ↦ 1) := by
      refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ le_refl 1, ?_⟩
      rw [overallFPR_eq_sum]
      simp only [mul_one]
      rw [Q.sum_regionSum, hsumh]
    have hQ_le0 : backupSpace S_size c (Q.regionSum g) (algSolGeneralFPR S_size c g h 1 k hk hkN) ≤
        0 := by
      calc
        backupSpace S_size c (Q.regionSum g) (algSolGeneralFPR S_size c g h 1 k hk hkN)
            ≤ backupSpace S_size c (Q.regionSum g) (fun _ ↦ 1) :=
          backupSpace_optimalFPR_le hS hc zero_lt_one (le_refl 1) (Q.regionSum_pos hg)
            (Q.regionSum_pos hh) (by rw [Q.sum_regionSum, hsumg])
            (by rw [Q.sum_regionSum, hsumh]) h1_feas
        _ = 0 := by
          rw [backupSpace_eq_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [div_one, Real.logb_one, mul_zero, mul_zero]
    have hPStar_nonneg : 0 ≤ partitionOptSpace S_size c g h 1 PStar := by
      unfold partitionOptSpace
      have hfeas := optimalFPR_feasible zero_lt_one (le_refl 1) (PStar.regionSum_pos hg)
        (PStar.regionSum_pos hh) (by rw [PStar.sum_regionSum, hsumg])
        (by rw [PStar.sum_regionSum, hsumh])
      exact backupSpace_nonneg hS (le_of_lt hc)
        (fun i ↦ le_of_lt (PStar.regionSum_pos hg i)) hfeas.pos hfeas.le_one
    linarith
  have hFlt1 : F < 1 := lt_of_le_of_ne hF1 hFeq1
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k' =>
    cases k' with
    | zero =>
      -- k = 1: unique 1-region partition
      have heq : PStar = DiscretePartition.single (by omega) := by
        ext j
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj with h0 | h1
        · have : j = 0 := Fin.ext h0
          rw [this, PStar.cut_zero, (DiscretePartition.single (by omega)).cut_zero]
        · have : j = Fin.last 1 := Fin.ext h1
          rw [this, PStar.cut_last, (DiscretePartition.single (by omega)).cut_last]
      rw [heq]
      rfl
    | succ k'' =>
      -- Now k = k'' + 2 ≥ 2; write m = k'' + 1 ≥ 1 so k = m + 1
      let m := k'' + 1
      have hm1 : 1 ≤ m := Nat.succ_pos k''
      let gStar := PStar.regionSum g
      let hStar := PStar.regionSum h
      let fStar := optimalFPR gStar hStar F
      have hgStar_pos : ∀ i, 0 < gStar i := PStar.regionSum_pos hg
      have hhStar_pos : ∀ i, 0 < hStar i := PStar.regionSum_pos hh
      have hsum_gStar : ∑ i, gStar i = 1 := by rw [PStar.sum_regionSum, hsumg]
      have hsum_hStar : ∑ i, hStar i = 1 := by rw [PStar.sum_regionSum, hsumh]
      obtain ⟨αStar, hαStar_pos, hαStar_min, hStar_bounds, hStar_budget⟩ :=
        optimalFPR_spec hF0 hF1 hgStar_pos hhStar_pos hsum_gStar hsum_hStar
      have hratio_mono : ∀ i j : Fin (m + 1), i ≤ j → gStar i / hStar i ≤ gStar j / hStar j := by
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_refl _
        · dsimp only [gStar, hStar]
          rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq,
            DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq]
          exact intervalSum_ratio_mono_of_mlr hh hmlr
            (PStar.strictMono (Fin.castSucc_lt_succ (i := i)))
            (PStar.strictMono.monotone (by
              change i.val + 1 ≤ j.val
              have : i.val < j.val := hlt; omega))
            (PStar.strictMono (Fin.castSucc_lt_succ (i := j)))
            (PStar.cut_le _)
      have hfStar_mono : ∀ i j : Fin (m + 1), i ≤ j → fStar i ≤ fStar j := fun i j hij ↦
        optimalFPR_mono_of_ratio_le hF0 hF1 hgStar_pos hhStar_pos hsum_gStar hsum_hStar
          (hratio_mono i j hij)
      -- Split into Case 1 (no capped region) vs Case 2 (at least one capped region)
      by_cases hcap_ex : ∃ i : Fin (m + 1), fStar i = 1
      · -- CASE 2: At least one region has fStar i = 1
        classical
        have hcap_ne : (Finset.univ.filter fun i : Fin (m + 1) ↦ fStar i = 1).Nonempty := by
          obtain ⟨i, hi⟩ := hcap_ex
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let mIdx : Fin (m + 1) :=
          (Finset.univ.filter fun i : Fin (m + 1) ↦ fStar i = 1).min' hcap_ne
        have hmIdx_cap : fStar mIdx = 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hcap_ne)).2
        have hlt_mIdx : ∀ j : Fin (m + 1), j < mIdx → fStar j < 1 := by
          intro j hj
          have hnot : j ∉ Finset.univ.filter (fun i : Fin (m + 1) ↦ fStar i = 1) := fun hmem ↦
            not_lt_of_ge (Finset.min'_le _ j hmem) hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact lt_of_le_of_ne (hStar_bounds j).2 hnot
        have hge_mIdx : ∀ j : Fin (m + 1), mIdx ≤ j → fStar j = 1 := by
          intro j hj
          exact le_antisymm (hStar_bounds j).2 (by linarith [hfStar_mono mIdx j hj, hmIdx_cap])
        have hmIdx_pos : 0 < mIdx.val := by
          by_contra h0
          have hm0 : mIdx = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          have hall1 : ∀ j : Fin (m + 1), fStar j = 1 := fun j ↦
            hge_mIdx j (by rw [hm0]; exact Fin.zero_le j)
          have hF1' : F = 1 := by
            rw [← hStar_budget, overallFPR_eq_sum]
            change ∑ j : Fin (m + 1), hStar j * fStar j = 1
            rw [Finset.sum_congr rfl fun j _ ↦ by rw [hall1 j, mul_one], hsum_hStar]
          linarith
        let cCut : ℕ := PStar.cut mIdx.castSucc
        have hcCut_lt_N : cCut < N := by
          have := PStar.strictMono (Fin.castSucc_lt_succ (i := mIdx))
          exact lt_of_lt_of_le this (PStar.cut_le _)
        by_cases hcCut_ge : m ≤ cCut
        · -- SUBCASE 2a: m ≤ cCut (try Algorithm 3's candidate at i = cCut)
          have hprev_lt : (⟨mIdx.val - 1, by omega⟩ : Fin (m + 1)) < mIdx := by
            change mIdx.val - 1 < mIdx.val; omega
          have hbdry := boundary_segment_ratio_lt_of_optimal hSpos hc hF0 hF1 hg hh hsumg hsumh
            PStar hPStar_min hαStar_pos hαStar_min hStar_budget mIdx hmIdx_pos hmIdx_cap
            (hlt_mIdx _ hprev_lt)
          have hcpos : 0 < cCut := by omega
          have hclt : cCut - 1 < N := by omega
          let Q := algSolGeneralCandPartition g h m cCut hm1 hcCut_ge hcCut_lt_N
          let gQ := Q.regionSum g
          let hQ := Q.regionSum h
          have hgQ_pos : ∀ i, 0 < gQ i := Q.regionSum_pos hg
          have hhQ_pos : ∀ i, 0 < hQ i := Q.regionSum_pos hh
          have hsum_gQ : ∑ i, gQ i = 1 := by rw [Q.sum_regionSum, hsumg]
          have hsum_hQ : ∑ i, hQ i = 1 := by rw [Q.sum_regionSum, hsumh]
          -- Construct feasible fCand on Q: αStar * (gQ j / hQ j) on prefix, 1 on last region
          let fCand : Fin (m + 1) → ℝ := fun j ↦
            if j = Fin.last m then 1 else αStar * (gQ j / hQ j)
          have hfCand_feas : IsGeneralFeasible hQ F fCand := by
            refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
            · dsimp only [fCand]
              split_ifs
              · exact zero_lt_one
              · exact mul_pos hαStar_pos (div_pos (hgQ_pos j) (hhQ_pos j))
            · dsimp only [fCand]
              split_ifs with hlast
              · exact le_refl 1
              · have hjlt : j.val < m := by
                  have := j.isLt
                  have hne : j.val ≠ m := fun h ↦ hlast (Fin.ext h)
                  omega
                let j' : Fin m := ⟨j.val, hjlt⟩
                have hj_eq : j = j'.castSucc := Fin.ext rfl
                have hQcut_lt : Q.cut j.castSucc < Q.cut j.succ :=
                  Q.strictMono (Fin.castSucc_lt_succ (i := j))
                have hQcut_le : Q.cut j.succ ≤ cCut := by
                  dsimp only [Q, algSolGeneralCandPartition]
                  rw [hj_eq, DiscretePartition.snoc_cut_succ_castSucc]
                  exact (dpPartition g h cCut m hm1 hcCut_ge).cut_le _
                have hratio_le : gQ j / hQ j ≤ g ⟨cCut - 1, hclt⟩ / h ⟨cCut - 1, hclt⟩ := by
                  dsimp only [gQ, hQ]
                  rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq]
                  exact intervalSum_ratio_le_of_mlr hh hmlr hQcut_lt
                    (le_trans hQcut_le (le_of_lt hcCut_lt_N))
                    ⟨cCut - 1, hclt⟩ (fun r hr ↦ by change r.val ≤ cCut - 1; omega)
                have hmul := mul_le_mul_of_nonneg_left hratio_le (le_of_lt hαStar_pos)
                linarith
            · -- overallFPR hQ fCand = αStar * intervalSum g 0 cCut + intervalSum h cCut N = F
              have hQ_fpr : overallFPR hQ fCand =
                  αStar * intervalSum g 0 cCut + intervalSum h cCut N := by
                rw [overallFPR_eq_sum, Fin.sum_univ_castSucc (M := ℝ) (n := m)]
                have hpref_sum : ∑ j : Fin m, hQ j.castSucc * fCand j.castSucc =
                    αStar * intervalSum g 0 cCut := by
                  have hterm : ∀ j : Fin m, hQ j.castSucc * fCand j.castSucc =
                      αStar * (dpPartition g h cCut m hm1 hcCut_ge).regionSumOn g j := by
                    intro j
                    have hne : j.castSucc ≠ Fin.last m := fun h ↦ by
                      have := congrArg Fin.val h; simp at this; omega
                    dsimp only [fCand]
                    simp only [hne, ↓reduceIte]
                    have hne_h : hQ j.castSucc ≠ 0 := ne_of_gt (hhQ_pos j.castSucc)
                    have h1 : hQ j.castSucc * (αStar * (gQ j.castSucc / hQ j.castSucc)) =
                        αStar * gQ j.castSucc := by field_simp
                    rw [h1]
                    congr 1
                    dsimp only [gQ, Q, algSolGeneralCandPartition]
                    rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSumOn_eq,
                      DiscretePartition.snoc_cut_castSucc,
                      DiscretePartition.snoc_cut_succ_castSucc]
                  simp_rw [hterm, ← Finset.mul_sum,
                    (dpPartition g h cCut m hm1 hcCut_ge).sum_regionSumOn g]
                have hlast_term : hQ (Fin.last m) * fCand (Fin.last m) = intervalSum h cCut N := by
                  dsimp only [fCand]
                  simp only [↓reduceIte, mul_one]
                  dsimp only [hQ, Q, algSolGeneralCandPartition]
                  rw [DiscretePartition.regionSum_eq, DiscretePartition.snoc_cut_castSucc,
                    (dpPartition g h cCut m hm1 hcCut_ge).cut_last,
                    show (Fin.last m).succ = Fin.last (m + 1) from rfl,
                    DiscretePartition.cut_last]
                rw [hpref_sum, hlast_term]
              have hPStar_fpr : F = αStar * intervalSum g 0 cCut + intervalSum h cCut N := by
                rw [← hStar_budget, overallFPR_eq_sum]
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun j : Fin (m + 1) ↦ j < mIdx)]
                have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < mIdx),
                    hStar j * fStar j = αStar * intervalSum g 0 cCut := by
                  have hmIdx_le : mIdx.val ≤ k'' + 1 + 1 := by have := mIdx.isLt; omega
                  let Ppref := takePrefixPart PStar mIdx.val hmIdx_le
                  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < mIdx),
                      hStar j * fStar j = ∑ r : Fin mIdx.val, αStar * Ppref.regionSumOn g r := by
                    refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                      (fun _ _ ↦ Finset.mem_univ _)
                      (fun a _ b _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; exact this))
                      (fun r _ ↦ ⟨⟨r.val, lt_trans r.isLt mIdx.isLt⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
                      (fun j hj ↦ ?_)
                    have hjlt : j < mIdx := (Finset.mem_filter.mp hj).2
                    have hflt : fStar j < 1 := hlt_mIdx j hjlt
                    have hfeq : fStar j = αStar * (gStar j / hStar j) := by
                      have h1 := hαStar_min j
                      by_cases hge1 : 1 ≤ αStar * (gStar j / hStar j)
                      · rw [min_eq_left hge1] at h1; linarith
                      · push Not at hge1; rw [min_eq_right (le_of_lt hge1)] at h1; exact h1
                    rw [hfeq]
                    have hne_h : hStar j ≠ 0 := ne_of_gt (hhStar_pos j)
                    have hmul : hStar j * (αStar * (gStar j / hStar j)) = αStar * gStar j := by
                      field_simp
                    rw [hmul]
                    congr 1
                    exact (takePrefixPart_regionSumOn_eq PStar mIdx.val hmIdx_le g j hjlt).symm
                  rw [hbij, ← Finset.mul_sum, Ppref.sum_regionSumOn g]
                  rfl
                have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬ j < mIdx),
                    hStar j * fStar j = intervalSum h cCut N := by
                  have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬ j < mIdx),
                      hStar j * fStar j = hStar j := by
                    intro j hj
                    have hge' : mIdx ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
                    rw [hge_mIdx j hge', mul_one]
                  rw [Finset.sum_congr rfl hterm]
                  have hsplit_h : ∑ j : Fin (m + 1), hStar j =
                      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < mIdx), hStar j) +
                      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬ j < mIdx), hStar j) :=
                    (Finset.sum_filter_add_sum_filter_not Finset.univ _ hStar).symm
                  have hleft_h : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < mIdx),
                      hStar j = intervalSum h 0 cCut := by
                    have hmIdx_le : mIdx.val ≤ k'' + 1 + 1 := by have := mIdx.isLt; omega
                    let Ppref := takePrefixPart PStar mIdx.val hmIdx_le
                    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < mIdx),
                        hStar j = ∑ r : Fin mIdx.val, Ppref.regionSumOn h r := by
                      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                        (fun _ _ ↦ Finset.mem_univ _)
                        (fun a _ b _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; exact this))
                        (fun r _ ↦ ⟨⟨r.val, lt_trans r.isLt mIdx.isLt⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
                        (fun j hj ↦ (takePrefixPart_regionSumOn_eq PStar mIdx.val hmIdx_le h j
                          (Finset.mem_filter.mp hj).2).symm)
                    rw [hbij, Ppref.sum_regionSumOn h]
                    rfl
                  have htot_h : intervalSum h 0 cCut + intervalSum h cCut N = ∑ j, hStar j := by
                    rw [intervalSum_add h (Nat.zero_le cCut) (le_of_lt hcCut_lt_N),
                      intervalSum_zero_N, PStar.sum_regionSum]
                  linarith
                rw [hleft, hright]
              linarith
          -- Compare backupSpace of (Q, fCand) vs optSpace PStar via KL refinement
          have hmIdx_le : mIdx.val ≤ k'' + 1 + 1 := by have := mIdx.isLt; omega
          let Ppref := takePrefixPart PStar mIdx.val hmIdx_le
          have hQ_space : backupSpace S_size c gQ fCand =
              S_size * c * (intervalSum g 0 cCut * Real.logb 2 (1 / αStar) - dpKL g h cCut m) := by
            rw [backupSpace_eq_mul_sum, Fin.sum_univ_castSucc (M := ℝ) (n := m)]
            have hlast0 : gQ (Fin.last m) * Real.logb 2 (1 / fCand (Fin.last m)) = 0 := by
              dsimp only [fCand]
              simp only [↓reduceIte, div_one, Real.logb_one, mul_zero]
            rw [hlast0, add_zero]
            congr 1
            have hdp_eq : dpKL g h cCut m =
                partitionKL g h (dpPartition g h cCut m hm1 hcCut_ge) :=
              (partitionKL_dpPartition g h cCut m hm1 hcCut_ge).symm
            rw [hdp_eq, partitionKL_eq_sum]
            have hterm : ∀ j : Fin m, gQ j.castSucc * Real.logb 2 (1 / fCand j.castSucc) =
                (dpPartition g h cCut m hm1 hcCut_ge).regionSumOn g j * Real.logb 2 (1 / αStar) -
                  intervalKL g h ((dpPartition g h cCut m hm1 hcCut_ge).cut j.castSucc)
                    ((dpPartition g h cCut m hm1 hcCut_ge).cut j.succ) := by
              intro j
              have hne : j.castSucc ≠ Fin.last m := fun h ↦ by
                have := congrArg Fin.val h; simp at this; omega
              dsimp only [fCand]
              simp only [hne, ↓reduceIte]
              have hdiv : 1 / (αStar * (gQ j.castSucc / hQ j.castSucc)) =
                  (1 / αStar) / (gQ j.castSucc / hQ j.castSucc) := by
                have h1 : αStar ≠ 0 := ne_of_gt hαStar_pos
                have h2 : gQ j.castSucc ≠ 0 := ne_of_gt (hgQ_pos j.castSucc)
                have h3 : hQ j.castSucc ≠ 0 := ne_of_gt (hhQ_pos j.castSucc)
                field_simp
              have hgq_eq : gQ j.castSucc =
                  (dpPartition g h cCut m hm1 hcCut_ge).regionSumOn g j := by
                dsimp only [gQ, Q, algSolGeneralCandPartition]
                rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSumOn_eq,
                  DiscretePartition.snoc_cut_castSucc, DiscretePartition.snoc_cut_succ_castSucc]
              have hhq_eq : hQ j.castSucc =
                  (dpPartition g h cCut m hm1 hcCut_ge).regionSumOn h j := by
                dsimp only [hQ, Q, algSolGeneralCandPartition]
                rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSumOn_eq,
                  DiscretePartition.snoc_cut_castSucc, DiscretePartition.snoc_cut_succ_castSucc]
              rw [hdiv, Real.logb_div (by positivity)
                (div_ne_zero (ne_of_gt (hgQ_pos j.castSucc)) (ne_of_gt (hhQ_pos j.castSucc))),
                hgq_eq, hhq_eq, intervalKL_eq, DiscretePartition.regionSumOn_eq,
                DiscretePartition.regionSumOn_eq]
              ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
              (dpPartition g h cCut m hm1 hcCut_ge).sum_regionSumOn g]
          have hPStar_space : partitionOptSpace S_size c g h F PStar =
              S_size * c *
                (intervalSum g 0 cCut * Real.logb 2 (1 / αStar) - partitionKL g h Ppref) := by
            unfold partitionOptSpace
            rw [backupSpace_eq_mul_sum]
            congr 1
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : Fin (m + 1) ↦ j < mIdx)]
            have hright0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬ j < mIdx),
                gStar j * Real.logb 2 (1 / fStar j) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hge' : mIdx ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
              rw [hge_mIdx j hge', div_one, Real.logb_one, mul_zero]
            rw [hright0, add_zero]
            have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < mIdx),
                gStar j * Real.logb 2 (1 / fStar j) =
                ∑ r : Fin mIdx.val,
                  (Ppref.regionSumOn g r * Real.logb 2 (1 / αStar) -
                    intervalKL g h (Ppref.cut r.castSucc) (Ppref.cut r.succ)) := by
              refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun a _ b _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; exact this))
                (fun r _ ↦ ⟨⟨r.val, lt_trans r.isLt mIdx.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
                (fun j hj ↦ ?_)
              have hjlt : j < mIdx := (Finset.mem_filter.mp hj).2
              have hflt : fStar j < 1 := hlt_mIdx j hjlt
              have hfeq : fStar j = αStar * (gStar j / hStar j) := by
                have h1 := hαStar_min j
                by_cases hge1 : 1 ≤ αStar * (gStar j / hStar j)
                · rw [min_eq_left hge1] at h1; linarith
                · push Not at hge1; rw [min_eq_right (le_of_lt hge1)] at h1; exact h1
              rw [hfeq]
              have hdiv : 1 / (αStar * (gStar j / hStar j)) =
                  (1 / αStar) / (gStar j / hStar j) := by
                have h1 : αStar ≠ 0 := ne_of_gt hαStar_pos
                have h2 : gStar j ≠ 0 := ne_of_gt (hgStar_pos j)
                have h3 : hStar j ≠ 0 := ne_of_gt (hhStar_pos j)
                field_simp
              have hg_eq : gStar j = Ppref.regionSumOn g ⟨j.val, hjlt⟩ :=
                (takePrefixPart_regionSumOn_eq PStar mIdx.val hmIdx_le g j hjlt).symm
              have hh_eq : hStar j = Ppref.regionSumOn h ⟨j.val, hjlt⟩ :=
                (takePrefixPart_regionSumOn_eq PStar mIdx.val hmIdx_le h j hjlt).symm
              rw [hdiv, Real.logb_div (by positivity)
                (div_ne_zero (ne_of_gt (hgStar_pos j)) (ne_of_gt (hhStar_pos j))),
                hg_eq, hh_eq, intervalKL_eq, DiscretePartition.regionSumOn_eq,
                DiscretePartition.regionSumOn_eq]
              ring
            rw [hbij, Finset.sum_sub_distrib, ← Finset.sum_mul, Ppref.sum_regionSumOn g,
              partitionKL_eq_sum]
            rfl
          have hkl_le : partitionKL g h Ppref ≤ dpKL g h cCut m := by
            obtain ⟨Qref, hQref⟩ := exists_refinement_ge_kl (le_of_lt hcCut_lt_N)
              (fun r ↦ le_of_lt (hg r)) hh (Nat.le_of_lt_succ mIdx.isLt) hcCut_ge Ppref
            exact le_trans hQref (partitionKL_le_dpKL g h hm1 Qref)
          calc
            algSolGeneralSpace S_size c g h F (m + 1) (by omega) hkN
                ≤ algSolGeneralCandSpace S_size c g h F m cCut hm1 hcCut_ge hcCut_lt_N :=
              algSolGeneralSpace_le_cand S_size c g h F m cCut hm1 hcCut_ge hcCut_lt_N
            _ ≤ backupSpace S_size c gQ fCand :=
              backupSpace_optimalFPR_le hS hc hF0 hF1 hgQ_pos hhQ_pos hsum_gQ hsum_hQ hfCand_feas
            _ ≤ partitionOptSpace S_size c g h F PStar := by
              rw [hQ_space, hPStar_space]
              have hSc : 0 ≤ S_size * c := mul_nonneg hS (le_of_lt hc)
              exact mul_le_mul_of_nonneg_left (by linarith) hSc
        · -- SUBCASE 2b: cCut < m (use Algorithm 3's candidate at i = m, which is singletonPrefix)
          push Not at hcCut_ge
          have hmN : m < N := by omega
          let Q := algSolGeneralCandPartition g h m m hm1 (le_refl m) hmN
          let gQ := Q.regionSum g
          let hQ := Q.regionSum h
          have hgQ_pos : ∀ i, 0 < gQ i := Q.regionSum_pos hg
          have hhQ_pos : ∀ i, 0 < hQ i := Q.regionSum_pos hh
          have hsum_gQ : ∑ i, gQ i = 1 := by rw [Q.sum_regionSum, hsumg]
          have hsum_hQ : ∑ i, hQ i = 1 := by rw [Q.sum_regionSum, hsumh]
          -- On dpPartition g h m m, cut j = j for every j : Fin (m + 1)
          have hdp_cut :
              ∀ j : Fin (m + 1), (dpPartition g h m m hm1 (le_refl m)).cut j = j.val := by
            intro j
            have h1 := (dpPartition g h m m hm1 (le_refl m)).val_le_cut j
            have h2 := (dpPartition g h m m hm1 (le_refl m)).cut_add_sub_le j
            omega
          have hQ_cut_lt : ∀ j : Fin m,
              Q.cut j.castSucc.castSucc = j.val ∧ Q.cut j.castSucc.succ = j.val + 1 := by
            intro j
            unfold Q algSolGeneralCandPartition
            rw [DiscretePartition.snoc_cut_castSucc, DiscretePartition.snoc_cut_succ_castSucc,
              hdp_cut, hdp_cut]
            exact ⟨rfl, rfl⟩
          have hQ_single : ∀ w : Fin N → ℝ, ∀ j : Fin m,
              Q.regionSum w j.castSucc = w ⟨j.val, lt_trans j.isLt hmN⟩ := by
            intro w j
            rw [DiscretePartition.regionSum_eq, (hQ_cut_lt j).1, (hQ_cut_lt j).2]
            exact intervalSum_singleton w (lt_trans j.isLt hmN)
          have hQ_last : ∀ w : Fin N → ℝ, Q.regionSum w (Fin.last m) = intervalSum w m N := by
            intro w
            rw [DiscretePartition.regionSum_eq]
            dsimp only [Q, algSolGeneralCandPartition]
            rw [DiscretePartition.snoc_cut_castSucc, hdp_cut (Fin.last m),
              show (Fin.last m).succ = Fin.last (m + 1) from rfl, DiscretePartition.cut_last]
            rfl
          -- Define fCand matching fStar pointwise on every segment s : Fin N!
          let fCand : Fin (m + 1) → ℝ := fun j ↦
            if hj : j.val < m then fStar (regionIdxOf PStar ⟨j.val, lt_trans hj hmN⟩) else 1
          have hfStar_ge_m : ∀ s : Fin N, m ≤ s.val → fStar (regionIdxOf PStar s) = 1 := by
            intro s hs
            have hge' : mIdx ≤ regionIdxOf PStar s := by
              by_contra hlt'
              push Not at hlt'
              have hr_spec := regionIdxOf_spec PStar s
              have hle_cut : PStar.cut (regionIdxOf PStar s).succ ≤ cCut :=
                PStar.strictMono.monotone (by
                  change (regionIdxOf PStar s).val + 1 ≤ mIdx.val
                  have : (regionIdxOf PStar s).val < mIdx.val := hlt'; omega)
              omega
            exact hge_mIdx _ hge'
          have hsum_match : ∀ (w : Fin N → ℝ) (φ : ℝ → ℝ),
              ∑ j : Fin (m + 1), Q.regionSum w j * φ (fCand j) =
                ∑ i : Fin (m + 1), PStar.regionSum w i * φ (fStar i) := by
            intro w φ
            rw [sum_regionSum_mul PStar w (fun i ↦ φ (fStar i)),
              Fin.sum_univ_castSucc (M := ℝ) (n := m)]
            have hsplit_s : ∑ s : Fin N, w s * φ (fStar (regionIdxOf PStar s)) =
                (∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val < m),
                  w s * φ (fStar (regionIdxOf PStar s))) +
                (∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ ¬ s.val < m),
                  w s * φ (fStar (regionIdxOf PStar s))) :=
              (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
            rw [hsplit_s]
            congr 1
            · refine Finset.sum_bij (fun j _ ↦ ⟨j.val, lt_trans j.isLt hmN⟩)
                (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                (fun a _ b _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; exact this))
                (fun s hs ↦ ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ ↦ ?_)
              rw [hQ_single w j]
              dsimp only [fCand]
              simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
            · rw [hQ_last w]
              have hf1 : fCand (Fin.last m) = 1 := by
                dsimp only [fCand]
                simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
              rw [hf1, intervalSum_eq_sum, Finset.sum_mul]
              have hfilt : Finset.univ.filter (fun r : Fin N ↦ m ≤ r.val ∧ r.val < N) =
                  Finset.univ.filter (fun s : Fin N ↦ ¬ s.val < m) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
                exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, s.isLt⟩⟩
              rw [hfilt]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hms : m ≤ s.val := not_lt.mp (Finset.mem_filter.mp hs).2
              rw [hfStar_ge_m s hms]
          have hfCand_feas : IsGeneralFeasible hQ F fCand := by
            refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
            · dsimp only [fCand]
              split_ifs
              · exact (hStar_bounds _).1
              · exact zero_lt_one
            · dsimp only [fCand]
              split_ifs
              · exact (hStar_bounds _).2
              · exact le_refl 1
            · rw [overallFPR_eq_sum]
              have h := hsum_match h id
              simp only [id_eq] at h
              rw [h, ← overallFPR_eq_sum, hStar_budget]
          have hQ_space_eq : backupSpace S_size c gQ fCand =
              partitionOptSpace S_size c g h F PStar := by
            unfold partitionOptSpace
            rw [backupSpace_eq_mul_sum, backupSpace_eq_mul_sum]
            congr 1
            exact hsum_match g (fun x ↦ Real.logb 2 (1 / x))
          calc
            algSolGeneralSpace S_size c g h F (m + 1) (by omega) hkN
                ≤ algSolGeneralCandSpace S_size c g h F m m hm1 (le_refl m) hmN :=
              algSolGeneralSpace_le_cand S_size c g h F m m hm1 (le_refl m) hmN
            _ ≤ backupSpace S_size c gQ fCand :=
              backupSpace_optimalFPR_le hS hc hF0 hF1 hgQ_pos hhQ_pos hsum_gQ hsum_hQ hfCand_feas
            _ = partitionOptSpace S_size c g h F PStar := hQ_space_eq
      · -- CASE 1: No region is capped (∀ i, fStar i < 1)
        push Not at hcap_ex
        have hlt1 : ∀ i : Fin (m + 1), fStar i < 1 := fun i ↦
          lt_of_le_of_ne (hStar_bounds i).2 (hcap_ex i)
        have hfStar_rel : ∀ i : Fin (m + 1), fStar i = F * (gStar i / hStar i) := by
          have hα_eq : αStar = F := by
            have h1 : ∀ i, fStar i = αStar * (gStar i / hStar i) := fun i ↦ by
              have hm := hαStar_min i
              by_cases hge1 : 1 ≤ αStar * (gStar i / hStar i)
              · rw [min_eq_left hge1] at hm; linarith [hlt1 i]
              · push Not at hge1; rw [min_eq_right (le_of_lt hge1)] at hm; exact hm
            rw [← hStar_budget, overallFPR_eq_sum]
            have hterm : ∀ i, hStar i * fStar i = αStar * gStar i := fun i ↦ by
              rw [h1 i]
              have hne : hStar i ≠ 0 := ne_of_gt (hhStar_pos i)
              field_simp
            rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, hsum_gStar, mul_one]
          intro i
          have hm := hαStar_min i
          by_cases hge1 : 1 ≤ αStar * (gStar i / hStar i)
          · rw [min_eq_left hge1] at hm; linarith [hlt1 i]
          · push Not at hge1; rw [min_eq_right (le_of_lt hge1)] at hm; rwa [hα_eq] at hm
        let cLast : ℕ := PStar.cut (Fin.last m).castSucc
        have hc1 : m ≤ cLast := PStar.val_le_cut (Fin.last m).castSucc
        have hc2 : cLast < N := by
          have h := PStar.strictMono (Fin.castSucc_lt_succ (i := Fin.last m))
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rwa [hlast, PStar.cut_last] at h
        let Q := algSolGeneralCandPartition g h m cLast hm1 hc1 hc2
        let gQ := Q.regionSum g
        let hQ := Q.regionSum h
        have hgQ_pos : ∀ i, 0 < gQ i := Q.regionSum_pos hg
        have hhQ_pos : ∀ i, 0 < hQ i := Q.regionSum_pos hh
        have hsum_gQ : ∑ i, gQ i = 1 := by rw [Q.sum_regionSum, hsumg]
        have hsum_hQ : ∑ i, hQ i = 1 := by rw [Q.sum_regionSum, hsumh]
        have hQ_last_g : gQ (Fin.last m) = gStar (Fin.last m) := by
          dsimp only [gQ, gStar, Q, algSolGeneralCandPartition]
          rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq,
            DiscretePartition.snoc_cut_castSucc, (dpPartition g h cLast m hm1 hc1).cut_last,
            show (Fin.last m).succ = Fin.last (m + 1) from rfl,
            DiscretePartition.cut_last, PStar.cut_last]
        have hQ_last_h : hQ (Fin.last m) = hStar (Fin.last m) := by
          dsimp only [hQ, hStar, Q, algSolGeneralCandPartition]
          rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq,
            DiscretePartition.snoc_cut_castSucc, (dpPartition g h cLast m hm1 hc1).cut_last,
            show (Fin.last m).succ = Fin.last (m + 1) from rfl,
            DiscretePartition.cut_last, PStar.cut_last]
        have hQ_rel_le1 : ∀ i : Fin (m + 1), relaxedOptimalFPR F gQ hQ i ≤ 1 := by
          intro i
          rw [relaxedOptimalFPR_apply]
          by_cases hlast : i = Fin.last m
          · subst hlast
            rw [hQ_last_g, hQ_last_h, ← hfStar_rel (Fin.last m)]
            exact le_of_lt (hlt1 (Fin.last m))
          · have hilt : i.val < m := by
              have := i.isLt
              have hne : i.val ≠ m := fun h ↦ hlast (Fin.ext h)
              omega
            let i' : Fin m := ⟨i.val, hilt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            have hQcut_lt : Q.cut i.castSucc < Q.cut i.succ :=
              Q.strictMono (Fin.castSucc_lt_succ (i := i))
            have hQcut_le : Q.cut i.succ ≤ cLast := by
              dsimp only [Q, algSolGeneralCandPartition]
              rw [hi_eq, DiscretePartition.snoc_cut_succ_castSucc]
              exact (dpPartition g h cLast m hm1 hc1).cut_le _
            have hratio_le : gQ i / hQ i ≤ gStar (Fin.last m) / hStar (Fin.last m) := by
              dsimp only [gQ, hQ, gStar, hStar]
              rw [DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq,
                DiscretePartition.regionSum_eq, DiscretePartition.regionSum_eq]
              have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
              rw [hlast_succ, PStar.cut_last]
              exact intervalSum_ratio_mono_of_mlr hh hmlr hQcut_lt hQcut_le hc2 (le_refl N)
            have hmul := mul_le_mul_of_nonneg_left hratio_le (le_of_lt hF0)
            rw [← hfStar_rel (Fin.last m)] at hmul
            exact le_trans hmul (le_of_lt (hlt1 (Fin.last m)))
        have hQ_rel_feas := (relaxedOptimalFPR_general_optimal_of_le_one
          hS hc hF0 hgQ_pos hhQ_pos hsum_gQ hQ_rel_le1).1
        have hkl_le : klDivBits gStar hStar ≤ klDivBits gQ hQ := by
          rw [← partitionKL_eq_klDivBits, ← partitionKL_eq_klDivBits]
          unfold Q algSolGeneralCandPartition
          rw [partitionKL_snoc, partitionKL_dpPartition, partitionKL_eq_prefix_add_last]
          have hpref := partitionKL_le_dpKL g h hm1 PStar.prefixPart
          linarith
        have hPStar_eq : fStar = relaxedOptimalFPR F gStar hStar := by
          funext i
          rw [hfStar_rel i, relaxedOptimalFPR_apply]
        calc
          algSolGeneralSpace S_size c g h F (m + 1) (by omega) hkN
              ≤ algSolGeneralCandSpace S_size c g h F m cLast hm1 hc1 hc2 :=
            algSolGeneralSpace_le_cand S_size c g h F m cLast hm1 hc1 hc2
          _ ≤ backupSpace S_size c gQ (relaxedOptimalFPR F gQ hQ) :=
            backupSpace_optimalFPR_le hS hc hF0 hF1 hgQ_pos hhQ_pos hsum_gQ hsum_hQ hQ_rel_feas
          _ = c * (S_size * Real.logb 2 (1 / F) - S_size * klDivBits gQ hQ) :=
            backupSpace_relaxedOptimalFPR_eq hF0 hgQ_pos hhQ_pos hsum_gQ
          _ ≤ c * (S_size * Real.logb 2 (1 / F) - S_size * klDivBits gStar hStar) := by
            have hcS : 0 ≤ c * S_size := mul_nonneg (le_of_lt hc) hS
            have hmul := mul_le_mul_of_nonneg_left hkl_le hcS
            linarith
          _ = backupSpace S_size c gStar (relaxedOptimalFPR F gStar hStar) :=
            (backupSpace_relaxedOptimalFPR_eq hF0 hgStar_pos hhStar_pos hsum_gStar).symm
          _ = partitionOptSpace S_size c g h F PStar := by
            unfold partitionOptSpace
            rw [← hPStar_eq]

/-! ### Compiling Counterexample to Literal Algorithm 3 Comparison (`main.tex:761, 774`) -/

private theorem candPartition_fin3_regionSum (g h w : Fin 3 → ℝ) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i < 3) :
    let P := algSolGeneralCandPartition g h 1 i (le_refl 1) hi1 hi2
    P.regionSum w 0 = intervalSum w 0 i ∧ P.regionSum w 1 = intervalSum w i 3 := by
  intro P
  constructor
  · dsimp only [P, algSolGeneralCandPartition]
    rw [DiscretePartition.regionSum_eq]
    have hc0 : ((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (0 : Fin 2).castSucc = 0 := by
      rw [DiscretePartition.snoc_cut_castSucc]; exact DiscretePartition.cut_zero _
    have hc1 : ((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (0 : Fin 2).succ = i := by
      rw [show (0 : Fin 2).succ = (Fin.last 1).castSucc from rfl,
        DiscretePartition.snoc_cut_castSucc, DiscretePartition.cut_last]
    change intervalSum w (((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (0 : Fin 2).castSucc)
      (((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (0 : Fin 2).succ) = intervalSum w 0 i
    rw [hc0, hc1]
  · dsimp only [P, algSolGeneralCandPartition]
    rw [DiscretePartition.regionSum_eq]
    have hc1 : ((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (1 : Fin 2).castSucc = i := by
      rw [show (1 : Fin 2).castSucc = (Fin.last 1).castSucc from rfl,
        DiscretePartition.snoc_cut_castSucc, DiscretePartition.cut_last]
    have hc2 : ((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (1 : Fin 2).succ = 3 := by
      rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, DiscretePartition.cut_last]
    change intervalSum w (((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (1 : Fin 2).castSucc)
      (((dpPartition g h i 1 (le_refl 1) hi1).snoc hi2).cut (1 : Fin 2).succ) = intervalSum w i 3
    rw [hc1, hc2]

/-- Compiling counterexample to literal Algorithm 3 lines 761 and 774 (`main.tex:761, 774`):
1. Initializing `MinSpaceUsed ← ∞` (`⊤ : WithTop ℝ`) and testing `MinSpaceUsed < SpaceUsed`
   never succeeds for any finite real `s : ℝ` (`¬ ((⊤ : WithTop ℝ) < (s : WithTop ℝ))`).
2. Even after finite initialization at the first candidate split `i = 1`, on the concrete
   3-segment, 2-region instance `g = ![1/6, 1/6, 2/3]`, `h = ![1/3, 1/3, 1/3]`, `F = 1/2`,
   `S_size = 1`, `c = 1`, split `i = 2` achieves strictly smaller backup space (`2/3`) than
   split `i = 1` (`> 5/6`), so the literal `<` update retains the strictly suboptimal split `i = 1`.
-/
theorem algSolGeneral_literal_comparison_counterexample :
    (∀ s : ℝ, ¬ ((⊤ : WithTop ℝ) < (s : WithTop ℝ))) ∧
    (let g : Fin 3 → ℝ := ![1 / 6, 1 / 6, 2 / 3]
     let h : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     algSolGeneralCandSpace 1 1 g h (1 / 2) 1 2 (le_refl 1) (by omega) (by omega) = 2 / 3 ∧
     algSolGeneralCandSpace 1 1 g h (1 / 2) 1 2 (le_refl 1) (by omega) (by omega) <
       algSolGeneralCandSpace 1 1 g h (1 / 2) 1 1 (le_refl 1) (le_refl 1) (by omega)) := by
  refine ⟨fun s ↦ not_top_lt, ?_⟩
  intro g h
  -- Candidate 2: partition {0, 1} ∪ {2} gives g = (1/3, 2/3), h = (2/3, 1/3)
  let P2 := algSolGeneralCandPartition g h 1 2 (le_refl 1) (by omega) (by omega)
  have hP2_g : P2.regionSum g = ![1 / 3, 2 / 3] := by
    obtain ⟨h0, h1⟩ := candPartition_fin3_regionSum g h g 2 (by omega) (by omega)
    ext i
    fin_cases i
    · change P2.regionSum g 0 = 1 / 3
      rw [h0, ← intervalSum_add g (by omega : 0 ≤ 1) (by omega : 1 ≤ 2),
        intervalSum_singleton g (by omega), intervalSum_singleton g (by omega)]
      norm_num [g]
    · change P2.regionSum g 1 = 2 / 3
      rw [h1, intervalSum_singleton g (by omega)]
      rfl
  have hP2_h : P2.regionSum h = ![2 / 3, 1 / 3] := by
    obtain ⟨h0, h1⟩ := candPartition_fin3_regionSum g h h 2 (by omega) (by omega)
    ext i
    fin_cases i
    · change P2.regionSum h 0 = 2 / 3
      rw [h0, ← intervalSum_add h (by omega : 0 ≤ 1) (by omega : 1 ≤ 2),
        intervalSum_singleton h (by omega), intervalSum_singleton h (by omega)]
      norm_num [h]
    · change P2.regionSum h 1 = 1 / 3
      rw [h1, intervalSum_singleton h (by omega)]
      rfl
  have hP2_rel_le1 : ∀ i : Fin 2, P2.regionSum g i * (1 / 2) / P2.regionSum h i ≤ 1 := by
    intro i; rw [hP2_g, hP2_h]; fin_cases i <;> norm_num
  have hP2_space : algSolGeneralCandSpace 1 1 g h (1 / 2) 1 2 (le_refl 1) (by omega) (by omega) =
      2 / 3 := by
    unfold algSolGeneralCandSpace partitionOptSpace
    change backupSpace 1 1 (P2.regionSum g) (optimalFPR (P2.regionSum g) (P2.regionSum h) (1 / 2)) =
      2 / 3
    rw [optimalFPR_eq_relaxed_of_le_one (by omega) hP2_rel_le1, backupSpace_eq_sum,
      hP2_g, hP2_h, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 : ℝ) / (1 / 3 * (1 / 2) / (2 / 3)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2 : (1 : ℝ) / (2 / 3 * (1 / 2) / (1 / 3)) = 1 := by norm_num
    rw [h1, h2, Real.logb_pow, Real.logb_self_eq_one (by norm_num), Real.logb_one]
    norm_num
  -- Candidate 1: partition {0} ∪ {1, 2} gives g = (1/6, 5/6), h = (1/3, 2/3)
  let P1 := algSolGeneralCandPartition g h 1 1 (le_refl 1) (le_refl 1) (by omega)
  have hP1_g : P1.regionSum g = ![1 / 6, 5 / 6] := by
    obtain ⟨h0, h1⟩ := candPartition_fin3_regionSum g h g 1 (le_refl 1) (by omega)
    ext i
    fin_cases i
    · change P1.regionSum g 0 = 1 / 6
      rw [h0, intervalSum_singleton g (by omega)]
      rfl
    · change P1.regionSum g 1 = 5 / 6
      rw [h1, ← intervalSum_add g (by omega : 1 ≤ 2) (by omega : 2 ≤ 3),
        intervalSum_singleton g (by omega), intervalSum_singleton g (by omega)]
      norm_num [g]
  have hP1_h : P1.regionSum h = ![1 / 3, 2 / 3] := by
    obtain ⟨h0, h1⟩ := candPartition_fin3_regionSum g h h 1 (le_refl 1) (by omega)
    ext i
    fin_cases i
    · change P1.regionSum h 0 = 1 / 3
      rw [h0, intervalSum_singleton h (by omega)]
      rfl
    · change P1.regionSum h 1 = 2 / 3
      rw [h1, ← intervalSum_add h (by omega : 1 ≤ 2) (by omega : 2 ≤ 3),
        intervalSum_singleton h (by omega), intervalSum_singleton h (by omega)]
      norm_num [h]
  have hP1_rel_le1 : ∀ i : Fin 2, P1.regionSum g i * (1 / 2) / P1.regionSum h i ≤ 1 := by
    intro i; rw [hP1_g, hP1_h]; fin_cases i <;> norm_num
  have hP1_gt : 2 / 3 <
      algSolGeneralCandSpace 1 1 g h (1 / 2) 1 1 (le_refl 1) (le_refl 1) (by omega) := by
    unfold algSolGeneralCandSpace partitionOptSpace
    change 2 / 3 <
      backupSpace 1 1 (P1.regionSum g) (optimalFPR (P1.regionSum g) (P1.regionSum h) (1 / 2))
    rw [optimalFPR_eq_relaxed_of_le_one (by omega) hP1_rel_le1, backupSpace_eq_sum,
      hP1_g, hP1_h, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 : ℝ) / (1 / 6 * (1 / 2) / (1 / 3)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2 : (1 : ℝ) / (5 / 6 * (1 / 2) / (2 / 3)) = 8 / 5 := by norm_num
    rw [h1, h2, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    have hlog85 : 3 / 5 < Real.logb 2 (8 / 5) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      have hpow : ((2 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) < ((8 / 5 : ℝ) ^ (5 : ℕ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow
    linarith
  exact ⟨hP2_space, by linarith⟩

end Papers.arxiv_2006_03176
