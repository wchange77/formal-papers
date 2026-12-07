module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.JetDAE
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Sound ODE Code-Lists, Sub-ODE DAEs, and Structural Amenability

Formalization of Section 2.2 and Section 4.1 of Nedialkov and Pryce (`arXiv:2503.21078v1`).
Given a sound scalar assignment
code-list `C : ODECodeList 𝕜 n N` for an `n`-state ODE in `N` variables, we formalize forward
evaluation `evalCodeList`, the base DAE `G = 0` (`codeListBaseDAE`), the sub-ODE DAE `H = 0`
(`codeListSubDAE`) and its `N × N` signature matrix `codeListSig`, valid normalized offsets
(`codeListOffsetsC`, `codeListOffsetsD`), the diagonal HVT (`sigVal = n + |subRows|`), unit lower
triangularity (`det = 1`) of `systemJacobian`, and universal `S`-amenability.

## Main declarations

* Code-lists & DAEs: `Papers.arxiv_2503_21078.ODECodeList`,
  `Papers.arxiv_2503_21078.IsSoundODECodeList`, `Papers.arxiv_2503_21078.HasTimeAliasRow`,
  `Papers.arxiv_2503_21078.evalCodeList`, `Papers.arxiv_2503_21078.codeListBaseDAE`,
  `Papers.arxiv_2503_21078.codeListSubDAE`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_codeListBaseDAE_iff`,
  `Papers.arxiv_2503_21078.codeListSig`,
  `Papers.arxiv_2503_21078.hasSignatureBound_codeListSubDAE`.
* Offsets, diagonal HVT, unit lower-triangular Jacobian & `S`-amenability:
  `Papers.arxiv_2503_21078.codeListOffsetsC`, `Papers.arxiv_2503_21078.codeListOffsetsD`,
  `Papers.arxiv_2503_21078.isTightOffsets_codeListSig`,
  `Papers.arxiv_2503_21078.isNormalizedOffsets_codeListOffsetsC`,
  `Papers.arxiv_2503_21078.isHighestValTransversal_codeListSig_refl`,
  `Papers.arxiv_2503_21078.sigVal_codeListSig`,
  `Papers.arxiv_2503_21078.isLowerTriangular_systemJacobian_codeListSubDAE`,
  `Papers.arxiv_2503_21078.det_systemJacobian_codeListSubDAE`,
  `Papers.arxiv_2503_21078.isSAmenableAt_codeListSubDAE`,
  `Papers.arxiv_2503_21078.codeList_main_theorem`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* `\label{ss:codelists}`, `\label{eq:cl_DAE1}`–`\label{eq:cl_DAE5}`:
  `ODECodeList`, `IsSoundODECodeList`, `HasTimeAliasRow`, `evalCodeList`, `codeListBaseDAE`,
  `codeListSubDAE`, `isJetDAESolutionOn_codeListBaseDAE_iff`, `codeListSig`,
  `hasSignatureBound_codeListSubDAE`.
* `\label{eq:cl_DAE6}`, `\label{th:main1}`: `codeListOffsetsC`, `codeListOffsetsD`,
  `isTightOffsets_codeListSig`, `isNormalizedOffsets_codeListOffsetsC`,
  `isHighestValTransversal_codeListSig_refl`, `sigVal_codeListSig`,
  `systemJacobian_codeListSubDAE_diag`, `isLowerTriangular_systemJacobian_codeListSubDAE`,
  `det_systemJacobian_codeListSubDAE`, `isSAmenableWith_codeListSubDAE`,
  `isSAmenableAt_codeListSubDAE`, `codeList_main_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Sound ODE code-lists, forward evaluation, and DAEs `G = 0` and `H = 0` -/

/-- Pure-data representation of an `N`-variable assignment code-list for an `n`-state ODE over a
scalar type `𝕜`, together with optional sub-ODE block replacements on `subRows`. -/
@[ext]
structure ODECodeList (𝕜 : Type*) (n N : ℕ) where
  /-- Output variable index `out(i) ∈ Fin N` defining `x_i' = x_{out(i)}` for state `i : Fin n`. -/
  outIdx : Fin n → Fin N
  /-- Intermediate rows (`≥ n`) replaced by sub-ODE differential equations. -/
  subRows : Finset (Fin N)
  /-- Sub-ODE block `J ⊆ subRows` containing a sub-ODE row `j`. -/
  blockOf : Fin N → Finset (Fin N)
  /-- Scalar input variable index `i(J)` of the sub-ODE block containing row `j`. -/
  uIdx : Fin N → Fin N
  /-- Right-hand side assignment `φ_i(t, x)` for an ordinary intermediate row `i`. -/
  phi : Fin N → 𝕜 → (Fin N → 𝕜) → 𝕜
  /-- Scalar base function component `g_j(u)` for a sub-ODE row `j ∈ subRows` in `G = 0`. -/
  baseG : Fin N → 𝕜 → 𝕜
  /-- Differential multiplier `χ_j(u, x_J)` for a sub-ODE row `j ∈ subRows` in `H = 0`. -/
  chi : Fin N → 𝕜 → (Fin N → 𝕜) → 𝕜

section Soundness

variable {𝕜 : Type*} {n N : ℕ}

/-- An `ODECodeList` is sound when sub-ODE rows lie in `{n, ..., N - 1}` and are partitioned into
blocks `blockOf j` sharing a common strictly preceding scalar input `uIdx j < k`, each ordinary
row `i` (`n ≤ i`, `i ∉ subRows`) is independent of coordinates `k ≥ i`, and each sub-ODE factor
`chi j u y` is independent of coordinates `k ∉ blockOf j`. -/
def IsSoundODECodeList (C : ODECodeList 𝕜 n N) : Prop :=
  (∀ j ∈ C.subRows, n ≤ j.1) ∧ (∀ j ∈ C.subRows, j ∈ C.blockOf j) ∧
  (∀ j ∈ C.subRows, C.blockOf j ⊆ C.subRows) ∧
  (∀ j ∈ C.subRows, ∀ k ∈ C.blockOf j, C.blockOf k = C.blockOf j) ∧
  (∀ j ∈ C.subRows, ∀ k ∈ C.blockOf j, C.uIdx k = C.uIdx j) ∧ (∀ j ∈ C.subRows, C.uIdx j < j) ∧
  (∀ i : Fin N, n ≤ i.1 → i ∉ C.subRows →
    ∀ k : Fin N, i ≤ k → ∀ t y w, C.phi i t (Function.update y k w) = C.phi i t y) ∧
  (∀ j ∈ C.subRows, ∀ k ∉ C.blockOf j, ∀ u y w, C.chi j u (Function.update y k w) = C.chi j u y)
theorem isSoundODECodeList_def (C : ODECodeList 𝕜 n N) : IsSoundODECodeList C =
    ((∀ j ∈ C.subRows, n ≤ j.1) ∧ (∀ j ∈ C.subRows, j ∈ C.blockOf j) ∧
      (∀ j ∈ C.subRows, C.blockOf j ⊆ C.subRows) ∧
      (∀ j ∈ C.subRows, ∀ k ∈ C.blockOf j, C.blockOf k = C.blockOf j) ∧
      (∀ j ∈ C.subRows, ∀ k ∈ C.blockOf j, C.uIdx k = C.uIdx j) ∧ (∀ j ∈ C.subRows, C.uIdx j < j) ∧
      (∀ i : Fin N, n ≤ i.1 → i ∉ C.subRows →
        ∀ k : Fin N, i ≤ k → ∀ t y w, C.phi i t (Function.update y k w) = C.phi i t y) ∧
      (∀ j ∈ C.subRows, ∀ k ∉ C.blockOf j,
        ∀ u y w, C.chi j u (Function.update y k w) = C.chi j u y)) := rfl
@[simp, grind =] theorem isSoundODECodeList_iff {C : ODECodeList 𝕜 n N} : IsSoundODECodeList C ↔
    (∀ j ∈ C.subRows, n ≤ j.1) ∧ (∀ j ∈ C.subRows, j ∈ C.blockOf j) ∧
    (∀ j ∈ C.subRows, C.blockOf j ⊆ C.subRows) ∧
    (∀ j ∈ C.subRows, ∀ k ∈ C.blockOf j, C.blockOf k = C.blockOf j) ∧
    (∀ j ∈ C.subRows, ∀ k ∈ C.blockOf j, C.uIdx k = C.uIdx j) ∧ (∀ j ∈ C.subRows, C.uIdx j < j) ∧
    (∀ i : Fin N, n ≤ i.1 → i ∉ C.subRows →
      ∀ k : Fin N, i ≤ k → ∀ t y w, C.phi i t (Function.update y k w) = C.phi i t y) ∧
    (∀ j ∈ C.subRows, ∀ k ∉ C.blockOf j,
      ∀ u y w, C.chi j u (Function.update y k w) = C.chi j u y) := Iff.rfl

theorem IsSoundODECodeList.subRows_ge {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {j : Fin N} (hj : j ∈ C.subRows) : n ≤ j.1 := hC.1 j hj
theorem IsSoundODECodeList.notMem_subRows_of_lt {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) {i : Fin N} (hi : i.1 < n) : i ∉ C.subRows :=
  fun hmem ↦ (hC.subRows_ge hmem).not_gt hi
theorem IsSoundODECodeList.mem_blockOf {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {j : Fin N} (hj : j ∈ C.subRows) : j ∈ C.blockOf j := hC.2.1 j hj
theorem IsSoundODECodeList.blockOf_subset {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {j : Fin N} (hj : j ∈ C.subRows) : C.blockOf j ⊆ C.subRows := hC.2.2.1 j hj
theorem IsSoundODECodeList.blockOf_eq {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {j k : Fin N} (hj : j ∈ C.subRows) (hk : k ∈ C.blockOf j) : C.blockOf k = C.blockOf j :=
  hC.2.2.2.1 j hj k hk
theorem IsSoundODECodeList.uIdx_eq_of_mem_blockOf {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) {j k : Fin N} (hj : j ∈ C.subRows) (hk : k ∈ C.blockOf j) :
    C.uIdx k = C.uIdx j := hC.2.2.2.2.1 j hj k hk
theorem IsSoundODECodeList.uIdx_lt {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {j : Fin N} (hj : j ∈ C.subRows) : C.uIdx j < j := hC.2.2.2.2.2.1 j hj
theorem IsSoundODECodeList.uIdx_lt_of_mem_blockOf {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) {j k : Fin N} (hj : j ∈ C.subRows) (hk : k ∈ C.blockOf j) :
    C.uIdx j < k := hC.uIdx_eq_of_mem_blockOf hj hk ▸ hC.uIdx_lt (hC.blockOf_subset hj hk)
theorem IsSoundODECodeList.phi_update_of_le {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {i k : Fin N} (hi : n ≤ i.1) (hsub : i ∉ C.subRows) (hik : i ≤ k) (t : 𝕜) (y : Fin N → 𝕜)
    (w : 𝕜) : C.phi i t (Function.update y k w) = C.phi i t y :=
  hC.2.2.2.2.2.2.1 i hi hsub k hik t y w
theorem IsSoundODECodeList.chi_update_of_notMem {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) {j k : Fin N} (hj : j ∈ C.subRows) (hk : k ∉ C.blockOf j)
    (u : 𝕜) (y : Fin N → 𝕜) (w : 𝕜) : C.chi j u (Function.update y k w) = C.chi j u y :=
  hC.2.2.2.2.2.2.2 j hj k hk u y w

private lemma apply_eq_of_update_indep {ι α β : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → α) → β} {P : ι → Prop}
    (hind : ∀ k, ¬ P k → ∀ y w, f (Function.update y k w) = f y)
    {y₁ y₂ : ι → α} (heq : ∀ k, P k → y₁ k = y₂ k) : f y₁ = f y₂ := by
  cases nonempty_fintype ι; classical
  suffices ∀ (s : Finset ι) (y : ι → α),
      (∀ k, y k ≠ y₂ k → k ∈ s) → (∀ k, P k → y k = y₂ k) → f y = f y₂ by
    exact this Finset.univ y₁ (fun k _ ↦ Finset.mem_univ k) heq
  intro s; induction s using Finset.induction_on with
  | empty =>
    exact fun y hy _ ↦ (funext fun k ↦ by_contra fun hne ↦ Finset.notMem_empty k (hy k hne)) ▸ rfl
  | insert a s _ ih =>
    intro y hy hP; by_cases hya : y a = y₂ a
    · exact ih y (fun k hk ↦ (Finset.mem_insert.mp (hy k hk)).resolve_left
        (fun hka ↦ hk (hka ▸ hya))) hP
    · have haP : ¬ P a := fun hp ↦ hya (hP a hp)
      rw [← hind a haP y (y₂ a)]
      refine ih (Function.update y a (y₂ a)) (fun k hk ↦ ?_) (fun k hp ↦ ?_)
      · by_cases hka : k = a
        · subst hka; exact absurd (Function.update_self k (y₂ k) y) hk
        · rw [Function.update_of_ne hka] at hk
          exact (Finset.mem_insert.mp (hy k hk)).resolve_left hka
      · by_cases hka : k = a
        · subst hka; exact absurd hp haP
        · rw [Function.update_of_ne hka]; exact hP k hp

/-- Prefix congruence for an ordinary row `i`: `C.phi i t y` depends only on `y k` for `k < i`. -/
theorem IsSoundODECodeList.phi_congr_of_lt {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {i : Fin N} (hi : n ≤ i.1) (hsub : i ∉ C.subRows) (t : 𝕜) {y₁ y₂ : Fin N → 𝕜}
    (heq : ∀ k < i, y₁ k = y₂ k) : C.phi i t y₁ = C.phi i t y₂ :=
  apply_eq_of_update_indep (P := (· < i))
    (fun _ hk y w ↦ hC.phi_update_of_le hi hsub (not_lt.mp hk) t y w) heq

/-- Block congruence for a sub-ODE row `j`: `C.chi j u y` depends only on `y k` for
`k ∈ C.blockOf j`. -/
theorem IsSoundODECodeList.chi_congr_of_mem_blockOf {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) {j : Fin N} (hj : j ∈ C.subRows) (u : 𝕜) {y₁ y₂ : Fin N → 𝕜}
    (heq : ∀ k ∈ C.blockOf j, y₁ k = y₂ k) : C.chi j u y₁ = C.chi j u y₂ :=
  apply_eq_of_update_indep (P := (· ∈ C.blockOf j))
    (fun _ hk y w ↦ hC.chi_update_of_notMem hj hk u y w) heq

/-- Predicate asserting that row `⟨n, hn⟩` is an ordinary time-alias row `x_n = t`
(`φ_n(t, y) = t`), matching the `x_{n+1} := t` convention in scalar-assignment code-lists. -/
def HasTimeAliasRow (C : ODECodeList 𝕜 n N) (hn : n < N) : Prop :=
  ⟨n, hn⟩ ∉ C.subRows ∧ ∀ t y, C.phi ⟨n, hn⟩ t y = t
theorem hasTimeAliasRow_def (C : ODECodeList 𝕜 n N) (hn : n < N) :
    HasTimeAliasRow C hn = (⟨n, hn⟩ ∉ C.subRows ∧ ∀ t y, C.phi ⟨n, hn⟩ t y = t) := rfl
@[simp, grind =] theorem hasTimeAliasRow_iff {C : ODECodeList 𝕜 n N} {hn : n < N} :
    HasTimeAliasRow C hn ↔ ⟨n, hn⟩ ∉ C.subRows ∧ ∀ t y, C.phi ⟨n, hn⟩ t y = t := Iff.rfl

end Soundness

section EvalAndDAE

variable {𝕜 : Type*} {n N : ℕ}

/-- Forward single-assignment evaluation of an `ODECodeList` from time `t` and initial state
vector `x₀ : Fin n → 𝕜`, defined by well-founded recursion on `Fin N`. -/
def evalCodeList [Zero 𝕜] (C : ODECodeList 𝕜 n N) (t : 𝕜) (x₀ : Fin n → 𝕜) : Fin N → 𝕜 :=
  WellFounded.fix (wellFounded_lt (α := Fin N)) fun i rec ↦
    if hi : i.1 < n then x₀ ⟨i.1, hi⟩
    else if i ∈ C.subRows then
      if hu : C.uIdx i < i then C.baseG i (rec (C.uIdx i) hu) else C.baseG i 0
    else C.phi i t (fun k ↦ if hk : k < i then rec k hk else 0)
theorem evalCodeList_def [Zero 𝕜] (C : ODECodeList 𝕜 n N) (t : 𝕜) (x₀ : Fin n → 𝕜) :
    evalCodeList C t x₀ = WellFounded.fix (wellFounded_lt (α := Fin N)) fun i rec ↦
      if hi : i.1 < n then x₀ ⟨i.1, hi⟩
      else if i ∈ C.subRows then
        if hu : C.uIdx i < i then C.baseG i (rec (C.uIdx i) hu) else C.baseG i 0
      else C.phi i t (fun k ↦ if hk : k < i then rec k hk else 0) := rfl

private lemma evalCodeList_step [Zero 𝕜] (C : ODECodeList 𝕜 n N) (t : 𝕜) (x₀ : Fin n → 𝕜)
    (i : Fin N) : evalCodeList C t x₀ i =
      if hi : i.1 < n then x₀ ⟨i.1, hi⟩
      else if i ∈ C.subRows then
        if C.uIdx i < i then C.baseG i (evalCodeList C t x₀ (C.uIdx i)) else C.baseG i 0
      else C.phi i t (fun k ↦ if k < i then evalCodeList C t x₀ k else 0) := by
  rw [evalCodeList_def, WellFounded.fix_eq]; split_ifs <;> rfl

@[simp, grind =] theorem evalCodeList_of_lt [Zero 𝕜] (C : ODECodeList 𝕜 n N) (t : 𝕜)
    (x₀ : Fin n → 𝕜) {i : Fin N} (hi : i.1 < n) : evalCodeList C t x₀ i = x₀ ⟨i.1, hi⟩ := by
  rw [evalCodeList_step]; simp [hi]

theorem evalCodeList_of_ordinary [Zero 𝕜] {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    (t : 𝕜) (x₀ : Fin n → 𝕜) {i : Fin N} (hi : n ≤ i.1) (hsub : i ∉ C.subRows) :
    evalCodeList C t x₀ i = C.phi i t (evalCodeList C t x₀) := by
  rw [evalCodeList_step]; simp only [not_lt.mpr hi, ↓reduceDIte, hsub, ↓reduceIte]
  exact hC.phi_congr_of_lt hi hsub t fun k hk ↦ by simp [hk]

theorem evalCodeList_of_subRow [Zero 𝕜] {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    (t : 𝕜) (x₀ : Fin n → 𝕜) {j : Fin N} (hj : j ∈ C.subRows) :
    evalCodeList C t x₀ j = C.baseG j (evalCodeList C t x₀ (C.uIdx j)) := by
  rw [evalCodeList_step]; simp [not_lt.mpr (hC.subRows_ge hj), hj, hC.uIdx_lt hj]

theorem evalCodeList_of_hasTimeAliasRow [Zero 𝕜] {C : ODECodeList 𝕜 n N} {hn : n < N}
    (htime : HasTimeAliasRow C hn) (t : 𝕜) (x₀ : Fin n → 𝕜) :
    evalCodeList C t x₀ ⟨n, hn⟩ = t := by rw [evalCodeList_step]; simp [htime.1, htime.2]

/-- Unique forward-assignment characterization of `evalCodeList` for a sound code-list. -/
theorem eq_evalCodeList_iff [Zero 𝕜] {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    (t : 𝕜) (x₀ : Fin n → 𝕜) (y : Fin N → 𝕜) :
    y = evalCodeList C t x₀ ↔
      (∀ (i : Fin N) (hi : i.1 < n), y i = x₀ ⟨i.1, hi⟩) ∧
      (∀ i : Fin N, n ≤ i.1 → i ∉ C.subRows → y i = C.phi i t y) ∧
      (∀ j ∈ C.subRows, y j = C.baseG j (y (C.uIdx j))) := by
  refine ⟨fun hy ↦ hy ▸ ⟨fun _ hi ↦ evalCodeList_of_lt C t x₀ hi,
    fun _ hi hsub ↦ evalCodeList_of_ordinary hC t x₀ hi hsub,
    fun _ hj ↦ evalCodeList_of_subRow hC t x₀ hj⟩, fun ⟨hstate, hord, hsub⟩ ↦ funext fun i ↦ ?_⟩
  refine WellFounded.induction (C := fun m ↦ y m = evalCodeList C t x₀ m)
    (wellFounded_lt (α := Fin N)) i fun m ih ↦ ?_
  by_cases hm : m.1 < n
  · rw [hstate m hm, evalCodeList_of_lt C t x₀ hm]
  · have hmn : n ≤ m.1 := not_lt.mp hm
    by_cases hmsub : m ∈ C.subRows
    · rw [hsub m hmsub, ih (C.uIdx m) (hC.uIdx_lt hmsub), evalCodeList_of_subRow hC t x₀ hmsub]
    · rw [hord m hmn hmsub, hC.phi_congr_of_lt hmn hmsub t ih,
        evalCodeList_of_ordinary hC t x₀ hmn hmsub]

/-- Base jet DAE `G(t, X) = 0` associated to `C : ODECodeList 𝕜 n N` prior to sub-ODE insertion:
`X i 1 - X (outIdx i) 0` on ODE rows, `X j 0 - baseG j (X (uIdx j) 0)` on `subRows`, and
`X i 0 - phi i t (X · 0)` on ordinary intermediate rows. -/
def codeListBaseDAE [Sub 𝕜] (C : ODECodeList 𝕜 n N) (i : Fin N) (t : 𝕜)
    (X : Fin N → ℕ → 𝕜) : 𝕜 :=
  if hi : i.1 < n then X i 1 - X (C.outIdx ⟨i.1, hi⟩) 0
  else if i ∈ C.subRows then X i 0 - C.baseG i (X (C.uIdx i) 0)
  else X i 0 - C.phi i t (fun k ↦ X k 0)
theorem codeListBaseDAE_def [Sub 𝕜] (C : ODECodeList 𝕜 n N) (i : Fin N) (t : 𝕜)
    (X : Fin N → ℕ → 𝕜) : codeListBaseDAE C i t X =
      if hi : i.1 < n then X i 1 - X (C.outIdx ⟨i.1, hi⟩) 0
      else if i ∈ C.subRows then X i 0 - C.baseG i (X (C.uIdx i) 0)
      else X i 0 - C.phi i t (fun k ↦ X k 0) := rfl
@[simp, grind =] theorem codeListBaseDAE_of_lt [Sub 𝕜] (C : ODECodeList 𝕜 n N) {i : Fin N}
    (hi : i.1 < n) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListBaseDAE C i t X = X i 1 - X (C.outIdx ⟨i.1, hi⟩) 0 := by simp [codeListBaseDAE_def, hi]
theorem codeListBaseDAE_of_ordinary [Sub 𝕜] (C : ODECodeList 𝕜 n N) {i : Fin N}
    (hi : n ≤ i.1) (hsub : i ∉ C.subRows) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListBaseDAE C i t X = X i 0 - C.phi i t (fun k ↦ X k 0) := by
  simp [codeListBaseDAE_def, not_lt.mpr hi, hsub]
theorem codeListBaseDAE_of_subRow [Sub 𝕜] {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {j : Fin N} (hj : j ∈ C.subRows) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListBaseDAE C j t X = X j 0 - C.baseG j (X (C.uIdx j) 0) := by
  simp [codeListBaseDAE_def, not_lt.mpr (hC.subRows_ge hj), hj]
theorem codeListBaseDAE_of_hasTimeAliasRow [Sub 𝕜] {C : ODECodeList 𝕜 n N} {hn : n < N}
    (htime : HasTimeAliasRow C hn) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListBaseDAE C ⟨n, hn⟩ t X = X ⟨n, hn⟩ 0 - t := by
  rw [codeListBaseDAE_of_ordinary C le_rfl htime.1, htime.2]

/-- Sub-ODE jet DAE `H(t, X) = 0` obtained from `codeListBaseDAE C` by replacing every row
`j ∈ subRows` with `X j 1 - chi j (X (uIdx j) 0) (X · 0) * X (uIdx j) 1` and keeping `H_i = G_i`
outside `subRows`. -/
def codeListSubDAE [Sub 𝕜] [Mul 𝕜] (C : ODECodeList 𝕜 n N) (i : Fin N) (t : 𝕜)
    (X : Fin N → ℕ → 𝕜) : 𝕜 :=
  if i ∈ C.subRows then X i 1 - C.chi i (X (C.uIdx i) 0) (fun k ↦ X k 0) * X (C.uIdx i) 1
  else codeListBaseDAE C i t X
theorem codeListSubDAE_def [Sub 𝕜] [Mul 𝕜] (C : ODECodeList 𝕜 n N) (i : Fin N) (t : 𝕜)
    (X : Fin N → ℕ → 𝕜) : codeListSubDAE C i t X =
      if i ∈ C.subRows then X i 1 - C.chi i (X (C.uIdx i) 0) (fun k ↦ X k 0) * X (C.uIdx i) 1
      else codeListBaseDAE C i t X := rfl
@[simp, grind =] theorem codeListSubDAE_of_subRow [Sub 𝕜] [Mul 𝕜] (C : ODECodeList 𝕜 n N)
    {j : Fin N} (hj : j ∈ C.subRows) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListSubDAE C j t X =
      X j 1 - C.chi j (X (C.uIdx j) 0) (fun k ↦ X k 0) * X (C.uIdx j) 1 := by
  simp [codeListSubDAE_def, hj]
@[simp, grind =] theorem codeListSubDAE_of_notMem_subRows [Sub 𝕜] [Mul 𝕜] (C : ODECodeList 𝕜 n N)
    {i : Fin N} (hsub : i ∉ C.subRows) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListSubDAE C i t X = codeListBaseDAE C i t X := by simp [codeListSubDAE_def, hsub]
theorem codeListSubDAE_of_lt [Sub 𝕜] [Mul 𝕜] {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {i : Fin N} (hi : i.1 < n) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListSubDAE C i t X = X i 1 - X (C.outIdx ⟨i.1, hi⟩) 0 := by
  rw [codeListSubDAE_of_notMem_subRows C (hC.notMem_subRows_of_lt hi), codeListBaseDAE_of_lt C hi]
theorem codeListSubDAE_of_ordinary [Sub 𝕜] [Mul 𝕜] (C : ODECodeList 𝕜 n N) {i : Fin N}
    (hi : n ≤ i.1) (hsub : i ∉ C.subRows) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListSubDAE C i t X = X i 0 - C.phi i t (fun k ↦ X k 0) := by
  rw [codeListSubDAE_of_notMem_subRows C hsub, codeListBaseDAE_of_ordinary C hi hsub]
theorem codeListSubDAE_of_hasTimeAliasRow [Sub 𝕜] [Mul 𝕜] {C : ODECodeList 𝕜 n N}
    {hn : n < N} (htime : HasTimeAliasRow C hn) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    codeListSubDAE C ⟨n, hn⟩ t X = X ⟨n, hn⟩ 0 - t := by
  rw [codeListSubDAE_of_notMem_subRows C htime.1, codeListBaseDAE_of_hasTimeAliasRow htime]

end EvalAndDAE

section BaseDAESolution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n N : ℕ}

/-- An `N`-component trajectory `x : 𝕜 → Fin N → 𝕜` solves the base code-list DAE `G = 0` on `U`
if and only if at every `t ∈ U` it equals the forward evaluation `evalCodeList` of its first `n`
components and its first `n` components satisfy the ODE `x_i'(t) = x_{out(i)}(t)`. -/
theorem isJetDAESolutionOn_codeListBaseDAE_iff {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) (hnN : n ≤ N) {x : 𝕜 → Fin N → 𝕜} {U : Set 𝕜} :
    IsJetDAESolutionOn (codeListBaseDAE C) x U ↔
      ∀ t ∈ U, x t = evalCodeList C t (fun i ↦ x t ⟨i.1, i.2.trans_le hnN⟩) ∧
        ∀ i : Fin n, deriv (fun s ↦ x s ⟨i.1, i.2.trans_le hnN⟩) t =
          evalCodeList C t (fun k ↦ x t ⟨k.1, k.2.trans_le hnN⟩) (C.outIdx i) := by
  rw [isJetDAESolutionOn_iff]
  refine forall₂_congr fun t _ ↦ ⟨fun hsol ↦ ?_, fun ⟨heval, hode⟩ i ↦ ?_⟩
  · have heval : x t = evalCodeList C t (fun i ↦ x t ⟨i.1, i.2.trans_le hnN⟩) := by
      rw [eq_evalCodeList_iff hC]
      refine ⟨fun _ _ ↦ rfl, fun i hi hsub ↦ ?_, fun j hj ↦ ?_⟩
      · have h := hsol i; rw [codeListBaseDAE_of_ordinary C hi hsub, sub_eq_zero] at h
        simpa only [jetProlong_zero] using h
      · have h := hsol j; rw [codeListBaseDAE_of_subRow hC hj, sub_eq_zero] at h
        simpa only [jetProlong_zero] using h
    refine ⟨heval, fun i ↦ ?_⟩
    have h := hsol ⟨i.1, i.2.trans_le hnN⟩
    rw [codeListBaseDAE_of_lt C i.2, jetProlong_succ, sub_eq_zero] at h
    simp only [jetProlong_zero] at h; rw [h, ← heval]
  · by_cases hi : i.1 < n
    · rw [codeListBaseDAE_of_lt C hi, jetProlong_succ, sub_eq_zero]; simp only [jetProlong_zero]
      have h1 := hode ⟨i.1, hi⟩; rwa [← heval] at h1
    · have hin : n ≤ i.1 := not_lt.mp hi
      by_cases hsub : i ∈ C.subRows
      · rw [codeListBaseDAE_of_subRow hC hsub, sub_eq_zero]; simp only [jetProlong_zero]
        exact ((eq_evalCodeList_iff hC _ _ _).mp heval).2.2 i hsub
      · rw [codeListBaseDAE_of_ordinary C hin hsub, sub_eq_zero]; simp only [jetProlong_zero]
        exact ((eq_evalCodeList_iff hC _ _ _).mp heval).2.1 i hin hsub

/-- Lifting an `n`-state trajectory `x₀ : 𝕜 → Fin n → 𝕜` via `t ↦ evalCodeList C t (x₀ t)` solves
`G = 0` on `U` iff `x₀` solves the reduced ODE `x₀'(t)_i = (evalCodeList C t (x₀ t))_{out(i)}`. -/
theorem isJetDAESolutionOn_evalCodeList_iff {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    (hnN : n ≤ N) {x₀ : 𝕜 → Fin n → 𝕜} {U : Set 𝕜} :
    IsJetDAESolutionOn (codeListBaseDAE C) (fun t ↦ evalCodeList C t (x₀ t)) U ↔
      ∀ t ∈ U, ∀ i : Fin n, deriv (fun s ↦ x₀ s i) t = evalCodeList C t (x₀ t) (C.outIdx i) := by
  rw [isJetDAESolutionOn_codeListBaseDAE_iff hC hnN]; refine forall₂_congr fun t _ ↦ ?_
  have hproj : ∀ s, (fun k : Fin n ↦ evalCodeList C s (x₀ s) ⟨k.1, k.2.trans_le hnN⟩) = x₀ s :=
    fun s ↦ funext fun k ↦ evalCodeList_of_lt C s (x₀ s) k.2
  have hfun : ∀ i : Fin n,
      (fun s ↦ evalCodeList C s (x₀ s) ⟨i.1, i.2.trans_le hnN⟩) = fun s ↦ x₀ s i :=
    fun i ↦ funext fun s ↦ evalCodeList_of_lt C s (x₀ s) i.2
  simp only [hproj, hfun, true_and]

end BaseDAESolution

/-! ### Signature matrix `codeListSig`, offset vectors, and `S`-amenability -/

section SignatureAndOffsets

variable {𝕜 : Type*} {n N : ℕ}

/-- The `N × N` signature matrix `Σ` of `codeListSubDAE C`: in a sub-ODE row `j ∈ subRows`, entry
`1` at `k = j` and `k = uIdx j`, `0` at other `k ∈ blockOf j`, and `⊥` elsewhere; in an ODE row
`i < n`, `1` on the diagonal, `0` at `outIdx i` (`≠ i`), and `⊥` elsewhere; in an ordinary row
`i`, `0` for `k ≤ i` and `⊥` for `k > i`. -/
def codeListSig (C : ODECodeList 𝕜 n N) : Matrix (Fin N) (Fin N) (WithBot ℤ) :=
  Matrix.of fun i k ↦
    if i ∈ C.subRows then
      if k = i ∨ k = C.uIdx i then 1 else if k ∈ C.blockOf i then 0 else ⊥
    else if hi : i.1 < n then
      if k = i then 1 else if k = C.outIdx ⟨i.1, hi⟩ then 0 else ⊥
    else if k ≤ i then 0 else ⊥
theorem codeListSig_def (C : ODECodeList 𝕜 n N) :
    codeListSig C = Matrix.of fun i k ↦
      if i ∈ C.subRows then
        if k = i ∨ k = C.uIdx i then 1 else if k ∈ C.blockOf i then 0 else ⊥
      else if hi : i.1 < n then
        if k = i then 1 else if k = C.outIdx ⟨i.1, hi⟩ then 0 else ⊥
      else if k ≤ i then 0 else ⊥ := rfl
@[simp, grind =] theorem codeListSig_apply (C : ODECodeList 𝕜 n N) (i k : Fin N) :
    codeListSig C i k =
      if i ∈ C.subRows then
        if k = i ∨ k = C.uIdx i then 1 else if k ∈ C.blockOf i then 0 else ⊥
      else if hi : i.1 < n then
        if k = i then 1 else if k = C.outIdx ⟨i.1, hi⟩ then 0 else ⊥
      else if k ≤ i then 0 else ⊥ := rfl

/-- Equation offset vector `c` for `codeListSubDAE C`: `0` on ODE and sub-ODE rows, `1` on ordinary
rows. -/
def codeListOffsetsC (C : ODECodeList 𝕜 n N) : Fin N → ℤ :=
  fun i ↦ if i.1 < n ∨ i ∈ C.subRows then 0 else 1
theorem codeListOffsetsC_def (C : ODECodeList 𝕜 n N) :
    codeListOffsetsC C = fun i ↦ if i.1 < n ∨ i ∈ C.subRows then 0 else 1 := rfl
@[simp, grind =] theorem codeListOffsetsC_apply (C : ODECodeList 𝕜 n N) (i : Fin N) :
    codeListOffsetsC C i = if i.1 < n ∨ i ∈ C.subRows then 0 else 1 := rfl

/-- Variable offset vector `d` for `codeListSubDAE C`: identically `1` in all `N` columns. -/
def codeListOffsetsD {N : ℕ} : Fin N → ℤ := fun _ ↦ 1
theorem codeListOffsetsD_def {N : ℕ} : (codeListOffsetsD : Fin N → ℤ) = fun _ ↦ 1 := rfl
@[simp, grind =] theorem codeListOffsetsD_apply {N : ℕ} (j : Fin N) :
    (codeListOffsetsD : Fin N → ℤ) j = 1 := rfl

/-- `codeListSig C` has nonnegative finite entries (`1`, `0`, or `⊥`). -/
theorem isNonnegSignature_codeListSig (C : ODECodeList 𝕜 n N) :
    IsNonnegSignature (codeListSig C) := by
  rw [isNonnegSignature_iff]; intro i k; rw [codeListSig_apply]; split_ifs <;> simp

private lemma updateJet_zero_map {ι : Type*} [DecidableEq ι] (X : ι → ℕ → 𝕜) (k : ι)
    (w : 𝕜) : (fun m ↦ updateJet X k 0 w m 0) = Function.update (fun m ↦ X m 0) k w := by
  ext m; by_cases hm : m = k <;> [subst hm; skip] <;> simp [*]

private lemma updateJet_ord_eq_of_ne {ι : Type*} [DecidableEq ι] (X : ι → ℕ → 𝕜) (k : ι)
    {d e : ℕ} (hd : d ≠ e) (w : 𝕜) (m : ι) : updateJet X k d w m e = X m e := by
  by_cases hm : m = k <;>
    [exact hm ▸ updateJet_ne_ord hd.symm X k w; exact updateJet_ne_var hm X d e w]

/-- For any sound code-list `C`, `codeListSubDAE C` satisfies `HasSignatureBound` with
`codeListSig C`. -/
theorem hasSignatureBound_codeListSubDAE [Sub 𝕜] [Mul 𝕜] {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) : HasSignatureBound (codeListSubDAE C) (codeListSig C) := by
  rw [hasSignatureBound_iff]; refine ⟨isNonnegSignature_codeListSig C, fun i k d hlt t X w ↦ ?_⟩
  by_cases hisub : i ∈ C.subRows
  · simp only [codeListSig_apply, hisub, ↓reduceIte] at hlt
    simp only [codeListSubDAE_of_subRow C hisub]
    by_cases hku : k = i ∨ k = C.uIdx i
    · simp only [hku, ↓reduceIte] at hlt
      have hd_gt : (1 : ℤ) < (d : ℤ) := WithBot.coe_lt_coe.mp hlt
      have hd1 : d ≠ 1 := by omega
      have hd0 : d ≠ 0 := by omega
      simp only [updateJet_ord_eq_of_ne X k hd1 w, updateJet_ord_eq_of_ne X k hd0 w]
    · simp only [hku, ↓reduceIte] at hlt; push Not at hku; obtain ⟨hki, hku⟩ := hku
      rw [updateJet_ne_var hki.symm, updateJet_ne_var hku.symm, updateJet_ne_var hku.symm]
      by_cases hkblk : k ∈ C.blockOf i
      · simp only [hkblk, ↓reduceIte] at hlt
        have hd0 : d ≠ 0 := by have := WithBot.coe_lt_coe.mp hlt; omega
        simp only [updateJet_ord_eq_of_ne X k hd0 w]
      · by_cases hd0 : d = 0
        · subst hd0; rw [updateJet_zero_map, hC.chi_update_of_notMem hisub hkblk]
        · simp only [updateJet_ord_eq_of_ne X k hd0 w]
  · simp only [codeListSig_apply, hisub, ↓reduceIte] at hlt
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte] at hlt
      simp only [codeListSubDAE_of_notMem_subRows C hisub, codeListBaseDAE_of_lt C hi]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte] at hlt
        have hd_gt : (1 : ℤ) < (d : ℤ) := WithBot.coe_lt_coe.mp hlt
        rw [updateJet_ord_eq_of_ne X k (by omega) w, updateJet_ord_eq_of_ne X k (by omega) w]
      · simp only [hki, ↓reduceIte] at hlt; rw [updateJet_ne_var (Ne.symm hki)]
        by_cases hko : k = C.outIdx ⟨i.1, hi⟩
        · subst hko; simp only [↓reduceIte] at hlt
          have hd0 : d ≠ 0 := by have := WithBot.coe_lt_coe.mp hlt; omega
          rw [updateJet_ne_ord hd0.symm]
        · rw [updateJet_ne_var (Ne.symm hko)]
    · simp only [hi, ↓reduceDIte] at hlt
      have hin : n ≤ i.1 := not_lt.mp hi; simp only [codeListSubDAE_of_ordinary C hin hisub]
      by_cases hki : k ≤ i
      · simp only [hki, ↓reduceIte] at hlt
        have hd0 : d ≠ 0 := by have := WithBot.coe_lt_coe.mp hlt; omega
        simp only [updateJet_ord_eq_of_ne X k hd0 w]
      · have hik : i < k := not_le.mp hki; rw [updateJet_ne_var hik.ne]
        by_cases hd0 : d = 0
        · subst hd0; rw [updateJet_zero_map, hC.phi_update_of_le hin hisub hik.le]
        · simp only [updateJet_ord_eq_of_ne X k hd0 w]

/-- `(codeListOffsetsC C, codeListOffsetsD)` is feasible for `codeListSig C`. -/
theorem isFeasibleOffsets_codeListSig (C : ODECodeList 𝕜 n N) :
    IsFeasibleOffsets (codeListSig C) (codeListOffsetsC C) codeListOffsetsD := by
  rw [isFeasibleOffsets_iff]; refine ⟨fun i ↦ ?_, fun i k ↦ ?_⟩
  · rw [codeListOffsetsC_apply]; split_ifs <;> omega
  · rw [codeListSig_apply, codeListOffsetsD_apply, codeListOffsetsC_apply]
    by_cases hisub : i ∈ C.subRows
    · simp only [hisub, or_true, ↓reduceIte, sub_zero]; split_ifs <;> simp
    · by_cases hi : i.1 < n <;>
        simp only [hisub, hi, true_or, or_self, ↓reduceIte, ↓reduceDIte, sub_zero, sub_self] <;>
        split_ifs <;> simp

/-- Diagonal primal-dual identity
`codeListSig C i i = codeListOffsetsD i - codeListOffsetsC C i`. -/
theorem codeListSig_diag (C : ODECodeList 𝕜 n N) (i : Fin N) :
    codeListSig C i i = ((codeListOffsetsD i - codeListOffsetsC C i : ℤ) : WithBot ℤ) := by
  rw [codeListSig_apply, codeListOffsetsD_apply, codeListOffsetsC_apply]
  by_cases hisub : i ∈ C.subRows <;> [simp [hisub]; by_cases hi : i.1 < n <;> simp [hisub, hi]]

/-- `(codeListOffsetsC C, codeListOffsetsD)` is a valid (tight) offset pair for `codeListSig C`. -/
theorem isTightOffsets_codeListSig (C : ODECodeList 𝕜 n N) :
    IsTightOffsets (codeListSig C) (codeListOffsetsC C) codeListOffsetsD :=
  isTightOffsets_of_diag_eq (isFeasibleOffsets_codeListSig C) (codeListSig_diag C)

/-- When `0 < n` and `n ≤ N`, `codeListOffsetsC C` is normalized (`min_i c_i = 0`). -/
theorem isNormalizedOffsets_codeListOffsetsC (C : ODECodeList 𝕜 n N) (hn : 0 < n) (hnN : n ≤ N) :
    IsNormalizedOffsets (codeListOffsetsC C) :=
  isNormalizedOffsets_iff.mpr ⟨(isFeasibleOffsets_codeListSig C).1,
    fun _ ↦ ⟨⟨0, hn.trans_le hnN⟩, by simp [hn]⟩⟩

/-- The main diagonal (`Equiv.refl (Fin N)`) is a highest-value transversal of `codeListSig C`. -/
theorem isHighestValTransversal_codeListSig_refl (C : ODECodeList 𝕜 n N) :
    IsHighestValTransversal (codeListSig C) (Equiv.refl (Fin N)) :=
  isHighestValTransversal_refl_of_diag_eq (isFeasibleOffsets_codeListSig C) (codeListSig_diag C)

/-- For a sound code-list `C` with `n ≤ N`, the structural value of `codeListSig C` equals
`n + C.subRows.card`. -/
theorem sigVal_codeListSig {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C) (hnN : n ≤ N) :
    sigVal (codeListSig C) = ((n + C.subRows.card : ℕ) : WithBot ℤ) := by
  rw [(isTightOffsets_iff.mp (isTightOffsets_codeListSig C)).2]; congr 1
  let odeSet : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < n
  have hmap : odeSet = (Finset.univ : Finset (Fin n)).map
      ⟨fun i ↦ ⟨i.1, i.2.trans_le hnN⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext j; simp only [odeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  have hdisj : Disjoint odeSet C.subRows := Finset.disjoint_left.mpr fun _ hi hsub ↦
    ((Finset.mem_filter.mp hi).2).not_ge (hC.subRows_ge hsub)
  have hterm : ∀ i : Fin N, (codeListOffsetsD : Fin N → ℤ) i - codeListOffsetsC C i =
      if i ∈ odeSet ∪ C.subRows then 1 else 0 := fun i ↦ by
    simp only [odeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      codeListOffsetsD_apply, codeListOffsetsC_apply]; split_ifs <;> rfl
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_union_of_disjoint hdisj,
    hmap, Finset.card_map, Finset.card_fin, Nat.cast_add]

end SignatureAndOffsets

section SystemJacobianMain

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n N : ℕ}

/-- Every diagonal entry of the system Jacobian of `codeListSubDAE C` with offsets
`(codeListOffsetsC C, codeListOffsetsD)` equals `1`. -/
theorem systemJacobian_codeListSubDAE_diag {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) (t : 𝕜) (X : Fin N → ℕ → 𝕜) (i : Fin N) :
    systemJacobian (codeListSubDAE C) (codeListOffsetsC C) codeListOffsetsD t X i i = 1 := by
  have hlin : ∀ c₀ a : 𝕜, deriv (fun w : 𝕜 ↦ w - c₀) a = 1 := fun c₀ a ↦ by
    simpa only [sub_zero] using ((hasDerivAt_id' a).sub_const c₀).deriv
  by_cases hisub : i ∈ C.subRows
  · have hfun : (fun w ↦ codeListSubDAE C i t (updateJet X i 1 w)) =
        fun w ↦ w - C.chi i (X (C.uIdx i) 0) (fun k ↦ X k 0) * X (C.uIdx i) 1 := by
      ext w; rw [codeListSubDAE_of_subRow C hisub, updateJet_apply_self]
      simp only [updateJet_ord_eq_of_ne X i one_ne_zero w]
      rw [updateJet_ne_var (hC.uIdx_lt hisub).ne]
    simp only [systemJacobian_apply, codeListOffsetsD_apply, codeListOffsetsC_apply, hisub,
      or_true, ↓reduceIte, sub_zero, zero_le_one, Int.toNat_one, partialJet_def, hfun, hlin]
  · by_cases hi : i.1 < n
    · have hfun : (fun w ↦ codeListSubDAE C i t (updateJet X i 1 w)) =
          fun w ↦ w - X (C.outIdx ⟨i.1, hi⟩) 0 := by
        ext w; rw [codeListSubDAE_of_notMem_subRows C hisub, codeListBaseDAE_of_lt C hi,
          updateJet_apply_self, updateJet_ord_eq_of_ne X i one_ne_zero w]
      simp only [systemJacobian_apply, codeListOffsetsD_apply, codeListOffsetsC_apply, hisub, hi,
        true_or, ↓reduceIte, sub_zero, zero_le_one, Int.toNat_one, partialJet_def, hfun, hlin]
    · have hin : n ≤ i.1 := not_lt.mp hi
      have hfun : (fun w ↦ codeListSubDAE C i t (updateJet X i 0 w)) =
          fun w ↦ w - C.phi i t (fun k ↦ X k 0) := by
        ext w; rw [codeListSubDAE_of_ordinary C hin hisub, updateJet_apply_self, updateJet_zero_map,
          hC.phi_update_of_le hin hisub le_rfl]
      simp only [systemJacobian_apply, codeListOffsetsD_apply, codeListOffsetsC_apply, hisub, hi,
        or_self, ↓reduceIte, sub_self, le_refl, Int.toNat_zero, partialJet_def, hfun, hlin]

/-- Every superdiagonal entry (`i < k`) of the system Jacobian of `codeListSubDAE C` vanishes. -/
theorem systemJacobian_codeListSubDAE_eq_zero_of_lt {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) (t : 𝕜) (X : Fin N → ℕ → 𝕜) {i k : Fin N} (hik : i < k) :
    systemJacobian (codeListSubDAE C) (codeListOffsetsC C) codeListOffsetsD t X i k = 0 := by
  refine systemJacobian_eq_zero_of_lt (hasSignatureBound_codeListSubDAE hC) ?_ t X
  rw [codeListSig_apply, codeListOffsetsD_apply, codeListOffsetsC_apply]
  by_cases hisub : i ∈ C.subRows
  · have hku : ¬ (k = i ∨ k = C.uIdx i) := by
      rintro (rfl | rfl) <;> [exact hik.false; exact (hik.trans (hC.uIdx_lt hisub)).false]
    simp only [hisub, or_true, ↓reduceIte, hku, sub_zero]; split_ifs <;> simp
  · by_cases hi : i.1 < n
    · simp only [hisub, hi, true_or, ↓reduceIte, ↓reduceDIte, hik.ne', sub_zero]; split_ifs <;> simp
    · simp only [hisub, hi, or_self, ↓reduceIte, ↓reduceDIte, not_le.mpr hik, sub_self]
      exact WithBot.bot_lt_coe 0

/-- The system Jacobian of `codeListSubDAE C` with `(codeListOffsetsC C, codeListOffsetsD)` is
lower triangular (`Matrix.IsLowerTriangular`). -/
theorem isLowerTriangular_systemJacobian_codeListSubDAE {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    (systemJacobian (codeListSubDAE C)
      (codeListOffsetsC C) codeListOffsetsD t X).IsLowerTriangular :=
  fun _ _ hik ↦ systemJacobian_codeListSubDAE_eq_zero_of_lt hC t X hik

/-- Because the system Jacobian is unit lower triangular, its determinant is identically `1`. -/
theorem det_systemJacobian_codeListSubDAE {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    (systemJacobian (codeListSubDAE C) (codeListOffsetsC C) codeListOffsetsD t X).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_systemJacobian_codeListSubDAE hC t X)]
  simp_rw [systemJacobian_codeListSubDAE_diag hC t X, Finset.prod_const_one]

/-- Any sound code-list DAE `codeListSubDAE C` is `S`-amenable with offsets
`(codeListOffsetsC C, codeListOffsetsD)` at every jet point `(t, X)`. -/
theorem isSAmenableWith_codeListSubDAE {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    (t : 𝕜) (X : Fin N → ℕ → 𝕜) :
    IsSAmenableWith (codeListSubDAE C) (codeListSig C)
      (codeListOffsetsC C) codeListOffsetsD t X :=
  isSAmenableWith_iff.mpr ⟨hasSignatureBound_codeListSubDAE hC, isTightOffsets_codeListSig C,
    by rw [det_systemJacobian_codeListSubDAE hC]; exact one_ne_zero⟩

/-- Any sound code-list DAE `codeListSubDAE C` is `S`-amenable at every jet point `(t, X)`. -/
theorem isSAmenableAt_codeListSubDAE {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    (t : 𝕜) (X : Fin N → ℕ → 𝕜) : IsSAmenableAt (codeListSubDAE C) (codeListSig C) t X :=
  isSAmenableAt_iff.mpr
    ⟨codeListOffsetsC C, codeListOffsetsD, isSAmenableWith_codeListSubDAE hC t X⟩

/-- **Main Structural Theorem for Sub-ODE Code-List DAEs**: for any sound `n`-state ODE code-list
`C` of length `N` (`0 < n`, `n ≤ N`), `(codeListOffsetsC C, codeListOffsetsD)` is tight and
normalized, `Equiv.refl (Fin N)` is an HVT with `sigVal = n + |subRows|`, `systemJacobian` is unit
lower triangular (`det = 1`), and `codeListSubDAE C` is universally `S`-amenable. -/
theorem codeList_main_theorem {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    (hn : 0 < n) (hnN : n ≤ N) :
    (IsTightOffsets (codeListSig C) (codeListOffsetsC C) codeListOffsetsD ∧
      IsNormalizedOffsets (codeListOffsetsC C)) ∧
    (IsHighestValTransversal (codeListSig C) (Equiv.refl (Fin N)) ∧
      sigVal (codeListSig C) = ((n + C.subRows.card : ℕ) : WithBot ℤ)) ∧
    (∀ t X,
      (systemJacobian (codeListSubDAE C)
        (codeListOffsetsC C) codeListOffsetsD t X).IsLowerTriangular ∧
      (∀ i, systemJacobian (codeListSubDAE C)
        (codeListOffsetsC C) codeListOffsetsD t X i i = 1) ∧
      (systemJacobian (codeListSubDAE C) (codeListOffsetsC C) codeListOffsetsD t X).det = 1) ∧
    (∀ t X, IsSAmenableWith (codeListSubDAE C) (codeListSig C)
        (codeListOffsetsC C) codeListOffsetsD t X ∧
      IsSAmenableAt (codeListSubDAE C) (codeListSig C) t X) :=
  ⟨⟨isTightOffsets_codeListSig C, isNormalizedOffsets_codeListOffsetsC C hn hnN⟩,
    ⟨isHighestValTransversal_codeListSig_refl C, sigVal_codeListSig hC hnN⟩,
    fun t X ↦ ⟨isLowerTriangular_systemJacobian_codeListSubDAE hC t X,
      systemJacobian_codeListSubDAE_diag hC t X, det_systemJacobian_codeListSubDAE hC t X⟩,
    fun t X ↦ ⟨isSAmenableWith_codeListSubDAE hC t X, isSAmenableAt_codeListSubDAE hC t X⟩⟩

end SystemJacobianMain

end Papers.arxiv_2503_21078
