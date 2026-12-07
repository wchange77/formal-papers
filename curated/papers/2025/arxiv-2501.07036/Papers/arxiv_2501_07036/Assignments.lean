module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Minh Hang Nguyen, Ami
   Paz, "A Simple Lower Bound for Set Agreement in Dynamic Networks", arXiv:2501.07036,
   https://arxiv.org/abs/2501.07036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
public import Papers.arxiv_2501_07036.KnowAll
public import Papers.arxiv_2501_07036.KuhnTriangulation
public import Papers.arxiv_2501_07036.Sperner
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Input Assignment, Process Assignment, View Indistinguishability, and Sperner Coloring

This module formalizes Sections 3.2, 3.3, and 3.4 (`main.tex:472-584`) of Fraigniaud, Nguyen,
and Paz (`arXiv:2501.07036`):

* The input configuration assignment `inp : V(T) → (Fin n → Fin (k + 1))` (`main.tex:474-479`).
* Corollary `corollary:inpAssignment` (`main.tex:508-510`) and Lemma `lem:inpAssignment`
  (`main.tex:484-506`), including both the compiling counterexample to the literal exact-size
  claim in the second bullet of `lem:inpAssignment` (`main.tex:488`) and the sharp repaired
  inequalities proved at `main.tex:505`.
* The process assignment `node : V(T) → Fin n` (`main.tex:514`) and Lemma `lem:view`
  (`main.tex:528-535`).
* The coloring `c` of Eq. (1) (`main.tex:543-545`) and Lemma `lem:SpernerCol`
  (`main.tex:566-584`).

## Main definitions

* `Papers.arxiv_2501_07036.inputAssignment`: assigns input configuration `inp(x)` to `x ∈ V(T)`.
* `Papers.arxiv_2501_07036.diffNodes`: set of processes with different inputs in two
  configurations.
* `Papers.arxiv_2501_07036.activeCoords`: set of positive coordinates `{x₁, ..., x_k} \ {0}` as
  nodes in `Fin n`.
* `Papers.arxiv_2501_07036.processAssignment`: assigns `node(x) ∈ Fin n` not dominated by
  `activeCoords x` in `H_t`.
* `Papers.arxiv_2501_07036.spernerColoring`: vertex coloring `c` from Eq. (1).

## Main results

* `Papers.arxiv_2501_07036.diffNodes_inputAssignment_sub`: Corollary `corollary:inpAssignment`
  (`main.tex:508-510`).
* `Papers.arxiv_2501_07036.card_diffNodes_consecutive`: Lemma `lem:inpAssignment`, first bullet
  (`main.tex:487`).
* `Papers.arxiv_2501_07036.diffNodes_kuhnAscVertex_subset`,
  `card_sdiff_diffNodes_kuhnAscVertex_le_one`, `card_diffNodes_kuhnAscVertex_le`,
  `card_diffNodes_kuhnAscVertex_eq_iff`: sharp repaired second bullet of `lem:inpAssignment`
  (`main.tex:488, 505`).
* `Papers.arxiv_2501_07036.inpAssignment_literal_exact_card_counterexample`: compiling
  counterexample on the paper's Figure 2(a) simplex (`n = 5, k = 2`) refuting the literal
  "|V_i| = i" and "|V_{i+1} \ V_i| = 1" wording of `main.tex:488`.
* `Papers.arxiv_2501_07036.fullInfoView_processAssignment_eq`: Lemma `lem:view`
  (`main.tex:528-535`).
* `Papers.arxiv_2501_07036.isSpernerColoring_spernerColoring`: Lemma `lem:SpernerCol`
  (`main.tex:566-584`).
-/

public section

namespace Papers.arxiv_2501_07036

open Set

/-- The input configuration `inp(x)` (`main.tex:474-479`): process `p : Fin n` (1-indexed node
`p.val + 1`) receives input `#{j : Fin k | p.val + 1 ≤ x j} ∈ {0, ..., k}`. -/
def inputAssignment (n k : ℕ) (x : Fin k → ℕ) (p : Fin n) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun j : Fin k ↦ p.val + 1 ≤ x j).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

/-- Padded coordinates `x_0 = n, x_1, ..., x_k, x_{k+1} = 0` for a vertex `x ∈ V(T)`. -/
def coordPad (n k : ℕ) (x : Fin k → ℕ) (j : ℕ) : ℕ :=
  if h0 : j = 0 then n else if h : j ≤ k then x ⟨j - 1, by omega⟩ else 0

/-- Piecewise characterization of `inputAssignment` (`main.tex:474-479`): for `x ∈ V(T)`,
process `p` gets input `m` iff `x_{m+1} < p + 1 ≤ x_m` (with `x_0 = n` and `x_{k+1} = 0`). -/
theorem inputAssignment_eq_iff {n k : ℕ} {x : Fin k → ℕ} (hx : IsKuhnVertex n k x)
    (p : Fin n) (m : Fin (k + 1)) :
    inputAssignment n k x p = m ↔
      coordPad n k x (m.val + 1) < p.val + 1 ∧ p.val + 1 ≤ coordPad n k x m.val := by
  let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ p.val + 1 ≤ x j
  obtain ⟨-, hx_anti⟩ := isKuhnVertex_iff.mp hx
  have hS_lower : ∀ ⦃i j : Fin k⦄, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans (hx_anti hij)
  have hS_iff : S = Finset.univ.filter (fun j : Fin k ↦ j.val < m.val) ↔
      coordPad n k x (m.val + 1) < p.val + 1 ∧ p.val + 1 ≤ coordPad n k x m.val := by
    constructor
    · intro hEq
      constructor
      · simp only [coordPad, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        split_ifs with hmk
        · have hnot : (⟨m.val, by omega⟩ : Fin k) ∉ S := by
            rw [hEq]
            simp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          simpa using hnot
        · omega
      · simp only [coordPad]
        split_ifs with hm0 hmk
        · omega
        · have hmem : (⟨m.val - 1, by omega⟩ : Fin k) ∈ S := by
            rw [hEq]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem
        · exfalso
          exact hmk (Nat.le_of_lt_succ m.isLt)
    · rintro ⟨hlo, hhi⟩
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hpj
        by_contra hnot
        have hmj : m.val ≤ j.val := not_lt.mp hnot
        have hmk : m.val + 1 ≤ k := by omega
        simp only [coordPad, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hmk] at hlo
        have hxj : x j ≤ x ⟨m.val, by omega⟩ := hx_anti (by change m.val ≤ j.val; omega)
        have hxm : x ⟨m.val + 1 - 1, by omega⟩ = x ⟨m.val, by omega⟩ := by
          congr 1
        rw [hxm] at hlo
        omega
      · intro hjlt
        have hm0 : m.val ≠ 0 := by omega
        have hmk : m.val ≤ k := Nat.le_of_lt_succ m.isLt
        simp only [coordPad, hm0, hmk, ↓reduceDIte] at hhi
        have hxj : x ⟨m.val - 1, by omega⟩ ≤ x j := hx_anti (by change j.val ≤ m.val - 1; omega)
        omega
  have hcard_lt : (Finset.univ.filter (fun j : Fin k ↦ j.val < m.val)).card = m.val := by
    let e : {j : Fin k // j.val < m.val} ≃ Fin m.val :=
      { toFun := fun j ↦ ⟨j.1.val, j.2⟩
        invFun := fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩, i.isLt⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  constructor
  · intro heq
    have hcardS : S.card = m.val := congrArg Fin.val heq
    rw [← hS_iff]
    apply Finset.eq_of_subset_of_card_le
    · intro j hjS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      have hmj : m.val ≤ j.val := not_lt.mp hnot
      have hsub : Finset.univ.filter (fun i : Fin k ↦ i.val ≤ j.val) ⊆ S := by
        intro i hi
        exact hS_lower (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hi).2) hjS
      have hle := Finset.card_le_card hsub
      have hcard_le : (Finset.univ.filter (fun i : Fin k ↦ i.val ≤ j.val)).card = j.val + 1 := by
        let e : {i : Fin k // i.val ≤ j.val} ≃ Fin (j.val + 1) :=
          { toFun := fun i ↦ ⟨i.1.val, Nat.lt_succ_of_le i.2⟩
            invFun := fun i ↦ ⟨⟨i.val, by omega⟩, Nat.le_of_lt_succ i.isLt⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
      omega
    · omega
  · intro hbounds
    have hEq := hS_iff.mpr hbounds
    apply Fin.ext
    change S.card = m.val
    rw [hEq, hcard_lt]

/-- A value `m ∈ {0, ..., k}` occurs in `inp(x)` iff `x_{m+1} < x_m` (with `x_0 = n`,
`x_{k+1} = 0`). -/
theorem exists_inputAssignment_eq_iff {n k : ℕ} {x : Fin k → ℕ} (hx : IsKuhnVertex n k x)
    (m : Fin (k + 1)) :
    (∃ p : Fin n, inputAssignment n k x p = m) ↔
      coordPad n k x (m.val + 1) < coordPad n k x m.val := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h1, h2⟩ := (inputAssignment_eq_iff hx p m).mp hp
    omega
  · intro hlt
    have hle_n : coordPad n k x m.val ≤ n := by
      simp only [coordPad]
      split_ifs with h0 hk
      · exact le_rfl
      · exact (isKuhnVertex_iff.mp hx).1 _
      · exact Nat.zero_le n
    refine ⟨⟨coordPad n k x m.val - 1, by omega⟩, (inputAssignment_eq_iff hx _ m).mpr ?_⟩
    constructor <;> dsimp only <;> omega

/-- The set of processes whose inputs differ in two configurations `I₁` and `I₂`. -/
def diffNodes {n k : ℕ} (I₁ I₂ : Fin n → Fin (k + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n ↦ I₁ p ≠ I₂ p

/-- Symmetry of `diffNodes`. -/
theorem diffNodes_comm {n k : ℕ} (I₁ I₂ : Fin n → Fin (k + 1)) :
    diffNodes I₁ I₂ = diffNodes I₂ I₁ := by
  ext p
  simp [diffNodes, ne_comm]

/-- **Corollary `corollary:inpAssignment`** (`main.tex:508-510`): if `y ∈ V(T)` and
`z = y - ∑_{j ∈ X} e_j`, then the set of processes with different input values in `inp(y)` and
`inp(z)` is `{y_j | j ∈ X}` (represented in 0-indexed `Fin n` by `y_j - 1`). -/
theorem diffNodes_inputAssignment_sub {n k : ℕ} {y z : Fin k → ℕ} {X : Finset (Fin k)}
    (hy : IsKuhnVertex n k y) (hsub : ∀ j : Fin k, y j = z j + if j ∈ X then 1 else 0) :
    diffNodes (inputAssignment n k y) (inputAssignment n k z) =
      X.attach.image (fun j ↦ ⟨y j.1 - 1, by
        have h1 := (isKuhnVertex_iff.mp hy).1 j.1
        have h2 := hsub j.1
        simp only [j.2, ↓reduceIte] at h2
        omega⟩) := by
  ext p
  simp only [diffNodes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_attach, Subtype.exists]
  let Ay : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ p.val + 1 ≤ y j
  let Az : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ p.val + 1 ≤ z j
  have hAz_sub : Az ⊆ Ay := by
    intro j hj
    simp only [Ay, Az, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := hsub j
    omega
  have hne_iff : inputAssignment n k y p ≠ inputAssignment n k z p ↔ (Ay \ Az).Nonempty := by
    constructor
    · intro hne
      have hcard_ne : Ay.card ≠ Az.card := fun h ↦ hne (Fin.ext h)
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hcard_ne (congrArg Finset.card (Finset.Subset.antisymm hempty hAz_sub))
    · rintro ⟨j, hj⟩
      intro heq
      have hcard_eq : Ay.card = Az.card := congrArg Fin.val heq
      have hEq : Az = Ay := Finset.eq_of_subset_of_card_le hAz_sub hcard_eq.le
      rw [hEq, Finset.sdiff_self] at hj
      exact Finset.notMem_empty j hj
  rw [hne_iff]
  constructor
  · rintro ⟨j, hj⟩
    simp only [Finset.mem_sdiff, Ay, Az, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hj
    have hjX : j ∈ X := by
      by_contra hnot
      have := hsub j
      simp only [hnot, ↓reduceIte, add_zero] at this
      omega
    have hstep := hsub j
    simp only [hjX, ↓reduceIte] at hstep
    refine ⟨j, hjX, Fin.ext ?_⟩
    dsimp only
    omega
  · rintro ⟨j, hjX, hp⟩
    have hpval : p.val = y j - 1 := congrArg Fin.val hp.symm
    have hstep := hsub j
    simp only [hjX, ↓reduceIte] at hstep
    refine ⟨j, ?_⟩
    simp only [Finset.mem_sdiff, Ay, Az, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    omega

/-- **Lemma `lem:inpAssignment`, first bullet** (`main.tex:487`): for every primitive simplex
`y₀, ..., y_k` of `T` and every `m ∈ {0, ..., k - 1}`, there is **exactly one** node with
different input values in `inp(y_m)` and `inp(y_{m+1})`. -/
theorem card_diffNodes_consecutive {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k}
    (hs : IsPrimitiveInDelta n k s) (m : Fin k) :
    (diffNodes (inputAssignment n k (kuhnAscVertex s m.castSucc))
      (inputAssignment n k (kuhnAscVertex s m.succ))).card = 1 := by
  rw [diffNodes_comm]
  have hsub : ∀ j : Fin k, kuhnAscVertex s m.succ j =
      kuhnAscVertex s m.castSucc j +
        if j ∈ ({kuhnStepPerm s m} : Finset (Fin k)) then 1 else 0 := by
    intro j
    simpa [Finset.mem_singleton] using kuhnAscVertex_succ s m j
  rw [diffNodes_inputAssignment_sub (isPrimitiveInDelta_iff.mp hs m.succ) hsub]
  apply le_antisymm
  · exact Finset.card_image_le.trans (by simp)
  · exact Finset.card_pos.mpr
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨kuhnStepPerm s m, by simp⟩)⟩

/-- Exact formula for `V_m`, the set of nodes where `inp(y_m)` and `inp(y_0)` differ
(`main.tex:504`): `V_m = {s.base j | π⁻¹(j) < m}` (in 0-indexed `Fin n`). -/
theorem diffNodes_kuhnAscVertex_eq {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k}
    (hs : IsPrimitiveInDelta n k s) (m : Fin (k + 1)) :
    diffNodes (inputAssignment n k (kuhnAscVertex s m))
      (inputAssignment n k (kuhnAscVertex s 0)) =
    (Finset.univ.filter fun j : Fin k ↦ ((kuhnStepPerm s).symm j).val < m.val).attach.image
      (fun j ↦ ⟨s.base j.1, by
        have hlast := (isKuhnVertex_iff.mp (isPrimitiveInDelta_iff.mp hs (Fin.last k))).1 j.1
        rw [kuhnAscVertex_last] at hlast
        omega⟩) := by
  let X : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k ↦ ((kuhnStepPerm s).symm j).val < m.val
  have hsub : ∀ j : Fin k, kuhnAscVertex s m j =
      kuhnAscVertex s 0 j + if j ∈ X then 1 else 0 := by
    intro j
    simp [X, kuhnAscVertex_apply]
  rw [diffNodes_inputAssignment_sub (isPrimitiveInDelta_iff.mp hs m) hsub]
  refine Finset.image_congr fun j _ ↦ ?_
  apply Fin.ext
  have hjX : ((kuhnStepPerm s).symm j.1).val < m.val := (Finset.mem_filter.mp j.2).2
  simp [kuhnAscVertex_apply, hjX]

/-- **Lemma `lem:inpAssignment`, second bullet (repaired)** (`main.tex:488, 505`):
the difference sets `V_m` form an ascending chain `V_m ⊆ V_{m+1}`. -/
theorem diffNodes_kuhnAscVertex_subset {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k}
    (hs : IsPrimitiveInDelta n k s) (m : Fin k) :
    diffNodes (inputAssignment n k (kuhnAscVertex s m.castSucc))
        (inputAssignment n k (kuhnAscVertex s 0)) ⊆
      diffNodes (inputAssignment n k (kuhnAscVertex s m.succ))
        (inputAssignment n k (kuhnAscVertex s 0)) := by
  rw [diffNodes_kuhnAscVertex_eq hs m.castSucc, diffNodes_kuhnAscVertex_eq hs m.succ]
  intro p hp
  obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp hp
  have hj' : j ∈ Finset.univ.filter
      (fun j : Fin k ↦ ((kuhnStepPerm s).symm j).val < m.succ.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp only [Fin.val_castSucc] at hj
    simp only [Fin.val_succ]
    omega
  exact Finset.mem_image.mpr ⟨⟨j, hj'⟩, Finset.mem_attach _ _, rfl⟩

/-- **Lemma `lem:inpAssignment`, second bullet (repaired)** (`main.tex:488, 505`):
each step adds at most one new differing node, `|V_{m+1} \ V_m| ≤ 1`. -/
theorem card_sdiff_diffNodes_kuhnAscVertex_le_one {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k}
    (hs : IsPrimitiveInDelta n k s) (m : Fin k) :
    (diffNodes (inputAssignment n k (kuhnAscVertex s m.succ))
        (inputAssignment n k (kuhnAscVertex s 0)) \
      diffNodes (inputAssignment n k (kuhnAscVertex s m.castSucc))
        (inputAssignment n k (kuhnAscVertex s 0))).card ≤ 1 := by
  rw [diffNodes_kuhnAscVertex_eq hs m.succ, diffNodes_kuhnAscVertex_eq hs m.castSucc]
  let j₀ : Fin k := kuhnStepPerm s m
  have hlt_n : s.base j₀ < n := by
    have hlast := (isKuhnVertex_iff.mp (isPrimitiveInDelta_iff.mp hs (Fin.last k))).1 j₀
    rw [kuhnAscVertex_last] at hlast
    omega
  let p₀ : Fin n := ⟨s.base j₀, hlt_n⟩
  refine (Finset.card_le_card (t := ({p₀} : Finset (Fin n))) ?_).trans (by simp)
  intro p hp
  rw [Finset.mem_sdiff] at hp
  obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp hp.1
  have hj_lt : ((kuhnStepPerm s).symm j).val < m.val + 1 := by
    simpa [Fin.val_succ] using (Finset.mem_filter.mp hj).2
  by_cases hjm : ((kuhnStepPerm s).symm j).val < m.val
  · exfalso
    apply hp.2
    have hj' : j ∈ Finset.univ.filter
        (fun j : Fin k ↦ ((kuhnStepPerm s).symm j).val < m.castSucc.val) := by
      simpa [Fin.val_castSucc] using hjm
    exact Finset.mem_image.mpr ⟨⟨j, hj'⟩, Finset.mem_attach _ _, rfl⟩
  · have hjeq : (kuhnStepPerm s).symm j = m := Fin.ext (by omega)
    have hj_eq : j = j₀ := by
      simpa [j₀] using (Equiv.symm_apply_eq (kuhnStepPerm s)).mp hjeq
    rw [Finset.mem_singleton]
    exact Fin.ext (by simp [p₀, hj_eq])

/-- **Lemma `lem:inpAssignment`, second bullet (repaired)** (`main.tex:488, 505`):
for every `m : Fin (k + 1)`, `|V_m| ≤ m`. -/
theorem card_diffNodes_kuhnAscVertex_le {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k}
    (hs : IsPrimitiveInDelta n k s) (m : Fin (k + 1)) :
    (diffNodes (inputAssignment n k (kuhnAscVertex s m))
      (inputAssignment n k (kuhnAscVertex s 0))).card ≤ m.val := by
  rw [diffNodes_kuhnAscVertex_eq hs m]
  let X : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k ↦ ((kuhnStepPerm s).symm j).val < m.val
  have hXcard : X.card = m.val := by
    let e : {j : Fin k // ((kuhnStepPerm s).symm j).val < m.val} ≃ Fin m.val :=
      { toFun := fun j ↦ ⟨((kuhnStepPerm s).symm j.1).val, j.2⟩
        invFun := fun i ↦ ⟨kuhnStepPerm s ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩,
          by simp [i.isLt]⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun i ↦ by ext; simp }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  calc (X.attach.image _).card ≤ X.attach.card := Finset.card_image_le
    _ = X.card := Finset.card_attach
    _ = m.val := hXcard

/-- **Lemma `lem:inpAssignment`, exact equality criterion**: `|V_m| = m` holds iff the base
coordinates `s.base` are injective on `{j : Fin k | π⁻¹(j) < m}`. -/
theorem card_diffNodes_kuhnAscVertex_eq_iff {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k}
    (hs : IsPrimitiveInDelta n k s) (m : Fin (k + 1)) :
    (diffNodes (inputAssignment n k (kuhnAscVertex s m))
      (inputAssignment n k (kuhnAscVertex s 0))).card = m.val ↔
      Set.InjOn s.base {j : Fin k | ((kuhnStepPerm s).symm j).val < m.val} := by
  rw [diffNodes_kuhnAscVertex_eq hs m]
  let X : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k ↦ ((kuhnStepPerm s).symm j).val < m.val
  have hXcard : X.card = m.val := by
    let e : {j : Fin k // ((kuhnStepPerm s).symm j).val < m.val} ≃ Fin m.val :=
      { toFun := fun j ↦ ⟨((kuhnStepPerm s).symm j.1).val, j.2⟩
        invFun := fun i ↦ ⟨kuhnStepPerm s ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩,
          by simp [i.isLt]⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun i ↦ by ext; simp }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have hcard_eq : X.attach.card = m.val := (Finset.card_attach).trans hXcard
  let imgFn : X → Fin n := fun j ↦ ⟨s.base j.1, by
    have hlast := (isKuhnVertex_iff.mp (isPrimitiveInDelta_iff.mp hs (Fin.last k))).1 j.1
    rw [kuhnAscVertex_last] at hlast
    omega⟩
  change (X.attach.image imgFn).card = m.val ↔ _
  rw [show (X.attach.image imgFn).card = m.val ↔ (X.attach.image imgFn).card = X.attach.card by
    rw [hcard_eq], Finset.card_image_iff]
  constructor
  · intro hinj i hi j hj hbase
    have hiX : i ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hjX : j ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have heq := hinj (Finset.mem_coe.mpr (Finset.mem_attach X ⟨i, hiX⟩))
      (Finset.mem_coe.mpr (Finset.mem_attach X ⟨j, hjX⟩)) (Fin.ext hbase)
    exact congrArg Subtype.val heq
  · intro hinj a _ b _ hab
    apply Subtype.ext
    have ha : ((kuhnStepPerm s).symm a.1).val < m.val := (Finset.mem_filter.mp a.2).2
    have hb : ((kuhnStepPerm s).symm b.1).val < m.val := (Finset.mem_filter.mp b.2).2
    exact hinj ha hb (congrArg Fin.val hab)

/-- **Counterexample to the literal exact-cardinality wording of Lemma `lem:inpAssignment`**
(`main.tex:488`): for every `n ≥ 1` and `k ≥ 2` (in particular `n = 5, k = 2` on the triangle
`(0,0), (1,0), (1,1)` of Figure 2(a) in `main.tex:260-304`), the primitive simplex `s` with base
`(0, ..., 0)` and identity step permutation lies in `T`, yet `V_2 = V_1 = {0}` has cardinality
`1 ≠ 2`, `V_1` is not a strict subset of `V_2`, and `|V_2 \ V_1| = 0 ≠ 1`. -/
theorem inpAssignment_literal_exact_card_counterexample {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ s : Cslib.Sperner.KuhnSimplex k, IsPrimitiveInDelta n k s ∧
      let V₁ := diffNodes (inputAssignment n k (kuhnAscVertex s ⟨1, by omega⟩))
        (inputAssignment n k (kuhnAscVertex s 0))
      let V₂ := diffNodes (inputAssignment n k (kuhnAscVertex s ⟨2, by omega⟩))
        (inputAssignment n k (kuhnAscVertex s 0))
      V₂.card = 1 ∧ V₂.card ≠ 2 ∧ V₁ = V₂ ∧ (V₂ \ V₁).card = 0 := by
  let s : Cslib.Sperner.KuhnSimplex k := ⟨fun _ ↦ 0, Fin.revPerm⟩
  have hperm : kuhnStepPerm s = Equiv.refl (Fin k) := by
    ext i
    rw [kuhnStepPerm_apply]
    simp [s]
  have hs : IsPrimitiveInDelta n k s := by
    rw [isPrimitiveInDelta_iff]
    intro m
    rw [isKuhnVertex_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [kuhnAscVertex_apply, hperm]
      dsimp only [s]
      split_ifs <;> omega
    · rw [kuhnAscVertex_apply, kuhnAscVertex_apply, hperm]
      simp only [s, Equiv.refl_symm, Equiv.refl_apply]
      have hij' : i.val ≤ j.val := hij
      by_cases h1 : j.val < m.val <;> by_cases h2 : i.val < m.val <;>
        simp only [h1, h2, ↓reduceIte] <;> omega
  refine ⟨s, hs, ?_⟩
  have hV₁ : diffNodes (inputAssignment n k (kuhnAscVertex s ⟨1, by omega⟩))
      (inputAssignment n k (kuhnAscVertex s 0)) = {⟨0, by omega⟩} := by
    rw [diffNodes_kuhnAscVertex_eq hs ⟨1, by omega⟩]
    ext p
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
      Finset.mem_univ, hperm, Equiv.refl_symm, Equiv.refl_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨_, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨0, by omega⟩, by simp, rfl⟩
  have hV₂ : diffNodes (inputAssignment n k (kuhnAscVertex s ⟨2, by omega⟩))
      (inputAssignment n k (kuhnAscVertex s 0)) = {⟨0, by omega⟩} := by
    rw [diffNodes_kuhnAscVertex_eq hs ⟨2, by omega⟩]
    ext p
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
      Finset.mem_univ, hperm, Equiv.refl_symm, Equiv.refl_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨_, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨0, by omega⟩, by simp, rfl⟩
  dsimp only
  rw [hV₁, hV₂]
  simp

/-- The set `{x₁, ..., x_k} \ {0}` of positive coordinates of a vertex `x ∈ V(T)`, represented as
processes in `Fin n` (0-indexed: `p` corresponds to `p.val + 1`) (`main.tex:514`). -/
def activeCoords {n k : ℕ} (x : Fin k → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n ↦ ∃ j : Fin k, x j = p.val + 1

/-- `activeCoords x` has cardinality at most `k` (`main.tex:514`). -/
theorem card_activeCoords_le {n k : ℕ} (x : Fin k → ℕ) :
    (activeCoords (n := n) x).card ≤ k := by
  let P : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ 0 < x j ∧ x j ≤ n
  have hsub : activeCoords (n := n) x ⊆
      P.attach.image (fun j ↦ ⟨x j.1 - 1, by
        have h := (Finset.mem_filter.mp j.2).2
        omega⟩) := by
    intro p hp
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hp).2
    have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨⟨j, hjP⟩, Finset.mem_attach _ _, Fin.ext (by dsimp only; omega)⟩
  calc (activeCoords (n := n) x).card
      ≤ (P.attach.image _).card := Finset.card_le_card hsub
    _ ≤ P.attach.card := Finset.card_image_le
    _ = P.card := Finset.card_attach
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ P
    _ = k := by simp

/-- Process assignment `node(x) ∈ Fin n` (`main.tex:514`): whenever `γ(H_t) > k`, every vertex
`x` is assigned a process `node(x)` that does not receive information from any process in
`activeCoords x` within `t` rounds. -/
noncomputable def processAssignment {n k : ℕ} (S : DynamicNetwork (Fin n)) (t : ℕ)
    (hdom : k < dominatingNumber (reachDigraph S t)) (x : Fin k → ℕ) : Fin n :=
  Classical.choose (exists_not_reachDigraph_of_card_lt
    (lt_of_le_of_lt (card_activeCoords_le (n := n) x) hdom))

/-- By construction, `processAssignment S t hdom x` is not reachable in `H_t` from any node in
`activeCoords x`. -/
theorem processAssignment_not_reach {n k : ℕ} (S : DynamicNetwork (Fin n)) (t : ℕ)
    (hdom : k < dominatingNumber (reachDigraph S t)) (x : Fin k → ℕ)
    {u : Fin n} (hu : u ∈ activeCoords (n := n) x) :
    ¬ (reachDigraph S t).Adj u (processAssignment S t hdom x) :=
  Classical.choose_spec (exists_not_reachDigraph_of_card_lt
    (lt_of_le_of_lt (card_activeCoords_le (n := n) x) hdom)) u hu

/-- **Lemma `lem:view`** (`main.tex:528-535`): for every primitive simplex `y₀, ..., y_k` of `T`
and every `m ∈ {0, ..., k}`, after `t` rounds (where `γ(H_t) > k`), `node(y_m)` has the same
full-information view in `inp(y_m)` and `inp(y_0)`. -/
theorem fullInfoView_processAssignment_eq {n k : ℕ} {S : DynamicNetwork (Fin n)} {t : ℕ}
    (hdom : k < dominatingNumber (reachDigraph S t))
    {s : Cslib.Sperner.KuhnSimplex k} (hs : IsPrimitiveInDelta n k s) (m : Fin (k + 1)) :
    fullInfoView S (inputAssignment n k (kuhnAscVertex s m)) t
        (processAssignment S t hdom (kuhnAscVertex s m)) =
      fullInfoView S (inputAssignment n k (kuhnAscVertex s 0)) t
        (processAssignment S t hdom (kuhnAscVertex s m)) := by
  rw [fullInfoView_eq_iff]
  intro u hu
  by_contra hne
  have hu_diff : u ∈ diffNodes (inputAssignment n k (kuhnAscVertex s m))
      (inputAssignment n k (kuhnAscVertex s 0)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
  rw [diffNodes_kuhnAscVertex_eq hs m] at hu_diff
  obtain ⟨⟨j, hj⟩, -, hu_eq⟩ := Finset.mem_image.mp hu_diff
  have hjlt : ((kuhnStepPerm s).symm j).val < m.val := (Finset.mem_filter.mp hj).2
  have hu_act : u ∈ activeCoords (n := n) (kuhnAscVertex s m) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, j, ?_⟩
    have huval : u.val = s.base j := congrArg Fin.val hu_eq.symm
    rw [kuhnAscVertex_apply, huval]
    simp only [hjlt, ↓reduceIte]
  exact processAssignment_not_reach S t hdom (kuhnAscVertex s m) hu_act hu

/-- Consequence of Lemma `lem:view` (`main.tex:594-597`): every `t`-round algorithm outputs the
same value at `node(y_m)` on `inp(y_m)` and `inp(y_0)`. -/
theorem output_processAssignment_eq {n k : ℕ} {State Msg : Type*}
    (alg : SyncAlgorithm (Fin n) (Fin (k + 1)) (Fin (k + 1)) State Msg)
    {S : DynamicNetwork (Fin n)} {t : ℕ}
    (hdom : k < dominatingNumber (reachDigraph S t))
    {s : Cslib.Sperner.KuhnSimplex k} (hs : IsPrimitiveInDelta n k s) (m : Fin (k + 1)) :
    alg.output S (inputAssignment n k (kuhnAscVertex s m)) t
        (processAssignment S t hdom (kuhnAscVertex s m)) =
      alg.output S (inputAssignment n k (kuhnAscVertex s 0)) t
        (processAssignment S t hdom (kuhnAscVertex s m)) :=
  alg.output_eq_of_fullInfoView_eq S (fullInfoView_processAssignment_eq hdom hs m)

/-- The vertex coloring `c : V(T) → {0, ..., k}` defined in Eq. (1) (`main.tex:543-545`),
extended to `Fin k → ℝ` (returning `0` off the integer lattice). -/
noncomputable def spernerColoring {n k : ℕ} {State Msg : Type*}
    (alg : SyncAlgorithm (Fin n) (Fin (k + 1)) (Fin (k + 1)) State Msg)
    (S : DynamicNetwork (Fin n)) (t : ℕ)
    (hdom : k < dominatingNumber (reachDigraph S t))
    (u : Fin k → ℝ) : Fin (k + 1) := by
  classical
  exact if h : ∃ x : Fin k → ℕ, toRealVec x = u then
    let x := Classical.choose h
    alg.output S (inputAssignment n k x) t (processAssignment S t hdom x)
  else
    0

/-- Evaluating `spernerColoring` at a lattice point `toRealVec x` recovers Eq. (1)
(`main.tex:544`). -/
theorem spernerColoring_toRealVec {n k : ℕ} {State Msg : Type*}
    (alg : SyncAlgorithm (Fin n) (Fin (k + 1)) (Fin (k + 1)) State Msg)
    (S : DynamicNetwork (Fin n)) (t : ℕ)
    (hdom : k < dominatingNumber (reachDigraph S t))
    (x : Fin k → ℕ) :
    spernerColoring alg S t hdom (toRealVec x) =
      alg.output S (inputAssignment n k x) t (processAssignment S t hdom x) := by
  classical
  have hex : ∃ y : Fin k → ℕ, toRealVec y = toRealVec x := ⟨x, rfl⟩
  simp only [spernerColoring, hex, ↓reduceDIte]
  have hx : Classical.choose hex = x := toRealVec_injective (Classical.choose_spec hex)
  rw [hx]

/-- **Lemma `lem:SpernerCol`** (`main.tex:566-584`): the coloring `c` defined in Eq. (1) is a
Sperner coloring of Kuhn's triangulation `T`. -/
theorem isSpernerColoring_spernerColoring {n k : ℕ} {State Msg : Type*}
    (alg : SyncAlgorithm (Fin n) (Fin (k + 1)) (Fin (k + 1)) State Msg)
    {S : DynamicNetwork (Fin n)} {t : ℕ}
    (hdom : k < dominatingNumber (reachDigraph S t))
    (hn : 1 ≤ n)
    (hsol : alg.SolvesSetAgreement S t) :
    IsSpernerColoring (simplexVertex n k) (kuhnSubdivision n k hn)
      (spernerColoring alg S t hdom) := by
  classical
  rw [isSpernerColoring_iff]
  intro I u hu hface
  obtain ⟨x, hx, rfl⟩ := (mem_kuhnSubdivision_vertices_iff hn).mp hu
  rw [spernerColoring_toRealVec]
  -- Express `toRealVec x ∈ conv {v_j | j ∈ I}` as a convex combination `∑ λ_j v_j` with
  -- `λ_j = 0` for `j ∉ I`.
  rw [mem_convexHull_iff_exists_fintype] at hface
  obtain ⟨ι, _, w, z, hw0, hwsum, hzI, hzeq⟩ := hface
  choose idx hidxI hidxEq using hzI
  let lam : Fin (k + 1) → ℝ := fun j ↦ ∑ a : ι, if idx a = j then w a else 0
  have hlam_sum : ∑ j : Fin (k + 1), lam j = 1 := by
    simp only [lam]
    rw [Finset.sum_comm]
    calc ∑ a : ι, ∑ j : Fin (k + 1), (if idx a = j then w a else 0)
        = ∑ a : ι, w a := Finset.sum_congr rfl fun a _ ↦ by simp
      _ = 1 := hwsum
  have hlam_zero : ∀ j : Fin (k + 1), j ∉ I → lam j = 0 := by
    intro j hjI
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : idx a ≠ j := fun h ↦ hjI (h ▸ hidxI a)
    simp [hne]
  have hlam_eq : ∑ j : Fin (k + 1), lam j • simplexVertex n k j = toRealVec x := by
    calc ∑ j : Fin (k + 1), lam j • simplexVertex n k j
        = ∑ j : Fin (k + 1), ∑ a : ι, (if idx a = j then w a else 0) • simplexVertex n k j := by
          simp only [lam, Finset.sum_smul]
      _ = ∑ a : ι, ∑ j : Fin (k + 1), (if idx a = j then w a else 0) • simplexVertex n k j :=
          Finset.sum_comm
      _ = ∑ a : ι, w a • z a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have : ∑ j : Fin (k + 1), (if idx a = j then w a else 0) • simplexVertex n k j =
              w a • simplexVertex n k (idx a) := by
            simp [ite_smul]
          rw [this, hidxEq a]
      _ = toRealVec x := hzeq
  -- Express `coordPad n k x m` in terms of `lam` (`main.tex:580-583`).
  have hpad : ∀ m : ℕ, m ≤ k + 1 →
      (coordPad n k x m : ℝ) = (n : ℝ) * ∑ j : Fin (k + 1), if m ≤ j.val then lam j else 0 := by
    intro m hm
    cases m with
    | zero =>
      simp [coordPad, hlam_sum]
    | succ m' =>
      by_cases hmk : m' < k
      · have hle : m' + 1 ≤ k := by omega
        have hcoord := congrFun hlam_eq ⟨m', hmk⟩
        rw [sum_smul_simplexVertex_apply, toRealVec_apply] at hcoord
        simp only [coordPad, Nat.add_eq_zero_iff, one_ne_zero, and_false, hle,
          ↓reduceDIte, Nat.add_sub_cancel]
        rw [← hcoord]
        rfl
      · have hnot : ¬ m' + 1 ≤ k := by omega
        simp only [coordPad, Nat.add_eq_zero_iff, one_ne_zero, and_false, hnot,
          ↓reduceDIte, Nat.cast_zero]
        have hzero : ∑ j : Fin (k + 1), (if m' + 1 ≤ j.val then lam j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have : ¬ m' + 1 ≤ j.val := by omega
          simp [this]
        rw [hzero, mul_zero]
  have hdiff_pad : ∀ m : Fin (k + 1),
      (coordPad n k x m.val : ℝ) - (coordPad n k x (m.val + 1) : ℝ) = (n : ℝ) * lam m := by
    intro m
    rw [hpad m.val (Nat.le_of_lt m.isLt),
      hpad (m.val + 1) (Nat.succ_le_of_lt m.isLt), ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have hterm : ∀ j : Fin (k + 1),
        (if m.val ≤ j.val then lam j else 0) - (if m.val + 1 ≤ j.val then lam j else 0) =
          if j = m then lam m else 0 := by
      intro j
      by_cases hjm : j = m
      · subst hjm; simp
      · have hne : j.val ≠ m.val := fun h ↦ hjm (Fin.ext h)
        by_cases hle : m.val ≤ j.val
        · have hle1 : m.val + 1 ≤ j.val := by omega
          simp [hjm, hle, hle1]
        · have hle1 : ¬ m.val + 1 ≤ j.val := by omega
          simp [hjm, hle, hle1]
    simp_rw [hterm]
    simp
  -- By validity of `k`-set agreement, the output equals the input of some process `p`.
  obtain ⟨p, hp⟩ := ((SyncAlgorithm.solvesSetAgreement_iff_finset alg S t).mp hsol
    (inputAssignment n k x)).1 (processAssignment S t hdom x)
  rw [hp]
  by_contra hnotI
  have hlam0 := hlam_zero (inputAssignment n k x p) hnotI
  have heq_real : (coordPad n k x (inputAssignment n k x p).val : ℝ) -
      (coordPad n k x ((inputAssignment n k x p).val + 1) : ℝ) = 0 := by
    rw [hdiff_pad, hlam0, mul_zero]
  have hlt := (exists_inputAssignment_eq_iff hx (inputAssignment n k x p)).mp ⟨p, rfl⟩
  have hlt_real : (coordPad n k x ((inputAssignment n k x p).val + 1) : ℝ) <
      (coordPad n k x (inputAssignment n k x p).val : ℝ) := Nat.cast_lt.mpr hlt
  linarith

end Papers.arxiv_2501_07036
