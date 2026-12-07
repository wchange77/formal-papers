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

public import Papers.arxiv_2305_06303.UnitMemoryWindow

/-!
# Construction A: Stacked-Matrix Dominance (Lemma 6 and Corollary 1)

This module formalizes Appendix D Lemma 6 and Corollary 1 of M. Nikhil Krishnan, Myna Vajha,
Vinayak Ramkumar, and P. Vijay Kumar, *Explicit Information-Debt-Optimal Streaming Codes With Small
Memory* (`arXiv:2305.06303v1`), including the boundary-row collision counterexample, repaired
stacked dominance, augmented middle-block constrained dominance, and thick-column constrained
dominance.

## Main declarations

* `Papers.arxiv_2305_06303.constrAM0_strictMono_row`,
  `Papers.arxiv_2305_06303.constrAM1_strictAnti_row`,
  `Papers.arxiv_2305_06303.constrAPosM0_strictMono_row`,
  `Papers.arxiv_2305_06303.constrAPosM1_strictAnti_row`: row monotonicity properties P1 and P2.
* `Papers.arxiv_2305_06303.stackSubmatrix`,
  `Papers.arxiv_2305_06303.StackedRowNonCollision`, `Papers.arxiv_2305_06303.stackDomPerm`,
  `Papers.arxiv_2305_06303.hasDominantPerm_stackSubmatrix_constrA`,
  `Papers.arxiv_2305_06303.hasDominantPerm_stackSubmatrix_constrAPos`: stacked $k \times k$
  dominance (P3) under boundary non-collision for Construction A and unconditionally for
  `constrAPos`.
* `Papers.arxiv_2305_06303.errataStacked2x2`,
  `Papers.arxiv_2305_06303.not_hasDominantPerm_errataStacked2x2`: the $(n = 4, k = 2, r = 1)$
  boundary-row collision counterexample to unguarded Lemma 6(P3).
* `Papers.arxiv_2305_06303.augmentedStackMatrix`,
  `Papers.arxiv_2305_06303.augmentedAdmissible`,
  `Papers.arxiv_2305_06303.augmentedMiddleBlock`,
  `Papers.arxiv_2305_06303.isConstrainedDominantSubmatrix_augmentedStack_constrAPos`,
  `Papers.arxiv_2305_06303.isConstrainedDominantSubmatrix_augmentedStack_constrA`,
  `Papers.arxiv_2305_06303.not_isConstrainedDominantSubmatrix_augmentedStack_constrA`:
  Corollary 1 in its standalone $(w_0 + w_1) \times k$ middle-block
  formulation, together with its refutation on the unguarded original matrices.
* `Papers.arxiv_2305_06303.isConstrainedDominantSubmatrix_unitMem_constrAPos`,
  `Papers.arxiv_2305_06303.isConstrainedDominantSubmatrix_unitMem_constrA`: constrained dominant
  submatrices for thick columns $\mathcal{A}_t$ of `unitMemMdec`.

## Source correspondence

* Appendix D, Lemma 6 (`\label{lem:M_properties}`, lines 733–791): P1, P2, and repaired P3.
* Appendix D, Corollary 1 (`\label{cor:M_dom_sub_mat}`, lines 796–807): standalone augmented
  middle-block constrained dominance and refutation (`constrA`) vs. unconditional proof
  (`constrAPos`).
-/

public section

namespace Papers.arxiv_2305_06303

open Matrix BigOperators

/-! ## Appendix D, Lemma 6: Monotonicity (P1, P2) and Stacked Matrix Dominance (P3) -/

/-- Property P1 for `constrAM0`: each column of $M^{(0)}$ is strictly increasing from top to
bottom. -/
theorem constrAM0_strictMono_row {n k : ℕ} (j : Fin k) :
    StrictMono (fun i : Fin n ↦ constrAM0 n k i j) := by
  intro i₁ i₂ hlt
  dsimp only
  rw [constrAM0_apply, constrAM0_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
  exact Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos j.val)

/-- Property P1 for `constrAPosM0`: each column of $M^{(0)}_{\mathrm{pos}}$ is strictly increasing
from top to bottom. -/
theorem constrAPosM0_strictMono_row {n k : ℕ} (j : Fin k) :
    StrictMono (fun i : Fin n ↦ constrAPosM0 n k i j) := by
  intro i₁ i₂ hlt
  dsimp only
  rw [constrAPosM0_apply, constrAPosM0_apply, Nat.cast_withBot, Nat.cast_withBot,
    WithBot.coe_lt_coe]
  exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hlt 1) (Nat.succ_pos j.val)

/-- Property P2 for `constrAM1`: each column of $M^{(1)}$ is strictly decreasing from top to
bottom (strictly increasing from bottom to top). -/
theorem constrAM1_strictAnti_row {n k : ℕ} (j : Fin k) :
    StrictAnti (fun i : Fin n ↦ constrAM1 n k i j) := by
  intro i₁ i₂ hlt
  dsimp only
  rw [constrAM1_apply, constrAM1_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
  have hi₂ : i₂.val < n := i₂.isLt
  have hj : j.val < k := j.isLt
  have hrow : n - 1 - i₂.val < n - 1 - i₁.val := by omega
  exact Nat.mul_lt_mul_of_pos_right hrow (by omega)

/-- Property P2 for `constrAPosM1`: each column of $M^{(1)}_{\mathrm{pos}}$ is strictly decreasing
from top to bottom. -/
theorem constrAPosM1_strictAnti_row {n k : ℕ} (j : Fin k) :
    StrictAnti (fun i : Fin n ↦ constrAPosM1 n k i j) := by
  intro i₁ i₂ hlt
  dsimp only
  rw [constrAPosM1_apply, constrAPosM1_apply, Nat.cast_withBot, Nat.cast_withBot,
    WithBot.coe_lt_coe]
  have hi₂ : i₂.val < n := i₂.isLt
  have hj : j.val < k := j.isLt
  have hrow : n - i₂.val < n - i₁.val := by omega
  exact Nat.mul_lt_mul_of_pos_right hrow (by omega)

/-- The $k \times k$ matrix formed by stacking $r$ rows $R_0 \subseteq \mathrm{Fin}\ n$ of $M^{(0)}$
on top of $k - r$ rows $R_1 \subseteq \mathrm{Fin}\ n$ of $M^{(1)}$, each ordered increasingly. -/
noncomputable def stackSubmatrix {n k : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (r : ℕ) (R₀ R₁ : Finset (Fin n)) (h₀ : R₀.card = r) (h₁ : R₁.card = k - r) :
    Matrix (Fin k) (Fin k) (WithBot ℕ) :=
  fun a j ↦
    if h : a.val < r then M0 (R₀.orderEmbOfFin h₀ ⟨a.val, h⟩) j
    else M1 (R₁.orderEmbOfFin h₁ ⟨a.val - r, by omega⟩) j

@[simp]
theorem stackSubmatrix_apply {n k : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (r : ℕ) (R₀ R₁ : Finset (Fin n)) (h₀ : R₀.card = r) (h₁ : R₁.card = k - r)
    (a j : Fin k) :
    stackSubmatrix M0 M1 r R₀ R₁ h₀ h₁ a j =
      if h : a.val < r then M0 (R₀.orderEmbOfFin h₀ ⟨a.val, h⟩) j
      else M1 (R₁.orderEmbOfFin h₁ ⟨a.val - r, by omega⟩) j := by
  rfl

/-! ### Boundary-Row Collision Counterexample to Unguarded Lemma 6(P3) -/

/-- Counterexample to unguarded P3 when $k = 2, n = 4, r = 1$: stacking row $0$ of
`constrAM0 4 2` and row $3$ of `constrAM1 4 2` produces the $2 \times 2$ all-zero exponent matrix.
-/
noncomputable def errataStacked2x2 : Matrix (Fin 2) (Fin 2) (WithBot ℕ) :=
  stackSubmatrix (constrAM0 4 2) (constrAM1 4 2) 1 ({0} : Finset (Fin 4)) ({3} : Finset (Fin 4))
    rfl rfl

theorem errataStacked2x2_eq_zero :
    errataStacked2x2 = Matrix.of ![![(0 : WithBot ℕ), 0], ![0, 0]] := by
  ext a j
  fin_cases a <;> fin_cases j <;>
    simp [errataStacked2x2, stackSubmatrix, constrAM0_apply, constrAM1_apply]

/-- The $2 \times 2$ stacked matrix `errataStacked2x2` has no dominant permutation because both
permutations in $S_2$ have permutation sum $0$. -/
theorem not_hasDominantPerm_errataStacked2x2 : ¬ HasDominantPerm errataStacked2x2 := by
  rw [hasDominantPerm_iff]
  rintro ⟨σ, hσ⟩
  let τ : Equiv.Perm (Fin 2) := (Equiv.swap (0 : Fin 2) 1).trans σ
  have hne : τ ≠ σ := by
    intro heq
    have h0 := congrFun (congrArg DFunLike.coe heq) (0 : Fin 2)
    simp only [τ, Equiv.trans_apply, Equiv.swap_apply_left] at h0
    have hinj := σ.injective h0
    revert hinj
    decide
  have hsum : permSum errataStacked2x2 τ = permSum errataStacked2x2 σ := by
    have hent : ∀ r c : Fin 2, errataStacked2x2 r c = 0 := by
      intro r c
      rw [errataStacked2x2_eq_zero]
      fin_cases r <;> fin_cases c <;> rfl
    simp [permSum_def, hent]
  exact lt_irrefl _ (hsum ▸ hσ.lt_of_ne hne)

/-! ### Repaired Lemma 6(P3): Transposition Proof of Dominant Permutations for Stacked Matrices -/

/-- Non-collision predicate for row subsets $R_0, R_1 \subseteq \mathrm{Fin}\ n$: $R_0$ and $R_1$
do not simultaneously contain the all-zero boundary rows $0 \in R_0$ (of $M^{(0)}$) and
$n - 1 \in R_1$ (of $M^{(1)}$). -/
def StackedRowNonCollision {n : ℕ} (R₀ R₁ : Finset (Fin n)) : Prop :=
  ¬ ∃ hn : 0 < n,
    (⟨0, hn⟩ : Fin n) ∈ R₀ ∧ (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ R₁

theorem stackedRowNonCollision_iff {n : ℕ} (R₀ R₁ : Finset (Fin n)) :
    StackedRowNonCollision R₀ R₁ ↔
      ¬ ∃ hn : 0 < n,
        (⟨0, hn⟩ : Fin n) ∈ R₀ ∧ (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ R₁ :=
  Iff.rfl

theorem stackedRowNonCollision_of_card_left_eq_zero {n : ℕ} {R₀ R₁ : Finset (Fin n)}
    (h₀ : R₀.card = 0) : StackedRowNonCollision R₀ R₁ := by
  rw [Finset.card_eq_zero] at h₀
  subst h₀
  rw [stackedRowNonCollision_iff]
  rintro ⟨_, h, _⟩
  exact Finset.notMem_empty _ h

theorem stackedRowNonCollision_of_card_right_eq_zero {n : ℕ} {R₀ R₁ : Finset (Fin n)}
    (h₁ : R₁.card = 0) : StackedRowNonCollision R₀ R₁ := by
  rw [Finset.card_eq_zero] at h₁
  subst h₁
  rw [stackedRowNonCollision_iff]
  rintro ⟨_, _, h⟩
  exact Finset.notMem_empty _ h

/-- The row-block rotation permutation $\sigma_0 \in S_k$ mapping the first $k - r$ columns to the
bottom $k - r$ rows ($M^{(1)}$ block) and the last $r$ columns to the top $r$ rows ($M^{(0)}$ block)
of `stackSubmatrix`. -/
def stackDomPerm (k r : ℕ) (hr : r ≤ k) : Equiv.Perm (Fin k) where
  toFun j := if h : j.val < k - r then ⟨j.val + r, by omega⟩ else ⟨j.val - (k - r), by omega⟩
  invFun a := if h : a.val < r then ⟨a.val + (k - r), by omega⟩ else ⟨a.val - r, by omega⟩
  left_inv j := by
    ext
    dsimp
    by_cases h : j.val < k - r
    · have h2 : ¬(j.val + r < r) := by omega
      simp [h, h2]
    · have h2 : j.val - (k - r) < r := by omega
      simp [h, h2]
      omega
  right_inv a := by
    ext
    dsimp
    by_cases h : a.val < r
    · have h2 : ¬(a.val + (k - r) < k - r) := by omega
      simp [h, h2]
    · have h2 : a.val - r < k - r := by omega
      simp [h, h2]
      omega

private theorem perm_sum_le_and_lt_of_monge {k : ℕ} (N : Matrix (Fin k) (Fin k) ℕ)
    (hweak : ∀ a b j j' : Fin k, a < b → j < j' → N a j' + N b j ≤ N a j + N b j') :
    (∀ σ : Equiv.Perm (Fin k), ∑ i : Fin k, N (σ i) i ≤ ∑ i : Fin k, N i i) ∧
      ((∀ a b j j' : Fin k, a < b → j < j' → N a j' + N b j < N a j + N b j') →
        ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 → ∑ i : Fin k, N (σ i) i < ∑ i : Fin k, N i i) := by
  let supp : Equiv.Perm (Fin k) → Finset (Fin k) :=
    fun σ ↦ Finset.univ.filter (fun i : Fin k ↦ σ i ≠ i)
  have hstep : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      ∃ (j j' : Fin k) (σ' : Equiv.Perm (Fin k)),
        j < j' ∧ j < σ j ∧ σ j' = j ∧ (supp σ').card < (supp σ).card ∧
          (∑ i : Fin k, N (σ i) i) + (N j j + N (σ j) j') =
            (∑ i : Fin k, N (σ' i) i) + (N (σ j) j + N j j') := by
    intro σ hσ
    have hne : (supp σ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hσ
      apply Equiv.ext
      intro i
      by_contra hni
      have : i ∈ supp σ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      rw [hemp] at this
      exact Finset.notMem_empty i this
    let j : Fin k := (supp σ).min' hne
    have hj_mem : j ∈ supp σ := Finset.min'_mem (supp σ) hne
    have hj_ne : σ j ≠ j := by simpa [supp] using hj_mem
    have hj_min : ∀ i : Fin k, i < j → σ i = i := by
      intro i hi
      by_contra hni
      have hi_mem : i ∈ supp σ := by simp [supp, hni]
      exact not_le_of_gt hi (Finset.min'_le (supp σ) i hi_mem)
    let j' : Fin k := σ.symm j
    have hσj' : σ j' = j := σ.apply_symm_apply j
    have hjj' : j < j' := by
      rcases lt_trichotomy j j' with hlt | heq | hgt
      · exact hlt
      · exfalso
        apply hj_ne
        calc σ j = σ j' := by rw [heq]
        _ = j := hσj'
      · exfalso
        have hfix := hj_min j' hgt
        rw [hσj'] at hfix
        exact (ne_of_lt hgt) hfix.symm
    have hjσj : j < σ j := by
      rcases lt_trichotomy j (σ j) with hlt | heq | hgt
      · exact hlt
      · exact (hj_ne heq.symm).elim
      · exfalso
        have hfix := hj_min (σ j) hgt
        exact (ne_of_lt hgt) (σ.injective hfix)
    let σ' : Equiv.Perm (Fin k) := (Equiv.swap j j').trans σ
    have hσ'_j : σ' j = j := by simp [σ', hσj']
    have hσ'_j' : σ' j' = σ j := by simp [σ']
    have hσ'_other : ∀ i : Fin k, i ≠ j → i ≠ j' → σ' i = σ i := by
      intro i hij hij'
      simp [σ', Equiv.swap_apply_of_ne_of_ne hij hij']
    have hsupp_sub : supp σ' ⊆ (supp σ).erase j := by
      intro i hi
      rw [Finset.mem_erase]
      have hni' : σ' i ≠ i := by simpa [supp] using hi
      have hij : i ≠ j := by rintro rfl; exact hni' hσ'_j
      refine ⟨hij, ?_⟩
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hij' : i = j'
      · subst hij'
        intro hbad
        rw [hσj'] at hbad
        exact (ne_of_lt hjj') hbad
      · rwa [← hσ'_other i hij hij']
    have hcard_lt : (supp σ').card < (supp σ).card :=
      lt_of_le_of_lt (Finset.card_le_card hsupp_sub) (Finset.card_erase_lt_of_mem hj_mem)
    have hsum_ident :
        (∑ i : Fin k, N (σ i) i) + (N j j + N (σ j) j') =
          (∑ i : Fin k, N (σ' i) i) + (N (σ j) j + N j j') := by
      have hne_jj' : j ≠ j' := ne_of_lt hjj'
      have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ N (σ i) i) (Finset.mem_univ j)
      have hj'_mem : j' ∈ (Finset.univ : Finset (Fin k)).erase j :=
        Finset.mem_erase.mpr ⟨hne_jj'.symm, Finset.mem_univ j'⟩
      have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin k)).erase j)
        (fun i ↦ N (σ i) i) hj'_mem
      have h3 := Finset.add_sum_erase Finset.univ (fun i ↦ N (σ' i) i) (Finset.mem_univ j)
      have h4 := Finset.add_sum_erase ((Finset.univ : Finset (Fin k)).erase j)
        (fun i ↦ N (σ' i) i) hj'_mem
      have hrest :
          ∑ i ∈ ((Finset.univ : Finset (Fin k)).erase j).erase j', N (σ i) i =
            ∑ i ∈ ((Finset.univ : Finset (Fin k)).erase j).erase j', N (σ' i) i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_erase] at hi
        rw [hσ'_other i hi.2.1 hi.1]
      rw [← h1, ← h2, ← h3, ← h4, hrest, hσj', hσ'_j, hσ'_j']
      omega
    exact ⟨j, j', σ', hjj', hjσj, hσj', hcard_lt, hsum_ident⟩
  have hmain : ∀ m : ℕ, ∀ σ : Equiv.Perm (Fin k), (supp σ).card ≤ m →
      (∑ i : Fin k, N (σ i) i ≤ ∑ i : Fin k, N i i) ∧
        ((∀ a b j j' : Fin k, a < b → j < j' → N a j' + N b j < N a j + N b j') →
          σ ≠ 1 → ∑ i : Fin k, N (σ i) i < ∑ i : Fin k, N i i) := by
    intro m
    induction m with
    | zero =>
        intro σ hle
        have hσ1 : σ = 1 := by
          apply Equiv.ext
          intro i
          by_contra hni
          have hmem : i ∈ supp σ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
          have hpos : 0 < (supp σ).card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        subst hσ1
        exact ⟨le_rfl, fun _ hne ↦ (hne rfl).elim⟩
    | succ m ih =>
        intro σ hle
        by_cases hσ1 : σ = 1
        · subst hσ1
          exact ⟨le_rfl, fun _ hne ↦ (hne rfl).elim⟩
        · rcases hstep σ hσ1 with ⟨j, j', σ', hjj', hjσj, _, hcard_lt, hsum_ident⟩
          have ih' := ih σ' (by omega)
          have hw_step := hweak j (σ j) j j' hjσj hjj'
          have h1 := ih'.1
          refine ⟨by omega, fun hstrict _ ↦ ?_⟩
          have hs_step := hstrict j (σ j) j j' hjσj hjj'
          omega
  exact ⟨fun σ ↦ (hmain (supp σ).card σ le_rfl).1,
    fun hstrict σ hσ ↦ (hmain (supp σ).card σ le_rfl).2 hstrict hσ⟩

private def stackMatrixOfMono {n k : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (r : ℕ) (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n) :
    Matrix (Fin k) (Fin k) (WithBot ℕ) :=
  fun a j ↦
    if h : a.val < r then M0 (f₀ ⟨a.val, h⟩) j
    else M1 (f₁ ⟨a.val - r, by omega⟩) j

private def hatMNatOfMono {n k : ℕ} (c r : ℕ) (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n) :
    Matrix (Fin k) (Fin k) ℕ :=
  fun a j ↦
    if h : a.val < k - r then (n - 1 + c - (f₁ ⟨a.val, h⟩).val) * (k - j.val)
    else ((f₀ ⟨a.val - (k - r), by omega⟩).val + c) * (j.val + 1)

private theorem stackMatrixOfMono_constrA_eq {n k r : ℕ} (hr : r ≤ k)
    (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n) (a j : Fin k) :
    stackMatrixOfMono (constrAM0 n k) (constrAM1 n k) r f₀ f₁ (stackDomPerm k r hr a) j =
      ((hatMNatOfMono 0 r f₀ f₁ a j : ℕ) : WithBot ℕ) := by
  simp only [stackMatrixOfMono, stackDomPerm, hatMNatOfMono, Equiv.coe_fn_mk]
  by_cases ha : a.val < k - r
  · have hnot : ¬(a.val + r < r) := by omega
    simp only [ha, ↓reduceDIte, hnot, constrAM1_apply, Nat.add_sub_cancel, Nat.add_zero]
  · have hlt : a.val - (k - r) < r := by omega
    simp only [ha, ↓reduceDIte, hlt, constrAM0_apply, Nat.add_zero]

private theorem stackMatrixOfMono_constrAPos_eq {n k r : ℕ} (hr : r ≤ k)
    (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n) (a j : Fin k) :
    stackMatrixOfMono (constrAPosM0 n k) (constrAPosM1 n k) r f₀ f₁ (stackDomPerm k r hr a) j =
      ((hatMNatOfMono 1 r f₀ f₁ a j : ℕ) : WithBot ℕ) := by
  simp only [stackMatrixOfMono, stackDomPerm, hatMNatOfMono, Equiv.coe_fn_mk]
  by_cases ha : a.val < k - r
  · have hnot : ¬(a.val + r < r) := by omega
    have hi : (f₁ ⟨a.val, ha⟩).val < n := (f₁ ⟨a.val, ha⟩).isLt
    have hsub : n - (f₁ ⟨a.val, ha⟩).val = n - 1 + 1 - (f₁ ⟨a.val, ha⟩).val := by omega
    simp only [ha, ↓reduceDIte, hnot, constrAPosM1_apply, Nat.add_sub_cancel, hsub]
  · have hlt : a.val - (k - r) < r := by omega
    simp only [ha, ↓reduceDIte, hlt, constrAPosM0_apply]

private theorem mul_add_mul_lt_of_lt {A B J J' : ℕ} (hAB : B < A) (hJJ' : J' < J) :
    A * J' + B * J < A * J + B * J' := by
  have h1 : A = B + (A - B) := (Nat.add_sub_of_le (le_of_lt hAB)).symm
  have h2 : J = J' + (J - J') := (Nat.add_sub_of_le (le_of_lt hJJ')).symm
  have hpos : 0 < (A - B) * (J - J') := Nat.mul_pos (by omega) (by omega)
  have hid :
      (B + (A - B)) * (J' + (J - J')) + B * J' =
        ((B + (A - B)) * J' + B * (J' + (J - J'))) + (A - B) * (J - J') := by
    ring
  rw [← h1, ← h2] at hid
  omega

private theorem case2_mul_add_ident {A B k j j' : ℕ} (hjj' : j < j') (hj' : j' < k) :
    A * (k - j) + B * (j' + 1) = (A * (k - j') + B * (j + 1)) + (A + B) * (j' - j) := by
  have h1 : k - j = (k - j') + (j' - j) := by omega
  have h2 : j' + 1 = (j + 1) + (j' - j) := by omega
  rw [h1, h2]
  ring

private theorem hatMNatOfMono_monge {n k c r : ℕ}
    (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n) (hf₀ : StrictMono f₀) (hf₁ : StrictMono f₁) :
    (∀ a b j j' : Fin k, a < b → j < j' →
      hatMNatOfMono c r f₀ f₁ a j' + hatMNatOfMono c r f₀ f₁ b j ≤
        hatMNatOfMono c r f₀ f₁ a j + hatMNatOfMono c r f₀ f₁ b j') ∧
    ((0 < c ∨ ¬(∃ (hr0 : 0 < r) (hrk : r < k),
        (f₀ ⟨0, hr0⟩).val = 0 ∧ (f₁ ⟨k - r - 1, by omega⟩).val = n - 1)) →
      ∀ a b j j' : Fin k, a < b → j < j' →
        hatMNatOfMono c r f₀ f₁ a j' + hatMNatOfMono c r f₀ f₁ b j <
          hatMNatOfMono c r f₀ f₁ a j + hatMNatOfMono c r f₀ f₁ b j') := by
  have hcase : ∀ a b j j' : Fin k, a < b → j < j' →
      hatMNatOfMono c r f₀ f₁ a j' + hatMNatOfMono c r f₀ f₁ b j ≤
        hatMNatOfMono c r f₀ f₁ a j + hatMNatOfMono c r f₀ f₁ b j' ∧
      ((0 < c ∨ ¬(∃ (hr0 : 0 < r) (hrk : r < k),
          (f₀ ⟨0, hr0⟩).val = 0 ∧ (f₁ ⟨k - r - 1, by omega⟩).val = n - 1)) →
        hatMNatOfMono c r f₀ f₁ a j' + hatMNatOfMono c r f₀ f₁ b j <
          hatMNatOfMono c r f₀ f₁ a j + hatMNatOfMono c r f₀ f₁ b j') := by
    intro a b j j' hab hjj'
    have hj_lt : j.val < j'.val := hjj'
    have hj'_lt : j'.val < k := j'.isLt
    simp only [hatMNatOfMono]
    by_cases ha : a.val < k - r
    · by_cases hb : b.val < k - r
      · simp only [ha, hb, ↓reduceDIte]
        have hiab : (f₁ ⟨a.val, ha⟩).val < (f₁ ⟨b.val, hb⟩).val :=
          hf₁ (show (⟨a.val, ha⟩ : Fin (k - r)) < ⟨b.val, hb⟩ from hab)
        have hhib : (f₁ ⟨b.val, hb⟩).val < n := (f₁ ⟨b.val, hb⟩).isLt
        have hlt := mul_add_mul_lt_of_lt
          (show n - 1 + c - (f₁ ⟨b.val, hb⟩).val < n - 1 + c - (f₁ ⟨a.val, ha⟩).val by omega)
          (show k - j'.val < k - j.val by omega)
        exact ⟨le_of_lt hlt, fun _ ↦ hlt⟩
      · simp only [ha, hb, ↓reduceDIte]
        have hid := case2_mul_add_ident (A := n - 1 + c - (f₁ ⟨a.val, ha⟩).val)
          (B := (f₀ ⟨b.val - (k - r), by omega⟩).val + c) hj_lt hj'_lt
        refine ⟨by omega, fun hcond ↦ ?_⟩
        have hpos : 0 < (n - 1 + c - (f₁ ⟨a.val, ha⟩).val) +
            ((f₀ ⟨b.val - (k - r), by omega⟩).val + c) := by
          rcases hcond with hc | hnc
          · omega
          · by_contra hzero
            apply hnc
            have hr0 : 0 < r := by omega
            have hrk : r < k := by omega
            have hle0 : (f₀ ⟨0, hr0⟩).val ≤ (f₀ ⟨b.val - (k - r), by omega⟩).val :=
              hf₀.monotone (Nat.zero_le _)
            have hle1 : (f₁ ⟨a.val, ha⟩).val ≤ (f₁ ⟨k - r - 1, by omega⟩).val :=
              hf₁.monotone (by change a.val ≤ k - r - 1; omega)
            have hlt1 : (f₁ ⟨k - r - 1, by omega⟩).val < n := (f₁ ⟨k - r - 1, by omega⟩).isLt
            exact ⟨hr0, hrk, by omega, by omega⟩
        have hmul_pos : 0 < ((n - 1 + c - (f₁ ⟨a.val, ha⟩).val) +
            ((f₀ ⟨b.val - (k - r), by omega⟩).val + c)) * (j'.val - j.val) :=
          Nat.mul_pos hpos (by omega)
        omega
    · have hb : ¬(b.val < k - r) := by omega
      simp only [ha, hb, ↓reduceDIte]
      have hiab : (f₀ ⟨a.val - (k - r), by omega⟩).val < (f₀ ⟨b.val - (k - r), by omega⟩).val :=
        hf₀ (show (⟨a.val - (k - r), by omega⟩ : Fin r) < ⟨b.val - (k - r), by omega⟩ by
          change a.val - (k - r) < b.val - (k - r); omega)
      have hlt := mul_add_mul_lt_of_lt
        (show (f₀ ⟨a.val - (k - r), by omega⟩).val + c < (f₀ ⟨b.val - (k - r), by omega⟩).val + c
          by omega)
        (show j.val + 1 < j'.val + 1 by omega)
      exact ⟨by omega, fun _ ↦ by omega⟩
  exact ⟨fun a b j j' hab hjj' ↦ (hcase a b j j' hab hjj').1,
    fun hcond a b j j' hab hjj' ↦ (hcase a b j j' hab hjj').2 hcond⟩

private theorem permSum_stackMatrixOfMono_constrA_le {n k r : ℕ} (hr : r ≤ k)
    (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n)
    (hf₀ : StrictMono f₀) (hf₁ : StrictMono f₁) (σ : Equiv.Perm (Fin k)) :
    permSum (stackMatrixOfMono (constrAM0 n k) (constrAM1 n k) r f₀ f₁) σ ≤
      permSum (stackMatrixOfMono (constrAM0 n k) (constrAM1 n k) r f₀ f₁)
        (stackDomPerm k r hr) := by
  let τ : Equiv.Perm (Fin k) := σ.trans (stackDomPerm k r hr).symm
  have hsum_σ :
      permSum (stackMatrixOfMono (constrAM0 n k) (constrAM1 n k) r f₀ f₁) σ =
        ((∑ j : Fin k, hatMNatOfMono 0 r f₀ f₁ (τ j) j : ℕ) : WithBot ℕ) := by
    rw [permSum_def, coe_sum_withBot]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hσ_eq : σ j = stackDomPerm k r hr (τ j) := by simp [τ]
    rw [hσ_eq, stackMatrixOfMono_constrA_eq hr f₀ f₁ (τ j) j]
  have hsum_dom :
      permSum (stackMatrixOfMono (constrAM0 n k) (constrAM1 n k) r f₀ f₁) (stackDomPerm k r hr) =
        ((∑ j : Fin k, hatMNatOfMono 0 r f₀ f₁ j j : ℕ) : WithBot ℕ) := by
    rw [permSum_def, coe_sum_withBot]
    exact Finset.sum_congr rfl fun j _ ↦ stackMatrixOfMono_constrA_eq hr f₀ f₁ j j
  rw [hsum_σ, hsum_dom, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_le_coe]
  exact (perm_sum_le_and_lt_of_monge (hatMNatOfMono 0 r f₀ f₁)
    (hatMNatOfMono_monge f₀ f₁ hf₀ hf₁).1).1 τ

private theorem isDominantPerm_stackMatrixOfMono_of_eq {n k c r : ℕ} (hr : r ≤ k)
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n)
    (hf₀ : StrictMono f₀) (hf₁ : StrictMono f₁)
    (heq : ∀ a j : Fin k,
      stackMatrixOfMono M0 M1 r f₀ f₁ (stackDomPerm k r hr a) j =
        ((hatMNatOfMono c r f₀ f₁ a j : ℕ) : WithBot ℕ))
    (hcond : 0 < c ∨ ¬(∃ (hr0 : 0 < r) (hrk : r < k),
      (f₀ ⟨0, hr0⟩).val = 0 ∧ (f₁ ⟨k - r - 1, by omega⟩).val = n - 1)) :
    IsDominantPerm (stackMatrixOfMono M0 M1 r f₀ f₁) (stackDomPerm k r hr) := by
  have hsum : ∀ σ : Equiv.Perm (Fin k),
      permSum (stackMatrixOfMono M0 M1 r f₀ f₁) σ =
        ((∑ j : Fin k, hatMNatOfMono c r f₀ f₁ ((σ.trans (stackDomPerm k r hr).symm) j) j : ℕ) :
          WithBot ℕ) := fun σ ↦ by
    rw [permSum_def, coe_sum_withBot]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hσ_eq : σ j = stackDomPerm k r hr ((σ.trans (stackDomPerm k r hr).symm) j) := by simp
      rw [hσ_eq, heq]
  rw [isDominantPerm_iff]
  refine ⟨by rw [hsum]; exact WithBot.coe_ne_bot, fun σ hσ ↦ ?_⟩
  rw [hsum σ, hsum (stackDomPerm k r hr), Equiv.self_trans_symm, Nat.cast_withBot, Nat.cast_withBot,
    WithBot.coe_lt_coe]
  refine (perm_sum_le_and_lt_of_monge (hatMNatOfMono c r f₀ f₁)
    (hatMNatOfMono_monge f₀ f₁ hf₀ hf₁).1).2 ((hatMNatOfMono_monge f₀ f₁ hf₀ hf₁).2 hcond) _
    fun h1 ↦ hσ (Equiv.ext fun j ↦ ?_)
  have hj := congrFun (congrArg DFunLike.coe h1) j
  simp only [Equiv.trans_apply, Equiv.Perm.coe_one, id_eq] at hj
  simpa using congrArg (stackDomPerm k r hr) hj

private theorem isDominantPerm_stackMatrixOfMono_constrA {n k r : ℕ} (hr : r ≤ k)
    (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n) (hf₀ : StrictMono f₀) (hf₁ : StrictMono f₁)
    (hnc : ¬(∃ (hr0 : 0 < r) (hrk : r < k),
      (f₀ ⟨0, hr0⟩).val = 0 ∧ (f₁ ⟨k - r - 1, by omega⟩).val = n - 1)) :
    IsDominantPerm (stackMatrixOfMono (constrAM0 n k) (constrAM1 n k) r f₀ f₁)
      (stackDomPerm k r hr) :=
  isDominantPerm_stackMatrixOfMono_of_eq hr _ _ f₀ f₁ hf₀ hf₁
    (stackMatrixOfMono_constrA_eq hr f₀ f₁) (Or.inr hnc)

private theorem isDominantPerm_stackMatrixOfMono_constrAPos {n k r : ℕ} (hr : r ≤ k)
    (f₀ : Fin r → Fin n) (f₁ : Fin (k - r) → Fin n)
    (hf₀ : StrictMono f₀) (hf₁ : StrictMono f₁) :
    IsDominantPerm (stackMatrixOfMono (constrAPosM0 n k) (constrAPosM1 n k) r f₀ f₁)
      (stackDomPerm k r hr) :=
  isDominantPerm_stackMatrixOfMono_of_eq hr _ _ f₀ f₁ hf₀ hf₁
    (stackMatrixOfMono_constrAPos_eq hr f₀ f₁) (Or.inl Nat.one_pos)

/-- For any $r \in [0 : k]$ and any row subsets $R_0, R_1 \subseteq \mathrm{Fin}\ n$ with
$|R_0| = r$ and $|R_1| = k - r$, the permutation `stackDomPerm k r hr` achieves the maximum
permutation sum of `stackSubmatrix (constrAM0 n k) (constrAM1 n k) r R₀ R₁ h₀ h₁`. -/
theorem permSum_stackSubmatrix_constrA_le {n k r : ℕ} (hr : r ≤ k)
    (R₀ R₁ : Finset (Fin n)) (h₀ : R₀.card = r) (h₁ : R₁.card = k - r) (σ : Equiv.Perm (Fin k)) :
    permSum (stackSubmatrix (constrAM0 n k) (constrAM1 n k) r R₀ R₁ h₀ h₁) σ ≤
      permSum (stackSubmatrix (constrAM0 n k) (constrAM1 n k) r R₀ R₁ h₀ h₁)
        (stackDomPerm k r hr) :=
  permSum_stackMatrixOfMono_constrA_le hr (R₀.orderEmbOfFin h₀) (R₁.orderEmbOfFin h₁)
    (R₀.orderEmbOfFin h₀).strictMono (R₁.orderEmbOfFin h₁).strictMono σ

/-- Under `StackedRowNonCollision R₀ R₁`, `stackDomPerm k r hr` is the unique dominant permutation
of `stackSubmatrix (constrAM0 n k) (constrAM1 n k) r R₀ R₁ h₀ h₁`. -/
theorem isDominantPerm_stackSubmatrix_constrA {n k r : ℕ} (hr : r ≤ k)
    (R₀ R₁ : Finset (Fin n)) (h₀ : R₀.card = r) (h₁ : R₁.card = k - r)
    (hnc : StackedRowNonCollision R₀ R₁) :
    IsDominantPerm (stackSubmatrix (constrAM0 n k) (constrAM1 n k) r R₀ R₁ h₀ h₁)
      (stackDomPerm k r hr) := by
  refine isDominantPerm_stackMatrixOfMono_constrA hr (R₀.orderEmbOfFin h₀) (R₁.orderEmbOfFin h₁)
    (R₀.orderEmbOfFin h₀).strictMono (R₁.orderEmbOfFin h₁).strictMono ?_
  rintro ⟨hr0, hrk, h0, h1⟩
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (R₀.orderEmbOfFin h₀ ⟨0, hr0⟩).isLt
  apply hnc
  refine ⟨hn0, ?_, ?_⟩
  · have heq : R₀.orderEmbOfFin h₀ ⟨0, hr0⟩ = ⟨0, hn0⟩ := Fin.ext h0
    rw [← heq]
    exact Finset.orderEmbOfFin_mem R₀ h₀ _
  · have heq :
        R₁.orderEmbOfFin h₁ ⟨k - r - 1, by omega⟩ = ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ :=
      Fin.ext h1
    rw [← heq]
    exact Finset.orderEmbOfFin_mem R₁ h₁ _

theorem hasDominantPerm_stackSubmatrix_constrA {n k r : ℕ} (hr : r ≤ k)
    (R₀ R₁ : Finset (Fin n)) (h₀ : R₀.card = r) (h₁ : R₁.card = k - r)
    (hnc : StackedRowNonCollision R₀ R₁) :
    HasDominantPerm (stackSubmatrix (constrAM0 n k) (constrAM1 n k) r R₀ R₁ h₀ h₁) :=
  (isDominantPerm_stackSubmatrix_constrA hr R₀ R₁ h₀ h₁ hnc).hasDominantPerm

/-- For every $r \in [0 : k]$ and every $R_0, R_1 \subseteq \mathrm{Fin}\ n$ with $|R_0| = r$ and
$|R_1| = k - r$, `stackDomPerm k r hr` is the unique dominant permutation of
`stackSubmatrix (constrAPosM0 n k) (constrAPosM1 n k) r R₀ R₁ h₀ h₁`. -/
theorem isDominantPerm_stackSubmatrix_constrAPos {n k r : ℕ} (hr : r ≤ k)
    (R₀ R₁ : Finset (Fin n)) (h₀ : R₀.card = r) (h₁ : R₁.card = k - r) :
    IsDominantPerm (stackSubmatrix (constrAPosM0 n k) (constrAPosM1 n k) r R₀ R₁ h₀ h₁)
      (stackDomPerm k r hr) :=
  isDominantPerm_stackMatrixOfMono_constrAPos hr (R₀.orderEmbOfFin h₀) (R₁.orderEmbOfFin h₁)
    (R₀.orderEmbOfFin h₀).strictMono (R₁.orderEmbOfFin h₁).strictMono

theorem hasDominantPerm_stackSubmatrix_constrAPos {n k r : ℕ} (hr : r ≤ k)
    (R₀ R₁ : Finset (Fin n)) (h₀ : R₀.card = r) (h₁ : R₁.card = k - r) :
    HasDominantPerm (stackSubmatrix (constrAPosM0 n k) (constrAPosM1 n k) r R₀ R₁ h₀ h₁) :=
  (isDominantPerm_stackSubmatrix_constrAPos hr R₀ R₁ h₀ h₁).hasDominantPerm

/-! ## Appendix D, Corollary 1: Constrained Dominant Submatrices -/

private theorem permSum_stackMatrixOfMono_lt_dominantSum {n k r : ℕ} (hr : r ≤ k)
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (hM0 : ∀ j : Fin k, StrictMono (fun i : Fin n ↦ M0 i j))
    (hM1 : ∀ j : Fin k, StrictAnti (fun i : Fin n ↦ M1 i j))
    (f₀ f₀' : Fin r → Fin n) (f₁ f₁' : Fin (k - r) → Fin n)
    (hle₀ : ∀ a : Fin r, f₀' a ≤ f₀ a) (hle₁ : ∀ a : Fin (k - r), f₁ a ≤ f₁' a)
    (hne : (∃ a : Fin r, f₀' a ≠ f₀ a) ∨ (∃ a : Fin (k - r), f₁' a ≠ f₁ a))
    (hdom : IsDominantPerm (stackMatrixOfMono M0 M1 r f₀ f₁) (stackDomPerm k r hr))
    (hmax' : ∀ σ' : Equiv.Perm (Fin k),
      permSum (stackMatrixOfMono M0 M1 r f₀' f₁') σ' ≤
        permSum (stackMatrixOfMono M0 M1 r f₀' f₁') (stackDomPerm k r hr))
    (σ' : Equiv.Perm (Fin k)) :
    permSum (stackMatrixOfMono M0 M1 r f₀' f₁') σ' <
      ↑(dominantSum (stackMatrixOfMono M0 M1 r f₀ f₁)) := by
  refine lt_of_le_of_lt (hmax' σ') ?_
  rw [← hdom.permSum_eq_dominantSum, permSum_def, permSum_def]
  have hentry : ∀ j : Fin k,
      stackMatrixOfMono M0 M1 r f₀' f₁' (stackDomPerm k r hr j) j ≤
        stackMatrixOfMono M0 M1 r f₀ f₁ (stackDomPerm k r hr j) j := by
    intro j
    simp only [stackMatrixOfMono]
    split_ifs with ha
    · exact (hM0 j).monotone (hle₀ ⟨_, ha⟩)
    · exact (hM1 j).antitone (hle₁ ⟨_, by omega⟩)
  have hex_lt : ∃ j₀ : Fin k,
      stackMatrixOfMono M0 M1 r f₀' f₁' (stackDomPerm k r hr j₀) j₀ <
        stackMatrixOfMono M0 M1 r f₀ f₁ (stackDomPerm k r hr j₀) j₀ := by
    rcases hne with ⟨a₀, ha₀⟩ | ⟨a₁, ha₁⟩
    · let i₀ : Fin k := ⟨a₀.val, by omega⟩
      refine ⟨(stackDomPerm k r hr).symm i₀, ?_⟩
      simp only [stackMatrixOfMono, Equiv.apply_symm_apply]
      have ha : i₀.val < r := a₀.isLt
      simp only [ha, ↓reduceDIte]
      exact hM0 _ (lt_of_le_of_ne (hle₀ a₀) ha₀)
    · let i₁ : Fin k := ⟨a₁.val + r, by omega⟩
      refine ⟨(stackDomPerm k r hr).symm i₁, ?_⟩
      simp only [stackMatrixOfMono, Equiv.apply_symm_apply]
      have ha : ¬(i₁.val < r) := by dsimp [i₁]; omega
      simp only [ha, ↓reduceDIte]
      have hidx : (⟨i₁.val - r, by omega⟩ : Fin (k - r)) = a₁ := by ext; dsimp [i₁]; omega
      rw [hidx]
      exact hM1 _ (lt_of_le_of_ne (hle₁ a₁) ha₁.symm)
  rcases hex_lt with ⟨j₀, hj₀⟩
  exact sum_withBot_lt_sum_of_le_of_lt Finset.univ
    (fun j ↦ stackMatrixOfMono M0 M1 r f₀' f₁' (stackDomPerm k r hr j) j)
    (fun j ↦ stackMatrixOfMono M0 M1 r f₀ f₁ (stackDomPerm k r hr j) j)
    (fun j _ ↦ hdom.entry_ne_bot j) (fun j _ ↦ hentry j) (Finset.mem_univ j₀) hj₀

private theorem orderEmbOfFin_split_bounds {N k r b : ℕ} (hr : r ≤ k)
    (B : Finset (Fin N)) (hB : B.card = k)
    (h_lt : (B.filter (fun x : Fin N ↦ x.val < b)).card = r) :
    (∀ i : Fin k, i.val < r →
      (B.orderEmbOfFin hB i).val < b ∧ (B.orderEmbOfFin hB i).val ≤ b - r + i.val) ∧
    (∀ i : Fin k, r ≤ i.val → b + (i.val - r) ≤ (B.orderEmbOfFin hB i).val) := by
  let e := B.orderEmbOfFin hB
  have hlt_iff : ∀ i : Fin k, (e i).val < b ↔ i.val < r := by
    intro i
    let Blt := B.filter (fun x : Fin N ↦ x.val < b)
    constructor
    · intro hlt
      have hsub : (Finset.Iic i).map e.toEmbedding ⊆ Blt := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_Iic, RelEmbedding.coe_toEmbedding] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.orderEmbOfFin_mem B hB j, lt_of_le_of_lt (e.monotone hj) hlt⟩
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_map, Fin.card_Iic, Blt, h_lt] at hcard
      omega
    · intro hi
      by_contra hge
      have hsub : Blt ⊆ (Finset.Iio i).map e.toEmbedding := by
        intro x hx
        simp only [Blt, Finset.mem_filter] at hx
        have hmem_range : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx.1
        rcases hmem_range with ⟨j, rfl⟩
        simp only [Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
        refine ⟨j, ?_, rfl⟩
        by_contra hj_ge
        have hle : (e i).val ≤ (e j).val := e.monotone (by omega)
        omega
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_map, Fin.card_Iio, Blt, h_lt] at hcard
      omega
  have hfirst : ∀ d : ℕ, ∀ i : Fin k, i.val < r → r - 1 - i.val = d →
      (e i).val ≤ b - r + i.val := by
    intro d
    induction d with
    | zero =>
        intro i hi hd
        have hlt : (e i).val < b := (hlt_iff i).mpr hi
        omega
    | succ d ih =>
        intro i hi hd
        let i' : Fin k := ⟨i.val + 1, by omega⟩
        have ih' := ih i' (by dsimp [i']; omega) (by dsimp [i']; omega)
        have hstep : (e i).val < (e i').val := e.strictMono (Nat.lt_succ_self i.val)
        have hi' : i'.val = i.val + 1 := rfl
        rw [hi'] at ih'
        omega
  have hsecond : ∀ d : ℕ, ∀ i : Fin k, r ≤ i.val → i.val - r = d →
      b + (i.val - r) ≤ (e i).val := by
    intro d
    induction d with
    | zero =>
        intro i hi hd
        have hnlt : ¬((e i).val < b) := by rw [hlt_iff]; omega
        omega
    | succ d ih =>
        intro i hi hd
        let i' : Fin k := ⟨i.val - 1, by omega⟩
        have ih' := ih i' (by dsimp [i']; omega) (by dsimp [i']; omega)
        have hlt_i' : i' < i := by change i.val - 1 < i.val; omega
        have hstep : (e i').val < (e i).val := e.strictMono hlt_i'
        have hi' : i'.val = i.val - 1 := rfl
        rw [hi'] at ih'
        omega
  refine ⟨fun i hi ↦ ⟨(hlt_iff i).mpr hi, hfirst (r - 1 - i.val) i hi rfl⟩,
    fun i hi ↦ hsecond (i.val - r) i hi rfl⟩

/-- The $(w_0 + w_1) \times k$ augmented matrix $\hat{M}$ of Corollary 1
(`\label{cor:M_dom_sub_mat}`) formed by stacking $w_0$ rows `S₀` of $M^{(0)}$ above $w_1$ rows
`S₁` of $M^{(1)}$. -/
noncomputable def augmentedStackMatrix {n k w₀ w₁ : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (S₀ S₁ : Finset (Fin n)) (hS₀ : S₀.card = w₀) (hS₁ : S₁.card = w₁) :
    Matrix (Fin (w₀ + w₁)) (Fin k) (WithBot ℕ) :=
  fun a j ↦
    if h : a.val < w₀ then M0 (S₀.orderEmbOfFin hS₀ ⟨a.val, h⟩) j
    else M1 (S₁.orderEmbOfFin hS₁ ⟨a.val - w₀, by omega⟩) j

@[simp]
theorem augmentedStackMatrix_apply {n k w₀ w₁ : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (S₀ S₁ : Finset (Fin n)) (hS₀ : S₀.card = w₀) (hS₁ : S₁.card = w₁)
    (a : Fin (w₀ + w₁)) (j : Fin k) :
    augmentedStackMatrix M0 M1 S₀ S₁ hS₀ hS₁ a j =
      if h : a.val < w₀ then M0 (S₀.orderEmbOfFin hS₀ ⟨a.val, h⟩) j
      else M1 (S₁.orderEmbOfFin hS₁ ⟨a.val - w₀, by omega⟩) j := by
  rfl

/-- Admissible $k$-row subsets of `augmentedStackMatrix` selecting $r$ rows from the top
$w_0$ rows (from $M^{(0)}$) and $k - r$ rows from the bottom $w_1$ rows (from $M^{(1)}$). -/
def augmentedAdmissible (w₀ w₁ r k : ℕ) : Set (Finset (Fin (w₀ + w₁))) :=
  {A : Finset (Fin (w₀ + w₁)) |
    A.card = k ∧ (A.filter (fun a : Fin (w₀ + w₁) ↦ a.val < w₀)).card = r}

@[simp]
theorem mem_augmentedAdmissible_iff (w₀ w₁ r k : ℕ) (A : Finset (Fin (w₀ + w₁))) :
    A ∈ augmentedAdmissible w₀ w₁ r k ↔
      A.card = k ∧ (A.filter (fun a : Fin (w₀ + w₁) ↦ a.val < w₀)).card = r :=
  Iff.rfl

private def augmentedMiddleEmb (w₀ w₁ r k : ℕ) (h : w₀ - r + k ≤ w₀ + w₁) :
    Fin k ↪o Fin (w₀ + w₁) where
  toFun i := ⟨w₀ - r + i.val, by omega⟩
  inj' i₁ i₂ heq := Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))
  map_rel_iff' := by
    intro i₁ i₂
    change w₀ - r + i₁.val ≤ w₀ - r + i₂.val ↔ i₁.val ≤ i₂.val
    omega

@[simp]
private theorem augmentedMiddleEmb_apply (w₀ w₁ r k : ℕ) (h : w₀ - r + k ≤ w₀ + w₁) (i : Fin k) :
    augmentedMiddleEmb w₀ w₁ r k h i = ⟨w₀ - r + i.val, by omega⟩ :=
  rfl

/-- The middle $k$-row block $[w_0 - r, w_0 - r + k)$ in Corollary 1 (`\label{cor:M_dom_sub_mat}`).
-/
def augmentedMiddleBlock (w₀ w₁ r k : ℕ) (h : w₀ - r + k ≤ w₀ + w₁) :
    Finset (Fin (w₀ + w₁)) :=
  Finset.univ.map (augmentedMiddleEmb w₀ w₁ r k h).toEmbedding

@[simp]
theorem card_augmentedMiddleBlock (w₀ w₁ r k : ℕ) (h : w₀ - r + k ≤ w₀ + w₁) :
    (augmentedMiddleBlock w₀ w₁ r k h).card = k := by
  simp [augmentedMiddleBlock]

private theorem augmentedMiddleBlock_orderEmbOfFin (w₀ w₁ r k : ℕ) (h : w₀ - r + k ≤ w₀ + w₁) :
    (augmentedMiddleBlock w₀ w₁ r k h).orderEmbOfFin (card_augmentedMiddleBlock w₀ w₁ r k h) =
      augmentedMiddleEmb w₀ w₁ r k h :=
  (Finset.orderEmbOfFin_unique' (card_augmentedMiddleBlock w₀ w₁ r k h)
    (fun i ↦ by simp [augmentedMiddleBlock])).symm

private theorem augmentedMiddleBlock_mem_augmentedAdmissible {w₀ w₁ r k : ℕ}
    (hrk : r ≤ k) (hr0 : r ≤ w₀) (hr1 : k - r ≤ w₁) :
    augmentedMiddleBlock w₀ w₁ r k (by omega) ∈ augmentedAdmissible w₀ w₁ r k := by
  rw [mem_augmentedAdmissible_iff]
  refine ⟨card_augmentedMiddleBlock _ _ _ _ _, ?_⟩
  let emb : Fin r ↪ Fin (w₀ + w₁) :=
    ⟨fun i ↦ ⟨w₀ - r + i.val, by omega⟩,
     fun i₁ i₂ heq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))⟩
  have hfilt :
      (augmentedMiddleBlock w₀ w₁ r k (by omega)).filter
          (fun a : Fin (w₀ + w₁) ↦ a.val < w₀) =
        Finset.univ.map emb := by
    ext a
    simp only [augmentedMiddleBlock, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
      true_and, RelEmbedding.coe_toEmbedding, augmentedMiddleEmb_apply]
    constructor
    · rintro ⟨⟨i, rfl⟩, hlt⟩
      exact ⟨⟨i.val, by change w₀ - r + i.val < w₀ at hlt; omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨⟨i.val, by omega⟩, rfl⟩, ?_⟩
      change w₀ - r + i.val < w₀
      omega
  rw [hfilt, Finset.card_map, Finset.card_fin]

private theorem isConstrainedDominantSubmatrix_augmentedStack_of_props {n k w₀ w₁ r : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (hM0 : ∀ j : Fin k, StrictMono (fun i : Fin n ↦ M0 i j))
    (hM1 : ∀ j : Fin k, StrictAnti (fun i : Fin n ↦ M1 i j))
    (S₀ S₁ : Finset (Fin n)) (hS₀ : S₀.card = w₀) (hS₁ : S₁.card = w₁)
    (hrk : r ≤ k) (hr0 : r ≤ w₀) (hr1 : k - r ≤ w₁)
    (hdom_opt :
      let f₀ : Fin r → Fin n := fun a ↦ S₀.orderEmbOfFin hS₀ ⟨w₀ - r + a.val, by omega⟩
      let f₁ : Fin (k - r) → Fin n := fun a ↦ S₁.orderEmbOfFin hS₁ ⟨a.val, by omega⟩
      IsDominantPerm (stackMatrixOfMono M0 M1 r f₀ f₁) (stackDomPerm k r hrk))
    (hmax_all : ∀ (f₀' : Fin r → Fin n) (f₁' : Fin (k - r) → Fin n),
      StrictMono f₀' → StrictMono f₁' → ∀ σ' : Equiv.Perm (Fin k),
        permSum (stackMatrixOfMono M0 M1 r f₀' f₁') σ' ≤
          permSum (stackMatrixOfMono M0 M1 r f₀' f₁') (stackDomPerm k r hrk)) :
    IsConstrainedDominantSubmatrix (augmentedStackMatrix M0 M1 S₀ S₁ hS₀ hS₁)
      (augmentedAdmissible w₀ w₁ r k)
      (augmentedMiddleBlock w₀ w₁ r k (by omega)) (card_augmentedMiddleBlock w₀ w₁ r k (by omega))
      := by
  let M_mid := augmentedMiddleBlock w₀ w₁ r k (by omega)
  have hM_mid_adm : M_mid ∈ augmentedAdmissible w₀ w₁ r k :=
    augmentedMiddleBlock_mem_augmentedAdmissible hrk hr0 hr1
  have hsub_stack : ∀ (A : Finset (Fin (w₀ + w₁))) (hA : A.card = k),
      A ∈ augmentedAdmissible w₀ w₁ r k →
      ∃ (hb : (∀ i : Fin k, i.val < r → (A.orderEmbOfFin hA i).val < w₀) ∧
          (∀ i : Fin k, r ≤ i.val → w₀ ≤ (A.orderEmbOfFin hA i).val)),
        rowSubmatrix (augmentedStackMatrix M0 M1 S₀ S₁ hS₀ hS₁) A hA =
          stackMatrixOfMono M0 M1 r
            (fun a : Fin r ↦
              S₀.orderEmbOfFin hS₀ ⟨(A.orderEmbOfFin hA ⟨a.val, by omega⟩).val,
                hb.1 _ a.isLt⟩)
            (fun a : Fin (k - r) ↦
              S₁.orderEmbOfFin hS₁ ⟨(A.orderEmbOfFin hA ⟨a.val + r, by omega⟩).val - w₀, by
                have hlt := (A.orderEmbOfFin hA ⟨a.val + r, by omega⟩).isLt
                have hge := hb.2 ⟨a.val + r, by omega⟩ (Nat.le_add_left r _)
                omega⟩) := by
    intro A hA hF
    have hsp := orderEmbOfFin_split_bounds hrk A hA hF.2
    have hb1 : ∀ i : Fin k, i.val < r → (A.orderEmbOfFin hA i).val < w₀ :=
      fun i hi ↦ (hsp.1 i hi).1
    have hb2 : ∀ i : Fin k, r ≤ i.val → w₀ ≤ (A.orderEmbOfFin hA i).val :=
      fun i hi ↦ le_trans (Nat.le_add_right _ _) (hsp.2 i hi)
    refine ⟨⟨hb1, hb2⟩, ?_⟩
    ext i j
    simp only [rowSubmatrix_apply, augmentedStackMatrix_apply, stackMatrixOfMono]
    by_cases hi : i.val < r
    · have hlt := hb1 i hi
      simp only [hi, ↓reduceDIte, hlt]
    · have hge := hb2 i (by omega)
      have hnlt : ¬((A.orderEmbOfFin hA i).val < w₀) := by omega
      have hidx : (⟨i.val - r + r, by omega⟩ : Fin k) = i := by ext; dsimp; omega
      simp only [hi, ↓reduceDIte, hnlt, hidx]
  let f₀ : Fin r → Fin n := fun a ↦ S₀.orderEmbOfFin hS₀ ⟨w₀ - r + a.val, by omega⟩
  let f₁ : Fin (k - r) → Fin n := fun a ↦ S₁.orderEmbOfFin hS₁ ⟨a.val, by omega⟩
  have hmid_eq :
      rowSubmatrix (augmentedStackMatrix M0 M1 S₀ S₁ hS₀ hS₁) M_mid
          (card_augmentedMiddleBlock w₀ w₁ r k (by omega)) =
        stackMatrixOfMono M0 M1 r f₀ f₁ := by
    rcases hsub_stack M_mid (card_augmentedMiddleBlock w₀ w₁ r k (by omega)) hM_mid_adm with
      ⟨_, heq⟩
    rw [heq]
    congr 1
    · funext a
      simp only [M_mid, augmentedMiddleBlock_orderEmbOfFin, augmentedMiddleEmb_apply, f₀]
    · funext a
      simp only [M_mid, augmentedMiddleBlock_orderEmbOfFin, augmentedMiddleEmb_apply, f₁]
      congr 1
      ext
      dsimp
      omega
  rw [isConstrainedDominantSubmatrix_iff]
  refine ⟨hM_mid_adm, by rw [hmid_eq]; exact hdom_opt.hasDominantPerm,
    fun A hA hFA hne σ' ↦ ?_⟩
  rcases hsub_stack A hA hFA with ⟨hb, hA_eq⟩
  have hsp := orderEmbOfFin_split_bounds hrk A hA hFA.2
  let f₀' : Fin r → Fin n :=
    fun a ↦ S₀.orderEmbOfFin hS₀ ⟨(A.orderEmbOfFin hA ⟨a.val, by omega⟩).val, hb.1 _ a.isLt⟩
  let f₁' : Fin (k - r) → Fin n :=
    fun a ↦ S₁.orderEmbOfFin hS₁ ⟨(A.orderEmbOfFin hA ⟨a.val + r, by omega⟩).val - w₀, by
      have hlt := (A.orderEmbOfFin hA ⟨a.val + r, by omega⟩).isLt
      have hge := hb.2 ⟨a.val + r, by omega⟩ (Nat.le_add_left r _)
      omega⟩
  have hf₀' : StrictMono f₀' := fun a₁ a₂ hlt ↦
    (S₀.orderEmbOfFin hS₀).strictMono ((A.orderEmbOfFin hA).strictMono
      (show (⟨a₁.val, _⟩ : Fin k) < ⟨a₂.val, _⟩ from hlt))
  have hf₁' : StrictMono f₁' := fun a₁ a₂ hlt ↦ by
    refine (S₁.orderEmbOfFin hS₁).strictMono ?_
    change (A.orderEmbOfFin hA ⟨a₁.val + r, _⟩).val - w₀ <
      (A.orderEmbOfFin hA ⟨a₂.val + r, _⟩).val - w₀
    have hge1 := hb.2 ⟨a₁.val + r, by omega⟩ (Nat.le_add_left r _)
    have hlt12 : (A.orderEmbOfFin hA ⟨a₁.val + r, by omega⟩).val <
        (A.orderEmbOfFin hA ⟨a₂.val + r, by omega⟩).val :=
      (A.orderEmbOfFin hA).strictMono (Nat.add_lt_add_right hlt r)
    omega
  rw [hmid_eq, hA_eq]
  refine permSum_stackMatrixOfMono_lt_dominantSum hrk M0 M1 hM0 hM1 f₀ f₀' f₁ f₁'
    (fun a ↦ (S₀.orderEmbOfFin hS₀).monotone (by
      change (A.orderEmbOfFin hA ⟨a.val, by omega⟩).val ≤ w₀ - r + a.val
      exact (hsp.1 ⟨a.val, by omega⟩ a.isLt).2))
    (fun a ↦ (S₁.orderEmbOfFin hS₁).monotone (by
      change a.val ≤ (A.orderEmbOfFin hA ⟨a.val + r, by omega⟩).val - w₀
      have hge := hsp.2 ⟨a.val + r, by omega⟩ (Nat.le_add_left r _)
      dsimp at hge
      omega))
    ?_ hdom_opt (hmax_all f₀' f₁' hf₀' hf₁') σ'
  by_contra hnot
  push Not at hnot
  apply hne
  have hemb : A.orderEmbOfFin hA =
      M_mid.orderEmbOfFin (card_augmentedMiddleBlock w₀ w₁ r k (by omega)) := by
    rw [augmentedMiddleBlock_orderEmbOfFin]
    ext i
    change (A.orderEmbOfFin hA i).val = w₀ - r + i.val
    by_cases hi : i.val < r
    · have h0 := (S₀.orderEmbOfFin hS₀).injective (hnot.1 ⟨i.val, hi⟩)
      exact congrArg Fin.val h0
    · have h1 := (S₁.orderEmbOfFin hS₁).injective (hnot.2 ⟨i.val - r, by omega⟩)
      have hidx : (⟨i.val - r + r, by omega⟩ : Fin k) = i := by ext; dsimp; omega
      have hval := congrArg Fin.val h1
      dsimp [f₁', f₁] at hval
      rw [hidx] at hval
      have hge := hb.2 i (by omega)
      omega
  rw [← Finset.coe_inj, ← Finset.range_orderEmbOfFin A hA,
    ← Finset.range_orderEmbOfFin M_mid (card_augmentedMiddleBlock w₀ w₁ r k (by omega)), hemb]

/-- Standalone Corollary 1 (`\label{cor:M_dom_sub_mat}`) for `constrAPos`: for any $r \in [0 : k]$,
any $w_0 \ge r$ rows `S₀` of $M^{(0)}_{\mathrm{pos}}$, and any $w_1 \ge k - r$ rows `S₁` of
$M^{(1)}_{\mathrm{pos}}$, the middle block $[w_0 - r, w_0 - r + k)$ is unconditionally the
constrained dominant submatrix of `augmentedStackMatrix`. -/
theorem isConstrainedDominantSubmatrix_augmentedStack_constrAPos {n k w₀ w₁ r : ℕ}
    (S₀ S₁ : Finset (Fin n)) (hS₀ : S₀.card = w₀) (hS₁ : S₁.card = w₁)
    (hrk : r ≤ k) (hr0 : r ≤ w₀) (hr1 : k - r ≤ w₁) :
    IsConstrainedDominantSubmatrix
      (augmentedStackMatrix (constrAPosM0 n k) (constrAPosM1 n k) S₀ S₁ hS₀ hS₁)
      (augmentedAdmissible w₀ w₁ r k)
      (augmentedMiddleBlock w₀ w₁ r k (by omega)) (card_augmentedMiddleBlock w₀ w₁ r k (by omega))
      :=
  isConstrainedDominantSubmatrix_augmentedStack_of_props (constrAPosM0 n k) (constrAPosM1 n k)
    constrAPosM0_strictMono_row constrAPosM1_strictAnti_row S₀ S₁ hS₀ hS₁ hrk hr0 hr1
    (isDominantPerm_stackMatrixOfMono_constrAPos hrk _ _
      (fun a₁ a₂ hlt ↦ (S₀.orderEmbOfFin hS₀).strictMono (by
        change w₀ - r + a₁.val < w₀ - r + a₂.val; omega))
      (fun a₁ a₂ hlt ↦ (S₁.orderEmbOfFin hS₁).strictMono (by exact hlt)))
    (fun f₀' f₁' hf₀' hf₁' σ' ↦
      (isDominantPerm_stackMatrixOfMono_constrAPos hrk f₀' f₁' hf₀' hf₁').le σ')

/-- Repaired standalone Corollary 1 (`\label{cor:M_dom_sub_mat}`) for Construction A (`constrA`):
under non-collision of the boundary middle rows (`¬ (0 < r ∧ r < k ∧ row 0 ∈ middle ∧ row (n - 1)
∈ middle)`), the middle block $[w_0 - r, w_0 - r + k)$ is the constrained dominant submatrix of
`augmentedStackMatrix`. -/
theorem isConstrainedDominantSubmatrix_augmentedStack_constrA {n k w₀ w₁ r : ℕ}
    (S₀ S₁ : Finset (Fin n)) (hS₀ : S₀.card = w₀) (hS₁ : S₁.card = w₁)
    (hrk : r ≤ k) (hr0 : r ≤ w₀) (hr1 : k - r ≤ w₁)
    (hnc : ¬(∃ (h0 : 0 < r) (hk : r < k),
      (S₀.orderEmbOfFin hS₀ ⟨w₀ - r, by omega⟩).val = 0 ∧
      (S₁.orderEmbOfFin hS₁ ⟨k - r - 1, by omega⟩).val = n - 1)) :
    IsConstrainedDominantSubmatrix
      (augmentedStackMatrix (constrAM0 n k) (constrAM1 n k) S₀ S₁ hS₀ hS₁)
      (augmentedAdmissible w₀ w₁ r k)
      (augmentedMiddleBlock w₀ w₁ r k (by omega)) (card_augmentedMiddleBlock w₀ w₁ r k (by omega))
      := by
  refine isConstrainedDominantSubmatrix_augmentedStack_of_props (constrAM0 n k) (constrAM1 n k)
    constrAM0_strictMono_row constrAM1_strictAnti_row S₀ S₁ hS₀ hS₁ hrk hr0 hr1 ?_
    (fun f₀' f₁' hf₀' hf₁' σ' ↦ permSum_stackMatrixOfMono_constrA_le hrk f₀' f₁' hf₀' hf₁' σ')
  refine isDominantPerm_stackMatrixOfMono_constrA hrk _ _
    (fun a₁ a₂ hlt ↦ (S₀.orderEmbOfFin hS₀).strictMono (by
      change w₀ - r + a₁.val < w₀ - r + a₂.val; omega))
    (fun a₁ a₂ hlt ↦ (S₁.orderEmbOfFin hS₁).strictMono hlt) ?_
  rintro ⟨h0, hk, ha0, ha1⟩
  apply hnc
  refine ⟨h0, hk, ?_, ha1⟩
  simpa using ha0

/-- Refutation of unguarded Corollary 1 (Appendix D): for $(n = 4, k = 2,
r = 1, w_0 = 1, w_1 = 1)$ with `S₀ = {0}` and `S₁ = {3}`, all hypotheses of Corollary 1 hold, yet
the middle submatrix equals `errataStacked2x2` and has no dominant permutation, so
`IsConstrainedDominantSubmatrix` is false. -/
theorem not_isConstrainedDominantSubmatrix_augmentedStack_constrA :
    ¬ IsConstrainedDominantSubmatrix
        (@augmentedStackMatrix 4 2 1 1 (constrAM0 4 2) (constrAM1 4 2)
          ({0} : Finset (Fin 4)) ({3} : Finset (Fin 4)) rfl rfl)
        (augmentedAdmissible 1 1 1 2)
        (augmentedMiddleBlock 1 1 1 2 (by decide))
        (card_augmentedMiddleBlock 1 1 1 2 (by decide)) := by
  intro hcon
  have hdom : HasDominantPerm errataStacked2x2 := by
    have heq :
        rowSubmatrix
            (@augmentedStackMatrix 4 2 1 1 (constrAM0 4 2) (constrAM1 4 2)
              ({0} : Finset (Fin 4)) ({3} : Finset (Fin 4)) rfl rfl)
            (augmentedMiddleBlock 1 1 1 2 (by decide))
            (card_augmentedMiddleBlock 1 1 1 2 (by decide)) =
          errataStacked2x2 := by
      rw [errataStacked2x2_eq_zero]
      ext i j
      rw [rowSubmatrix_apply, augmentedMiddleBlock_orderEmbOfFin]
      fin_cases i <;> fin_cases j <;>
        simp [augmentedStackMatrix, constrAM0_apply, constrAM1_apply]
    rw [← heq]
    exact hcon.hasDominantPerm
  exact not_hasDominantPerm_errataStacked2x2 hdom

private theorem isConstrainedDominantSubmatrix_unitMem_of_props {n k τ ℓ : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (hM0 : ∀ j : Fin k, StrictMono (fun i : Fin n ↦ M0 i j))
    (hM1 : ∀ j : Fin k, StrictAnti (fun i : Fin n ↦ M1 i j))
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) (t : Fin ℓ)
    (hdom_opt :
      let r := redCount k R (ℓ - 1 - t.val)
      let hr := (rowOffset_succ_eq_add_redCount hw t).1
      let f₀ : Fin r → Fin n :=
        fun a ↦ (windowRow R hw.sum_card_eq (thickColEmb ℓ k t ⟨a.val, by omega⟩)).2
      let f₁ : Fin (k - r) → Fin n :=
        fun a ↦ (windowRow R hw.sum_card_eq (thickColEmb ℓ k t ⟨a.val + r, by omega⟩)).2
      StrictMono f₀ → StrictMono f₁ →
        IsDominantPerm (stackMatrixOfMono M0 M1 r f₀ f₁) (stackDomPerm k r hr))
    (hmax_all :
      let r := redCount k R (ℓ - 1 - t.val)
      let hr := (rowOffset_succ_eq_add_redCount hw t).1
      ∀ (f₀' : Fin r → Fin n) (f₁' : Fin (k - r) → Fin n), StrictMono f₀' → StrictMono f₁' →
        ∀ σ' : Equiv.Perm (Fin k),
          permSum (stackMatrixOfMono M0 M1 r f₀' f₁') σ' ≤
            permSum (stackMatrixOfMono M0 M1 r f₀' f₁') (stackDomPerm k r hr)) :
    IsConstrainedDominantSubmatrix
      (colSubmatrix (unitMemMdec M0 M1 R hw.sum_card_eq) (thickCol ℓ k t) (card_thickCol ℓ k t))
      (unitMemAdmissible R hw.sum_card_eq t) (thickCol ℓ k t) (card_thickCol ℓ k t) := by
  have hsum := hw.sum_card_eq
  let r := redCount k R (ℓ - 1 - t.val)
  have hr_pair := rowOffset_succ_eq_add_redCount hw t
  have hr : r ≤ k := hr_pair.1
  have hoff_eq : t.val * k + r = rowOffset R (t.val + 1) := hr_pair.2
  have hBF := thickCol_mem_unitMemAdmissible hw t
  have hsub_stack : ∀ (B : Finset (Fin (ℓ * k))) (hB : B.card = k),
      B ∈ unitMemAdmissible R hsum t →
      (∀ i : Fin k, i.val < r → (windowRow R hsum (B.orderEmbOfFin hB i)).1 = t) ∧
        (∀ i : Fin k, r ≤ i.val → (windowRow R hsum (B.orderEmbOfFin hB i)).1.val = t.val + 1) ∧
        rowSubmatrix (colSubmatrix (unitMemMdec M0 M1 R hsum) (thickCol ℓ k t)
          (card_thickCol ℓ k t)) B hB =
          stackMatrixOfMono M0 M1 r
            (fun a : Fin r ↦ (windowRow R hsum (B.orderEmbOfFin hB ⟨a.val, by omega⟩)).2)
            (fun a : Fin (k - r) ↦
              (windowRow R hsum (B.orderEmbOfFin hB ⟨a.val + r, by omega⟩)).2) := by
    intro B hB hF
    rw [mem_unitMemAdmissible_iff] at hF
    have hb := orderEmbOfFin_split_bounds hr B hB hF.2.2
    have hslot0 : ∀ i : Fin k, i.val < r → (windowRow R hsum (B.orderEmbOfFin hB i)).1 = t := by
      intro i hi
      have hlt : (B.orderEmbOfFin hB i).val < rowOffset R (t.val + 1) := (hb.1 i hi).1
      rw [rowOffset_def, ← windowRow_fst_lt_iff R hsum] at hlt
      have hor := hF.2.1 (B.orderEmbOfFin hB i) (Finset.orderEmbOfFin_mem B hB i)
      ext
      omega
    have hslot1 : ∀ i : Fin k, r ≤ i.val →
        (windowRow R hsum (B.orderEmbOfFin hB i)).1.val = t.val + 1 := by
      intro i hi
      have hge := hb.2 i hi
      have hnlt : ¬((B.orderEmbOfFin hB i).val < rowOffset R (t.val + 1)) := by omega
      rw [rowOffset_def, ← windowRow_fst_lt_iff R hsum] at hnlt
      have hor := hF.2.1 (B.orderEmbOfFin hB i) (Finset.orderEmbOfFin_mem B hB i)
      omega
    refine ⟨hslot0, hslot1, ?_⟩
    ext i j
    simp only [rowSubmatrix_apply, colSubmatrix_apply, thickCol_orderEmbOfFin, unitMemMdec_apply,
      windowCol_thickColEmb, stackMatrixOfMono, unitMemCheckM_prod_apply]
    by_cases hi : i.val < r
    · have hs0 := (congrArg Fin.val (hslot0 i hi)).symm
      simp only [hi, ↓reduceDIte, hs0, ↓reduceIte]
    · have hs1 := (hslot1 i (by omega)).symm
      have hne : t.val ≠ (windowRow R hsum (B.orderEmbOfFin hB i)).1.val := by omega
      have hidx : (⟨i.val - r + r, by omega⟩ : Fin k) = i := by ext; dsimp; omega
      simp only [hi, ↓reduceDIte, hne, ↓reduceIte, hs1, hidx]
  have hB_stack := hsub_stack (thickCol ℓ k t) (card_thickCol ℓ k t) hBF
  simp only [thickCol_orderEmbOfFin] at hB_stack
  have hf₀ : StrictMono
      (fun a : Fin r ↦ (windowRow R hsum (thickColEmb ℓ k t ⟨a.val, by omega⟩)).2) :=
    fun a₁ a₂ hlt ↦ windowRow_snd_lt_of_lt R hsum
      ((hB_stack.1 _ a₁.isLt).trans (hB_stack.1 _ a₂.isLt).symm)
      ((thickColEmb ℓ k t).strictMono (show (⟨a₁.val, _⟩ : Fin k) < ⟨a₂.val, _⟩ from hlt))
  have hf₁ : StrictMono
      (fun a : Fin (k - r) ↦ (windowRow R hsum (thickColEmb ℓ k t ⟨a.val + r, by omega⟩)).2) :=
    fun a₁ a₂ hlt ↦ windowRow_snd_lt_of_lt R hsum
      (Fin.ext ((hB_stack.2.1 ⟨a₁.val + r, by omega⟩ (Nat.le_add_left r _)).trans
        (hB_stack.2.1 ⟨a₂.val + r, by omega⟩ (Nat.le_add_left r _)).symm))
      ((thickColEmb ℓ k t).strictMono (Nat.add_lt_add_right hlt r))
  have hdom_B := hdom_opt hf₀ hf₁
  rw [isConstrainedDominantSubmatrix_iff]
  refine ⟨hBF, by rw [hB_stack.2.2]; exact hdom_B.hasDominantPerm, fun B' hB' hF' hne σ' ↦ ?_⟩
  have hB'_stack := hsub_stack B' hB' hF'
  rw [mem_unitMemAdmissible_iff] at hF'
  have hb' := orderEmbOfFin_split_bounds hr B' hB' hF'.2.2
  let f₀ : Fin r → Fin n :=
    fun a ↦ (windowRow R hsum (thickColEmb ℓ k t ⟨a.val, by omega⟩)).2
  let f₁ : Fin (k - r) → Fin n :=
    fun a ↦ (windowRow R hsum (thickColEmb ℓ k t ⟨a.val + r, by omega⟩)).2
  let f₀' : Fin r → Fin n :=
    fun a ↦ (windowRow R hsum (B'.orderEmbOfFin hB' ⟨a.val, by omega⟩)).2
  let f₁' : Fin (k - r) → Fin n :=
    fun a ↦ (windowRow R hsum (B'.orderEmbOfFin hB' ⟨a.val + r, by omega⟩)).2
  have hf₀' : StrictMono f₀' := fun a₁ a₂ hlt ↦
    windowRow_snd_lt_of_lt R hsum ((hB'_stack.1 _ a₁.isLt).trans (hB'_stack.1 _ a₂.isLt).symm)
      ((B'.orderEmbOfFin hB').strictMono (show (⟨a₁.val, _⟩ : Fin k) < ⟨a₂.val, _⟩ from hlt))
  have hf₁' : StrictMono f₁' := fun a₁ a₂ hlt ↦
    windowRow_snd_lt_of_lt R hsum
      (Fin.ext ((hB'_stack.2.1 ⟨a₁.val + r, by omega⟩ (Nat.le_add_left r _)).trans
        (hB'_stack.2.1 ⟨a₂.val + r, by omega⟩ (Nat.le_add_left r _)).symm))
      ((B'.orderEmbOfFin hB').strictMono (Nat.add_lt_add_right hlt r))
  rw [hB_stack.2.2, hB'_stack.2.2]
  refine permSum_stackMatrixOfMono_lt_dominantSum hr M0 M1 hM0 hM1 f₀ f₀' f₁ f₁'
    (fun a ↦ windowRow_snd_le_of_le R hsum
      ((hB'_stack.1 _ a.isLt).trans (hB_stack.1 _ a.isLt).symm) (by
        have hle : (B'.orderEmbOfFin hB' ⟨a.val, by omega⟩).val ≤
            rowOffset R (t.val + 1) - r + a.val := (hb'.1 ⟨a.val, by omega⟩ a.isLt).2
        rw [Fin.le_def, thickColEmb_val]
        dsimp only
        omega))
    (fun a ↦ windowRow_snd_le_of_le R hsum
      (Fin.ext ((hB_stack.2.1 ⟨a.val + r, by omega⟩ (Nat.le_add_left r _)).trans
        (hB'_stack.2.1 ⟨a.val + r, by omega⟩ (Nat.le_add_left r _)).symm)) (by
        have hge := hb'.2 ⟨a.val + r, by omega⟩ (Nat.le_add_left r _)
        rw [Fin.le_def, thickColEmb_val]
        dsimp only at hge ⊢
        omega))
    ?_ hdom_B (hmax_all f₀' f₁' hf₀' hf₁') σ'
  by_contra hnot
  push Not at hnot
  apply hne
  have hemb : B'.orderEmbOfFin hB' = (thickCol ℓ k t).orderEmbOfFin (card_thickCol ℓ k t) := by
    rw [thickCol_orderEmbOfFin]
    ext i
    by_cases hi : i.val < r
    · have h0 := hnot.1 ⟨i.val, hi⟩
      have hs := (hB'_stack.1 i hi).trans (hB_stack.1 i hi).symm
      exact congrArg Fin.val (by
        by_contra hne_row
        exact windowRow_snd_ne_of_ne R hsum hs hne_row h0)
    · have h1 := hnot.2 ⟨i.val - r, by omega⟩
      have hidx : (⟨i.val - r + r, by omega⟩ : Fin k) = i := by ext; dsimp; omega
      dsimp [f₁', f₁] at h1
      rw [hidx] at h1
      have hs := Fin.ext ((hB'_stack.2.1 i (by omega)).trans (hB_stack.2.1 i (by omega)).symm)
      exact congrArg Fin.val (by
        by_contra hne_row
        exact windowRow_snd_ne_of_ne R hsum hs hne_row h1)
  rw [← Finset.coe_inj, ← Finset.range_orderEmbOfFin B' hB',
    ← Finset.range_orderEmbOfFin (thickCol ℓ k t) (card_thickCol ℓ k t), hemb]

/-- For the positive-row-exponent matrices `constrAPosM0` and `constrAPosM1`, every thick column
$\mathcal{A}_t$ of $M_{\mathrm{dec}}$ has $\mathcal{B}_t = \mathcal{A}_t$ as its constrained
dominant submatrix relative to `unitMemAdmissible R hw.sum_card_eq t`. -/
theorem isConstrainedDominantSubmatrix_unitMem_constrAPos {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) (t : Fin ℓ) :
    IsConstrainedDominantSubmatrix
      (colSubmatrix (unitMemMdec (constrAPosM0 n k) (constrAPosM1 n k) R hw.sum_card_eq)
        (thickCol ℓ k t) (card_thickCol ℓ k t))
      (unitMemAdmissible R hw.sum_card_eq t) (thickCol ℓ k t) (card_thickCol ℓ k t) :=
  isConstrainedDominantSubmatrix_unitMem_of_props (constrAPosM0 n k) (constrAPosM1 n k)
    constrAPosM0_strictMono_row constrAPosM1_strictAnti_row hw t
    (fun hf₀ hf₁ ↦ isDominantPerm_stackMatrixOfMono_constrAPos _ _ _ hf₀ hf₁)
    (fun f₀' f₁' hf₀' hf₁' σ' ↦
      (isDominantPerm_stackMatrixOfMono_constrAPos _ f₀' f₁' hf₀' hf₁').le σ')

/-- Under `UnitMemWindowNonCollision hw`, every thick column $\mathcal{A}_t$ of $M_{\mathrm{dec}}$
for `constrAM0` and `constrAM1` has $\mathcal{B}_t = \mathcal{A}_t$ as its constrained dominant
submatrix relative to `unitMemAdmissible R hw.sum_card_eq t`. -/
theorem isConstrainedDominantSubmatrix_unitMem_constrA {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    (hnc : UnitMemWindowNonCollision hw) (t : Fin ℓ) :
    IsConstrainedDominantSubmatrix
      (colSubmatrix (unitMemMdec (constrAM0 n k) (constrAM1 n k) R hw.sum_card_eq)
        (thickCol ℓ k t) (card_thickCol ℓ k t))
      (unitMemAdmissible R hw.sum_card_eq t) (thickCol ℓ k t) (card_thickCol ℓ k t) :=
  isConstrainedDominantSubmatrix_unitMem_of_props (constrAM0 n k) (constrAM1 n k)
    constrAM0_strictMono_row constrAM1_strictAnti_row hw t
    (fun hf₀ hf₁ ↦ isDominantPerm_stackMatrixOfMono_constrA _ _ _ hf₀ hf₁ (by
      rintro ⟨hr0, hrk, h0, h1⟩
      have hidx :
          (⟨k - redCount k R (ℓ - 1 - t.val) - 1 + redCount k R (ℓ - 1 - t.val), by omega⟩ :
            Fin k) = ⟨k - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at h1
      rw [unitMemWindowNonCollision_iff] at hnc
      exact hnc t ⟨hr0, hrk, h0, h1⟩))
    (fun f₀' f₁' hf₀' hf₁' σ' ↦ permSum_stackMatrixOfMono_constrA_le _ f₀' f₁' hf₀' hf₁' σ')

end Papers.arxiv_2305_06303
