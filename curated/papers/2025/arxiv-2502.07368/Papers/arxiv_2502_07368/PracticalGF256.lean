module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Wang, "Bidirectional Piggybacking Design
   for Systematic Nodes with Sub-Packetization $l=2$", arXiv:2502.07368 (v1),
   https://arxiv.org/abs/2502.07368. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07368.MDSProperty
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Practical Considerations over $\mathbb{F}_{2^8} / \mathbb{F}_{2^4}$ (Section IV & Appendix)

This module formalizes Section IV (*"Practical Considerations"*) and the Appendix
(*"The remaining two cases of Theorem 7"*) of Ke Wang, *"Bidirectional Piggybacking Design for
Systematic Nodes with Sub-Packetization $l=2$"* (`arXiv:2502.07368v1`):

* Quadratic field extensions $F / E$ of degree $2$ (such as $\mathbb{F}_{2^8} / \mathbb{F}_{2^4}$),
  where every $\lambda \in F \setminus E$ satisfies $E(\lambda) = F$ and
  $\deg(\text{minpoly}_E(\lambda)) = 2$, together with the $r \in \{2, 3\}$ MDS construction for
  $n \le 16$ (`exists_isMDSArrayCode_of_r_le_three`).
* The four cofactor matrices $\mathbf{D}_1, \mathbf{D}_2, \mathbf{D}_3, \mathbf{D}_4$ from the
  proof of Theorem 7 and the Appendix (Cases 1–4), proving that each has determinant $0$ by
  row rank deficiency (`det_case1CofactorMatrix_eq_zero`, `det_case2CofactorMatrix_eq_zero`,
  `det_case3CofactorMatrix_eq_zero`, `det_case4CofactorMatrix_eq_zero`), along with the four
  corresponding degree-exclusion bounds on $f_{\mathbf{R}}(X)$ for $r = 4$.
* The candidate set $\mathbf{M}_n$ of 4-element row-block subsets (`degreeTwoRowSubsets k`)
  producing submatrices of the canonical form $\mathbf{R}_0$, proving that every $t \times t$
  block submatrix $\mathbf{R}$ with $\deg(f_{\mathbf{R}}) = 2$ has $t = 4$, row set in
  `degreeTwoRowSubsets k`, and determinant up to sign equal to the canonical representative, and
  establishing the exact count $|\mathbf{M}_{15}| = (\binom{5}{2} - 2)(\binom{6}{2} - 3) = 96$.
* The root bound $96 \times 2 = 192 < 240 = |\mathbb{F}_{2^8} \setminus \mathbb{F}_{2^4}|$ and
  **Theorem 7**: for $r = 4$ and $4 < n \le 15$ ($1 \le k \le 11$), there exists
  $\lambda \in \mathbb{F}_{2^8}$ with $\mathbb{F}_{2^4}(\lambda) = \mathbb{F}_{2^8}$ such that the
  $(n, k; 2)$ BPD code of Construction 1 is an $(n, k)$ MDS array code over $\mathbb{F}_{2^8}$,
  including the $(14, 10; 2)$ Reed–Solomon BPD specialization of the Abstract and Table I.
-/

@[expose] public section

open scoped Matrix Polynomial IntermediateField

namespace Papers.arxiv_2502_07368

/-! ### 1. Quadratic Extensions and Section IV for $r \in \{2, 3\}$ -/

section QuadraticExtension

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- In any degree-2 field extension $F / E$ (`Module.finrank E F = 2`), every element
$\lambda \in F \setminus E$ generates $F$ over $E$ (`Algebra.adjoin E {lam} = ⊤` and
`IntermediateField.adjoin E {lam} = ⊤`) and has minimal polynomial of degree $2$. -/
theorem adjoin_eq_top_and_natDegree_minpoly_eq_two [FiniteDimensional E F]
    (hfinrank : Module.finrank E F = 2)
    {lam : F} (hlam : lam ∉ Set.range (algebraMap E F)) :
    Algebra.adjoin E ({lam} : Set F) = ⊤ ∧
      IntermediateField.adjoin E ({lam} : Set F) = ⊤ ∧
      (minpoly E lam).natDegree = 2 := by
  have hp : Nat.Prime (Module.finrank E F) := hfinrank.symm ▸ Nat.prime_two
  have hSimpleSub : IsSimpleOrder (Subalgebra E F) :=
    Subalgebra.isSimpleOrder_of_finrank_prime E F hp
  have hSimpleInt : IsSimpleOrder (IntermediateField E F) :=
    IntermediateField.isSimpleOrder_of_finrank_prime E F hp
  have halg : Algebra.adjoin E ({lam} : Set F) = ⊤ := by
    rcases hSimpleSub.eq_bot_or_eq_top (Algebra.adjoin E ({lam} : Set F)) with hbot | htop
    · exfalso
      apply hlam
      have hmem : lam ∈ (⊥ : Subalgebra E F) :=
        hbot ▸ Algebra.self_mem_adjoin_singleton E lam
      simpa [Algebra.mem_bot] using hmem
    · exact htop
  have hint : IntermediateField.adjoin E ({lam} : Set F) = ⊤ := by
    rcases hSimpleInt.eq_bot_or_eq_top (IntermediateField.adjoin E ({lam} : Set F)) with
      hbot | htop
    · exfalso
      apply hlam
      have hmem : lam ∈ (⊥ : IntermediateField E F) :=
        hbot ▸ IntermediateField.mem_adjoin_simple_self E lam
      simpa [IntermediateField.mem_bot] using hmem
    · exact htop
  have hdeg : (minpoly E lam).natDegree = 2 := by
    have hint_lam : IsIntegral E lam := Algebra.IsIntegral.isIntegral lam
    rw [← IntermediateField.adjoin.finrank hint_lam, hint, IntermediateField.finrank_top',
      hfinrank]
  exact ⟨halg, hint, hdeg⟩

/-- When $E$ and $F$ are finite fields with $|E| = 16$, $|F| = 256$, and `[Algebra E F]`, the
extension degree $[F : E]$ is $2$. -/
theorem finrank_eq_two_of_card_16_256 [Fintype E] [Fintype F]
    (hE : Fintype.card E = 16) (hF : Fintype.card F = 256) :
    Module.finrank E F = 2 := by
  have hpow := Module.card_eq_pow_finrank (K := E) (V := F)
  rw [hE, hF] at hpow
  exact Nat.pow_right_injective (by decide : 1 < 16) (hpow.symm.trans (by decide : 256 = 16 ^ 2))

/-- **Section IV ($r \in \{2, 3\}$, lines 492–496)**: Whenever $1 \le r \le 3$,
$k + r - 1 \le |E|$ (e.g. $n = k + r \le 16$ when $|E| = 16$), and
$\lambda \in F \setminus E$, there exists an explicit totally nonsingular base matrix
$P \in E^{k \times r}$ such that the $(n, k; 2)$ BPD code of Construction 1 is an $(n, k)$ MDS
array code over $F$. -/
theorem exists_isMDSArrayCode_of_r_le_three [Finite E] {k r : ℕ}
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hcard : k + r - 1 ≤ Nat.card E)
    {lam : F} (hlam : lam ∉ Set.range (algebraMap E F)) :
    ∃ P : Matrix (Fin k) (Fin r) E,
      P.IsTotallyNonsingular ∧
        TauCeti.IsMDSArrayCode
          (bpdArrayCode (P.map (algebraMap E F)) (canonicalBPDSchedule k r) lam) k := by
  obtain ⟨P, hP⟩ := Matrix.exists_isTotallyNonsingular_of_le_natCard hr1 hcard
  exact ⟨P, hP,
    isMDSArrayCode_bpdArrayCode_of_le_three_of_notMem_range
      hP (canonicalBPDSchedule k r) hr3 hlam⟩

end QuadraticExtension

/-! ### 2. Cofactor Matrices $\mathbf{D}_1$–$\mathbf{D}_4$ and Degree Exclusions -/

section CofactorMatrices

variable {R : Type*} [CommRing R]

/-- General cofactor rank-deficiency lemma: if a square matrix $M$ has a set of rows `rows` whose
entries outside `cols` all vanish, and `cols.card < rows.card`, then $\det(M) = 0$. -/
theorem det_eq_zero_of_rows_supported_on_cols {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (rows cols : Finset n)
    (hcard : cols.card < rows.card)
    (hzero : ∀ i ∈ rows, ∀ j ∉ cols, M i j = 0) :
    M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ i ∈ rows, σ.symm i ∉ cols := by
    by_contra hno
    push Not at hno
    have hsub : rows.map σ.symm.toEmbedding ⊆ cols := by
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      exact hno i hi
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map] at hle
    omega
  rcases hex with ⟨i, hi, hj⟩
  have hprod : (∏ x : n, M (σ x) x) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
    simpa using hzero i hi (σ.symm i) hj
  rw [hprod, smul_zero]

/-- **Case 1 cofactor matrix $\mathbf{D}_1$ (Theorem 7, line 534)**:
$$\mathbf{D}_1 = \begin{pmatrix} a_0 & 0 & 1 & 0 \\ 0 & b_1 & 0 & d_1 \\
a_2 & 0 & 0 & 0 \\ a_3 & 0 & 0 & 0 \end{pmatrix}.$$ -/
def case1CofactorMatrix (a₀ a₂ a₃ b₁ d₁ : R) : Matrix (Fin 4) (Fin 4) R :=
  ![![a₀, 0, 1, 0],
    ![0, b₁, 0, d₁],
    ![a₂, 0, 0, 0],
    ![a₃, 0, 0, 0]]

/-- In $\mathbf{D}_1$, the last two rows are linearly dependent
($a_3 \cdot \text{row}_2 = a_2 \cdot \text{row}_3$) and $\det(\mathbf{D}_1) = 0$. -/
theorem det_case1CofactorMatrix_eq_zero (a₀ a₂ a₃ b₁ d₁ : R) :
    (case1CofactorMatrix a₀ a₂ a₃ b₁ d₁).det = 0 :=
  (det_claim1CofactorMatrix_eq_zero a₀ 1 0 b₁ 0 d₁ a₂ a₃).2

theorem case1CofactorMatrix_rows_dependent (a₀ a₂ a₃ b₁ d₁ : R) :
    a₃ • (case1CofactorMatrix a₀ a₂ a₃ b₁ d₁) 2 =
      a₂ • (case1CofactorMatrix a₀ a₂ a₃ b₁ d₁) 3 :=
  (det_claim1CofactorMatrix_eq_zero a₀ 1 0 b₁ 0 d₁ a₂ a₃).1

/-- **Case 2 general cofactor determinant vanishing (Theorem 7, lines 556–570)**: any $6 \times 6$
matrix $D_2$ whose four rows $\{0, 2, 4, 5\}$ are supported only on the three columns $\{0, 2, 4\}$
(vanishing on columns $\{1, 3, 5\}$) has $\det(D_2) = 0$. -/
theorem det_case2_pattern_eq_zero (D₂ : Matrix (Fin 6) (Fin 6) R)
    (hzero : ∀ i ∈ ({0, 2, 4, 5} : Finset (Fin 6)),
      ∀ j ∈ ({1, 3, 5} : Finset (Fin 6)), D₂ i j = 0) :
    D₂.det = 0 := by
  refine det_eq_zero_of_rows_supported_on_cols D₂ {0, 2, 4, 5} {0, 2, 4} (by decide) ?_
  intro i hi j hj
  have hj' : j ∈ ({1, 3, 5} : Finset (Fin 6)) := by
    fin_cases j <;> simp_all
  exact hzero i hi j hj'

/-- **Case 2 cofactor matrix $\mathbf{D}_2$ (Theorem 7, line 556)**. -/
def case2CofactorMatrix
    (a00 a04 b11 b12 b13 b15 a20 a24 b31 b32 b33 b35 a40 a44 a50 a54 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  ![![a00, 0, 1, 0, a04, 0],
    ![0, b11, b12, b13, 0, b15],
    ![a20, 0, 1, 0, a24, 0],
    ![0, b31, b32, b33, 0, b35],
    ![a40, 0, 0, 0, a44, 0],
    ![a50, 0, 0, 0, a54, 0]]

/-- In Case 2, $\det(\mathbf{D}_2) = 0$. -/
theorem det_case2CofactorMatrix_eq_zero
    (a00 a04 b11 b12 b13 b15 a20 a24 b31 b32 b33 b35 a40 a44 a50 a54 : R) :
    (case2CofactorMatrix a00 a04 b11 b12 b13 b15 a20 a24 b31 b32 b33 b35 a40 a44 a50 a54).det =
      0 := by
  refine det_case2_pattern_eq_zero _ fun i hi j hj ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all [case2CofactorMatrix]

/-- **Case 3 general cofactor determinant vanishing (Appendix, lines 721–736)**: any $6 \times 6$
matrix $D_3$ whose three rows $\{2, 3, 4\}$ are supported only on the two columns $\{0, 4\}$
(vanishing on columns $\{1, 2, 3, 5\}$) has $\det(D_3) = 0$. -/
theorem det_case3_pattern_eq_zero (D₃ : Matrix (Fin 6) (Fin 6) R)
    (hzero : ∀ i ∈ ({2, 3, 4} : Finset (Fin 6)),
      ∀ j ∈ ({1, 2, 3, 5} : Finset (Fin 6)), D₃ i j = 0) :
    D₃.det = 0 := by
  refine det_eq_zero_of_rows_supported_on_cols D₃ {2, 3, 4} {0, 4} (by decide) ?_
  intro i hi j hj
  have hj' : j ∈ ({1, 2, 3, 5} : Finset (Fin 6)) := by
    fin_cases j <;> simp_all
  exact hzero i hi j hj'

/-- **Case 3 cofactor matrix $\mathbf{D}_3$ (Appendix, line 721)**. -/
def case3CofactorMatrix
    (a00 a04 b11 b12 b13 b15 a20 a24 a30 a34 a40 a44 b51 b52 b53 lam b55 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  ![![a00, 0, 1, 0, a04, 0],
    ![0, b11, b12, b13, 0, b15],
    ![a20, 0, 0, 0, a24, 0],
    ![a30, 0, 0, 0, a34, 0],
    ![a40, 0, 0, 0, a44, 0],
    ![0, b51, b52, b53, lam, b55]]

/-- In Case 3, $\det(\mathbf{D}_3) = 0$. -/
theorem det_case3CofactorMatrix_eq_zero
    (a00 a04 b11 b12 b13 b15 a20 a24 a30 a34 a40 a44 b51 b52 b53 lam b55 : R) :
    (case3CofactorMatrix
      a00 a04 b11 b12 b13 b15 a20 a24 a30 a34 a40 a44 b51 b52 b53 lam b55).det = 0 := by
  refine det_case3_pattern_eq_zero _ fun i hi j hj ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all [case3CofactorMatrix]

/-- **Case 4 cofactor matrix $\mathbf{D}_4$ (Appendix, line 752)**. -/
def case4CofactorMatrix
    (a00 a04 b11 b12 b13 b15 a20 a24 a30 a34 a40 a44 b51 b52 b53 b55 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  ![![a00, 0, 1, 0, a04, 0],
    ![0, b11, b12, b13, 0, b15],
    ![a20, 0, 0, 0, a24, 0],
    ![a30, 0, 0, 0, a34, 0],
    ![a40, 0, 0, 0, a44, 0],
    ![0, b51, b52, b53, 0, b55]]

/-- In Case 4, $\det(\mathbf{D}_4) = 0$. -/
theorem det_case4CofactorMatrix_eq_zero
    (a00 a04 b11 b12 b13 b15 a20 a24 a30 a34 a40 a44 b51 b52 b53 b55 : R) :
    (case4CofactorMatrix
      a00 a04 b11 b12 b13 b15 a20 a24 a30 a34 a40 a44 b51 b52 b53 b55).det = 0 :=
  det_case3CofactorMatrix_eq_zero
    a00 a04 b11 b12 b13 b15 a20 a24 a30 a34 a40 a44 b51 b52 b53 0 b55

variable {k r t : ℕ}

/-- **Case 1 degree exclusion**: if a $t \times t$ block submatrix $\mathbf{R}$ has $t \le 3$, then
$\deg(f_{\mathbf{R}}) \le 1$. -/
theorem case1_natDegree_bpdDetPoly_le_one
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) (ht : t ≤ 3) :
    (bpdDetPoly P S f g).natDegree ≤ 1 := by
  have hle := natDegree_bpdDetPoly_le_t_div_two P S f g
  omega

/-- **Case 2 degree exclusion**: if all active upper piggybacks of $\mathbf{R}$ lie in at most one
column (`(upperColSupport S f g).card ≤ 1`), then $\deg(f_{\mathbf{R}}) \le 1$. -/
theorem case2_natDegree_bpdDetPoly_le_one
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (hcol : (upperColSupport S f g).card ≤ 1) :
    (bpdDetPoly P S f g).natDegree ≤ 1 :=
  (natDegree_bpdDetPoly_le_upperColSupport P S f g).trans hcol

/-- **Case 3 degree exclusion**: if at most one row of $\mathbf{R}$ contains an upper piggyback
(`(upperRowSupport S f g).card ≤ 1`), then $\deg(f_{\mathbf{R}}) \le 1$. -/
theorem case3_natDegree_bpdDetPoly_le_one
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (hrow : (upperRowSupport S f g).card ≤ 1) :
    (bpdDetPoly P S f g).natDegree ≤ 1 :=
  (natDegree_bpdDetPoly_le_upperRowSupport P S f g).trans hrow

/-- **Case 4 degree exclusion**: if all active lower piggybacks of $\mathbf{R}$ lie in at most one
column (`(lowerColSupport S f g).card ≤ 1`), then $\deg(f_{\mathbf{R}}) \le 1$. -/
theorem case4_natDegree_bpdDetPoly_le_one
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (hcol : (lowerColSupport S f g).card ≤ 1) :
    (bpdDetPoly P S f g).natDegree ≤ 1 :=
  (natDegree_bpdDetPoly_le_lowerColSupport P S f g).trans hcol

end CofactorMatrices

/-! ### 3. Characterization and Exact Counting of the Degree-2 Candidate Set $\mathbf{M}_n$ -/

section CandidateSetMn

/-- Boolean predicate characterizing a 4-element row-block subset $I \subseteq \text{Fin } k$ of
the form $\mathbf{R}_0$ (Theorem 7, lines 509–590): $I$ consists of 2 row blocks from the first
part $\{0, \dots, \alpha_1 - 1\}$ whose upper piggybacks land in 2 distinct parity columns, and 2
row blocks from the second part $\{\alpha_1, \dots, k - 1\}$ whose lower piggybacks land in 2
distinct parity columns. -/
def isDegreeTwoRowSubset (k : ℕ) (I : Finset (Fin k)) : Bool :=
  I.card == 4 &&
  (I.filter fun i ↦ i.1 < alpha1 k).card == 2 &&
  (I.filter fun i ↦ alpha1 k ≤ i.1).card == 2 &&
  decide (∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
    j₁ ≠ j₂ ∧
    (canonicalBPDSchedule k 4).upperPiggyback i₁ j₁ = true ∧
    (canonicalBPDSchedule k 4).upperPiggyback i₂ j₂ = true) &&
  decide (∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
    j₁ ≠ j₂ ∧
    (canonicalBPDSchedule k 4).lowerPiggyback i₁ j₁ = true ∧
    (canonicalBPDSchedule k 4).lowerPiggyback i₂ j₂ = true)

/-- The finite set $\mathbf{M}_n$ (`degreeTwoRowSubsets k`) of 4-element row-block subsets of
$\text{Fin } k$ that can yield a degree-2 determinant polynomial $f_{\mathbf{R}_0}(X)$ when
$r = 4$. -/
def degreeTwoRowSubsets (k : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ : Finset (Fin k)).powerset.filter fun I ↦ isDegreeTwoRowSubset k I = true

@[simp]
theorem mem_degreeTwoRowSubsets_iff {k : ℕ} {I : Finset (Fin k)} :
    I ∈ degreeTwoRowSubsets k ↔ isDegreeTwoRowSubset k I = true := by
  simp [degreeTwoRowSubsets]

theorem card_eq_four_of_mem_degreeTwoRowSubsets {k : ℕ} {I : Finset (Fin k)}
    (hI : I ∈ degreeTwoRowSubsets k) : I.card = 4 := by
  rw [mem_degreeTwoRowSubsets_iff] at hI
  simp only [isDegreeTwoRowSubset, Bool.and_eq_true, beq_iff_eq] at hI
  exact hI.1.1.1.1

/-- First-part 2-element row-block subsets $I_1 \subseteq \{0, \dots, \alpha_1 - 1\}$ whose upper
piggybacks land in 2 distinct parity columns (Theorem 7, lines 574–581). -/
def upperDegreeTwoPairs (k : ℕ) : Finset (Finset (Fin k)) :=
  (((Finset.univ : Finset (Fin k)).filter fun i ↦ i.1 < alpha1 k).powersetCard 2).filter
    fun I₁ ↦
      decide (∃ i₁ ∈ I₁, ∃ i₂ ∈ I₁, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
        j₁ ≠ j₂ ∧
        (canonicalBPDSchedule k 4).upperPiggyback i₁ j₁ = true ∧
        (canonicalBPDSchedule k 4).upperPiggyback i₂ j₂ = true)

/-- Second-part 2-element row-block subsets $I_2 \subseteq \{\alpha_1, \dots, k - 1\}$ whose lower
piggybacks land in 2 distinct parity columns (Theorem 7, lines 582–590). -/
def lowerDegreeTwoPairs (k : ℕ) : Finset (Finset (Fin k)) :=
  (((Finset.univ : Finset (Fin k)).filter fun i ↦ alpha1 k ≤ i.1).powersetCard 2).filter
    fun I₂ ↦
      decide (∃ i₁ ∈ I₂, ∃ i₂ ∈ I₂, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
        j₁ ≠ j₂ ∧
        (canonicalBPDSchedule k 4).lowerPiggyback i₁ j₁ = true ∧
        (canonicalBPDSchedule k 4).lowerPiggyback i₂ j₂ = true)

/-- Canonical increasing row embedding $\text{Fin } 4 \hookrightarrow \text{Fin } k$ for a
candidate row subset $I \in \text{degreeTwoRowSubsets } k$. -/
def canonicalRowEmb {k : ℕ} (I : Finset (Fin k)) (hI : I ∈ degreeTwoRowSubsets k) :
    Fin 4 ↪ Fin k :=
  (I.orderEmbOfFin (card_eq_four_of_mem_degreeTwoRowSubsets hI)).toEmbedding

/-- Canonical column embedding $\text{Fin } 4 \hookrightarrow \text{Fin } 4$ (`refl`). -/
def canonicalColEmb : Fin 4 ↪ Fin 4 :=
  Function.Embedding.refl (Fin 4)

@[simp]
theorem map_univ_canonicalRowEmb {k : ℕ} (I : Finset (Fin k)) (hI : I ∈ degreeTwoRowSubsets k) :
    Finset.univ.map (canonicalRowEmb I hI) = I :=
  Finset.map_orderEmbOfFin_univ I (card_eq_four_of_mem_degreeTwoRowSubsets hI)

/-- For $r = 4$, any $t \times t$ block submatrix $\mathbf{R}$ with $\deg(f_{\mathbf{R}}) = 2$ has
size $t = 4$. -/
theorem eq_four_of_natDegree_bpdDetPoly_eq_two {E : Type*} [CommRing E] {k t : ℕ}
    (P : Matrix (Fin k) (Fin 4) E) (S : BPDSchedule k 4)
    (f : Fin t → Fin k) (g : Fin t ↪ Fin 4)
    (hdeg : (bpdDetPoly P S f g).natDegree = 2) : t = 4 := by
  have ht_le : t ≤ 4 := by
    have hcard := Fintype.card_le_of_injective g g.injective
    simpa using hcard
  have ht_ge := natDegree_bpdDetPoly_le_t_div_two P S f g
  omega

/-- If $f : \text{Fin } t \hookrightarrow \text{Fin } k$ and
$g : \text{Fin } t \hookrightarrow \text{Fin } 4$ satisfy
$\deg(f_{\mathbf{R}}(X)) = 2$ under `canonicalBPDSchedule k 4`, then the selected row-block subset
`Finset.univ.map f` belongs to `degreeTwoRowSubsets k`. -/
theorem mem_degreeTwoRowSubsets_of_natDegree_eq_two {E : Type*} [CommRing E] {k t : ℕ}
    (P : Matrix (Fin k) (Fin 4) E)
    (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin 4)
    (hdeg : (bpdDetPoly P (canonicalBPDSchedule k 4) f g).natDegree = 2) :
    Finset.univ.map f ∈ degreeTwoRowSubsets k := by
  set S := canonicalBPDSchedule k 4
  set I := Finset.univ.map f
  have ht : t = 4 := eq_four_of_natDegree_bpdDetPoly_eq_two P S f g hdeg
  have hI_card : I.card = 4 := by
    simp [I, ht]
  have hUR : 2 ≤ (upperRowSupport S f g).card := by
    rw [← hdeg]
    exact natDegree_bpdDetPoly_le_upperRowSupport P S f g
  have hLR : 2 ≤ (lowerRowSupport S f g).card := by
    rw [← hdeg]
    exact natDegree_bpdDetPoly_le_lowerRowSupport P S f g
  have hUC : 2 ≤ (upperColSupport S f g).card := by
    rw [← hdeg]
    exact natDegree_bpdDetPoly_le_upperColSupport P S f g
  have hLC : 2 ≤ (lowerColSupport S f g).card := by
    rw [← hdeg]
    exact natDegree_bpdDetPoly_le_lowerColSupport P S f g
  have hU_sub : (upperRowSupport S f g).map f ⊆ I.filter fun i ↦ i.1 < alpha1 k := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
    rcases (mem_upperRowSupport_iff S f g a).mp ha with ⟨b, hb⟩
    simp only [I, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨⟨a, rfl⟩, S.upper_only_first_half (f a) (g b) hb⟩
  have hL_sub : (lowerRowSupport S f g).map f ⊆ I.filter fun i ↦ alpha1 k ≤ i.1 := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
    rcases (mem_lowerRowSupport_iff S f g a).mp ha with ⟨b, hb⟩
    simp only [I, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨⟨a, rfl⟩, S.lower_only_second_half (f a) (g b) hb⟩
  have hU_ge : 2 ≤ (I.filter fun i ↦ i.1 < alpha1 k).card := by
    have h1 := Finset.card_le_card hU_sub
    rw [Finset.card_map] at h1
    omega
  have hL_ge : 2 ≤ (I.filter fun i ↦ alpha1 k ≤ i.1).card := by
    have h1 := Finset.card_le_card hL_sub
    rw [Finset.card_map] at h1
    omega
  have hpart :
      (I.filter fun i : Fin k ↦ i.1 < alpha1 k).card +
        (I.filter fun i : Fin k ↦ alpha1 k ≤ i.1).card = 4 := by
    have hnot :
        (I.filter fun i : Fin k ↦ alpha1 k ≤ i.1) =
          (I.filter fun i : Fin k ↦ ¬ i.1 < alpha1 k) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      omega
    rw [hnot, Finset.card_filter_add_card_filter_not, hI_card]
  have hU_eq : (I.filter fun i ↦ i.1 < alpha1 k).card = 2 := by omega
  have hL_eq : (I.filter fun i ↦ alpha1 k ≤ i.1).card = 2 := by omega
  have hexU :
      ∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
        j₁ ≠ j₂ ∧ S.upperPiggyback i₁ j₁ = true ∧ S.upperPiggyback i₂ j₂ = true := by
    have hlt : 1 < (upperColSupport S f g).card := by omega
    obtain ⟨b₁, b₂, hb₁, hb₂, hne⟩ := Finset.one_lt_card_iff.mp hlt
    rcases (mem_upperColSupport_iff S f g b₁).mp hb₁ with ⟨a₁, ha₁⟩
    rcases (mem_upperColSupport_iff S f g b₂).mp hb₂ with ⟨a₂, ha₂⟩
    refine ⟨f a₁, Finset.mem_map_of_mem f (Finset.mem_univ a₁),
      f a₂, Finset.mem_map_of_mem f (Finset.mem_univ a₂),
      g b₁, g b₂, fun h ↦ hne (g.injective h), ha₁, ha₂⟩
  have hexL :
      ∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
        j₁ ≠ j₂ ∧ S.lowerPiggyback i₁ j₁ = true ∧ S.lowerPiggyback i₂ j₂ = true := by
    have hlt : 1 < (lowerColSupport S f g).card := by omega
    obtain ⟨b₁, b₂, hb₁, hb₂, hne⟩ := Finset.one_lt_card_iff.mp hlt
    rcases (mem_lowerColSupport_iff S f g b₁).mp hb₁ with ⟨a₁, ha₁⟩
    rcases (mem_lowerColSupport_iff S f g b₂).mp hb₂ with ⟨a₂, ha₂⟩
    refine ⟨f a₁, Finset.mem_map_of_mem f (Finset.mem_univ a₁),
      f a₂, Finset.mem_map_of_mem f (Finset.mem_univ a₂),
      g b₁, g b₂, fun h ↦ hne (g.injective h), ha₁, ha₂⟩
  rw [mem_degreeTwoRowSubsets_iff]
  simp only [isDegreeTwoRowSubset, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hI_card, hU_eq⟩, hL_eq⟩, hexU⟩, hexL⟩

/-- Permuting the row and column block indices of `bpdBlockSubmatrix` by `σ₁, σ₂ : Perm (Fin t)`
multiplies its determinant by a unit sign `±1`. -/
theorem bpdBlockSubmatrix_det_comp_perm {R : Type*} [CommRing R] {k r t : ℕ}
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (σ₁ σ₂ : Equiv.Perm (Fin t)) :
    (bpdBlockSubmatrix P S lam (f ∘ σ₁) (g ∘ σ₂)).det =
      (Equiv.Perm.sign (Equiv.prodCongr σ₂ (Equiv.refl (Fin 2))) *
        Equiv.Perm.sign (Equiv.prodCongr σ₁ (Equiv.refl (Fin 2)))) *
        (bpdBlockSubmatrix P S lam f g).det := by
  let τ₁ : Equiv.Perm (Fin t × Fin 2) := Equiv.prodCongr σ₁ (Equiv.refl (Fin 2))
  let τ₂ : Equiv.Perm (Fin t × Fin 2) := Equiv.prodCongr σ₂ (Equiv.refl (Fin 2))
  have hsub :
      bpdBlockSubmatrix P S lam (f ∘ σ₁) (g ∘ σ₂) =
        ((bpdBlockSubmatrix P S lam f g).submatrix τ₁ id).submatrix id τ₂ := by
    ext ⟨a, s₁⟩ ⟨b, s₂⟩
    rfl
  rw [hsub, Matrix.det_permute', Matrix.det_permute, mul_assoc]

private lemma exists_perm_comp_eq_of_map_univ_eq {α : Type*} {t : ℕ}
    (f₀ f : Fin t ↪ α) (hmap : Finset.univ.map f = Finset.univ.map f₀) :
    ∃ σ : Equiv.Perm (Fin t), ⇑f = ⇑f₀ ∘ ⇑σ := by
  have hmem : ∀ a : Fin t, ∃ b : Fin t, f₀ b = f a := by
    intro a
    have ha : f a ∈ Finset.univ.map f₀ := by
      rw [← hmap]
      exact Finset.mem_map_of_mem f (Finset.mem_univ a)
    rcases Finset.mem_map.mp ha with ⟨b, -, hb⟩
    exact ⟨b, hb⟩
  choose fn hfn using hmem
  have hinj : Function.Injective fn := by
    intro a₁ a₂ h
    apply f.injective
    rw [← hfn a₁, ← hfn a₂, h]
  let σ : Equiv.Perm (Fin t) :=
    Equiv.ofBijective fn ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨σ, ?_⟩
  ext a
  exact (hfn a).symm

/-- For any $I \in \text{degreeTwoRowSubsets } k$ and any embeddings
$f : \text{Fin } 4 \hookrightarrow \text{Fin } k$ and
$g : \text{Fin } 4 \hookrightarrow \text{Fin } 4$ with `Finset.univ.map f = I`,
`bpdBlockSubmatrix P S lam f g` is a row-and-column block permutation of the canonical
representative `bpdBlockSubmatrix P S lam (canonicalRowEmb I hI) canonicalColEmb`, so their
determinants vanish simultaneously. -/
theorem bpdBlockSubmatrix_det_ne_zero_iff_canonical {R : Type*} [CommRing R] {k : ℕ}
    (P : Matrix (Fin k) (Fin 4) R) (S : BPDSchedule k 4) (lam : R)
    (f : Fin 4 ↪ Fin k) (g : Fin 4 ↪ Fin 4)
    {I : Finset (Fin k)} (hI : I ∈ degreeTwoRowSubsets k)
    (hfI : Finset.univ.map f = I) :
    (bpdBlockSubmatrix P S lam f g).det ≠ 0 ↔
      (bpdBlockSubmatrix P S lam (canonicalRowEmb I hI) canonicalColEmb).det ≠ 0 := by
  have hmap_f : Finset.univ.map f = Finset.univ.map (canonicalRowEmb I hI) := by
    rw [hfI, map_univ_canonicalRowEmb]
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_comp_eq_of_map_univ_eq (canonicalRowEmb I hI) f hmap_f
  have hmap_g : Finset.univ.map g = Finset.univ.map canonicalColEmb := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_comp_eq_of_map_univ_eq canonicalColEmb g hmap_g
  have hdet :
      (bpdBlockSubmatrix P S lam f g).det =
        (Equiv.Perm.sign (Equiv.prodCongr σ₂ (Equiv.refl (Fin 2))) *
          Equiv.Perm.sign (Equiv.prodCongr σ₁ (Equiv.refl (Fin 2)))) *
          (bpdBlockSubmatrix P S lam (canonicalRowEmb I hI) canonicalColEmb).det := by
    rw [hσ₁, hσ₂]
    exact bpdBlockSubmatrix_det_comp_perm P S lam (canonicalRowEmb I hI) canonicalColEmb σ₁ σ₂
  rw [hdet]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodCongr σ₂ (Equiv.refl (Fin 2)))) with
    h₂ | h₂ <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodCongr σ₁ (Equiv.refl (Fin 2)))) with
    h₁ | h₁ <;>
  simp [h₁, h₂]

private lemma filter_lt_union_filter_ge {k : ℕ} (I : Finset (Fin k)) :
    (I.filter fun i ↦ i.1 < alpha1 k) ∪ (I.filter fun i ↦ alpha1 k ≤ i.1) = I := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  · intro hi
    by_cases hlt : i.1 < alpha1 k
    · exact Or.inl ⟨hi, hlt⟩
    · exact Or.inr ⟨hi, by omega⟩

private lemma mem_degreeTwoRowSubsets_iff_filters {k : ℕ} (I : Finset (Fin k)) :
    I ∈ degreeTwoRowSubsets k ↔
      (I.filter fun i ↦ i.1 < alpha1 k) ∈ upperDegreeTwoPairs k ∧
        (I.filter fun i ↦ alpha1 k ≤ i.1) ∈ lowerDegreeTwoPairs k := by
  rw [mem_degreeTwoRowSubsets_iff, upperDegreeTwoPairs, lowerDegreeTwoPairs,
    Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
  simp only [isDegreeTwoRowSubset, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  have hpart :
      (I.filter fun i : Fin k ↦ i.1 < alpha1 k).card +
        (I.filter fun i : Fin k ↦ alpha1 k ≤ i.1).card = I.card := by
    have hnot :
        (I.filter fun i : Fin k ↦ alpha1 k ≤ i.1) =
          (I.filter fun i : Fin k ↦ ¬ i.1 < alpha1 k) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      omega
    rw [hnot, Finset.card_filter_add_card_filter_not]
  have hsub1 :
      (I.filter fun i : Fin k ↦ i.1 < alpha1 k) ⊆
        Finset.univ.filter fun i : Fin k ↦ i.1 < alpha1 k :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hsub2 :
      (I.filter fun i : Fin k ↦ alpha1 k ≤ i.1) ⊆
        Finset.univ.filter fun i : Fin k ↦ alpha1 k ≤ i.1 :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hU_iff :
      (∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
        j₁ ≠ j₂ ∧
        (canonicalBPDSchedule k 4).upperPiggyback i₁ j₁ = true ∧
        (canonicalBPDSchedule k 4).upperPiggyback i₂ j₂ = true) ↔
      (∃ i₁ ∈ I.filter (fun i ↦ i.1 < alpha1 k),
        ∃ i₂ ∈ I.filter (fun i ↦ i.1 < alpha1 k),
        ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
          j₁ ≠ j₂ ∧
          (canonicalBPDSchedule k 4).upperPiggyback i₁ j₁ = true ∧
          (canonicalBPDSchedule k 4).upperPiggyback i₂ j₂ = true) := by
    constructor
    · rintro ⟨i₁, hi₁, i₂, hi₂, j₁, j₂, hne, hu₁, hu₂⟩
      refine ⟨i₁, Finset.mem_filter.mpr
        ⟨hi₁, (canonicalBPDSchedule k 4).upper_only_first_half i₁ j₁ hu₁⟩,
        i₂, Finset.mem_filter.mpr
        ⟨hi₂, (canonicalBPDSchedule k 4).upper_only_first_half i₂ j₂ hu₂⟩,
        j₁, j₂, hne, hu₁, hu₂⟩
    · rintro ⟨i₁, hi₁, i₂, hi₂, j₁, j₂, hne, hu₁, hu₂⟩
      exact ⟨i₁, (Finset.mem_filter.mp hi₁).1, i₂, (Finset.mem_filter.mp hi₂).1,
        j₁, j₂, hne, hu₁, hu₂⟩
  have hL_iff :
      (∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
        j₁ ≠ j₂ ∧
        (canonicalBPDSchedule k 4).lowerPiggyback i₁ j₁ = true ∧
        (canonicalBPDSchedule k 4).lowerPiggyback i₂ j₂ = true) ↔
      (∃ i₁ ∈ I.filter (fun i ↦ alpha1 k ≤ i.1),
        ∃ i₂ ∈ I.filter (fun i ↦ alpha1 k ≤ i.1),
        ∃ j₁ : Fin 4, ∃ j₂ : Fin 4,
          j₁ ≠ j₂ ∧
          (canonicalBPDSchedule k 4).lowerPiggyback i₁ j₁ = true ∧
          (canonicalBPDSchedule k 4).lowerPiggyback i₂ j₂ = true) := by
    constructor
    · rintro ⟨i₁, hi₁, i₂, hi₂, j₁, j₂, hne, hl₁, hl₂⟩
      refine ⟨i₁, Finset.mem_filter.mpr
        ⟨hi₁, (canonicalBPDSchedule k 4).lower_only_second_half i₁ j₁ hl₁⟩,
        i₂, Finset.mem_filter.mpr
        ⟨hi₂, (canonicalBPDSchedule k 4).lower_only_second_half i₂ j₂ hl₂⟩,
        j₁, j₂, hne, hl₁, hl₂⟩
    · rintro ⟨i₁, hi₁, i₂, hi₂, j₁, j₂, hne, hl₁, hl₂⟩
      exact ⟨i₁, (Finset.mem_filter.mp hi₁).1, i₂, (Finset.mem_filter.mp hi₂).1,
        j₁, j₂, hne, hl₁, hl₂⟩
  rw [hU_iff, hL_iff]
  constructor
  · rintro ⟨⟨⟨⟨_, hc1⟩, hc2⟩, hexU⟩, hexL⟩
    exact ⟨⟨⟨hsub1, hc1⟩, hexU⟩, ⟨⟨hsub2, hc2⟩, hexL⟩⟩
  · rintro ⟨⟨⟨_, hc1⟩, hexU⟩, ⟨⟨_, hc2⟩, hexL⟩⟩
    exact ⟨⟨⟨⟨by omega, hc1⟩, hc2⟩, hexU⟩, hexL⟩

/-- Product decomposition of $|\mathbf{M}_n|$ into first-part and second-part 2-row choices
(Theorem 7, lines 574–590). -/
theorem card_degreeTwoRowSubsets_eq_mul (k : ℕ) :
    (degreeTwoRowSubsets k).card =
      (upperDegreeTwoPairs k).card * (lowerDegreeTwoPairs k).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun I _ ↦ (I.filter fun i ↦ i.1 < alpha1 k, I.filter fun i ↦ alpha1 k ≤ i.1))
    ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_product]
    exact (mem_degreeTwoRowSubsets_iff_filters I).mp hI
  · intro I₁ _ I₂ _ h
    rcases Prod.mk.injEq _ _ _ _ ▸ h with ⟨h1, h2⟩
    rw [← filter_lt_union_filter_ge I₁, ← filter_lt_union_filter_ge I₂, h1, h2]
  · rintro ⟨I₁, I₂⟩ hmem
    rw [Finset.mem_product] at hmem
    rcases hmem with ⟨hI₁, hI₂⟩
    have hsub1 : ∀ i ∈ I₁, i.1 < alpha1 k := by
      intro i hi
      have h := ((Finset.mem_filter.mp hI₁).1)
      have h' := (Finset.mem_powersetCard.mp h).1 hi
      exact (Finset.mem_filter.mp h').2
    have hsub2 : ∀ i ∈ I₂, alpha1 k ≤ i.1 := by
      intro i hi
      have h := ((Finset.mem_filter.mp hI₂).1)
      have h' := (Finset.mem_powersetCard.mp h).1 hi
      exact (Finset.mem_filter.mp h').2
    have hfilt1 : ((I₁ ∪ I₂).filter fun i ↦ i.1 < alpha1 k) = I₁ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, hlt⟩
        · exact hi
        · have hge := hsub2 i hi
          omega
      · intro hi
        exact ⟨Or.inl hi, hsub1 i hi⟩
    have hfilt2 : ((I₁ ∪ I₂).filter fun i ↦ alpha1 k ≤ i.1) = I₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, hge⟩
        · have hlt := hsub1 i hi
          omega
        · exact hi
      · intro hi
        exact ⟨Or.inr hi, hsub2 i hi⟩
    refine ⟨I₁ ∪ I₂, ?_, ?_⟩
    · rw [mem_degreeTwoRowSubsets_iff_filters, hfilt1, hfilt2]
      exact ⟨hI₁, hI₂⟩
    · simp [hfilt1, hfilt2]

/-- Exact count $|\mathbf{M}_{15}| = 96$ for $n = 15, k = 11, r = 4$ (Theorem 7, line 590). -/
theorem card_degreeTwoRowSubsets_eleven :
    (degreeTwoRowSubsets 11).card = 96 := by
  rw [card_degreeTwoRowSubsets_eq_mul]
  decide

/-- Exact combinatorial product formula
$|\mathbf{M}_{15}| = \left(\binom{5}{2} - 2\right)\left(\binom{6}{2} - 3\right) = 8 \times 12 = 96$
from line 590 of Theorem 7. -/
theorem card_degreeTwoRowSubsets_eleven_formula :
    (degreeTwoRowSubsets 11).card = (Nat.choose 5 2 - 2) * (Nat.choose 6 2 - 3) := by
  rw [card_degreeTwoRowSubsets_eq_mul]
  decide

/-- Exact count $|\mathbf{M}_{14}| = 64$ for the $(14, 10; 2)$ Reed–Solomon BPD code ($k = 10,
r = 4$) highlighted in the Abstract and Table I. -/
theorem card_degreeTwoRowSubsets_ten :
    (degreeTwoRowSubsets 10).card = 64 := by
  rw [card_degreeTwoRowSubsets_eq_mul]
  decide

/-- For every $k \le 11$ ($4 < n \le 15$ with $r = 4$), $|\mathbf{M}_n| \le 96$, with maximum $96$
attained at $n = 15, k = 11$ (Theorem 7, lines 574–590). -/
theorem card_degreeTwoRowSubsets_le_96 {k : ℕ} (hk : k ≤ 11) :
    (degreeTwoRowSubsets k).card ≤ 96 := by
  rw [card_degreeTwoRowSubsets_eq_mul]
  interval_cases k <;> decide

end CandidateSetMn

/-! ### 4. Root Bound ($96 \times 2 = 192 < 240$) and Theorem 7 -/

section Theorem7

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- The finite set of "bad" parameters $\lambda \in F$ that are roots of the determinant polynomial
$f_{\mathbf{R}_0}(X)$ for some canonical degree-2 candidate block submatrix
$\mathbf{R}_0 \in \mathbf{M}_n$ (`degreeTwoRowSubsets k`). -/
noncomputable def badLambdaSet [DecidableEq F] {k : ℕ} (P : Matrix (Fin k) (Fin 4) E) :
    Finset F :=
  (degreeTwoRowSubsets k).attach.biUnion fun ⟨I, hI⟩ ↦
    ((bpdDetPoly P (canonicalBPDSchedule k 4) (canonicalRowEmb I hI) canonicalColEmb).map
      (algebraMap E F)).roots.toFinset

/-- Each candidate $\mathbf{R}_0 \in \mathbf{M}_n$ has $\deg(f_{\mathbf{R}_0}) \le 2$, so it
contributes at most $2$ roots in $F$; hence `badLambdaSet P` has cardinality at most
$2 |\mathbf{M}_n|$. -/
theorem card_badLambdaSet_le_two_mul [DecidableEq F] {k : ℕ} (P : Matrix (Fin k) (Fin 4) E) :
    (badLambdaSet (F := F) P).card ≤ (degreeTwoRowSubsets k).card * 2 := by
  unfold badLambdaSet
  refine Finset.card_biUnion_le.trans ?_
  calc
    (∑ x ∈ (degreeTwoRowSubsets k).attach,
        (((bpdDetPoly P (canonicalBPDSchedule k 4)
          (canonicalRowEmb x.1 x.2) canonicalColEmb).map
            (algebraMap E F)).roots.toFinset).card)
      ≤ ∑ _x ∈ (degreeTwoRowSubsets k).attach, 2 := by
        refine Finset.sum_le_sum fun ⟨I, hI⟩ _ ↦ ?_
        set p := bpdDetPoly P (canonicalBPDSchedule k 4) (canonicalRowEmb I hI) canonicalColEmb
        calc
          (p.map (algebraMap E F)).roots.toFinset.card
            ≤ (p.map (algebraMap E F)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (p.map (algebraMap E F)).natDegree := Polynomial.card_roots' _
          _ ≤ p.natDegree := Polynomial.natDegree_map_le
          _ ≤ 4 / 2 :=
            natDegree_bpdDetPoly_le_div_two P (canonicalBPDSchedule k 4)
              (canonicalRowEmb I hI) canonicalColEmb
          _ = 2 := rfl
    _ = (degreeTwoRowSubsets k).card * 2 := by simp

/-- For any $k \le 11$ ($n = k + 4 \le 15$), there are at most $96 \times 2 = 192$ elements
$\lambda \in F$ in `badLambdaSet P` (Theorem 7, line 592). -/
theorem card_badLambdaSet_le_192 [DecidableEq F] {k : ℕ} (P : Matrix (Fin k) (Fin 4) E)
    (hk : k ≤ 11) :
    (badLambdaSet (F := F) P).card ≤ 192 := by
  have h1 := card_badLambdaSet_le_two_mul (F := F) P
  have h2 := card_degreeTwoRowSubsets_le_96 hk
  omega

/-- If $P \in E^{k \times 4}$ is totally nonsingular and $\lambda \in F$ satisfies
$\lambda \notin E$ and $\lambda \notin \text{badLambdaSet } P$, then the $(k + 4, k; 2)$ BPD array
code of Construction 1 is an $(k + 4, k)$ MDS array code over $F$. -/
theorem isMDSArrayCode_bpdArrayCode_r_four_of_notMem [DecidableEq F] {k : ℕ}
    {P : Matrix (Fin k) (Fin 4) E} (hP : P.IsTotallyNonsingular)
    {lam : F} (hlam_range : lam ∉ Set.range (algebraMap E F))
    (hlam_bad : lam ∉ badLambdaSet (F := F) P) :
    TauCeti.IsMDSArrayCode
      (bpdArrayCode (P.map (algebraMap E F)) (canonicalBPDSchedule k 4) lam) k := by
  rw [isMDSArrayCode_bpdArrayCode_iff_forall_blockSubmatrix_det_ne_zero]
  intro t f g
  have hdeg_le : (bpdDetPoly P (canonicalBPDSchedule k 4) f g).natDegree ≤ 2 :=
    natDegree_bpdDetPoly_le_div_two P (canonicalBPDSchedule k 4) f g
  by_cases hle1 : (bpdDetPoly P (canonicalBPDSchedule k 4) f g).natDegree ≤ 1
  · exact bpdBlockSubmatrix_det_ne_zero_of_notMem_range hP (canonicalBPDSchedule k 4)
      hlam_range f g hle1
  · have hdeg2 : (bpdDetPoly P (canonicalBPDSchedule k 4) f g).natDegree = 2 := by omega
    have ht : t = 4 :=
      eq_four_of_natDegree_bpdDetPoly_eq_two P (canonicalBPDSchedule k 4) f g hdeg2
    subst ht
    have hI : Finset.univ.map f ∈ degreeTwoRowSubsets k :=
      mem_degreeTwoRowSubsets_of_natDegree_eq_two P f g hdeg2
    rw [bpdBlockSubmatrix_det_ne_zero_iff_canonical (P.map (algebraMap E F))
      (canonicalBPDSchedule k 4) lam f g hI rfl]
    rw [← aeval_bpdDetPoly]
    intro haeval
    apply hlam_bad
    unfold badLambdaSet
    rw [Finset.mem_biUnion]
    refine ⟨⟨Finset.univ.map f, hI⟩, Finset.mem_attach _ _, ?_⟩
    set p :=
      bpdDetPoly P (canonicalBPDSchedule k 4)
        (canonicalRowEmb (Finset.univ.map f) hI) canonicalColEmb
    have hp_ne : p ≠ 0 :=
      bpdDetPoly_ne_zero hP (canonicalBPDSchedule k 4)
        (canonicalRowEmb (Finset.univ.map f) hI) canonicalColEmb
    have hmap_ne : p.map (algebraMap E F) ≠ 0 :=
      Polynomial.map_ne_zero hp_ne
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact haeval

/-- **Theorem 7 (`\label{thm7}`, general finite-field form)**: For any finite field extension
$F / E$ with $|F| - |E| > 192$ (in particular $|E| = 16, |F| = 256$, where $|F| - |E| = 240 > 192$),
any $k \le 11$, and any totally nonsingular base matrix $P \in E^{k \times 4}$, there exists
$\lambda \in F \setminus E$ such that the $(k + 4, k; 2)$ BPD code of Construction 1 is an
$(k + 4, k)$ MDS array code over $F$. -/
theorem exists_lam_isMDSArrayCode_r_four [Fintype E] [Fintype F] {k : ℕ} (hk : k ≤ 11)
    {P : Matrix (Fin k) (Fin 4) E} (hP : P.IsTotallyNonsingular)
    (hcard : 192 < Fintype.card F - Fintype.card E) :
    ∃ lam : F,
      lam ∉ Set.range (algebraMap E F) ∧
        TauCeti.IsMDSArrayCode
          (bpdArrayCode (P.map (algebraMap E F)) (canonicalBPDSchedule k 4) lam) k := by
  classical
  let E_in_F : Finset F :=
    Finset.univ.map ⟨algebraMap E F, (algebraMap E F).injective⟩
  have hE_card : E_in_F.card = Fintype.card E := by
    simp [E_in_F]
  let avoid : Finset F := E_in_F ∪ badLambdaSet (F := F) P
  have havoid_lt : avoid.card < (Finset.univ : Finset F).card := by
    have h1 : avoid.card ≤ E_in_F.card + (badLambdaSet (F := F) P).card :=
      Finset.card_union_le _ _
    have h2 : (badLambdaSet (F := F) P).card ≤ 192 :=
      card_badLambdaSet_le_192 (F := F) P hk
    rw [hE_card] at h1
    rw [Finset.card_univ]
    omega
  obtain ⟨lam, -, hlam_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card havoid_lt
  simp only [avoid, Finset.mem_union, not_or] at hlam_not
  have hlam_range : lam ∉ Set.range (algebraMap E F) := by
    rintro ⟨x, rfl⟩
    apply hlam_not.1
    simp [E_in_F]
  exact ⟨lam, hlam_range,
    isMDSArrayCode_bpdArrayCode_r_four_of_notMem hP hlam_range hlam_not.2⟩

/-- **Theorem 7 (`\label{thm7}`, lines 500–595)**: When $|E| = 16$ and $|F| = 256$ (i.e.
$E \cong \mathbb{F}_{2^4}$ and $F \cong \mathbb{F}_{2^8}$) and $k \le 11$ ($n = k + 4 \le 15$),
there exist an explicit totally nonsingular base matrix $P \in E^{k \times 4}$ and
$\lambda \in F \setminus E$ with $E(\lambda) = F$ and $\deg(\text{minpoly}_E(\lambda)) = 2$ such
that the $(k + 4, k; 2)$ BPD code of Construction 1 is an $(k + 4, k)$ MDS array code over $F$. -/
theorem theorem7_exists_isMDSArrayCode_of_card_16_256 [Fintype E] [Fintype F]
    (hE : Fintype.card E = 16) (hF : Fintype.card F = 256)
    {k : ℕ} (hk : k ≤ 11) :
    ∃ (P : Matrix (Fin k) (Fin 4) E) (lam : F),
      P.IsTotallyNonsingular ∧
      lam ∉ Set.range (algebraMap E F) ∧
      Algebra.adjoin E ({lam} : Set F) = ⊤ ∧
      IntermediateField.adjoin E ({lam} : Set F) = ⊤ ∧
      (minpoly E lam).natDegree = 2 ∧
      TauCeti.IsMDSArrayCode
        (bpdArrayCode (P.map (algebraMap E F)) (canonicalBPDSchedule k 4) lam) k := by
  have hcardE : k + 4 - 1 ≤ Nat.card E := by
    rw [Nat.card_eq_fintype_card, hE]
    omega
  obtain ⟨P, hP⟩ := Matrix.exists_isTotallyNonsingular_of_le_natCard (by decide : 1 ≤ 4) hcardE
  have hdiff : 192 < Fintype.card F - Fintype.card E := by
    rw [hE, hF]
    decide
  obtain ⟨lam, hlam, hMDS⟩ := exists_lam_isMDSArrayCode_r_four hk hP hdiff
  have hfinrank : Module.finrank E F = 2 := finrank_eq_two_of_card_16_256 hE hF
  obtain ⟨halg, hint, hdeg⟩ := adjoin_eq_top_and_natDegree_minpoly_eq_two hfinrank hlam
  exact ⟨P, lam, hP, hlam, halg, hint, hdeg, hMDS⟩

end Theorem7

/-! ### 5. Concrete Instantiation over `GaloisField 2 4` and `GaloisField 2 8` -/

section ConcreteGF256

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Cardinality of $\mathbb{F}_{2^4}$ (`GaloisField 2 4`) is $2^4 = 16$. -/
theorem natCard_galoisField_2_4 : Nat.card (GaloisField 2 4) = 16 := by
  rw [GaloisField.card 2 4 (by decide)]
  decide

/-- Cardinality of $\mathbb{F}_{2^8}$ (`GaloisField 2 8`) is $2^8 = 256$. -/
theorem natCard_galoisField_2_8 : Nat.card (GaloisField 2 8) = 256 := by
  rw [GaloisField.card 2 8 (by decide)]
  decide

/-- Canonical $\mathbb{F}_2$-algebra embedding $\mathbb{F}_{2^4} \hookrightarrow \mathbb{F}_{2^8}$
induced by $4 \mid 8$. -/
noncomputable def galoisField2_4To2_8AlgHom :
    GaloisField 2 4 →ₐ[ZMod 2] GaloisField 2 8 :=
  Classical.choice <|
    FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2)
      (K := GaloisField 2 4) (L := GaloisField 2 8) <| by
        rw [GaloisField.finrank 2 (by decide : (4 : ℕ) ≠ 0),
          GaloisField.finrank 2 (by decide : (8 : ℕ) ≠ 0)]
        decide

/-- Scoped field extension structure `Algebra (GaloisField 2 4) (GaloisField 2 8)`. -/
noncomputable scoped instance instAlgebraGaloisField2_4_2_8 :
    Algebra (GaloisField 2 4) (GaloisField 2 8) :=
  galoisField2_4To2_8AlgHom.toRingHom.toAlgebra

/-- **Theorem 7 over $\mathbb{F}_{2^8} / \mathbb{F}_{2^4}$ (`GaloisField 2 8` /
`GaloisField 2 4`)**: For $r = 4$ and any $1 \le k \le 11$ ($4 < n = k + 4 \le 15$), there exist a
totally nonsingular matrix $P \in (\mathbb{F}_{2^4})^{k \times 4}$ and
$\lambda \in \mathbb{F}_{2^8} \setminus \mathbb{F}_{2^4}$ with
$\mathbb{F}_{2^4}(\lambda) = \mathbb{F}_{2^8}$ such that the $(k + 4, k; 2)$ BPD code of
Construction 1 is an $(k + 4, k)$ MDS array code over $\mathbb{F}_{2^8}$. -/
theorem theorem7_galoisField_2_4_2_8 {k : ℕ} (hk : k ≤ 11) :
    ∃ (P : Matrix (Fin k) (Fin 4) (GaloisField 2 4)) (lam : GaloisField 2 8),
      P.IsTotallyNonsingular ∧
      lam ∉ Set.range (algebraMap (GaloisField 2 4) (GaloisField 2 8)) ∧
      Algebra.adjoin (GaloisField 2 4) ({lam} : Set (GaloisField 2 8)) = ⊤ ∧
      IntermediateField.adjoin (GaloisField 2 4) ({lam} : Set (GaloisField 2 8)) = ⊤ ∧
      (minpoly (GaloisField 2 4) lam).natDegree = 2 ∧
      TauCeti.IsMDSArrayCode
        (bpdArrayCode
          (P.map (algebraMap (GaloisField 2 4) (GaloisField 2 8)))
          (canonicalBPDSchedule k 4) lam) k := by
  cases nonempty_fintype (GaloisField 2 4)
  cases nonempty_fintype (GaloisField 2 8)
  have hE : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_2_4]
  have hF : Fintype.card (GaloisField 2 8) = 256 := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_2_8]
  exact theorem7_exists_isMDSArrayCode_of_card_16_256 hE hF hk

/-- **The $(14, 10; 2)$ MDS BPD code over $\mathbb{F}_{2^8}$ (Theorem 7 specialization)**:
For $n = 14, k = 10, r = 4$, there exist a totally nonsingular base matrix
$P \in (\mathbb{F}_{2^4})^{10 \times 4}$ and $\lambda \in \mathbb{F}_{2^8}$ with
$\mathbb{F}_{2^4}(\lambda) = \mathbb{F}_{2^8}$ such that the $(14, 10; 2)$ BPD code of
Construction 1 is a $(14, 10)$ MDS array code over $\mathbb{F}_{2^8}$. For the genuine systematic
Reed–Solomon base code specialization (with `TauCeti.reedSolomonCode` substripes and linear repair
bandwidth ratio $59/100$), see `rs_14_10_reedSolomon_galoisField_2_8` in
`Papers.arxiv_2502_07368.ReedSolomonBPD`. -/
theorem rs_14_10_galoisField_2_8_isMDSArrayCode :
    ∃ (P : Matrix (Fin 10) (Fin 4) (GaloisField 2 4)) (lam : GaloisField 2 8),
      P.IsTotallyNonsingular ∧
      Algebra.adjoin (GaloisField 2 4) ({lam} : Set (GaloisField 2 8)) = ⊤ ∧
      TauCeti.IsMDSArrayCode
        (bpdArrayCode
          (P.map (algebraMap (GaloisField 2 4) (GaloisField 2 8)))
          (canonicalBPDSchedule 10 4) lam) 10 := by
  obtain ⟨P, lam, hP, -, halg, -, -, hMDS⟩ := theorem7_galoisField_2_4_2_8 (k := 10) (by decide)
  exact ⟨P, lam, hP, halg, hMDS⟩

end ConcreteGF256

end Papers.arxiv_2502_07368
