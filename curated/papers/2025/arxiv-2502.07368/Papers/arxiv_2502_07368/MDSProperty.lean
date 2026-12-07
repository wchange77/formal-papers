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

public import Papers.arxiv_2502_07368.Defs
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Proof of the MDS Property for Bidirectional Piggybacking Design (Section III.B)

This module formalizes Section III.B (*"Proof of the MDS property"*) of Ke Wang,
*"Bidirectional Piggybacking Design for Systematic Nodes with Sub-Packetization $l=2$"*
(`arXiv:2502.07368v1`):

* The determinant polynomial $f_{\mathbf{R}}(X) = \det(\mathbf{R}(X)) \in E[X]$ (`bpdSubmatrixPoly`,
  `bpdDetPoly`) associated with any $t \times t$ block submatrix $\mathbf{R}$ of the block parity
  matrix $\tilde{\mathbf{P}}(\lambda)$, together with its evaluation identities (`aeval_bpdDetPoly`,
  `eval_bpdDetPoly`).
* Block reindexing along `subpacketBlockEquiv t : (Fin t × Fin 2) ≃ (Fin t ⊕ Fin t)` to the
  $2 \times 2$ block matrix
  $\begin{pmatrix} P_{\mathbf{R}} & U_{\mathbf{R}} \\ X \cdot L_{\mathbf{R}} & P_{\mathbf{R}}
  \end{pmatrix}$ (`bpdDetPoly_eq_det_fromBlocks`).
* **Lemma 3**: $f_{\mathbf{R}}(0) = (\det P_{\mathbf{R}})^2 \ne 0$, hence
  $f_{\mathbf{R}}(X) \ne 0$ (`bpdDetPoly_eval_zero_eq_sq`, `bpdDetPoly_eval_zero_ne_zero`,
  `bpdDetPoly_ne_zero`).
* Active row and column piggyback support bounds (`upperRowSupport`, `upperColSupport`,
  `lowerRowSupport`, `lowerColSupport`, `natDegree_bpdDetPoly_le_supports`), bounding
  $\deg(f_{\mathbf{R}})$ by the minimum of the four active support cardinalities.
* **Lemma 4**: if all $2 \times 2$ blocks of $\mathbf{R}$ are upper triangular
  (no lower piggybacks) or all are lower triangular (no upper piggybacks), then
  $\deg(f_{\mathbf{R}}) = 0$ and $f_{\mathbf{R}}(X) = f_{\mathbf{R}}(0) \ne 0$
  (`natDegree_bpdDetPoly_eq_zero_of_forall_lower_false`,
  `natDegree_bpdDetPoly_eq_zero_of_forall_upper_false`).
* **Claim 5** (Section III.B): for the $(9, 6; 2)$ BPD code of Example 2
  (`canonicalBPDSchedule 6 3`), the $4 \times 4$ cofactor matrix $\mathbf{D}$ has determinant $0$
  (`det_claim1CofactorMatrix_eq_zero`), every square block submatrix satisfies
  $\deg(f_{\mathbf{R}}) \le 1$, and the $(9, 6; 2)$ BPD code is MDS (`isMDSArrayCode_example_9_6`).
* **Lemma 6**: in any `BPDSchedule k r`, the upper and lower active row supports
  are disjoint, so $\deg(f_{\mathbf{R}}) \le \lfloor t / 2 \rfloor \le \lfloor r / 2 \rfloor$
  (`natDegree_bpdDetPoly_le_div_two`), along with the cofactor rank-deficiency determinant
  lemma (`det_lemma5Cofactor_eq_zero`).
* **Theorem 2**: whenever $P \in E^{k \times r}$ is totally nonsingular and
  $\lambda \in F$ satisfies $\deg(\text{minpoly}_E(\lambda)) \ge \lfloor r / 2 \rfloor + 1$, the
  $(n, k; 2)$ BPD code `bpdArrayCode (P.map (algebraMap E F)) S lam` is an $(n, k)$ MDS array code
  (`isMDSArrayCode_bpdArrayCode`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2502_07368

/-! ### 1. Determinant polynomial $f_{\mathbf{R}}(X) \in E[X]$ and evaluation identities -/

section DetPoly

variable {E F : Type*} [CommRing E] [CommRing F] [Algebra E F] {k r t : ℕ}

/-- The $t \times t$ block submatrix $\mathbf{R}(X)$ over the polynomial ring $E[X]$ determined by
base matrix $P : \text{Matrix } (\text{Fin } k) (\text{Fin } r) E$, schedule
$S : \text{BPDSchedule } k \, r$, row indices $f : \text{Fin } t \to \text{Fin } k$, and column
indices $g : \text{Fin } t \to \text{Fin } r$. -/
noncomputable def bpdSubmatrixPoly (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Matrix (Fin t × Fin 2) (Fin t × Fin 2) E[X] :=
  bpdBlockSubmatrix (P.map Polynomial.C) S Polynomial.X f g

/-- The univariate determinant polynomial $f_{\mathbf{R}}(X) = \det(\mathbf{R}(X)) \in E[X]$ of
Section III.B. -/
noncomputable def bpdDetPoly (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) : E[X] :=
  (bpdSubmatrixPoly P S f g).det

/-- Evaluating `bpdSubmatrixPoly P S f g` entrywise at $\lambda \in F$ via `Polynomial.aeval lam`
recovers `bpdBlockSubmatrix (P.map (algebraMap E F)) S lam f g`. -/
theorem mapMatrix_aeval_bpdSubmatrixPoly (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (lam : F) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (Polynomial.aeval lam).toRingHom.mapMatrix (bpdSubmatrixPoly P S f g) =
      bpdBlockSubmatrix (P.map (algebraMap E F)) S lam f g := by
  ext ⟨a, s₁⟩ ⟨b, s₂⟩
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, bpdSubmatrixPoly, bpdBlockSubmatrix_apply]
  fin_cases s₁ <;> fin_cases s₂
  · simp
  · by_cases h : S.upperPiggyback (f a) (g b) = true <;> simp [h]
  · by_cases h : S.lowerPiggyback (f a) (g b) = true <;> simp [h]
  · simp

/-- Evaluating $f_{\mathbf{R}}(X)$ at $\lambda \in F$ in any $E$-algebra $F$ yields
$\det(\mathbf{R}(\lambda))$. -/
theorem aeval_bpdDetPoly (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (lam : F) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Polynomial.aeval lam (bpdDetPoly P S f g) =
      (bpdBlockSubmatrix (P.map (algebraMap E F)) S lam f g).det := by
  unfold bpdDetPoly
  have h := RingHom.map_det (Polynomial.aeval lam).toRingHom (bpdSubmatrixPoly P S f g)
  rw [mapMatrix_aeval_bpdSubmatrixPoly] at h
  exact h

/-- Evaluating $f_{\mathbf{R}}(X)$ at $\lambda \in E$ yields
$\det(\text{bpdBlockSubmatrix } P \, S \, \lambda \, f \, g)$. -/
theorem eval_bpdDetPoly (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (lam : E) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).eval lam = (bpdBlockSubmatrix P S lam f g).det := by
  have h := aeval_bpdDetPoly (F := E) P S lam f g
  have hmap : P.map (algebraMap E E) = P := by
    ext i j
    simp
  simpa [hmap] using h

end DetPoly

/-! ### 2. Reindexing $\mathbf{R}(X)$ to $2 \times 2$ block form and Lemma 3 -/

section BlockForm

variable {E : Type*} [CommRing E] {k r t : ℕ}

/-- Equivalence `(Fin t × Fin 2) ≃ (Fin t ⊕ Fin t)` grouping the first subpackets `(a, 0)` into
`Sum.inl a` and the second subpackets `(a, 1)` into `Sum.inr a`. -/
def subpacketBlockEquiv (t : ℕ) : (Fin t × Fin 2) ≃ (Fin t ⊕ Fin t) where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun s := Sum.elim (fun a ↦ (a, 0)) (fun a ↦ (a, 1)) s
  left_inv p := by
    rcases p with ⟨a, s⟩
    fin_cases s <;> rfl
  right_inv s := by
    rcases s with a | a <;> rfl

@[simp]
theorem subpacketBlockEquiv_apply_zero (a : Fin t) :
    subpacketBlockEquiv t (a, 0) = Sum.inl a := rfl

@[simp]
theorem subpacketBlockEquiv_apply_one (a : Fin t) :
    subpacketBlockEquiv t (a, 1) = Sum.inr a := rfl

@[simp]
theorem subpacketBlockEquiv_symm_inl (a : Fin t) :
    (subpacketBlockEquiv t).symm (Sum.inl a) = (a, 0) := rfl

@[simp]
theorem subpacketBlockEquiv_symm_inr (a : Fin t) :
    (subpacketBlockEquiv t).symm (Sum.inr a) = (a, 1) := rfl

/-- The $t \times t$ base submatrix $P_{\mathbf{R}} = P_{f, g}$ over $E$. -/
def baseSubmatrix (P : Matrix (Fin k) (Fin r) E) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Matrix (Fin t) (Fin t) E :=
  P.submatrix f g

/-- The $t \times t$ upper-piggyback indicator submatrix $U_{\mathbf{R}}$ over $E$. -/
def upperIndicatorSubmatrix (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Matrix (Fin t) (Fin t) E :=
  Matrix.of fun a b ↦ if S.upperPiggyback (f a) (g b) then 1 else 0

/-- The $t \times t$ lower-piggyback indicator submatrix $L_{\mathbf{R}}$ over $E$. -/
def lowerIndicatorSubmatrix (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Matrix (Fin t) (Fin t) E :=
  Matrix.of fun a b ↦ if S.lowerPiggyback (f a) (g b) then 1 else 0

/-- Reindexing `bpdSubmatrixPoly P S f g` along `(subpacketBlockEquiv t).symm` puts $\mathbf{R}(X)$
into the $2 \times 2$ block form
$\begin{pmatrix} P_{\mathbf{R}} & U_{\mathbf{R}} \\ X L_{\mathbf{R}} & P_{\mathbf{R}}
\end{pmatrix}$. -/
theorem bpdSubmatrixPoly_submatrix_subpacketBlockEquiv
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdSubmatrixPoly P S f g).submatrix
        (subpacketBlockEquiv t).symm (subpacketBlockEquiv t).symm =
      Matrix.fromBlocks
        ((baseSubmatrix P f g).map Polynomial.C)
        ((upperIndicatorSubmatrix S f g).map Polynomial.C)
        ((lowerIndicatorSubmatrix S f g).map fun c ↦ Polynomial.C c * Polynomial.X)
        ((baseSubmatrix P f g).map Polynomial.C) := by
  ext (a | a) (b | b)
  · simp [bpdSubmatrixPoly, baseSubmatrix]
  · simp [bpdSubmatrixPoly, upperIndicatorSubmatrix, apply_ite Polynomial.C]
  · simp [bpdSubmatrixPoly, lowerIndicatorSubmatrix]
  · simp [bpdSubmatrixPoly, baseSubmatrix]

/-- The determinant polynomial `bpdDetPoly P S f g` equals the determinant of the $2 \times 2$
block matrix `Matrix.fromBlocks`. -/
theorem bpdDetPoly_eq_det_fromBlocks
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    bpdDetPoly P S f g =
      (Matrix.fromBlocks
        ((baseSubmatrix P f g).map Polynomial.C)
        ((upperIndicatorSubmatrix S f g).map Polynomial.C)
        ((lowerIndicatorSubmatrix S f g).map fun c ↦ Polynomial.C c * Polynomial.X)
        ((baseSubmatrix P f g).map Polynomial.C)).det := by
  unfold bpdDetPoly
  rw [← Matrix.det_submatrix_equiv_self (subpacketBlockEquiv t).symm (bpdSubmatrixPoly P S f g),
    bpdSubmatrixPoly_submatrix_subpacketBlockEquiv]

/-- Reindexing `bpdBlockSubmatrix P S lam f g` along `(subpacketBlockEquiv t).symm` puts
$\mathbf{R}(\lambda)$ into the $2 \times 2$ block form
$\begin{pmatrix} P_{\mathbf{R}} & U_{\mathbf{R}} \\ \lambda L_{\mathbf{R}} & P_{\mathbf{R}}
\end{pmatrix}$. -/
theorem bpdBlockSubmatrix_submatrix_subpacketBlockEquiv
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r) (lam : E)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdBlockSubmatrix P S lam f g).submatrix
        (subpacketBlockEquiv t).symm (subpacketBlockEquiv t).symm =
      Matrix.fromBlocks
        (baseSubmatrix P f g)
        (upperIndicatorSubmatrix S f g)
        (lam • lowerIndicatorSubmatrix S f g)
        (baseSubmatrix P f g) := by
  ext (a | a) (b | b)
  · simp [baseSubmatrix]
  · simp [upperIndicatorSubmatrix]
  · simp [lowerIndicatorSubmatrix]
  · simp [baseSubmatrix]

/-- At $\lambda = 0$, $f_{\mathbf{R}}(0) = (\det P_{\mathbf{R}})^2$ because the lower-left block
vanishes and $\mathbf{R}(0)$ becomes block upper triangular with diagonal blocks
$P_{\mathbf{R}}$. -/
theorem bpdDetPoly_eval_zero_eq_sq
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).eval 0 = (baseSubmatrix P f g).det ^ 2 := by
  rw [eval_bpdDetPoly,
    ← Matrix.det_submatrix_equiv_self (subpacketBlockEquiv t).symm (bpdBlockSubmatrix P S 0 f g),
    bpdBlockSubmatrix_submatrix_subpacketBlockEquiv, zero_smul,
    Matrix.det_fromBlocks_zero₂₁, sq]

/-- **Lemma 3**: Over a field $E$, if $P$ is totally nonsingular and
$f : \text{Fin } t \hookrightarrow \text{Fin } k$, $g : \text{Fin } t \hookrightarrow \text{Fin } r$
are embeddings, then $f_{\mathbf{R}}(0) \ne 0$. -/
theorem bpdDetPoly_eval_zero_ne_zero {K : Type*} [Field K]
    {P : Matrix (Fin k) (Fin r) K} (hP : P.IsTotallyNonsingular) (S : BPDSchedule k r)
    (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r) :
    (bpdDetPoly P S f g).eval 0 ≠ 0 := by
  rw [bpdDetPoly_eval_zero_eq_sq]
  exact pow_ne_zero 2 (hP.det_submatrix_ne_zero f g)

/-- **Lemma 3 (`\label{le0}`, polynomial nonvanishing)**: Over a field $E$, if $P$ is totally
nonsingular and $f : \text{Fin } t \hookrightarrow \text{Fin } k$,
$g : \text{Fin } t \hookrightarrow \text{Fin } r$ are embeddings, then $f_{\mathbf{R}}(X)$ is a
nonzero polynomial in $E[X]$. -/
theorem bpdDetPoly_ne_zero {K : Type*} [Field K]
    {P : Matrix (Fin k) (Fin r) K} (hP : P.IsTotallyNonsingular) (S : BPDSchedule k r)
    (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r) :
    bpdDetPoly P S f g ≠ 0 := by
  intro h0
  apply bpdDetPoly_eval_zero_ne_zero hP S f g
  simp [h0]

end BlockForm

/-! ### 3. Sharp degree bound on $f_{\mathbf{R}}(X)$ via active row/column supports -/

section DegreeBounds

variable {E : Type*} [CommRing E] {k r t : ℕ}

/-- Active row indices in $\text{Fin } t$ that have at least one upper piggyback in the submatrix
determined by $(f, g)$. -/
def upperRowSupport (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Finset (Fin t) :=
  Finset.univ.filter fun a ↦ ∃ b : Fin t, S.upperPiggyback (f a) (g b) = true

/-- Active column indices in $\text{Fin } t$ that have at least one upper piggyback in the
submatrix determined by $(f, g)$. -/
def upperColSupport (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Finset (Fin t) :=
  Finset.univ.filter fun b ↦ ∃ a : Fin t, S.upperPiggyback (f a) (g b) = true

/-- Active row indices in $\text{Fin } t$ that have at least one lower piggyback in the submatrix
determined by $(f, g)$. -/
def lowerRowSupport (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Finset (Fin t) :=
  Finset.univ.filter fun a ↦ ∃ b : Fin t, S.lowerPiggyback (f a) (g b) = true

/-- Active column indices in $\text{Fin } t$ that have at least one lower piggyback in the
submatrix determined by $(f, g)$. -/
def lowerColSupport (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Finset (Fin t) :=
  Finset.univ.filter fun b ↦ ∃ a : Fin t, S.lowerPiggyback (f a) (g b) = true

@[simp]
theorem mem_upperRowSupport_iff (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) (a : Fin t) :
    a ∈ upperRowSupport S f g ↔ ∃ b : Fin t, S.upperPiggyback (f a) (g b) = true := by
  simp [upperRowSupport]

@[simp]
theorem mem_upperColSupport_iff (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) (b : Fin t) :
    b ∈ upperColSupport S f g ↔ ∃ a : Fin t, S.upperPiggyback (f a) (g b) = true := by
  simp [upperColSupport]

@[simp]
theorem mem_lowerRowSupport_iff (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) (a : Fin t) :
    a ∈ lowerRowSupport S f g ↔ ∃ b : Fin t, S.lowerPiggyback (f a) (g b) = true := by
  simp [lowerRowSupport]

@[simp]
theorem mem_lowerColSupport_iff (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) (b : Fin t) :
    b ∈ lowerColSupport S f g ↔ ∃ a : Fin t, S.lowerPiggyback (f a) (g b) = true := by
  simp [lowerColSupport]

private noncomputable def bpdBlockFormMatrix (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) E[X] :=
  Matrix.fromBlocks
    ((baseSubmatrix P f g).map Polynomial.C)
    ((upperIndicatorSubmatrix S f g).map Polynomial.C)
    ((lowerIndicatorSubmatrix S f g).map fun c ↦ Polynomial.C c * Polynomial.X)
    ((baseSubmatrix P f g).map Polynomial.C)

private def permInlToInr (σ : Equiv.Perm (Fin t ⊕ Fin t)) : Finset (Fin t) :=
  Finset.univ.filter fun b ↦ Sum.isRight (σ (Sum.inl b)) = true

private def permInrToInl (σ : Equiv.Perm (Fin t ⊕ Fin t)) : Finset (Fin t) :=
  Finset.univ.filter fun b ↦ Sum.isLeft (σ (Sum.inr b)) = true

private lemma natDegree_bpdBlockFormMatrix_inr (P : Matrix (Fin k) (Fin r) E)
    (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r)
    (y : Fin t ⊕ Fin t) (b : Fin t) :
    (bpdBlockFormMatrix P S f g y (Sum.inr b)).natDegree = 0 := by
  rcases y with a | a <;> simp [bpdBlockFormMatrix]

private lemma natDegree_bpdBlockFormMatrix_inl_of_notMem (P : Matrix (Fin k) (Fin r) E)
    (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r)
    (σ : Equiv.Perm (Fin t ⊕ Fin t)) {b : Fin t} (hb : b ∉ permInlToInr σ) :
    (bpdBlockFormMatrix P S f g (σ (Sum.inl b)) (Sum.inl b)).natDegree = 0 := by
  simp only [permInlToInr, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rcases h : σ (Sum.inl b) with a | a
  · simp [bpdBlockFormMatrix]
  · simp [h] at hb

private lemma natDegree_bpdBlockFormMatrix_inl_le_one (P : Matrix (Fin k) (Fin r) E)
    (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r)
    (y : Fin t ⊕ Fin t) (b : Fin t) :
    (bpdBlockFormMatrix P S f g y (Sum.inl b)).natDegree ≤ 1 := by
  rcases y with a | a
  · simp [bpdBlockFormMatrix]
  · simp only [bpdBlockFormMatrix, Matrix.fromBlocks_apply₂₁, Matrix.map_apply]
    refine Polynomial.natDegree_mul_le.trans ?_
    simp [Polynomial.natDegree_X_le]

private lemma natDegree_prod_bpdBlockFormMatrix_le (P : Matrix (Fin k) (Fin r) E)
    (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r)
    (σ : Equiv.Perm (Fin t ⊕ Fin t)) :
    (∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x).natDegree ≤
      (permInlToInr σ).card := by
  calc
    (∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x).natDegree
      ≤ ∑ x : Fin t ⊕ Fin t, (bpdBlockFormMatrix P S f g (σ x) x).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ _
    _ = (∑ b : Fin t, (bpdBlockFormMatrix P S f g (σ (Sum.inl b)) (Sum.inl b)).natDegree) +
          (∑ b : Fin t, (bpdBlockFormMatrix P S f g (σ (Sum.inr b)) (Sum.inr b)).natDegree) :=
        Fintype.sum_sum_type _
    _ = ∑ b : Fin t, (bpdBlockFormMatrix P S f g (σ (Sum.inl b)) (Sum.inl b)).natDegree := by
        simp [natDegree_bpdBlockFormMatrix_inr]
    _ = ∑ b ∈ permInlToInr σ,
          (bpdBlockFormMatrix P S f g (σ (Sum.inl b)) (Sum.inl b)).natDegree := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
        exact natDegree_bpdBlockFormMatrix_inl_of_notMem P S f g σ hb
    _ ≤ ∑ _b ∈ permInlToInr σ, 1 :=
        Finset.sum_le_sum fun b _ ↦ natDegree_bpdBlockFormMatrix_inl_le_one P S f g _ b
    _ = (permInlToInr σ).card := by simp

private lemma card_permInlToInr_eq_card_permInrToInl
    (σ : Equiv.Perm (Fin t ⊕ Fin t)) :
    (permInlToInr σ).card = (permInrToInl σ).card := by
  classical
  let L : Finset (Fin t ⊕ Fin t) :=
    Finset.univ.filter fun x ↦ Sum.isLeft (σ x) = true
  have hL_map :
      L = (Finset.univ.map Function.Embedding.inl).map σ.symm.toEmbedding := by
    ext x
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      rcases h : σ x with a | a
      · exact ⟨Sum.inl a, ⟨a, rfl⟩, by simp [← h]⟩
      · simp [h] at hx
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      simp
  have hL_card : L.card = t := by
    rw [hL_map, Finset.card_map, Finset.card_map, Finset.card_fin]
  let L₁ : Finset (Fin t ⊕ Fin t) := (permInlToInr σ)ᶜ.map Function.Embedding.inl
  let L₂ : Finset (Fin t ⊕ Fin t) := (permInrToInl σ).map Function.Embedding.inr
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, -, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, -, hb⟩
    cases hb
  have hunion : L₁ ∪ L₂ = L := by
    ext (b | b)
    · simp only [L₁, L₂, L, permInlToInr, Finset.mem_union, Finset.mem_map, Finset.mem_compl,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply]
      rcases h : σ (Sum.inl b) with a | a <;> simp [h]
    · simp only [L₁, L₂, L, permInrToInl, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply]
      rcases h : σ (Sum.inr b) with a | a <;> simp [h]
  have hsum : (permInlToInr σ)ᶜ.card + (permInrToInl σ).card = t := by
    calc
      (permInlToInr σ)ᶜ.card + (permInrToInl σ).card
        = L₁.card + L₂.card := by rw [Finset.card_map, Finset.card_map]
      _ = (L₁ ∪ L₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = t := by rw [hunion, hL_card]
  have hle : (permInlToInr σ).card ≤ t := by
    simpa using (permInlToInr σ).card_le_univ
  rw [Finset.card_compl, Fintype.card_fin] at hsum
  omega

private lemma card_permInlToInr_eq_card_symm_inr
    (σ : Equiv.Perm (Fin t ⊕ Fin t)) :
    (permInlToInr σ).card = (permInrToInl σ.symm).card := by
  classical
  let S₁ : Finset (Fin t ⊕ Fin t) :=
    (permInlToInr σ).map (Function.Embedding.inl.trans σ.toEmbedding)
  let S₂ : Finset (Fin t ⊕ Fin t) :=
    (permInrToInl σ.symm).map Function.Embedding.inr
  have hS : S₁ = S₂ := by
    ext y
    simp only [S₁, S₂, Finset.mem_map, permInlToInr, permInrToInl, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.trans_apply, Function.Embedding.inl_apply,
      Equiv.toEmbedding_apply, Function.Embedding.inr_apply]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases h : σ (Sum.inl b) with a | a
      · simp [h] at hb
      · refine ⟨a, ?_, rfl⟩
        have hsymm : σ.symm (Sum.inr a) = Sum.inl b := σ.symm_apply_eq.mpr h.symm
        simp [hsymm]
    · rintro ⟨a, ha, rfl⟩
      rcases h : σ.symm (Sum.inr a) with b | b
      · refine ⟨b, ?_, ?_⟩
        · have hσ : σ (Sum.inl b) = Sum.inr a := by
            rw [← h, σ.apply_symm_apply]
          simp [hσ]
        · rw [← h, σ.apply_symm_apply]
      · simp [h] at ha
  have hcard := congrArg Finset.card hS
  simpa [S₁, S₂] using hcard

private lemma card_permInrToInl_eq_card_symm_inl
    (σ : Equiv.Perm (Fin t ⊕ Fin t)) :
    (permInrToInl σ).card = (permInlToInr σ.symm).card := by
  have h := card_permInlToInr_eq_card_symm_inr σ.symm
  exact h.symm

private lemma factor_ne_zero_of_prod_ne_zero
    {P : Matrix (Fin k) (Fin r) E} {S : BPDSchedule k r}
    {f : Fin t → Fin k} {g : Fin t → Fin r}
    {σ : Equiv.Perm (Fin t ⊕ Fin t)}
    (hprod : ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x ≠ 0)
    (x₀ : Fin t ⊕ Fin t) :
    bpdBlockFormMatrix P S f g (σ x₀) x₀ ≠ 0 :=
  fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ x₀) h0)

private lemma permInlToInr_subset_lowerColSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (σ : Equiv.Perm (Fin t ⊕ Fin t))
    (hprod : ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x ≠ 0) :
    permInlToInr σ ⊆ lowerColSupport S f g := by
  intro b hb
  have hfactor := factor_ne_zero_of_prod_ne_zero hprod (Sum.inl b)
  simp only [permInlToInr, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rcases h : σ (Sum.inl b) with a | a
  · simp [h] at hb
  · rw [h] at hfactor
    simp only [bpdBlockFormMatrix, Matrix.fromBlocks_apply₂₁, Matrix.map_apply,
      lowerIndicatorSubmatrix, Matrix.of_apply] at hfactor
    simp only [lowerColSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨a, ?_⟩
    by_contra hfalse
    simp [hfalse] at hfactor

private lemma permInrToInl_symm_subset_lowerRowSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (σ : Equiv.Perm (Fin t ⊕ Fin t))
    (hprod : ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x ≠ 0) :
    permInrToInl σ.symm ⊆ lowerRowSupport S f g := by
  intro a ha
  simp only [permInrToInl, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases h : σ.symm (Sum.inr a) with b | b
  · have hσ : σ (Sum.inl b) = Sum.inr a := by
      rw [← h, σ.apply_symm_apply]
    have hfactor := factor_ne_zero_of_prod_ne_zero hprod (Sum.inl b)
    rw [hσ] at hfactor
    simp only [bpdBlockFormMatrix, Matrix.fromBlocks_apply₂₁, Matrix.map_apply,
      lowerIndicatorSubmatrix, Matrix.of_apply] at hfactor
    simp only [lowerRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨b, ?_⟩
    by_contra hfalse
    simp [hfalse] at hfactor
  · simp [h] at ha

private lemma permInrToInl_subset_upperColSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (σ : Equiv.Perm (Fin t ⊕ Fin t))
    (hprod : ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x ≠ 0) :
    permInrToInl σ ⊆ upperColSupport S f g := by
  intro b hb
  have hfactor := factor_ne_zero_of_prod_ne_zero hprod (Sum.inr b)
  simp only [permInrToInl, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rcases h : σ (Sum.inr b) with a | a
  · rw [h] at hfactor
    simp only [bpdBlockFormMatrix, Matrix.fromBlocks_apply₁₂, Matrix.map_apply,
      upperIndicatorSubmatrix, Matrix.of_apply] at hfactor
    simp only [upperColSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨a, ?_⟩
    by_contra hfalse
    simp [hfalse] at hfactor
  · simp [h] at hb

private lemma permInlToInr_symm_subset_upperRowSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (σ : Equiv.Perm (Fin t ⊕ Fin t))
    (hprod : ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x ≠ 0) :
    permInlToInr σ.symm ⊆ upperRowSupport S f g := by
  intro a ha
  simp only [permInlToInr, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases h : σ.symm (Sum.inl a) with b | b
  · simp [h] at ha
  · have hσ : σ (Sum.inr b) = Sum.inl a := by
      rw [← h, σ.apply_symm_apply]
    have hfactor := factor_ne_zero_of_prod_ne_zero hprod (Sum.inr b)
    rw [hσ] at hfactor
    simp only [bpdBlockFormMatrix, Matrix.fromBlocks_apply₁₂, Matrix.map_apply,
      upperIndicatorSubmatrix, Matrix.of_apply] at hfactor
    simp only [upperRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨b, ?_⟩
    by_contra hfalse
    simp [hfalse] at hfactor

private lemma natDegree_bpdDetPoly_le_of_perm_bound
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) {B : ℕ}
    (hB : ∀ σ : Equiv.Perm (Fin t ⊕ Fin t),
      ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x ≠ 0 →
        (permInlToInr σ).card ≤ B) :
    (bpdDetPoly P S f g).natDegree ≤ B := by
  rw [bpdDetPoly_eq_det_fromBlocks]
  change (bpdBlockFormMatrix P S f g).det.natDegree ≤ B
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hsign :
      (Equiv.Perm.sign σ • ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x).natDegree ≤
        (∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsign.trans ?_
  by_cases h0 : ∏ x : Fin t ⊕ Fin t, bpdBlockFormMatrix P S f g (σ x) x = 0
  · simp [h0]
  · exact (natDegree_prod_bpdBlockFormMatrix_le P S f g σ).trans (hB σ h0)

/-- The degree of $f_{\mathbf{R}}(X)$ is at most the number of active lower-piggyback columns. -/
theorem natDegree_bpdDetPoly_le_lowerColSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).natDegree ≤ (lowerColSupport S f g).card :=
  natDegree_bpdDetPoly_le_of_perm_bound P S f g fun σ hprod ↦
    Finset.card_le_card (permInlToInr_subset_lowerColSupport P S f g σ hprod)

/-- The degree of $f_{\mathbf{R}}(X)$ is at most the number of active lower-piggyback rows. -/
theorem natDegree_bpdDetPoly_le_lowerRowSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).natDegree ≤ (lowerRowSupport S f g).card :=
  natDegree_bpdDetPoly_le_of_perm_bound P S f g fun σ hprod ↦ by
    rw [card_permInlToInr_eq_card_symm_inr]
    exact Finset.card_le_card (permInrToInl_symm_subset_lowerRowSupport P S f g σ hprod)

/-- The degree of $f_{\mathbf{R}}(X)$ is at most the number of active upper-piggyback columns. -/
theorem natDegree_bpdDetPoly_le_upperColSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).natDegree ≤ (upperColSupport S f g).card :=
  natDegree_bpdDetPoly_le_of_perm_bound P S f g fun σ hprod ↦ by
    rw [card_permInlToInr_eq_card_permInrToInl]
    exact Finset.card_le_card (permInrToInl_subset_upperColSupport P S f g σ hprod)

/-- The degree of $f_{\mathbf{R}}(X)$ is at most the number of active upper-piggyback rows. -/
theorem natDegree_bpdDetPoly_le_upperRowSupport
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).natDegree ≤ (upperRowSupport S f g).card :=
  natDegree_bpdDetPoly_le_of_perm_bound P S f g fun σ hprod ↦ by
    rw [card_permInlToInr_eq_card_permInrToInl, card_permInrToInl_eq_card_symm_inl]
    exact Finset.card_le_card (permInlToInr_symm_subset_upperRowSupport P S f g σ hprod)

/-- Master support degree bound on $f_{\mathbf{R}}(X)$:
$\deg(f_{\mathbf{R}}) \le \min(\min(|S_U|, |C_U|), \min(|S_L|, |C_L|))$. -/
theorem natDegree_bpdDetPoly_le_supports
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).natDegree ≤
      min (min (upperRowSupport S f g).card (upperColSupport S f g).card)
          (min (lowerRowSupport S f g).card (lowerColSupport S f g).card) := by
  have h1 := natDegree_bpdDetPoly_le_upperRowSupport P S f g
  have h2 := natDegree_bpdDetPoly_le_upperColSupport P S f g
  have h3 := natDegree_bpdDetPoly_le_lowerRowSupport P S f g
  have h4 := natDegree_bpdDetPoly_le_lowerColSupport P S f g
  omega

end DegreeBounds

/-! ### 4. Lemma 4, Lemma 6, and Claim 5 -/

section Lemmas4And5

variable {E : Type*} [CommRing E] {k r t : ℕ}

/-- **Lemma 4 (`\label{le1}`, upper-triangular blocks)**: If all $2 \times 2$ blocks of
$\mathbf{R}$ are upper triangular ($\forall a \, b, S.\text{lowerPiggyback } (f a) (g b) =
\text{false}$), then $\deg(f_{\mathbf{R}}) = 0$ and $f_{\mathbf{R}}(X) = f_{\mathbf{R}}(0)$. -/
theorem natDegree_bpdDetPoly_eq_zero_of_forall_lower_false
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (hlower : ∀ a b, S.lowerPiggyback (f a) (g b) = false) :
    (bpdDetPoly P S f g).natDegree = 0 ∧
      bpdDetPoly P S f g = Polynomial.C ((bpdDetPoly P S f g).eval 0) := by
  have hempty : lowerRowSupport S f g = ∅ := by
    ext a
    simp [lowerRowSupport, hlower]
  have hdeg : (bpdDetPoly P S f g).natDegree = 0 := by
    have hle := natDegree_bpdDetPoly_le_lowerRowSupport P S f g
    rw [hempty, Finset.card_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C]

/-- **Lemma 4 (`\label{le1}`, lower-triangular blocks)**: If all $2 \times 2$ blocks of
$\mathbf{R}$ are lower triangular ($\forall a \, b, S.\text{upperPiggyback } (f a) (g b) =
\text{false}$), then $\deg(f_{\mathbf{R}}) = 0$ and $f_{\mathbf{R}}(X) = f_{\mathbf{R}}(0)$. -/
theorem natDegree_bpdDetPoly_eq_zero_of_forall_upper_false
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r)
    (hupper : ∀ a b, S.upperPiggyback (f a) (g b) = false) :
    (bpdDetPoly P S f g).natDegree = 0 ∧
      bpdDetPoly P S f g = Polynomial.C ((bpdDetPoly P S f g).eval 0) := by
  have hempty : upperRowSupport S f g = ∅ := by
    ext a
    simp [upperRowSupport, hupper]
  have hdeg : (bpdDetPoly P S f g).natDegree = 0 := by
    have hle := natDegree_bpdDetPoly_le_upperRowSupport P S f g
    rw [hempty, Finset.card_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C]

/-- In any `BPDSchedule k r`, no row of $\mathbf{R}$ can belong to both `upperRowSupport` and
`lowerRowSupport`. -/
theorem disjoint_upperRowSupport_lowerRowSupport
    (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Disjoint (upperRowSupport S f g) (lowerRowSupport S f g) := by
  rw [Finset.disjoint_left]
  intro a hu hl
  simp only [upperRowSupport, lowerRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    at hu hl
  rcases hu with ⟨b₁, hb₁⟩
  rcases hl with ⟨b₂, hb₂⟩
  exact S.not_upper_and_lower (f a) (g b₁) (g b₂) hb₁ hb₂

/-- The sum of the cardinalities of `upperRowSupport S f g` and `lowerRowSupport S f g` is at
most $t$. -/
theorem card_upperRowSupport_add_card_lowerRowSupport_le
    (S : BPDSchedule k r) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (upperRowSupport S f g).card + (lowerRowSupport S f g).card ≤ t := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_upperRowSupport_lowerRowSupport S f g)]
  simpa using (upperRowSupport S f g ∪ lowerRowSupport S f g).card_le_univ

/-- **Lemma 6 (`\label{ree}`, in terms of submatrix size $t$)**: For any $t \times t$ block
submatrix $\mathbf{R}$, $\deg(f_{\mathbf{R}}) \le \lfloor t / 2 \rfloor$. -/
theorem natDegree_bpdDetPoly_le_t_div_two
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t → Fin r) :
    (bpdDetPoly P S f g).natDegree ≤ t / 2 := by
  have h1 := natDegree_bpdDetPoly_le_upperRowSupport P S f g
  have h2 := natDegree_bpdDetPoly_le_lowerRowSupport P S f g
  have h3 := card_upperRowSupport_add_card_lowerRowSupport_le S f g
  omega

/-- **Lemma 6**: For any $t \times t$ square block submatrix $\mathbf{R}$ of
$\tilde{\mathbf{P}}$ with column embedding $g : \text{Fin } t \hookrightarrow \text{Fin } r$,
$\deg(f_{\mathbf{R}}) \le \lfloor r / 2 \rfloor$. -/
theorem natDegree_bpdDetPoly_le_div_two
    (P : Matrix (Fin k) (Fin r) E) (S : BPDSchedule k r)
    (f : Fin t → Fin k) (g : Fin t ↪ Fin r) :
    (bpdDetPoly P S f g).natDegree ≤ r / 2 := by
  have htr : t ≤ r := by
    have hcard := Fintype.card_le_of_injective g g.injective
    simpa using hcard
  have ht := natDegree_bpdDetPoly_le_t_div_two P S f g
  omega

/-- Cofactor rank-deficiency determinant lemma from the proof of Lemma 6: if a
matrix $D : \text{Matrix } (\text{Fin } m \oplus \text{Fin } h') (\text{Fin } n_1 \oplus
\text{Fin } n_2) E$ has a zero bottom-right $h' \times n_2$ block
($\mathbf{0}_{h' \times t}$) and $n_1 < h'$ (i.e. $t - h' < h'$), then any square reindexing of
$D$ has determinant $0$. -/
theorem det_lemma5Cofactor_eq_zero {m h' n₁ n₂ : ℕ}
    (D : Matrix (Fin m ⊕ Fin h') (Fin n₁ ⊕ Fin n₂) E)
    (e : (Fin m ⊕ Fin h') ≃ (Fin n₁ ⊕ Fin n₂))
    (hzero : ∀ (i : Fin h') (j : Fin n₂), D (Sum.inr i) (Sum.inr j) = 0)
    (hlt : n₁ < h') :
    (D.submatrix id e).det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ i : Fin h', ∃ j : Fin n₂, e (σ.symm (Sum.inr i)) = Sum.inr j := by
    by_contra hno
    push Not at hno
    have hleft : ∀ i : Fin h', ∃ j : Fin n₁, e (σ.symm (Sum.inr i)) = Sum.inl j := by
      intro i
      rcases h : e (σ.symm (Sum.inr i)) with j | j
      · exact ⟨j, rfl⟩
      · exact False.elim (hno i j h)
    choose fn hfn using hleft
    have hinj : Function.Injective fn := by
      intro i₁ i₂ h
      have h1 := (hfn i₁).trans (congrArg Sum.inl h)
      have h2 := h1.trans (hfn i₂).symm
      exact Sum.inr.inj (σ.symm.injective (e.injective h2))
    have hcard := Fintype.card_le_of_injective fn hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rcases hex with ⟨i, j, hij⟩
  have hprod : (∏ x : Fin m ⊕ Fin h', (D.submatrix id e) (σ x) x) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm (Sum.inr i))) ?_
    simp [Matrix.submatrix_apply, hij, hzero i j]
  rw [hprod, smul_zero]

/-- The $4 \times 4$ cofactor matrix $\mathbf{D}$ of the $\lambda^2$-term in the proof of Claim 5
(Section III.B):
$$\mathbf{D} = \begin{pmatrix} d_{0,0} & 0 & x & y \\ 0 & d_{1,1} & d_{1,2} & d_{1,3} \\
d_{2,0} & 0 & 0 & 0 \\ d_{3,0} & 0 & 0 & 0 \end{pmatrix}.$$ -/
def claim1CofactorMatrix (d00 x y d11 d12 d13 d20 d30 : E) : Matrix (Fin 4) (Fin 4) E :=
  ![![d00, 0, x, y],
    ![0, d11, d12, d13],
    ![d20, 0, 0, 0],
    ![d30, 0, 0, 0]]

/-- In `claim1CofactorMatrix`, the last two rows (rows 2 and 3) are linearly dependent
($d_{3,0} \cdot \text{row}_2 = d_{2,0} \cdot \text{row}_3$) and $\det(\mathbf{D}) = 0$. -/
theorem det_claim1CofactorMatrix_eq_zero (d00 x y d11 d12 d13 d20 d30 : E) :
    d30 • (claim1CofactorMatrix d00 x y d11 d12 d13 d20 d30) 2 =
      d20 • (claim1CofactorMatrix d00 x y d11 d12 d13 d20 d30) 3 ∧
    (claim1CofactorMatrix d00 x y d11 d12 d13 d20 d30).det = 0 := by
  constructor
  · ext j
    fin_cases j <;> simp [claim1CofactorMatrix, mul_comm]
  · rw [Matrix.det_succ_row _ 2, Fin.sum_univ_four]
    have hminor :
        ((claim1CofactorMatrix d00 x y d11 d12 d13 d20 d30).submatrix
          (2 : Fin 4).succAbove Fin.succ).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero 2 fun k ↦ ?_
      fin_cases k <;> rfl
    have h1 : claim1CofactorMatrix d00 x y d11 d12 d13 d20 d30 2 1 = 0 := rfl
    have h2 : claim1CofactorMatrix d00 x y d11 d12 d13 d20 d30 2 2 = 0 := rfl
    have h3 : claim1CofactorMatrix d00 x y d11 d12 d13 d20 d30 2 3 = 0 := rfl
    simp [hminor, h1, h2, h3]

/-- **Claim 5 (Section III.B, degree bound)**: In Example 2 (`\label{ex1}`, $k = 6, r = 3$,
`canonicalBPDSchedule 6 3`), for every square block submatrix $\mathbf{R}$ of $\tilde{\mathbf{P}}$,
$\deg(f_{\mathbf{R}}) \le 1$. -/
theorem natDegree_bpdDetPoly_example_9_6_le_one
    (P : Matrix (Fin 6) (Fin 3) E) (f : Fin t → Fin 6) (g : Fin t ↪ Fin 3) :
    (bpdDetPoly P (canonicalBPDSchedule 6 3) f g).natDegree ≤ 1 :=
  natDegree_bpdDetPoly_le_div_two P (canonicalBPDSchedule 6 3) f g

end Lemmas4And5

/-! ### 5. Theorem 2: The $(n, k; 2)$ BPD code is MDS -/

section Theorem2

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {k r t : ℕ}

/-- When $\deg(f_{\mathbf{R}}) \le 1$ (as in $r \le 3$, including Example 2) and
$\lambda \in F \setminus E$, every square block submatrix $\mathbf{R}(\lambda)$ has nonzero
determinant. -/
theorem bpdBlockSubmatrix_det_ne_zero_of_notMem_range
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) {lam : F} (hlam : lam ∉ Set.range (algebraMap E F))
    (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r)
    (hdeg : (bpdDetPoly P S f g).natDegree ≤ 1) :
    (bpdBlockSubmatrix (P.map (algebraMap E F)) S lam f g).det ≠ 0 := by
  rw [← aeval_bpdDetPoly]
  let p := bpdDetPoly P S f g
  have hp0 : p.eval 0 ≠ 0 := bpdDetPoly_eval_zero_ne_zero hP S f g
  have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have hp0_eq : p.eval 0 = p.coeff 0 := by
    conv_lhs => rw [hp_eq]
    simp
  intro haeval
  change Polynomial.aeval lam p = 0 at haeval
  rw [hp_eq] at haeval
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at haeval
  by_cases hc1 : p.coeff 1 = 0
  · rw [hc1, map_zero, zero_mul, zero_add] at haeval
    have hc0 : p.coeff 0 = 0 := (map_eq_zero (algebraMap E F)).mp haeval
    exact hp0 (hp0_eq.trans hc0)
  · apply hlam
    refine ⟨-(p.coeff 1)⁻¹ * p.coeff 0, ?_⟩
    have hφ1 : algebraMap E F (p.coeff 1) ≠ 0 := (map_ne_zero (algebraMap E F)).mpr hc1
    have h1 : algebraMap E F (p.coeff 1) * lam = -algebraMap E F (p.coeff 0) :=
      eq_neg_of_add_eq_zero_left haeval
    rw [map_mul, map_neg, map_inv₀]
    calc
      -(algebraMap E F (p.coeff 1))⁻¹ * algebraMap E F (p.coeff 0)
        = (algebraMap E F (p.coeff 1))⁻¹ * (-algebraMap E F (p.coeff 0)) := by ring
      _ = (algebraMap E F (p.coeff 1))⁻¹ * (algebraMap E F (p.coeff 1) * lam) := by rw [← h1]
      _ = lam := inv_mul_cancel_left₀ hφ1 lam

/-- Whenever $r \le 3$, $P \in E^{k \times r}$ is totally nonsingular, and
$\lambda \in F \setminus E$, the $(n, k; 2)$ BPD code `bpdArrayCode (P.map (algebraMap E F)) S lam`
is an $(n, k)$ MDS array code (covering Claim 5 and Section IV for $2 \le r \le 3$). -/
theorem isMDSArrayCode_bpdArrayCode_of_le_three_of_notMem_range
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) (hr : r ≤ 3) {lam : F} (hlam : lam ∉ Set.range (algebraMap E F)) :
    TauCeti.IsMDSArrayCode (bpdArrayCode (P.map (algebraMap E F)) S lam) k := by
  rw [isMDSArrayCode_bpdArrayCode_iff_forall_blockSubmatrix_det_ne_zero]
  intro t f g
  refine bpdBlockSubmatrix_det_ne_zero_of_notMem_range hP S hlam f g ?_
  have hle := natDegree_bpdDetPoly_le_div_two P S f g
  omega

/-- **Claim 5 (Section III.B)**: In Example 2 (`\label{ex1}`, $k = 6, r = 3$), for any totally
nonsingular base matrix $P \in E^{6 \times 3}$ and any $\lambda \in F \setminus E$, the $(9, 6; 2)$
BPD code is an $(9, 6)$ MDS array code. -/
theorem isMDSArrayCode_example_9_6
    {P : Matrix (Fin 6) (Fin 3) E} (hP : P.IsTotallyNonsingular)
    {lam : F} (hlam : lam ∉ Set.range (algebraMap E F)) :
    TauCeti.IsMDSArrayCode
      (bpdArrayCode (P.map (algebraMap E F)) (canonicalBPDSchedule 6 3) lam) 6 :=
  isMDSArrayCode_bpdArrayCode_of_le_three_of_notMem_range hP
    (canonicalBPDSchedule 6 3) (by decide) hlam

/-- If $P \in E^{k \times r}$ is totally nonsingular and $\lambda \in F$ satisfies
$\deg(\text{minpoly}_E(\lambda)) \ge \lfloor r / 2 \rfloor + 1$, then every $t \times t$
square block submatrix $\mathbf{R}(\lambda)$ of $\tilde{\mathbf{P}}(\lambda)$ has nonzero
determinant. -/
theorem bpdBlockSubmatrix_det_ne_zero_of_le_natDegree_minpoly
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) {lam : F}
    (hdeg : r / 2 + 1 ≤ (minpoly E lam).natDegree)
    (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r) :
    (bpdBlockSubmatrix (P.map (algebraMap E F)) S lam f g).det ≠ 0 := by
  rw [← aeval_bpdDetPoly]
  intro haeval
  have hdvd : minpoly E lam ∣ bpdDetPoly P S f g := minpoly.dvd E lam haeval
  have hne : bpdDetPoly P S f g ≠ 0 := bpdDetPoly_ne_zero hP S f g
  have hle1 : (minpoly E lam).natDegree ≤ (bpdDetPoly P S f g).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  have hle2 : (bpdDetPoly P S f g).natDegree ≤ r / 2 :=
    natDegree_bpdDetPoly_le_div_two P S f g
  omega

/-- **Theorem 2**: If $P \in E^{k \times r}$ is totally nonsingular and
$\lambda \in F$ satisfies $\deg(\text{minpoly}_E(\lambda)) \ge \lfloor r / 2 \rfloor + 1$, then
the $(n, k; 2)$ BPD array code `bpdArrayCode (P.map (algebraMap E F)) S lam` is an $(n, k)$ MDS
array code over $F$. -/
theorem isMDSArrayCode_bpdArrayCode
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) {lam : F}
    (hdeg : r / 2 + 1 ≤ (minpoly E lam).natDegree) :
    TauCeti.IsMDSArrayCode (bpdArrayCode (P.map (algebraMap E F)) S lam) k := by
  rw [isMDSArrayCode_bpdArrayCode_iff_forall_blockSubmatrix_det_ne_zero]
  intro t f g
  exact bpdBlockSubmatrix_det_ne_zero_of_le_natDegree_minpoly hP S hdeg f g

/-- **Theorem 2 (`\label{th1}`, Construction 1 specialization)**: For the canonical balanced
schedule `canonicalBPDSchedule k r` of Construction 1 and $\lambda \in F$ with
$\deg(\text{minpoly}_E(\lambda)) = \lfloor r / 2 \rfloor + 1$, the $(n, k; 2)$ BPD code is an
$(n, k)$ MDS array code over $F$. -/
theorem isMDSArrayCode_canonicalBpdArrayCode
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    {lam : F} (hdeg : (minpoly E lam).natDegree = r / 2 + 1) :
    TauCeti.IsMDSArrayCode
      (bpdArrayCode (P.map (algebraMap E F)) (canonicalBPDSchedule k r) lam) k :=
  isMDSArrayCode_bpdArrayCode hP (canonicalBPDSchedule k r) (by omega)

/-- **Theorem 2 (`\label{th1}`, Construction 1 field-extension form)**: If
$[\mathbb{F}_q : \mathbb{E}] = \lfloor r / 2 \rfloor + 1$ and $\lambda \in \mathbb{F}_q$
satisfies $\mathbb{E}(\lambda) = \mathbb{F}_q$, then
$\deg(\text{minpoly}_{\mathbb{E}}(\lambda)) = \lfloor r / 2 \rfloor + 1$ and the $(n, k; 2)$
Construction 1 BPD code is an $(n, k)$ MDS array code over $\mathbb{F}_q$. -/
theorem isMDSArrayCode_canonicalBpdArrayCode_of_adjoin_eq_top
    [FiniteDimensional E F] {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    {lam : F} (hfinrank : Module.finrank E F = r / 2 + 1)
    (hadjoin : IntermediateField.adjoin E ({lam} : Set F) = ⊤) :
    TauCeti.IsMDSArrayCode
      (bpdArrayCode (P.map (algebraMap E F)) (canonicalBPDSchedule k r) lam) k := by
  have hint : IsIntegral E lam := Algebra.IsIntegral.isIntegral lam
  have hdeg : (minpoly E lam).natDegree = r / 2 + 1 := by
    rw [← IntermediateField.adjoin.finrank hint, hadjoin, IntermediateField.finrank_top',
      hfinrank]
  exact isMDSArrayCode_canonicalBpdArrayCode hP hdeg

/-- **Explicit Construction 1 + Theorem 2 existence over finite fields**: whenever $1 \le r$ and
$k + r - 1 \le |E|$ (i.e. $|E| \ge n - 1$), there exists an explicit totally nonsingular extended
Cauchy matrix $P \in E^{k \times r}$ such that for any $\lambda \in F$ with
$\deg(\text{minpoly}_E(\lambda)) \ge \lfloor r / 2 \rfloor + 1$, the resulting $(n, k; 2)$ BPD
array code is an $(n, k)$ MDS array code over $F$. -/
theorem exists_isMDSArrayCode_bpdArrayCode_of_le_natCard [Finite E]
    (hr : 1 ≤ r) (hcard : k + r - 1 ≤ Nat.card E)
    (S : BPDSchedule k r) {lam : F}
    (hdeg : r / 2 + 1 ≤ (minpoly E lam).natDegree) :
    ∃ P : Matrix (Fin k) (Fin r) E,
      P.IsTotallyNonsingular ∧
        TauCeti.IsMDSArrayCode (bpdArrayCode (P.map (algebraMap E F)) S lam) k := by
  obtain ⟨P, hP⟩ := Matrix.exists_isTotallyNonsingular_of_le_natCard hr hcard
  exact ⟨P, hP, isMDSArrayCode_bpdArrayCode hP S hdeg⟩

/-- **Lemma 4 (`\label{le1}`, full statement for upper-triangular blocks)**: If all $2 \times 2$
blocks of $\mathbf{R}$ are upper triangular (`∀ a b, S.lowerPiggyback (f a) (g b) = false`), then
for any totally nonsingular $P$ and any $\lambda \in F$, $\deg(f_{\mathbf{R}}) = 0$,
$f_{\mathbf{R}}(\lambda) = f_{\mathbf{R}}(0)$, and $f_{\mathbf{R}}(\lambda) \ne 0$. -/
theorem lemma4_of_forall_lower_false
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) (lam : F) (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r)
    (hlower : ∀ a b, S.lowerPiggyback (f a) (g b) = false) :
    (bpdDetPoly P S f g).natDegree = 0 ∧
      Polynomial.aeval lam (bpdDetPoly P S f g) =
        algebraMap E F ((bpdDetPoly P S f g).eval 0) ∧
      Polynomial.aeval lam (bpdDetPoly P S f g) ≠ 0 := by
  obtain ⟨hdeg, hC⟩ := natDegree_bpdDetPoly_eq_zero_of_forall_lower_false P S f g hlower
  have heval :
      Polynomial.aeval lam (bpdDetPoly P S f g) =
        algebraMap E F ((bpdDetPoly P S f g).eval 0) := by
    conv_lhs => rw [hC]
    simp
  refine ⟨hdeg, heval, ?_⟩
  rw [heval]
  exact (map_ne_zero (algebraMap E F)).mpr (bpdDetPoly_eval_zero_ne_zero hP S f g)

/-- **Lemma 4 (`\label{le1}`, full statement for lower-triangular blocks)**: If all $2 \times 2$
blocks of $\mathbf{R}$ are lower triangular (`∀ a b, S.upperPiggyback (f a) (g b) = false`), then
for any totally nonsingular $P$ and any $\lambda \in F$, $\deg(f_{\mathbf{R}}) = 0$,
$f_{\mathbf{R}}(\lambda) = f_{\mathbf{R}}(0)$, and $f_{\mathbf{R}}(\lambda) \ne 0$. -/
theorem lemma4_of_forall_upper_false
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) (lam : F) (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r)
    (hupper : ∀ a b, S.upperPiggyback (f a) (g b) = false) :
    (bpdDetPoly P S f g).natDegree = 0 ∧
      Polynomial.aeval lam (bpdDetPoly P S f g) =
        algebraMap E F ((bpdDetPoly P S f g).eval 0) ∧
      Polynomial.aeval lam (bpdDetPoly P S f g) ≠ 0 := by
  obtain ⟨hdeg, hC⟩ := natDegree_bpdDetPoly_eq_zero_of_forall_upper_false P S f g hupper
  have heval :
      Polynomial.aeval lam (bpdDetPoly P S f g) =
        algebraMap E F ((bpdDetPoly P S f g).eval 0) := by
    conv_lhs => rw [hC]
    simp
  refine ⟨hdeg, heval, ?_⟩
  rw [heval]
  exact (map_ne_zero (algebraMap E F)).mpr (bpdDetPoly_eval_zero_ne_zero hP S f g)

/-- **Lemma 4 (`\label{le1}`, combined statement)**: If all non-diagonal $2 \times 2$ block entries
of $\mathbf{R}$ are upper triangular or all are lower triangular, then for any totally nonsingular
$P$ and any $\lambda \in F$, $f_{\mathbf{R}}(\lambda) \ne 0$, $\deg(f_{\mathbf{R}}) = 0$, and
$f_{\mathbf{R}}(\lambda) = f_{\mathbf{R}}(0)$. -/
theorem lemma4_triangular_blocks
    {P : Matrix (Fin k) (Fin r) E} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) (lam : F) (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r)
    (htri : (∀ a b, S.lowerPiggyback (f a) (g b) = false) ∨
      (∀ a b, S.upperPiggyback (f a) (g b) = false)) :
    (bpdDetPoly P S f g).natDegree = 0 ∧
      Polynomial.aeval lam (bpdDetPoly P S f g) =
        algebraMap E F ((bpdDetPoly P S f g).eval 0) ∧
      Polynomial.aeval lam (bpdDetPoly P S f g) ≠ 0 := by
  rcases htri with hlower | hupper
  · exact lemma4_of_forall_lower_false hP S lam f g hlower
  · exact lemma4_of_forall_upper_false hP S lam f g hupper

end Theorem2

/-! ### 6. Literal-Reading Discrepancy Counterexamples -/

section LiteralReadingDiscrepancy

/-- The $2 \times 2$ block submatrix polynomial on rows $\{0, 1\}$ and parity columns $\{1, 2\}$
of a $(9, 6; 2)$ code when Construction 1 (`bidirectional_piggybacking_design.tex:254`) is read
literally with lower piggybacks on $\{b_1, \dots, b_{\alpha_2}\}$ instead of
$\{b_{\alpha_1 + 1}, \dots, b_k\}$: both upper and lower piggybacks land on $(0, 1)$ and $(1, 2)$,
yielding the $4 \times 4$ matrix with $2 \times 2$ blocks
$\begin{pmatrix} p_{0,1} & 1 \\ X & p_{0,1} \end{pmatrix}$,
$\begin{pmatrix} p_{0,2} & 0 \\ 0 & p_{0,2} \end{pmatrix}$,
$\begin{pmatrix} p_{1,1} & 0 \\ 0 & p_{1,1} \end{pmatrix}$,
$\begin{pmatrix} p_{1,2} & 1 \\ X & p_{1,2} \end{pmatrix}$. -/
noncomputable def literalConstruction1BlockSubmatrix {E : Type*} [CommRing E]
    (P : Matrix (Fin 6) (Fin 3) E) : Matrix (Fin 4) (Fin 4) E[X] :=
  let a := Polynomial.C (P 0 1)
  let b := Polynomial.C (P 0 2)
  let c := Polynomial.C (P 1 1)
  let d := Polynomial.C (P 1 2)
  ![![a, 1, b, 0],
    ![Polynomial.X, a, 0, b],
    ![c, 0, d, 1],
    ![0, c, Polynomial.X, d]]

/-- **Literal-Reading Discrepancy (Construction 1,
`bidirectional_piggybacking_design.tex:254`)**:
Under the literal index set $\{b_1, \dots, b_{\alpha_2}\}$ printed in Construction 1 (instead of
$\{b_{\alpha_1 + 1}, \dots, b_k\}$ from Section II.A line 180, Figure 1, Figure 2, and Example 2),
for $k = 6, r = 3$ and any base matrix $P \in E^{6 \times 3}$ over any field $E$, the $2 \times 2$
block submatrix on rows $\{0, 1\}$ and columns $\{1, 2\}$ has determinant polynomial
$X^2 - (p_{0,1}^2 + 2 p_{0,2} p_{1,1} + p_{1,2}^2) X + (p_{0,1} p_{1,2} - p_{0,2} p_{1,1})^2$
of exact degree $2 > \lfloor 3 / 2 \rfloor = 1$, contradicting Claim 5 and Lemma 6. Moreover, the
standing hypotheses are jointly inhabited (e.g., there exists a totally nonsingular
$P \in (\mathbb{F}_{11})^{6 \times 3}$). -/
theorem literal_construction1_degree_two_counterexample {E : Type*} [Field E]
    (P : Matrix (Fin 6) (Fin 3) E) :
    (literalConstruction1BlockSubmatrix P).det =
      Polynomial.X ^ 2 -
        Polynomial.C (P 0 1 ^ 2 + 2 * P 0 2 * P 1 1 + P 1 2 ^ 2) * Polynomial.X +
        Polynomial.C ((P 0 1 * P 1 2 - P 0 2 * P 1 1) ^ 2) ∧
    (literalConstruction1BlockSubmatrix P).det.natDegree = 2 ∧
    3 / 2 < (literalConstruction1BlockSubmatrix P).det.natDegree := by
  have hdet :
      (literalConstruction1BlockSubmatrix P).det =
        Polynomial.X ^ 2 -
          Polynomial.C (P 0 1 ^ 2 + 2 * P 0 2 * P 1 1 + P 1 2 ^ 2) * Polynomial.X +
          Polynomial.C ((P 0 1 * P 1 2 - P 0 2 * P 1 1) ^ 2) := by
    have hs : ∀ (p : Fin 4) (j : Fin 3),
        p.succAbove j = if j.1 < p.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩ := by
      intro p j
      fin_cases p <;> fin_cases j <;> decide
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix, Matrix.of_apply, hs,
      literalConstruction1BlockSubmatrix]
    simp [Fin.succ, map_ofNat]
    ring
  have hdeg : (literalConstruction1BlockSubmatrix P).det.natDegree = 2 := by
    rw [hdet]
    set c₁ : E := P 0 1 ^ 2 + 2 * P 0 2 * P 1 1 + P 1 2 ^ 2
    set c₀ : E := (P 0 1 * P 1 2 - P 0 2 * P 1 1) ^ 2
    have hcoeff2 :
        (Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).coeff 2 = 1 := by
      simp [Polynomial.coeff_X_pow]
    have hle :
        (Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_X_pow_le 2
        · exact Polynomial.natDegree_mul_le.trans (by simp)
      · simp
    have hge :
        2 ≤ (Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hcoeff2]
      exact one_ne_zero
    omega
  exact ⟨hdet, hdeg, by omega⟩

/-- Standing-hypothesis non-vacuity witness for `literal_construction1_degree_two_counterexample`:
there exists a totally nonsingular $6 \times 3$ matrix over $\mathbb{F}_{11}$ (satisfying
$|\mathbb{F}_{11}| = 11 \ge 9 - 1 = 8$) whose literal Construction 1 submatrix polynomial has
degree $2 > \lfloor 3 / 2 \rfloor$. -/
theorem literal_construction1_counterexample_nonvacuous :
    ∃ P : Matrix (Fin 6) (Fin 3) (ZMod 11),
      P.IsTotallyNonsingular ∧
      (literalConstruction1BlockSubmatrix P).det.natDegree = 2 ∧
      3 / 2 < (literalConstruction1BlockSubmatrix P).det.natDegree := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcard : 6 + 3 - 1 ≤ Nat.card (ZMod 11) := by
    rw [Nat.card_zmod]
    decide
  obtain ⟨P, hP⟩ :=
    Matrix.exists_isTotallyNonsingular_of_le_natCard (F := ZMod 11) (by decide) hcard
  obtain ⟨-, hdeg, hgt⟩ := literal_construction1_degree_two_counterexample P
  exact ⟨P, hP, hdeg, hgt⟩

/-- **Literal-Reading Discrepancy (Lemma 4,
`bidirectional_piggybacking_design.tex:378`)**:
Lemma 4 literally states *"If all non-diagonal $2 \times 2$ block entries of $\mathbf{R}$ are
upper triangular matrices or lower triangular matrices..."*, whereas its proof requires **all**
$2 \times 2$ block entries of $\mathbf{R}$ (including diagonal blocks) to be upper triangular or
all to be lower triangular (`lemma4_triangular_blocks`). For $k = 4, r = 3$ under
`canonicalBPDSchedule 4 3`, taking rows `f = ![0, 3]` and columns `g = ![1, 2]` makes both
off-diagonal $2 \times 2$ block entries $(0, 1)$ and $(1, 0)$ scalar-diagonal (no upper or lower
piggybacks, hence both upper and lower triangular), while block $(0, 0)$ has an upper piggyback
and block $(1, 1)$ has a lower piggyback. Consequently,
$f_{\mathbf{R}}(X) = (p_{0,1} p_{3,2} - p_{0,2} p_{3,1})^2 - p_{3,1} p_{0,2} X$, so for any
totally nonsingular $P \in E^{4 \times 3}$ over a field $E$, $\deg(f_{\mathbf{R}}) = 1 \ne 0$
and $\det(\mathbf{R}(\lambda)) = 0$ at
$\lambda = (p_{0,1} p_{3,2} - p_{0,2} p_{3,1})^2 (p_{3,1} p_{0,2})^{-1}$. -/
theorem lemma4_literal_off_diagonal_counterexample {E : Type*} [Field E]
    {P : Matrix (Fin 4) (Fin 3) E} (hP : P.IsTotallyNonsingular) :
    let f : Fin 2 ↪ Fin 4 := ⟨![0, 3], by decide⟩
    let g : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
    let lam : E := (P 0 1 * P 3 2 - P 0 2 * P 3 1) ^ 2 * (P 3 1 * P 0 2)⁻¹
    (∀ a b : Fin 2, a ≠ b →
      (canonicalBPDSchedule 4 3).lowerPiggyback (f a) (g b) = false ∧
      (canonicalBPDSchedule 4 3).upperPiggyback (f a) (g b) = false) ∧
    bpdDetPoly P (canonicalBPDSchedule 4 3) f g =
      Polynomial.C ((P 0 1 * P 3 2 - P 0 2 * P 3 1) ^ 2) -
        Polynomial.C (P 3 1 * P 0 2) * Polynomial.X ∧
    (bpdDetPoly P (canonicalBPDSchedule 4 3) f g).natDegree = 1 ∧
    (bpdBlockSubmatrix P (canonicalBPDSchedule 4 3) lam f g).det = 0 := by
  dsimp only
  set f : Fin 2 ↪ Fin 4 := ⟨![0, 3], by decide⟩
  set g : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
  have hoff :
      ∀ a b : Fin 2, a ≠ b →
        (canonicalBPDSchedule 4 3).lowerPiggyback (f a) (g b) = false ∧
        (canonicalBPDSchedule 4 3).upperPiggyback (f a) (g b) = false := by
    decide
  have hdet :
      bpdDetPoly P (canonicalBPDSchedule 4 3) f g =
        Polynomial.C ((P 0 1 * P 3 2 - P 0 2 * P 3 1) ^ 2) -
          Polynomial.C (P 3 1 * P 0 2) * Polynomial.X := by
    let p01 : E[X] := Polynomial.C (P 0 1)
    let p02 : E[X] := Polynomial.C (P 0 2)
    let p31 : E[X] := Polynomial.C (P 3 1)
    let p32 : E[X] := Polynomial.C (P 3 2)
    let M4 : Matrix (Fin 4) (Fin 4) E[X] :=
      ![![p01, p02, 1, 0],
        ![p31, p32, 0, 0],
        ![0, 0, p01, p02],
        ![0, Polynomial.X, p31, p32]]
    have hsymm0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := by decide
    have hsymm1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := by decide
    have hsymm2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := by decide
    have hsymm3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := by decide
    have hu :
        ∀ a b : Fin 2,
          (canonicalBPDSchedule 4 3).upperPiggyback (f a) (g b) = decide (a = 0 ∧ b = 0) := by
      decide
    have hl :
        ∀ a b : Fin 2,
          (canonicalBPDSchedule 4 3).lowerPiggyback (f a) (g b) = decide (a = 1 ∧ b = 1) := by
      decide
    have hU :
        upperIndicatorSubmatrix (canonicalBPDSchedule 4 3) f g =
          Matrix.of fun a b : Fin 2 ↦ if decide (a = 0 ∧ b = 0) then (1 : E) else 0 := by
      ext a b
      simp only [upperIndicatorSubmatrix, Matrix.of_apply, hu]
    have hL :
        lowerIndicatorSubmatrix (canonicalBPDSchedule 4 3) f g =
          Matrix.of fun a b : Fin 2 ↦ if decide (a = 1 ∧ b = 1) then (1 : E) else 0 := by
      ext a b
      simp only [lowerIndicatorSubmatrix, Matrix.of_apply, hl]
    have hM4 :
        (Matrix.fromBlocks
          ((baseSubmatrix P f g).map Polynomial.C)
          ((upperIndicatorSubmatrix (canonicalBPDSchedule 4 3) f g).map Polynomial.C)
          ((lowerIndicatorSubmatrix (canonicalBPDSchedule 4 3) f g).map
            fun c ↦ Polynomial.C c * Polynomial.X)
          ((baseSubmatrix P f g).map Polynomial.C)).submatrix
            (finSumFinEquiv (m := 2) (n := 2)).symm
            (finSumFinEquiv (m := 2) (n := 2)).symm = M4 := by
      rw [hU, hL]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [M4, p01, p02, p31, p32, baseSubmatrix, Matrix.map, f, g,
          hsymm0, hsymm1, hsymm2, hsymm3]
    have hs : ∀ (p : Fin 4) (j : Fin 3),
        p.succAbove j = if j.1 < p.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩ := by
      intro p j
      fin_cases p <;> fin_cases j <;> decide
    rw [bpdDetPoly_eq_det_fromBlocks,
      ← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 2) (n := 2)).symm, hM4]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix, Matrix.of_apply, hs, M4,
      p01, p02, p31, p32]
    simp [Fin.succ]
    ring
  have hdeg : (bpdDetPoly P (canonicalBPDSchedule 4 3) f g).natDegree = 1 := by
    rw [hdet]
    set c₀ : E := (P 0 1 * P 3 2 - P 0 2 * P 3 1) ^ 2
    set c₁ : E := P 3 1 * P 0 2
    have hc₁ : c₁ ≠ 0 := mul_ne_zero (hP.entry_ne_zero 3 1) (hP.entry_ne_zero 0 2)
    have hle : (Polynomial.C c₀ - Polynomial.C c₁ * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hge : 1 ≤ (Polynomial.C c₀ - Polynomial.C c₁ * Polynomial.X).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [hc₁]
    omega
  have hdet0 :
      (bpdBlockSubmatrix P (canonicalBPDSchedule 4 3)
        ((P 0 1 * P 3 2 - P 0 2 * P 3 1) ^ 2 * (P 3 1 * P 0 2)⁻¹) f g).det = 0 := by
    rw [← eval_bpdDetPoly, hdet]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    have hc₁ : P 3 1 * P 0 2 ≠ 0 :=
      mul_ne_zero (hP.entry_ne_zero 3 1) (hP.entry_ne_zero 0 2)
    rw [mul_left_comm, mul_inv_cancel₀ hc₁, mul_one, sub_self]
  exact ⟨hoff, hdet, hdeg, hdet0⟩

/-- Standing-hypothesis non-vacuity witness for
`lemma4_literal_off_diagonal_counterexample`: there exists a totally nonsingular $4 \times 3$
matrix over $\mathbb{F}_7$ (satisfying $|\mathbb{F}_7| = 7 \ge 4 + 3 - 1 = 6$) whose
submatrix on rows `![0, 3]` and columns `![1, 2]` has scalar-diagonal off-diagonal blocks,
determinant polynomial degree $1$, and vanishing determinant at
$\lambda = (p_{0,1} p_{3,2} - p_{0,2} p_{3,1})^2 (p_{3,1} p_{0,2})^{-1}$. -/
theorem lemma4_literal_off_diagonal_counterexample_nonvacuous :
    ∃ P : Matrix (Fin 4) (Fin 3) (ZMod 7),
      P.IsTotallyNonsingular ∧
      let f : Fin 2 ↪ Fin 4 := ⟨![0, 3], by decide⟩
      let g : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
      let lam : ZMod 7 := (P 0 1 * P 3 2 - P 0 2 * P 3 1) ^ 2 * (P 3 1 * P 0 2)⁻¹
      (∀ a b : Fin 2, a ≠ b →
        (canonicalBPDSchedule 4 3).lowerPiggyback (f a) (g b) = false ∧
        (canonicalBPDSchedule 4 3).upperPiggyback (f a) (g b) = false) ∧
      (bpdDetPoly P (canonicalBPDSchedule 4 3) f g).natDegree = 1 ∧
      (bpdBlockSubmatrix P (canonicalBPDSchedule 4 3) lam f g).det = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : 4 + 3 - 1 ≤ Nat.card (ZMod 7) := by
    rw [Nat.card_zmod]
    decide
  obtain ⟨P, hP⟩ :=
    Matrix.exists_isTotallyNonsingular_of_le_natCard (F := ZMod 7) (by decide) hcard
  obtain ⟨hoff, -, hdeg, hdet0⟩ := lemma4_literal_off_diagonal_counterexample hP
  exact ⟨P, hP, hoff, hdeg, hdet0⟩

end LiteralReadingDiscrepancy

end Papers.arxiv_2502_07368
