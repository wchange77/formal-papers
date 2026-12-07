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

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.MDSArrayGenerator
public import PaperLib.InformationTheory.Coding.StreamingCode.Superregular

/-!
# Bidirectional Piggybacking Design Framework and Explicit Generator Matrices

This module formalizes the core definitions and constructions from Section II.A and Section III.A
of Ke Wang, *"Bidirectional Piggybacking Design for Systematic Nodes with Sub-Packetization
$l=2$"* (`arXiv:2502.07368v1`):

* Partition parameters $\alpha_1 = \lfloor k/2 \rfloor$, $\alpha_2 = \lceil k/2 \rceil$, and the
  quotient-remainder decompositions $\alpha_1 = (r - 1) u_1 + v_1$ and
  $\alpha_2 = (r - 1) u_2 + v_2$.
* The balanced partition function `evenPartIndex` dividing $\alpha$ symbols into $m = r - 1$
  parts of sizes $u = \lfloor \alpha / m \rfloor$ (the first $m - v$ parts) and $u + 1$ (the
  remaining $v$ parts).
* Bidirectional piggybacking schedules (`BPDSchedule k r`) and the canonical balanced schedule
  (`canonicalBPDSchedule k r`) of Section II.A and Construction 1, including its specialization to
  the uniform divisibility case $2 \mid k \land (r - 1) \mid (k / 2)$ of Equation (4) (`\eqref{c1}`)
  and the $(9, 6; 2)$ example of Figure 2 and Equation (5) (`\eqref{c2}`).
* The $2 \times 2$ block entries $\tilde{\mathbf{P}}_{i,j}(\lambda)$ (`bpdBlock`), the
  $2k \times 2r$ block parity matrix $\tilde{\mathbf{P}}(\lambda)$ (`bpdParityMatrix`), the
  $2k \times 2(k+r)$ systematic generator matrix $\tilde{\mathbf{G}}(\lambda) =
  (\mathbf{I}_{2k} \mid \tilde{\mathbf{P}}(\lambda))$ (`bpdGeneratorMatrix`, Equation (3)), and
  the resulting linear array code `bpdArrayCode P S λ : TauCeti.LinearArrayCode F (Fin (k + r))
  (Fin 2)`.
* The fundamental equivalence (`isMDSArrayCode_bpdArrayCode_iff_forall_blockSubmatrix_det_ne_zero`)
  stating that `bpdArrayCode P S λ` is an $(n, k)$ MDS array code (`TauCeti.IsMDSArrayCode`) if
  and only if every $t \times t$ square block submatrix $\mathbf{R}$ of
  $\tilde{\mathbf{P}}(\lambda)$ has nonzero determinant.
-/

@[expose] public section

open scoped Matrix

namespace Matrix
export PaperLib.Matrix (IsTotallyNonsingular exists_isTotallyNonsingular_of_le_natCard)
end Matrix

namespace Papers.arxiv_2502_07368

/-! ### 1. Partition parameters and even partitioning -/

/-- Size of the first systematic node group $\alpha_1 = \lfloor k / 2 \rfloor$. -/
def alpha1 (k : ℕ) : ℕ := k / 2

/-- Size of the second systematic node group $\alpha_2 = \lceil k / 2 \rceil = (k + 1) / 2$. -/
def alpha2 (k : ℕ) : ℕ := (k + 1) / 2

@[simp]
theorem alpha1_add_alpha2 (k : ℕ) : alpha1 k + alpha2 k = k := by
  unfold alpha1 alpha2
  omega

theorem alpha2_eq_sub_alpha1 (k : ℕ) : alpha2 k = k - alpha1 k := by
  have h := alpha1_add_alpha2 k
  omega

theorem alpha1_le (k : ℕ) : alpha1 k ≤ k := Nat.div_le_self k 2

theorem alpha2_le (k : ℕ) : alpha2 k ≤ k := by
  have h := alpha1_add_alpha2 k
  omega

/-- Base part size $u_1 = \lfloor \alpha_1 / (r - 1) \rfloor$ for the first $\alpha_1$ nodes. -/
def u1 (k r : ℕ) : ℕ := alpha1 k / (r - 1)

theorem u1_def (k r : ℕ) : u1 k r = alpha1 k / (r - 1) := rfl

/-- Remainder $v_1 = \alpha_1 \bmod (r - 1)$ for the first $\alpha_1$ nodes. -/
def v1 (k r : ℕ) : ℕ := alpha1 k % (r - 1)

theorem v1_def (k r : ℕ) : v1 k r = alpha1 k % (r - 1) := rfl

/-- Base part size $u_2 = \lfloor \alpha_2 / (r - 1) \rfloor$ for the last $\alpha_2$ nodes. -/
def u2 (k r : ℕ) : ℕ := alpha2 k / (r - 1)

theorem u2_def (k r : ℕ) : u2 k r = alpha2 k / (r - 1) := rfl

/-- Remainder $v_2 = \alpha_2 \bmod (r - 1)$ for the last $\alpha_2$ nodes. -/
def v2 (k r : ℕ) : ℕ := alpha2 k % (r - 1)

theorem v2_def (k r : ℕ) : v2 k r = alpha2 k % (r - 1) := rfl

theorem alpha1_eq_mul_add (k r : ℕ) :
    alpha1 k = (r - 1) * u1 k r + v1 k r := by
  unfold u1 v1
  exact (Nat.div_add_mod (alpha1 k) (r - 1)).symm

theorem alpha2_eq_mul_add (k r : ℕ) :
    alpha2 k = (r - 1) * u2 k r + v2 k r := by
  unfold u2 v2
  exact (Nat.div_add_mod (alpha2 k) (r - 1)).symm

theorem v1_lt (k : ℕ) {r : ℕ} (hr : 2 ≤ r) : v1 k r < r - 1 := by
  unfold v1
  exact Nat.mod_lt _ (by omega)

theorem v2_lt (k : ℕ) {r : ℕ} (hr : 2 ≤ r) : v2 k r < r - 1 := by
  unfold v2
  exact Nat.mod_lt _ (by omega)

/-- The 0-indexed part index in $\{0, \dots, m - 1\}$ assigned to symbol
$x \in \{0, \dots, \alpha - 1\}$ when partitioning $\alpha$ symbols into $m$ even parts: the first
$m - v$ parts each have size $u = \lfloor \alpha / m \rfloor$ and the remaining
$v = \alpha \bmod m$ parts each have size $u + 1$. -/
def evenPartIndex (α m x : ℕ) : ℕ :=
  if x < (m - α % m) * (α / m) then x / (α / m)
  else (m - α % m) + (x - (m - α % m) * (α / m)) / (α / m + 1)

theorem evenPartIndex_def (α m x : ℕ) :
    evenPartIndex α m x =
      if x < (m - α % m) * (α / m) then x / (α / m)
      else (m - α % m) + (x - (m - α % m) * (α / m)) / (α / m + 1) := rfl

/-- Size of the even part containing symbol $x \in \{0, \dots, \alpha - 1\}$ when partitioning
$\alpha$ symbols into $m$ parts: $u = \lfloor \alpha / m \rfloor$ for the first $(m - v) u$ symbols
and $u + 1$ for the remaining $v (u + 1)$ symbols. -/
def evenPartSize (α m x : ℕ) : ℕ :=
  if x < (m - α % m) * (α / m) then α / m else α / m + 1

theorem evenPartSize_def (α m x : ℕ) :
    evenPartSize α m x =
      if x < (m - α % m) * (α / m) then α / m else α / m + 1 := rfl

theorem evenPart_split_identity (α m : ℕ) (hm : 1 ≤ m) :
    (m - α % m) * (α / m) + (α % m) * (α / m + 1) = α := by
  have hlt : α % m < m := Nat.mod_lt α hm
  have hdiv : m * (α / m) + α % m = α := Nat.div_add_mod α m
  have hsub : (m - α % m) * (α / m) + (α % m) * (α / m) = m * (α / m) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
  calc
    (m - α % m) * (α / m) + (α % m) * (α / m + 1)
        = (m - α % m) * (α / m) + (α % m) * (α / m) + α % m := by ring
    _ = m * (α / m) + α % m := by rw [hsub]
    _ = α := hdiv

theorem evenPartIndex_lt {α m x : ℕ} (hm : 1 ≤ m) (hx : x < α) :
    evenPartIndex α m x < m := by
  unfold evenPartIndex
  have hv_lt : α % m < m := Nat.mod_lt α hm
  have hsplit := evenPart_split_identity α m hm
  by_cases hlt : x < (m - α % m) * (α / m)
  · simp only [hlt, ↓reduceIte]
    have hu_pos : 0 < α / m :=
      Nat.pos_of_ne_zero fun hu0 ↦ by
        rw [hu0, Nat.mul_zero] at hlt
        omega
    have hdiv : x / (α / m) < m - α % m :=
      (Nat.div_lt_iff_lt_mul hu_pos).mpr hlt
    omega
  · simp only [hlt, ↓reduceIte]
    have hge : (m - α % m) * (α / m) ≤ x := Nat.le_of_not_lt hlt
    have hrem : x - (m - α % m) * (α / m) < (α % m) * (α / m + 1) :=
      Nat.sub_lt_left_of_lt_add hge (by omega)
    have hdiv : (x - (m - α % m) * (α / m)) / (α / m + 1) < α % m :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hrem
    omega

/-- When $m \mid \alpha$ with $\alpha = m \cdot u$, every part has uniform size $u$ and
`evenPartIndex α m x = x / u` as in Equation (4) (`\eqref{c1}`). -/
theorem evenPartIndex_of_dvd {α m x : ℕ} (hdvd : m ∣ α) (hx : x < α) :
    evenPartIndex α m x = x / (α / m) := by
  unfold evenPartIndex
  have hmod : α % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmul : m * (α / m) = α := Nat.mul_div_cancel' hdvd
  simp [hmod, hmul, hx]

/-! ### 2. Bidirectional piggybacking schedules and Construction 1 -/

/-- A **bidirectional piggybacking schedule** (`BPDSchedule k r`) for $k$ systematic nodes and
$r$ parity nodes specifies which entries in the first $\alpha_1 = \lfloor k/2 \rfloor$ rows have
an upper-right $1$ (piggybacking from substripe 1 to substripe 2) and which entries in the last
$\alpha_2 = \lceil k/2 \rceil$ rows have a lower-left $\lambda$ (piggybacking from substripe 2 to
substripe 1), such that no symbol is piggybacked into parity node $0$ or piggybacked more than
once. -/
structure BPDSchedule (k r : ℕ) where
  /-- Indicator that systematic row $i$ piggybacks $a_i$ into parity node $j$ (substripe 2). -/
  upperPiggyback : Fin k → Fin r → Bool
  /-- Indicator that systematic row $i$ piggybacks $\lambda b_i$ into parity node $j$
  (substripe 1). -/
  lowerPiggyback : Fin k → Fin r → Bool
  /-- Only the first $\alpha_1 = \lfloor k/2 \rfloor$ systematic rows have upper piggybacking. -/
  upper_only_first_half : ∀ (i : Fin k) (j : Fin r), upperPiggyback i j = true → i.1 < alpha1 k
  /-- Only the last $\alpha_2 = \lceil k/2 \rceil$ systematic rows have lower piggybacking. -/
  lower_only_second_half : ∀ (i : Fin k) (j : Fin r), lowerPiggyback i j = true → alpha1 k ≤ i.1
  /-- Parity node $0$ (1-indexed parity node $1$) receives no upper piggybacks. -/
  upper_col_ne_zero : ∀ (i : Fin k) (j : Fin r), upperPiggyback i j = true → j.1 ≠ 0
  /-- Parity node $0$ (1-indexed parity node $1$) receives no lower piggybacks. -/
  lower_col_ne_zero : ∀ (i : Fin k) (j : Fin r), lowerPiggyback i j = true → j.1 ≠ 0
  /-- Each systematic symbol $a_i$ is piggybacked into at most one parity node. -/
  upper_unique_col :
    ∀ (i : Fin k) (j₁ j₂ : Fin r),
      upperPiggyback i j₁ = true → upperPiggyback i j₂ = true → j₁ = j₂
  /-- Each systematic symbol $b_i$ is piggybacked into at most one parity node. -/
  lower_unique_col :
    ∀ (i : Fin k) (j₁ j₂ : Fin r),
      lowerPiggyback i j₁ = true → lowerPiggyback i j₂ = true → j₁ = j₂

/-- In any `BPDSchedule`, no row $i$ can simultaneously have both an upper and a lower piggyback. -/
theorem BPDSchedule.not_upper_and_lower {k r : ℕ} (S : BPDSchedule k r)
    (i : Fin k) (j₁ j₂ : Fin r) (hu : S.upperPiggyback i j₁ = true)
    (hl : S.lowerPiggyback i j₂ = true) : False := by
  have h1 := S.upper_only_first_half i j₁ hu
  have h2 := S.lower_only_second_half i j₂ hl
  omega

/-- The **canonical balanced bidirectional piggybacking schedule** (`canonicalBPDSchedule k r`)
from Section II.A and Construction 1: the first $\alpha_1$ entries of $\mathbf{a}$ are partitioned
into $r - 1$ even parts via `evenPartIndex (alpha1 k) (r - 1)` and added to parity columns
$1, \dots, r - 1$ (1-indexed $2, \dots, r$), and the last $\alpha_2$ entries of $\mathbf{b}$ are
partitioned into $r - 1$ even parts via `evenPartIndex (alpha2 k) (r - 1)` and added with
multiplier $\lambda$ to parity columns $1, \dots, r - 1$. -/
def canonicalBPDSchedule (k r : ℕ) : BPDSchedule k r where
  upperPiggyback i j :=
    decide (i.1 < alpha1 k ∧ 1 ≤ j.1 ∧ evenPartIndex (alpha1 k) (r - 1) i.1 + 1 = j.1)
  lowerPiggyback i j :=
    decide (alpha1 k ≤ i.1 ∧ 1 ≤ j.1 ∧
      evenPartIndex (alpha2 k) (r - 1) (i.1 - alpha1 k) + 1 = j.1)
  upper_only_first_half _ _ h := ((of_decide_eq_true h).1)
  lower_only_second_half _ _ h := ((of_decide_eq_true h).1)
  upper_col_ne_zero _ _ h := by
    have h1 := (of_decide_eq_true h).2.1
    omega
  lower_col_ne_zero _ _ h := by
    have h1 := (of_decide_eq_true h).2.1
    omega
  upper_unique_col _ _ _ h1 h2 := Fin.ext <| by
    have e1 := (of_decide_eq_true h1).2.2
    have e2 := (of_decide_eq_true h2).2.2
    omega
  lower_unique_col _ _ _ h1 h2 := Fin.ext <| by
    have e1 := (of_decide_eq_true h1).2.2
    have e2 := (of_decide_eq_true h2).2.2
    omega

@[simp]
theorem canonicalBPDSchedule_upperPiggyback_iff {k r : ℕ} (i : Fin k) (j : Fin r) :
    (canonicalBPDSchedule k r).upperPiggyback i j = true ↔
      i.1 < alpha1 k ∧ 1 ≤ j.1 ∧ evenPartIndex (alpha1 k) (r - 1) i.1 + 1 = j.1 :=
  decide_eq_true_iff

@[simp]
theorem canonicalBPDSchedule_lowerPiggyback_iff {k r : ℕ} (i : Fin k) (j : Fin r) :
    (canonicalBPDSchedule k r).lowerPiggyback i j = true ↔
      alpha1 k ≤ i.1 ∧ 1 ≤ j.1 ∧
        evenPartIndex (alpha2 k) (r - 1) (i.1 - alpha1 k) + 1 = j.1 :=
  decide_eq_true_iff

/-! ### 3. Block parity matrices, generator matrices, and the BPD linear array code -/

section Matrices

variable {R : Type*} [CommRing R] {k r : ℕ}

/-- The $2 \times 2$ parity block $\tilde{\mathbf{P}}_{i,j}(\lambda)$ at row block
$i \in \text{Fin } k$ and column block $j \in \text{Fin } r$ (Equation (4) `\eqref{c1}` and
Construction 1):
* $\begin{pmatrix} p_{i,j} & 1 \\ 0 & p_{i,j} \end{pmatrix}$ if `S.upperPiggyback i j = true`,
* $\begin{pmatrix} p_{i,j} & 0 \\ \lambda & p_{i,j} \end{pmatrix}$ if `S.lowerPiggyback i j = true`,
* $\begin{pmatrix} p_{i,j} & 0 \\ 0 & p_{i,j} \end{pmatrix}$ otherwise. -/
def bpdBlock (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (i : Fin k) (j : Fin r) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun s₁ s₂ ↦
    match s₁, s₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => P i j
    | ⟨0, _⟩, ⟨1, _⟩ => if S.upperPiggyback i j then 1 else 0
    | ⟨1, _⟩, ⟨0, _⟩ => if S.lowerPiggyback i j then lam else 0
    | ⟨1, _⟩, ⟨1, _⟩ => P i j

@[simp]
theorem bpdBlock_apply_zero_zero (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (lam : R) (i : Fin k) (j : Fin r) :
    bpdBlock P S lam i j 0 0 = P i j := rfl

@[simp]
theorem bpdBlock_apply_zero_one (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (lam : R) (i : Fin k) (j : Fin r) :
    bpdBlock P S lam i j 0 1 = if S.upperPiggyback i j then 1 else 0 := rfl

@[simp]
theorem bpdBlock_apply_one_zero (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (lam : R) (i : Fin k) (j : Fin r) :
    bpdBlock P S lam i j 1 0 = if S.lowerPiggyback i j then lam else 0 := rfl

@[simp]
theorem bpdBlock_apply_one_one (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (lam : R) (i : Fin k) (j : Fin r) :
    bpdBlock P S lam i j 1 1 = P i j := rfl

/-- In the uniform divisibility case $2 \mid k$ and $(r - 1) \mid (k / 2)$ with
$u = (k / 2) / (r - 1)$, `bpdBlock` under `canonicalBPDSchedule k r` takes the exact form of
Equation (4) (`\eqref{c1}`). -/
theorem bpdBlock_canonical_of_dvd {i : Fin k} {j : Fin r}
    (P : Matrix (Fin k) (Fin r) R) (lam : R)
    (hk2 : 2 ∣ k) (hr1 : (r - 1) ∣ (k / 2)) :
    let u := (k / 2) / (r - 1)
    bpdBlock P (canonicalBPDSchedule k r) lam i j 0 1 =
      (if i.1 < k / 2 ∧ 1 ≤ j.1 ∧ (j.1 - 1) * u ≤ i.1 ∧ i.1 < j.1 * u then 1 else 0) ∧
    bpdBlock P (canonicalBPDSchedule k r) lam i j 1 0 =
      (if k / 2 ≤ i.1 ∧ 1 ≤ j.1 ∧ (j.1 - 1) * u + k / 2 ≤ i.1 ∧ i.1 < j.1 * u + k / 2
       then lam else 0) := by
  dsimp only
  have hα1 : alpha1 k = k / 2 := rfl
  have hα2 : alpha2 k = k / 2 := by
    have hsum := alpha1_add_alpha2 k
    rw [hα1] at hsum
    obtain ⟨m, rfl⟩ := hk2
    omega
  have hu_pos : ∀ {x : ℕ}, x < k / 2 → 0 < (k / 2) / (r - 1) := by
    intro x hx
    have hmul : (r - 1) * ((k / 2) / (r - 1)) = k / 2 := Nat.mul_div_cancel' hr1
    exact Nat.pos_of_ne_zero fun hu0 ↦ by
      rw [hu0, Nat.mul_zero] at hmul
      omega
  constructor
  · rw [bpdBlock_apply_zero_one]
    congr 1
    apply propext
    rw [canonicalBPDSchedule_upperPiggyback_iff, hα1]
    constructor
    · rintro ⟨hi, hj, heq⟩
      rw [evenPartIndex_of_dvd hr1 hi] at heq
      have hup : 0 < (k / 2) / (r - 1) := hu_pos hi
      have hdiv : i.1 / ((k / 2) / (r - 1)) = j.1 - 1 := by omega
      have hle : (j.1 - 1) * ((k / 2) / (r - 1)) ≤ i.1 := by
        rw [← hdiv]
        exact Nat.div_mul_le_self i.1 ((k / 2) / (r - 1))
      have hlt : i.1 < j.1 * ((k / 2) / (r - 1)) := by
        have h1 : j.1 = i.1 / ((k / 2) / (r - 1)) + 1 := by omega
        rw [h1, Nat.mul_comm]
        exact Nat.lt_mul_div_succ i.1 hup
      exact ⟨hi, hj, hle, hlt⟩
    · rintro ⟨hi, hj, hle, hlt⟩
      refine ⟨hi, hj, ?_⟩
      rw [evenPartIndex_of_dvd hr1 hi]
      have hup : 0 < (k / 2) / (r - 1) := hu_pos hi
      have h1 : j.1 - 1 ≤ i.1 / ((k / 2) / (r - 1)) := (Nat.le_div_iff_mul_le hup).mpr hle
      have h2 : i.1 / ((k / 2) / (r - 1)) < j.1 := (Nat.div_lt_iff_lt_mul hup).mpr hlt
      omega
  · rw [bpdBlock_apply_one_zero]
    congr 1
    apply propext
    rw [canonicalBPDSchedule_lowerPiggyback_iff, hα1, hα2]
    constructor
    · rintro ⟨hi, hj, heq⟩
      have hsub_lt : i.1 - k / 2 < k / 2 := by
        obtain ⟨m, hm⟩ := hk2
        have hi_lt := i.2
        omega
      rw [evenPartIndex_of_dvd hr1 hsub_lt] at heq
      have hup : 0 < (k / 2) / (r - 1) := hu_pos hsub_lt
      have hdiv : (i.1 - k / 2) / ((k / 2) / (r - 1)) = j.1 - 1 := by omega
      have hle : (j.1 - 1) * ((k / 2) / (r - 1)) ≤ i.1 - k / 2 := by
        rw [← hdiv]
        exact Nat.div_mul_le_self (i.1 - k / 2) ((k / 2) / (r - 1))
      have hlt : i.1 - k / 2 < j.1 * ((k / 2) / (r - 1)) := by
        have h1 : j.1 = (i.1 - k / 2) / ((k / 2) / (r - 1)) + 1 := by omega
        rw [h1, Nat.mul_comm]
        exact Nat.lt_mul_div_succ (i.1 - k / 2) hup
      refine ⟨hi, hj, by omega, by omega⟩
    · rintro ⟨hi, hj, hle, hlt⟩
      have hsub_lt : i.1 - k / 2 < k / 2 := by
        obtain ⟨m, hm⟩ := hk2
        have hi_lt := i.2
        omega
      refine ⟨hi, hj, ?_⟩
      rw [evenPartIndex_of_dvd hr1 hsub_lt]
      have hup : 0 < (k / 2) / (r - 1) := hu_pos hsub_lt
      have h1 : j.1 - 1 ≤ (i.1 - k / 2) / ((k / 2) / (r - 1)) :=
        (Nat.le_div_iff_mul_le hup).mpr (by omega)
      have h2 : (i.1 - k / 2) / ((k / 2) / (r - 1)) < j.1 :=
        (Nat.div_lt_iff_lt_mul hup).mpr (by omega)
      omega

/-- **Literal-Reading Discrepancy (Equation (4), `\eqref{c1}`,
`bidirectional_piggybacking_design.tex:272,277`)**:
Under the paper's closed-interval notation $[a, b] = \{a, a+1, \dots, b\}$ (`line 153`), the literal
1-indexed condition $i \in [(j - 2) u, (j - 1) u]$ for $j \in [2, r]$ (where $2 \mid k$,
$(r - 1) \mid (k / 2)$, and $u = (k / 2) / (r - 1)$) overlaps at boundary indices $(j - 1) u$
across consecutive parity columns and includes $0 \notin [1, k]$ for $j = 2$. Concretely, for
$k = 4$, $r = 3$, $u = 1$, both $j = 2$ and $j = 3$ contain $i = 1$ (and $j = 2$ contains $0$),
violating the disjoint partition of $\{1, \dots, k/2\}$ into $r - 1$ parts of size $u$. The
repaired 1-indexed interval is $[(j - 2) u + 1, (j - 1) u]$, corresponding in 0-indexed coordinates
to `(j.1 - 1) * u ≤ i.1 ∧ i.1 < j.1 * u` as proved in `bpdBlock_canonical_of_dvd`. -/
theorem eq3_literal_interval_overlap_counterexample :
    let k := 4
    let r := 3
    let u := (k / 2) / (r - 1)
    2 ∣ k ∧ (r - 1) ∣ (k / 2) ∧ u = 1 ∧
      (0 ∈ Finset.Icc ((2 - 2) * u) ((2 - 1) * u)) ∧
      (1 ∈ Finset.Icc ((2 - 2) * u) ((2 - 1) * u) ∩ Finset.Icc ((3 - 2) * u) ((3 - 1) * u)) := by
  decide

/-- The $2k \times 2r$ block parity matrix $\tilde{\mathbf{P}}(\lambda)$ indexed by
`(Fin k × Fin 2)` and `(Fin r × Fin 2)`. -/
def bpdParityMatrix (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R) :
    Matrix (Fin k × Fin 2) (Fin r × Fin 2) R :=
  Matrix.of fun p q ↦ bpdBlock P S lam p.1 q.1 p.2 q.2

@[simp]
theorem bpdParityMatrix_apply (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (lam : R) (p : Fin k × Fin 2) (q : Fin r × Fin 2) :
    bpdParityMatrix P S lam p q = bpdBlock P S lam p.1 q.1 p.2 q.2 := rfl

/-- The $t \times t$ block submatrix $\mathbf{R}$ of $\tilde{\mathbf{P}}(\lambda)$ determined by
row block indices $f : \text{Fin } t \to \text{Fin } k$ and column block indices
$g : \text{Fin } t \to \text{Fin } r$. -/
def bpdBlockSubmatrix {t : ℕ} (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (lam : R) (f : Fin t → Fin k) (g : Fin t → Fin r) :
    Matrix (Fin t × Fin 2) (Fin t × Fin 2) R :=
  (bpdParityMatrix P S lam).submatrix (Prod.map f id) (Prod.map g id)

@[simp]
theorem bpdBlockSubmatrix_apply {t : ℕ} (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r)
    (lam : R) (f : Fin t → Fin k) (g : Fin t → Fin r) (p q : Fin t × Fin 2) :
    bpdBlockSubmatrix P S lam f g p q = bpdBlock P S lam (f p.1) (g q.1) p.2 q.2 := rfl

/-- The $2k \times 2(k + r)$ systematic generator matrix
$\tilde{\mathbf{G}}(\lambda) = (\mathbf{I}_{2k} \mid \tilde{\mathbf{P}}(\lambda))$ of an
$(n, k; 2)$ BPD code (Equation (3), `\eqref{c0}`). -/
def bpdGeneratorMatrix [DecidableEq (Fin k × Fin 2)]
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R) :
    Matrix (Fin k × Fin 2) (Fin (k + r) × Fin 2) R :=
  Matrix.of fun p q ↦
    if h : q.1.1 < k then
      (1 : Matrix (Fin k × Fin 2) (Fin k × Fin 2) R) p (⟨q.1.1, h⟩, q.2)
    else
      bpdBlock P S lam p.1 ⟨q.1.1 - k, by omega⟩ p.2 q.2

@[simp]
theorem bpdGeneratorMatrix_apply_lt [DecidableEq (Fin k × Fin 2)]
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (p : Fin k × Fin 2) {q : Fin (k + r) × Fin 2} (h : q.1.1 < k) :
    bpdGeneratorMatrix P S lam p q =
      if p.1.1 = q.1.1 ∧ p.2 = q.2 then 1 else 0 := by
  simp [bpdGeneratorMatrix, h, Matrix.one_apply, Prod.ext_iff, Fin.ext_iff]

@[simp]
theorem bpdGeneratorMatrix_apply_ge [DecidableEq (Fin k × Fin 2)]
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (p : Fin k × Fin 2) {q : Fin (k + r) × Fin 2} (h : k ≤ q.1.1) :
    bpdGeneratorMatrix P S lam p q =
      bpdBlock P S lam p.1 ⟨q.1.1 - k, by omega⟩ p.2 q.2 := by
  simp [bpdGeneratorMatrix, show ¬ q.1.1 < k by omega]

/-- Linear encoding map `(Fin k → Fin 2 → R) →ₗ[R] (Fin (k + r) → Fin 2 → R)` of an $(n, k; 2)$
BPD code sending systematic data arrays $m$ ($a_i = m(i, 0)$, $b_i = m(i, 1)$) to the $n = k + r$
node contents. -/
def bpdEncodeLinearMap (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R) :
    (Fin k → Fin 2 → R) →ₗ[R] (Fin (k + r) → Fin 2 → R) where
  toFun m node s :=
    if h : node.1 < k then
      m ⟨node.1, h⟩ s
    else
      ∑ i : Fin k, ∑ s₀ : Fin 2,
        m i s₀ * bpdBlock P S lam i ⟨node.1 - k, by omega⟩ s₀ s
  map_add' m₁ m₂ := by
    ext node s
    by_cases h : node.1 < k
    · simp [h]
    · simp only [Pi.add_apply, h, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
  map_smul' c m := by
    ext node s
    by_cases h : node.1 < k
    · simp [h]
    · simp only [Pi.smul_apply, h, ↓reduceDIte, smul_eq_mul, RingHom.id_apply, mul_assoc,
        ← Finset.mul_sum]

@[simp]
theorem bpdEncodeLinearMap_apply_systematic
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (m : Fin k → Fin 2 → R) (i : Fin k) (s : Fin 2) :
    bpdEncodeLinearMap P S lam m (Fin.castAdd r i) s = m i s := by
  simp [bpdEncodeLinearMap, i.2]

@[simp]
theorem bpdEncodeLinearMap_apply_parity
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (m : Fin k → Fin 2 → R) (j : Fin r) (s : Fin 2) :
    bpdEncodeLinearMap P S lam m (Fin.natAdd k j) s =
      ∑ i : Fin k, ∑ s₀ : Fin 2, m i s₀ * bpdBlock P S lam i j s₀ s := by
  simp [bpdEncodeLinearMap]

/-- Explicit formula for the first subpacket of parity node $j$ under `bpdEncodeLinearMap`:
$P_j^\top \mathbf{a} + \lambda \sum_{i : \text{lowerPiggyback } i \, j} b_i$. -/
theorem bpdEncodeLinearMap_parity_zero
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (m : Fin k → Fin 2 → R) (j : Fin r) :
    bpdEncodeLinearMap P S lam m (Fin.natAdd k j) 0 =
      (∑ i : Fin k, m i 0 * P i j) +
        ∑ i : Fin k, m i 1 * (if S.lowerPiggyback i j then lam else 0) := by
  rw [bpdEncodeLinearMap_apply_parity]
  simp [Fin.sum_univ_two, Finset.sum_add_distrib]

/-- Explicit formula for the second subpacket of parity node $j$ under `bpdEncodeLinearMap`:
$P_j^\top \mathbf{b} + \sum_{i : \text{upperPiggyback } i \, j} a_i$. -/
theorem bpdEncodeLinearMap_parity_one
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (m : Fin k → Fin 2 → R) (j : Fin r) :
    bpdEncodeLinearMap P S lam m (Fin.natAdd k j) 1 =
      (∑ i : Fin k, m i 1 * P i j) +
        ∑ i : Fin k, m i 0 * (if S.upperPiggyback i j then 1 else 0) := by
  rw [bpdEncodeLinearMap_apply_parity]
  simp [Fin.sum_univ_two, Finset.sum_add_distrib, add_comm]

theorem bpdEncodeLinearMap_injective
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R) :
    Function.Injective (bpdEncodeLinearMap P S lam) := by
  intro m₁ m₂ h
  ext i s
  have hi := congrFun (congrFun h (Fin.castAdd r i)) s
  simpa using hi

/-- The $(n, k; 2)$ **bidirectional piggybacking linear array code** (`bpdArrayCode P S λ`)
as a `TauCeti.LinearArrayCode R (Fin (k + r)) (Fin 2)`. -/
def bpdArrayCode (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R) :
    TauCeti.LinearArrayCode R (Fin (k + r)) (Fin 2) :=
  LinearMap.range (bpdEncodeLinearMap P S lam)

/-- Linear equivalence between the message space `Fin k → Fin 2 → R` and `bpdArrayCode P S λ`. -/
noncomputable def bpdEncodeLinearEquiv
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R) :
    (Fin k → Fin 2 → R) ≃ₗ[R] bpdArrayCode P S lam :=
  LinearEquiv.ofInjective (bpdEncodeLinearMap P S lam) (bpdEncodeLinearMap_injective P S lam)

@[simp]
theorem bpdEncodeLinearEquiv_apply
    (P : Matrix (Fin k) (Fin r) R) (S : BPDSchedule k r) (lam : R)
    (m : Fin k → Fin 2 → R) :
    (bpdEncodeLinearEquiv P S lam m).1 = bpdEncodeLinearMap P S lam m := rfl

end Matrices

/-! ### 4. Equivalence between the MDS array code property and block submatrix invertibility -/

section MDSCharacterization

variable {F : Type*} [Field F] {k r : ℕ}

/-- Exact vector-space dimension $2k$ of `bpdArrayCode P S λ`. -/
@[simp]
theorem finrank_bpdArrayCode
    (P : Matrix (Fin k) (Fin r) F) (S : BPDSchedule k r) (lam : F) :
    Module.finrank F (bpdArrayCode P S lam) = k * Fintype.card (Fin 2) := by
  rw [← (bpdEncodeLinearEquiv P S lam).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, Module.finrank_fintype_fun_eq_card]

private lemma mulVec_eq_zero_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι F} (hM : M.det ≠ 0) {v : ι → F} (hv : M *ᵥ v = 0) : v = 0 := by
  have h1 := congrArg (M.adjugate *ᵥ ·) hv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero, smul_eq_zero] at h1
  exact h1.resolve_left hM

private lemma exists_ne_zero_mulVec_eq_zero_of_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι F} (hM : M.det = 0) : ∃ v : ι → F, v ≠ 0 ∧ M *ᵥ v = 0 := by
  by_contra hno
  push Not at hno
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    exact hno v hv0 hv
  have hsurj : Function.Surjective M.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose cols hcols using fun j : ι ↦ hsurj (Pi.single j 1)
  let B : Matrix ι ι F := Matrix.of fun i j ↦ cols j i
  have hMB : M * B = 1 := by
    ext i j
    have hcj : (M *ᵥ cols j) i = (Pi.single j (1 : F) : ι → F) i :=
      congrFun (hcols j) i
    change (M *ᵥ cols j) i = (1 : Matrix ι ι F) i j
    rw [hcj, Matrix.one_apply, Pi.single_apply]
  have hdet := congrArg Matrix.det hMB
  rw [Matrix.det_mul, hM, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

private lemma card_filter_castAdd_add_natAdd (U : Finset (Fin (k + r))) :
    (Finset.univ.filter fun i : Fin k ↦ Fin.castAdd r i ∈ U).card +
      (Finset.univ.filter fun j : Fin r ↦ Fin.natAdd k j ∈ U).card = U.card := by
  classical
  let U₁ := (Finset.univ.filter fun i : Fin k ↦ Fin.castAdd r i ∈ U).map
    ⟨Fin.castAdd r, Fin.castAdd_injective k r⟩
  let U₂ := (Finset.univ.filter fun j : Fin r ↦ Fin.natAdd k j ∈ U).map
    ⟨Fin.natAdd k, Fin.natAdd_injective r k⟩
  have hdisj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨i, -, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨j, -, hj⟩
    have hval := congrArg Fin.val hj
    change k + j.1 = i.1 at hval
    have hi := i.2
    omega
  have hunion : U₁ ∪ U₂ = U := by
    ext x
    simp only [U₁, U₂, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    · intro hx
      by_cases hlt : x.1 < k
      · left
        have hxi : Fin.castAdd r ⟨x.1, hlt⟩ = x := Fin.ext rfl
        exact ⟨⟨x.1, hlt⟩, hxi.symm ▸ hx, hxi⟩
      · right
        have hxj : Fin.natAdd k ⟨x.1 - k, by omega⟩ = x := by
          ext
          change k + (x.1 - k) = x.1
          omega
        exact ⟨⟨x.1 - k, by omega⟩, hxj.symm ▸ hx, hxj⟩
  calc
    (Finset.univ.filter fun i : Fin k ↦ Fin.castAdd r i ∈ U).card +
        (Finset.univ.filter fun j : Fin r ↦ Fin.natAdd k j ∈ U).card
      = U₁.card + U₂.card := by rw [Finset.card_map, Finset.card_map]
    _ = (U₁ ∪ U₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = U.card := by rw [hunion]

/-- An $(n, k; 2)$ BPD array code `bpdArrayCode P S λ` is an $(n, k)$ MDS array code
(`TauCeti.IsMDSArrayCode`) if and only if every $t \times t$ square block submatrix $\mathbf{R}$
of $\tilde{\mathbf{P}}(\lambda)$ has nonzero determinant. -/
theorem isMDSArrayCode_bpdArrayCode_iff_forall_blockSubmatrix_det_ne_zero
    (P : Matrix (Fin k) (Fin r) F) (S : BPDSchedule k r) (lam : F) :
    TauCeti.IsMDSArrayCode (bpdArrayCode P S lam) k ↔
      ∀ (t : ℕ) (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r),
        (bpdBlockSubmatrix P S lam f g).det ≠ 0 := by
  classical
  rw [TauCeti.isMDSArrayCode_iff_finrank_and_erase_zero]
  have hle : k ≤ Fintype.card (Fin (k + r)) := by
    rw [Fintype.card_fin]
    omega
  rw [and_iff_right hle, and_iff_right (finrank_bpdArrayCode P S lam)]
  constructor
  · intro herase t f g
    let Ifin : Finset (Fin k) := Finset.univ.map f
    let Jfin : Finset (Fin r) := Finset.univ.map g
    let Ffin : Finset (Fin (k + r)) :=
      (Ifin.map ⟨Fin.castAdd r, Fin.castAdd_injective k r⟩) ∪
        (Jfinᶜ.map ⟨Fin.natAdd k, Fin.natAdd_injective r k⟩)
    have hdisj :
        Disjoint (Ifin.map ⟨Fin.castAdd r, Fin.castAdd_injective k r⟩)
          (Jfinᶜ.map ⟨Fin.natAdd k, Fin.natAdd_injective r k⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨j, -, hj⟩
      have hval := congrArg Fin.val hj
      change k + j.1 = i.1 at hval
      have hi := i.2
      omega
    have hIfin_card : Ifin.card = t := by simp [Ifin]
    have hJfin_card : Jfin.card = t := by simp [Jfin]
    have hJfin_le : t ≤ r := by
      have := Jfin.card_le_univ
      simpa [hJfin_card] using this
    have hFcard : (Ffin : Set (Fin (k + r))).ncard = Fintype.card (Fin (k + r)) - k := by
      have h1 : (Ifin.map ⟨Fin.castAdd r, Fin.castAdd_injective k r⟩).card = t := by
        rw [Finset.card_map, hIfin_card]
      have h2 : (Jfinᶜ.map ⟨Fin.natAdd k, Fin.natAdd_injective r k⟩).card = r - t := by
        rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hJfin_card]
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, h1, h2, Fintype.card_fin]
      omega
    let R := bpdBlockSubmatrix P S lam f g
    rw [← Matrix.det_transpose]
    intro hdet0
    obtain ⟨v, hv_ne, hv_mem⟩ := exists_ne_zero_mulVec_eq_zero_of_det_eq_zero hdet0
    let m : Fin k → Fin 2 → F := fun i s ↦
      ∑ a : Fin t, if f a = i then v (a, s) else 0
    have hm_apply : ∀ (a : Fin t) (s : Fin 2), m (f a) s = v (a, s) := by
      intro a s
      simp [m, f.injective.eq_iff]
    let c := bpdEncodeLinearMap P S lam m
    have hc_mem : c ∈ bpdArrayCode P S lam := ⟨m, rfl⟩
    have hc_zero : ∀ x ∉ (Ffin : Set (Fin (k + r))), c x = 0 := by
      intro x hxF
      ext s
      dsimp only [c]
      simp only [Pi.zero_apply]
      by_cases hlt : x.1 < k
      · let i : Fin k := ⟨x.1, hlt⟩
        have hxi : x = Fin.castAdd r i := Fin.ext rfl
        rw [hxi, bpdEncodeLinearMap_apply_systematic]
        have hi_not : i ∉ Ifin := by
          intro hi_in
          apply hxF
          rw [Finset.mem_coe, hxi]
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hi_in)
        have hforall_ne : ∀ a : Fin t, f a ≠ i := by
          intro a hfa
          exact hi_not (hfa ▸ Finset.mem_map_of_mem f (Finset.mem_univ a))
        simp [m, hforall_ne]
      · let j : Fin r := ⟨x.1 - k, by omega⟩
        have hxj : x = Fin.natAdd k j := by
          ext
          change x.1 = k + (x.1 - k)
          omega
        have hj_in : j ∈ Jfin := by
          by_contra hj_not
          apply hxF
          rw [Finset.mem_coe, hxj]
          exact Finset.mem_union_right _
            (Finset.mem_map_of_mem _ (Finset.mem_compl.mpr hj_not))
        rcases Finset.mem_map.mp hj_in with ⟨b, -, hgb⟩
        rw [hxj, ← hgb, bpdEncodeLinearMap_apply_parity]
        have hsum_eq :
            (∑ i : Fin k, ∑ s₀ : Fin 2, m i s₀ * bpdBlock P S lam i (g b) s₀ s) =
              (Rᵀ *ᵥ v) (b, s) := by
          simp only [m, Finset.sum_mul]
          rw [Finset.sum_comm]
          calc
            (∑ s₀ : Fin 2, ∑ i : Fin k, ∑ a : Fin t,
                (if f a = i then v (a, s₀) else 0) * bpdBlock P S lam i (g b) s₀ s)
              = ∑ s₀ : Fin 2, ∑ a : Fin t,
                  v (a, s₀) * bpdBlock P S lam (f a) (g b) s₀ s := by
                refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp
            _ = ∑ a : Fin t, ∑ s₀ : Fin 2,
                  bpdBlock P S lam (f a) (g b) s₀ s * v (a, s₀) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦
                  Finset.sum_congr rfl fun s₀ _ ↦ mul_comm _ _
            _ = (Rᵀ *ᵥ v) (b, s) := by
                simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R]
        rw [hsum_eq, hv_mem, Pi.zero_apply]
    have hc0 := herase (Ffin : Set (Fin (k + r))) hFcard c hc_mem hc_zero
    apply hv_ne
    ext ⟨a, s⟩
    have hma := congrFun (congrFun hc0 (Fin.castAdd r (f a))) s
    rw [← hm_apply a s]
    simpa [c] using hma
  · intro hdet Fset hFcard c hc hc0
    rcases hc with ⟨m, rfl⟩
    let Ffin : Finset (Fin (k + r)) := Fset.toFinset
    have hFfin_card : Ffin.card = r := by
      rw [← Set.ncard_eq_toFinset_card', hFcard, Fintype.card_fin]
      omega
    let Imiss : Finset (Fin k) :=
      Finset.univ.filter fun i : Fin k ↦ Fin.castAdd r i ∈ Ffin
    let Jerased : Finset (Fin r) :=
      Finset.univ.filter fun j : Fin r ↦ Fin.natAdd k j ∈ Ffin
    let Jkeep : Finset (Fin r) := Jerasedᶜ
    have hpart : Imiss.card + Jerased.card = Ffin.card :=
      card_filter_castAdd_add_natAdd Ffin
    have hJcompl : Jkeep.card + Jerased.card = r := by
      dsimp only [Jkeep]
      rw [Finset.card_compl, Fintype.card_fin]
      have := Jerased.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    have ht_eq : Jkeep.card = Imiss.card := by omega
    let t := Imiss.card
    let f : Fin t ↪ Fin k := (Imiss.orderEmbOfFin rfl).toEmbedding
    let g : Fin t ↪ Fin r := (Jkeep.orderEmbOfFin ht_eq).toEmbedding
    have hm_outside : ∀ i ∉ Imiss, ∀ s, m i s = 0 := by
      intro i hi s
      have hx_not : Fin.castAdd r i ∉ Fset := by
        intro hx
        apply hi
        simp [Imiss, Ffin, hx]
      have hcx := congrFun (hc0 (Fin.castAdd r i) hx_not) s
      simpa using hcx
    let R := bpdBlockSubmatrix P S lam f g
    let v : Fin t × Fin 2 → F := fun p ↦ m (f p.1) p.2
    have hRv : Rᵀ *ᵥ v = 0 := by
      ext ⟨b, s⟩
      simp only [Pi.zero_apply]
      have hgb_mem : g b ∈ Jkeep := Finset.orderEmbOfFin_mem Jkeep ht_eq b
      have hgb_not_Fset : Fin.natAdd k (g b) ∉ Fset := by
        have hnot_erased : g b ∉ Jerased := Finset.mem_compl.mp hgb_mem
        intro hx
        apply hnot_erased
        simp [Jerased, Ffin, hx]
      have hparity_zero : bpdEncodeLinearMap P S lam m (Fin.natAdd k (g b)) s = 0 :=
        congrFun (hc0 (Fin.natAdd k (g b)) hgb_not_Fset) s
      rw [bpdEncodeLinearMap_apply_parity] at hparity_zero
      have hsum_restrict :
          (∑ i : Fin k, ∑ s₀ : Fin 2, m i s₀ * bpdBlock P S lam i (g b) s₀ s) =
            (Rᵀ *ᵥ v) (b, s) := by
        have hsub :
            (∑ i : Fin k, ∑ s₀ : Fin 2, m i s₀ * bpdBlock P S lam i (g b) s₀ s) =
              ∑ i ∈ Imiss, ∑ s₀ : Fin 2, m i s₀ * bpdBlock P S lam i (g b) s₀ s := by
          refine (Finset.sum_subset (Finset.subset_univ Imiss) fun i _ hi ↦ ?_).symm
          simp [hm_outside i hi]
        rw [hsub]
        have himg : Imiss = Finset.univ.map f := by
          simp [f]
        rw [himg, Finset.sum_map]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
          bpdBlockSubmatrix_apply, R, v]
        refine Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun s₀ _ ↦ mul_comm _ _
      rw [← hsum_restrict, hparity_zero]
    have hRdet : Rᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hdet t f g
    have hv0 : v = 0 := mulVec_eq_zero_of_det_ne_zero hRdet hRv
    have hm_zero : m = 0 := by
      ext i s
      by_cases hi : i ∈ Imiss
      · have himg : i ∈ Finset.univ.map f := by
          simpa [f] using hi
        rcases Finset.mem_map.mp himg with ⟨a, -, rfl⟩
        exact congrFun hv0 (a, s)
      · exact hm_outside i hi s
    rw [hm_zero, map_zero]

/-- Flattening the BPD encoding `bpdEncodeLinearMap P S lam m` agrees with row-vector
multiplication of the flattened message vector against the systematic generator matrix
$\tilde{\mathbf{G}}(\lambda) = (\mathbf{I}_{2k} \mid \tilde{\mathbf{P}}(\lambda))$
(`bpdGeneratorMatrix P S lam`). -/
theorem arrayFlattenLinearEquiv_bpdEncodeLinearMap
    (P : Matrix (Fin k) (Fin r) F) (S : BPDSchedule k r) (lam : F)
    (m : Fin k → Fin 2 → F) :
    TauCeti.arrayFlattenLinearEquiv F (Fin (k + r)) (Fin 2) (bpdEncodeLinearMap P S lam m) =
      TauCeti.arrayFlattenLinearEquiv F (Fin k) (Fin 2) m ᵥ* bpdGeneratorMatrix P S lam := by
  ext ⟨node, s⟩
  rw [TauCeti.arrayFlattenLinearEquiv_apply, Matrix.vecMul_apply, dotProduct,
    Fintype.sum_prod_type]
  simp only [Matrix.col_apply, TauCeti.arrayFlattenLinearEquiv_apply]
  by_cases h : node.1 < k
  · have hnode : node = Fin.castAdd r ⟨node.1, h⟩ := Fin.ext rfl
    rw [hnode, bpdEncodeLinearMap_apply_systematic]
    have hsum :
        (∑ i : Fin k, ∑ s₀ : Fin 2,
            m i s₀ * bpdGeneratorMatrix P S lam (i, s₀) (Fin.castAdd r ⟨node.1, h⟩, s)) =
          ∑ i : Fin k, ∑ s₀ : Fin 2,
            if i = ⟨node.1, h⟩ ∧ s₀ = s then m i s₀ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [bpdGeneratorMatrix_apply_lt P S lam (i, s₀) (by simpa using h)]
      by_cases hi : i = ⟨node.1, h⟩ <;> by_cases hs : s₀ = s
      · subst hi hs; simp
      · subst hi; simp [hs]
      · have hval : i.1 ≠ node.1 := fun heq ↦ hi (Fin.ext heq)
        simp [hi, hval]
      · simp [hi, hs]
    rw [hsum]
    fin_cases s <;> simp [Fin.sum_univ_two]
  · have hge : k ≤ node.1 := Nat.le_of_not_lt h
    have hnode : node = Fin.natAdd k ⟨node.1 - k, by omega⟩ := by
      ext
      change node.1 = k + (node.1 - k)
      omega
    rw [hnode, bpdEncodeLinearMap_apply_parity]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s₀ _ ↦ ?_
    rw [bpdGeneratorMatrix_apply_ge P S lam (i, s₀) (by simp)]
    simp

/-- The $(n, k; 2)$ BPD array code `bpdArrayCode P S lam` is precisely the linear array code
generated by the rows of the block generator matrix $\tilde{\mathbf{G}}(\lambda)$
(`bpdGeneratorMatrix P S lam`, Equation (3), `\eqref{c0}`) via `CodingTheory.arrayBlockGeneratedBy`.
-/
theorem bpdArrayCode_eq_arrayBlockGeneratedBy
    (P : Matrix (Fin k) (Fin r) F) (S : BPDSchedule k r) (lam : F) :
    bpdArrayCode P S lam = CodingTheory.arrayBlockGeneratedBy (bpdGeneratorMatrix P S lam) := by
  ext c
  rw [CodingTheory.mem_arrayBlockGeneratedBy, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨TauCeti.arrayFlattenLinearEquiv F (Fin k) (Fin 2) m,
      (arrayFlattenLinearEquiv_bpdEncodeLinearMap P S lam m).symm⟩
  · rintro ⟨v, hv⟩
    let m : Fin k → Fin 2 → F := (TauCeti.arrayFlattenLinearEquiv F (Fin k) (Fin 2)).symm v
    refine ⟨m, ?_⟩
    apply (TauCeti.arrayFlattenLinearEquiv F (Fin (k + r)) (Fin 2)).injective
    rw [arrayFlattenLinearEquiv_bpdEncodeLinearMap, LinearEquiv.apply_symm_apply, hv]

/-- Section III.B (`line 366`): `bpdArrayCode P S lam` is an $(n, k)$ MDS array code if and only
if $\tilde{\mathbf{G}}(\lambda)$ (`bpdGeneratorMatrix P S lam`) is an MDS array generator matrix
(i.e. every $k$ column blocks of $\tilde{\mathbf{G}}(\lambda)$ are linearly independent). -/
theorem isMDSArrayCode_bpdArrayCode_iff_isMDSArrayGeneratorMatrix
    (P : Matrix (Fin k) (Fin r) F) (S : BPDSchedule k r) (lam : F) :
    TauCeti.IsMDSArrayCode (bpdArrayCode P S lam) k ↔
      CodingTheory.IsMDSArrayGeneratorMatrix (bpdGeneratorMatrix P S lam) := by
  rw [bpdArrayCode_eq_arrayBlockGeneratedBy, CodingTheory.isMDSArrayCode_arrayBlockGeneratedBy_iff]

/-- Section III.B (`line 366`): $\tilde{\mathbf{G}}(\lambda)$ is an MDS array generator matrix
(every $k$ column blocks are linearly independent) if and only if every $t \times t$ square block
submatrix $\mathbf{R}$ of $\tilde{\mathbf{P}}(\lambda)$ has nonzero determinant. -/
theorem isMDSArrayGeneratorMatrix_bpdGeneratorMatrix_iff_forall_blockSubmatrix_det_ne_zero
    (P : Matrix (Fin k) (Fin r) F) (S : BPDSchedule k r) (lam : F) :
    CodingTheory.IsMDSArrayGeneratorMatrix (bpdGeneratorMatrix P S lam) ↔
      ∀ (t : ℕ) (f : Fin t ↪ Fin k) (g : Fin t ↪ Fin r),
        (bpdBlockSubmatrix P S lam f g).det ≠ 0 := by
  rw [← isMDSArrayCode_bpdArrayCode_iff_isMDSArrayGeneratorMatrix,
    isMDSArrayCode_bpdArrayCode_iff_forall_blockSubmatrix_det_ne_zero]

end MDSCharacterization

/-! ### 5. Example 2: Explicit block parity matrix $\tilde{\mathbf{P}}$ for $(9, 6; 2)$ (Eq. (5)) -/

/-- In Example 2 (`\label{ex1}`, Equation (5), `\eqref{c2}`), for a $(9, 6; 2)$ BPD code ($k = 6,
r = 3$, $\alpha_1 = \alpha_2 = 3, r - 1 = 2 \nmid 3$), `canonicalBPDSchedule 6 3` places the
upper-right $1$ at $(0, 1)$ (1-indexed $(1, 2)$), $(1, 2)$ (1-indexed $(2, 3)$), and $(2, 2)$
(1-indexed $(3, 3)$), and places the lower-left $\lambda$ at $(3, 1)$ (1-indexed $(4, 2)$), $(4, 2)$
(1-indexed $(5, 3)$), and $(5, 2)$ (1-indexed $(6, 3)$). -/
theorem example_9_6_canonicalBPDSchedule_entries :
    (∀ (i : Fin 6) (j : Fin 3),
      (canonicalBPDSchedule 6 3).upperPiggyback i j = true ↔
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2)) ∧
    (∀ (i : Fin 6) (j : Fin 3),
      (canonicalBPDSchedule 6 3).lowerPiggyback i j = true ↔
        (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 2) ∨ (i = 5 ∧ j = 2)) := by
  decide

end Papers.arxiv_2502_07368
