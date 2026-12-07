module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Li, Wenjie Ma, Zhifang Zhang,
   "Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures",
   arXiv:2509.06912 (v1), https://arxiv.org/abs/2509.06912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_06912.SRCode

/-!
# Section III-B: RD Parity Matrices and Submatrix Invertibility (Lemma 2)

This module formalizes the RD parity matrices `P'_i` (Section III-B, rules (I)–(IV)) and Lemma 2
of Zhipeng Li, Wenjie Ma, and Zhifang Zhang,
*Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures*
(`arXiv:2509.06912v1`):

1. **RD parity matrices `P'_i` (\S III-B, rules (I)–(IV), lines 296–317)**:
   `rdParityMatrix b₁ b₂ T i : Matrix (Fin (T - b₁)) (Fin b₂) R` and rule evaluations
   `rdParityMatrix_rule_I`, `rdParityMatrix_rule_II`, `rdParityMatrix_rule_III`,
   `rdParityMatrix_eq_zero_of_ge_of_mod_ne_zero`, and `rdParityMatrix_eq_zero_of_lt_of_ge_srQ`.
2. **Left-most submatrix `P'_0` (eq. (9)) and Lemma 2**:
   - The right-columns permutation submatrix `rdTildeP` (`\tilde{\mathbf{P}}` in the proof of
     Lemma 2, line 351) and its explicit coordinate bijection `rdTildeEquiv`.
   - The top-`q`-rows reduced `b₂ q × b₂ q` submatrix `rdTopMatrixP0` (and flattened
     `rdFlatTopMatrixP0`) obtained by deleting the bottom `T - b₁ - q` rows from each block `P'_i`
     in `P'_0`, its explicit two-sided inverse `rdFlatTopMatrixP0Inv` (`M = I + N` with `N² = 0`),
     and **Lemma 2**: `invertibleRdFlatTopMatrixP0`,
     `isUnit_rdFlatTopMatrixP0`, and `isUnit_det_rdFlatTopMatrixP0`.
-/

@[expose] public section

namespace Papers.arxiv_2509_06912

open PaperLib.InformationTheory Matrix BigOperators

private lemma ite_eq_ite_of_iff {P Q : Prop} [Decidable P] [Decidable Q] {α : Type*}
    (a b : α) (h : P ↔ Q) : (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp [hP, hQ]
  · have hQ : ¬ Q := mt h.mpr hP
    simp [hP, hQ]

/-! ### Section III-B: RD Parity Matrices `P'_i` (Rules (I)–(IV)) -/

/-- The `(T - b₁) × b₂` parity matrix `P'_i` of the RD code (\S III-B, rules (I)–(IV),
lines 296–317):
- (I) For `i = j * b₂ + q` with `1 ≤ j ≤ p`: `P'_{j b₂ + q}` has `I_{b₂}` in rows
  `(j - 1) * b₂ + q ≤ r < j * b₂ + q` and `0` elsewhere;
- (II) For `i = b₂`: `P'_{b₂}` has `(I_q  0)` in rows `0 ≤ r < q` and `0` elsewhere;
- (III) For `1 ≤ i ≤ b₂ - 1`: if `q ≠ b₂`, `P'_i` has `1` at 1-based row `d_i = i mod q`
  (0-based `(i - 1) % q`) and 1-based column `e_i = q + i mod (b₂ - q)`
  (0-based `q + (i - 1) % (b₂ - q)`), and `0` elsewhere; if `q = b₂`, `P'_i = 0`;
- (IV) For all remaining `i`, `P'_i = 0`. -/
def rdParityMatrix {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ) (i : ℕ) :
    Matrix (Fin (T - b₁)) (Fin b₂) R :=
  let p := srP b₁ b₂ T
  let q := srQ b₁ b₂ T
  fun r c ↦
    if 1 ≤ i ∧ i < b₂ then
      if q < b₂ ∧ r.1 = (i - 1) % q ∧ c.1 = q + (i - 1) % (b₂ - q) then 1 else 0
    else if i = b₂ then
      if r.1 < q ∧ r.1 = c.1 then 1 else 0
    else if 0 < b₂ ∧ b₂ + q ≤ i ∧ (i - q) % b₂ = 0 ∧ (i - q) / b₂ ≤ p then
      if r.1 = ((i - q) / b₂ - 1) * b₂ + q + c.1 then 1 else 0
    else
      0

/-- Rule (I) of \S III-B (lines 298–306): for `i = j * b₂ + q` with `1 ≤ j ≤ p`,
`P'_{j b₂ + q}` has `I_{b₂}` in rows `(j - 1) * b₂ + q .. j * b₂ + q - 1` and `0` elsewhere. -/
theorem rdParityMatrix_rule_I {R : Type*} [Zero R] [One R] {b₁ b₂ T j : ℕ}
    (hb₂ : 0 < b₂) (hj₁ : 1 ≤ j) (hj₂ : j ≤ srP b₁ b₂ T)
    (r : Fin (T - b₁)) (c : Fin b₂) :
    rdParityMatrix (R := R) b₁ b₂ T (j * b₂ + srQ b₁ b₂ T) r c =
      if r.1 = (j - 1) * b₂ + srQ b₁ b₂ T + c.1 then 1 else 0 := by
  have hq : 0 < srQ b₁ b₂ T := srQ_pos b₁ b₂ T
  have hjb : b₂ ≤ j * b₂ := by
    simpa using Nat.mul_le_mul_right b₂ hj₁
  have hnot1 : ¬ (1 ≤ j * b₂ + srQ b₁ b₂ T ∧ j * b₂ + srQ b₁ b₂ T < b₂) := by omega
  have hnot2 : j * b₂ + srQ b₁ b₂ T ≠ b₂ := by omega
  have hge : b₂ + srQ b₁ b₂ T ≤ j * b₂ + srQ b₁ b₂ T := by omega
  have hsub : j * b₂ + srQ b₁ b₂ T - srQ b₁ b₂ T = j * b₂ := Nat.add_sub_cancel _ _
  have hmod : (j * b₂) % b₂ = 0 := Nat.mul_mod_left j b₂
  have hdiv : (j * b₂) / b₂ = j := Nat.mul_div_cancel j hb₂
  dsimp only [rdParityMatrix]
  simp [hnot1, hnot2, hb₂, hge, hsub, hmod, hdiv, hj₂]

/-- Rule (II) of \S III-B (lines 307–314): for `i = b₂`, `P'_{b₂}` has `(I_q  0)` in rows
`0 .. q - 1` and `0` elsewhere. -/
theorem rdParityMatrix_rule_II {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ)
    (r : Fin (T - b₁)) (c : Fin b₂) :
    rdParityMatrix (R := R) b₁ b₂ T b₂ r c =
      if r.1 < srQ b₁ b₂ T ∧ r.1 = c.1 then 1 else 0 := by
  dsimp only [rdParityMatrix]
  simp

/-- Rule (III) of \S III-B (line 315): for `1 ≤ i < b₂`, `P'_i` has `1` at 0-based coordinates
`d_i - 1 = (i - 1) % q` and `e_i - 1 = q + (i - 1) % (b₂ - q)` when `q < b₂`, and `0` when
`q = b₂`. -/
theorem rdParityMatrix_rule_III {R : Type*} [Zero R] [One R] {b₁ b₂ T i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i < b₂) (r : Fin (T - b₁)) (c : Fin b₂) :
    rdParityMatrix (R := R) b₁ b₂ T i r c =
      if srQ b₁ b₂ T < b₂ ∧ r.1 = modOneBased i (srQ b₁ b₂ T) - 1 ∧
          c.1 = srQ b₁ b₂ T + modOneBased i (b₂ - srQ b₁ b₂ T) - 1 then
        1
      else
        0 := by
  dsimp only [rdParityMatrix]
  simp only [hi₁, hi₂, and_self, ↓reduceIte, modOneBased_sub_one]
  have hadd : srQ b₁ b₂ T + modOneBased i (b₂ - srQ b₁ b₂ T) - 1 =
      srQ b₁ b₂ T + (i - 1) % (b₂ - srQ b₁ b₂ T) := by
    rw [modOneBased_def]
    omega
  rw [hadd]

/-- Rule (IV) of \S III-B for `i ≥ b₂ + q` not congruent to `q` modulo `b₂`: `P'_i = 0`. -/
theorem rdParityMatrix_eq_zero_of_ge_of_mod_ne_zero {R : Type*} [Zero R] [One R]
    {b₁ b₂ T i : ℕ} (hi : b₂ + srQ b₁ b₂ T ≤ i) (hmod : (i - srQ b₁ b₂ T) % b₂ ≠ 0)
    (r : Fin (T - b₁)) (c : Fin b₂) :
    rdParityMatrix (R := R) b₁ b₂ T i r c = 0 := by
  have hq : 0 < srQ b₁ b₂ T := srQ_pos b₁ b₂ T
  have hnot1 : ¬ (1 ≤ i ∧ i < b₂) := by omega
  have hnot2 : i ≠ b₂ := by omega
  dsimp only [rdParityMatrix]
  simp [hnot1, hnot2, hmod]

/-- Rule (IV) of \S III-B for `b₂ < i < b₂ + q`: `P'_i = 0`. -/
theorem rdParityMatrix_eq_zero_of_gt_of_lt {R : Type*} [Zero R] [One R]
    {b₁ b₂ T i : ℕ} (hi₁ : b₂ < i) (hi₂ : i < b₂ + srQ b₁ b₂ T)
    (r : Fin (T - b₁)) (c : Fin b₂) :
    rdParityMatrix (R := R) b₁ b₂ T i r c = 0 := by
  have hnot1 : ¬ (1 ≤ i ∧ i < b₂) := by omega
  have hnot2 : i ≠ b₂ := by omega
  have hnot3 : ¬ (0 < b₂ ∧ b₂ + srQ b₁ b₂ T ≤ i ∧
      (i - srQ b₁ b₂ T) % b₂ = 0 ∧ (i - srQ b₁ b₂ T) / b₂ ≤ srP b₁ b₂ T) := by omega
  dsimp only [rdParityMatrix]
  simp [hnot1, hnot2, hnot3]

/-- Every block `P'_i` with `i < b₂ + q` vanishes on all rows `r ≥ q` (\S III-B, line 339). -/
theorem rdParityMatrix_eq_zero_of_lt_of_ge_srQ {R : Type*} [Zero R] [One R]
    {b₁ b₂ T i : ℕ} (hi : i < b₂ + srQ b₁ b₂ T) (r : Fin (T - b₁))
    (hr : srQ b₁ b₂ T ≤ r.1) (c : Fin b₂) :
    rdParityMatrix (R := R) b₁ b₂ T i r c = 0 := by
  have hq : 0 < srQ b₁ b₂ T := srQ_pos b₁ b₂ T
  dsimp only [rdParityMatrix]
  split_ifs with h1 h2 h3 h4 h5
  · have hmod : (i - 1) % srQ b₁ b₂ T < srQ b₁ b₂ T := Nat.mod_lt _ hq
    omega
  · rfl
  · omega
  · rfl
  · omega
  · rfl
  · rfl

/-! ### Lemma 2: Invertibility of the Reduced Submatrix of `P'_0` -/

/-- The coordinate permutation bijection `(Fin (b₂ - q) × Fin q) ≃ (Fin q × Fin (b₂ - q))`
underlying the permutation matrix `\tilde{\mathbf{P}}` in the proof of Lemma 2 (lines 351–356). -/
def rdTildeEquiv {q b₂ : ℕ} (hq0 : 0 < q) (hqb : q < b₂) :
    (Fin (b₂ - q) × Fin q) ≃ (Fin q × Fin (b₂ - q)) where
  toFun ur :=
    let u'' := b₂ - q - 1 - ur.1.1
    let v₀ := modSub ur.2.1 u'' q
    let c' := (u'' + v₀) % (b₂ - q)
    (⟨v₀, modSub_lt _ _ hq0⟩, ⟨c', Nat.mod_lt _ (by omega)⟩)
  invFun vc :=
    let u'' := modSub vc.2.1 vc.1.1 (b₂ - q)
    let r₀ := (u'' + vc.1.1) % q
    (⟨b₂ - q - 1 - u'', by
      have hlt : u'' < b₂ - q := modSub_lt _ _ (by omega)
      omega⟩,
     ⟨r₀, Nat.mod_lt _ hq0⟩)
  left_inv := fun ⟨u, r⟩ ↦ by
    have hu : u.1 < b₂ - q := u.2
    have hr : r.1 < q := r.2
    have hbmq : 0 < b₂ - q := by omega
    let u'' := b₂ - q - 1 - u.1
    have hu'' : u'' < b₂ - q := by omega
    let v₀ := modSub r.1 u'' q
    have h1 : modSub ((u'' + v₀) % (b₂ - q)) v₀ (b₂ - q) = u'' := by
      rw [Nat.add_comm u'' v₀]
      exact modSub_add_mod hbmq hu''
    have h2 : (u'' + v₀) % q = r.1 := add_modSub_mod hq0 hr
    ext
    · dsimp only
      rw [h1]
      omega
    · dsimp only
      rw [h1, h2]
  right_inv := fun ⟨v, c⟩ ↦ by
    have hv : v.1 < q := v.2
    have hc : c.1 < b₂ - q := c.2
    have hbmq : 0 < b₂ - q := by omega
    let u'' := modSub c.1 v.1 (b₂ - q)
    have hu'' : u'' < b₂ - q := modSub_lt _ _ hbmq
    have hsub : b₂ - q - 1 - (b₂ - q - 1 - u'') = u'' := by omega
    have h1 : modSub ((u'' + v.1) % q) u'' q = v.1 := modSub_add_mod hq0 hv
    have h2 : (u'' + v.1) % (b₂ - q) = c.1 := by
      rw [Nat.add_comm]
      exact add_modSub_mod hbmq hc
    ext
    · dsimp only
      rw [hsub, h1]
    · dsimp only
      rw [hsub, h1, h2]

/-- The `(b₂ - q) q × q (b₂ - q)` matrix `\tilde{\mathbf{P}}` from the proof of Lemma 2
(line 351). -/
def rdTildeP {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ) :
    Matrix (Fin (b₂ - srQ b₁ b₂ T) × Fin (srQ b₁ b₂ T))
      (Fin (srQ b₁ b₂ T) × Fin (b₂ - srQ b₁ b₂ T)) R :=
  fun ur vc ↦
    let u'' := b₂ - srQ b₁ b₂ T - 1 - ur.1.1
    if ur.2.1 = (u'' + vc.1.1) % srQ b₁ b₂ T ∧
        vc.2.1 = (u'' + vc.1.1) % (b₂ - srQ b₁ b₂ T) then
      1
    else
      0

/-- **Permutation matrix property of `\tilde{\mathbf{P}}` (proof of Lemma 2, lines 356–357)**:
when `q < b₂`, `rdTildeP b₁ b₂ T` has a single `1` in each row and column at the graph of the
bijection `rdTildeEquiv`. -/
theorem rdTildeP_eq_ite_rdTildeEquiv {R : Type*} [Zero R] [One R] {b₁ b₂ T : ℕ}
    (hqb : srQ b₁ b₂ T < b₂)
    (ur : Fin (b₂ - srQ b₁ b₂ T) × Fin (srQ b₁ b₂ T))
    (vc : Fin (srQ b₁ b₂ T) × Fin (b₂ - srQ b₁ b₂ T)) :
    rdTildeP (R := R) b₁ b₂ T ur vc =
      if rdTildeEquiv (srQ_pos b₁ b₂ T) hqb ur = vc then 1 else 0 := by
  have hq0 : 0 < srQ b₁ b₂ T := srQ_pos b₁ b₂ T
  dsimp only [rdTildeP]
  refine ite_eq_ite_of_iff 1 0 ?_
  constructor
  · rintro ⟨hr, hc⟩
    have hv : modSub ur.2.1 (b₂ - srQ b₁ b₂ T - 1 - ur.1.1) (srQ b₁ b₂ T) = vc.1.1 := by
      rw [hr]
      exact modSub_add_mod hq0 vc.1.2
    ext
    · exact hv
    · change (b₂ - srQ b₁ b₂ T - 1 - ur.1.1 +
          modSub ur.2.1 (b₂ - srQ b₁ b₂ T - 1 - ur.1.1) (srQ b₁ b₂ T)) %
          (b₂ - srQ b₁ b₂ T) = vc.2.1
      rw [hv, hc]
  · intro heq
    rw [← heq]
    exact ⟨(add_modSub_mod hq0 ur.2.2).symm, rfl⟩

/-- Top-`q`-rows reduced block `P'_i` (`q × b₂` matrix) obtained by deleting the bottom
`T - b₁ - q` rows from `rdParityMatrix b₁ b₂ T i` (Lemma 2, lines 340–346). -/
def rdTopBlock {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ) (i : ℕ) :
    Matrix (Fin (srQ b₁ b₂ T)) (Fin b₂) R :=
  fun r c ↦
    if 1 ≤ i ∧ i < b₂ then
      if srQ b₁ b₂ T < b₂ ∧ r.1 = (i - 1) % srQ b₁ b₂ T ∧
          c.1 = srQ b₁ b₂ T + (i - 1) % (b₂ - srQ b₁ b₂ T) then
        1
      else
        0
    else if i = b₂ then
      if r.1 = c.1 then 1 else 0
    else
      0

/-- For `i < b₂ + q`, `rdTopBlock b₁ b₂ T i` agrees entrywise with the top `q` rows of
`rdParityMatrix b₁ b₂ T i`. -/
theorem rdTopBlock_eq_rdParityMatrix_castLE {R : Type*} [Zero R] [One R] {b₁ b₂ T i : ℕ}
    (hq_le : srQ b₁ b₂ T ≤ T - b₁) (hi : i < b₂ + srQ b₁ b₂ T)
    (r : Fin (srQ b₁ b₂ T)) (c : Fin b₂) :
    rdTopBlock (R := R) b₁ b₂ T i r c =
      rdParityMatrix (R := R) b₁ b₂ T i (Fin.castLE hq_le r) c := by
  dsimp only [rdTopBlock, rdParityMatrix]
  have hnot3 : ¬ (0 < b₂ ∧ b₂ + srQ b₁ b₂ T ≤ i ∧
      (i - srQ b₁ b₂ T) % b₂ = 0 ∧ (i - srQ b₁ b₂ T) / b₂ ≤ srP b₁ b₂ T) := by omega
  by_cases h1 : 1 ≤ i ∧ i < b₂
  · simp [h1.1, h1.2]
  · by_cases h2 : i = b₂
    · simp [h2, r.2]
    · simp [h1, h2, hnot3]

/-- The `b₂ q × q b₂` matrix obtained by deleting the bottom `T - b₁ - q` rows from each block
`P'_i` in `P'_0` (eq. (9) and Lemma 2, lines 332–342). -/
def rdTopMatrixP0 {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ) :
    Matrix (Fin b₂ × Fin (srQ b₁ b₂ T)) (Fin (srQ b₁ b₂ T) × Fin b₂) R :=
  fun ur vc ↦ rdTopBlock b₁ b₂ T (b₂ + vc.1.1 - ur.1.1) ur.2 vc.2

theorem rdTopMatrixP0_apply {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ)
    (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) (vc : Fin (srQ b₁ b₂ T) × Fin b₂) :
    rdTopMatrixP0 (R := R) b₁ b₂ T ur vc =
      rdTopBlock b₁ b₂ T (b₂ + vc.1.1 - ur.1.1) ur.2 vc.2 :=
  rfl

/-- Forward map of the column-pivot bijection `rdP0Equiv` for `rdTopMatrixP0`. -/
def rdP0ToFun (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ)
    (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) : Fin (srQ b₁ b₂ T) × Fin b₂ :=
  if h : ur.1.1 < srQ b₁ b₂ T then
    (⟨ur.1.1, h⟩, ⟨ur.2.1, Nat.lt_of_lt_of_le ur.2.2 (srQ_le b₁ hb₂ T)⟩)
  else
    have hqb : srQ b₁ b₂ T < b₂ := by
      have := ur.1.2
      omega
    let vc' := rdTildeEquiv (srQ_pos b₁ b₂ T) hqb
      (⟨ur.1.1 - srQ b₁ b₂ T, by omega⟩, ur.2)
    (vc'.1, ⟨srQ b₁ b₂ T + vc'.2.1, by omega⟩)

/-- Inverse map of the column-pivot bijection `rdP0Equiv` for `rdTopMatrixP0`. -/
def rdP0InvFun (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ)
    (vc : Fin (srQ b₁ b₂ T) × Fin b₂) : Fin b₂ × Fin (srQ b₁ b₂ T) :=
  if h : vc.2.1 < srQ b₁ b₂ T then
    (⟨vc.1.1, Nat.lt_of_lt_of_le vc.1.2 (srQ_le b₁ hb₂ T)⟩, ⟨vc.2.1, h⟩)
  else
    have hqb : srQ b₁ b₂ T < b₂ := by
      have := vc.2.2
      omega
    let ur' := (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).symm
      (vc.1, ⟨vc.2.1 - srQ b₁ b₂ T, by omega⟩)
    (⟨srQ b₁ b₂ T + ur'.1.1, by omega⟩, ur'.2)

theorem rdP0ToFun_of_lt {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂)
    (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) (h : ur.1.1 < srQ b₁ b₂ T) :
    rdP0ToFun b₁ hb₂ T ur =
      (⟨ur.1.1, h⟩, ⟨ur.2.1, Nat.lt_of_lt_of_le ur.2.2 (srQ_le b₁ hb₂ T)⟩) := by
  dsimp only [rdP0ToFun]
  simp only [h, ↓reduceDIte]

theorem rdP0ToFun_of_ge {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂)
    (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) (h : ¬ ur.1.1 < srQ b₁ b₂ T) :
    rdP0ToFun b₁ hb₂ T ur =
      let hqb : srQ b₁ b₂ T < b₂ := by
        have := ur.1.2
        omega
      let vc' := rdTildeEquiv (srQ_pos b₁ b₂ T) hqb
        (⟨ur.1.1 - srQ b₁ b₂ T, by omega⟩, ur.2)
      (vc'.1, ⟨srQ b₁ b₂ T + vc'.2.1, by omega⟩) := by
  dsimp only [rdP0ToFun]
  simp only [h, ↓reduceDIte]

theorem rdP0InvFun_of_lt {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂)
    (vc : Fin (srQ b₁ b₂ T) × Fin b₂) (h : vc.2.1 < srQ b₁ b₂ T) :
    rdP0InvFun b₁ hb₂ T vc =
      (⟨vc.1.1, Nat.lt_of_lt_of_le vc.1.2 (srQ_le b₁ hb₂ T)⟩, ⟨vc.2.1, h⟩) := by
  dsimp only [rdP0InvFun]
  simp only [h, ↓reduceDIte]

theorem rdP0InvFun_of_ge {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂)
    (vc : Fin (srQ b₁ b₂ T) × Fin b₂) (h : ¬ vc.2.1 < srQ b₁ b₂ T) :
    rdP0InvFun b₁ hb₂ T vc =
      let hqb : srQ b₁ b₂ T < b₂ := by
        have := vc.2.2
        omega
      let ur' := (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).symm
        (vc.1, ⟨vc.2.1 - srQ b₁ b₂ T, by omega⟩)
      (⟨srQ b₁ b₂ T + ur'.1.1, by omega⟩, ur'.2) := by
  dsimp only [rdP0InvFun]
  simp only [h, ↓reduceDIte]

/-- Full column-pivot bijection `(Fin b₂ × Fin q) ≃ (Fin q × Fin b₂)` for `rdTopMatrixP0`,
combining the identity on the top `q` row blocks / left `q` columns with `rdTildeEquiv` on the
bottom `b₂ - q` row blocks / right `b₂ - q` columns. -/
def rdP0Equiv (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ) :
    (Fin b₂ × Fin (srQ b₁ b₂ T)) ≃ (Fin (srQ b₁ b₂ T) × Fin b₂) where
  toFun := rdP0ToFun b₁ hb₂ T
  invFun := rdP0InvFun b₁ hb₂ T
  left_inv ur := by
    by_cases hu : ur.1.1 < srQ b₁ b₂ T
    · rw [rdP0ToFun_of_lt hb₂ ur hu, rdP0InvFun_of_lt hb₂ _ ur.2.2]
    · rw [rdP0ToFun_of_ge hb₂ ur hu]
      have hqb : srQ b₁ b₂ T < b₂ := by
        have := ur.1.2
        omega
      let ur' : Fin (b₂ - srQ b₁ b₂ T) × Fin (srQ b₁ b₂ T) :=
        (⟨ur.1.1 - srQ b₁ b₂ T, by omega⟩, ur.2)
      let vc' := rdTildeEquiv (srQ_pos b₁ b₂ T) hqb ur'
      have hnot : ¬ (srQ b₁ b₂ T + vc'.2.1 < srQ b₁ b₂ T) := by omega
      rw [rdP0InvFun_of_ge hb₂ _ hnot]
      have hpair :
          (vc'.1, (⟨srQ b₁ b₂ T + vc'.2.1 - srQ b₁ b₂ T, by omega⟩ :
            Fin (b₂ - srQ b₁ b₂ T))) = vc' := by
        ext <;> simp
      have hsymm :
          (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).symm
            (vc'.1, ⟨srQ b₁ b₂ T + vc'.2.1 - srQ b₁ b₂ T, by omega⟩) = ur' := by
        rw [hpair]
        exact (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).symm_apply_apply ur'
      ext
      · change srQ b₁ b₂ T +
            ((rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).symm
              (vc'.1, ⟨srQ b₁ b₂ T + vc'.2.1 - srQ b₁ b₂ T, by omega⟩)).1.1 = ur.1.1
        rw [hsymm]
        dsimp only [ur']
        omega
      · change ((rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).symm
            (vc'.1, ⟨srQ b₁ b₂ T + vc'.2.1 - srQ b₁ b₂ T, by omega⟩)).2.1 = ur.2.1
        rw [hsymm]
  right_inv vc := by
    by_cases hc : vc.2.1 < srQ b₁ b₂ T
    · rw [rdP0InvFun_of_lt hb₂ vc hc, rdP0ToFun_of_lt hb₂ _ vc.1.2]
    · rw [rdP0InvFun_of_ge hb₂ vc hc]
      have hqb : srQ b₁ b₂ T < b₂ := by
        have := vc.2.2
        omega
      let vc' : Fin (srQ b₁ b₂ T) × Fin (b₂ - srQ b₁ b₂ T) :=
        (vc.1, ⟨vc.2.1 - srQ b₁ b₂ T, by omega⟩)
      let ur' := (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).symm vc'
      have hnot : ¬ (srQ b₁ b₂ T + ur'.1.1 < srQ b₁ b₂ T) := by omega
      rw [rdP0ToFun_of_ge hb₂ _ hnot]
      have hpair :
          ((⟨srQ b₁ b₂ T + ur'.1.1 - srQ b₁ b₂ T, by omega⟩ :
            Fin (b₂ - srQ b₁ b₂ T)), ur'.2) = ur' := by
        ext <;> simp
      have happly :
          rdTildeEquiv (srQ_pos b₁ b₂ T) hqb
            (⟨srQ b₁ b₂ T + ur'.1.1 - srQ b₁ b₂ T, by omega⟩, ur'.2) = vc' := by
        rw [hpair]
        exact (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb).apply_symm_apply vc'
      ext
      · change (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb
            (⟨srQ b₁ b₂ T + ur'.1.1 - srQ b₁ b₂ T, by omega⟩, ur'.2)).1.1 = vc.1.1
        rw [happly]
      · change srQ b₁ b₂ T +
            (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb
              (⟨srQ b₁ b₂ T + ur'.1.1 - srQ b₁ b₂ T, by omega⟩, ur'.2)).2.1 = vc.2.1
        rw [happly]
        dsimp only [vc']
        omega

theorem rdP0Equiv_apply_of_lt {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂)
    (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) (h : ur.1.1 < srQ b₁ b₂ T) :
    rdP0Equiv b₁ hb₂ T ur =
      (⟨ur.1.1, h⟩, ⟨ur.2.1, Nat.lt_of_lt_of_le ur.2.2 (srQ_le b₁ hb₂ T)⟩) :=
  rdP0ToFun_of_lt hb₂ ur h

theorem rdP0Equiv_apply_of_ge {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂)
    (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) (h : ¬ ur.1.1 < srQ b₁ b₂ T) :
    rdP0Equiv b₁ hb₂ T ur =
      let hqb : srQ b₁ b₂ T < b₂ := by
        have := ur.1.2
        omega
      let vc' := rdTildeEquiv (srQ_pos b₁ b₂ T) hqb
        (⟨ur.1.1 - srQ b₁ b₂ T, by omega⟩, ur.2)
      (vc'.1, ⟨srQ b₁ b₂ T + vc'.2.1, by omega⟩) :=
  rdP0ToFun_of_ge hb₂ ur h

/-- Entry evaluation of `rdTopMatrixP0` on the left `q` columns (`c.1 < q`) of each block `v`:
`rdTopMatrixP0 b₁ b₂ T (u, r) (v, c) = 1` iff `u.1 = v.1 ∧ r.1 = c.1`. -/
theorem rdTopMatrixP0_apply_of_lt_srQ {R : Type*} [Zero R] [One R] {b₁ b₂ T : ℕ}
    (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) (vc : Fin (srQ b₁ b₂ T) × Fin b₂)
    (hc : vc.2.1 < srQ b₁ b₂ T) :
    rdTopMatrixP0 (R := R) b₁ b₂ T ur vc =
      if ur.1.1 = vc.1.1 ∧ ur.2.1 = vc.2.1 then 1 else 0 := by
  dsimp only [rdTopMatrixP0, rdTopBlock]
  have hv : vc.1.1 < srQ b₁ b₂ T := vc.1.2
  have hu : ur.1.1 < b₂ := ur.1.2
  by_cases huv : ur.1.1 = vc.1.1
  · have hlag : b₂ + vc.1.1 - ur.1.1 = b₂ := by omega
    rw [hlag]
    simp [huv]
  · rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hnot1 : ¬ (1 ≤ b₂ + vc.1.1 - ur.1.1 ∧ b₂ + vc.1.1 - ur.1.1 < b₂) := by omega
      have hnot2 : b₂ + vc.1.1 - ur.1.1 ≠ b₂ := by omega
      simp [hnot1, hnot2, huv]
    · have h1 : 1 ≤ b₂ + vc.1.1 - ur.1.1 ∧ b₂ + vc.1.1 - ur.1.1 < b₂ := by omega
      have hnot_c : vc.2.1 ≠ srQ b₁ b₂ T +
          (b₂ + vc.1.1 - ur.1.1 - 1) % (b₂ - srQ b₁ b₂ T) := by omega
      simp [h1.1, h1.2, hnot_c, huv]

/-- On the bottom `b₂ - q` row blocks (`q ≤ u.1`), `rdTopMatrixP0` agrees with the permutation
matrix `rdTildeP` on the right `b₂ - q` columns (`q ≤ c.1`) and vanishes on the left `q` columns. -/
theorem rdTopMatrixP0_apply_of_ge_srQ {R : Type*} [Zero R] [One R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (ur : Fin b₂ × Fin (srQ b₁ b₂ T)) (hu : srQ b₁ b₂ T ≤ ur.1.1)
    (vc : Fin (srQ b₁ b₂ T) × Fin b₂) :
    rdTopMatrixP0 (R := R) b₁ b₂ T ur vc =
      if rdP0Equiv b₁ hb₂ T ur = vc then 1 else 0 := by
  have hqb : srQ b₁ b₂ T < b₂ := Nat.lt_of_le_of_lt hu ur.1.2
  have hnot_u : ¬ ur.1.1 < srQ b₁ b₂ T := not_lt.mpr hu
  by_cases hc : vc.2.1 < srQ b₁ b₂ T
  · rw [rdTopMatrixP0_apply_of_lt_srQ ur vc hc]
    have hne1 : ur.1.1 ≠ vc.1.1 := by
      have := vc.1.2
      omega
    have hne2 : rdP0Equiv b₁ hb₂ T ur ≠ vc := by
      intro heq
      rw [rdP0Equiv_apply_of_ge hb₂ ur hnot_u] at heq
      have hval := congr_arg (fun p ↦ p.2.1) heq
      dsimp only at hval
      omega
    simp [hne1, hne2]
  · dsimp only [rdTopMatrixP0, rdTopBlock]
    have hi1 : 1 ≤ b₂ + vc.1.1 - ur.1.1 ∧ b₂ + vc.1.1 - ur.1.1 < b₂ := by
      have := vc.1.2
      have := ur.1.2
      omega
    simp only [hi1.1, hi1.2, and_self, ↓reduceIte]
    let ur' : Fin (b₂ - srQ b₁ b₂ T) × Fin (srQ b₁ b₂ T) :=
      (⟨ur.1.1 - srQ b₁ b₂ T, by omega⟩, ur.2)
    let vc' : Fin (srQ b₁ b₂ T) × Fin (b₂ - srQ b₁ b₂ T) :=
      (vc.1, ⟨vc.2.1 - srQ b₁ b₂ T, by omega⟩)
    have hu'' : b₂ + vc.1.1 - ur.1.1 - 1 =
        (b₂ - srQ b₁ b₂ T - 1 - ur'.1.1) + vc'.1.1 := by
      dsimp only [ur', vc']
      have := ur.1.2
      omega
    have hc_eq : (vc.2.1 = srQ b₁ b₂ T +
        (b₂ + vc.1.1 - ur.1.1 - 1) % (b₂ - srQ b₁ b₂ T)) ↔
        vc'.2.1 = ((b₂ - srQ b₁ b₂ T - 1 - ur'.1.1) + vc'.1.1) % (b₂ - srQ b₁ b₂ T) := by
      rw [hu'']
      dsimp only [vc']
      omega
    have htilde := rdTildeP_eq_ite_rdTildeEquiv (R := R) hqb ur' vc'
    dsimp only [rdTildeP] at htilde
    have hequiv :
        rdTildeEquiv (srQ_pos b₁ b₂ T) hqb ur' = vc' ↔ rdP0Equiv b₁ hb₂ T ur = vc := by
      rw [rdP0Equiv_apply_of_ge hb₂ ur hnot_u]
      constructor
      · intro h
        ext
        · exact congr_arg (fun p ↦ p.1.1) h
        · have h2 := congr_arg (fun p ↦ p.2.1) h
          change (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb ur').2.1 = vc.2.1 - srQ b₁ b₂ T at h2
          change srQ b₁ b₂ T + (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb ur').2.1 = vc.2.1
          omega
      · intro h
        ext
        · exact congr_arg (fun p ↦ p.1.1) h
        · have h2 := congr_arg (fun p ↦ p.2.1) h
          change srQ b₁ b₂ T + (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb ur').2.1 = vc.2.1 at h2
          change (rdTildeEquiv (srQ_pos b₁ b₂ T) hqb ur').2.1 = vc.2.1 - srQ b₁ b₂ T
          omega
    have hcond_iff :
        (srQ b₁ b₂ T < b₂ ∧
          ur.2.1 = (b₂ + vc.1.1 - ur.1.1 - 1) % srQ b₁ b₂ T ∧
          vc.2.1 = srQ b₁ b₂ T + (b₂ + vc.1.1 - ur.1.1 - 1) % (b₂ - srQ b₁ b₂ T)) ↔
        (ur'.2.1 = (b₂ - srQ b₁ b₂ T - 1 - ur'.1.1 + vc'.1.1) % srQ b₁ b₂ T ∧
          vc'.2.1 = (b₂ - srQ b₁ b₂ T - 1 - ur'.1.1 + vc'.1.1) % (b₂ - srQ b₁ b₂ T)) := by
      rw [hc_eq, hu'']
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hqb, h1, h2⟩⟩
    rw [ite_eq_ite_of_iff 1 0 hcond_iff, htilde]
    exact ite_eq_ite_of_iff 1 0 hequiv

/-- Reindexed square matrix `M x y = rdTopMatrixP0 b₁ b₂ T x (rdP0Equiv b₁ hb₂ T y)` on
`(Fin b₂ × Fin q) × (Fin b₂ × Fin q)`. -/
def rdPermutedP0 {R : Type*} [Zero R] [One R] (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ) :
    Matrix (Fin b₂ × Fin (srQ b₁ b₂ T)) (Fin b₂ × Fin (srQ b₁ b₂ T)) R :=
  fun x y ↦ rdTopMatrixP0 b₁ b₂ T x (rdP0Equiv b₁ hb₂ T y)

/-- Diagonal entries of `rdPermutedP0` are `1`, and any nonzero off-diagonal entry `(x, y)` has
`x.1.1 < q` and `q ≤ y.1.1`. -/
theorem rdPermutedP0_diag_and_support {R : Type*} [Zero R] [One R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (x y : Fin b₂ × Fin (srQ b₁ b₂ T)) :
    (x = y → rdPermutedP0 (R := R) b₁ hb₂ T x y = 1) ∧
      (x ≠ y → (y.1.1 < srQ b₁ b₂ T ∨ srQ b₁ b₂ T ≤ x.1.1) →
        rdPermutedP0 (R := R) b₁ hb₂ T x y = 0) := by
  constructor
  · rintro rfl
    by_cases hx : x.1.1 < srQ b₁ b₂ T
    · dsimp only [rdPermutedP0]
      rw [rdP0Equiv_apply_of_lt hb₂ x hx,
        rdTopMatrixP0_apply_of_lt_srQ x _ x.2.2]
      simp
    · dsimp only [rdPermutedP0]
      rw [rdTopMatrixP0_apply_of_ge_srQ hb₂ x (not_lt.mp hx)]
      simp
  · intro hne hsupp
    rcases hsupp with hy | hx
    · dsimp only [rdPermutedP0]
      rw [rdP0Equiv_apply_of_lt hb₂ y hy,
        rdTopMatrixP0_apply_of_lt_srQ x _ y.2.2]
      have hnot : ¬ (x.1.1 = y.1.1 ∧ x.2.1 = y.2.1) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp [hnot]
    · dsimp only [rdPermutedP0]
      rw [rdTopMatrixP0_apply_of_ge_srQ hb₂ x hx]
      have hnot : rdP0Equiv b₁ hb₂ T x ≠ rdP0Equiv b₁ hb₂ T y :=
        fun h ↦ hne ((rdP0Equiv b₁ hb₂ T).injective h)
      simp [hnot]

/-- Strictly upper-block nilpotent part `N = rdPermutedP0 - 1`. -/
def rdNilpotentP0 {R : Type*} [CommRing R] (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ) :
    Matrix (Fin b₂ × Fin (srQ b₁ b₂ T)) (Fin b₂ × Fin (srQ b₁ b₂ T)) R :=
  rdPermutedP0 b₁ hb₂ T - 1

/-- `rdNilpotentP0` vanishes unless `x.1.1 < q` and `q ≤ y.1.1`. -/
theorem rdNilpotentP0_eq_zero_of_not_split {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (x y : Fin b₂ × Fin (srQ b₁ b₂ T))
    (h : srQ b₁ b₂ T ≤ x.1.1 ∨ y.1.1 < srQ b₁ b₂ T) :
    rdNilpotentP0 (R := R) b₁ hb₂ T x y = 0 := by
  dsimp only [rdNilpotentP0, Matrix.sub_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · rw [(rdPermutedP0_diag_and_support hb₂ x y).1 hxy]
    simp [hxy]
  · rw [(rdPermutedP0_diag_and_support hb₂ x y).2 hxy h.symm]
    simp [hxy]

/-- Square-zero property `(rdNilpotentP0 b₁ hb₂ T)² = 0`. -/
theorem rdNilpotentP0_mul_self {R : Type*} [CommRing R] {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) :
    rdNilpotentP0 (R := R) b₁ hb₂ T * rdNilpotentP0 (R := R) b₁ hb₂ T = 0 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y.1.1 < srQ b₁ b₂ T
  · rw [rdNilpotentP0_eq_zero_of_not_split hb₂ x y (Or.inr hy), zero_mul]
  · rw [rdNilpotentP0_eq_zero_of_not_split hb₂ y z (Or.inl (not_lt.mp hy)), mul_zero]

/-- Explicit two-sided inverse `1 - rdNilpotentP0` of `rdPermutedP0`. -/
def rdPermutedP0Inv {R : Type*} [CommRing R] (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ) :
    Matrix (Fin b₂ × Fin (srQ b₁ b₂ T)) (Fin b₂ × Fin (srQ b₁ b₂ T)) R :=
  1 - rdNilpotentP0 b₁ hb₂ T

theorem rdPermutedP0_mul_inv {R : Type*} [CommRing R] {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) :
    rdPermutedP0 (R := R) b₁ hb₂ T * rdPermutedP0Inv (R := R) b₁ hb₂ T = 1 := by
  have hM : rdPermutedP0 (R := R) b₁ hb₂ T = 1 + rdNilpotentP0 b₁ hb₂ T := by
    dsimp only [rdNilpotentP0]
    abel
  rw [hM, rdPermutedP0Inv, add_mul, one_mul, mul_sub, mul_one,
    rdNilpotentP0_mul_self hb₂, sub_zero, sub_add_cancel]

theorem rdPermutedP0Inv_mul {R : Type*} [CommRing R] {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) :
    rdPermutedP0Inv (R := R) b₁ hb₂ T * rdPermutedP0 (R := R) b₁ hb₂ T = 1 := by
  have hM : rdPermutedP0 (R := R) b₁ hb₂ T = 1 + rdNilpotentP0 b₁ hb₂ T := by
    dsimp only [rdNilpotentP0]
    abel
  rw [hM, rdPermutedP0Inv, sub_mul, one_mul, mul_add, mul_one,
    rdNilpotentP0_mul_self hb₂, add_zero, add_sub_cancel_right]

/-- Flattened `b₂ q × b₂ q` square matrix representation of `rdTopMatrixP0` (Lemma 2, line 341),
preserving both row-block order `(u, r) ↦ u * q + r` and
column-block order `(v, c) ↦ v * b₂ + c`. -/
def rdFlatTopMatrixP0 {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ) :
    Matrix (Fin (b₂ * srQ b₁ b₂ T)) (Fin (b₂ * srQ b₁ b₂ T)) R :=
  (rdTopMatrixP0 b₁ b₂ T).reindex finProdFinEquiv
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm (srQ b₁ b₂ T) b₂)))

/-- Explicit inverse of `rdFlatTopMatrixP0 b₁ b₂ T`. -/
def rdFlatTopMatrixP0Inv {R : Type*} [CommRing R] (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ) :
    Matrix (Fin (b₂ * srQ b₁ b₂ T)) (Fin (b₂ * srQ b₁ b₂ T)) R :=
  (Matrix.of fun vc ur ↦
    rdPermutedP0Inv b₁ hb₂ T ((rdP0Equiv b₁ hb₂ T).symm vc) ur).reindex
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm (srQ b₁ b₂ T) b₂))) finProdFinEquiv

theorem rdFlatTopMatrixP0_mul_inv {R : Type*} [CommRing R] {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) :
    rdFlatTopMatrixP0 (R := R) b₁ b₂ T * rdFlatTopMatrixP0Inv (R := R) b₁ hb₂ T = 1 := by
  let e₁ := (finProdFinEquiv : Fin b₂ × Fin (srQ b₁ b₂ T) ≃ Fin (b₂ * srQ b₁ b₂ T))
  let e₂ := finProdFinEquiv.trans (finCongr (Nat.mul_comm (srQ b₁ b₂ T) b₂))
  let π := rdP0Equiv b₁ hb₂ T
  ext i j
  simp only [rdFlatTopMatrixP0, rdFlatTopMatrixP0Inv, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
  have hsum :
      (∑ k : Fin (b₂ * srQ b₁ b₂ T),
        rdTopMatrixP0 (R := R) b₁ b₂ T (e₁.symm i) (e₂.symm k) *
          rdPermutedP0Inv b₁ hb₂ T (π.symm (e₂.symm k)) (e₁.symm j)) =
        ∑ y : Fin b₂ × Fin (srQ b₁ b₂ T),
          rdPermutedP0 (R := R) b₁ hb₂ T (e₁.symm i) y *
            rdPermutedP0Inv b₁ hb₂ T y (e₁.symm j) := by
    refine Fintype.sum_equiv (e₂.symm.trans π.symm) _ _ fun k ↦ ?_
    dsimp only [rdPermutedP0, Equiv.trans_apply]
    rw [π.apply_symm_apply]
  rw [hsum]
  have hmul := congr_fun (congr_fun (rdPermutedP0_mul_inv (R := R) (b₁ := b₁) (T := T) hb₂)
    (e₁.symm i)) (e₁.symm j)
  simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
  rw [hmul]
  exact ite_eq_ite_of_iff 1 0 e₁.symm.injective.eq_iff

theorem rdFlatTopMatrixP0Inv_mul {R : Type*} [CommRing R] {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) :
    rdFlatTopMatrixP0Inv (R := R) b₁ hb₂ T * rdFlatTopMatrixP0 (R := R) b₁ b₂ T = 1 := by
  let e₁ := (finProdFinEquiv : Fin b₂ × Fin (srQ b₁ b₂ T) ≃ Fin (b₂ * srQ b₁ b₂ T))
  let e₂ := finProdFinEquiv.trans (finCongr (Nat.mul_comm (srQ b₁ b₂ T) b₂))
  let π := rdP0Equiv b₁ hb₂ T
  ext i j
  simp only [rdFlatTopMatrixP0, rdFlatTopMatrixP0Inv, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
  have hsum :
      (∑ k : Fin (b₂ * srQ b₁ b₂ T),
        rdPermutedP0Inv (R := R) b₁ hb₂ T (π.symm (e₂.symm i)) (e₁.symm k) *
          rdTopMatrixP0 b₁ b₂ T (e₁.symm k) (e₂.symm j)) =
        ∑ y : Fin b₂ × Fin (srQ b₁ b₂ T),
          rdPermutedP0Inv (R := R) b₁ hb₂ T (π.symm (e₂.symm i)) y *
            rdPermutedP0 b₁ hb₂ T y (π.symm (e₂.symm j)) := by
    refine Fintype.sum_equiv e₁.symm _ _ fun k ↦ ?_
    dsimp only [rdPermutedP0]
    rw [π.apply_symm_apply]
  rw [hsum]
  have hmul := congr_fun (congr_fun (rdPermutedP0Inv_mul (R := R) (b₁ := b₁) (T := T) hb₂)
    (π.symm (e₂.symm i))) (π.symm (e₂.symm j))
  simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
  rw [hmul]
  exact ite_eq_ite_of_iff 1 0 (π.symm.injective.eq_iff.trans e₂.symm.injective.eq_iff)

/-- **Lemma 2 (`\label{invertible}`, lines 340–357)**: Constructive `Invertible` instance for the
`b₂ q × b₂ q` matrix `rdFlatTopMatrixP0 b₁ b₂ T` obtained by deleting the bottom `T - b₁ - q`
rows from each block `P'_i` in `P'_0`. -/
@[instance_reducible]
def invertibleRdFlatTopMatrixP0 {R : Type*} [CommRing R] (b₁ : ℕ) {b₂ : ℕ}
    (hb₂ : 0 < b₂) (T : ℕ) :
    Invertible (rdFlatTopMatrixP0 (R := R) b₁ b₂ T) where
  invOf := rdFlatTopMatrixP0Inv b₁ hb₂ T
  invOf_mul_self := rdFlatTopMatrixP0Inv_mul hb₂
  mul_invOf_self := rdFlatTopMatrixP0_mul_inv hb₂

/-- **Lemma 2**: `rdFlatTopMatrixP0 b₁ b₂ T` is a unit in the matrix ring
`Matrix (Fin (b₂ * q)) (Fin (b₂ * q)) R` (in particular over `ZMod 2`). -/
theorem isUnit_rdFlatTopMatrixP0 {R : Type*} [CommRing R] (b₁ : ℕ) {b₂ : ℕ}
    (hb₂ : 0 < b₂) (T : ℕ) :
    IsUnit (rdFlatTopMatrixP0 (R := R) b₁ b₂ T) := by
  let _ := invertibleRdFlatTopMatrixP0 (R := R) b₁ hb₂ T
  exact isUnit_of_invertible _

/-- **Lemma 2**: The determinant of `rdFlatTopMatrixP0 b₁ b₂ T` is a unit. -/
theorem isUnit_det_rdFlatTopMatrixP0 {R : Type*} [CommRing R] (b₁ : ℕ) {b₂ : ℕ}
    (hb₂ : 0 < b₂) (T : ℕ) :
    IsUnit (rdFlatTopMatrixP0 (R := R) b₁ b₂ T).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rdFlatTopMatrixP0 b₁ hb₂ T)

/-- **Lemma 2** over `ZMod 2`: the determinant of `rdFlatTopMatrixP0` is
`1`. -/
theorem det_rdFlatTopMatrixP0_zmod2 (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ) :
    (rdFlatTopMatrixP0 (R := ZMod 2) b₁ b₂ T).det = 1 := by
  have hne : (rdFlatTopMatrixP0 (R := ZMod 2) b₁ b₂ T).det ≠ 0 :=
    (isUnit_det_rdFlatTopMatrixP0 (R := ZMod 2) b₁ hb₂ T).ne_zero
  generalize (rdFlatTopMatrixP0 (R := ZMod 2) b₁ b₂ T).det = d at hne ⊢
  fin_cases d
  · exact (hne rfl).elim
  · rfl

end Papers.arxiv_2509_06912
