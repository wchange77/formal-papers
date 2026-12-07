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

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2509_06912.Basic

/-!
# Section III-A: Construction and Delay Profile of the Source-to-Relay (SR) Code

This module formalizes Section III-A and Lemma 1 of Zhipeng Li, Wenjie Ma, and
Zhifang Zhang, *Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures*
(`arXiv:2509.06912v1`):

1. **Division parameters `p` and `q` (\S III, line 207)**:
   `T - b₁ = p * b₂ + q` with `0 < q ≤ b₂` (`srP`, `srQ`) and `p + 1 = ⌈(T - b₁) / b₂⌉`.
2. **SR parity matrices `P_i` (\S III-A, rules (i)–(iii), lines 213–234)**:
   `srParityMatrix b₁ b₂ T i : Matrix (Fin (T - b₁)) (Fin b₂) R` and systematic convolutional
   encoder `srEncoder b₁ b₂ T`.
3. **Structure of the SR recovery matrix `P_SR` (eq. (6))**:
   Every coordinate `(u, r) ∈ Fin b₁ × Fin (T - b₁)` has a dedicated standard-basis pivot column
   `((r / b₂) * b₁ + u, r % b₂)` in `recoveryMatrix (srParityMatrix b₁ b₂ T) b₁ (T - b₂)`.
4. **Lemma 1 (`\label{SR}`, lines 250–270)**:
   The SR code satisfies the delay profile
   `(b₁, ..., b₁ [b₂ times], 2b₁, ..., 2b₁ [b₂ times], ..., pb₁, ..., pb₁ [b₂ times],`
   `(p+1)b₁, ..., (p+1)b₁ [q times])`, formalized by `srDelayProfile`,
   `hasBurstMatrixDelayProfile_srCode`, `hasDelayProfile_srCode`, and
   `hasDelayProfile_binarySRCode`.
-/

@[expose] public section

namespace Papers.arxiv_2509_06912

open PaperLib.InformationTheory Matrix BigOperators

/-! ### Division Parameters `p` and `q` for `T - b₁ = p * b₂ + q` (`0 < q ≤ b₂`) -/

/-- Quotient parameter `p = (T - b₁ - 1) / b₂` such that `T - b₁ = p * b₂ + q` with
`0 < q ≤ b₂` (\S III, line 207). -/
def srP (b₁ b₂ T : ℕ) : ℕ :=
  (T - b₁ - 1) / b₂

theorem srP_def (b₁ b₂ T : ℕ) : srP b₁ b₂ T = (T - b₁ - 1) / b₂ :=
  rfl

/-- Remainder parameter `q = (T - b₁ - 1) % b₂ + 1 ∈ (0, b₂]` such that `T - b₁ = p * b₂ + q`
(\S III, line 207). -/
def srQ (b₁ b₂ T : ℕ) : ℕ :=
  (T - b₁ - 1) % b₂ + 1

theorem srQ_def (b₁ b₂ T : ℕ) : srQ b₁ b₂ T = (T - b₁ - 1) % b₂ + 1 :=
  rfl

/-- Strict positivity `0 < srQ b₁ b₂ T`. -/
theorem srQ_pos (b₁ b₂ T : ℕ) : 0 < srQ b₁ b₂ T :=
  Nat.succ_pos _

/-- Upper bound `srQ b₁ b₂ T ≤ b₂` whenever `0 < b₂`. -/
theorem srQ_le (b₁ : ℕ) {b₂ : ℕ} (hb₂ : 0 < b₂) (T : ℕ) : srQ b₁ b₂ T ≤ b₂ :=
  Nat.succ_le_of_lt (Nat.mod_lt _ hb₂)

/-- Decomposition `T - b₁ = srP b₁ b₂ T * b₂ + srQ b₁ b₂ T` whenever `b₁ < T`. -/
theorem sub_eq_srP_mul_add_srQ {b₁ : ℕ} (b₂ : ℕ) {T : ℕ} (hTb₁ : b₁ < T) :
    T - b₁ = srP b₁ b₂ T * b₂ + srQ b₁ b₂ T := by
  dsimp only [srP, srQ]
  have hdm : b₂ * ((T - b₁ - 1) / b₂) + (T - b₁ - 1) % b₂ = T - b₁ - 1 :=
    Nat.div_add_mod (T - b₁ - 1) b₂
  rw [Nat.mul_comm] at hdm
  omega

/-- Ceiling identity `srP b₁ b₂ T + 1 = (T - b₁ + b₂ - 1) / b₂` for `0 < b₂` and `b₁ < T`
(\S III, line 207: `p + 1 = ⌈(T - b₁) / b₂⌉`). -/
theorem srP_add_one_eq_ceilDiv {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) (hTb₁ : b₁ < T) :
    srP b₁ b₂ T + 1 = (T - b₁ + b₂ - 1) / b₂ := by
  dsimp only [srP]
  have h1 : T - b₁ + b₂ - 1 = (T - b₁ - 1) + b₂ := by omega
  rw [h1, Nat.add_div_right _ hb₂]

/-- Exact rational ceiling identity `srP b₁ b₂ T + 1 = ⌈(T - b₁) / b₂⌉` (\S III, line 207). -/
theorem srP_add_one_eq_natCeil {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) (hTb₁ : b₁ < T) :
    srP b₁ b₂ T + 1 = ⌈((T - b₁ : ℕ) : ℚ) / (b₂ : ℚ)⌉₊ := by
  symm
  have hb₂q : (0 : ℚ) < (b₂ : ℚ) := by exact_mod_cast hb₂
  have hdecomp := sub_eq_srP_mul_add_srQ b₂ hTb₁
  have hq0 : 0 < srQ b₁ b₂ T := srQ_pos b₁ b₂ T
  have hqle : srQ b₁ b₂ T ≤ b₂ := srQ_le b₁ hb₂ T
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  constructor
  · rw [lt_div_iff₀ hb₂q, Nat.succ_sub_one]
    have hlt : srP b₁ b₂ T * b₂ < T - b₁ := by omega
    exact_mod_cast hlt
  · rw [div_le_iff₀ hb₂q]
    have hle : T - b₁ ≤ (srP b₁ b₂ T + 1) * b₂ := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact_mod_cast hle

/-- Exact equivalence between the integer SR constraint `(srP b₁ b₂ T + 1) * b₁ ≤ T - b₂` and the
paper's rational ceiling constraint `(T - b₂) / b₁ ≥ ⌈(T - b₁) / b₂⌉` (\S III, line 207). -/
theorem srP_cond_iff_rat_div_ge_ceil {b₁ b₂ T : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hTb₁ : b₁ < T) :
    (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂ ↔
      (⌈((T - b₁ : ℕ) : ℚ) / (b₂ : ℚ)⌉₊ : ℚ) ≤ ((T - b₂ : ℕ) : ℚ) / (b₁ : ℚ) := by
  have hb₁q : (0 : ℚ) < (b₁ : ℚ) := by exact_mod_cast hb₁
  rw [← srP_add_one_eq_natCeil hb₂ hTb₁, le_div_iff₀ hb₁q]
  exact_mod_cast Iff.rfl

/-- Uniqueness of `(p, q)` satisfying `T - b₁ = p * b₂ + q` with `0 < q ≤ b₂`. -/
theorem eq_srP_and_eq_srQ_of_decomp {b₁ b₂ T p q : ℕ}
    (hdecomp : T - b₁ = p * b₂ + q) (hq0 : 0 < q) (hqle : q ≤ b₂) :
    p = srP b₁ b₂ T ∧ q = srQ b₁ b₂ T := by
  have hb₂ : 0 < b₂ := Nat.lt_of_lt_of_le hq0 hqle
  have hsub : T - b₁ - 1 = (q - 1) + b₂ * p := by
    rw [Nat.mul_comm]
    omega
  have hlt : q - 1 < b₂ := by omega
  constructor
  · dsimp only [srP]
    rw [hsub, Nat.add_mul_div_left _ _ hb₂, Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]
  · dsimp only [srQ]
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    omega

/-- For any `r ∈ Fin (T - b₁)`, the block index `r.1 / b₂` is at most `srP b₁ b₂ T`. -/
theorem div_le_srP_of_fin {b₁ b₂ T : ℕ} (r : Fin (T - b₁)) :
    r.1 / b₂ ≤ srP b₁ b₂ T :=
  Nat.div_le_div_right (by omega : r.1 ≤ T - b₁ - 1)

/-! ### Section III-A: SR Parity Matrices `P_i` (Rules (i)–(iii)) -/

/-- The `(T - b₁) × b₂` parity matrix `P_i` of the SR code (\S III-A, rules (i)–(iii),
lines 213–234):
- (i) For `i = j * b₁` with `1 ≤ j ≤ p`: `P_{j b₁}` has `I_{b₂}` in rows
  `(j - 1) * b₂ ≤ r < j * b₂` and `0` elsewhere;
- (ii) For `i = (p + 1) * b₁`: `P_{(p + 1) b₁}` has `(I_q  0)` in rows
  `p * b₂ ≤ r < p * b₂ + q = T - b₁` and `0` elsewhere;
- (iii) For all other `i`, `P_i = 0`. -/
def srParityMatrix {R : Type*} [Zero R] [One R] (b₁ b₂ T : ℕ) (i : ℕ) :
    Matrix (Fin (T - b₁)) (Fin b₂) R :=
  fun r c ↦
    if 0 < b₁ ∧ i % b₁ = 0 ∧ 1 ≤ i / b₁ ∧ i / b₁ ≤ srP b₁ b₂ T + 1 ∧
        r.1 = (i / b₁ - 1) * b₂ + c.1 then
      1
    else
      0

/-- Explicit evaluation of `srParityMatrix` at `i = j * b₁` for `1 ≤ j ≤ srP b₁ b₂ T + 1`
(covering rules (i) and (ii) of \S III-A). -/
theorem srParityMatrix_mul_apply {R : Type*} [Zero R] [One R] {b₁ b₂ T j : ℕ}
    (hb₁ : 0 < b₁) (hj₁ : 1 ≤ j) (hj₂ : j ≤ srP b₁ b₂ T + 1)
    (r : Fin (T - b₁)) (c : Fin b₂) :
    srParityMatrix (R := R) b₁ b₂ T (j * b₁) r c =
      if r.1 = (j - 1) * b₂ + c.1 then 1 else 0 := by
  dsimp only [srParityMatrix]
  have hmod : (j * b₁) % b₁ = 0 := Nat.mul_mod_left j b₁
  have hdiv : (j * b₁) / b₁ = j := Nat.mul_div_cancel j hb₁
  simp [hb₁, hmod, hdiv, hj₁, hj₂]

/-- Rule (i) of \S III-A (lines 215–221): for `1 ≤ j ≤ p`, `P_{j b₁}` has `I_{b₂}` in rows
`(j - 1) b₂ .. j b₂ - 1` and `0` elsewhere. -/
theorem srParityMatrix_rule_i {R : Type*} [Zero R] [One R] {b₁ b₂ T j : ℕ}
    (hb₁ : 0 < b₁) (hj₁ : 1 ≤ j) (hj₂ : j ≤ srP b₁ b₂ T)
    (r : Fin (T - b₁)) (c : Fin b₂) :
    srParityMatrix (R := R) b₁ b₂ T (j * b₁) r c =
      if r.1 = (j - 1) * b₂ + c.1 then 1 else 0 :=
  srParityMatrix_mul_apply hb₁ hj₁ (Nat.le_succ_of_le hj₂) r c

/-- Rule (ii) of \S III-A (lines 224–231): for `i = (p + 1) b₁`, `P_{(p + 1) b₁}` has `(I_q  0)`
in rows `p b₂ .. p b₂ + q - 1` and `0` elsewhere. -/
theorem srParityMatrix_rule_ii {R : Type*} [Zero R] [One R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (r : Fin (T - b₁)) (c : Fin b₂) :
    srParityMatrix (R := R) b₁ b₂ T ((srP b₁ b₂ T + 1) * b₁) r c =
      if r.1 = srP b₁ b₂ T * b₂ + c.1 then 1 else 0 := by
  simpa using srParityMatrix_mul_apply (R := R) hb₁ (Nat.le_add_left 1 _) le_rfl r c

/-- Rule (iii) of \S III-A (line 233): when `i` is not a multiple `j * b₁` with
`1 ≤ j ≤ p + 1`, `P_i = 0`. -/
theorem srParityMatrix_eq_zero_of_not_dvd {R : Type*} [Zero R] [One R] {b₁ b₂ T i : ℕ}
    (h : i % b₁ ≠ 0 ∨ i / b₁ = 0 ∨ srP b₁ b₂ T + 1 < i / b₁) :
    srParityMatrix (R := R) b₁ b₂ T i = 0 := by
  ext r c
  dsimp only [srParityMatrix, Matrix.zero_apply]
  rcases h with hmod | hzero | hgt
  · simp [hmod]
  · simp [hzero]
  · have hnot : ¬ i / b₁ ≤ srP b₁ b₂ T + 1 := not_le.mpr hgt
    simp [hnot]

/-- The systematic convolutional encoder `srEncoder` of the SR code (\S III-A, line 213), mapping
message streams `ℕ → Fin (T - b₁) → R` to coded packet streams
`ℕ → Fin ((T - b₁) + b₂) → R` with delay window `T - b₂`. -/
def srEncoder {R : Type*} [CommRing R] (b₁ b₂ T : ℕ) :
    (ℕ → Fin (T - b₁) → R) → (ℕ → Fin ((T - b₁) + b₂) → R) :=
  convEncoder (srParityMatrix b₁ b₂ T) (T - b₂)

/-- Causality of `srEncoder`. -/
theorem isCausalPacketEncoder_srEncoder {R : Type*} [CommRing R] (b₁ b₂ T : ℕ) :
    IsCausalPacketEncoder (srEncoder (R := R) b₁ b₂ T) :=
  isCausalPacketEncoder_convEncoder _ _

/-- Systematicity of `srEncoder`. -/
theorem isSystematicPacketEncoder_srEncoder {R : Type*} [CommRing R] (b₁ b₂ T : ℕ) :
    IsSystematicPacketEncoder (Nat.le_add_right (T - b₁) b₂) (srEncoder (R := R) b₁ b₂ T) :=
  isSystematicPacketEncoder_convEncoder _ _

/-! ### Delay Profile of the SR Code (Lemma 1) -/

/-- The delay profile of the SR code (Lemma 1, lines 250–266):
`srDelayProfile b₁ b₂ T r = (r / b₂ + 1) * b₁`, which takes the value `j * b₁` on the `j`-th block
of `b₂` coordinates (`1 ≤ j ≤ p`) and `(p + 1) * b₁` on the remaining `q` coordinates. -/
def srDelayProfile (b₁ b₂ T : ℕ) (r : Fin (T - b₁)) : ℕ :=
  (r.1 / b₂ + 1) * b₁

@[simp]
theorem srDelayProfile_apply (b₁ b₂ T : ℕ) (r : Fin (T - b₁)) :
    srDelayProfile b₁ b₂ T r = (r.1 / b₂ + 1) * b₁ :=
  rfl

/-- On the `j`-th block `(j - 1) * b₂ ≤ r < j * b₂` (`1 ≤ j ≤ p`), `srDelayProfile` equals
`j * b₁` (the `b₂` repetitions of `j * b₁` in Lemma 1). -/
theorem srDelayProfile_eq_mul_of_mem_block {b₁ b₂ T j : ℕ} (hb₂ : 0 < b₂) (hj : 1 ≤ j)
    (r : Fin (T - b₁)) (hr₁ : (j - 1) * b₂ ≤ r.1) (hr₂ : r.1 < j * b₂) :
    srDelayProfile b₁ b₂ T r = j * b₁ := by
  dsimp only [srDelayProfile]
  have hdiv : r.1 / b₂ = j - 1 := by
    apply le_antisymm
    · exact Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hb₂).mpr hr₂)
    · exact (Nat.le_div_iff_mul_le hb₂).mpr hr₁
  rw [hdiv, Nat.sub_add_cancel hj]

/-- On the final `q` coordinates `p * b₂ ≤ r < T - b₁ = p * b₂ + q`, `srDelayProfile` equals
`(p + 1) * b₁` (the `q` repetitions of `(p + 1) * b₁` in Lemma 1). -/
theorem srDelayProfile_eq_last_block {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂)
    (r : Fin (T - b₁)) (hr : srP b₁ b₂ T * b₂ ≤ r.1) :
    srDelayProfile b₁ b₂ T r = (srP b₁ b₂ T + 1) * b₁ := by
  dsimp only [srDelayProfile]
  have hdiv : r.1 / b₂ = srP b₁ b₂ T :=
    le_antisymm (div_le_srP_of_fin r) ((Nat.le_div_iff_mul_le hb₂).mpr hr)
  rw [hdiv]

/-- Under the SR delay constraint `(p + 1) * b₁ ≤ T - b₂`, every coordinate delay in
`srDelayProfile b₁ b₂ T` is at most `T - b₂`. -/
theorem srDelayProfile_le_sub {b₁ b₂ T : ℕ}
    (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) (r : Fin (T - b₁)) :
    srDelayProfile b₁ b₂ T r ≤ T - b₂ := by
  dsimp only [srDelayProfile]
  exact (Nat.mul_le_mul_right b₁ (Nat.add_le_add_right (div_le_srP_of_fin r) 1)).trans hcond

/-- **Structure of the SR recovery matrix `P_SR` (eq. (6), lines 238–247 & 269)**:
for any burst offset `u ∈ Fin b₁` and message coordinate `r ∈ Fin (T - b₁)`, at column block
`v = (r / b₂) * b₁ + u` and inner column `c = r % b₂`, the column `(v, c)` of
`recoveryMatrix (srParityMatrix b₁ b₂ T) b₁ (T - b₂)` has `1` at row `(u, r)` and `0` at all
other rows `(u', r') ≠ (u, r)`. -/
theorem recoveryBlock_srParityMatrix_pivot {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂)
    (u u' : Fin b₁) (r r' : Fin (T - b₁)) :
    let v : Fin (T - b₂) := ⟨(r.1 / b₂) * b₁ + u.1, by
      have h1 : r.1 / b₂ ≤ srP b₁ b₂ T := div_le_srP_of_fin r
      have h2 : (r.1 / b₂) * b₁ + b₁ ≤ (srP b₁ b₂ T + 1) * b₁ := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right b₁ h1) b₁
      have hu : u.1 < b₁ := u.2
      omega⟩
    let c : Fin b₂ := ⟨r.1 % b₂, Nat.mod_lt r.1 hb₂⟩
    recoveryBlock (srParityMatrix (R := R) b₁ b₂ T) b₁ (T - b₂) u' v r' c =
      if (u', r') = (u, r) then 1 else 0 := by
  intro v c
  have hv_val : v.1 = (r.1 / b₂) * b₁ + u.1 := rfl
  have hc_val : c.1 = r.1 % b₂ := rfl
  have hdiv_le : r.1 / b₂ ≤ srP b₁ b₂ T := div_le_srP_of_fin r
  have hu : u.1 < b₁ := u.2
  have hu' : u'.1 < b₁ := u'.2
  have h2 : (r.1 / b₂ + 1) * b₁ ≤ T - b₂ :=
    (Nat.mul_le_mul_right b₁ (Nat.add_le_add_right hdiv_le 1)).trans hcond
  rw [recoveryBlock_def]
  by_cases hu_eq : u' = u
  · subst hu_eq
    have hi_eq : b₁ + v.1 - u'.1 = (r.1 / b₂ + 1) * b₁ := by
      rw [hv_val, Nat.add_mul, Nat.one_mul]
      omega
    rw [hi_eq]
    simp only [h2, ↓reduceIte]
    rw [srParityMatrix_mul_apply hb₁ (Nat.le_add_left 1 _)
      (Nat.add_le_add_right hdiv_le 1), Nat.add_sub_cancel]
    have hr_decomp : (r.1 / b₂) * b₂ + c.1 = r.1 := by
      rw [hc_val, Nat.mul_comm]
      exact Nat.div_add_mod r.1 b₂
    rw [hr_decomp]
    by_cases hr_eq : r' = r
    · subst hr_eq
      simp
    · have hval_ne : r'.1 ≠ r.1 := fun h ↦ hr_eq (Fin.ext h)
      simp [hr_eq, hval_ne]
  · have hu_val_ne : u'.1 ≠ u.1 := fun h ↦ hu_eq (Fin.ext h)
    have hnot_mod : (b₁ + v.1 - u'.1) % b₁ ≠ 0 := by
      rw [hv_val]
      have heq_mul : b₁ + ((r.1 / b₂) * b₁ + u.1) - u'.1 =
          b₁ * (r.1 / b₂) + (b₁ + u.1 - u'.1) := by
        rw [Nat.mul_comm]
        omega
      rw [heq_mul, Nat.mul_add_mod]
      rcases lt_or_gt_of_ne hu_val_ne with hlt | hgt
      · have hsplit : b₁ + u.1 - u'.1 = (u.1 - u'.1) + b₁ := by omega
        rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u.1 - u'.1 < b₁)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : b₁ + u.1 - u'.1 < b₁)]
        omega
    have hzero : srParityMatrix (R := R) b₁ b₂ T (b₁ + v.1 - u'.1) = 0 :=
      srParityMatrix_eq_zero_of_not_dvd (Or.inl hnot_mod)
    have hne : (u', r') ≠ (u, r) := fun h ↦ hu_eq (congr_arg Prod.fst h)
    rw [hzero]
    simp only [hne, ↓reduceIte]
    split_ifs <;> rfl

/-- Matrix-level burst recovery delay profile theorem for the SR code (proof of Lemma 1,
lines 268–270). -/
theorem hasBurstMatrixDelayProfile_srCode {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) :
    HasBurstMatrixDelayProfile (srParityMatrix (R := R) b₁ b₂ T) b₁ (T - b₂)
      (srDelayProfile b₁ b₂ T) := by
  refine ⟨srDelayProfile_le_sub hcond, fun u r w hw ↦ ?_⟩
  have hdiv_le : r.1 / b₂ ≤ srP b₁ b₂ T := div_le_srP_of_fin r
  have hu : u.1 < b₁ := u.2
  let v : Fin (T - b₂) := ⟨(r.1 / b₂) * b₁ + u.1, by
    have h2 : (r.1 / b₂) * b₁ + b₁ ≤ (srP b₁ b₂ T + 1) * b₁ := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right b₁ hdiv_le) b₁
    omega⟩
  let c : Fin b₂ := ⟨r.1 % b₂, Nat.mod_lt r.1 hb₂⟩
  have hbv : b₁ + v.1 ≤ u.1 + srDelayProfile b₁ b₂ T r := by
    dsimp only [v, srDelayProfile]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hzero := hw v c hbv
  have hcol : (w ᵥ* recoveryMatrix (srParityMatrix (R := R) b₁ b₂ T) b₁ (T - b₂)) (v, c) =
      w (u, r) := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (u, r)]
    · have hpiv := recoveryBlock_srParityMatrix_pivot (R := R) hb₁ hb₂ hcond u u r r
      dsimp only at hpiv
      change w (u, r) * recoveryBlock (srParityMatrix (R := R) b₁ b₂ T) b₁ (T - b₂) u v r c =
        w (u, r)
      rw [hpiv]
      simp
    · intro ur' _ hur'
      have hpiv := recoveryBlock_srParityMatrix_pivot (R := R) hb₁ hb₂ hcond u ur'.1 r ur'.2
      dsimp only at hpiv
      change w ur' *
          recoveryBlock (srParityMatrix (R := R) b₁ b₂ T) b₁ (T - b₂) ur'.1 v ur'.2 c = 0
      rw [hpiv]
      simp [hur']
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rwa [← hcol]

/-- **Lemma 1 (`\label{SR}`, lines 250–270)**: Under `(p + 1) * b₁ ≤ T - b₂`, the SR code defined
by rules (i)–(iii) satisfies the delay profile `srDelayProfile b₁ b₂ T`. -/
theorem hasDelayProfile_srCode {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) :
    HasDelayProfile b₁ (T - b₂) (srEncoder (R := R) b₁ b₂ T) (srDelayProfile b₁ b₂ T) :=
  hasDelayProfile_convEncoder_of_hasBurstMatrixDelayProfile _ _ _ _
    (hasBurstMatrixDelayProfile_srCode hb₁ hb₂ hcond)

/-- Binary specialization of **Lemma 1** over `ZMod 2`. -/
theorem hasDelayProfile_binarySRCode {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) :
    HasDelayProfile b₁ (T - b₂) (srEncoder (R := ZMod 2) b₁ b₂ T) (srDelayProfile b₁ b₂ T) :=
  hasDelayProfile_srCode hb₁ hb₂ hcond

/-- The SR code is a canonical `(b₁, T - b₂)` streaming code (`IsStreamingCode 0 b₁ (T - b₂)`)
in `PaperLib.InformationTheory.StreamingCode.Basic`. -/
theorem isStreamingCode_srCode {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) :
    IsStreamingCode 0 b₁ (T - b₂) (srEncoder (R := R) b₁ b₂ T) :=
  (hasDelayProfile_srCode hb₁ hb₂ hcond).isStreamingCode_zero
    (isCausalPacketEncoder_srEncoder b₁ b₂ T)

/-! ### Modular Subtraction Helper for Cyclic Residue Bijections -/

/-- Given `a, b, m : ℕ`, `(a + m - b % m) % m` computes the unique residue `x < m` such that
`(b + x) % m = a % m`. -/
def modSub (a b m : ℕ) : ℕ :=
  (a + m - b % m) % m

theorem modSub_lt (a b : ℕ) {m : ℕ} (hm : 0 < m) : modSub a b m < m :=
  Nat.mod_lt _ hm

private lemma add_sub_mod_eq_mul (b : ℕ) {m : ℕ} (hm : 0 < m) :
    b + (m - b % m) = m * (b / m + 1) := by
  have hdm := Nat.div_add_mod b m
  have hlt := Nat.mod_lt b hm
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem add_modSub_mod {a b m : ℕ} (hm : 0 < m) (ha : a < m) :
    (b + modSub a b m) % m = a := by
  dsimp only [modSub]
  have hsum : b + (a + m - b % m) = a + m * (b / m + 1) := by
    have := add_sub_mod_eq_mul b hm
    have := Nat.mod_lt b hm
    omega
  rw [Nat.add_mod_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem modSub_add_mod {b x m : ℕ} (hm : 0 < m) (hx : x < m) :
    modSub ((b + x) % m) b m = x := by
  dsimp only [modSub]
  have hlt := Nat.mod_lt b hm
  have hsplit : (b + x) % m + m - b % m = (b + x) % m + (m - b % m) := by omega
  rw [hsplit, Nat.mod_add_mod]
  have hsum : b + x + (m - b % m) = x + m * (b / m + 1) := by
    have := add_sub_mod_eq_mul b hm
    omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

end Papers.arxiv_2509_06912

