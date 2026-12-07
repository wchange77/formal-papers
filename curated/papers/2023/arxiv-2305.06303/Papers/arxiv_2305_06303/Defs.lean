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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Preliminaries: Convolutional Codes, Information Debt, and $i$DOS Codes

This module formalizes the foundational definitions and window-decoding reductions for
time-invariant information-debt-optimal streaming ($i$DOS) codes over a symbol-erasure channel
from M. N. Krishnan, M. Vajha, V. Ramkumar, and P. V. Kumar, *Explicit
Information-Debt-Optimal Streaming Codes With Small Memory* (`arXiv:2305.06303v1`).

## Main declarations

* `Papers.arxiv_2305_06303.ConvCode`: Time-invariant `(n, k, m)` convolutional code specified
  by generator component matrices `G : Fin (m + 1) → Matrix (Fin n) (Fin k) F`.
* `Papers.arxiv_2305_06303.ConvCode.encode`: Encoding of a message stream
  `s : ℕ → Fin k → F` at 1-indexed time slots `t ≥ 1` (with `encode C s 0 = 0`).
* `Papers.arxiv_2305_06303.ErasurePattern` and `Papers.arxiv_2305_06303.numReceived`:
  Symbol erasure pattern `\mathcal{R}_t \subseteq [n]` and received symbol count
  `n_t = |\mathcal{R}_t|`.
* `Papers.arxiv_2305_06303.infoDebt`: Information debt `I(t)` at time slot `t`, satisfying
  `I(0) = 0` and `I(t) = \max\{k - n_t + I(t - 1), 0\}` (`infoDebt_succ_cast_int`).
* `Papers.arxiv_2305_06303.IsZeroDebtWindow` and `Papers.arxiv_2305_06303.zeroDebtTime`:
  Minimal positive zero-debt windows `[\theta_i + 1 : \theta_{i+1}]` and the recursive sequence
  `\theta_i` of zero-debt times.
* `Papers.arxiv_2305_06303.IsAcceptablePattern`: `(n, k, m, \tau)`-acceptable symbol erasure
  patterns and equivalence with `\theta_{i+1} - \theta_i \le \tau + 1`.
* `Papers.arxiv_2305_06303.IsIDOSCode`: Definition of an `(n, k, m, \tau)` $i$DOS code and
  inductive prefix recovery up to any zero-debt time `\theta_i`.
* `Papers.arxiv_2305_06303.IsWorstCaseWindow`, `Papers.arxiv_2305_06303.checkG`,
  `Papers.arxiv_2305_06303.Gdec`, and
  `Papers.arxiv_2305_06303.isIDOSCode_of_Gdec_isUnit_det`: Worst-case window conditions
  (1)--(3), the full window generator matrix `\check{G}`, the `\ell k \times \ell k` window
  decoding matrix `G_{\mathrm{dec}}`, and the fundamental reduction of the $i$DOS property to
  non-singularity of `G_{\mathrm{dec}}` over all worst-case windows.
-/

public section

namespace Papers.arxiv_2305_06303

open Matrix BigOperators

/-! ## Section II.A: Convolutional Codes and Symbol Erasure Patterns -/

/-- A time-invariant `(n, k, m)` convolutional code over `F`, represented by its `m + 1`
generator component matrices `G^{(0)}, ..., G^{(m)}`, each of size `n × k`. Here `G i` represents
`G^{(i)}` for `i ∈ [0 : m]`. -/
@[ext]
structure ConvCode (F : Type*) (n k m : ℕ) where
  /-- The generator matrix components `G^{(i)} ∈ F^{n × k}` for `i ∈ {0, ..., m}`. -/
  G : Fin (m + 1) → Matrix (Fin n) (Fin k) F

namespace ConvCode

variable {F : Type*} {n k m : ℕ}

/-- Encoding of a 1-indexed message stream `s : ℕ → Fin k → F` by a time-invariant `(n, k, m)`
convolutional code `C` at time slot `t : ℕ`. At `t = 0`, `encode C s 0 = 0`; at `t ≥ 1`,
`c(t) = ∑_{i=0}^{\min(m, t-1)} G^{(i)} s(t - i)`, matching `s(t - i) = 0` for `t - i ≤ 0`. -/
def encode [Semiring F] (C : ConvCode F n k m) (s : ℕ → Fin k → F) (t : ℕ) : Fin n → F :=
  ∑ i : Fin (m + 1), if i.val < t then (C.G i).mulVec (s (t - i.val)) else 0

theorem encode_def [Semiring F] (C : ConvCode F n k m) (s : ℕ → Fin k → F) (t : ℕ) :
    C.encode s t = ∑ i : Fin (m + 1), if i.val < t then (C.G i).mulVec (s (t - i.val)) else 0 := by
  rfl

@[simp, grind =]
theorem encode_apply [Semiring F] (C : ConvCode F n k m) (s : ℕ → Fin k → F) (t : ℕ)
    (j : Fin n) :
    C.encode s t j =
      ∑ i : Fin (m + 1), if i.val < t then (C.G i).mulVec (s (t - i.val)) j else 0 := by
  simp only [encode, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

@[simp, grind =]
theorem encode_zero [Semiring F] (C : ConvCode F n k m) (s : ℕ → Fin k → F) :
    C.encode s 0 = 0 := by
  simp [encode]

@[simp, grind =]
theorem encode_zero_stream [Semiring F] (C : ConvCode F n k m) (t : ℕ) :
    C.encode (0 : ℕ → Fin k → F) t = 0 := by
  ext j
  simp [encode_apply]

@[simp]
theorem encode_add [Semiring F] (C : ConvCode F n k m) (s₁ s₂ : ℕ → Fin k → F) (t : ℕ) :
    C.encode (s₁ + s₂) t = C.encode s₁ t + C.encode s₂ t := by
  ext j
  simp only [encode_apply, Pi.add_apply, mulVec_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

@[simp]
theorem encode_neg [Ring F] (C : ConvCode F n k m) (s : ℕ → Fin k → F) (t : ℕ) :
    C.encode (-s) t = -C.encode s t := by
  ext j
  simp only [encode_apply, Pi.neg_apply, mulVec_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

@[simp]
theorem encode_sub [Ring F] (C : ConvCode F n k m) (s₁ s₂ : ℕ → Fin k → F) (t : ℕ) :
    C.encode (s₁ - s₂) t = C.encode s₁ t - C.encode s₂ t := by
  rw [sub_eq_add_neg, encode_add, encode_neg, ← sub_eq_add_neg]

@[simp]
theorem encode_one [Semiring F] (C : ConvCode F n k m) (s : ℕ → Fin k → F) :
    C.encode s 1 = (C.G 0).mulVec (s 1) := by
  ext j
  rw [encode_apply, Fin.sum_univ_succ]
  simp

/-- For a unit-memory (`m = 1`) convolutional code and `t ≥ 2`,
`c(t) = G^{(1)} s(t - 1) + G^{(0)} s(t)`. -/
theorem encode_unitMem_of_two_le [Semiring F] (C : ConvCode F n k 1) (s : ℕ → Fin k → F)
    {t : ℕ} (ht : 2 ≤ t) :
    C.encode s t = (C.G 1).mulVec (s (t - 1)) + (C.G 0).mulVec (s t) := by
  ext j
  rw [encode_apply, Fin.sum_univ_two]
  have h0 : (0 : ℕ) < t := by omega
  have h1 : (1 : ℕ) < t := by omega
  simp [h0, h1, add_comm]

end ConvCode

/-- A symbol erasure pattern over `n` code symbols per time slot: at each time slot `t : ℕ`,
`R t ⊆ Fin n` is the set `\mathcal{R}_t` of non-erased symbol indices received by the decoder. -/
abbrev ErasurePattern (n : ℕ) : Type := ℕ → Finset (Fin n)

/-- The number `n_t = |\mathcal{R}_t|` of non-erased code symbols received in time slot `t`. -/
def numReceived {n : ℕ} (R : ErasurePattern n) (t : ℕ) : ℕ := (R t).card

@[simp, grind =]
theorem numReceived_def {n : ℕ} (R : ErasurePattern n) (t : ℕ) :
    numReceived R t = (R t).card := by
  rfl

theorem numReceived_le {n : ℕ} (R : ErasurePattern n) (t : ℕ) :
    numReceived R t ≤ n := by
  simpa [numReceived] using (R t).card_le_univ

/-! ## Section II.B: Information Debt and Zero-Debt Times -/

/-- The information debt `I(t)` at time slot `t` for message dimension `k` and symbol erasure
pattern `R`: `I(0) = 0` and `I(t + 1) = (I(t) + k) - |\mathcal{R}_{t+1}|` in `ℕ`. -/
def infoDebt {n : ℕ} (k : ℕ) (R : ErasurePattern n) : ℕ → ℕ
  | 0 => 0
  | t + 1 => (infoDebt k R t + k) - (R (t + 1)).card

@[simp, grind =]
theorem infoDebt_zero {n : ℕ} (k : ℕ) (R : ErasurePattern n) :
    infoDebt k R 0 = 0 := by
  rfl

@[simp, grind =]
theorem infoDebt_succ {n : ℕ} (k : ℕ) (R : ErasurePattern n) (t : ℕ) :
    infoDebt k R (t + 1) = (infoDebt k R t + k) - (R (t + 1)).card := by
  rfl

/-- In `ℤ`, the information debt satisfies `I(t) = \max\{k - n_t + I(t - 1), 0\}` for every
time slot `t ≥ 1`. -/
theorem infoDebt_succ_cast_int {n : ℕ} (k : ℕ) (R : ErasurePattern n) (t : ℕ) :
    ((infoDebt k R (t + 1) : ℤ)) =
      max ((k : ℤ) - ((R (t + 1)).card : ℤ) + (infoDebt k R t : ℤ)) 0 := by
  rw [infoDebt_succ]
  omega

/-- A time interval `[\theta + 1 : \theta + \ell]` of length `\ell \ge 1` is a minimal zero-debt
window for `(k, R)` if `I(\theta) = 0`, `I(\theta + \ell') > 0` for all `1 \le \ell' < \ell`, and
`I(\theta + \ell) = 0`. -/
def IsZeroDebtWindow {n : ℕ} (k : ℕ) (R : ErasurePattern n) (θ ℓ : ℕ) : Prop :=
  0 < ℓ ∧ infoDebt k R θ = 0 ∧
    (∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ → 0 < infoDebt k R (θ + ℓ')) ∧
    infoDebt k R (θ + ℓ) = 0

theorem isZeroDebtWindow_def {n : ℕ} (k : ℕ) (R : ErasurePattern n) (θ ℓ : ℕ) :
    IsZeroDebtWindow k R θ ℓ ↔
      0 < ℓ ∧ infoDebt k R θ = 0 ∧
        (∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ → 0 < infoDebt k R (θ + ℓ')) ∧
        infoDebt k R (θ + ℓ) = 0 := Iff.rfl

/-- The sequence `\theta_i` of zero-debt time slots: `\theta_0 = 0` and
`\theta_{i+1} = \inf\{t > \theta_i \mid I(t) = 0\}` (defaulting to `0` if no future zero-debt
time exists). -/
noncomputable def zeroDebtTime {n : ℕ} (k : ℕ) (R : ErasurePattern n) : ℕ → ℕ
  | 0 => 0
  | i + 1 => by
      classical
      exact if h : ∃ t > zeroDebtTime k R i, infoDebt k R t = 0 then Nat.find h else 0

@[simp, grind =]
theorem zeroDebtTime_zero {n : ℕ} (k : ℕ) (R : ErasurePattern n) :
    zeroDebtTime k R 0 = 0 := by
  rfl

theorem zeroDebtTime_succ_of_exists {n : ℕ} (k : ℕ) (R : ErasurePattern n) (i : ℕ)
    (h : ∃ t > zeroDebtTime k R i, infoDebt k R t = 0) :
    zeroDebtTime k R (i + 1) = by classical exact Nat.find h := by
  simp [zeroDebtTime, h]

theorem zeroDebtTime_lt_succ_of_exists {n : ℕ} (k : ℕ) (R : ErasurePattern n) (i : ℕ)
    (h : ∃ t > zeroDebtTime k R i, infoDebt k R t = 0) :
    zeroDebtTime k R i < zeroDebtTime k R (i + 1) := by
  classical
  rw [zeroDebtTime_succ_of_exists k R i h]
  exact (Nat.find_spec h).1

theorem infoDebt_zeroDebtTime_succ_of_exists {n : ℕ} (k : ℕ) (R : ErasurePattern n) (i : ℕ)
    (h : ∃ t > zeroDebtTime k R i, infoDebt k R t = 0) :
    infoDebt k R (zeroDebtTime k R (i + 1)) = 0 := by
  classical
  rw [zeroDebtTime_succ_of_exists k R i h]
  exact (Nat.find_spec h).2

theorem zeroDebtTime_succ_le_of_gt {n : ℕ} (k : ℕ) (R : ErasurePattern n) (i t : ℕ)
    (ht : zeroDebtTime k R i < t) (h0 : infoDebt k R t = 0) :
    zeroDebtTime k R (i + 1) ≤ t := by
  classical
  have hex : ∃ t' > zeroDebtTime k R i, infoDebt k R t' = 0 := ⟨t, ht, h0⟩
  rw [zeroDebtTime_succ_of_exists k R i hex]
  exact Nat.find_min' hex ⟨ht, h0⟩

theorem infoDebt_pos_of_between_zeroDebtTime {n : ℕ} (k : ℕ) (R : ErasurePattern n) (i t : ℕ)
    (h1 : zeroDebtTime k R i < t) (h2 : t < zeroDebtTime k R (i + 1)) :
    0 < infoDebt k R t := by
  by_contra hnp
  have h0 : infoDebt k R t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hnp)
  have hle := zeroDebtTime_succ_le_of_gt k R i t h1 h0
  omega

/-! ## Section II.C: Acceptable Erasure Patterns, Window Sums, and $i$DOS Codes -/

/-- A symbol erasure pattern `R` is `(n, k, m, \tau)`-acceptable if:
(1) `I(t) \le m k` for all `t \ge 1`, and
(2) after any zero-debt time slot `t` with `I(t) = 0`, the information debt returns to zero within
at most `\tau + 1` time slots (`\theta_{i+1} - \theta_i \le \tau + 1`). -/
def IsAcceptablePattern (n k m τ : ℕ) (R : ErasurePattern n) : Prop :=
  (∀ t : ℕ, 1 ≤ t → infoDebt k R t ≤ m * k) ∧
    (∀ t : ℕ, infoDebt k R t = 0 → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ τ + 1 ∧ infoDebt k R (t + ℓ) = 0)

theorem isAcceptablePattern_def (n k m τ : ℕ) (R : ErasurePattern n) :
    IsAcceptablePattern n k m τ R ↔
      (∀ t : ℕ, 1 ≤ t → infoDebt k R t ≤ m * k) ∧
        (∀ t : ℕ, infoDebt k R t = 0 →
          ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ τ + 1 ∧ infoDebt k R (t + ℓ) = 0) :=
  Iff.rfl

theorem infoDebt_zeroDebtTime_eq_zero_of_recurrent {n k τ : ℕ} {R : ErasurePattern n}
    (hrec : ∀ t : ℕ, infoDebt k R t = 0 → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ τ + 1 ∧ infoDebt k R (t + ℓ) = 0)
    (i : ℕ) :
    infoDebt k R (zeroDebtTime k R i) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rcases hrec (zeroDebtTime k R i) ih with ⟨ℓ, hℓ1, _, hℓ0⟩
      refine infoDebt_zeroDebtTime_succ_of_exists k R i ⟨zeroDebtTime k R i + ℓ, ?_, hℓ0⟩
      omega

theorem zeroDebtTime_lt_succ_of_recurrent {n k τ : ℕ} {R : ErasurePattern n}
    (hrec : ∀ t : ℕ, infoDebt k R t = 0 → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ τ + 1 ∧ infoDebt k R (t + ℓ) = 0)
    (i : ℕ) :
    zeroDebtTime k R i < zeroDebtTime k R (i + 1) := by
  have h0 := infoDebt_zeroDebtTime_eq_zero_of_recurrent hrec i
  rcases hrec (zeroDebtTime k R i) h0 with ⟨ℓ, hℓ1, _, hℓ0⟩
  refine zeroDebtTime_lt_succ_of_exists k R i ⟨zeroDebtTime k R i + ℓ, ?_, hℓ0⟩
  omega

theorem zeroDebtTime_sub_bounds_of_recurrent {n k τ : ℕ} {R : ErasurePattern n}
    (hrec : ∀ t : ℕ, infoDebt k R t = 0 → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ τ + 1 ∧ infoDebt k R (t + ℓ) = 0)
    (i : ℕ) :
    1 ≤ zeroDebtTime k R (i + 1) - zeroDebtTime k R i ∧
      zeroDebtTime k R (i + 1) - zeroDebtTime k R i ≤ τ + 1 := by
  have h0 := infoDebt_zeroDebtTime_eq_zero_of_recurrent hrec i
  have hlt := zeroDebtTime_lt_succ_of_recurrent hrec i
  rcases hrec (zeroDebtTime k R i) h0 with ⟨ℓ, hℓ1, hℓ2, hℓ0⟩
  have hle : zeroDebtTime k R (i + 1) ≤ zeroDebtTime k R i + ℓ :=
    zeroDebtTime_succ_le_of_gt k R i (zeroDebtTime k R i + ℓ) (by omega) hℓ0
  omega

theorem isZeroDebtWindow_zeroDebtTime_of_recurrent {n k τ : ℕ} {R : ErasurePattern n}
    (hrec : ∀ t : ℕ, infoDebt k R t = 0 → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ τ + 1 ∧ infoDebt k R (t + ℓ) = 0)
    (i : ℕ) :
    IsZeroDebtWindow k R (zeroDebtTime k R i)
      (zeroDebtTime k R (i + 1) - zeroDebtTime k R i) := by
  have hlt := zeroDebtTime_lt_succ_of_recurrent hrec i
  refine ⟨by omega, infoDebt_zeroDebtTime_eq_zero_of_recurrent hrec i, ?_, ?_⟩
  · intro ℓ' h1 h2
    exact infoDebt_pos_of_between_zeroDebtTime k R i (zeroDebtTime k R i + ℓ')
      (by omega) (by omega)
  · have heq : zeroDebtTime k R i + (zeroDebtTime k R (i + 1) - zeroDebtTime k R i) =
        zeroDebtTime k R (i + 1) := by omega
    rw [heq]
    exact infoDebt_zeroDebtTime_eq_zero_of_recurrent hrec (i + 1)

private theorem le_zeroDebtTime_of_step {n k : ℕ} {R : ErasurePattern n}
    (hstep : ∀ i : ℕ, 1 ≤ zeroDebtTime k R (i + 1) - zeroDebtTime k R i) (i : ℕ) :
    i ≤ zeroDebtTime k R i := by
  induction i with
  | zero => simp
  | succ i ih =>
      have h := hstep i
      omega

private theorem exists_zeroDebtTime_eq_of_le {n k : ℕ} {R : ErasurePattern n}
    {t : ℕ} (ht0 : infoDebt k R t = 0) :
    ∀ i : ℕ, t ≤ zeroDebtTime k R i → ∃ j ≤ i, zeroDebtTime k R j = t
  | 0, hle => ⟨0, le_rfl, (Nat.le_zero.mp hle).symm⟩
  | i + 1, hle => by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact ⟨i + 1, le_rfl, rfl⟩
      · have hle' : t ≤ zeroDebtTime k R i := by
          by_contra hgt
          have hpos := infoDebt_pos_of_between_zeroDebtTime k R i t (by omega) hlt
          omega
        rcases exists_zeroDebtTime_eq_of_le ht0 i hle' with ⟨j, hj, rfl⟩
        exact ⟨j, Nat.le_succ_of_le hj, rfl⟩

/-- Equivalence between `IsAcceptablePattern` and the `\theta_i = zeroDebtTime k R i` formulation
with `1 \le \theta_{i+1} - \theta_i \le \tau + 1` for all `i \in \mathbb{N}`. -/
theorem isAcceptablePattern_iff_zeroDebtTime (n k m τ : ℕ) (R : ErasurePattern n) :
    IsAcceptablePattern n k m τ R ↔
      (∀ t : ℕ, 1 ≤ t → infoDebt k R t ≤ m * k) ∧
        (∀ i : ℕ, infoDebt k R (zeroDebtTime k R i) = 0 ∧
          1 ≤ zeroDebtTime k R (i + 1) - zeroDebtTime k R i ∧
          zeroDebtTime k R (i + 1) - zeroDebtTime k R i ≤ τ + 1) := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i => ⟨infoDebt_zeroDebtTime_eq_zero_of_recurrent h2 i,
    zeroDebtTime_sub_bounds_of_recurrent h2 i⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  intro t ht0
  have hle : t ≤ zeroDebtTime k R t :=
    le_zeroDebtTime_of_step (fun i => (h2 i).2.1) t
  rcases exists_zeroDebtTime_eq_of_le ht0 t hle with ⟨j, _, rfl⟩
  refine ⟨zeroDebtTime k R (j + 1) - zeroDebtTime k R j, (h2 j).2.1, (h2 j).2.2, ?_⟩
  have heq : zeroDebtTime k R j + (zeroDebtTime k R (j + 1) - zeroDebtTime k R j) =
      zeroDebtTime k R (j + 1) := by
    have := (h2 j).2.1
    omega
  rw [heq]
  exact (h2 (j + 1)).1

/-- In an acceptable pattern, every minimal zero-debt window `[\theta + 1 : \theta + \ell]` is of
the form `\theta = \theta_i` and `\theta + \ell = \theta_{i+1}` for some `i : ℕ`. -/
theorem isZeroDebtWindow_iff_exists_zeroDebtTime {n k m τ : ℕ} {R : ErasurePattern n}
    (hacc : IsAcceptablePattern n k m τ R) (θ ℓ : ℕ) :
    IsZeroDebtWindow k R θ ℓ ↔
      ∃ i : ℕ, θ = zeroDebtTime k R i ∧
        ℓ = zeroDebtTime k R (i + 1) - zeroDebtTime k R i := by
  refine ⟨fun hw => ?_, ?_⟩
  · have hθ0 : infoDebt k R θ = 0 := hw.2.1
    have hstep : ∀ i : ℕ, 1 ≤ zeroDebtTime k R (i + 1) - zeroDebtTime k R i :=
      fun i => (zeroDebtTime_sub_bounds_of_recurrent hacc.2 i).1
    rcases exists_zeroDebtTime_eq_of_le hθ0 θ (le_zeroDebtTime_of_step hstep θ) with ⟨i, _, hi⟩
    refine ⟨i, hi.symm, ?_⟩
    subst hi
    have hlt : zeroDebtTime k R i < zeroDebtTime k R i + ℓ := by
      have := hw.1
      omega
    have hle1 : zeroDebtTime k R (i + 1) ≤ zeroDebtTime k R i + ℓ :=
      zeroDebtTime_succ_le_of_gt k R i (zeroDebtTime k R i + ℓ) hlt hw.2.2.2
    have hle2 : zeroDebtTime k R i + ℓ ≤ zeroDebtTime k R (i + 1) := by
      by_contra hgt
      have hlt' : zeroDebtTime k R i < zeroDebtTime k R (i + 1) :=
        zeroDebtTime_lt_succ_of_recurrent hacc.2 i
      have hpos := hw.2.2.1 (zeroDebtTime k R (i + 1) - zeroDebtTime k R i)
        (by omega) (by omega)
      have heq : zeroDebtTime k R i + (zeroDebtTime k R (i + 1) - zeroDebtTime k R i) =
          zeroDebtTime k R (i + 1) := by omega
      rw [heq, infoDebt_zeroDebtTime_eq_zero_of_recurrent hacc.2 (i + 1)] at hpos
      omega
    omega
  · rintro ⟨i, rfl, rfl⟩
    exact isZeroDebtWindow_zeroDebtTime_of_recurrent hacc.2 i

/-- Telescoping identity for information debt over an interval `[\theta + 1 : \theta + \ell']`
starting from `I(\theta) = 0` on which `I(\theta + t) > 0` for all `1 \le t \le \ell'`. -/
theorem infoDebt_add_sum_Icc_eq {n : ℕ} (k : ℕ) (R : ErasurePattern n) (θ ℓ' : ℕ)
    (h0 : infoDebt k R θ = 0)
    (hpos : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ' → 0 < infoDebt k R (θ + t)) :
    infoDebt k R (θ + ℓ') + ∑ t ∈ Finset.Icc 1 ℓ', (R (θ + t)).card = ℓ' * k := by
  induction ℓ' with
  | zero =>
      simp [h0]
  | succ ℓ' ih =>
      have ih' := ih (fun t ht1 ht2 => hpos t ht1 (Nat.le_succ_of_le ht2))
      have hpos_top : 0 < infoDebt k R (θ + (ℓ' + 1)) :=
        hpos (ℓ' + 1) (by omega) le_rfl
      have hstep : infoDebt k R (θ + (ℓ' + 1)) =
          (infoDebt k R (θ + ℓ') + k) - (R (θ + (ℓ' + 1))).card := by
        rw [← Nat.add_assoc, infoDebt_succ]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ' + 1), Nat.succ_mul]
      omega

theorem window_length_bounds_of_isZeroDebtWindow {n k m τ θ ℓ : ℕ} {R : ErasurePattern n}
    (hacc : IsAcceptablePattern n k m τ R) (hw : IsZeroDebtWindow k R θ ℓ) :
    1 ≤ ℓ ∧ ℓ ≤ τ + 1 := by
  rcases hacc.2 θ hw.2.1 with ⟨ℓ₀, h1, h2, h0⟩
  refine ⟨hw.1, ?_⟩
  by_contra hgt
  have hpos := hw.2.2.1 ℓ₀ h1 (by omega)
  omega

theorem infoDebt_add_sum_Icc_eq_of_isZeroDebtWindow {n k θ ℓ ℓ' : ℕ} {R : ErasurePattern n}
    (hw : IsZeroDebtWindow k R θ ℓ) (hℓ' : ℓ' < ℓ) :
    infoDebt k R (θ + ℓ') + ∑ t ∈ Finset.Icc 1 ℓ', (R (θ + t)).card = ℓ' * k :=
  infoDebt_add_sum_Icc_eq k R θ ℓ' hw.2.1 fun t ht1 ht2 =>
    hw.2.2.1 t ht1 (Nat.lt_of_le_of_lt ht2 hℓ')

theorem sum_Icc_bounds_of_isZeroDebtWindow {n k m τ θ ℓ ℓ' : ℕ} {R : ErasurePattern n}
    (hacc : IsAcceptablePattern n k m τ R) (hw : IsZeroDebtWindow k R θ ℓ)
    (h1 : 1 ≤ ℓ') (h2 : ℓ' < ℓ) :
    ℓ' * k - m * k ≤ ∑ t ∈ Finset.Icc 1 ℓ', (R (θ + t)).card ∧
      ∑ t ∈ Finset.Icc 1 ℓ', (R (θ + t)).card < ℓ' * k := by
  have hsum := infoDebt_add_sum_Icc_eq_of_isZeroDebtWindow hw h2
  have hpos := hw.2.2.1 ℓ' h1 h2
  have hle := hacc.1 (θ + ℓ') (by omega)
  omega

theorem sum_Icc_bounds_unitMem_of_isZeroDebtWindow {n k τ θ ℓ ℓ' : ℕ} {R : ErasurePattern n}
    (hacc : IsAcceptablePattern n k 1 τ R) (hw : IsZeroDebtWindow k R θ ℓ)
    (h1 : 1 ≤ ℓ') (h2 : ℓ' < ℓ) :
    (ℓ' - 1) * k ≤ ∑ t ∈ Finset.Icc 1 ℓ', (R (θ + t)).card ∧
      ∑ t ∈ Finset.Icc 1 ℓ', (R (θ + t)).card < ℓ' * k := by
  have hb := sum_Icc_bounds_of_isZeroDebtWindow hacc hw h1 h2
  simpa [Nat.sub_one_mul] using hb

theorem card_last_ge_of_isZeroDebtWindow {n k θ ℓ : ℕ} {R : ErasurePattern n}
    (hw : IsZeroDebtWindow k R θ ℓ) :
    k ≤ ℓ * k - ∑ t ∈ Finset.Icc 1 (ℓ - 1), (R (θ + t)).card ∧
      ℓ * k - ∑ t ∈ Finset.Icc 1 (ℓ - 1), (R (θ + t)).card ≤ (R (θ + ℓ)).card := by
  have hℓ : 0 < ℓ := hw.1
  have hsum := infoDebt_add_sum_Icc_eq_of_isZeroDebtWindow hw (by omega : ℓ - 1 < ℓ)
  have hzero : infoDebt k R (θ + ℓ) = 0 := hw.2.2.2
  have hstep : infoDebt k R (θ + ℓ) =
      (infoDebt k R (θ + (ℓ - 1)) + k) - (R (θ + ℓ)).card := by
    have heq : θ + ℓ = (θ + (ℓ - 1)) + 1 := by omega
    rw [heq, infoDebt_succ]
  have hmul : ℓ * k = (ℓ - 1) * k + k := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ℓ), Nat.add_mul, Nat.one_mul]
  omega

theorem mul_le_sum_Icc_of_isZeroDebtWindow {n k θ ℓ : ℕ} {R : ErasurePattern n}
    (hw : IsZeroDebtWindow k R θ ℓ) :
    ℓ * k ≤ ∑ t ∈ Finset.Icc 1 ℓ, (R (θ + t)).card := by
  have hℓ : 1 ≤ ℓ := hw.1
  have hlast := card_last_ge_of_isZeroDebtWindow hw
  have hsplit : ∑ t ∈ Finset.Icc 1 ℓ, (R (θ + t)).card =
      (∑ t ∈ Finset.Icc 1 (ℓ - 1), (R (θ + t)).card) + (R (θ + ℓ)).card := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (ℓ - 1) + 1), Nat.sub_add_cancel hℓ]
  omega

/-- Definition 1: An `(n, k, m)` convolutional code `C` is an `(n, k, m, \tau)` $i$DOS code if
for every `(n, k, m, \tau)`-acceptable erasure pattern `R` and every zero-debt window
`[\theta + 1 : \theta + \ell]`, the message symbols `s(\theta + 1), ..., s(\theta + \ell)` are
uniquely recoverable from the past messages `s(1), ..., s(\theta)` and the non-erased code
symbols received during `[\theta + 1 : \theta + \ell]`. -/
def IsIDOSCode {F : Type*} [Semiring F] {n k m : ℕ} (C : ConvCode F n k m) (τ : ℕ) : Prop :=
  ∀ (R : ErasurePattern n), IsAcceptablePattern n k m τ R →
    ∀ (θ ℓ : ℕ), IsZeroDebtWindow k R θ ℓ →
      ∀ (s₁ s₂ : ℕ → Fin k → F),
        (∀ t : ℕ, 1 ≤ t → t ≤ θ → s₁ t = s₂ t) →
        (∀ t : ℕ, 1 ≤ t → t ≤ ℓ → ∀ j ∈ R (θ + t),
          C.encode s₁ (θ + t) j = C.encode s₂ (θ + t) j) →
        ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → s₁ (θ + t) = s₂ (θ + t)

theorem isIDOSCode_def {F : Type*} [Semiring F] {n k m : ℕ} (C : ConvCode F n k m) (τ : ℕ) :
    IsIDOSCode C τ ↔
      ∀ (R : ErasurePattern n), IsAcceptablePattern n k m τ R →
        ∀ (θ ℓ : ℕ), IsZeroDebtWindow k R θ ℓ →
          ∀ (s₁ s₂ : ℕ → Fin k → F),
            (∀ t : ℕ, 1 ≤ t → t ≤ θ → s₁ t = s₂ t) →
            (∀ t : ℕ, 1 ≤ t → t ≤ ℓ → ∀ j ∈ R (θ + t),
              C.encode s₁ (θ + t) j = C.encode s₂ (θ + t) j) →
            ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → s₁ (θ + t) = s₂ (θ + t) :=
  Iff.rfl

/-- Equivalence of `IsIDOSCode` with window recovery at every consecutive pair of zero-debt
times `(\theta_i, \theta_{i+1})`. -/
theorem isIDOSCode_iff_zeroDebtTime {F : Type*} [Semiring F] {n k m : ℕ}
    (C : ConvCode F n k m) (τ : ℕ) :
    IsIDOSCode C τ ↔
      ∀ (R : ErasurePattern n), IsAcceptablePattern n k m τ R →
        ∀ (i : ℕ) (s₁ s₂ : ℕ → Fin k → F),
          (∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R i → s₁ t = s₂ t) →
          (∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R (i + 1) - zeroDebtTime k R i →
            ∀ j ∈ R (zeroDebtTime k R i + t),
              C.encode s₁ (zeroDebtTime k R i + t) j =
                C.encode s₂ (zeroDebtTime k R i + t) j) →
          ∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R (i + 1) - zeroDebtTime k R i →
            s₁ (zeroDebtTime k R i + t) = s₂ (zeroDebtTime k R i + t) := by
  refine ⟨fun hC R hacc i => hC R hacc (zeroDebtTime k R i)
    (zeroDebtTime k R (i + 1) - zeroDebtTime k R i)
    (isZeroDebtWindow_zeroDebtTime_of_recurrent hacc.2 i),
    fun hC R hacc θ ℓ hw => ?_⟩
  rcases (isZeroDebtWindow_iff_exists_zeroDebtTime hacc θ ℓ).mp hw with ⟨i, rfl, rfl⟩
  exact hC R hacc i

/-- By induction on `i : ℕ`, for an `(n, k, m, \tau)` $i$DOS code `C` and any
`(n, k, m, \tau)`-acceptable erasure pattern `R`, all message symbols `s(t)` up to `\theta_i`
(`1 \le t \le \theta_i`) are uniquely determined by the non-erased received symbols up to
`\theta_i`. -/
theorem IsIDOSCode.eq_on_le_zeroDebtTime {F : Type*} [Semiring F] {n k m τ : ℕ}
    {C : ConvCode F n k m} (hC : IsIDOSCode C τ) {R : ErasurePattern n}
    (hacc : IsAcceptablePattern n k m τ R) (i : ℕ) (s₁ s₂ : ℕ → Fin k → F)
    (hrec : ∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R i →
      ∀ j ∈ R t, C.encode s₁ t j = C.encode s₂ t j) :
    ∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R i → s₁ t = s₂ t := by
  induction i with
  | zero =>
      intro t ht1 ht2
      simp only [zeroDebtTime_zero] at ht2
      omega
  | succ i ih =>
      have hlt := zeroDebtTime_lt_succ_of_recurrent hacc.2 i
      have hpast : ∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R i → s₁ t = s₂ t :=
        ih fun t ht1 ht2 => hrec t ht1 (by omega)
      have hw := isZeroDebtWindow_zeroDebtTime_of_recurrent hacc.2 i
      have hwin := hC R hacc (zeroDebtTime k R i)
        (zeroDebtTime k R (i + 1) - zeroDebtTime k R i) hw s₁ s₂ hpast
        (fun t ht1 ht2 j hj => hrec (zeroDebtTime k R i + t) (by omega) (by omega) j hj)
      intro t ht1 ht2
      by_cases hle : t ≤ zeroDebtTime k R i
      · exact hpast t ht1 hle
      · have hwin' := hwin (t - zeroDebtTime k R i) (by omega) (by omega)
        have heq : zeroDebtTime k R i + (t - zeroDebtTime k R i) = t := by omega
        rwa [heq] at hwin'

/-! ## Window Decoding Matrix `G_{\mathrm{dec}}` and Reduction to Worst-Case Windows -/

/-- Worst-case window conditions (1)--(3) for general memory `m` on an `\ell`-slot erasure
window `R : Fin ℓ → Finset (Fin n)`:
(1) `1 \le \ell \le \tau + 1`,
(2) `\sum_{t=0}^{\ell-1} |R_t| = \ell k`,
(3) `\ell' k - m k \le \sum_{t=0}^{\ell'-1} |R_t| < \ell' k` for all `1 \le \ell' < \ell`. -/
def IsWorstCaseWindow (n k m τ ℓ : ℕ) (R : Fin ℓ → Finset (Fin n)) : Prop :=
  (1 ≤ ℓ ∧ ℓ ≤ τ + 1) ∧
    (∑ t : Fin ℓ, (R t).card = ℓ * k) ∧
    (∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ →
      ℓ' * k - m * k ≤ (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) ∧
        (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) < ℓ' * k)

theorem isWorstCaseWindow_def (n k m τ ℓ : ℕ) (R : Fin ℓ → Finset (Fin n)) :
    IsWorstCaseWindow n k m τ ℓ R ↔
      (1 ≤ ℓ ∧ ℓ ≤ τ + 1) ∧
        (∑ t : Fin ℓ, (R t).card = ℓ * k) ∧
        (∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ →
          ℓ' * k - m * k ≤ (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) ∧
            (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) < ℓ' * k) :=
  Iff.rfl

theorem IsWorstCaseWindow.length_bounds {n k m τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsWorstCaseWindow n k m τ ℓ R) : 1 ≤ ℓ ∧ ℓ ≤ τ + 1 :=
  hw.1

theorem IsWorstCaseWindow.sum_card_eq {n k m τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsWorstCaseWindow n k m τ ℓ R) : ∑ t : Fin ℓ, (R t).card = ℓ * k :=
  hw.2.1

theorem IsWorstCaseWindow.prefix_bounds {n k m τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsWorstCaseWindow n k m τ ℓ R) {ℓ' : ℕ} (h1 : 1 ≤ ℓ') (h2 : ℓ' < ℓ) :
    ℓ' * k - m * k ≤ (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) ∧
      (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) < ℓ' * k :=
  hw.2.2 ℓ' h1 h2

/-- Unit-memory (`m = 1`) worst-case window conditions (1)--(3):
(1) `1 \le \ell \le \tau + 1`,
(2) `\sum_{t=0}^{\ell-1} |R_t| = \ell k`,
(3) `(\ell' - 1) k \le \sum_{t=0}^{\ell'-1} |R_t| < \ell' k` for all `1 \le \ell' < \ell`. -/
def IsUnitMemWorstCaseWindow (n k τ ℓ : ℕ) (R : Fin ℓ → Finset (Fin n)) : Prop :=
  (1 ≤ ℓ ∧ ℓ ≤ τ + 1) ∧
    (∑ t : Fin ℓ, (R t).card = ℓ * k) ∧
    (∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ →
      (ℓ' - 1) * k ≤ (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) ∧
        (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) < ℓ' * k)

theorem isUnitMemWorstCaseWindow_iff (n k τ ℓ : ℕ) (R : Fin ℓ → Finset (Fin n)) :
    IsUnitMemWorstCaseWindow n k τ ℓ R ↔ IsWorstCaseWindow n k 1 τ ℓ R := by
  simp [IsUnitMemWorstCaseWindow, IsWorstCaseWindow, Nat.sub_one_mul]

private theorem sum_fin_ite_lt_eq_sum_Icc {ℓ ℓ' : ℕ} (hℓ' : ℓ' ≤ ℓ) (f : ℕ → ℕ) :
    (∑ t : Fin ℓ, if t.val < ℓ' then f (t.val + 1) else 0) =
      ∑ t ∈ Finset.Icc 1 ℓ', f t := by
  induction ℓ' with
  | zero =>
      simp
  | succ ℓ' ih =>
      have ih' := ih (Nat.le_of_succ_le hℓ')
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ' + 1), ← ih']
      have hsplit : ∀ t : Fin ℓ,
          (if t.val < ℓ' + 1 then f (t.val + 1) else 0) =
            (if t.val < ℓ' then f (t.val + 1) else 0) +
              (if t = ⟨ℓ', hℓ'⟩ then f (ℓ' + 1) else 0) := by
        intro t
        by_cases h1 : t.val < ℓ'
        · have h2 : t.val < ℓ' + 1 := by omega
          have h3 : t ≠ ⟨ℓ', hℓ'⟩ := by
            intro heq
            have : t.val = ℓ' := congrArg Fin.val heq
            omega
          simp [h1, h2, h3]
        · by_cases h2 : t.val < ℓ' + 1
          · have hval : t.val = ℓ' := by omega
            have h3 : t = ⟨ℓ', hℓ'⟩ := Fin.ext hval
            subst h3
            simp
          · have h3 : t ≠ ⟨ℓ', hℓ'⟩ := by
              intro heq
              have : t.val = ℓ' := congrArg Fin.val heq
              omega
            simp [h1, h2, h3]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp

/-- From any zero-debt window `[\theta + 1 : \theta + \ell]` of an `(n, k, m, \tau)`-acceptable
erasure pattern `R`, one can select a subset of received symbols at the final slot `\theta + \ell`
(keeping all earlier slots `\theta + 1, ..., \theta + \ell - 1` unchanged) to obtain a worst-case
window `R'` satisfying `IsWorstCaseWindow n k m τ ℓ R'`. -/
theorem exists_isWorstCaseWindow_subset_of_isZeroDebtWindow
    {n k m τ θ ℓ : ℕ} {R : ErasurePattern n}
    (hacc : IsAcceptablePattern n k m τ R) (hw : IsZeroDebtWindow k R θ ℓ) :
    ∃ R' : Fin ℓ → Finset (Fin n),
      (∀ t : Fin ℓ, R' t ⊆ R (θ + (t.val + 1))) ∧
      (∀ t : Fin ℓ, t.val + 1 < ℓ → R' t = R (θ + (t.val + 1))) ∧
      IsWorstCaseWindow n k m τ ℓ R' := by
  have hlen := window_length_bounds_of_isZeroDebtWindow hacc hw
  have hlast := card_last_ge_of_isZeroDebtWindow hw
  rcases Finset.exists_subset_card_eq hlast.2 with ⟨R_last, hsub_last, hcard_last⟩
  let R' : Fin ℓ → Finset (Fin n) := fun t =>
    if t.val + 1 < ℓ then R (θ + (t.val + 1)) else R_last
  have hprefix : ∀ ℓ' : ℕ, ℓ' < ℓ →
      (∑ t : Fin ℓ, if t.val < ℓ' then (R' t).card else 0) =
        ∑ t ∈ Finset.Icc 1 ℓ', (R (θ + t)).card := by
    intro ℓ' hℓ'
    have hcongr : (∑ t : Fin ℓ, if t.val < ℓ' then (R' t).card else 0) =
        ∑ t : Fin ℓ, if t.val < ℓ' then (R (θ + (t.val + 1))).card else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.val < ℓ'
      · have ht' : t.val + 1 < ℓ := by omega
        simp [R', ht, ht']
      · simp [ht]
    rw [hcongr, sum_fin_ite_lt_eq_sum_Icc (Nat.le_of_lt hℓ') (fun t => (R (θ + t)).card)]
  refine ⟨R', ?_, ?_, ?_⟩
  · intro t
    dsimp [R']
    split_ifs with ht
    · exact Finset.Subset.refl _
    · have heq : θ + (t.val + 1) = θ + ℓ := by omega
      rw [heq]
      exact hsub_last
  · intro t ht
    dsimp [R']
    simp [ht]
  · refine ⟨hlen, ?_, ?_⟩
    · have hℓ1 : ℓ - 1 < ℓ := by omega
      have hsplit : ∀ t : Fin ℓ,
          (R' t).card =
            (if t.val < ℓ - 1 then (R' t).card else 0) +
              (if t = ⟨ℓ - 1, hℓ1⟩ then R_last.card else 0) := by
        intro t
        by_cases ht : t.val < ℓ - 1
        · have hne : t ≠ ⟨ℓ - 1, hℓ1⟩ := by
            intro heq
            have : t.val = ℓ - 1 := congrArg Fin.val heq
            omega
          simp [ht, hne]
        · have hval : t.val = ℓ - 1 := by omega
          have heq : t = ⟨ℓ - 1, hℓ1⟩ := Fin.ext hval
          have hnlt : ¬(ℓ - 1 + 1 < ℓ) := by omega
          subst heq
          simp [R', hnlt]
      have hsum_split : (∑ t : Fin ℓ, (R' t).card) =
          (∑ t : Fin ℓ, if t.val < ℓ - 1 then (R' t).card else 0) +
            (∑ t : Fin ℓ, if t = ⟨ℓ - 1, hℓ1⟩ then R_last.card else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => hsplit t
      rw [hsum_split, hprefix (ℓ - 1) hℓ1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcard_last]
      have hsum_prev := infoDebt_add_sum_Icc_eq_of_isZeroDebtWindow hw hℓ1
      have hle_mul : (ℓ - 1) * k ≤ ℓ * k := Nat.mul_le_mul_right k (by omega)
      omega
    · intro ℓ' h1 h2
      rw [hprefix ℓ' h2]
      exact sum_Icc_bounds_of_isZeroDebtWindow hacc hw h1 h2

/-- The full `\ell n \times \ell k` window generator matrix `\check{G}` for a window of length
`\ell`, indexed by block-row `(r, i) : Fin ℓ × Fin n` and block-column `(c, j) : Fin ℓ × Fin k`. -/
def checkG {F : Type*} [Zero F] {n k m : ℕ} (C : ConvCode F n k m) (ℓ : ℕ) :
    Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin k) F :=
  fun (r, i) (c, j) =>
    if h : c.val ≤ r.val ∧ r.val - c.val ≤ m then
      C.G ⟨r.val - c.val, Nat.lt_succ_of_le h.2⟩ i j
    else 0

@[simp, grind =]
theorem checkG_apply {F : Type*} [Zero F] {n k m : ℕ} (C : ConvCode F n k m) (ℓ : ℕ)
    (r : Fin ℓ) (i : Fin n) (c : Fin ℓ) (j : Fin k) :
    checkG C ℓ (r, i) (c, j) =
      if h : c.val ≤ r.val ∧ r.val - c.val ≤ m then
        C.G ⟨r.val - c.val, Nat.lt_succ_of_le h.2⟩ i j
      else 0 := by
  rfl

/-- The set of flat row indices in `Fin (ℓ * n)` selected by the window erasure pattern `R`,
ordered first by time slot `r : Fin ℓ` and then by symbol index `i ∈ R r`. -/
def windowRowFinset {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) : Finset (Fin (ℓ * n)) :=
  (Finset.univ.sigma R).map
    ⟨fun p => finProdFinEquiv (p.1, p.2), fun p₁ p₂ h => by
      have h' := finProdFinEquiv.injective h
      rcases p₁ with ⟨r₁, i₁⟩
      rcases p₂ with ⟨r₂, i₂⟩
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      rfl⟩

@[simp]
theorem card_windowRowFinset {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) :
    (windowRowFinset R).card = ∑ t : Fin ℓ, (R t).card := by
  simp [windowRowFinset]

@[simp]
theorem finProdFinEquiv_mem_windowRowFinset_iff {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (r : Fin ℓ) (i : Fin n) :
    finProdFinEquiv (r, i) ∈ windowRowFinset R ↔ i ∈ R r := by
  simp only [windowRowFinset, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and]
  refine ⟨?_, fun hi => ⟨⟨r, i⟩, hi, rfl⟩⟩
  rintro ⟨⟨r', i'⟩, hi', heq⟩
  have h' := finProdFinEquiv.injective heq
  rcases Prod.mk.injEq r' i' r i ▸ h' with ⟨rfl, rfl⟩
  exact hi'

theorem mem_windowRowFinset_iff {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) (idx : Fin (ℓ * n)) :
    idx ∈ windowRowFinset R ↔
      (finProdFinEquiv.symm idx).2 ∈ R (finProdFinEquiv.symm idx).1 := by
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply idx]
  exact finProdFinEquiv_mem_windowRowFinset_iff R
    (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Order embedding `Fin (ℓ * k) ↪o Fin (ℓ * n)` enumerating the `ℓ * k` received symbol rows
of a worst-case window `R` in increasing order. -/
noncomputable def windowRowEmb {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    Fin (ℓ * k) ↪o Fin (ℓ * n) :=
  (windowRowFinset R).orderEmbOfFin ((card_windowRowFinset R).trans hsum)

theorem windowRowEmb_mem {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (row : Fin (ℓ * k)) :
    windowRowEmb R hsum row ∈ windowRowFinset R :=
  Finset.orderEmbOfFin_mem (windowRowFinset R) ((card_windowRowFinset R).trans hsum) row

/-- The `(time_slot, symbol_index)` pair `(r, i) : Fin ℓ × Fin n` corresponding to row
`row : Fin (ℓ * k)` of the window decoding matrix `G_{\mathrm{dec}}`. -/
noncomputable def windowRow {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (row : Fin (ℓ * k)) :
    Fin ℓ × Fin n :=
  finProdFinEquiv.symm (windowRowEmb R hsum row)

@[simp]
theorem finProdFinEquiv_windowRow {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (row : Fin (ℓ * k)) :
    finProdFinEquiv (windowRow R hsum row) = windowRowEmb R hsum row :=
  finProdFinEquiv.apply_symm_apply _

theorem windowRow_snd_mem {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (row : Fin (ℓ * k)) :
    (windowRow R hsum row).2 ∈ R (windowRow R hsum row).1 := by
  exact (mem_windowRowFinset_iff R (windowRowEmb R hsum row)).mp
    (windowRowEmb_mem R hsum row)

theorem windowRow_injective {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    Function.Injective (windowRow R hsum) :=
  finProdFinEquiv.symm.injective.comp (windowRowEmb R hsum).injective

theorem exists_windowRow_eq {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (r : Fin ℓ) (i : Fin n) (hi : i ∈ R r) :
    ∃ row : Fin (ℓ * k), windowRow R hsum row = (r, i) := by
  have hmem : finProdFinEquiv (r, i) ∈
      Set.range (windowRowEmb R hsum) := by
    rw [windowRowEmb, Finset.range_orderEmbOfFin]
    exact (finProdFinEquiv_mem_windowRowFinset_iff R r i).mpr hi
  rcases hmem with ⟨row, hrow⟩
  refine ⟨row, ?_⟩
  rw [windowRow, hrow, finProdFinEquiv.symm_apply_apply]

/-- The `(time_slot, message_index)` pair `(c, j) : Fin ℓ × Fin k` corresponding to column
`col : Fin (ℓ * k)` of the window decoding matrix `G_{\mathrm{dec}}`. -/
def windowCol {k ℓ : ℕ} (col : Fin (ℓ * k)) : Fin ℓ × Fin k :=
  finProdFinEquiv.symm col

@[simp]
theorem windowCol_finProdFinEquiv {k ℓ : ℕ} (p : Fin ℓ × Fin k) :
    windowCol (finProdFinEquiv p) = p :=
  finProdFinEquiv.symm_apply_apply p

@[simp]
theorem finProdFinEquiv_windowCol {k ℓ : ℕ} (col : Fin (ℓ * k)) :
    finProdFinEquiv (windowCol col) = col :=
  finProdFinEquiv.apply_symm_apply col

/-- The `(\ell k) \times (\ell k)` window decoding matrix `G_{\mathrm{dec}}` associated with an
`(n, k, m)` convolutional code `C` and a window erasure pattern `R : Fin ℓ → Finset (Fin n)` of
total size `\sum_{t=0}^{\ell-1} |R_t| = \ell k`. -/
noncomputable def Gdec {F : Type*} [Zero F] {n k m ℓ : ℕ} (C : ConvCode F n k m)
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    Matrix (Fin (ℓ * k)) (Fin (ℓ * k)) F :=
  fun row col => checkG C ℓ (windowRow R hsum row) (windowCol col)

@[simp, grind =]
theorem Gdec_apply {F : Type*} [Zero F] {n k m ℓ : ℕ} (C : ConvCode F n k m)
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k)
    (row col : Fin (ℓ * k)) :
    Gdec C R hsum row col = checkG C ℓ (windowRow R hsum row) (windowCol col) := by
  rfl

theorem Gdec_mulVec_apply {F : Type*} [Semiring F] {n k m ℓ : ℕ} (C : ConvCode F n k m)
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k)
    (w : Fin ℓ × Fin k → F) (row : Fin (ℓ * k)) :
    (Gdec C R hsum).mulVec (fun col => w (windowCol col)) row =
      (checkG C ℓ).mulVec w (windowRow R hsum row) := by
  dsimp [Gdec, mulVec, dotProduct, windowCol]
  exact finProdFinEquiv.symm.sum_comp (fun p => checkG C ℓ (windowRow R hsum row) p * w p)

/-- When two message streams `s₁, s₂` agree on `[1 : \theta]`, the difference of their encoded
symbols in slot `\theta + (r + 1)` equals `\check{G}` applied to the window message difference
`(s₁ - s₂)|_{[\theta + 1 : \theta + \ell]}`. -/
theorem encode_sub_eq_checkG_mulVec {F : Type*} [Ring F] {n k m θ ℓ : ℕ}
    (C : ConvCode F n k m) {s₁ s₂ : ℕ → Fin k → F}
    (hpast : ∀ t : ℕ, 1 ≤ t → t ≤ θ → s₁ t = s₂ t) (r : Fin ℓ) (i : Fin n) :
    C.encode s₁ (θ + (r.val + 1)) i - C.encode s₂ (θ + (r.val + 1)) i =
      ((checkG C ℓ).mulVec
        (fun p : Fin ℓ × Fin k => (s₁ (θ + (p.1.val + 1)) - s₂ (θ + (p.1.val + 1))) p.2))
        (r, i) := by
  rw [← Pi.sub_apply, ← C.encode_sub]
  let d : ℕ → Fin k → F := s₁ - s₂
  have hd_past : ∀ t : ℕ, 1 ≤ t → t ≤ θ → d t = 0 := by
    intro t ht1 ht2
    change s₁ t - s₂ t = 0
    rw [hpast t ht1 ht2, sub_self]
  change C.encode d (θ + (r.val + 1)) i =
    ((checkG C ℓ).mulVec (fun p : Fin ℓ × Fin k => d (θ + (p.1.val + 1)) p.2)) (r, i)
  rw [ConvCode.encode_apply]
  have htruncate :
      (∑ u : Fin (m + 1),
        if u.val < θ + (r.val + 1) then (C.G u).mulVec (d (θ + (r.val + 1) - u.val)) i else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => u.val ≤ r.val),
        (C.G u).mulVec (d (θ + ((r.val - u.val) + 1))) i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hur : u.val ≤ r.val
    · have hlt : u.val < θ + (r.val + 1) := by omega
      have hsub : θ + (r.val + 1) - u.val = θ + ((r.val - u.val) + 1) := by omega
      simp [hur, hlt, hsub]
    · by_cases hlt : u.val < θ + (r.val + 1)
      · have hzero : d (θ + (r.val + 1) - u.val) = 0 :=
          hd_past (θ + (r.val + 1) - u.val) (by omega) (by omega)
        simp [hur, hlt, hzero]
      · simp [hur, hlt]
  have hrhs :
      ((checkG C ℓ).mulVec (fun p : Fin ℓ × Fin k => d (θ + (p.1.val + 1)) p.2)) (r, i) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin ℓ => c.val ≤ r.val ∧ r.val - c.val ≤ m),
        if h : c.val ≤ r.val ∧ r.val - c.val ≤ m then
          (C.G ⟨r.val - c.val, Nat.lt_succ_of_le h.2⟩).mulVec (d (θ + (c.val + 1))) i
        else 0 := by
    dsimp [mulVec, dotProduct, checkG]
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rfl
    · simp
  rw [htruncate, hrhs]
  refine Finset.sum_bij (fun u hu => ⟨r.val - u.val, by
      have := r.isLt
      omega⟩) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have := u.isLt
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have hval : r.val - u₁.val = r.val - u₂.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨⟨r.val - c.val, Nat.lt_succ_of_le hc.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · exact Fin.ext (by dsimp; omega)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hc : r.val - u.val ≤ r.val ∧ r.val - (r.val - u.val) ≤ m := by
      have := u.isLt
      omega
    split_ifs with h
    · have hu_eq : (⟨r.val - (r.val - u.val), Nat.lt_succ_of_le h.2⟩ : Fin (m + 1)) = u :=
        Fin.ext (by dsimp; omega)
      rw [hu_eq]
    · exact False.elim (h hc)

/-- Fundamental Window Decoding Matrix Reduction: Over a commutative ring `F`, if the determinant
of `G_{\mathrm{dec}}(C, R)` is a unit for every worst-case window `IsWorstCaseWindow n k m τ ℓ R`,
then `C` is an `(n, k, m, \tau)` $i$DOS code. -/
theorem isIDOSCode_of_Gdec_isUnit_det {F : Type*} [CommRing F] {n k m τ : ℕ}
    (C : ConvCode F n k m)
    (hdet : ∀ (ℓ : ℕ) (R : Fin ℓ → Finset (Fin n)) (hw : IsWorstCaseWindow n k m τ ℓ R),
      IsUnit (Gdec C R hw.sum_card_eq).det) :
    IsIDOSCode C τ := by
  intro R hacc θ ℓ hw s₁ s₂ hpast hrec
  rcases exists_isWorstCaseWindow_subset_of_isZeroDebtWindow hacc hw with ⟨R', hsub, _, hw'⟩
  let w : Fin ℓ × Fin k → F :=
    fun p => (s₁ (θ + (p.1.val + 1)) - s₂ (θ + (p.1.val + 1))) p.2
  let v : Fin (ℓ * k) → F := fun col => w (windowCol col)
  have hmul : (Gdec C R' hw'.sum_card_eq).mulVec v = 0 := by
    ext row
    rw [Pi.zero_apply, Gdec_mulVec_apply, ← encode_sub_eq_checkG_mulVec C hpast]
    have hmem : (windowRow R' hw'.sum_card_eq row).2 ∈
        R (θ + ((windowRow R' hw'.sum_card_eq row).1.val + 1)) :=
      hsub _ (windowRow_snd_mem R' hw'.sum_card_eq row)
    have hlt := (windowRow R' hw'.sum_card_eq row).1.isLt
    have heq := hrec ((windowRow R' hw'.sum_card_eq row).1.val + 1) (by omega) (by omega)
      (windowRow R' hw'.sum_card_eq row).2 hmem
    exact sub_eq_zero.mpr heq
  have hv0 : v = 0 := by
    rcases (isUnit_iff_isUnit_det (Gdec C R' hw'.sum_card_eq)).mpr (hdet ℓ R' hw') with ⟨u, hu⟩
    have hinv := congrArg (↑u⁻¹ : Matrix (Fin (ℓ * k)) (Fin (ℓ * k)) F).mulVec hmul
    rw [mulVec_mulVec, ← hu, Units.inv_mul, one_mulVec, mulVec_zero] at hinv
    exact hinv
  intro t ht1 ht2
  ext j
  let c : Fin ℓ := ⟨t - 1, by omega⟩
  have hcol := congrFun hv0 (finProdFinEquiv (c, j))
  dsimp [v, w] at hcol
  rw [windowCol_finProdFinEquiv] at hcol
  have htc : θ + (c.val + 1) = θ + t := by
    dsimp [c]
    omega
  rw [htc] at hcol
  exact sub_eq_zero.mp hcol

/-- Over a field `F`, if `\det(G_{\mathrm{dec}}(C, R)) \ne 0` for every worst-case window
`IsWorstCaseWindow n k m τ ℓ R`, then `C` is an `(n, k, m, \tau)` $i$DOS code. -/
theorem isIDOSCode_of_Gdec_det_ne_zero {F : Type*} [Field F] {n k m τ : ℕ}
    (C : ConvCode F n k m)
    (hdet : ∀ (ℓ : ℕ) (R : Fin ℓ → Finset (Fin n)) (hw : IsWorstCaseWindow n k m τ ℓ R),
      (Gdec C R hw.sum_card_eq).det ≠ 0) :
    IsIDOSCode C τ :=
  isIDOSCode_of_Gdec_isUnit_det C fun ℓ R hw => (hdet ℓ R hw).isUnit

/-- Linear window decoding equation: for any past-agreed stream `sPast` vanishing on
`[\theta + 1 : \theta + \ell]`, multiplying `G_{\mathrm{dec}}(C, R)` by the window message vector
yields the difference between the received encoded symbols and the past contribution. -/
theorem Gdec_mulVec_window_eq_encode_sub {F : Type*} [Ring F] {n k m θ ℓ : ℕ}
    (C : ConvCode F n k m) (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k)
    {s sPast : ℕ → Fin k → F}
    (hpast : ∀ t : ℕ, 1 ≤ t → t ≤ θ → s t = sPast t)
    (hfut : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → sPast (θ + t) = 0)
    (row : Fin (ℓ * k)) :
    (Gdec C R hsum).mulVec
        (fun col : Fin (ℓ * k) => s (θ + ((windowCol col).1.val + 1)) (windowCol col).2) row =
      C.encode s (θ + ((windowRow R hsum row).1.val + 1)) (windowRow R hsum row).2 -
        C.encode sPast (θ + ((windowRow R hsum row).1.val + 1)) (windowRow R hsum row).2 := by
  let w : Fin ℓ × Fin k → F := fun p => s (θ + (p.1.val + 1)) p.2
  have hw : (fun p : Fin ℓ × Fin k =>
      (s (θ + (p.1.val + 1)) - sPast (θ + (p.1.val + 1))) p.2) = w := by
    ext ⟨c, j⟩
    simp [w, hfut (c.val + 1) (by omega) c.isLt]
  change (Gdec C R hsum).mulVec (fun col => w (windowCol col)) row = _
  rw [Gdec_mulVec_apply, ← hw, ← encode_sub_eq_checkG_mulVec C hpast]

/-- Explicit linear recovery of window message symbols `s(\theta + t)` (`1 \le t \le \ell`) by
multiplying the received residual vector by `(G_{\mathrm{dec}}(C, R))^{-1}` whenever
`IsUnit (Gdec C R hsum).det`. -/
theorem Gdec_inv_mulVec_encode_sub_eq {F : Type*} [CommRing F] {n k m θ ℓ : ℕ}
    (C : ConvCode F n k m) (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k)
    (hdet : IsUnit (Gdec C R hsum).det)
    {s sPast : ℕ → Fin k → F}
    (hpast : ∀ t : ℕ, 1 ≤ t → t ≤ θ → s t = sPast t)
    (hfut : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → sPast (θ + t) = 0)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ ℓ) (j : Fin k) :
    ((Gdec C R hsum)⁻¹).mulVec
        (fun row : Fin (ℓ * k) =>
          C.encode s (θ + ((windowRow R hsum row).1.val + 1)) (windowRow R hsum row).2 -
            C.encode sPast (θ + ((windowRow R hsum row).1.val + 1)) (windowRow R hsum row).2)
        (finProdFinEquiv (⟨t - 1, by omega⟩, j)) =
      s (θ + t) j := by
  let w : Fin (ℓ * k) → F := fun col =>
    s (θ + ((windowCol col).1.val + 1)) (windowCol col).2
  have hy : (fun row : Fin (ℓ * k) =>
      C.encode s (θ + ((windowRow R hsum row).1.val + 1)) (windowRow R hsum row).2 -
        C.encode sPast (θ + ((windowRow R hsum row).1.val + 1)) (windowRow R hsum row).2) =
      (Gdec C R hsum).mulVec w := by
    ext row
    exact (Gdec_mulVec_window_eq_encode_sub C R hsum hpast hfut row).symm
  rw [hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  dsimp [w]
  rw [windowCol_finProdFinEquiv]
  have ht : θ + ((t - 1) + 1) = θ + t := by omega
  rw [ht]

private theorem finProdFinEquiv_lt_of_fst_lt {n ℓ : ℕ} {p₁ p₂ : Fin ℓ × Fin n}
    (h : p₁.1 < p₂.1) :
    finProdFinEquiv p₁ < finProdFinEquiv p₂ := by
  change (finProdFinEquiv p₁).val < (finProdFinEquiv p₂).val
  simp only [finProdFinEquiv_apply_val]
  have hp1 : p₁.2.val < n := p₁.2.isLt
  have hp2 : p₁.1.val + 1 ≤ p₂.1.val := h
  nlinarith

/-- The time-slot index `(windowRow R hsum row).1` of row `row : Fin (ℓ * k)` is `< ℓ'` if and
only if `row.val < ∑_{t < ℓ'} |R_t|`. -/
theorem windowRow_fst_lt_iff {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (row : Fin (ℓ * k)) (ℓ' : ℕ) :
    (windowRow R hsum row).1.val < ℓ' ↔
      row.val < ∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0 := by
  let S : Finset (Fin (ℓ * n)) :=
    ((Finset.univ.filter (fun t : Fin ℓ => t.val < ℓ')).sigma R).map
      ⟨fun p => finProdFinEquiv (p.1, p.2), fun p₁ p₂ h => by
        have h' := finProdFinEquiv.injective h
        rcases p₁ with ⟨r₁, i₁⟩
        rcases p₂ with ⟨r₂, i₂⟩
        simp only [Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, rfl⟩
        rfl⟩
  have hS_card : S.card = ∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0 := by
    simp [S, Finset.sum_filter]
  have hmem_S : ∀ r : Fin ℓ, ∀ i : Fin n,
      finProdFinEquiv (r, i) ∈ S ↔ r.val < ℓ' ∧ i ∈ R r := by
    intro r i
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨hr, hi⟩ => ⟨⟨r, i⟩, ⟨hr, hi⟩, rfl⟩⟩
    rintro ⟨⟨r', i'⟩, ⟨hr', hi'⟩, heq⟩
    have h' := finProdFinEquiv.injective heq
    rcases Prod.mk.injEq r' i' r i ▸ h' with ⟨rfl, rfl⟩
    exact ⟨hr', hi'⟩
  rw [← hS_card]
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have hsub : (Finset.Iic row).map (windowRowEmb R hsum).toEmbedding ⊆ S := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_Iic, RelEmbedding.coe_toEmbedding] at hx
      rcases hx with ⟨row', hle, rfl⟩
      rw [← finProdFinEquiv_windowRow, hmem_S]
      refine ⟨?_, windowRow_snd_mem R hsum row'⟩
      by_contra hge
      have hfst : (windowRow R hsum row).1 < (windowRow R hsum row').1 := by omega
      have hlt_emb : windowRowEmb R hsum row < windowRowEmb R hsum row' := by
        rw [← finProdFinEquiv_windowRow R hsum row, ← finProdFinEquiv_windowRow R hsum row']
        exact finProdFinEquiv_lt_of_fst_lt hfst
      have hle_emb : windowRowEmb R hsum row' ≤ windowRowEmb R hsum row :=
        (windowRowEmb R hsum).monotone hle
      exact not_lt_of_ge hle_emb hlt_emb
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Iic] at hcard
    omega
  · by_contra hge
    have hsub : S ⊆ (Finset.Iio row).map (windowRowEmb R hsum).toEmbedding := by
      intro x hx
      have hx_win : x ∈ windowRowFinset R := by
        simp only [S, windowRowFinset, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨p, ⟨_, hp⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
      have hx_range : x ∈ Set.range (windowRowEmb R hsum) := by
        rw [windowRowEmb, Finset.range_orderEmbOfFin]
        exact hx_win
      rcases hx_range with ⟨row', rfl⟩
      simp only [Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
      refine ⟨row', ?_, rfl⟩
      rw [← finProdFinEquiv_windowRow, hmem_S] at hx
      have hfst : (windowRow R hsum row').1 < (windowRow R hsum row).1 := by
        have := hx.1
        omega
      have hlt_emb : windowRowEmb R hsum row' < windowRowEmb R hsum row := by
        rw [← finProdFinEquiv_windowRow R hsum row', ← finProdFinEquiv_windowRow R hsum row]
        exact finProdFinEquiv_lt_of_fst_lt hfst
      exact (windowRowEmb R hsum).lt_iff_lt.mp hlt_emb
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Iio] at hcard
    omega

/-- In any worst-case window `IsWorstCaseWindow n k m τ ℓ R`, every diagonal position
`(idx, idx)` of `G_{\mathrm{dec}}` lies within the active generator band
`c \le r \le c + m` (where `(r, i) = windowRow R _ idx` and `(c, j) = windowCol idx`). -/
theorem windowCol_le_windowRow_and_sub_le_of_isWorstCaseWindow {n k m τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsWorstCaseWindow n k m τ ℓ R)
    (idx : Fin (ℓ * k)) :
    (windowCol idx).1.val ≤ (windowRow R hw.sum_card_eq idx).1.val ∧
      (windowRow R hw.sum_card_eq idx).1.val - (windowCol idx).1.val ≤ m := by
  have hcol_eq : finProdFinEquiv (windowCol idx) = idx := finProdFinEquiv_windowCol idx
  have hidx_val : idx.val = (windowCol idx).2.val + k * (windowCol idx).1.val := by
    conv_lhs => rw [← hcol_eq]
    exact finProdFinEquiv_apply_val (windowCol idx)
  have hj_lt : (windowCol idx).2.val < k := (windowCol idx).2.isLt
  have hc_lt : (windowCol idx).1.val < ℓ := (windowCol idx).1.isLt
  have hr_lt : (windowRow R hw.sum_card_eq idx).1.val < ℓ :=
    (windowRow R hw.sum_card_eq idx).1.isLt
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hlt' : (windowRow R hw.sum_card_eq idx).1.val < (windowCol idx).1.val := by omega
    have hrow_lt := (windowRow_fst_lt_iff R hw.sum_card_eq idx (windowCol idx).1.val).mp hlt'
    have hpref := (hw.prefix_bounds (by omega : 1 ≤ (windowCol idx).1.val) hc_lt).2
    have hmul : (windowCol idx).1.val * k ≤ idx.val := by nlinarith
    omega
  · by_contra hgt
    have hr_pos : 1 ≤ (windowRow R hw.sum_card_eq idx).1.val := by omega
    have hnot_lt : ¬((windowRow R hw.sum_card_eq idx).1.val <
        (windowRow R hw.sum_card_eq idx).1.val) := Nat.lt_irrefl _
    have hrow_ge : (∑ t : Fin ℓ,
        if t.val < (windowRow R hw.sum_card_eq idx).1.val then (R t).card else 0) ≤ idx.val := by
      have hiff := windowRow_fst_lt_iff R hw.sum_card_eq idx
        (windowRow R hw.sum_card_eq idx).1.val
      omega
    have hpref := (hw.prefix_bounds hr_pos hr_lt).1
    have hidx_lt : idx.val < ((windowCol idx).1.val + 1) * k := by nlinarith
    have hle_sub : (windowCol idx).1.val + 1 ≤
        (windowRow R hw.sum_card_eq idx).1.val - m := by omega
    have hmul_le : ((windowCol idx).1.val + 1) * k ≤
        ((windowRow R hw.sum_card_eq idx).1.val - m) * k :=
      Nat.mul_le_mul_right k hle_sub
    rw [Nat.sub_mul] at hmul_le
    omega

end Papers.arxiv_2305_06303
