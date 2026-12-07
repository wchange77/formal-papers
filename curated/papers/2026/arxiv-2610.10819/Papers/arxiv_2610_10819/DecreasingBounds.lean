module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mantas Mikaitis, William Woolfenden,
   "Analysis and Detection of Stagnation in Floating-Point Summation", arXiv:2610.10819v1,
   https://arxiv.org/abs/2610.10819v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10819.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total-Stagnation-Free Bounds for Decreasing Sequences

Formalizes Theorem 3 (`\label{thm:decsum-lb}`, `main.tex:343-372`)
and its negative-sign counterpart (`main.tex:302`) of Mikaitis and Woolfenden
(`arXiv:2610.10819`), proving `s_j < 2 ^ (e₀ + p)` directly without the flawed intermediate step
`fl(k * x₁ + x₁) = (k + 1) * x₁` (`main.tex:360`).

## Main declarations

- `Papers.«arxiv-2610.10819».card_binade_half_lt_le`,
  `Papers.«arxiv-2610.10819».term_upper_bound_of_decreasing`.
- `Papers.«arxiv-2610.10819».decUpper`, `Papers.«arxiv-2610.10819».decUpper_le_two_pow_sub_one`,
  `Papers.«arxiv-2610.10819».recursiveSumAux_decreasing_le_decUpper`,
  `Papers.«arxiv-2610.10819».recursiveSumAux_decreasing_lt_two_pow`.
- `Papers.«arxiv-2610.10819».thm_decsum_lb_binade`,
  `Papers.«arxiv-2610.10819».thm_decsum_lb_format`,
  `Papers.«arxiv-2610.10819».thm_decsum_lb_binary16`,
  `Papers.«arxiv-2610.10819».thm_decsum_lb_binary32`,
  `Papers.«arxiv-2610.10819».thm_decsum_lb_neg_binade`,
  `Papers.«arxiv-2610.10819».thm_decsum_lb_neg_format`.
- `Papers.«arxiv-2610.10819».exists_non_stagnant_decreasing_binary16_four`,
  `Papers.«arxiv-2610.10819».exists_non_stagnant_decreasing_binary16_eight`,
  `Papers.«arxiv-2610.10819».exists_hasTotalStagnation_when_half_lb_violated`,
  `Papers.«arxiv-2610.10819».exists_not_rnBinade_mul_add_eq_binade`,
  `Papers.«arxiv-2610.10819».exists_not_formatRound_mul_add_eq_format`,
  `Papers.«arxiv-2610.10819».exists_not_formatRound_mul_add_eq_binary32`.

## Source correspondence

- `main.tex` (`arXiv:2610.10819`):
  - Theorem 3 (`\label{thm:decsum-lb}`, `main.tex:343-372`): `thm_decsum_lb_binade`,
    `thm_decsum_lb_format`, `thm_decsum_lb_binary16`, `thm_decsum_lb_binary32`.
  - Negative-addend symmetry (`main.tex:302`): `thm_decsum_lb_neg_binade`,
    `thm_decsum_lb_neg_format`.
-/

public section

namespace Papers.arxiv_2610_10819

open FloatingPoint

section Helpers

private lemma zpow_binadeExponent_bounds_of_pos {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ binadeExponent y ≤ y ∧ y < (2 : ℝ) ^ (binadeExponent y + 1) :=
  ⟨(zpow_binadeExponent_le_abs hy.ne').trans_eq (abs_of_pos hy),
   by simpa [abs_of_pos hy] using abs_lt_zpow_binadeExponent_add_one hy.ne'⟩

private noncomputable def mantOf (p : ℕ) (y : ℝ) : ℕ :=
  (roundEven (y / binadeUlp p y)).toNat

private lemma mantOf_spec {p : ℕ} (hp : 1 ≤ p) {y : ℝ} (hy0 : 0 < y) (hy : IsBinaryFloat p y) :
    2 ^ (p - 1) ≤ mantOf p y ∧ mantOf p y < 2 ^ p ∧
      y = (mantOf p y : ℝ) * (2 : ℝ) ^ (binadeExponent y + 1 - (p : ℤ)) := by
  rcases (isBinaryFloat_iff p y).mp hy with rfl | ⟨e, m, hmlo, hmhi, rfl⟩
  · exact absurd rfl hy0.ne'
  · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hm_nat : (m.natAbs : ℝ) = (m : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg
        (by exact_mod_cast (pos_of_mul_pos_left hy0 hpow_pos.le).le)]
    have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      refine (binadeExponent_eq_iff hy0.ne').mpr ⟨?_, ?_⟩ <;> rw [abs_of_pos hy0]
      · have h2 : (2 : ℝ) ^ e = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
          rw [← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega,
            ← zpow_add₀ (by norm_num)]; congr 1; ring
        exact h2 ▸ mul_le_mul_of_nonneg_right (by rw [← hm_nat]; exact_mod_cast hmlo) hpow_pos.le
      · have h2 : (2 : ℝ) ^ (e + 1) = (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
        exact h2 ▸ mul_lt_mul_of_pos_right (by rw [← hm_nat]; exact_mod_cast hmhi) hpow_pos
    have hm_eq : mantOf p ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = m.natAbs := by
      rw [mantOf, binadeUlp_of_ne_zero p hy0.ne', hexp, ← hm_nat,
        mul_div_cancel_right₀ _ hpow_pos.ne', roundEven_natCast, Int.toNat_natCast]
    exact ⟨hm_eq ▸ hmlo, hm_eq ▸ hmhi, by rw [hm_eq, hexp, hm_nat]⟩

private lemma mantOf_lt_of_lt {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (he : binadeExponent a = binadeExponent b) (hab : a < b) : mantOf p a < mantOf p b := by
  have ha_eq := (mantOf_spec hp ha0 ha).2.2; have hb_eq := (mantOf_spec hp hb0 hb).2.2
  exact_mod_cast lt_of_mul_lt_mul_right (by rw [he] at ha_eq; linarith :
    (mantOf p a : ℝ) * (2 : ℝ) ^ (binadeExponent b + 1 - (p : ℤ)) <
      (mantOf p b : ℝ) * (2 : ℝ) ^ (binadeExponent b + 1 - (p : ℤ))) (by positivity : (0 : ℝ) ≤ _)

private lemma half_binadeUlp_le_half_zpow_of_lt {p : ℕ} {e₀ : ℤ} {y : ℝ}
    (hy0 : 0 < y) (hy : y < (2 : ℝ) ^ (e₀ + (p : ℤ))) :
    binadeUlp p y / 2 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ e₀ := by
  have hexp : binadeExponent y < e₀ + (p : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      ((zpow_binadeExponent_bounds_of_pos hy0).1.trans_lt hy)
  rw [binadeUlp_of_ne_zero p hy0.ne']
  linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : binadeExponent y + 1 - p ≤ e₀)]

private lemma exists_int_mul_smallestSubnormal {fmt : BinaryFormat} {x : ℝ}
    (hx : IsFiniteBinaryFloat fmt x) : ∃ m : ℤ, x = (m : ℝ) * smallestSubnormal fmt := by
  rcases (isFiniteBinaryFloat_iff fmt x).mp hx with rfl | ⟨e, m, _, _, _, _, rfl⟩ | ⟨m, _, _, rfl⟩
  · exact ⟨0, by simp⟩
  · refine ⟨m * (2 : ℤ) ^ (e - fmt.minNormalExponent).toNat, ?_⟩
    push_cast; rw [smallestSubnormal_def, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      Int.toNat_of_nonneg (by omega)]; congr 2; ring
  · exact ⟨m, by rw [smallestSubnormal_def]⟩

private lemma recursiveSumAux_eq_of_ge {rnd : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∀ d : ℕ, recursiveSumAux rnd x (n - 1 + d) = recursiveSumAux rnd x (n - 1)
  | 0 => rfl
  | d + 1 => by
    rw [show n - 1 + (d + 1) = (n - 1 + d) + 1 by omega, recursiveSumAux_succ]
    split_ifs <;> [omega; exact recursiveSumAux_eq_of_ge hn x d]

private lemma binadePreservedBits_neg (p : ℕ) (a b : ℝ) :
    binadePreservedBits p (-a) (-b) = binadePreservedBits p a b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [binadePreservedBits_def, ha, hb, binadeExponent_neg]

private lemma formatPreservedBits_neg (fmt : BinaryFormat) (a b : ℝ) :
    formatPreservedBits fmt (-a) (-b) = formatPreservedBits fmt a b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [formatPreservedBits_def, ha, hb, formatExponent_neg]

private lemma recursiveSumAux_neg_of_odd {rnd : ℝ → ℝ} (hodd : ∀ y, rnd (-y) = -rnd y)
    {n : ℕ} (x : Fin n → ℝ) : ∀ k : ℕ,
    recursiveSumAux rnd (fun i ↦ -x i) k = -recursiveSumAux rnd x k
  | 0 => by rw [recursiveSumAux_zero, recursiveSumAux_zero]; split_ifs <;> simp
  | k + 1 => by
    rw [recursiveSumAux_succ, recursiveSumAux_succ, recursiveSumAux_neg_of_odd hodd x k]
    split_ifs <;> [rw [← neg_add, hodd]; rfl]

private lemma hasTotalStagnation_neg_iff {rnd : ℝ → ℝ} (hodd : ∀ y, rnd (-y) = -rnd y)
    {ubits : ℝ → ℝ → ℕ} (hubev : ∀ a b, ubits (-a) (-b) = ubits a b) {n : ℕ} (x : Fin n → ℝ) :
    HasTotalStagnation rnd ubits (fun i ↦ -x i) ↔ HasTotalStagnation rnd ubits x := by
  simp only [hasTotalStagnation_iff_exists, isTotalAbsorptionStep_iff,
    recursiveSumAux_neg_of_odd hodd]
  exact exists_congr fun i ↦ by rw [hubev, ← neg_add, hodd, neg_inj, neg_inj]

private lemma two_pow_pred_mul_neg_zpow {p : ℕ} (hp : 1 ≤ p) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (-(p : ℤ)) = 1 / 2 := by
  rw [← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega,
    ← zpow_add₀ (by norm_num), show (p : ℤ) - 1 + -(p : ℤ) = (-1 : ℤ) by ring]; norm_num

private lemma mul_zpow_lt_zpow_add (p : ℕ) {a : ℝ} {e₀ : ℤ} (ha : a < (2 : ℝ) ^ p) :
    a * (2 : ℝ) ^ e₀ < (2 : ℝ) ^ (e₀ + (p : ℤ)) :=
  (mul_lt_mul_of_pos_right ha (by positivity)).trans_eq
    (by rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_comm])

end Helpers

/-! ### Cardinality and term upper bounds -/

section TermBounds

/-- A strictly decreasing sequence of `n ≥ 1` precision-`p` binary floats in `(x₀ / 2, x₀]`
has length `n ≤ 2 ^ (p - 1)`. -/
theorem card_binade_half_lt_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, IsBinaryFloat p (x i)) (hdec : ∀ i j : Fin n, i < j → x j < x i)
    (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i) : n ≤ 2 ^ (p - 1) := by
  set x₀ : ℝ := x ⟨0, hn⟩; set e₀ : ℤ := binadeExponent x₀; set m₀ : ℕ := mantOf p x₀
  have hx₀_pos : 0 < x₀ := by linarith [hlb ⟨0, hn⟩]
  have hpos : ∀ i : Fin n, 0 < x i := fun i ↦ by linarith [hlb i]
  have hle_x₀ : ∀ i : Fin n, x i ≤ x₀ := fun i ↦ (Nat.eq_zero_or_pos i.1).elim
    (fun h ↦ (congrArg x (Fin.ext h)).le) (fun h ↦ (hdec ⟨0, hn⟩ i (Fin.mk_lt_mk.mpr h)).le)
  obtain ⟨hx₀_lo, hx₀_hi⟩ := zpow_binadeExponent_bounds_of_pos hx₀_pos
  have hclass : ∀ i : Fin n,
      binadeExponent (x i) = if mantOf p (x i) ≤ m₀ then e₀ else e₀ - 1 := fun i ↦ by
    have hi0 := hpos i
    by_cases hi : (2 : ℝ) ^ e₀ ≤ x i
    · have hexp : binadeExponent (x i) = e₀ := (binadeExponent_eq_iff hi0.ne').mpr
        ⟨by rwa [abs_of_pos hi0], by rw [abs_of_pos hi0]; exact (hle_x₀ i).trans_lt hx₀_hi⟩
      have hm : mantOf p (x i) ≤ m₀ := (hle_x₀ i).eq_or_lt.elim (fun h ↦ by rw [h])
        (fun h ↦ (mantOf_lt_of_lt hp hi0 hx₀_pos (hx i) (hx ⟨0, hn⟩) hexp h).le)
      simp [hexp, hm]
    · have hexp : binadeExponent (x i) = e₀ - 1 := (binadeExponent_eq_iff hi0.ne').mpr
        ⟨by rw [abs_of_pos hi0, zpow_sub₀ (by norm_num), zpow_one]; linarith [hlb i],
         by rw [abs_of_pos hi0]; simpa [sub_add_cancel] using not_le.mp hi⟩
      have hx₀_half : x₀ / 2 = (m₀ : ℝ) * (2 : ℝ) ^ (e₀ - (p : ℤ)) := by
        rw [(mantOf_spec hp hx₀_pos (hx ⟨0, hn⟩)).2.2,
          show e₀ + 1 - (p : ℤ) = (e₀ - (p : ℤ)) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]
        ring
      have h1 := (mantOf_spec hp hi0 (hx i)).2.2
      rw [hexp, show e₀ - 1 + 1 - (p : ℤ) = e₀ - (p : ℤ) by ring] at h1
      have hm_lt : m₀ < mantOf p (x i) := by
        exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hlb i] : (m₀ : ℝ) * (2 : ℝ) ^
          (e₀ - (p : ℤ)) < (mantOf p (x i) : ℝ) * (2 : ℝ) ^ (e₀ - (p : ℤ))) (by positivity)
      simp [hexp, not_le.mpr hm_lt]
  have hinj : Set.InjOn (fun i ↦ mantOf p (x i)) ↑(Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij; dsimp only at hij; by_contra hne
    have hxy : x i = x j := by
      rw [(mantOf_spec hp (hpos i) (hx i)).2.2, (mantOf_spec hp (hpos j) (hx j)).2.2,
        hclass i, hclass j, hij]
    rcases lt_or_gt_of_ne hne with h | h <;> linarith [hdec _ _ h]
  have hcard := Finset.card_le_card_of_injOn _ (fun i _ ↦ Finset.mem_Ico.mpr
    ⟨(mantOf_spec hp (hpos i) (hx i)).1, (mantOf_spec hp (hpos i) (hx i)).2.1⟩) hinj
  simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Ico] at hcard
  have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ' 2 (p - 1)]; congr 1; omega
  omega

/-- Termwise upper bound: `x_j ≤ (2 - 2 * (j + 1) * 2 ^ (-p)) * 2 ^ binadeExponent x₀`. -/
theorem term_upper_bound_of_decreasing {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, IsBinaryFloat p (x i)) (hdec : ∀ i j : Fin n, i < j → x j < x i)
    (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i) {j : ℕ} (hj : j < n) :
    x ⟨j, hj⟩ ≤
      (2 - 2 * ((j : ℝ) + 1) * (2 : ℝ) ^ (-(p : ℤ))) * (2 : ℝ) ^ binadeExponent (x ⟨0, hn⟩) := by
  set x₀ : ℝ := x ⟨0, hn⟩; set e₀ : ℤ := binadeExponent x₀
  have hx₀_pos : 0 < x₀ := by linarith [hlb ⟨0, hn⟩]
  have hpos : ∀ i : Fin n, 0 < x i := fun i ↦ by linarith [hlb i]
  have hx₀_hi := (zpow_binadeExponent_bounds_of_pos hx₀_pos).2
  by_cases hge : (2 : ℝ) ^ e₀ ≤ x ⟨j, hj⟩
  · have hstep : ∀ k : ℕ, (hk : k ≤ j) →
        binadeExponent (x ⟨k, hk.trans_lt hj⟩) = e₀ ∧
          mantOf p (x ⟨k, hk.trans_lt hj⟩) + k ≤ mantOf p x₀ := by
      intro k; induction k with
      | zero => intro _; exact ⟨rfl, by simp [x₀]⟩
      | succ k ih =>
        intro hk1
        have hexp : binadeExponent (x ⟨k + 1, hk1.trans_lt hj⟩) = e₀ :=
          (binadeExponent_eq_iff (hpos _).ne').mpr
            ⟨by rw [abs_of_pos (hpos _)]
                exact hk1.eq_or_lt.elim (fun h ↦ by subst h; exact hge)
                  fun h ↦ hge.trans (hdec _ _ (Fin.mk_lt_mk.mpr h)).le,
             by rw [abs_of_pos (hpos _)]
                exact (hdec ⟨0, hn⟩ _ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ k))).trans hx₀_hi⟩
        have hm := mantOf_lt_of_lt hp (hpos _) (hpos _) (hx ⟨k + 1, hk1.trans_lt hj⟩)
          (hx ⟨k, (by omega : k ≤ j).trans_lt hj⟩) (by rw [hexp, (ih (by omega)).1])
          (hdec _ _ (Fin.mk_lt_mk.mpr (by omega : k < k + 1)))
        exact ⟨hexp, by have := (ih (by omega)).2; omega⟩
    have hm_real : (mantOf p (x ⟨j, hj⟩) : ℝ) ≤ (2 : ℝ) ^ p - ((j : ℝ) + 1) := by
      have := (hstep j le_rfl).2; have := (mantOf_spec hp hx₀_pos (hx ⟨0, hn⟩)).2.1
      have h : ((mantOf p (x ⟨j, hj⟩) + (j + 1) : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at h; linarith
    have hj_eq := (mantOf_spec hp (hpos ⟨j, hj⟩) (hx ⟨j, hj⟩)).2.2
    rw [(hstep j le_rfl).1] at hj_eq
    have h1 : (2 : ℝ) ^ p * (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)) = 2 * (2 : ℝ) ^ e₀ := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
        show (p : ℤ) + (e₀ + 1 - (p : ℤ)) = 1 + e₀ by ring, zpow_add₀ (by norm_num), zpow_one]
    have h2 : (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)) = 2 * (2 : ℝ) ^ (-(p : ℤ)) * (2 : ℝ) ^ e₀ := by
      rw [show e₀ + 1 - (p : ℤ) = 1 + -(p : ℤ) + e₀ by ring, zpow_add₀ (by norm_num),
        zpow_add₀ (by norm_num), zpow_one]
    have hle := mul_le_mul_of_nonneg_right hm_real
      (by positivity : 0 ≤ (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)))
    rw [← hj_eq, sub_mul, h1, h2] at hle; linarith
  · have hn_le := card_binade_half_lt_le hp hn hx hdec hlb
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ (p - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hj_le
    have := two_pow_pred_mul_neg_zpow hp
    have := mul_le_mul_of_nonneg_right hj_le (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (-(p : ℤ)))
    exact (not_le.mp hge).le.trans (le_mul_of_one_le_left (by positivity) (by linarith))

end TermBounds

/-! ### Direct recursive-sum upper bound (`decUpper`) -/

section RecursiveBounds

/-- Dimensionless upper-bound coefficient `decUpper p j` on the `j`-th recursive partial sum. -/
noncomputable def decUpper (p j : ℕ) : ℝ :=
  2 * ((j : ℝ) + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 2) * (2 : ℝ) ^ (-(p : ℤ)) + (j : ℝ) / 2

/-- Definitional expansion of `decUpper`. -/
theorem decUpper_def (p j : ℕ) :
    decUpper p j = 2 * ((j : ℝ) + 1) -
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * (2 : ℝ) ^ (-(p : ℤ)) + (j : ℝ) / 2 := by rfl

/-- Base value of `decUpper` at `0`. -/
@[simp, grind =] theorem decUpper_zero (p : ℕ) :
    decUpper p 0 = 2 - 2 * (2 : ℝ) ^ (-(p : ℤ)) := by rw [decUpper_def]; ring

/-- Recurrence for `decUpper p (j + 1)`. -/
theorem decUpper_succ (p j : ℕ) :
    decUpper p (j + 1) =
      decUpper p j + (2 - 2 * (((j + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (-(p : ℤ))) + 1 / 2 := by
  rw [decUpper_def, decUpper_def]; push_cast; ring

/-- For `1 ≤ p` and `j ≤ 2 ^ (p - 1) - 1`, `decUpper p j ≤ 2 ^ p - 1`. -/
theorem decUpper_le_two_pow_sub_one {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ 2 ^ (p - 1) - 1) :
    decUpper p j ≤ (2 : ℝ) ^ p - 1 := by
  have := Nat.one_le_two_pow (n := p - 1)
  have hm_le : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ (p - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at hm_le
  have hM := two_pow_pred_mul_neg_zpow hp
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by rw [← pow_succ' 2 (p - 1)]; congr 1; omega
  have hfac : 0 ≤ 5 / 2 - ((2 : ℝ) ^ (p - 1) + ((j : ℝ) + 1) + 1) * (2 : ℝ) ^ (-(p : ℤ)) := by
    have hpow_le : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 / 2 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(p : ℤ) ≤ -1)
    have := mul_le_mul_of_nonneg_right (by linarith :
      (2 : ℝ) ^ (p - 1) + ((j : ℝ) + 1) + 1 ≤ 2 * (2 : ℝ) ^ (p - 1) + 1)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(p : ℤ)))
    linarith [show (2 * (2 : ℝ) ^ (p - 1) + 1) * (2 : ℝ) ^ (-(p : ℤ)) =
      1 + (2 : ℝ) ^ (-(p : ℤ)) by linear_combination 2 * hM]
  have hdiff : ((2 : ℝ) ^ p - 1) - decUpper p j = ((2 : ℝ) ^ (p - 1) - ((j : ℝ) + 1)) *
      (5 / 2 - ((2 : ℝ) ^ (p - 1) + ((j : ℝ) + 1) + 1) * (2 : ℝ) ^ (-(p : ℤ))) := by
    rw [decUpper_def, h2p]; generalize (2 : ℝ) ^ (p - 1) = M at hM ⊢
    linear_combination (M + 1) * hM
  linarith [mul_nonneg (sub_nonneg.mpr hm_le) hfac]

/-- Explicit partial-sum upper bound `s_j ≤ decUpper p j * 2 ^ e₀` for `rnBinade p`. -/
theorem recursiveSumAux_decreasing_le_decUpper {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, IsBinaryFloat p (x i))
    (hdec : ∀ i j : Fin n, i < j → x j < x i)
    (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i) {j : ℕ} (hj : j < n) :
    recursiveSumAux (rnBinade p) x j ≤
      decUpper p j * (2 : ℝ) ^ binadeExponent (x ⟨0, hn⟩) := by
  have hn_le := card_binade_half_lt_le hp hn hx hdec hlb
  have hpos : ∀ i : Fin n, 0 < x i := fun i ↦ by linarith [hlb ⟨0, hn⟩, hlb i]
  induction j with
  | zero =>
    rw [recursiveSumAux_zero, dite_eq_left_of_eq_true (eq_true (by omega)), decUpper_zero]
    simpa using term_upper_bound_of_decreasing hp hn hx hdec hlb hj
  | succ j ih =>
    have hs_nn := recursiveSumAux_nonneg (rnBinade_mono hp) (rnBinade_zero p) x
      (fun i ↦ (hpos i).le) j
    set e₀ : ℤ := binadeExponent (x ⟨0, hn⟩)
    set y : ℝ := recursiveSumAux (rnBinade p) x j + x ⟨j + 1, hj⟩
    have := ih (Nat.lt_of_succ_lt hj); have := term_upper_bound_of_decreasing hp hn hx hdec hlb hj
    have hy_le : y ≤ (decUpper p (j + 1) - 1 / 2) * (2 : ℝ) ^ e₀ := by
      rw [decUpper_succ]; dsimp [y]; linarith
    have hulp := half_binadeUlp_le_half_zpow_of_lt (by linarith [hpos ⟨j + 1, hj⟩])
      (hy_le.trans_lt (mul_zpow_lt_zpow_add p (by
        linarith [decUpper_le_two_pow_sub_one hp (by omega : j + 1 ≤ 2 ^ (p - 1) - 1)])))
    simp only [recursiveSumAux_succ, hj, ↓reduceDIte]
    linarith [(abs_le.mp (abs_rnBinade_sub_le_half_ulp p y)).2]

/-- Strict binade upper bound `s_j < 2 ^ (e₀ + p)` for every `j < n` under `rnBinade p`. -/
theorem recursiveSumAux_decreasing_lt_two_pow {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, IsBinaryFloat p (x i))
    (hdec : ∀ i j : Fin n, i < j → x j < x i)
    (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i) {j : ℕ} (hj : j < n) :
    recursiveSumAux (rnBinade p) x j < (2 : ℝ) ^ (binadeExponent (x ⟨0, hn⟩) + (p : ℤ)) := by
  have hn_le := card_binade_half_lt_le hp hn hx hdec hlb
  exact (recursiveSumAux_decreasing_le_decUpper hp hn hx hdec hlb hj).trans_lt
    (mul_zpow_lt_zpow_add p (by
      linarith [decUpper_le_two_pow_sub_one hp (by omega : j ≤ 2 ^ (p - 1) - 1)]))

end RecursiveBounds

/-! ### Main stagnation-prevention theorems (`thm:decsum-lb`) -/

section MainTheorems

/-- Decreasing-sequence lower bound on the unbounded precision-`p` binary grid (`rnBinade p`). -/
theorem thm_decsum_lb_binade {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, IsBinaryFloat p (x i)) (hpos : ∀ i, 0 < x i)
    (hdec : ∀ i j : Fin n, i < j → x j < x i) (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i) :
    ¬ HasTotalStagnation (rnBinade p) (binadePreservedBits p) x := by
  rw [hasTotalStagnation_iff_exists]; rintro ⟨⟨i, hi⟩, hstep⟩
  rw [isTotalAbsorptionStep_iff] at hstep
  set s := recursiveSumAux (rnBinade p) x i; set addend := x ⟨i + 1, by omega⟩
  have hs_mono := recursiveSumAux_mono (rnBinade_mono hp) x (fun j ↦ (hpos j).le) fun k ↦
    rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_recursiveSumAux hp x hx k)
  have hx₀_le : x ⟨0, hn⟩ ≤ s := by
    simpa [recursiveSumAux_zero, show 0 < n by omega] using hs_mono (Nat.zero_le i)
  have hs_pos : 0 < s := lt_of_lt_of_le (hpos ⟨0, hn⟩) hx₀_le
  have hulp : binadeUlp p s / 2 < addend := by
    have := half_binadeUlp_le_half_zpow_of_lt hs_pos
      (recursiveSumAux_decreasing_lt_two_pow hp hn hx hdec hlb (by omega : i < n))
    have := (zpow_binadeExponent_bounds_of_pos (hpos ⟨0, hn⟩)).1
    linarith [hlb ⟨i + 1, by omega⟩]
  have hinc :=
    lt_rnBinade_add_of_half_ulp_lt hp (isBinaryFloat_recursiveSumAux hp x hx i) hs_pos hulp
  exact hstep.2.elim (fun h ↦ hinc.ne' h) fun h ↦
    (lt_trans (lt_of_lt_of_le (hdec ⟨0, hn⟩ _ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ i)))
      hx₀_le) hinc).ne' h

private lemma maxNormal_bound_of_no_ovf {fmt : BinaryFormat} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hno_ovf : (2 : ℝ) ^ (fmt.precision - 1) * x₀ < largestFinite fmt) :
    ((2 : ℝ) ^ fmt.precision - 1) * (2 : ℝ) ^ binadeExponent x₀ ≤ largestFinite fmt := by
  set p := fmt.precision; set e₀ := binadeExponent x₀
  have hexp_le : e₀ + (fmt.fracBits : ℤ) ≤ fmt.maxNormalExponent := by
    refine Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ?_)
    calc (2 : ℝ) ^ (e₀ + (fmt.fracBits : ℤ)) = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ e₀ := by
          rw [← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (fmt.fracBits : ℤ) by
            simp [p, BinaryFormat.precision_def], ← zpow_add₀ (by norm_num), add_comm]
      _ ≤ (2 : ℝ) ^ (p - 1) * x₀ := mul_le_mul_of_nonneg_left
          (zpow_binadeExponent_bounds_of_pos hx₀).1 (by positivity)
      _ < largestFinite fmt := hno_ovf
      _ < (2 : ℝ) ^ (fmt.maxNormalExponent + 1) := largestFinite_lt_zpow_maxNormal_add_one fmt
  have hrewrite : ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ e₀ =
      (2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ (e₀ + (fmt.fracBits : ℤ)) := by
    rw [show p = fmt.fracBits + 1 from BinaryFormat.precision_def fmt, pow_succ', sub_mul,
      one_mul, sub_mul, zpow_add₀ (by norm_num), ← zpow_natCast]
    linear_combination (2 : ℝ) ^ e₀ * (by rw [← zpow_add₀ (by norm_num)]; simp :
      (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) * (2 : ℝ) ^ (fmt.fracBits : ℤ) = 1)
  rw [hrewrite, largestFinite_def]
  refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hexp_le) ?_
  linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : -(fmt.fracBits : ℤ) ≤ 0), show (2 : ℝ) ^ (0 : ℤ) = 1 by norm_num]

/-- Finite IEEE-754 decreasing-sequence lower bound (`thm:decsum-lb`) covering both normal and
subnormal `x₀`: every partial sum stays finite in `fmt` and no total stagnation occurs. -/
theorem thm_decsum_lb_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hfin : ∀ i, IsFiniteBinaryFloat fmt (x i)) (hpos : ∀ i, 0 < x i)
    (hdec : ∀ i j : Fin n, i < j → x j < x i) (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i)
    (hno_ovf : (2 : ℝ) ^ (fmt.precision - 1) * x ⟨0, hn⟩ < largestFinite fmt) :
    (∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k)) ∧
      ¬ HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) x ∧
      ¬ HasTotalStagnation (formatRound fmt) (binadePreservedBits fmt.precision) x := by
  set p : ℕ := fmt.precision; set x₀ : ℝ := x ⟨0, hn⟩; set e₀ : ℤ := binadeExponent x₀
  have hp : 1 ≤ p := fmt.one_le_precision
  have hx : ∀ i, IsBinaryFloat p (x i) := fun i ↦ isBinaryFloat_of_isFiniteBinaryFloat (hfin i)
  have hn_le : n ≤ 2 ^ (p - 1) := card_binade_half_lt_le hp hn hx hdec hlb
  have hx₀_pos : 0 < x₀ := hpos ⟨0, hn⟩; have he₀_pos : (0 : ℝ) < (2 : ℝ) ^ e₀ := by positivity
  have hmax_le := maxNormal_bound_of_no_ovf hx₀_pos hno_ovf
  have hbound : ∀ k : ℕ, (hk : k < n) →
      recursiveSumAux (formatRound fmt) x k ≤ decUpper p k * (2 : ℝ) ^ e₀ ∧
        IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k) := by
    intro k; induction k with
    | zero =>
      intro _
      rw [recursiveSumAux_zero, dite_eq_left_of_eq_true (eq_true (by omega)), decUpper_zero]
      exact ⟨by simpa using term_upper_bound_of_decreasing hp hn hx hdec hlb hn, hfin ⟨0, hn⟩⟩
    | succ k ih =>
      intro hk1; obtain ⟨hs_le, hs_fin⟩ := ih (Nat.lt_of_succ_lt hk1)
      set s := recursiveSumAux (formatRound fmt) x k; set y := s + x ⟨k + 1, hk1⟩
      have hy_pos : 0 < y := add_pos_of_nonneg_of_pos (recursiveSumAux_nonneg
        (formatRound_mono fmt) (formatRound_zero fmt) x (fun i ↦ (hpos i).le) k) (hpos _)
      have hdec_le := decUpper_le_two_pow_sub_one hp (by omega : k + 1 ≤ 2 ^ (p - 1) - 1)
      have hy_le : y ≤ (decUpper p (k + 1) - 1 / 2) * (2 : ℝ) ^ e₀ := by
        have := term_upper_bound_of_decreasing hp hn hx hdec hlb hk1
        rw [decUpper_succ]; dsimp [y]; linarith
      have hulp := half_binadeUlp_le_half_zpow_of_lt hy_pos
        (hy_le.trans_lt (mul_zpow_lt_zpow_add p (by linarith)))
      have hrn_le : rnBinade p y ≤ decUpper p (k + 1) * (2 : ℝ) ^ e₀ := by
        linarith [(abs_le.mp (abs_rnBinade_sub_le_half_ulp p y)).2]
      have hrn_abs_le : |rnBinade p y| ≤ largestFinite fmt := by
        rw [abs_of_nonneg (by simpa only [rnBinade_zero] using rnBinade_mono hp hy_pos.le)]
        exact hrn_le.trans ((mul_le_mul_of_nonneg_right hdec_le he₀_pos.le).trans hmax_le)
      simp only [recursiveSumAux_succ, hk1, ↓reduceDIte]
      refine ⟨?_, isFiniteBinaryFloat_formatRound hexp hrn_abs_le⟩
      by_cases hsub : |y| < smallestNormal fmt
      · obtain ⟨ms, hms⟩ := exists_int_mul_smallestSubnormal hs_fin
        obtain ⟨ma, hma⟩ := exists_int_mul_smallestSubnormal (hfin ⟨k + 1, hk1⟩)
        have hy_int : y = ((ms + ma : ℤ) : ℝ) * smallestSubnormal fmt := by
          dsimp [y]; rw [hms, hma, Int.cast_add, add_mul]
        rw [formatRound_of_lt_smallestNormal hsub, hy_int,
          mul_div_cancel_right₀ _ (smallestSubnormal_pos fmt).ne', roundEven_intCast, ← hy_int]
        linarith
      · rw [formatRound_of_smallestNormal_le (not_lt.mp hsub)]; exact hrn_le
  have hfin_all : ∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k) := fun k ↦
    (lt_or_ge k n).elim (fun hk ↦ (hbound k hk).2) fun hk ↦ by
      rw [show k = n - 1 + (k - (n - 1)) by omega, recursiveSumAux_eq_of_ge hn x (k - (n - 1))]
      exact (hbound (n - 1) (by omega)).2
  have hno_step : ∀ i : Fin (n - 1),
      let s := recursiveSumAux (formatRound fmt) x i.1; let addend := x ⟨i.1 + 1, by omega⟩
      formatRound fmt (s + addend) ≠ s ∧ formatRound fmt (s + addend) ≠ addend := by
    intro i; set s := recursiveSumAux (formatRound fmt) x i.1; set addend := x ⟨i.1 + 1, by omega⟩
    have hx₀_le : x₀ ≤ s := by
      simpa [recursiveSumAux_zero, show 0 < n by omega] using recursiveSumAux_mono
        (formatRound_mono fmt) x (fun j ↦ (hpos j).le)
        (fun k ↦ formatRound_eq_self_of_isFiniteBinaryFloat (hfin_all k)) (Nat.zero_le i.1)
    have hs_pos : 0 < s := lt_of_lt_of_le hx₀_pos hx₀_le
    have hulp : formatUlp fmt s / 2 < addend := by
      by_cases hsub : |s| < smallestNormal fmt
      · rw [formatUlp_of_lt_smallestNormal hs_pos.ne' hsub]
        have := (smallestSubnormal_le_abs_of_isFiniteBinaryFloat
          (hfin ⟨i.1 + 1, by omega⟩) (hpos _).ne').trans_eq (abs_of_pos (hpos _))
        linarith [smallestSubnormal_pos fmt]
      · rw [formatUlp_of_smallestNormal_le (not_lt.mp hsub)]
        have := half_binadeUlp_le_half_zpow_of_lt hs_pos
          ((hbound i.1 (by omega)).1.trans_lt (mul_zpow_lt_zpow_add p (by
            linarith [decUpper_le_two_pow_sub_one hp (by omega : i.1 ≤ 2 ^ (p - 1) - 1)])))
        have := (zpow_binadeExponent_bounds_of_pos hx₀_pos).1
        linarith [hlb ⟨i.1 + 1, by omega⟩]
    have hinc := lt_formatRound_add_of_half_ulp_lt (hfin_all i.1) hs_pos hulp
    exact ⟨hinc.ne', (lt_trans (lt_of_lt_of_le
      (hdec ⟨0, hn⟩ _ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ i.1))) hx₀_le) hinc).ne'⟩
  refine ⟨hfin_all, ?_, ?_⟩ <;> exact (hasTotalStagnation_iff_exists _ _ x).not.mpr fun ⟨i, h⟩ ↦
    ((isTotalAbsorptionStep_iff _ _ x i).mp h).2.elim (hno_step i).1 (hno_step i).2

/-- Specialization of `thm_decsum_lb_format` to IEEE-754 `binary16`. -/
theorem thm_decsum_lb_binary16 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hfin : ∀ i, IsFiniteBinaryFloat binary16Format (x i)) (hpos : ∀ i, 0 < x i)
    (hdec : ∀ i j : Fin n, i < j → x j < x i) (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i)
    (hno_ovf : (1024 : ℝ) * x ⟨0, hn⟩ < 65504) :
    (∀ k, IsFiniteBinaryFloat binary16Format (recursiveSumAux (formatRound binary16Format) x k)) ∧
      ¬ HasTotalStagnation (formatRound binary16Format) (formatPreservedBits binary16Format) x ∧
      ¬ HasTotalStagnation (formatRound binary16Format)
          (binadePreservedBits binary16Format.precision) x := by
  refine thm_decsum_lb_format (by rw [binary16Format_def]; norm_num) hn hfin hpos hdec hlb ?_
  rw [binary16Format_params.1, binary16_largestFinite_eq]; norm_num at hno_ovf ⊢; exact hno_ovf

/-- Specialization of `thm_decsum_lb_format` to IEEE-754 `binary32`. -/
theorem thm_decsum_lb_binary32 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hfin : ∀ i, IsFiniteBinaryFloat binary32Format (x i)) (hpos : ∀ i, 0 < x i)
    (hdec : ∀ i j : Fin n, i < j → x j < x i) (hlb : ∀ i : Fin n, x ⟨0, hn⟩ / 2 < x i)
    (hno_ovf : (2 : ℝ) ^ 23 * x ⟨0, hn⟩ < largestFinite binary32Format) :
    (∀ k, IsFiniteBinaryFloat binary32Format (recursiveSumAux (formatRound binary32Format) x k)) ∧
      ¬ HasTotalStagnation (formatRound binary32Format) (formatPreservedBits binary32Format) x ∧
      ¬ HasTotalStagnation (formatRound binary32Format)
          (binadePreservedBits binary32Format.precision) x := by
  refine thm_decsum_lb_format (by rw [binary32Format_def]; norm_num) hn hfin hpos hdec hlb ?_
  rwa [binary32Format_params.1]

/-- Negative-sequence counterpart of `thm_decsum_lb_binade`. -/
theorem thm_decsum_lb_neg_binade {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, IsBinaryFloat p (x i)) (hneg : ∀ i, x i < 0)
    (hinc : ∀ i j : Fin n, i < j → x i < x j) (hlb : ∀ i : Fin n, x i < x ⟨0, hn⟩ / 2) :
    ¬ HasTotalStagnation (rnBinade p) (binadePreservedBits p) x := by
  rw [← hasTotalStagnation_neg_iff (rnBinade_neg p) (binadePreservedBits_neg p) x]
  exact thm_decsum_lb_binade hp hn (fun i ↦ (hx i).neg) (fun i ↦ neg_pos.mpr (hneg i))
    (fun i j hij ↦ neg_lt_neg (hinc i j hij)) (fun i ↦ by linarith [hlb i])

/-- Negative-sequence counterpart of `thm_decsum_lb_format`. -/
theorem thm_decsum_lb_neg_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits) {n : ℕ}
    (hn : 1 ≤ n) {x : Fin n → ℝ} (hfin : ∀ i, IsFiniteBinaryFloat fmt (x i))
    (hneg : ∀ i, x i < 0) (hinc : ∀ i j : Fin n, i < j → x i < x j)
    (hlb : ∀ i : Fin n, x i < x ⟨0, hn⟩ / 2)
    (hno_ovf : (2 : ℝ) ^ (fmt.precision - 1) * |x ⟨0, hn⟩| < largestFinite fmt) :
    (∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k)) ∧
      ¬ HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) x ∧
      ¬ HasTotalStagnation (formatRound fmt) (binadePreservedBits fmt.precision) x := by
  have hpos_res := thm_decsum_lb_format hexp hn (x := fun i ↦ -x i)
    (fun i ↦ (hfin i).neg) (fun i ↦ neg_pos.mpr (hneg i))
    (fun i j hij ↦ neg_lt_neg (hinc i j hij)) (fun i ↦ by linarith [hlb i])
    (by simpa only [abs_of_neg (hneg ⟨0, hn⟩)] using hno_ovf)
  refine ⟨fun k ↦ ?_,
    (hasTotalStagnation_neg_iff (formatRound_neg fmt) (formatPreservedBits_neg fmt) x).not.mp
      hpos_res.2.1,
    (hasTotalStagnation_neg_iff (formatRound_neg fmt)
      (binadePreservedBits_neg fmt.precision) x).not.mp hpos_res.2.2⟩
  rw [← neg_neg (recursiveSumAux (formatRound fmt) x k),
    ← recursiveSumAux_neg_of_odd (formatRound_neg fmt)]
  exact (hpos_res.1 k).neg

end MainTheorems

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma binary16_eighth_seq_prop {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    let x : Fin n → ℝ := fun i ↦ (15 - (i.1 : ℝ)) / 8
    (∀ i, IsFiniteBinaryFloat binary16Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i < j → x j < x i) ∧ (∀ i : Fin n, x ⟨0, hn1⟩ / 2 < x i) ∧
      (1024 : ℝ) * x ⟨0, hn1⟩ < 65504 ∧
      ¬ HasTotalStagnation (formatRound binary16Format)
        (formatPreservedBits binary16Format) x := by
  let x : Fin n → ℝ := fun i ↦ (15 - (i.1 : ℝ)) / 8
  have hi7 : ∀ i : Fin n, (i.1 : ℝ) ≤ 7 := fun i ↦ by exact_mod_cast (by omega : i.1 ≤ 7)
  have hfin : ∀ i : Fin n, IsFiniteBinaryFloat binary16Format (x i) := fun i ↦ by
    have hm : ((15 - (i.1 : ℤ)) * 128).natAbs = (15 - i.1) * 128 := by
      zify; rw [abs_of_nonneg (by omega)]; omega
    refine (isFiniteBinaryFloat_iff binary16Format _).mpr
      (Or.inr (Or.inl ⟨0, (15 - (i.1 : ℤ)) * 128, by rw [binary16Format_params.2.2.1]; omega,
        by rw [binary16Format_params.2.2.2]; omega, by rw [binary16Format_def]; dsimp; omega,
        by rw [binary16Format_def]; dsimp; omega,
        by rw [binary16Format_def]; dsimp [x]; push_cast; ring⟩))
  have hpos : ∀ i : Fin n, 0 < x i := fun i ↦ by dsimp [x]; linarith [hi7 i]
  have hdec : ∀ i j : Fin n, i < j → x j < x i := fun i j hij ↦ by
    dsimp [x]; linarith [(by exact_mod_cast hij : (i.1 : ℝ) < j.1)]
  have hlb : ∀ i : Fin n, x ⟨0, hn1⟩ / 2 < x i := fun i ↦ by dsimp [x]; linarith [hi7 i]
  exact ⟨hfin, hpos, hdec, hlb, by norm_num [x],
    (thm_decsum_lb_binary16 hn1 hfin hpos hdec hlb (by norm_num [x])).2.1⟩

/-- Non-vacuity witness (`n = 4` in `binary16`): `[15/8, 14/8, 13/8, 12/8]`. -/
theorem exists_non_stagnant_decreasing_binary16_four :
    let x : Fin 4 → ℝ := ![15 / 8, 14 / 8, 13 / 8, 12 / 8]
    (∀ i, IsFiniteBinaryFloat binary16Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 4, i < j → x j < x i) ∧ (∀ i : Fin 4, x ⟨0, by omega⟩ / 2 < x i) ∧
      (1024 : ℝ) * x ⟨0, by omega⟩ < 65504 ∧
      ¬ HasTotalStagnation (formatRound binary16Format)
        (formatPreservedBits binary16Format) x := by
  simpa only [show (![15 / 8, 14 / 8, 13 / 8, 12 / 8] : Fin 4 → ℝ) =
      fun i ↦ (15 - (i.1 : ℝ)) / 8 by ext i; fin_cases i <;> norm_num] using
    binary16_eighth_seq_prop (n := 4) (by omega) (by omega)

/-- Non-vacuity witness (`n = 8` in `binary16`): `x_i = (15 - i) / 8`. -/
theorem exists_non_stagnant_decreasing_binary16_eight :
    let x : Fin 8 → ℝ := fun i ↦ (15 - (i.1 : ℝ)) / 8
    (∀ i, IsFiniteBinaryFloat binary16Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 8, i < j → x j < x i) ∧ (∀ i : Fin 8, x ⟨0, by omega⟩ / 2 < x i) ∧
      (1024 : ℝ) * x ⟨0, by omega⟩ < 65504 ∧
      ¬ HasTotalStagnation (formatRound binary16Format)
        (formatPreservedBits binary16Format) x :=
  binary16_eighth_seq_prop (n := 8) (by omega) (by omega)

/-- Sharpness witness: dropping `x_k > x₀ / 2` in `binary16` allows total stagnation. -/
theorem exists_hasTotalStagnation_when_half_lb_violated :
    ∃ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ),
      (∀ i, IsFiniteBinaryFloat binary16Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i < j → x j < x i) ∧ (1024 : ℝ) * x ⟨0, hn⟩ < 65504 ∧
      HasTotalStagnation (formatRound binary16Format) (formatPreservedBits binary16Format) x := by
  let x : Fin 2 → ℝ := ![1, (2 : ℝ) ^ (-12 : ℤ)]
  have hsn : smallestNormal binary16Format = (2 : ℝ) ^ (-14 : ℤ) := by
    rw [smallestNormal_def, binary16Format_params.2.2.1]
  refine ⟨2, by omega, x, fun i ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [x], ?_,
      by norm_num [x], ?_⟩
  · fin_cases i
    · exact isFiniteBinaryFloat_one (by rw [binary16Format_def]; norm_num)
    · dsimp [x]; rw [← rnBinade_zpow_two binary16Format.one_le_precision (-12)]
      exact isFiniteBinaryFloat_rnBinade (by rw [hsn]; norm_num)
        (by rw [binary16_largestFinite_eq]; norm_num)
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; norm_num [x]
  · rw [hasTotalStagnation_iff_exists]
    refine ⟨⟨0, by omega⟩, (isTotalAbsorptionStep_iff _ _ x _).mpr ?_⟩
    have hlt : (2 : ℝ) ^ (-12 : ℤ) < formatUlp binary16Format 1 / 2 := by
      rw [formatUlp_of_smallestNormal_le (by rw [hsn]; norm_num), binadeUlp_one, machineEps_def,
        binary16Format_params.1]; norm_num
    have habs := totalAbsorption_formatPreservedBits_of_lt_half_ulp
      (isFiniteBinaryFloat_one (by rw [binary16Format_def]; norm_num)) one_pos
      (by rw [hsn]; norm_num) hlt
    simpa [x] using And.intro habs.1 (Or.inl habs.2)

/-- Erratum counterexample for the proof step `fl(k * x₁ + x₁) = (k + 1) * x₁` (`main.tex:360`):
for every precision `p ≥ 2` and `x₁ = 1 + 2^(-(p-1))` (with `k = 2 ≤ 2^(p-1)`), `x₁` is a
positive precision-`p` binary float yet `rnBinade p (2 * x₁ + x₁) ≠ 3 * x₁`. -/
theorem exists_not_rnBinade_mul_add_eq_binade {p : ℕ} (hp : 2 ≤ p) :
    let x₁ : ℝ := 1 + (2 : ℝ) ^ (-((p - 1 : ℕ) : ℤ))
    2 ≤ 2 ^ (p - 1) ∧ IsBinaryFloat p x₁ ∧ 0 < x₁ ∧ rnBinade p (2 * x₁ + x₁) ≠ 3 * x₁ := by
  intro x₁
  have hp1 : 1 ≤ p := by omega
  have hk_le : 2 ≤ 2 ^ (p - 1) :=
    (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx₁_eq : x₁ = 1 + machineEps p := by
    dsimp [x₁]; rw [machineEps_def]; congr 2; omega
  have hx₁_flt : IsBinaryFloat p x₁ := hx₁_eq ▸ isBinaryFloat_one_add_machineEps hp1
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
  refine ⟨hk_le, hx₁_flt, hx₁_pos, ?_⟩
  intro hfl
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have hx₁_val : x₁ = 3 / 2 := by dsimp [x₁]; norm_num
    have hsum : 2 * x₁ + x₁ = 9 / 2 := by rw [hx₁_val]; ring
    have hexp : binadeExponent (9 / 2 : ℝ) = 2 := by
      rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    have hulp : binadeUlp 2 (9 / 2 : ℝ) = 2 := by
      rw [binadeUlp_of_ne_zero 2 (by norm_num), hexp]; norm_num
    have hre : roundEven ((9 / 2 : ℝ) / 2) = 2 := by
      apply roundEven_eq_of_abs_sub_lt_half; norm_num
    have hrnd : rnBinade 2 (2 * x₁ + x₁) = 4 := by
      rw [hsum, rnBinade_of_ne_zero 2 (by norm_num), hulp, hre]; norm_num
    rw [hrnd, hx₁_val] at hfl
    norm_num at hfl
  · rw [show 2 * x₁ + x₁ = 3 * x₁ by ring, rnBinade_eq_self_iff hp1] at hfl
    rcases (isBinaryFloat_iff p (3 * x₁)).mp hfl with h0 | ⟨e, m, hm_lo, hm_hi, heq⟩
    · linarith
    · have hm_pos : 0 < m := by
        have hmul_pos : 0 < (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by rw [← heq]; positivity
        exact_mod_cast pos_of_mul_pos_left hmul_pos (by positivity)
      have hm_nat : (m.natAbs : ℝ) = (m : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm_pos.le]
      have hx₁_hi : (2 : ℝ) ^ (-((p - 1 : ℕ) : ℤ)) ≤ 1 / 4 := by
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by omega : -((p - 1 : ℕ) : ℤ) ≤ -2)
        norm_num at this ⊢; exact this
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((p - 1 : ℕ) : ℤ)) := by positivity
      have h3lo : (2 : ℝ) ^ (1 : ℤ) ≤ 3 * x₁ := by
        rw [zpow_one]; dsimp [x₁]; linarith
      have h3hi : 3 * x₁ < (2 : ℝ) ^ (2 : ℤ) := by
        rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]; dsimp [x₁]; linarith
      have hlo : (2 : ℝ) ^ e ≤ 3 * x₁ := by
        have hm1 : (2 : ℝ) ^ (p - 1) ≤ (m : ℝ) := hm_nat ▸ (by exact_mod_cast hm_lo)
        have := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ (2 : ℝ) ^ (e + 1 - (p : ℤ)))
        rw [← heq, ← zpow_natCast, Nat.cast_sub hp1, Nat.cast_one,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this
        simpa [show (p : ℤ) - 1 + (e + 1 - (p : ℤ)) = e by ring] using this
      have hhi : 3 * x₁ < (2 : ℝ) ^ (e + 1) := by
        have hm1 : (m : ℝ) < (2 : ℝ) ^ p := hm_nat ▸ (by exact_mod_cast hm_hi)
        have := mul_lt_mul_of_pos_right hm1 (by positivity : 0 < (2 : ℝ) ^ (e + 1 - (p : ℤ)))
        rw [← heq, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this
        simpa [show (p : ℤ) + (e + 1 - (p : ℤ)) = e + 1 by ring] using this
      have he1 : e = 1 := by
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hlo.trans_lt h3hi)
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (h3lo.trans_lt hhi)
        omega
      rw [he1] at heq
      have hmul := congrArg (fun z : ℝ ↦ z * (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ)) heq
      have hL : 3 * x₁ * (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) = ((3 * (2 ^ (p - 1) + 1) : ℕ) : ℝ) := by
        dsimp [x₁]
        rw [mul_assoc, add_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          neg_add_cancel, zpow_zero, zpow_natCast]
        push_cast; ring
      have hR : (m : ℝ) * (2 : ℝ) ^ ((1 : ℤ) + 1 - (p : ℤ)) * (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) =
          ((2 * m : ℤ) : ℝ) := by
        rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (1 : ℤ) + 1 - (p : ℤ) + ((p - 1 : ℕ) : ℤ) = 1 by omega, zpow_one]
        push_cast; ring
      have hint : (3 * (2 ^ (p - 1) + 1 : ℕ) : ℤ) = 2 * m := by
        exact_mod_cast hL.symm.trans (hmul.trans hR)
      have heven_pow : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
        rw [← pow_succ' 2 (p - 2)]; congr 1; omega
      rw [heven_pow] at hint
      push_cast at hint
      omega

/-- Finite IEEE-754 counterexample for `fl(k * x₁ + x₁) = (k + 1) * x₁` (`main.tex:360`). -/
theorem exists_not_formatRound_mul_add_eq_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits)
    (hprec : 2 ≤ fmt.precision) (hmax : 2 ≤ fmt.maxNormalExponent) :
    let x₁ : ℝ := 1 + (2 : ℝ) ^ (-((fmt.precision - 1 : ℕ) : ℤ))
    2 ≤ 2 ^ (fmt.precision - 1) ∧ IsFiniteBinaryFloat fmt x₁ ∧ 0 < x₁ ∧
      formatRound fmt (2 * x₁ + x₁) ≠ 3 * x₁ := by
  intro x₁
  obtain ⟨hk_le, hx₁_bin, hx₁_pos, hne⟩ := exists_not_rnBinade_mul_add_eq_binade hprec
  have hsn_le_1 : smallestNormal fmt ≤ 1 := by
    rw [smallestNormal_def, ← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (fmt.minNormalExponent_nonpos hexp)
  have hx₁_ge1 : 1 ≤ x₁ := by
    dsimp [x₁]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (-((fmt.precision - 1 : ℕ) : ℤ)) by positivity]
  have hx₁_le2 : x₁ ≤ 2 := by
    have hpow : (2 : ℝ) ^ (-((fmt.precision - 1 : ℕ) : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    dsimp [x₁]; linarith
  have h6_le_lf : (6 : ℝ) ≤ largestFinite fmt := by
    rw [largestFinite_def]
    have hfb : 1 ≤ fmt.fracBits := by rw [BinaryFormat.precision_def] at hprec; omega
    have hm : (3 / 2 : ℝ) ≤ 2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(fmt.fracBits : ℤ) ≤ -1)
      norm_num at this ⊢; linarith
    have he2 : (4 : ℝ) ≤ (2 : ℝ) ^ fmt.maxNormalExponent := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmax
      norm_num at this; exact this
    nlinarith
  have hx₁_fin : IsFiniteBinaryFloat fmt x₁ := by
    have hrn : rnBinade fmt.precision x₁ = x₁ :=
      rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision hx₁_bin
    rw [← hrn]
    exact isFiniteBinaryFloat_rnBinade
      (by rw [abs_of_pos hx₁_pos]; linarith)
      (by rw [abs_of_pos hx₁_pos]; linarith)
  have hnorm3 : smallestNormal fmt ≤ |2 * x₁ + x₁| := by
    rw [abs_of_pos (by linarith)]; linarith
  refine ⟨hk_le, hx₁_fin, hx₁_pos, ?_⟩
  rwa [formatRound_of_smallestNormal_le hnorm3]

/-- Concrete `binary32` counterexample for `fl(k * x₁ + x₁) = (k + 1) * x₁` (`main.tex:360`). -/
theorem exists_not_formatRound_mul_add_eq_binary32 :
    let x₁ : ℝ := 1 + (2 : ℝ) ^ (-23 : ℤ)
    IsFiniteBinaryFloat binary32Format x₁ ∧ 0 < x₁ ∧
      formatRound binary32Format (2 * x₁ + x₁) ≠ 3 * x₁ := by
  have ⟨_, hfin, hpos, hne⟩ := exists_not_formatRound_mul_add_eq_format (fmt := binary32Format)
    (by rw [binary32Format_def]; norm_num)
    (by rw [binary32Format_params.1]; norm_num)
    (by rw [binary32Format_params.2.2.2]; norm_num)
  have h23 : (-((24 - 1 : ℕ) : ℤ)) = (-23 : ℤ) := by norm_num
  rw [binary32Format_params.1, h23] at hfin hpos hne
  exact ⟨hfin, hpos, hne⟩

end Witnesses

end Papers.arxiv_2610_10819
