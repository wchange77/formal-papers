module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifeng Zhang, Ning Kang, Tom Ryder,
   Zhenguo Li, "iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a
   Uniform Coder", arXiv:2111.00965 (v1), https://arxiv.org/abs/2111.00965. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00965.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Uniform Entropy Coders in AC, rANS, and UBCS

This module formalizes the dynamic uniform entropy coding framework comparing Arithmetic Coding
(AC), range Asymmetric Numeral Systems (rANS), and Uniform Base Conversion Systems (UBCS) for
*iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a Uniform Coder*
(`arXiv:2111.00965v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00965.uniformPMF`, `uniformCDF`, `uniformInvCDF`, `sum_uniformPMF`,
  `uniformInvCDF_eq_iff`, `uniformInvCDF_of_mem_Ico`: integer-mapped uniform PMF $l_s$, CDF $b_s$,
  and closed-form inverse CDF $\min(\lfloor b / \lfloor m / R \rfloor \rfloor, R - 1)$ on $[0, m)$.
* `Papers.arxiv_2111_00965.uniformPMF_last_eq_div_add_mod`,
  `uniformPMF_zero_lt_last_of_not_dvd`, `uniformPMF_last_ne_zero_of_not_dvd`,
  `forall_lt_uniformPMF_eq_iff_dvd`, `uniformPMF_div_lt_and_gt_inv_of_not_dvd`: strict bucket
  non-uniformity and probability distortion when $R \nmid m$ and $1 < R \le m$.
* `Papers.arxiv_2111_00965.acUniformEncodeInterval`, `acUniformDecodeSymbol`,
  `acUniformDecodeStep`, `acUniformEncodeInterval_nested`,
  `acUniformDecodeStep_of_mem_encodeInterval`, `acUniformDecodeAll_of_mem_encodeAll`: single-step
  and multi-step dynamic uniform Arithmetic Coding.
* `Papers.arxiv_2111_00965.ransUniformEncodeStep`, `ransUniformDecodeStep`,
  `ransUniformDecodeStep_ransUniformEncodeStep`, `ransUniformEncodeStep_ransUniformDecodeStep`,
  `ransUniformDecodeAll_ransUniformEncodeAll`, `ubcsRawDecodeAll_ubcsRawEncodeAll`,
  `uniform_coders_benchmark_2pow32`: single-step and multi-step LIFO rANS/UBCS round-trips and
  $m = 2^{32}$ non-vacuity benchmark.

## Source correspondence

* Appendix D (`Dynamic Uniform Entropy Coder in AC, ANS and UBCS`, lines 992–1043, Equations
  (16)–(17)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00965

open Finset

/-! ### 1. Integer-Mapped Uniform PMF, CDF, and Direct Closed-Form Inverse CDF -/

/-- Integer-mapped uniform PMF $l_s = \lfloor m / R \rfloor$ for $s < R - 1$ and
$m - (R - 1)\lfloor m / R \rfloor$ for $s \ge R - 1$. -/
def uniformPMF (m R s : ℕ) : ℕ := if s < R - 1 then m / R else m - (R - 1) * (m / R)

/-- Integer-mapped uniform CDF $b_s = \lfloor m / R \rfloor \cdot s$. -/
def uniformCDF (m R s : ℕ) : ℕ := (m / R) * s

/-- Direct closed-form inverse CDF $\min(\lfloor b / \lfloor m / R \rfloor \rfloor, R - 1)$. -/
def uniformInvCDF (m R b : ℕ) : ℕ := min (b / (m / R)) (R - 1)

theorem uniformPMF_def (m R s : ℕ) :
    uniformPMF m R s = if s < R - 1 then m / R else m - (R - 1) * (m / R) := by rfl
theorem uniformCDF_def (m R s : ℕ) : uniformCDF m R s = (m / R) * s := by rfl
theorem uniformInvCDF_def (m R b : ℕ) :
    uniformInvCDF m R b = min (b / (m / R)) (R - 1) := by rfl

@[simp, grind =] theorem uniformCDF_zero (m R : ℕ) : uniformCDF m R 0 = 0 := Nat.mul_zero (m / R)

/-- For every interior symbol $s < R - 1$, `uniformPMF m R s` equals $\lfloor m / R \rfloor$. -/
theorem uniformPMF_of_lt {m R s : ℕ} (hs : s < R - 1) : uniformPMF m R s = m / R := by
  simp [uniformPMF, hs]

/-- At $s = R - 1$, `uniformPMF` absorbs residual mass $m - (R - 1) \lfloor m / R \rfloor$. -/
@[simp, grind =] theorem uniformPMF_last (m R : ℕ) :
    uniformPMF m R (R - 1) = m - (R - 1) * (m / R) := by simp [uniformPMF]

/-- Every bucket mass `uniformPMF m R s` is strictly positive whenever $1 \le R \le m$. -/
theorem uniformPMF_pos {m R : ℕ} (hR : 1 ≤ R) (hRm : R ≤ m) (s : ℕ) : 0 < uniformPMF m R s := by
  have hdiv_pos : 1 ≤ m / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  unfold uniformPMF; split_ifs
  · omega
  · have := Nat.mul_div_le m R
    have : R * (m / R) = (R - 1) * (m / R) + m / R := by
      cases R with | zero => omega | succ r => simp [Nat.succ_mul]
    omega

/-- Adjacent uniform CDF endpoints satisfy $b_s + l_s = b_{s+1}$ for $s < R - 1$. -/
theorem uniformCDF_add_uniformPMF_of_lt {m R s : ℕ} (hs : s < R - 1) :
    uniformCDF m R s + uniformPMF m R s = uniformCDF m R (s + 1) := by
  unfold uniformCDF; rw [uniformPMF_of_lt hs]; ring

/-- The final symbol bucket $[b_{R-1}, b_{R-1} + l_{R-1})$ ends exactly at $m$. -/
theorem uniformCDF_add_uniformPMF_last (m R : ℕ) :
    uniformCDF m R (R - 1) + uniformPMF m R (R - 1) = m := by
  unfold uniformCDF; rw [uniformPMF_last, Nat.mul_comm (m / R) (R - 1)]
  have := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le R 1)) (Nat.mul_div_le m R); omega

/-- Every symbol bucket $[b_s, b_s + l_s)$ for $s < R$ lies within $[0, m)$. -/
theorem uniformCDF_add_uniformPMF_le {m R s : ℕ} (hs : s < R) :
    uniformCDF m R s + uniformPMF m R s ≤ m := by
  by_cases hlt : s < R - 1
  · rw [uniformCDF_add_uniformPMF_of_lt hlt]; unfold uniformCDF
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.div_mul_le_self m R)
  · obtain rfl : s = R - 1 := by omega
    rw [uniformCDF_add_uniformPMF_last]

/-- The integer-mapped uniform PMF masses over $\{0, \dots, R - 1\}$ sum to $m$ when $1 \le R$. -/
theorem sum_uniformPMF {m R : ℕ} (hR : 1 ≤ R) : ∑ s ∈ range R, uniformPMF m R s = m := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := Nat.exists_eq_add_of_le' hR
  rw [Finset.sum_range_succ]
  have hinit : ∑ x ∈ range r, uniformPMF m (r + 1) x = r * (m / (r + 1)) := by
    rw [Finset.sum_congr rfl fun x hx =>
      uniformPMF_of_lt (by rw [Finset.mem_range] at hx; omega), Finset.sum_const, Finset.card_range,
      smul_eq_mul]
  have hlast : uniformPMF m (r + 1) r = m - r * (m / (r + 1)) := by
    simpa using uniformPMF_last m (r + 1)
  have := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ r)) (Nat.mul_div_le m (r + 1))
  rw [hinit, hlast]; omega

/-- The closed-form inverse CDF always outputs a valid symbol $s < R$ whenever $1 \le R$. -/
theorem uniformInvCDF_lt {m R : ℕ} (hR : 1 ≤ R) (b : ℕ) : uniformInvCDF m R b < R :=
  lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)

/-- Exact interval characterization: for $1 \le R \le m$, $b < m$, and $s < R$,
$\mathrm{CDF}^{-1}(b) = s$ iff $b \in [b_s, b_s + l_s)$. -/
theorem uniformInvCDF_eq_iff {m R b s : ℕ} (hR : 1 ≤ R) (hRm : R ≤ m) (hb : b < m) (hs : s < R) :
    uniformInvCDF m R b = s ↔
      uniformCDF m R s ≤ b ∧ b < uniformCDF m R s + uniformPMF m R s := by
  have hl_pos : 0 < m / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hlt : s < R - 1
  · rw [uniformPMF_of_lt hlt]; unfold uniformInvCDF uniformCDF; constructor
    · intro hmin
      have hdiv_eq : b / (m / R) = s := by omega
      have h1 := Nat.mul_div_le b (m / R)
      have h2 : b < (m / R) * (b / (m / R) + 1) := by
        have := Nat.div_add_mod b (m / R); have := Nat.mod_lt b hl_pos; linarith
      rw [hdiv_eq] at h1 h2; exact ⟨h1, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      have := (Nat.le_div_iff_mul_le hl_pos).mpr (by linarith : s * (m / R) ≤ b)
      have := (Nat.div_lt_iff_lt_mul hl_pos).mpr (by linarith : b < (s + 1) * (m / R)); omega
  · obtain rfl : s = R - 1 := by omega
    rw [uniformCDF_add_uniformPMF_last]; unfold uniformInvCDF uniformCDF; constructor
    · intro hmin
      exact ⟨by linarith [(Nat.le_div_iff_mul_le hl_pos).mp (by omega : R - 1 ≤ b / (m / R))], hb⟩
    · rintro ⟨hlo, _⟩
      have := (Nat.le_div_iff_mul_le hl_pos).mpr (by linarith : (R - 1) * (m / R) ≤ b); omega

/-- Any offset $b \in [b_s, b_s + l_s)$ for $s < R$ decodes via `uniformInvCDF` to $s$. -/
theorem uniformInvCDF_of_mem_Ico {m R b s : ℕ} (hR : 1 ≤ R) (hRm : R ≤ m) (hs : s < R)
    (hlo : uniformCDF m R s ≤ b) (hhi : b < uniformCDF m R s + uniformPMF m R s) :
    uniformInvCDF m R b = s :=
  (uniformInvCDF_eq_iff hR hRm (lt_of_lt_of_le hhi (uniformCDF_add_uniformPMF_le hs)) hs).mpr
    ⟨hlo, hhi⟩

/-- For $b < m$ and $1 \le R \le m$, $s = \mathrm{CDF}^{-1}(b)$ obeys $b \in [b_s, b_s + l_s)$. -/
theorem mem_Ico_of_uniformInvCDF {m R b : ℕ} (hR : 1 ≤ R) (hRm : R ≤ m) (hb : b < m) :
    uniformCDF m R (uniformInvCDF m R b) ≤ b ∧
      b < uniformCDF m R (uniformInvCDF m R b) + uniformPMF m R (uniformInvCDF m R b) :=
  (uniformInvCDF_eq_iff hR hRm hb (uniformInvCDF_lt hR b)).mp rfl

/-! ### 2. Strict Non-Uniformity of Integer-Mapped Uniform PMF When $R \nmid m$ -/

/-- Quotient-remainder form of the final bucket: $l_{R-1} = \lfloor m / R \rfloor + m \bmod R$. -/
theorem uniformPMF_last_eq_div_add_mod (m : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    uniformPMF m R (R - 1) = m / R + m % R := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := Nat.exists_eq_add_of_le' hR
  have hlast : uniformPMF m (r + 1) r = m - r * (m / (r + 1)) := by
    simpa using uniformPMF_last m (r + 1)
  rw [Nat.add_sub_cancel, hlast]
  nth_rw 1 [← Nat.div_add_mod m (r + 1)]
  rw [Nat.add_one_mul, Nat.add_assoc, Nat.add_sub_cancel_left]

/-- For $1 < R$, the initial bucket mass $l_0$ equals $\lfloor m / R \rfloor$. -/
theorem uniformPMF_zero_of_one_lt (m : ℕ) {R : ℕ} (hR : 1 < R) : uniformPMF m R 0 = m / R :=
  uniformPMF_of_lt (by omega)

/-- Whenever $1 < R$ and $R \nmid m$, $l_0 = \lfloor m / R \rfloor < l_{R-1}$. -/
theorem uniformPMF_zero_lt_last_of_not_dvd {m R : ℕ} (hR : 1 < R) (hndvd : ¬ R ∣ m) :
    uniformPMF m R 0 < uniformPMF m R (R - 1) := by
  rw [uniformPMF_zero_of_one_lt m hR, uniformPMF_last_eq_div_add_mod m (by omega)]
  have : m % R ≠ 0 := mt Nat.dvd_of_mod_eq_zero hndvd; omega

/-- Whenever $1 < R$ and $R \nmid m$, `uniformPMF m R (R - 1) ≠ uniformPMF m R 0`. -/
theorem uniformPMF_last_ne_zero_of_not_dvd {m R : ℕ} (hR : 1 < R) (hndvd : ¬ R ∣ m) :
    uniformPMF m R (R - 1) ≠ uniformPMF m R 0 :=
  ne_of_gt (uniformPMF_zero_lt_last_of_not_dvd hR hndvd)

/-- For $1 < R$, all buckets $s < R$ have equal width $\lfloor m / R \rfloor$ iff $R \mid m$. -/
theorem forall_lt_uniformPMF_eq_iff_dvd {m R : ℕ} (hR : 1 < R) :
    (∀ s < R, uniformPMF m R s = m / R) ↔ R ∣ m := by
  refine ⟨fun hall => ?_, fun hdvd s hs => ?_⟩
  · have hlast := hall (R - 1) (by omega)
    rw [uniformPMF_last_eq_div_add_mod m (by omega)] at hlast
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · by_cases hlt : s < R - 1
    · exact uniformPMF_of_lt hlt
    · obtain rfl : s = R - 1 := by omega
      rw [uniformPMF_last_eq_div_add_mod m (by omega), Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero]

/-- When $1 < R \le m$ and $R \nmid m$, normalized coder probabilities satisfy
$l_0 / m < 1 / R < l_{R-1} / m$, witnessing strict deviation from the uniform distribution. -/
theorem uniformPMF_div_lt_and_gt_inv_of_not_dvd {m R : ℕ}
    (hR : 1 < R) (hRm : R ≤ m) (hndvd : ¬ R ∣ m) :
    (uniformPMF m R 0 : ℝ) / (m : ℝ) < 1 / (R : ℝ) ∧
      1 / (R : ℝ) < (uniformPMF m R (R - 1) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hmod_ne : m % R ≠ 0 := mt Nat.dvd_of_mod_eq_zero hndvd
  have hdiv_mod := Nat.div_add_mod m R
  constructor
  · rw [uniformPMF_zero_of_one_lt m hR, div_lt_div_iff₀ hm_pos hR_pos, one_mul]
    exact_mod_cast (by rw [Nat.mul_comm]; omega : (m / R) * R < m)
  · rw [uniformPMF_last_eq_div_add_mod m (by omega), div_lt_div_iff₀ hR_pos hm_pos, one_mul]
    have hgt_nat : m < (m / R + m % R) * R := by
      calc m = R * (m / R) + m % R := hdiv_mod.symm
        _ < R * (m / R) + R * (m % R) := by
            have := Nat.mul_lt_mul_of_pos_right hR (by omega : 0 < m % R); omega
        _ = (m / R + m % R) * R := by ring
    exact_mod_cast hgt_nat

/-! ### 3. Dynamic Uniform Arithmetic Coding (AC) -/

/-- Arithmetic Coding uniform interval narrowing $[lo, hi) \mapsto [lo + b_s, lo + b_s + l_s)$. -/
def acUniformEncodeInterval (lo hi R s : ℕ) : ℕ × ℕ :=
  let m := hi - lo; let lo' := lo + uniformCDF m R s; (lo', lo' + uniformPMF m R s)

/-- Arithmetic Coding uniform symbol decoding $s = \mathrm{CDF}^{-1}(c' - lo)$. -/
def acUniformDecodeSymbol (lo hi R c' : ℕ) : ℕ := uniformInvCDF (hi - lo) R (c' - lo)

/-- Arithmetic Coding single-step uniform decoder returning $(s, (lo', hi'))$. -/
def acUniformDecodeStep (lo hi R c' : ℕ) : ℕ × (ℕ × ℕ) :=
  let s := acUniformDecodeSymbol lo hi R c'; (s, acUniformEncodeInterval lo hi R s)

theorem acUniformEncodeInterval_def (lo hi R s : ℕ) :
    acUniformEncodeInterval lo hi R s = (lo + uniformCDF (hi - lo) R s,
      lo + uniformCDF (hi - lo) R s + uniformPMF (hi - lo) R s) := by rfl
theorem acUniformDecodeSymbol_def (lo hi R c' : ℕ) :
    acUniformDecodeSymbol lo hi R c' = uniformInvCDF (hi - lo) R (c' - lo) := by rfl
theorem acUniformDecodeStep_def (lo hi R c' : ℕ) :
    acUniformDecodeStep lo hi R c' = (acUniformDecodeSymbol lo hi R c',
      acUniformEncodeInterval lo hi R (acUniformDecodeSymbol lo hi R c')) := by rfl

/-- The width $hi' - lo'$ of the narrowed AC interval equals $l_s = \mathrm{PMF}(s)$. -/
@[simp] theorem acUniformEncodeInterval_width (lo hi R s : ℕ) :
    (acUniformEncodeInterval lo hi R s).2 - (acUniformEncodeInterval lo hi R s).1 =
      uniformPMF (hi - lo) R s := by rw [acUniformEncodeInterval_def]; omega

/-- Strict positivity of the narrowed AC interval width when $1 \le R \le hi - lo$. -/
theorem acUniformEncodeInterval_width_pos {lo hi R : ℕ}
    (hR : 1 ≤ R) (hRm : R ≤ hi - lo) (s : ℕ) :
    0 < (acUniformEncodeInterval lo hi R s).2 - (acUniformEncodeInterval lo hi R s).1 := by
  rw [acUniformEncodeInterval_width]; exact uniformPMF_pos hR hRm s

/-- Strict positivity and interval nesting $lo \le lo' < hi' \le hi$ when $1 \le R \le hi - lo$. -/
theorem acUniformEncodeInterval_nested {lo hi R s : ℕ}
    (hR : 1 ≤ R) (hRm : R ≤ hi - lo) (hs : s < R) :
    lo ≤ (acUniformEncodeInterval lo hi R s).1 ∧
      (acUniformEncodeInterval lo hi R s).1 < (acUniformEncodeInterval lo hi R s).2 ∧
      (acUniformEncodeInterval lo hi R s).2 ≤ hi := by
  rw [acUniformEncodeInterval_def]
  have := uniformPMF_pos hR hRm s
  have : uniformCDF (hi - lo) R s + uniformPMF (hi - lo) R s ≤ hi - lo :=
    uniformCDF_add_uniformPMF_le hs
  exact ⟨by omega, by omega, by omega⟩

/-- Distinct symbols $s_1 < s_2 < R$ map to disjoint ordered sub-intervals inside $[lo, hi)$. -/
theorem acUniformEncodeInterval_disjoint_of_lt (lo hi : ℕ) {R s₁ s₂ : ℕ}
    (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < R) :
    (acUniformEncodeInterval lo hi R s₁).2 ≤ (acUniformEncodeInterval lo hi R s₂).1 := by
  rw [acUniformEncodeInterval_def, acUniformEncodeInterval_def, Nat.add_assoc,
    uniformCDF_add_uniformPMF_of_lt (by omega : s₁ < R - 1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hs₁₂) lo

/-- Single-step uniform AC recovery for any code point $c' \in [lo', hi')$. -/
theorem acUniformDecodeStep_of_mem_encodeInterval {lo hi R s c' : ℕ}
    (hR : 1 ≤ R) (hRm : R ≤ hi - lo) (hs : s < R)
    (hlo : (acUniformEncodeInterval lo hi R s).1 ≤ c')
    (hhi : c' < (acUniformEncodeInterval lo hi R s).2) :
    acUniformDecodeStep lo hi R c' = (s, acUniformEncodeInterval lo hi R s) := by
  rw [acUniformDecodeStep_def, acUniformDecodeSymbol_def]
  rw [acUniformEncodeInterval_def] at hlo hhi
  rw [uniformInvCDF_of_mem_Ico hR hRm hs (by omega) (by omega)]

/-- Multi-step FIFO interval narrowing for dynamic uniform Arithmetic Coding. -/
def acUniformEncodeAll (lo hi : ℕ) (steps : List (ℕ × ℕ)) : ℕ × ℕ :=
  steps.foldl (fun iv rs => acUniformEncodeInterval iv.1 iv.2 rs.1 rs.2) (lo, hi)

theorem acUniformEncodeAll_def (lo hi : ℕ) (steps : List (ℕ × ℕ)) :
    acUniformEncodeAll lo hi steps =
      steps.foldl (fun iv rs => acUniformEncodeInterval iv.1 iv.2 rs.1 rs.2) (lo, hi) := by rfl

/-- Multi-step FIFO decoding for dynamic uniform Arithmetic Coding given the radix sequence. -/
def acUniformDecodeAll (lo hi : ℕ) (radices : List ℕ) (c' : ℕ) : List ℕ × (ℕ × ℕ) :=
  match radices with
  | [] => ([], (lo, hi))
  | R :: rs =>
    let step := acUniformDecodeStep lo hi R c'
    let rest := acUniformDecodeAll step.2.1 step.2.2 rs c'
    (step.1 :: rest.1, rest.2)

/-- Validity predicate asserting $1 \le R_i \le hi_i - lo_i$ and $s_i < R_i$ at each AC step. -/
def acUniformStepsValid (lo hi : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (R, s) :: rest =>
    1 ≤ R ∧ R ≤ hi - lo ∧ s < R ∧ acUniformStepsValid
      (acUniformEncodeInterval lo hi R s).1 (acUniformEncodeInterval lo hi R s).2 rest

private theorem acUniformEncodeAll_bounds {lo hi : ℕ} {steps : List (ℕ × ℕ)}
    (hvalid : acUniformStepsValid lo hi steps) :
    lo ≤ (acUniformEncodeAll lo hi steps).1 ∧ (acUniformEncodeAll lo hi steps).2 ≤ hi := by
  induction steps generalizing lo hi with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨R, s⟩; rcases hvalid with ⟨hR, hRm, hs, hrest⟩
    have hnest := acUniformEncodeInterval_nested hR hRm hs
    exact ⟨le_trans hnest.1 (ih hrest).1, le_trans (ih hrest).2 hnest.2.2⟩

/-- Multi-step uniform AC recovery: any $c'$ in the final interval decodes all symbols in FIFO
order together with the final narrowed interval. -/
theorem acUniformDecodeAll_of_mem_encodeAll {lo hi c' : ℕ} {steps : List (ℕ × ℕ)}
    (hvalid : acUniformStepsValid lo hi steps)
    (hlo : (acUniformEncodeAll lo hi steps).1 ≤ c')
    (hhi : c' < (acUniformEncodeAll lo hi steps).2) :
    acUniformDecodeAll lo hi (steps.map Prod.fst) c' =
      (steps.map Prod.snd, acUniformEncodeAll lo hi steps) := by
  induction steps generalizing lo hi with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨R, s⟩; rcases hvalid with ⟨hR, hRm, hs, hrest⟩
    have hbds := acUniformEncodeAll_bounds hrest
    change (acUniformEncodeAll (acUniformEncodeInterval lo hi R s).1
      (acUniformEncodeInterval lo hi R s).2 tl).1 ≤ c' at hlo
    change c' < (acUniformEncodeAll (acUniformEncodeInterval lo hi R s).1
      (acUniformEncodeInterval lo hi R s).2 tl).2 at hhi
    have hstep := acUniformDecodeStep_of_mem_encodeInterval hR hRm hs
      (le_trans hbds.1 hlo) (lt_of_lt_of_le hhi hbds.2)
    simp only [List.map_cons, acUniformDecodeAll, hstep, ih hrest hlo hhi]; rfl

/-! ### 4. Dynamic Uniform rANS and Multi-Step LIFO Comparison with UBCS -/

/-- Single-step uniform rANS encoding $c' = \lfloor c / l_s \rfloor m + (c \bmod l_s) + b_s$. -/
def ransUniformEncodeStep (m R s c : ℕ) : ℕ :=
  let ls := uniformPMF m R s; (c / ls) * m + (c % ls) + uniformCDF m R s

/-- Single-step uniform rANS decoding returning $(s, l_s \lfloor c' / m \rfloor + b - b_s)$. -/
def ransUniformDecodeStep (m R c' : ℕ) : ℕ × ℕ :=
  let b := c' % m; let s := uniformInvCDF m R b
  (s, uniformPMF m R s * (c' / m) + b - uniformCDF m R s)

theorem ransUniformEncodeStep_def (m R s c : ℕ) : ransUniformEncodeStep m R s c =
    (c / uniformPMF m R s) * m + (c % uniformPMF m R s) + uniformCDF m R s := by rfl
theorem ransUniformDecodeStep_def (m R c' : ℕ) : ransUniformDecodeStep m R c' =
    let b := c' % m; let s := uniformInvCDF m R b
    (s, uniformPMF m R s * (c' / m) + b - uniformCDF m R s) := by rfl

/-- Exact single-step round-trip recovery for uniform rANS whenever $1 \le R \le m$ and $s < R$. -/
@[simp] theorem ransUniformDecodeStep_ransUniformEncodeStep {m R s : ℕ}
    (hR : 1 ≤ R) (hRm : R ≤ m) (hs : s < R) (c : ℕ) :
    ransUniformDecodeStep m R (ransUniformEncodeStep m R s c) = (s, c) := by
  unfold ransUniformDecodeStep ransUniformEncodeStep; dsimp only
  set ls := uniformPMF m R s; set bs := uniformCDF m R s
  have hrem_lt : c % ls < ls := Nat.mod_lt c (uniformPMF_pos hR hRm s)
  have hbs_add_le : bs + ls ≤ m := uniformCDF_add_uniformPMF_le hs
  have hb_lt_m : c % ls + bs < m := by omega
  have hrew : (c / ls) * m + c % ls + bs = (c % ls + bs) + m * (c / ls) := by ring
  have hmod : ((c / ls) * m + c % ls + bs) % m = c % ls + bs := by
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt_m]
  have hdiv : ((c / ls) * m + c % ls + bs) / m = c / ls := by
    rw [hrew, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb_lt_m, Nat.zero_add]
  rw [hmod, hdiv, uniformInvCDF_of_mem_Ico hR hRm hs (by omega) (by omega)]
  refine Prod.ext rfl ?_
  rw [show ls * (c / ls) + (c % ls + bs) - bs = ls * (c / ls) + c % ls by omega]
  exact Nat.div_add_mod c ls

/-- Converse single-step rANS bijection identity for $c' \in \mathbb{N}$ when $1 \le R \le m$. -/
@[simp] theorem ransUniformEncodeStep_ransUniformDecodeStep {m R : ℕ}
    (hR : 1 ≤ R) (hRm : R ≤ m) (c' : ℕ) :
    ransUniformEncodeStep m R (ransUniformDecodeStep m R c').1
      (ransUniformDecodeStep m R c').2 = c' := by
  unfold ransUniformDecodeStep ransUniformEncodeStep; dsimp only
  set b := c' % m; set s := uniformInvCDF m R b
  obtain ⟨hbs_le, hb_upper⟩ := mem_Ico_of_uniformInvCDF hR hRm (Nat.mod_lt c' (by omega))
  set ls := uniformPMF m R s; set bs := uniformCDF m R s
  have hls_pos : 0 < ls := uniformPMF_pos hR hRm s
  have hrem : b - bs < ls := by omega
  have hc_eq : ls * (c' / m) + b - bs = (b - bs) + ls * (c' / m) := by omega
  have hdiv : (ls * (c' / m) + b - bs) / ls = c' / m := by
    rw [hc_eq, Nat.add_mul_div_left _ _ hls_pos, Nat.div_eq_of_lt hrem, Nat.zero_add]
  have hmod : (ls * (c' / m) + b - bs) % ls = b - bs := by
    rw [hc_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
  rw [hdiv, hmod, show (c' / m) * m + (b - bs) + bs = m * (c' / m) + b by
    rw [Nat.mul_comm (c' / m) m]; omega]
  exact Nat.div_add_mod c' m

/-- Multi-step uniform rANS encoding at table size $m = 2^K$ over dynamic `(R, s)` pairs. -/
def ransUniformEncodeAll (K c₀ : ℕ) (steps : List (ℕ × ℕ)) : ℕ :=
  steps.foldl (fun c rs => ransUniformEncodeStep (2 ^ K) rs.1 rs.2 c) c₀

/-- Multi-step LIFO uniform rANS decoding at $m = 2^K$ returning `(symbols, c₀)`. -/
def ransUniformDecodeAll (K : ℕ) (radices : List ℕ) (c' : ℕ) : List ℕ × ℕ :=
  radices.foldr (fun R acc =>
    let d := ransUniformDecodeStep (2 ^ K) R acc.2; (d.1 :: acc.1, d.2)) ([], c')

theorem ransUniformEncodeAll_def (K c₀ : ℕ) (steps : List (ℕ × ℕ)) : ransUniformEncodeAll K c₀
    steps = steps.foldl (fun c rs => ransUniformEncodeStep (2 ^ K) rs.1 rs.2 c) c₀ := by rfl
theorem ransUniformDecodeAll_def (K : ℕ) (radices : List ℕ) (c' : ℕ) :
    ransUniformDecodeAll K radices c' = radices.foldr (fun R acc =>
      let d := ransUniformDecodeStep (2 ^ K) R acc.2; (d.1 :: acc.1, d.2)) ([], c') := by rfl

/-- Exact multi-step LIFO round-trip for dynamic uniform rANS at $m = 2^K$ whenever
$1 \le R_i \le 2^K$ and $s_i < R_i$ for every step. -/
theorem ransUniformDecodeAll_ransUniformEncodeAll (K c₀ : ℕ) (steps : List (ℕ × ℕ))
    (hvalid : ∀ p ∈ steps, 1 ≤ p.1 ∧ p.1 ≤ 2 ^ K ∧ p.2 < p.1) :
    ransUniformDecodeAll K (steps.map Prod.fst) (ransUniformEncodeAll K c₀ steps) =
      (steps.map Prod.snd, c₀) := by
  induction steps generalizing c₀ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨R, s⟩; obtain ⟨hR, hRm, hs⟩ := hvalid (R, s) List.mem_cons_self
    have hrec := ih (ransUniformEncodeStep (2 ^ K) R s c₀)
      (fun p hp => hvalid p (List.mem_cons_of_mem _ hp))
    simp only [ransUniformEncodeAll, List.foldl_cons, List.map_cons, ransUniformDecodeAll,
      List.foldr_cons] at hrec ⊢
    rw [hrec, ransUniformDecodeStep_ransUniformEncodeStep hR hRm hs c₀]

/-- Multi-step unnormalized UBCS encoding $c \mapsto c \cdot R_i + s_i$ over `(R, s)` pairs. -/
def ubcsRawEncodeAll (c₀ : ℕ) (steps : List (ℕ × ℕ)) : ℕ :=
  steps.foldl (fun c rs => ubcsRawEncode c rs.1 rs.2) c₀

/-- Multi-step LIFO unnormalized UBCS decoding returning recovered symbols and initial state. -/
def ubcsRawDecodeAll (radices : List ℕ) (c' : ℕ) : List ℕ × ℕ :=
  radices.foldr (fun R acc => (ubcsRawDecodeSymbol acc.2 R :: acc.1, ubcsRawDecodeState acc.2 R))
    ([], c')

theorem ubcsRawEncodeAll_def (c₀ : ℕ) (steps : List (ℕ × ℕ)) :
    ubcsRawEncodeAll c₀ steps = steps.foldl (fun c rs => ubcsRawEncode c rs.1 rs.2) c₀ := by rfl
theorem ubcsRawDecodeAll_def (radices : List ℕ) (c' : ℕ) : ubcsRawDecodeAll radices c' =
    radices.foldr (fun R acc => (ubcsRawDecodeSymbol acc.2 R :: acc.1, ubcsRawDecodeState acc.2 R))
      ([], c') := by rfl

/-- Exact multi-step LIFO round-trip for unnormalized UBCS whenever $s_i < R_i$ for all steps. -/
theorem ubcsRawDecodeAll_ubcsRawEncodeAll (c₀ : ℕ) (steps : List (ℕ × ℕ))
    (hvalid : ∀ p ∈ steps, p.2 < p.1) :
    ubcsRawDecodeAll (steps.map Prod.fst) (ubcsRawEncodeAll c₀ steps) =
      (steps.map Prod.snd, c₀) := by
  induction steps generalizing c₀ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨R, s⟩; have hs : s < R := hvalid (R, s) List.mem_cons_self
    have hrec := ih (ubcsRawEncode c₀ R s) (fun p hp => hvalid p (List.mem_cons_of_mem _ hp))
    simp only [ubcsRawEncodeAll, List.foldl_cons, List.map_cons, ubcsRawDecodeAll,
      List.foldr_cons] at hrec ⊢
    rw [hrec, ubcsRawDecodeSymbol_ubcsRawEncode c₀ hs, ubcsRawDecodeState_ubcsRawEncode c₀ hs]

/-! ### 5. Non-Vacuity Benchmark at $m = 2^{32}$ with Non-Dividing Radices ($R \nmid 2^{32}$) -/

/-- Concrete benchmark at $K = 32$ ($m = 2^{32}$) with non-dividing dynamic radices
$300, 500, 700 \nmid 2^{32}$ and boundary symbol $699 = R_3 - 1$, jointly witnessing strict PMF
non-uniformity and exact AC, rANS, and UBCS (raw and normalized push/pop) recovery. -/
theorem uniform_coders_benchmark_2pow32 :
    let m := 2 ^ 32
    let ac1 := acUniformEncodeInterval 0 m 300 173
    let steps : List (ℕ × ℕ) := [(300, 173), (500, 421), (700, 699)]
    let acIv := acUniformEncodeAll 0 m steps
    let ubcsSt : UBCSState := ⟨2 ^ 28, []⟩
    ¬ (300 ∣ m) ∧ uniformPMF m 300 0 < uniformPMF m 300 299 ∧
      acUniformDecodeStep 0 m 300 ac1.1 = (173, ac1) ∧
      ransUniformDecodeStep m 300 (ransUniformEncodeStep m 300 173 16) = (173, 16) ∧
      acIv.1 < acIv.2 ∧
      acUniformDecodeAll 0 m [300, 500, 700] acIv.1 = ([173, 421, 699], acIv) ∧
      ransUniformDecodeAll 32 [300, 500, 700] (ransUniformEncodeAll 32 16 steps) =
        ([173, 421, 699], 16) ∧
      ubcsRawDecodeAll [300, 500, 700] (ubcsRawEncodeAll 16 steps) = ([173, 421, 699], 16) ∧
      ubcsStepPushes 4 32 300 173 ubcsSt ∧
      ubcsDecodeStep 4 32 300 (ubcsEncodeStep 4 32 300 173 ubcsSt) = (173, ubcsSt) := by
  dsimp only
  have hndvd : ¬ (300 ∣ 2 ^ 32) := by decide
  have hac1_nest := acUniformEncodeInterval_nested (lo := 0) (hi := 2 ^ 32) (R := 300) (s := 173)
    (by decide) (by decide) (by decide)
  have hac1_rec := acUniformDecodeStep_of_mem_encodeInterval (lo := 0) (hi := 2 ^ 32)
    (by decide) (by decide) (by decide : 173 < 300) le_rfl hac1_nest.2.1
  have hrans1_rec := ransUniformDecodeStep_ransUniformEncodeStep (m := 2 ^ 32) (R := 300)
    (by decide) (by decide) (by decide : 173 < 300) 16
  have hac_lt : (acUniformEncodeAll 0 (2 ^ 32) [(300, 173), (500, 421), (700, 699)]).1 <
      (acUniformEncodeAll 0 (2 ^ 32) [(300, 173), (500, 421), (700, 699)]).2 := by decide
  have hac_valid : acUniformStepsValid 0 (2 ^ 32) [(300, 173), (500, 421), (700, 699)] := by
    simp only [acUniformStepsValid, acUniformEncodeInterval_def, uniformCDF_def, uniformPMF_def]
    decide
  have hpush : ubcsStepPushes 4 32 300 173 ⟨2 ^ 28, []⟩ := by rw [ubcsStepPushes_iff]; decide
  have hubcs_norm :
      ubcsDecodeStep 4 32 300 (ubcsEncodeStep 4 32 300 173 ⟨2 ^ 28, []⟩) = (173, ⟨2 ^ 28, []⟩) := by
    simp only [ubcsEncodeStep_def, ubcsDecodeStep_def, bsPushBack_def, bsPopBack_def]
    exact Prod.ext (by decide) (UBCSState.ext (by decide) (by decide))
  exact ⟨hndvd, uniformPMF_zero_lt_last_of_not_dvd (by decide) hndvd, hac1_rec, hrans1_rec, hac_lt,
    acUniformDecodeAll_of_mem_encodeAll hac_valid le_rfl hac_lt,
    ransUniformDecodeAll_ransUniformEncodeAll 32 16 _ (by decide),
    ubcsRawDecodeAll_ubcsRawEncodeAll 16 _ (by decide), hpush, hubcs_norm⟩

end Papers.arxiv_2111_00965
