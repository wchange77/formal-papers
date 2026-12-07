module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Zhichao Liu, Yuan Li, Huazi
   Zhang, Jun Wang, Guiying Yan, Zhiming Ma, "New Partial Orders of Polar Codes for BMSC",
   arXiv:2404.06736 (v1), https://arxiv.org/abs/2404.06736. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06736.POrderAndRules
public import Papers.arxiv_2404_06736.BecCheck

/-!
# Concrete Partial Order Examples and $\beta$-Expansion Bounds

Formalizes Section 3.2 Examples 1–6 of
`paper-PO-ieee-letters.tex` (`arXiv:2404.06736v1`) under
standard Lean axioms.

## Main declarations

* `example_1a`, `example_1b`, `example_1c`, `example_1c_pow`: concrete and parametric $\preceq_Z$
  orderings from Theorem 3.3 (`thm_PO_Z_from_cancel_1`) and Proposition 3.5 (`prop_r_lt_z1a`).
* `example_2a`, `example_2b`, `example_2c`, `example_2c_pow`: concrete and parametric $\preceq_Z$
  orderings from Proposition 3.4 (`prop_d_1`).
* `example_3a`, `example_3b`, `example_3c`, `example_3c_pow`: concrete and parametric $\preceq_P$
  orderings from Theorem 3.4 (`thm_P1`).
* `example_4a`, `example_4b`, `example_4c`, `example_4c_pow`: concrete and parametric $\preceq_P$
  orderings from Theorem 3.5 (`thm_theorem_of_Pe`).
* `example_5a`, `example_5b`, `example_5c`, `example_5d`: path-extension and middle-insertion
  examples from Theorem 3.6 (`thm_rule_r1`, `thm_rule_r2`, `thm_rule_rule2`, `thm_rule_rule3`).
* `example_6a`, `polarZLE_1100_1011`, `example_6b`, `example_6c_refuted`, `example_6c_repaired`,
  `example_6d_positive_zle`, `example_6d_refuted`: $\beta$-expansion threshold equivalences and
  counterexamples for Examples 6(a)–6(d).

## Source correspondence

* `paper-PO-ieee-letters.tex` (`arXiv:2404.06736v1`, Section 3.2):
  * Example 1(a)–(c) — `example_1a`, `example_1b`, `example_1c`, `example_1c_pow`
  * Example 2(a)–(c) — `example_2a`, `example_2b`, `example_2c`, `example_2c_pow`
  * Example 3(a)–(c) — `example_3a`, `example_3b`, `example_3c`, `example_3c_pow`
  * Example 4(a)–(c) — `example_4a`, `example_4b`, `example_4c`, `example_4c_pow`
  * Example 5(a)–(d) — `example_5a`, `example_5b`, `example_5c`, `example_5d`
  * Example 6(a)–(d) — `example_6a`, `polarZLE_1100_1011`, `example_6b`, `example_6c_refuted`,
    `example_6c_repaired`, `example_6d_positive_zle`, `example_6d_refuted`
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2404_06736

/-! ### Private helpers -/

private lemma polarDegradedLE_intro.{u} {α γ : List Bool}
    (h : ∀ {Y : Type u} (W : DiscreteChannel (ZMod 2) Y),
      IsBMSC W → ChannelDegraded (polarChannel W α) (polarChannel W γ)) :
    PolarDegradedLE.{u} α γ :=
  (polarDegradedLE_def α γ).mpr h

private lemma pow_two_ge_two {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk

private lemma one_sub_half_pow_two_pow_le {p : ℕ} (hp : 2 ≤ p) :
    (1 - (1 / 2 : ℝ) ^ p) ^ (2 ^ p) ≤ 1 / 2 := by
  let N : ℝ := (2 : ℝ) ^ p
  have hN4 : (4 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hp : 4 ≤ 2 ^ p)
  have hNm1 : 0 < N - 1 := by linarith
  have ha : -2 ≤ 1 / (N - 1) := by linarith [div_nonneg zero_le_one hNm1.le]
  have hbern := one_add_mul_le_pow ha (2 ^ p)
  have hgt : (2 : ℝ) < (1 + 1 / (N - 1)) ^ (2 ^ p) := by
    have hcast : ((2 ^ p : ℕ) : ℝ) = N := by push_cast [N]; rfl
    rw [hcast] at hbern
    have hlt2 : (2 : ℝ) < 1 + N * (1 / (N - 1)) := by
      have hid : 1 + N * (1 / (N - 1)) - 2 = 1 / (N - 1) := by
        field_simp [hNm1.ne']
        ring
      linarith [div_pos one_pos hNm1]
    exact hlt2.trans_le hbern
  have hinv_eq : (1 - (1 / 2 : ℝ) ^ p) ^ (2 ^ p) = ((1 + 1 / (N - 1)) ^ (2 ^ p))⁻¹ := by
    rw [← inv_pow]
    congr 1
    have hN0 : (2 : ℝ) ^ p ≠ 0 := by positivity
    have hN1 : (2 : ℝ) ^ p - 1 ≠ 0 := by dsimp [N] at hNm1; linarith
    dsimp [N]
    rw [one_div, inv_pow]
    field_simp [hN0, hN1]
    ring
  rw [hinv_eq, one_div (2 : ℝ)]
  exact (inv_strictAnti₀ (by norm_num) hgt).le

private lemma polarBecLE_1100_0111 :
    PolarBecLE [true, true, false, false] [false, true, true, true] :=
  polarBecLE_of_bernBecLeCheck (by decide)

private lemma polarBecLE_11010_01111 :
    PolarBecLE [true, true, false, true, false] [false, true, true, true, true] :=
  polarBecLE_of_bernBecLeCheck (by decide)

/-! ### 1. Examples from `thm_PO_Z_from_cancel_1` and `prop_r_lt_z1a` -/

/-- Concrete $\preceq_Z$ ordering $11001 \preceq_Z 10111$ derived from
$1100 \preceq_{\mathrm{BEC}} 0111$. -/
theorem example_1a.{u} :
    PolarZLE.{u} [true, true, false, false, true] [true, false, true, true, true] :=
  thm_PO_Z_from_cancel_1 polarBecLE_1100_0111

/-- Concrete $\preceq_Z$ ordering $110001 \preceq_Z 101101$ from
$11000 \preceq_{\mathrm{BEC}} 01101$. -/
theorem example_1b.{u} :
    PolarZLE.{u} [true, true, false, false, false, true]
      [true, false, true, true, false, true] :=
  thm_PO_Z_from_cancel_1 (γ := [true, true, false, false, false])
    (α := [false, true, true, false, true]) (polarBecLE_of_bernBecLeCheck (by decide))

/-- Parametric block-power $\preceq_Z$ ordering: if $(1 - 2^{-2^m})^{2^n} \le 1/2$ and
$1 \le n$, then $1^m 0^n \preceq_Z 1 0^m 1^{n-1}$. -/
theorem example_1c.{u} {m n : ℕ} (hn : 1 ≤ n)
    (h : (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 / 2) :
    PolarZLE.{u} (List.replicate m true ++ List.replicate n false)
      (true :: List.replicate m false ++ List.replicate (n - 1) true) := by
  have hbec : PolarBecLE (List.replicate m true ++ List.replicate n false)
      ((List.replicate m false ++ List.replicate (n - 1) true) ++ [true]) := by
    have h0 := (prop_bec_res_block_power m n).mpr h
    rwa [List.append_assoc, ← List.replicate_succ', Nat.sub_add_cancel hn]
  exact prop_r_lt_z1a hbec

/-- Exponential-block specialization of `example_1c`: for every $k \ge 1$,
$1^k 0^{2^k} \preceq_Z 1 0^k 1^{2^k - 1}$. -/
theorem example_1c_pow.{u} {k : ℕ} (hk : 1 ≤ k) :
    PolarZLE.{u} (List.replicate k true ++ List.replicate (2 ^ k) false)
      (true :: List.replicate k false ++ List.replicate (2 ^ k - 1) true) := by
  have h2k : 2 ≤ 2 ^ k := pow_two_ge_two hk
  exact example_1c (by omega) (one_sub_half_pow_two_pow_le h2k)

/-! ### 2. Examples from `prop_d_1` -/

/-- Concrete $\preceq_Z$ ordering $100 \preceq_Z 011$ from $1100 \preceq_{\mathrm{BEC}} 0111$. -/
theorem example_2a.{u} :
    PolarZLE.{u} [true, false, false] [false, true, true] :=
  prop_d_1 polarBecLE_1100_0111

/-- Concrete $\preceq_Z$ ordering $1010 \preceq_Z 0111$ derived from
$11010 \preceq_{\mathrm{BEC}} 01111$. -/
theorem example_2b.{u} :
    PolarZLE.{u} [true, false, true, false] [false, true, true, true] :=
  prop_d_1 polarBecLE_11010_01111

/-- Parametric block-power $\preceq_Z$ ordering: if $(1 - 2^{-2^m})^{2^n} \le 1/2$ with
$1 \le m, n$, then $1^{m-1} 0^n \preceq_Z 0^m 1^{n-1}$. -/
theorem example_2c.{u} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 / 2) :
    PolarZLE.{u} (List.replicate (m - 1) true ++ List.replicate n false)
      (List.replicate m false ++ List.replicate (n - 1) true) := by
  have hbec : PolarBecLE (true :: (List.replicate (m - 1) true ++ List.replicate n false))
      ((List.replicate m false ++ List.replicate (n - 1) true) ++ [true]) := by
    have h0 := (prop_bec_res_block_power m n).mpr h
    rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hm,
      List.append_assoc, ← List.replicate_succ', Nat.sub_add_cancel hn]
    exact h0
  exact prop_d_1 hbec

/-- Exponential-block specialization of `example_2c`: for every $k \ge 1$,
$1^{k-1} 0^{2^k} \preceq_Z 0^k 1^{2^k - 1}$. -/
theorem example_2c_pow.{u} {k : ℕ} (hk : 1 ≤ k) :
    PolarZLE.{u} (List.replicate (k - 1) true ++ List.replicate (2 ^ k) false)
      (List.replicate k false ++ List.replicate (2 ^ k - 1) true) := by
  have h2k : 2 ≤ 2 ^ k := pow_two_ge_two hk
  exact example_2c hk (by omega) (one_sub_half_pow_two_pow_le h2k)

/-! ### 3. Examples from `thm_P1` -/

/-- Concrete $\preceq_P$ ordering $11000 \preceq_P 10111$ derived from
$1100 \preceq_{\mathrm{BEC}} 0111$. -/
theorem example_3a.{u} :
    PolarPLE.{u} [true, true, false, false, false] [true, false, true, true, true] :=
  thm_P1 polarBecLE_1100_0111

/-- Concrete $\preceq_P$ ordering $110100 \preceq_P 101111$ from
$11010 \preceq_{\mathrm{BEC}} 01111$. -/
theorem example_3b.{u} :
    PolarPLE.{u} [true, true, false, true, false, false]
      [true, false, true, true, true, true] :=
  thm_P1 polarBecLE_11010_01111

/-- Parametric block-power $\preceq_P$ ordering: if $(1 - 2^{-2^m})^{2^n} \le 1/2$, then
$1^m 0^{n+1} \preceq_P 1 0^m 1^n$. -/
theorem example_3c.{u} {m n : ℕ}
    (h : (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 / 2) :
    PolarPLE.{u} (List.replicate m true ++ List.replicate (n + 1) false)
      (true :: List.replicate m false ++ List.replicate n true) := by
  have hp := thm_P1.{u} ((prop_bec_res_block_power m n).mpr h)
  rwa [List.append_assoc, ← List.replicate_succ'] at hp

/-- Exponential-block specialization of `example_3c`: for every $k \ge 1$,
$1^k 0^{2^k + 1} \preceq_P 1 0^k 1^{2^k}$. -/
theorem example_3c_pow.{u} {k : ℕ} (hk : 1 ≤ k) :
    PolarPLE.{u} (List.replicate k true ++ List.replicate (2 ^ k + 1) false)
      (true :: List.replicate k false ++ List.replicate (2 ^ k) true) :=
  example_3c (one_sub_half_pow_two_pow_le (pow_two_ge_two hk))

/-! ### 4. Examples from `thm_theorem_of_Pe` -/

/-- Concrete $\preceq_P$ ordering $1000 \preceq_P 0111$ derived from
$1000 \preceq_{\mathrm{BEC}} 0011$. -/
theorem example_4a.{u} :
    PolarPLE.{u} [true, false, false, false] [false, true, true, true] :=
  thm_theorem_of_Pe (q := 1) (τ := [true, true]) (polarBecLE_of_bernBecLeCheck (by decide))

/-- Concrete $\preceq_P$ ordering $10010 \preceq_P 01111$ derived from
$10010 \preceq_{\mathrm{BEC}} 00111$. -/
theorem example_4b.{u} :
    PolarPLE.{u} [true, false, false, true, false] [false, true, true, true, true] :=
  thm_theorem_of_Pe (q := 1) (τ := [true, true, true])
    (polarBecLE_of_bernBecLeCheck (by decide))

/-- Parametric block-power $\preceq_P$ ordering: if $(1 - 2^{-2^m})^{2^n} \le 1/2$ and
$1 \le m$, then $1^m 0^n \preceq_P 0^{m-1} 1^{n+1}$. -/
theorem example_4c.{u} {m n : ℕ} (hm : 1 ≤ m)
    (h : (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 / 2) :
    PolarPLE.{u} (List.replicate m true ++ List.replicate n false)
      (List.replicate (m - 1) false ++ List.replicate (n + 1) true) := by
  have hbec : PolarBecLE (List.replicate m true ++ List.replicate n false)
      (List.replicate (m - 1) false ++ false :: List.replicate n true) := by
    have h0 := (prop_bec_res_block_power m n).mpr h
    rwa [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
      Nat.sub_add_cancel hm]
  have hp := thm_theorem_of_Pe.{u} hbec
  rwa [List.replicate_succ]

/-- Exponential-block specialization of `example_4c`: for every $k \ge 1$,
$1^k 0^{2^k} \preceq_P 0^{k-1} 1^{2^k + 1}$. -/
theorem example_4c_pow.{u} {k : ℕ} (hk : 1 ≤ k) :
    PolarPLE.{u} (List.replicate k true ++ List.replicate (2 ^ k) false)
      (List.replicate (k - 1) false ++ List.replicate (2 ^ k + 1) true) :=
  example_4c hk (one_sub_half_pow_two_pow_le (pow_two_ge_two hk))

/-! ### 5. Examples from `thm_rule` -/

/-- Path-extension example $101010011 \preceq_Z 101001111$ from $100 \preceq_Z 011$. -/
theorem example_5a.{u} :
    PolarZLE.{u} [true, false, true, false, true, false, false, true, true]
      [true, false, true, false, false, true, true, true, true] :=
  thm_rule_r1 (p := 2) (polarDegradedLE_refl [true, false, true, false]) example_2a.{u}

/-- Path-extension example $01100001 \preceq_P 10011110$ from $100001 \preceq_P 011110$ and
$01 \preceq 10$. -/
theorem example_5b.{u} :
    PolarPLE.{u} [false, true, true, false, false, false, false, true]
      [true, false, false, true, true, true, true, false] := by
  have hbase : PolarPLE.{u} [true, false, false, false, false, true]
      [false, true, true, true, true, false] :=
    thm_theorem_of_Pe (q := 1) (τ := [true, true, true, false])
      (polarBecLE_of_bernBecLeCheck (by decide))
  have hdeg : PolarDegradedLE.{u} [false, true] [true, false] :=
    polarDegradedLE_intro fun W _ ↦ (prop_known_po_in_bmsc_1 W).2
  exact thm_rule_r2 (p := 0) hdeg hbase

/-- Middle-insertion example $00111000111 \preceq_Z 10100111110$ from
$011000 \preceq_{\mathrm{BEC}} 001110$. -/
theorem example_5c.{u} :
    PolarZLE.{u} [false, false, true, true, true, false, false, false, true, true, true]
      [true, false, true, false, false, true, true, true, true, true, false] := by
  have hbase : PolarZLE.{u} [false, true, true, false, false, false, true]
      [true, false, false, true, true, true, false] :=
    thm_PO_Z_from_cancel_1 (γ := [false, true, true, false, false, false])
      (α := [false, false, true, true, true, false]) (polarBecLE_of_bernBecLeCheck (by decide))
  exact thm_rule_rule2 (p := 1) (q := 1) (r := 0) (s := 1) (t := 2)
    (τ := [false, true]) (α := [true, true, false, false, false, true])
    (γ := [false, false, true, true, true]) hbase

/-- Middle-insertion example $00101110000001 \preceq_P 10101001111000$ from
$01100001 \preceq_P 10011110$. -/
theorem example_5d.{u} :
    PolarPLE.{u}
      [false, false, true, false, true, true, true, false, false, false, false, false, false,
        true]
      [true, false, true, false, true, false, false, true, true, true, true, false, false,
        false] :=
  thm_rule_rule3 (p := 1) (q := 1) (r := 1) (s := 1) (t := 2)
    (τ := [false, true, false, true])
    (α := [true, true, false, false, false, false])
    (γ := [false, false, true, true, true, true]) example_5b.{u}

/-! ### 6. Bounds on $\beta$ in $\beta$-expansion and counterexamples -/

/-- First $\beta$-expansion threshold: $01 \preceq_\beta 10 \iff 1 \le \beta$. -/
theorem example_6a {β : ℝ} :
    PolarBetaLE β [false, true] [true, false] ↔ 1 ≤ β := by
  simp [polarBetaWeight_cons, polarBetaWeight_nil]

/-- Universal Bhattacharyya ordering $1100 \preceq_Z 1011$ derived from $100 \preceq_Z 011$. -/
theorem polarZLE_1100_1011.{u} :
    PolarZLE.{u} [true, true, false, false] [true, false, true, true] :=
  thm_rule_r1 (p := 0) (polarDegradedLE_refl [true]) example_2a.{u}

/-- Golden-ratio $\beta$-expansion threshold for $\beta > 0$:
$1100 \preceq_\beta 1011 \iff \beta \le (1 + \sqrt{5}) / 2$. -/
theorem example_6b {β : ℝ} (hβ : 0 < β) :
    PolarBetaLE β [true, true, false, false] [true, false, true, true] ↔
      β ≤ (1 + Real.sqrt 5) / 2 := by
  have hwt_eq : polarBetaWeight β [true, true, false, false] -
      polarBetaWeight β [true, false, true, true] = β ^ 2 - β - 1 := by
    simp only [polarBetaWeight_cons, polarBetaWeight_nil, List.length_cons,
      List.length_nil, ↓reduceIte, Bool.false_eq_true]
    ring
  have hwt : PolarBetaLE β [true, true, false, false] [true, false, true, true] ↔
      β ^ 2 - β - 1 ≤ 0 := by
    rw [polarBetaLE_iff, ← sub_nonpos, hwt_eq]
  have hsqrt5 : 1 < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : β ^ 2 - β - 1 = (β - (1 + Real.sqrt 5) / 2) * (β + (Real.sqrt 5 - 1) / 2) := by
    nlinarith [hsq]
  have hpos : 0 < β + (Real.sqrt 5 - 1) / 2 := by linarith
  rw [hwt, hfac]
  constructor
  · intro h
    have hle : β - (1 + Real.sqrt 5) / 2 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have : 0 < (β - (1 + Real.sqrt 5) / 2) * (β + (Real.sqrt 5 - 1) / 2) := mul_pos hgt hpos
      linarith
    linarith
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le

private lemma example_6c_cubic_facts :
    let t := (29 / 54 + Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ) +
      (29 / 54 - Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ)
    let r := 1 / 3 + t
    r ^ 3 - r ^ 2 - 1 = 0 ∧ 1 < r ∧ r < 5 / 3 := by
  set d : ℝ := (29 / 54) ^ 2 - 1 / 729
  set s : ℝ := Real.sqrt d
  set a : ℝ := 29 / 54 + s
  set b : ℝ := 29 / 54 - s
  set u : ℝ := a ^ (1 / 3 : ℝ)
  set v : ℝ := b ^ (1 / 3 : ℝ)
  set t : ℝ := u + v
  set r : ℝ := 1 / 3 + t
  have hd_pos : 0 < d := by dsimp [d]; norm_num
  have hd_lt : d < (29 / 54) ^ 2 := by dsimp [d]; norm_num
  have hs_sq : s ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hs_gt : (1 / 2 : ℝ) < s :=
    Real.lt_sqrt_of_sq_lt (by dsimp [d]; norm_num)
  have hs_lt : s < 29 / 54 := by
    have hlt : Real.sqrt d < Real.sqrt ((29 / 54) ^ 2) := Real.sqrt_lt_sqrt hd_pos.le hd_lt
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have ha_gt : 1 < a := by dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hu_pos : 0 < u := Real.rpow_pos_of_pos ha_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hb_pos _
  have hu3 : u ^ 3 = a := by
    dsimp [u]
    rw [← Real.rpow_natCast (a ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul ha_pos.le]
    norm_num
  have hv3 : v ^ 3 = b := by
    dsimp [v]
    rw [← Real.rpow_natCast (b ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hb_pos.le]
    norm_num
  have hu_gt : 1 < u := by
    by_contra hule
    push Not at hule
    have hpow : u ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hu_pos.le hule 3
    linarith
  have hr1 : 1 < r := by dsimp [r, t]; linarith
  have hab : a * b = (1 / 9 : ℝ) ^ 3 := by
    dsimp [a, b]
    have hid : (29 / 54 + s) * (29 / 54 - s) = (29 / 54) ^ 2 - s ^ 2 := by ring
    rw [hid, hs_sq]
    dsimp [d]
    norm_num
  have huv3 : (u * v) ^ 3 = (1 / 9 : ℝ) ^ 3 := by
    rw [mul_pow, hu3, hv3, hab]
  have huv : u * v = 1 / 9 := by
    have hfac : (u * v - 1 / 9) * ((u * v) ^ 2 + u * v / 9 + 1 / 81) = 0 := by
      have hid : (u * v - 1 / 9) * ((u * v) ^ 2 + u * v / 9 + 1 / 81) =
          (u * v) ^ 3 - (1 / 9 : ℝ) ^ 3 := by ring
      rw [hid, huv3, sub_self]
    have hq_pos : 0 < (u * v) ^ 2 + u * v / 9 + 1 / 81 := by
      have hp : 0 < u * v := mul_pos hu_pos hv_pos
      nlinarith
    have hzero : u * v - 1 / 9 = 0 := (mul_eq_zero.mp hfac).resolve_right hq_pos.ne'
    linarith
  have hr_cub : r ^ 3 - r ^ 2 - 1 = 0 := by
    have hid : r ^ 3 - r ^ 2 - 1 =
        u ^ 3 + v ^ 3 + (3 * (u * v) - 1 / 3) * (u + v) - 29 / 27 := by
      dsimp [r, t]
      ring
    rw [hid, hu3, hv3, huv]
    dsimp [a, b]
    ring
  have hr_lt : r < 5 / 3 := by
    have hfac : (5 / 3 : ℝ) ^ 3 - (5 / 3) ^ 2 - 1 - (r ^ 3 - r ^ 2 - 1) =
        (5 / 3 - r) * ((5 / 3) ^ 2 + (r - 1) * (5 / 3) + r * (r - 1)) := by ring
    have hnum : (5 / 3 : ℝ) ^ 3 - (5 / 3) ^ 2 - 1 - (r ^ 3 - r ^ 2 - 1) = 23 / 27 := by
      rw [hr_cub]
      norm_num
    have hq : 0 < (5 / 3 : ℝ) ^ 2 + (r - 1) * (5 / 3) + r * (r - 1) := by nlinarith
    have hpos : 0 < 5 / 3 - r := by nlinarith
    linarith
  exact ⟨hr_cub, hr1, hr_lt⟩

/-- Counterexample refuting the $-\frac{1}{3} + \cdots$ sign typo in the $\beta$-expansion upper
bound for $1010 \preceq_\beta 0111$, witnessed at $\beta = 1$. -/
theorem example_6c_refuted :
    ¬ (∀ β : ℝ, 0 < β →
      PolarBetaLE β [true, false, true, false] [false, true, true, true] →
      β ≤ -1 / 3 + (29 / 54 + Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ) +
        (29 / 54 - Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ)) := by
  intro h
  have hbeta1 : PolarBetaLE 1 [true, false, true, false] [false, true, true, true] := by
    simp only [polarBetaLE_iff, polarBetaWeight_cons, polarBetaWeight_nil, List.length_cons,
      List.length_nil]
    norm_num
  have h1 := h 1 zero_lt_one hbeta1
  have ⟨_, _, hr_lt⟩ := example_6c_cubic_facts
  linarith

/-- Sharp Cardano $\beta$-expansion threshold for $\beta > 0$:
$1010 \preceq_\beta 0111 \iff \beta \le \frac{1}{3} + \sqrt[3]{\dots} + \sqrt[3]{\dots}$. -/
theorem example_6c_repaired {β : ℝ} (hβ : 0 < β) :
    PolarBetaLE β [true, false, true, false] [false, true, true, true] ↔
      β ≤ 1 / 3 + (29 / 54 + Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ) +
        (29 / 54 - Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ) := by
  set r : ℝ := 1 / 3 + (29 / 54 + Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ) +
    (29 / 54 - Real.sqrt ((29 / 54) ^ 2 - 1 / 729)) ^ (1 / 3 : ℝ)
  have ⟨hr_cub, hr1, _⟩ := example_6c_cubic_facts
  have hr_cub' : r ^ 3 - r ^ 2 - 1 = 0 := by
    simpa [r, add_assoc] using hr_cub
  have hr1' : 1 < r := by
    simpa [r, add_assoc] using hr1
  have hwt_eq : polarBetaWeight β [true, false, true, false] -
      polarBetaWeight β [false, true, true, true] = β ^ 3 - β ^ 2 - 1 := by
    simp only [polarBetaWeight_cons, polarBetaWeight_nil, List.length_cons,
      List.length_nil, ↓reduceIte, Bool.false_eq_true]
    ring
  have hwt : PolarBetaLE β [true, false, true, false] [false, true, true, true] ↔
      β ^ 3 - β ^ 2 - 1 ≤ 0 := by
    rw [polarBetaLE_iff, ← sub_nonpos, hwt_eq]
  have hfac : β ^ 3 - β ^ 2 - 1 = (β - r) * (β ^ 2 + (r - 1) * β + r * (r - 1)) := by
    have hid : β ^ 3 - β ^ 2 - 1 - (r ^ 3 - r ^ 2 - 1) =
        (β - r) * (β ^ 2 + (r - 1) * β + r * (r - 1)) := by ring
    linarith [hid, hr_cub']
  have hq : 0 < β ^ 2 + (r - 1) * β + r * (r - 1) := by
    have h1 : 0 < β ^ 2 := sq_pos_of_pos hβ
    have h2 : 0 < (r - 1) * β := mul_pos (sub_pos.mpr hr1') hβ
    have h3 : 0 < r * (r - 1) := mul_pos (by linarith) (sub_pos.mpr hr1')
    linarith
  rw [hwt, hfac]
  constructor
  · intro h
    have hle : β - r ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have : 0 < (β - r) * (β ^ 2 + (r - 1) * β + r * (r - 1)) := mul_pos hgt hq
      linarith
    linarith
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.le

/-- Length-10 universal Bhattacharyya partial order
$0101111100 \preceq_Z 1110000111$ from `prop_d_1` and `polarBecLE_example_6d_aux`. -/
theorem example_6d_positive_zle.{u} :
    PolarZLE.{u} [false, true, false, true, true, true, true, true, false, false]
      [true, true, true, false, false, false, false, true, true, true] :=
  prop_d_1 polarBecLE_example_6d_aux

/-- Counterexample refuting that every $\preceq_Z$ relation of length $n \le 10$ agrees with
$\preceq_\beta$ for all $\beta \in [1, 2^{3/10}]$, witnessed at $\beta = 51/50$. -/
theorem example_6d_refuted.{u} :
    ¬ (∀ (α γ : List Bool), α.length = γ.length → α.length ≤ 10 →
      PolarZLE.{u} α γ →
      ∀ β : ℝ, 1 ≤ β → β ≤ (2 : ℝ) ^ (3 / 10 : ℝ) → PolarBetaLE β α γ) := by
  intro h
  let α : List Bool := [false, true, false, true, true, true, true, true, false, false]
  let γ : List Bool := [true, true, true, false, false, false, false, true, true, true]
  have hpow : (51 / 50 : ℝ) ^ 10 ≤ ((2 : ℝ) ^ (3 / 10 : ℝ)) ^ 10 := by
    have hrhs : ((2 : ℝ) ^ (3 / 10 : ℝ)) ^ 10 = (8 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hrhs]
    norm_num
  have hβ_le : (51 / 50 : ℝ) ≤ (2 : ℝ) ^ (3 / 10 : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
  have hbeta := h α γ (by decide) (by decide) example_6d_positive_zle.{u} (51 / 50)
    (by norm_num) hβ_le
  simp only [α, γ, polarBetaLE_iff, polarBetaWeight_cons, polarBetaWeight_nil, List.length_cons,
    List.length_nil] at hbeta
  norm_num at hbeta

end Papers.arxiv_2404_06736

end
