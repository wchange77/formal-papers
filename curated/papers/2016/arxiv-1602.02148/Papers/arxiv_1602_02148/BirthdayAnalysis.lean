module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boudhayan Gupta, "A replay-attack resistant
   message authentication scheme using time-based keying hash functions and unique message
   identifiers", arXiv:1602.02148v1, https://arxiv.org/abs/1602.02148v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
public import CslibFrontier.Probability.IID.Birthday
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_1602_02148.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Probability.IID.Distinct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birthday Attack Analysis and Practical Feasibility Bounds

This module formalizes Sections 6.2, 6.4, and 6.5 of Boudhayan Gupta, *A replay-attack resistant
message authentication scheme using time-based keying hash functions and unique message
identifiers* (`arXiv:1602.02148v1`, `main.tex:163-180, 212-310`):

* **Section 6.2 (`main.tex:176`)**: Pigeonhole collision guarantee for `2^c + 1` distinct messages
  under any `c`-bit hash/MAC, bridging to `Cslib.Crypto.isSome_collidingPairList?_of_two_pow_lt`.
* **Section 6.4 (`main.tex:215-278`, Eqs. `equ_hash_m`, `equ_hash_c`, `equ_hash_appx`,
  `equ_hash_time`)**: Exact birthday collision probability formulas
  `P(m, k) = 1 - m! / ((m - k)! m^k)`, `P(c, k)`, and `P_{c,d}(t)` proved equal to the uniform
  i.i.d. collision probability via `Cslib.Probability.PMF.iid_uniformOfFintype_injective`;
  rigorous two-sided exponential and union bounds via `Nat.descFactorial_div_pow_le_exp`,
  `Nat.exp_le_descFactorial_div_pow`, and `Cslib.Probability.PMF.iid_not_injective_le_of_mass_le`;
  exact algebraic inversion `k(P, m) = √(2 m ln(1 / (1 - P)))`; verified numeric enclosure
  `1.1774 < √(2 ln 2) < 1.17742`; and the birthday attack time function `T_c(d)`.
* **Section 6.5 (`main.tex:281-310`)**: Verified SHA-1 (`c = 160`) and AntMiner S5+
  (`d = 7722 × 10^9` hashes/s) attack time bounds (`≈ 184.33 × 10^9` seconds, `≈ 5841.16` years),
  together with the single-window collision-probability upper bound showing that a 30-second TMAC
  window caps the single-window birthday collision probability below `2 × 10^{-20}`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_1602_02148.birthdayCollisionProb`, `birthdayCollisionProbFactorial`,
  `birthdayCollisionProbBits`, `birthdayCollisionProbRate`: exact birthday collision probability
  formulas (`main.tex:227, 234, 240`).
* `Papers.arxiv_1602_02148.birthdayApproxPair`, `birthdayApproxSq`, `birthdayTrialsApprox`:
  exponential approximations and inverted trial count (`main.tex:249, 255`).
* `Papers.arxiv_1602_02148.birthdayAttackTime`, `birthdayAttackTimeExact`: birthday attack time
  `T_c(d)` (`main.tex:274`).

## Main results

* `Papers.arxiv_1602_02148.pigeonhole_collision_exists`, `pigeonhole_collision_list`: pigeonhole
  bound for `2^c + 1` messages (`main.tex:176`).
* `Papers.arxiv_1602_02148.birthdayCollisionProb_eq_factorial`,
  `birthdayCollisionProb_eq_iid_not_injective`: exact birthday probability identity
  (`main.tex:227, 234, 240`).
* `Papers.arxiv_1602_02148.birthdayApproxPair_le_birthdayCollisionProb`,
  `birthdayCollisionProb_le_exp_double`, `birthdayCollisionProb_le_union_bound`,
  `birthdayApproxSq_birthdayTrialsApprox`, `sqrt_two_mul_log_two_bounds`: exponential bounds,
  inversion, and `1.1774` constant verification (`main.tex:249-262`).
* `Papers.arxiv_1602_02148.sha1_antminer_attack_time_seconds`,
  `sha1_antminer_attack_time_years`, `single_window_collision_prob_le`,
  `sha1_antminer_30s_window_collision_lt`: Section 6.5 feasibility calculation (`main.tex:296-309`).
-/

public section

namespace Papers.arxiv_1602_02148

open Cslib.Crypto Cslib.Probability

/-! ### Section 6.2: Pigeonhole Collision Guarantee (`main.tex:176, 217-221`) -/

/-- The output space `{0, 1}^c` of a `c`-bit cryptographic hash function (`main.tex:218-221`) has
cardinality `2 ^ c`. -/
private theorem card_bitstrings (c : ℕ) : Fintype.card (Fin c → Bool) = 2 ^ c := by
  simp

/-- Pigeonhole principle for `c`-bit MACs (`main.tex:176`): evaluating any `c`-bit hash or MAC on
`2 ^ c + 1` distinct messages is guaranteed to produce a colliding pair `m i ≠ m j` with
`H (m i) = H (m j)`. -/
theorem pigeonhole_collision_exists {M : Type*} {c : ℕ} (H : M → (Fin c → Bool))
    (m : Fin (2 ^ c + 1) → M) (hinj : Function.Injective m) :
    ∃ i j : Fin (2 ^ c + 1), i ≠ j ∧ m i ≠ m j ∧ H (m i) = H (m j) := by
  have hlt : Fintype.card (Fin c → Bool) < Fintype.card (Fin (2 ^ c + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (H ∘ m) hlt
  exact ⟨i, j, hne, fun hm ↦ hne (hinj hm), heq⟩

/-- List-based pigeonhole collision finder on `c`-bit `List Bool` digests (`main.tex:176`), directly
invoking `Cslib.Crypto.isSome_collidingPairList?_of_two_pow_lt`. -/
theorem pigeonhole_collision_list {M : Type*} [DecidableEq M] {c : ℕ} (H : M → List Bool)
    (ms : List M) (hlen : ∀ m ∈ ms, (H m).length = c) (hnd : ms.Nodup)
    (hlt : 2 ^ c < ms.length) :
    (collidingPairList? H ms).isSome :=
  isSome_collidingPairList?_of_two_pow_lt hlen hnd hlt

/-! ### Section 6.4: Exact Birthday Collision Probability (`main.tex:223-241`) -/

/-- Exact birthday collision probability `1 - (m)_k / m^k` for `k` independent uniform draws from
an `m`-element hash codomain, valid for all `m, k : ℕ` (including `k > m`, where it equals `1`).
-/
@[irreducible]
noncomputable def birthdayCollisionProb (m k : ℕ) : ℝ :=
  1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k

/-- Equation `equ_hash_m` (`main.tex:227`): factorial form `P(m, k) = 1 - m! / ((m - k)! m^k)`
(exact for `k ≤ m`). -/
noncomputable def birthdayCollisionProbFactorial (m k : ℕ) : ℝ :=
  1 - (m.factorial : ℝ) / (((m - k).factorial : ℝ) * (m : ℝ) ^ k)

/-- Equation `equ_hash_c` (`main.tex:234`): `c`-bit specialization
`P(c, k) = 1 - (2^c)! / (2^(c k) (2^c - k)!)`. -/
noncomputable def birthdayCollisionProbBits (c k : ℕ) : ℝ :=
  1 - ((2 ^ c).factorial : ℝ) / ((2 : ℝ) ^ (c * k) * ((2 ^ c - k).factorial : ℝ))

/-- Equation (11) (`main.tex:240`): rate-time specialization
`P_{c, d}(t) = 1 - (2^c)! / (2^(c d t) (2^c - d t)!)` for `d` hashes/second over `t` seconds. -/
noncomputable def birthdayCollisionProbRate (c d t : ℕ) : ℝ :=
  1 - ((2 ^ c).factorial : ℝ) / ((2 : ℝ) ^ (c * d * t) * ((2 ^ c - d * t).factorial : ℝ))

/-- Agreement of `birthdayCollisionProb` with the factorial formula `equ_hash_m` (`main.tex:227`)
whenever `k ≤ m`. -/
theorem birthdayCollisionProb_eq_factorial {m k : ℕ} (hk : k ≤ m) :
    birthdayCollisionProb m k = birthdayCollisionProbFactorial m k := by
  unfold birthdayCollisionProb birthdayCollisionProbFactorial
  have hfac_pos : (0 : ℝ) < ((m - k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - k)
  have hnat : m.descFactorial k * (m - k).factorial = m.factorial := by
    rw [Nat.descFactorial_eq_div hk]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le m k))
  have hreal : (m.descFactorial k : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast hnat
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  · have hm_ne : (m : ℝ) ^ k ≠ 0 := by positivity
    congr 1
    rw [← hreal]
    field_simp [hfac_pos.ne', hm_ne]

/-- Pigeonhole regime (`k > m`): `birthdayCollisionProb m k = 1` (`main.tex:176`). -/
theorem birthdayCollisionProb_eq_one_of_lt {m k : ℕ} (hlt : m < k) :
    birthdayCollisionProb m k = 1 := by
  unfold birthdayCollisionProb
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  simp

/-- Probabilistic justification of `equ_hash_m` (`main.tex:223-228`): for any finite nonempty hash
codomain `α`, the probability that `k` independent uniform hashes contain a collision equals
`birthdayCollisionProb (Fintype.card α) k`, directly from
`Cslib.Probability.PMF.iid_uniformOfFintype_injective`. -/
theorem birthdayCollisionProb_eq_iid_not_injective {α : Type*} [Fintype α] [Nonempty α] (k : ℕ) :
    ((PMF.iid (PMF.uniformOfFintype α) k).toOuterMeasure {x | ¬ Function.Injective x}).toReal =
      birthdayCollisionProb (Fintype.card α) k := by
  have hc := PMF.toOuterMeasure_toReal_add_compl (PMF.iid (PMF.uniformOfFintype α) k)
    {x | Function.Injective x}
  change _ + ((PMF.iid (PMF.uniformOfFintype α) k).toOuterMeasure
    {x | ¬ Function.Injective x}).toReal = 1 at hc
  rw [PMF.iid_uniformOfFintype_injective] at hc
  unfold birthdayCollisionProb
  linarith

/-- Agreement of Equation `equ_hash_c` (`main.tex:234`) with `birthdayCollisionProb (2 ^ c) k`
for all `k ≤ 2 ^ c`. -/
theorem birthdayCollisionProbBits_eq {c k : ℕ} (hk : k ≤ 2 ^ c) :
    birthdayCollisionProbBits c k = birthdayCollisionProb (2 ^ c) k := by
  rw [birthdayCollisionProb_eq_factorial hk]
  unfold birthdayCollisionProbBits birthdayCollisionProbFactorial
  have hpow : ((2 ^ c : ℕ) : ℝ) ^ k = (2 : ℝ) ^ (c * k) := by
    push_cast
    rw [← pow_mul]
  rw [hpow, mul_comm ((2 : ℝ) ^ (c * k))]

/-- For a `c`-bit uniform hash (`Fin c → Bool`), `k ≤ 2 ^ c` independent outputs collide with exact
probability `birthdayCollisionProbBits c k` (`main.tex:230-235`). -/
theorem birthdayCollisionProbBits_eq_iid_not_injective {c k : ℕ} (hk : k ≤ 2 ^ c) :
    ((PMF.iid (PMF.uniformOfFintype (Fin c → Bool)) k).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal = birthdayCollisionProbBits c k := by
  rw [birthdayCollisionProbBits_eq hk, birthdayCollisionProb_eq_iid_not_injective,
    card_bitstrings]

/-- Agreement of Equation (11) (`main.tex:240`) with `birthdayCollisionProbBits c (d * t)`. -/
theorem birthdayCollisionProbRate_eq (c d t : ℕ) :
    birthdayCollisionProbRate c d t = birthdayCollisionProbBits c (d * t) := by
  unfold birthdayCollisionProbRate birthdayCollisionProbBits
  rw [mul_assoc]

/-! ### Section 6.4: Exponential Approximations and Rigorous Bounds (`main.tex:245-263`) -/

/-- First exponential approximation in Equation `equ_hash_appx` (`main.tex:249`):
`1 - exp(-k(k - 1) / (2 m))`. -/
noncomputable def birthdayApproxPair (m k : ℝ) : ℝ :=
  1 - Real.exp (-(k * (k - 1) / (2 * m)))

/-- Second exponential approximation in Equation `equ_hash_appx` (`main.tex:249`):
`1 - exp(-k^2 / (2 m))`. -/
noncomputable def birthdayApproxSq (m k : ℝ) : ℝ :=
  1 - Real.exp (-(k ^ 2 / (2 * m)))

/-- Rigorous lower bound for Equation `equ_hash_appx` (`main.tex:249`): for all `m, k : ℕ`,
`1 - exp(-k(k - 1) / (2 m)) ≤ P(m, k)`, directly from `Nat.descFactorial_div_pow_le_exp`. -/
theorem birthdayApproxPair_le_birthdayCollisionProb (m k : ℕ) :
    birthdayApproxPair m k ≤ birthdayCollisionProb m k := by
  unfold birthdayApproxPair birthdayCollisionProb
  linarith [Nat.descFactorial_div_pow_le_exp m k]

/-- Rigorous exponential upper bound (`main.tex:249`): for `0 < m` and `2 * k ≤ m + 2`,
`P(m, k) ≤ 1 - exp(-k(k - 1) / m)`, directly from `Nat.exp_le_descFactorial_div_pow`. -/
theorem birthdayCollisionProb_le_exp_double {m k : ℕ} (hm : 0 < m) (hk : 2 * k ≤ m + 2) :
    birthdayCollisionProb m k ≤ 1 - Real.exp (-((k : ℝ) * (k - 1) / m)) := by
  unfold birthdayCollisionProb
  linarith [Nat.exp_le_descFactorial_div_pow hm hk]

/-- Union-bound upper bound on the exact birthday collision probability: for `0 < m` and all `k`,
`P(m, k) ≤ k(k - 1) / (2 m)`, directly from
`Cslib.Probability.PMF.iid_not_injective_le_of_mass_le`. -/
theorem birthdayCollisionProb_le_union_bound {m k : ℕ} (hm : 0 < m) :
    birthdayCollisionProb m k ≤ (k : ℝ) * (k - 1) / (2 * m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcol := PMF.iid_not_injective_le_of_mass_le (PMF.uniformOfFintype (Fin m)) k
    (bound := (m : ℝ)⁻¹) fun _ ↦ by
      simp [PMF.uniformOfFintype_apply]
  rw [birthdayCollisionProb_eq_iid_not_injective, Fintype.card_fin] at hcol
  rw [Nat.cast_choose_two] at hcol
  have hrhs : (k : ℝ) * (k - 1) / 2 * (m : ℝ)⁻¹ = (k : ℝ) * (k - 1) / (2 * m) := by
    ring
  linarith

/-- Ordering between the two exponential approximations in Equation `equ_hash_appx`
(`main.tex:249`): `1 - exp(-k(k - 1)/(2m)) ≤ 1 - exp(-k^2/(2m))` for `m > 0`, `k ≥ 0`. -/
theorem birthdayApproxPair_le_birthdayApproxSq {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) :
    birthdayApproxPair m k ≤ birthdayApproxSq m k := by
  unfold birthdayApproxPair birthdayApproxSq
  have hexp : Real.exp (-(k ^ 2 / (2 * m))) ≤ Real.exp (-(k * (k - 1) / (2 * m))) := by
    apply Real.exp_le_exp.mpr
    have hnum : k * (k - 1) ≤ k ^ 2 := by nlinarith
    have hdiv : k * (k - 1) / (2 * m) ≤ k ^ 2 / (2 * m) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    linarith
  linarith

/-- Quantitative gap between the two approximations in Equation `equ_hash_appx` (`main.tex:249`):
for `m > 0` and any natural number `k`, the difference between `1 - exp(-k^2/(2m))` and
`1 - exp(-k(k - 1)/(2m))` is at most `k / (2 m)`. -/
theorem birthdayApproxSq_sub_birthdayApproxPair_le {m : ℝ} (hm : 0 < m) (k : ℕ) :
    birthdayApproxSq m k - birthdayApproxPair m k ≤ (k : ℝ) / (2 * m) := by
  unfold birthdayApproxSq birthdayApproxPair
  set a : ℝ := (k : ℝ) * (k - 1) / (2 * m)
  set d : ℝ := (k : ℝ) / (2 * m)
  have ha0 : 0 ≤ a := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [a]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (by positivity)
  have hd0 : 0 ≤ d := div_nonneg (Nat.cast_nonneg k) (by positivity)
  have hsq : -((k : ℝ) ^ 2 / (2 * m)) = -a + -d := by
    simp only [a, d]
    ring
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 - Real.exp (-d) ≤ d := by
    linarith [Real.add_one_le_exp (-d)]
  have h3 : 0 ≤ 1 - Real.exp (-d) := by
    linarith [Real.exp_le_one_iff.mpr (show -d ≤ 0 by linarith)]
  have hdiff :
      (1 - Real.exp (-((k : ℝ) ^ 2 / (2 * m)))) - (1 - Real.exp (-a)) =
        Real.exp (-a) * (1 - Real.exp (-d)) := by
    rw [hsq, Real.exp_add]
    ring
  rw [hdiff]
  nlinarith

/-! ### Section 6.4: Inversion, 50% Constant, and Attack Time Function (`main.tex:252-278`) -/

/-- Unnumbered inversion formula (`main.tex:255`): approximate number of trials
`k(P, m) = √(2 m ln(1 / (1 - P)))` needed to reach collision probability `P`. -/
noncomputable def birthdayTrialsApprox (P m : ℝ) : ℝ :=
  Real.sqrt (2 * m * Real.log (1 / (1 - P)))

/-- Exact algebraic inversion of Equation `equ_hash_appx` (`main.tex:252-256`):
for `0 < m` and `0 ≤ P < 1`, substituting `k(P, m)` back into `birthdayApproxSq` yields `P`. -/
theorem birthdayApproxSq_birthdayTrialsApprox {P m : ℝ} (hm : 0 < m) (hP0 : 0 ≤ P) (hP1 : P < 1) :
    birthdayApproxSq m (birthdayTrialsApprox P m) = P := by
  unfold birthdayApproxSq birthdayTrialsApprox
  have h1mP : 0 < 1 - P := by linarith
  have hratio : 1 ≤ 1 / (1 - P) := by
    rw [one_le_div h1mP]
    linarith
  have hlog : 0 ≤ Real.log (1 / (1 - P)) := Real.log_nonneg hratio
  have hsq : (Real.sqrt (2 * m * Real.log (1 / (1 - P)))) ^ 2 =
      2 * m * Real.log (1 / (1 - P)) :=
    Real.sq_sqrt (by positivity)
  rw [hsq]
  have hdiv : 2 * m * Real.log (1 / (1 - P)) / (2 * m) = Real.log (1 / (1 - P)) := by
    field_simp [hm.ne']
  rw [hdiv, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (1 - P))]
  field_simp [h1mP.ne']
  ring

/-- Monotonicity and threshold equivalence for `birthdayApproxSq` (`main.tex:252-256`):
for `0 < m`, `0 ≤ P < 1`, and `0 ≤ k`, `P ≤ birthdayApproxSq m k ↔ birthdayTrialsApprox P m ≤ k`.
-/
theorem le_birthdayApproxSq_iff {P m k : ℝ} (hm : 0 < m) (hP0 : 0 ≤ P) (hP1 : P < 1)
    (hk : 0 ≤ k) :
    P ≤ birthdayApproxSq m k ↔ birthdayTrialsApprox P m ≤ k := by
  have h1mP : 0 < 1 - P := by linarith
  have hlog : 0 ≤ Real.log (1 / (1 - P)) := Real.log_nonneg ((one_le_div h1mP).mpr (by linarith))
  have hnonneg : 0 ≤ 2 * m * Real.log (1 / (1 - P)) := by positivity
  conv_lhs => rw [← birthdayApproxSq_birthdayTrialsApprox hm hP0 hP1]
  unfold birthdayApproxSq
  constructor
  · intro h
    have hexp : Real.exp (-(k ^ 2 / (2 * m))) ≤
        Real.exp (-((birthdayTrialsApprox P m) ^ 2 / (2 * m))) := by linarith
    have hle := Real.exp_le_exp.mp hexp
    have hsq : (birthdayTrialsApprox P m) ^ 2 ≤ k ^ 2 := by
      have h2m : (0 : ℝ) < 2 * m := by positivity
      have := (div_le_div_iff_of_pos_right h2m).mp (show (birthdayTrialsApprox P m) ^ 2 / (2 * m) ≤
        k ^ 2 / (2 * m) by linarith)
      exact this
    have htr0 : 0 ≤ birthdayTrialsApprox P m := Real.sqrt_nonneg _
    nlinarith
  · intro h
    have htr0 : 0 ≤ birthdayTrialsApprox P m := Real.sqrt_nonneg _
    have hsq : (birthdayTrialsApprox P m) ^ 2 ≤ k ^ 2 := by nlinarith
    have hdiv : (birthdayTrialsApprox P m) ^ 2 / (2 * m) ≤ k ^ 2 / (2 * m) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hexp : Real.exp (-(k ^ 2 / (2 * m))) ≤
        Real.exp (-((birthdayTrialsApprox P m) ^ 2 / (2 * m))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Rigorous guarantee on the *exact* birthday collision probability (`main.tex:252-256`):
if `k ≥ 1 + √(2 m ln(1 / (1 - P)))`, then `P ≤ birthdayCollisionProb m k`. -/
theorem le_birthdayCollisionProb_of_trials_ge {m k : ℕ} {P : ℝ} (hm : 0 < m) (hP0 : 0 ≤ P)
    (hP1 : P < 1) (hk : 1 + birthdayTrialsApprox P m ≤ (k : ℝ)) :
    P ≤ birthdayCollisionProb m k := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have htr0 : 0 ≤ birthdayTrialsApprox P m := Real.sqrt_nonneg _
  have hkm1 : birthdayTrialsApprox P m ≤ (k : ℝ) - 1 := by linarith
  have hk_ge : birthdayTrialsApprox P m ≤ (k : ℝ) := by linarith
  have hmul : (birthdayTrialsApprox P m) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hdiv : (birthdayTrialsApprox P m) ^ 2 / (2 * (m : ℝ)) ≤
      (k : ℝ) * ((k : ℝ) - 1) / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_right hmul (by positivity)
  have hP_eq := birthdayApproxSq_birthdayTrialsApprox hmR hP0 hP1
  unfold birthdayApproxSq at hP_eq
  have hpair : P ≤ birthdayApproxPair m k := by
    rw [← hP_eq]
    unfold birthdayApproxPair
    have hexp : Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / (2 * (m : ℝ)))) ≤
        Real.exp (-((birthdayTrialsApprox P m) ^ 2 / (2 * (m : ℝ)))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  exact hpair.trans (birthdayApproxPair_le_birthdayCollisionProb m k)

/-- Specialization of `birthdayTrialsApprox` to `P = 0.5` (`main.tex:258-262`):
`k(0.5, m) = √(2 ln 2) √m`. -/
theorem birthdayTrialsApprox_half (m : ℝ) :
    birthdayTrialsApprox (1 / 2) m = Real.sqrt (2 * Real.log 2) * Real.sqrt m := by
  unfold birthdayTrialsApprox
  have h1 : (1 : ℝ) / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
  rw [h1]
  have h2 : 2 * m * Real.log 2 = (2 * Real.log 2) * m := by ring
  rw [h2, Real.sqrt_mul (by positivity)]

/-- Verified numeric enclosure of the `50%` birthday constant (`main.tex:261`):
`1.1774 < √(2 ln 2) < 1.17742`. -/
theorem sqrt_two_mul_log_two_bounds :
    (1.1774 : ℝ) < Real.sqrt (2 * Real.log 2) ∧ Real.sqrt (2 * Real.log 2) < 1.17742 := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

/-- Equation `equ_hash_time` (`main.tex:274`): paper's rounded birthday attack time function
`T_c(d) = (1.1774 * 2^(c / 2)) / d` in seconds for a `c`-bit hash at hashrate `d` hashes/s. -/
noncomputable def birthdayAttackTime (c : ℕ) (d : ℝ) : ℝ :=
  (1.1774 * (2 : ℝ) ^ ((c : ℝ) / 2)) / d

/-- Exact exponential-model birthday attack time `(√(2 ln 2) * 2^(c / 2)) / d`
(`main.tex:267, 274`). -/
noncomputable def birthdayAttackTimeExact (c : ℕ) (d : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((c : ℝ) / 2)) / d

/-- Relation between `birthdayAttackTimeExact` and `birthdayTrialsApprox (1 / 2) (2 ^ c)`
(`main.tex:267, 274`): `d * T_c^{\text{exact}}(d) = k(0.5, 2^c)`. -/
theorem mul_birthdayAttackTimeExact {c : ℕ} {d : ℝ} (hd : 0 < d) :
    d * birthdayAttackTimeExact c d = birthdayTrialsApprox (1 / 2) ((2 : ℝ) ^ c) := by
  unfold birthdayAttackTimeExact
  rw [mul_div_cancel₀ _ hd.ne', birthdayTrialsApprox_half]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) c, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The paper's rounded `birthdayAttackTime c d` strictly underestimates `birthdayAttackTimeExact`
for every positive hashrate `d` (since `1.1774 < √(2 ln 2)`). -/
theorem birthdayAttackTime_lt_exact {c : ℕ} {d : ℝ} (hd : 0 < d) :
    birthdayAttackTime c d < birthdayAttackTimeExact c d := by
  unfold birthdayAttackTime birthdayAttackTimeExact
  apply div_lt_div_of_pos_right _ hd
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ((c : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  exact mul_lt_mul_of_pos_right sqrt_two_mul_log_two_bounds.1 hpow

/-! ### Section 6.5: SHA-1 / AntMiner S5+ Feasibility and Window Barrier (`main.tex:281-310`) -/

/-- SHA-1 digest length `c = 160` bits (`main.tex:290, 296`). -/
def sha1Bits : ℕ := 160

/-- AntMiner S5+ benchmark hashrate `d = 7722 × 10^9` hashes per second (`main.tex:294, 296`). -/
def antMinerS5PlusHashrate : ℕ := 7722 * 10 ^ 9

/-- Seconds in one mean Gregorian year (`365.2425 × 86400 = 31,556,952` s). -/
noncomputable def gregorianYearSeconds : ℝ := 365.2425 * 86400

/-- Seconds in one tropical year (`365.2422 × 86400 = 31,556,926.08` s). -/
noncomputable def tropicalYearSeconds : ℝ := 365.2422 * 86400

/-- Evaluation of `2 ^ (160 / 2)` as `2 ^ 80`. -/
private theorem two_rpow_sha1Bits_div_two :
    (2 : ℝ) ^ ((sha1Bits : ℝ) / 2) = (2 : ℝ) ^ (80 : ℕ) := by
  have h : ((sha1Bits : ℝ) / 2) = ((80 : ℕ) : ℝ) := by
    unfold sha1Bits
    norm_num
  rw [h, Real.rpow_natCast]

/-- Section 6.5 (`main.tex:298-301`): for SHA-1 (`c = 160`) and the AntMiner S5+ hashrate
(`d = 7722 × 10^9` hashes/s), the paper's `T_{160}(d)` lies in `(184.329 × 10^9, 184.33 × 10^9)`
seconds (rounding to `184.33 × 10^9` seconds). -/
theorem sha1_antminer_attack_time_seconds :
    184.329 * (10 : ℝ) ^ 9 < birthdayAttackTime sha1Bits antMinerS5PlusHashrate ∧
      birthdayAttackTime sha1Bits antMinerS5PlusHashrate < 184.33 * (10 : ℝ) ^ 9 := by
  unfold birthdayAttackTime antMinerS5PlusHashrate
  rw [two_rpow_sha1Bits_div_two]
  norm_num

/-- Section 6.5 (`main.tex:298-301`): the exact exponential-model attack time
`T_{160}^{\text{exact}}(7722 × 10^9)` lies in `(184.329 × 10^9, 184.333 × 10^9)` seconds. -/
theorem sha1_antminer_attack_time_exact_seconds :
    184.329 * (10 : ℝ) ^ 9 < birthdayAttackTimeExact sha1Bits antMinerS5PlusHashrate ∧
      birthdayAttackTimeExact sha1Bits antMinerS5PlusHashrate < 184.333 * (10 : ℝ) ^ 9 := by
  have hlo := sqrt_two_mul_log_two_bounds.1
  have hhi := sqrt_two_mul_log_two_bounds.2
  unfold birthdayAttackTimeExact antMinerS5PlusHashrate
  rw [two_rpow_sha1Bits_div_two]
  have hd : (0 : ℝ) < ((7722 * 10 ^ 9 : ℕ) : ℝ) := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (80 : ℕ) := by positivity
  constructor
  · have h1 : (1.1774 * (2 : ℝ) ^ (80 : ℕ)) / ((7722 * 10 ^ 9 : ℕ) : ℝ) <
        (Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ (80 : ℕ)) / ((7722 * 10 ^ 9 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlo hpow) hd
    have h2 : 184.329 * (10 : ℝ) ^ 9 <
        (1.1774 * (2 : ℝ) ^ (80 : ℕ)) / ((7722 * 10 ^ 9 : ℕ) : ℝ) := by norm_num
    linarith
  · have h1 : (Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ (80 : ℕ)) / ((7722 * 10 ^ 9 : ℕ) : ℝ) <
        (1.17742 * (2 : ℝ) ^ (80 : ℕ)) / ((7722 * 10 ^ 9 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hhi hpow) hd
    have h2 : (1.17742 * (2 : ℝ) ^ (80 : ℕ)) / ((7722 * 10 ^ 9 : ℕ) : ℝ) <
        184.333 * (10 : ℝ) ^ 9 := by norm_num
    linarith

/-- Section 6.5 (`main.tex:302`): converting `T_{160}(7722 × 10^9)` to years gives approximately
`5841.16` years (between `5841.15` and `5841.16` Gregorian years, and between `5841.16` and
`5841.17` tropical years), vastly exceeding the default `30`-second TMAC window (`main.tex:309`).
-/
theorem sha1_antminer_attack_time_years :
    5841.15 < birthdayAttackTime sha1Bits antMinerS5PlusHashrate / gregorianYearSeconds ∧
      birthdayAttackTime sha1Bits antMinerS5PlusHashrate / gregorianYearSeconds < 5841.16 ∧
      5841.16 < birthdayAttackTime sha1Bits antMinerS5PlusHashrate / tropicalYearSeconds ∧
      birthdayAttackTime sha1Bits antMinerS5PlusHashrate / tropicalYearSeconds < 5841.17 := by
  unfold birthdayAttackTime antMinerS5PlusHashrate gregorianYearSeconds tropicalYearSeconds
  rw [two_rpow_sha1Bits_div_two]
  norm_num

/-- Single-window birthday collision upper bound (`main.tex:307-309`): within a single TMAC window
of duration `T_s` seconds, a machine running at `d` hashes/s evaluates at most `d * T_s` hashes
under the current derived key, so the uniform collision probability on a `c`-bit digest is at most
`(d * T_s)^2 / (2 * 2^c)`. -/
theorem single_window_collision_prob_le (c d T_s : ℕ) :
    birthdayCollisionProb (2 ^ c) (d * T_s) ≤ ((d * T_s : ℝ) ^ 2) / (2 * (2 : ℝ) ^ c) := by
  have h1 := birthdayCollisionProb_le_union_bound (m := 2 ^ c) (k := d * T_s) (Nat.two_pow_pos c)
  have hnum : ((d * T_s : ℕ) : ℝ) * (((d * T_s : ℕ) : ℝ) - 1) ≤ ((d * T_s : ℝ)) ^ 2 := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) * T_s by positivity]
  have hden : (0 : ℝ) < 2 * (2 : ℝ) ^ c := by positivity
  calc birthdayCollisionProb (2 ^ c) (d * T_s)
      ≤ ((d * T_s : ℕ) : ℝ) * (((d * T_s : ℕ) : ℝ) - 1) / (2 * ((2 ^ c : ℕ) : ℝ)) := h1
    _ = ((d * T_s : ℕ) : ℝ) * (((d * T_s : ℕ) : ℝ) - 1) / (2 * (2 : ℝ) ^ c) := by push_cast; rfl
    _ ≤ ((d * T_s : ℝ) ^ 2) / (2 * (2 : ℝ) ^ c) := div_le_div_of_nonneg_right hnum hden.le

/-- Window-expiry infeasibility criterion (`main.tex:286, 307`): whenever the total queries
`d * T_s` collectible in one TMAC time step satisfy `d * T_s < 2^(c / 2)`, the single-window
birthday collision probability stays strictly below `1 / 2`. -/
theorem single_window_collision_prob_lt_half {c d T_s : ℕ}
    (h : (d * T_s : ℝ) < (2 : ℝ) ^ ((c : ℝ) / 2)) :
    birthdayCollisionProb (2 ^ c) (d * T_s) < 1 / 2 := by
  have hnonneg : (0 : ℝ) ≤ d * T_s := by positivity
  have hsq : ((d * T_s : ℝ)) ^ 2 < ((2 : ℝ) ^ ((c : ℝ) / 2)) ^ 2 :=
    sq_lt_sq' (by linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) ((c : ℝ) / 2)]) h
  have hpow : ((2 : ℝ) ^ ((c : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ c := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((c : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity)]
    have hc : (c : ℝ) / 2 * (2 : ℕ) = (c : ℝ) := by norm_num
    rw [hc, Real.rpow_natCast]
  rw [hpow] at hsq
  have hle := single_window_collision_prob_le c d T_s
  have h2c : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hlt : ((d * T_s : ℝ) ^ 2) / (2 * (2 : ℝ) ^ c) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hle hlt

/-- Concrete Section 6.5 infeasibility bound (`main.tex:296-309`): with SHA-1 (`c = 160`),
AntMiner S5+ (`d = 7722 × 10^9` hashes/s), and the default TMAC time step `T_s = 30` seconds, the
single-window uniform birthday collision probability is strictly less than `2 / 10^20`
(`2 × 10^{-20}`). -/
theorem sha1_antminer_30s_window_collision_lt :
    birthdayCollisionProb (2 ^ sha1Bits) (antMinerS5PlusHashrate * defaultTimeStep) <
      2 / ((10 ^ 20 : ℕ) : ℝ) := by
  have hle := single_window_collision_prob_le sha1Bits antMinerS5PlusHashrate defaultTimeStep
  refine lt_of_le_of_lt hle ?_
  change (((7722 * 10 ^ 9 : ℕ) : ℝ) * (30 : ℕ)) ^ 2 / (2 * (2 : ℝ) ^ 160) <
    2 / ((10 ^ 20 : ℕ) : ℝ)
  norm_num

end Papers.arxiv_1602_02148
