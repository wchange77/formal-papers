module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v1),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2512_12016.Defs
public import Papers.arxiv_2512_12016.PhasedDefs
public import Papers.arxiv_2512_12016.UnknownMain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

/-!
# Optimized Universal Backlog Bounds for Unknown Capacity Slack (`C = 0.04, δ = 1/6`)

Formalizes Corollary 1 (`thm:main_thm`) Parts 1 and 2 from Section II / Appendix C of Mevan
Wijewardena, Kamiar Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server
Queue* (`arXiv:2512.12016v1`).

## Main declarations

* `Papers.«arxiv-2512.12016».sum_phasedQueue_unifying_refined_le`: Refined finite-horizon queue-sum
  bound at `(C = 0.04, δ = 1/6, γ = 3, q = 5/3, p = 5/2)`.
* `Papers.«arxiv-2512.12016».phasedQueue_opt_time_avg_le`: Uniform finite-horizon expected queue
  bound `1 + 267/ε + 16846843/ε^3 + 2675 (log(1/ε))^(7/2) / ε^3`.
* `Papers.«arxiv-2512.12016».phasedQueue_opt_limsup_time_avg_le`: Asymptotic `limsup` bound
  `130 / ε`.

## Source correspondence

* `\label{thm:main_thm}` Part 1 (`main.tex:327-331, 1113-1172`) ->
  `phasedQueue_opt_time_avg_le` (proved via a refined geometric phase-sum specialization
  `sum_phasedQueue_unifying_refined_le` of `sum_phasedQueue_of_bonus_sum_le` at `(γ = 3, q = 5/3)`,
  avoiding the loose logarithmic phase-count factor and case-1 algebraic slip in `app:main_thm`)
* `\label{thm:main_thm}` Part 2 (`main.tex:333-338`) ->
  `phasedQueue_opt_limsup_time_avg_le`

## Formalization notes

None. (The stated inequality of Corollary 1 Part 1 holds unconditionally despite proof-presentation
typos in `app:main_thm`.)
-/

public section

namespace Papers.arxiv_2512_12016

open MeasureTheory ProbabilityTheory Finset

/-! ### Concave power sum, geometric phase sum, and logarithmic monotonicity helpers -/

private lemma add_rpow_le_rpow_add {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (u + v) ^ r ≤ u ^ r + v ^ r := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hr0.ne']
  · have hpos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
    have h1 : u / (u + v) ≤ (u / (u + v)) ^ r := by
      have hle : u / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      exact (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hu hpos.le) hle hr0.le hr1)
    have h2 : v / (u + v) ≤ (v / (u + v)) ^ r := by
      have hle : v / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      exact (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hv hpos.le) hle hr0.le hr1)
    have hsum1 : u / (u + v) + v / (u + v) = 1 := by field_simp
    have hsum2 : (1 : ℝ) ≤ (u / (u + v)) ^ r + (v / (u + v)) ^ r := by linarith
    rw [Real.div_rpow hu hpos.le, Real.div_rpow hv hpos.le] at hsum2
    have hmul := mul_le_mul_of_nonneg_right hsum2 (Real.rpow_nonneg hpos.le r)
    have hpos_r : (u + v) ^ r ≠ 0 := (Real.rpow_pos_of_pos hpos r).ne'
    simpa [add_mul, div_mul_cancel₀ _ hpos_r] using hmul

private lemma sum_phaseLength_rpow_le {b a : ℕ} {α : ℝ} (hα : 0 < α) :
    (∑ l ∈ Icc b a, (phaseLength l : ℝ) ^ α) ≤
      (1 / (1 - (2 : ℝ) ^ (-α))) * (phaseLength a : ℝ) ^ α := by
  let R : ℝ := (2 : ℝ) ^ α
  have hR1 : 1 < R := Real.one_lt_rpow one_lt_two hα
  have hR0 : 0 < R := by positivity
  have hterm : ∀ l : ℕ, (phaseLength l : ℝ) ^ α = R ^ 2 * R ^ l := fun l ↦ by
    rw [phaseLength_apply]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (l + 2), ← Real.rpow_mul zero_le_two, Nat.cast_add,
      Nat.cast_ofNat, mul_comm ((l : ℝ) + 2) α, mul_add, Real.rpow_add two_pos, mul_comm,
      ← Real.rpow_natCast R l, ← Real.rpow_natCast R 2]
    dsimp [R]
    rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
  calc ∑ l ∈ Icc b a, (phaseLength l : ℝ) ^ α
      = ∑ l ∈ Icc b a, R ^ 2 * R ^ l := Finset.sum_congr rfl fun l _ ↦ hterm l
    _ ≤ ∑ l ∈ range (a + 1), R ^ 2 * R ^ l :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hl).2))
          (fun _ _ _ ↦ by positivity)
    _ = R ^ 2 * ∑ l ∈ range (a + 1), R ^ l := (Finset.mul_sum _ _ _).symm
    _ = R ^ 2 * ((R ^ (a + 1) - 1) / (R - 1)) := by rw [geom_sum_eq hR1.ne']
    _ ≤ R ^ 2 * ((R * R ^ a) / (R - 1)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith))
          (by positivity)
        rw [pow_succ']
        linarith
    _ = (1 / (1 - R⁻¹)) * (R ^ 2 * R ^ a) := by
        have hRne : R ≠ 0 := hR0.ne'
        have hRm1 : R - 1 ≠ 0 := by linarith
        have h1m : 1 - R⁻¹ ≠ 0 := by
          have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
          linarith
        field_simp
    _ = (1 / (1 - (2 : ℝ) ^ (-α))) * (phaseLength a : ℝ) ^ α := by
        rw [hterm a]
        dsimp [R]
        rw [← Real.rpow_neg zero_le_two]

private lemma antitoneOn_log_mul_rpow_div_rpow {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    AntitoneOn (fun x : ℝ ↦ (Real.log (b * x)) ^ a / x ^ c)
      (Set.Ici (Real.exp (a / c) / b)) := by
  let x0 : ℝ := Real.exp (a / c) / b
  let φ : ℝ → ℝ := fun t ↦ a * Real.log (Real.log (b * t)) - c * Real.log t
  have hφ_deriv : ∀ t ∈ Set.Ici x0,
      HasDerivAt φ ((a - c * Real.log (b * t)) / (t * Real.log (b * t))) t := by
    intro t ht
    have hbt_ge : Real.exp (a / c) ≤ b * t := (div_le_iff₀ hb).mp (Set.mem_Ici.mp ht) |>.trans_eq
      (mul_comm _ _)
    have hlog_ge : a / c ≤ Real.log (b * t) := by
      rw [← Real.log_exp (a / c)]
      exact Real.log_le_log (Real.exp_pos _) hbt_ge
    have hlog_pos : 0 < Real.log (b * t) := lt_of_lt_of_le (div_pos ha hc) hlog_ge
    have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (Real.exp_pos _) hb) ht
    have hd_bt : HasDerivAt (fun s ↦ b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
    have hd_log1 : HasDerivAt (fun s ↦ Real.log (b * s)) (1 / t) t := by
      have h1 := (Real.hasDerivAt_log (mul_pos hb ht_pos).ne').comp t hd_bt
      have hval : (b * t)⁻¹ * b = 1 / t := by
        have hb_ne : b ≠ 0 := hb.ne'
        have ht_ne : t ≠ 0 := ht_pos.ne'
        field_simp
      rwa [hval] at h1
    have hd_log2 : HasDerivAt (fun s ↦ a * Real.log (Real.log (b * s)))
        (a / (t * Real.log (b * t))) t := by
      have h2 := ((Real.hasDerivAt_log hlog_pos.ne').comp t hd_log1).const_mul a
      have hval : a * ((Real.log (b * t))⁻¹ * (1 / t)) = a / (t * Real.log (b * t)) := by ring
      rwa [hval] at h2
    have hd_c : HasDerivAt (fun s ↦ c * Real.log s) (c / t) t := by
      have h3 := (Real.hasDerivAt_log ht_pos.ne').const_mul c
      have hval : c * t⁻¹ = c / t := by ring
      rwa [hval] at h3
    have hsub := hd_log2.sub hd_c
    have hval : a / (t * Real.log (b * t)) - c / t =
        (a - c * Real.log (b * t)) / (t * Real.log (b * t)) := by
      rw [sub_div, mul_div_mul_right c t hlog_pos.ne']
    rwa [hval] at hsub
  have hanti : AntitoneOn φ (Set.Ici x0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x0)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Ici x0 := interior_subset ht
    rw [(hφ_deriv t ht_mem).deriv]
    have hbt_ge : Real.exp (a / c) ≤ b * t :=
      ((div_le_iff₀ hb).mp (Set.mem_Ici.mp ht_mem)).trans_eq (mul_comm _ _)
    have hlog_ge : a / c ≤ Real.log (b * t) := by
      rw [← Real.log_exp (a / c)]
      exact Real.log_le_log (Real.exp_pos _) hbt_ge
    have hnum : a - c * Real.log (b * t) ≤ 0 := by linarith [(div_le_iff₀ hc).mp hlog_ge]
    have hlog_pos : 0 < Real.log (b * t) := lt_of_lt_of_le (div_pos ha hc) hlog_ge
    have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (Real.exp_pos _) hb) ht_mem
    exact div_nonpos_of_nonpos_of_nonneg hnum (mul_pos ht_pos hlog_pos).le
  intro x hx y hy hxy
  have hexp_eq : ∀ t ∈ Set.Ici x0, (Real.log (b * t)) ^ a / t ^ c = Real.exp (φ t) :=
    fun t ht ↦ by
      have hbt_ge : Real.exp (a / c) ≤ b * t := (div_le_iff₀ hb).mp (Set.mem_Ici.mp ht) |>.trans_eq
        (mul_comm _ _)
      have hlog_ge : a / c ≤ Real.log (b * t) := by
        rw [← Real.log_exp (a / c)]
        exact Real.log_le_log (Real.exp_pos _) hbt_ge
      have hlog_pos : 0 < Real.log (b * t) := lt_of_lt_of_le (div_pos ha hc) hlog_ge
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (Real.exp_pos _) hb) ht
      dsimp [φ]
      rw [Real.exp_sub, mul_comm a, ← Real.rpow_def_of_pos hlog_pos,
        mul_comm c, ← Real.rpow_def_of_pos ht_pos]
  dsimp only
  rw [hexp_eq x hx, hexp_eq y hy]
  exact Real.exp_le_exp.mpr (hanti hx hy hxy)

/-! ### Refined unifying bound at `(C = 0.04, δ = 1/6, γ = 3, q = 5/3, p = 5/2)` -/

private lemma rpow_le_rat_of_pow_le {x y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k)
    (hpow : x ^ k ≤ y ^ k) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  exact absurd (pow_lt_pow_left₀ hlt hy hk.ne') (not_lt_of_ge hpow)

/-- Refined finite-horizon expected queue sum bound at `(C = 0.04, δ = 1/6, γ = 3, q = 5/3,
p = 5/2)` using geometric decay across phases instead of a logarithmic phase-count factor. -/
theorem sum_phasedQueue_unifying_refined_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε) (I : ℕ) :
    let b := stablePhase (4 / 100) (1 / 6) 3 ε
    (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) ≤
      65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 * (I : ℝ) / ((3 - 1) * ε) +
        (2 : ℝ) ^ ((4 : ℝ) / 3) * (phaseTimeSum b : ℝ) ^ 2 +
        (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 / ((3 - 1) * ε) *
          posPart ((∫ ω, (phasedQueue (4 / 100) (1 / 6) A C
              (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
            ∫ ω, (phasedQueue (4 / 100) (1 / 6) A C (I + 1) ω) ^ 2 ∂P) +
        (11000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((8 : ℝ) / 9) +
          13248000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((1 : ℝ) / 3)) /
          ε ^ ((10 : ℝ) / 3) := by
  intro b
  have hC0 : (0 : ℝ) < 4 / 100 := by norm_num
  have hC1 : (4 / 100 : ℝ) ≤ 1 := by norm_num
  have hδ1 : (1 / 6 : ℝ) < 1 / 2 := by norm_num
  have hγ : (1 : ℝ) < 3 := by norm_num
  have hq1 : (1 : ℝ) < 5 / 3 := by norm_num
  have hq2 : (5 / 3 : ℝ) < 2 := by norm_num
  have hpq : (1 : ℝ) / (5 / 2) + 1 / (5 / 3) = 1 := by norm_num
  have hp_sub : (2 : ℝ) / ((5 : ℝ) / 2 - 1) = 4 / 3 := by norm_num
  have hε_pos := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  have hε_le := slack_le_one hch hsl
  have hlog_nn : 0 ≤ Real.log (2 * (I : ℝ)) := by
    rcases Nat.eq_zero_or_pos I with rfl | hp
    · simp
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * I))
  have htail_nn : 0 ≤ (11000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
      (I : ℝ) ^ ((8 : ℝ) / 9) + 13248000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
      (I : ℝ) ^ ((1 : ℝ) / 3)) / ε ^ ((10 : ℝ) / 3) := by positivity
  have hpos_nn : 0 ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 / ((3 - 1) * ε) *
      posPart ((∫ ω, (phasedQueue (4 / 100) (1 / 6) A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
        ∫ ω, (phasedQueue (4 / 100) (1 / 6) A C (I + 1) ω) ^ 2 ∂P) := by
    have := posPart_nonneg ((∫ ω, (phasedQueue (4 / 100) (1 / 6) A C
      (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
      ∫ ω, (phasedQueue (4 / 100) (1 / 6) A C (I + 1) ω) ^ 2 ∂P)
    positivity
  have h1_nn : 0 ≤ 65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 * (I : ℝ) / ((3 - 1) * ε) := by positivity
  have h2_nn : 0 ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) * (phaseTimeSum b : ℝ) ^ 2 := by positivity
  by_cases hIb : I ≤ phaseTimeSum b
  · have hsum_le : (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) ≤
        (phaseTimeSum b : ℝ) ^ 2 := by
      calc (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P)
          ≤ ∑ _t ∈ Icc 1 I, (I : ℝ) := Finset.sum_le_sum fun t ht ↦ by
              refine (integral_mono (integrable_phasedQueue hch (4 / 100) (1 / 6)
                (mem_Icc.mp ht).1) (integrable_const (I : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
              have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate (4 / 100) (1 / 6) C)
                (C := C) (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
                (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (mem_Icc.mp ht).1 ω
              rw [← phasedQueue_def] at hq
              have : (t : ℝ) ≤ (I : ℝ) := by exact_mod_cast (mem_Icc.mp ht).2
              linarith
        _ = (I : ℝ) ^ 2 := by simp [sq]
        _ ≤ (phaseTimeSum b : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hIb) 2
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) :=
      Real.one_le_rpow one_le_two (by norm_num)
    have h2b : (phaseTimeSum b : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) * (phaseTimeSum b : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h2ge1
    linarith
  · push Not at hIb
    by_cases hI8 : I ≤ 8
    · have hsum_le : (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) ≤
          7 * (I : ℝ) := by
        calc (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P)
            ≤ ∑ _t ∈ Icc 1 I, (7 : ℝ) := Finset.sum_le_sum fun t ht ↦ by
                refine (integral_mono (integrable_phasedQueue hch (4 / 100) (1 / 6)
                  (mem_Icc.mp ht).1) (integrable_const (7 : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
                have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate (4 / 100) (1 / 6) C)
                  (C := C) (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
                  (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (mem_Icc.mp ht).1 ω
                rw [← phasedQueue_def] at hq
                have : (t : ℝ) ≤ 8 := by exact_mod_cast ((mem_Icc.mp ht).2.trans hI8)
                linarith
          _ = 7 * (I : ℝ) := by simp [mul_comm]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.one_le_rpow one_le_two (by norm_num)
      have hgam : 1 ≤ (3 : ℝ) / ((3 - 1) * ε) := by
        rw [one_le_div (by linarith)]
        linarith
      have h65 : 7 * (I : ℝ) ≤ 65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 * (I : ℝ) / ((3 - 1) * ε) := by
        have h1_le : (7 : ℝ) ≤ 65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * (3 / ((3 - 1) * ε)) := by
          nlinarith [mul_le_mul h2ge1 hgam zero_le_one (by positivity)]
        calc 7 * (I : ℝ) ≤ (65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * (3 / ((3 - 1) * ε))) * (I : ℝ) :=
              mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg _)
          _ = 65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 * (I : ℝ) / ((3 - 1) * ε) := by ring
      linarith
    · push Not at hI8
      have hI9 : 9 ≤ I := by omega
      have hI_gt : phaseTimeSum b + 1 ≤ I := by omega
      let aI := slotPhase I
      let U : ℝ := 6 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6) *
        (4 * (4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (2 * (I : ℝ)) ^ ((4 : ℝ) / 9) +
          10 * (2 * (I : ℝ)) ^ ((1 : ℝ) / 6))
      have hU0 : 0 ≤ U := by positivity
      have hT_le : (phaseLength aI : ℝ) ≤ 2 * (I : ℝ) := by
        exact_mod_cast phaseLength_slotPhase_le hI9
      have hU : (∑ l ∈ Icc b aI, (Real.log (phaseLength l : ℝ)) ^ ((5 : ℝ) / 3 / 2) *
          ((phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ^ ((5 : ℝ) / 3 / 2) *
            (phaseLength l : ℝ) ^ (1 - (5 : ℝ) / 3 / 2) / (1 - (5 : ℝ) / 3 / 2))) ≤ U := by
        have hterm : ∀ l ∈ Icc b aI,
            (Real.log (phaseLength l : ℝ)) ^ ((5 : ℝ) / 3 / 2) *
              ((phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ^ ((5 : ℝ) / 3 / 2) *
                (phaseLength l : ℝ) ^ (1 - (5 : ℝ) / 3 / 2) / (1 - (5 : ℝ) / 3 / 2)) ≤
            6 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6) *
              ((4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (phaseLength l : ℝ) ^ ((4 : ℝ) / 9) +
                (phaseLength l : ℝ) ^ ((1 : ℝ) / 6)) := fun l hl ↦ by
          have hla := (mem_Icc.mp hl).2
          have hTl : (phaseLength l : ℝ) ≤ 2 * (I : ℝ) :=
            (by exact_mod_cast phaseLength_mono hla :
              (phaseLength l : ℝ) ≤ phaseLength aI).trans hT_le
          have hTl_pos : (0 : ℝ) < phaseLength l := Nat.cast_pos.mpr (phaseLength_pos l)
          have hTl_ge1 : (1 : ℝ) ≤ phaseLength l := by exact_mod_cast phaseLength_pos l
          have hlog_le : Real.log (phaseLength l : ℝ) ≤ Real.log (2 * (I : ℝ)) :=
            Real.log_le_log hTl_pos hTl
          have hlog_p : (Real.log (phaseLength l : ℝ)) ^ ((5 : ℝ) / 6) ≤
              (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6) :=
            Real.rpow_le_rpow (Real.log_nonneg hTl_ge1) hlog_le (by norm_num)
          have hd_le : (phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ≤
              (4 / 100 : ℝ) * (phaseLength l : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
            rw [phaseMeshSize_def, show (1 : ℝ) / 2 - 1 / 6 = 1 / 3 by norm_num]
            exact (Nat.ceil_lt_add_one (by positivity)).le
          have hd_p : (phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ^ ((5 : ℝ) / 6) ≤
              (4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (phaseLength l : ℝ) ^ ((5 : ℝ) / 18) + 1 := by
            refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le (by norm_num)).trans ?_
            refine (add_rpow_le_rpow_add (by positivity) zero_le_one (by norm_num)
              (by norm_num)).trans_eq ?_
            rw [Real.one_rpow, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hTl_pos.le _),
              ← Real.rpow_mul hTl_pos.le]
            norm_num
          have hdT : (phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ^ ((5 : ℝ) / 6) *
              (phaseLength l : ℝ) ^ ((1 : ℝ) / 6) ≤
              (4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (phaseLength l : ℝ) ^ ((4 : ℝ) / 9) +
                (phaseLength l : ℝ) ^ ((1 : ℝ) / 6) := by
            have hmul := mul_le_mul_of_nonneg_right hd_p (Real.rpow_nonneg hTl_pos.le ((1 : ℝ) / 6))
            refine hmul.trans_eq ?_
            rw [add_mul, one_mul, mul_assoc, ← Real.rpow_add hTl_pos]
            norm_num
          have hnorm1 : (5 : ℝ) / 3 / 2 = 5 / 6 := by norm_num
          have hnorm2 : (1 : ℝ) - 5 / 6 = 1 / 6 := by norm_num
          rw [hnorm1, hnorm2, show ∀ x : ℝ, x / ((1 : ℝ) / 6) = x * 6 from fun x ↦ by ring]
          calc (Real.log (phaseLength l : ℝ)) ^ ((5 : ℝ) / 6) *
                ((phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ^ ((5 : ℝ) / 6) *
                  (phaseLength l : ℝ) ^ ((1 : ℝ) / 6) * 6)
              = 6 * (Real.log (phaseLength l : ℝ)) ^ ((5 : ℝ) / 6) *
                  ((phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ^ ((5 : ℝ) / 6) *
                    (phaseLength l : ℝ) ^ ((1 : ℝ) / 6)) := by ring
            _ ≤ 6 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6) *
                  ((4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (phaseLength l : ℝ) ^ ((4 : ℝ) / 9) +
                    (phaseLength l : ℝ) ^ ((1 : ℝ) / 6)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hlog_p (by norm_num)) hdT
                  (by positivity) (by positivity)
        have hr1 : 1 / (1 - (2 : ℝ) ^ (-((4 : ℝ) / 9))) ≤ 4 := by
          have h2le : (2 : ℝ) ^ (-((4 : ℝ) / 9)) ≤ 3 / 4 := by
            refine rpow_le_rat_of_pow_le (by norm_num) (k := 9) (by omega) ?_
            rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul zero_le_two]
            norm_num [Real.rpow_neg]
          rw [div_le_iff₀ (by linarith)]
          linarith
        have hr2 : 1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 6))) ≤ 10 := by
          have h2le : (2 : ℝ) ^ (-((1 : ℝ) / 6)) ≤ 9 / 10 := by
            refine rpow_le_rat_of_pow_le (by norm_num) (k := 6) (by omega) ?_
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul zero_le_two]
            norm_num [Real.rpow_neg]
          rw [div_le_iff₀ (by linarith)]
          linarith
        have hs1 : (∑ l ∈ Icc b aI, (phaseLength l : ℝ) ^ ((4 : ℝ) / 9)) ≤
            4 * (2 * (I : ℝ)) ^ ((4 : ℝ) / 9) := by
          refine (sum_phaseLength_rpow_le (by norm_num)).trans ?_
          exact mul_le_mul hr1 (Real.rpow_le_rpow (Nat.cast_nonneg _) hT_le (by norm_num))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
        have hs2 : (∑ l ∈ Icc b aI, (phaseLength l : ℝ) ^ ((1 : ℝ) / 6)) ≤
            10 * (2 * (I : ℝ)) ^ ((1 : ℝ) / 6) := by
          refine (sum_phaseLength_rpow_le (by norm_num)).trans ?_
          exact mul_le_mul hr2 (Real.rpow_le_rpow (Nat.cast_nonneg _) hT_le (by norm_num))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
        calc (∑ l ∈ Icc b aI, (Real.log (phaseLength l : ℝ)) ^ ((5 : ℝ) / 3 / 2) *
              ((phaseMeshSize (4 / 100) (1 / 6) l : ℝ) ^ ((5 : ℝ) / 3 / 2) *
                (phaseLength l : ℝ) ^ (1 - (5 : ℝ) / 3 / 2) / (1 - (5 : ℝ) / 3 / 2)))
            ≤ ∑ l ∈ Icc b aI, 6 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6) *
                ((4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (phaseLength l : ℝ) ^ ((4 : ℝ) / 9) +
                  (phaseLength l : ℝ) ^ ((1 : ℝ) / 6)) := Finset.sum_le_sum hterm
          _ = 6 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6) *
                ((4 / 100 : ℝ) ^ ((5 : ℝ) / 6) *
                  (∑ l ∈ Icc b aI, (phaseLength l : ℝ) ^ ((4 : ℝ) / 9)) +
                  (∑ l ∈ Icc b aI, (phaseLength l : ℝ) ^ ((1 : ℝ) / 6))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ 6 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6) *
                ((4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (4 * (2 * (I : ℝ)) ^ ((4 : ℝ) / 9)) +
                  10 * (2 * (I : ℝ)) ^ ((1 : ℝ) / 6)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity)) hs2) (by positivity)
          _ = U := by dsimp [U]; ring
      have hbase := sum_phasedQueue_of_bonus_sum_le hch hsl hC0 hC1 hδ1 hγ hq1 hq2 hpq
        hI_gt hI9 hU0 hU
      rw [hp_sub] at hbase
      have htail_bound :
          (2 : ℝ) ^ (2 * ((5 : ℝ) / 3)) * (3 : ℝ) ^ (2 * ((5 : ℝ) / 3)) *
              (7 - 2 * ((1 : ℝ) / 6)) ^ ((5 : ℝ) / 3) * U ^ 2 /
            ((3 - 1) ^ (2 * ((5 : ℝ) / 3)) * ε ^ (2 * ((5 : ℝ) / 3))) ≤
          (11000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((8 : ℝ) / 9) +
            13248000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((1 : ℝ) / 3)) /
              ε ^ ((10 : ℝ) / 3) := by
        have hI_nn : (0 : ℝ) ≤ I := Nat.cast_nonneg I
        have h320 : (3 : ℝ) ^ (2 * ((5 : ℝ) / 3)) * (7 - 2 * ((1 : ℝ) / 6)) ^ ((5 : ℝ) / 3) ≤
            920 := by
          have h1 : (3 : ℝ) ^ (2 * ((5 : ℝ) / 3)) * (7 - 2 * ((1 : ℝ) / 6)) ^ ((5 : ℝ) / 3) =
              (60 : ℝ) ^ ((5 : ℝ) / 3) := by
            rw [show (7 - 2 * ((1 : ℝ) / 6)) = 20 / 3 by norm_num,
              show 2 * ((5 : ℝ) / 3) = (5 : ℝ) / 3 + (5 : ℝ) / 3 by norm_num,
              Real.rpow_add (by norm_num : (0 : ℝ) < 3), mul_assoc,
              ← Real.mul_rpow (by norm_num) (by norm_num),
              show (3 : ℝ) * (20 / 3) = 20 by norm_num,
              ← Real.mul_rpow (by norm_num) (by norm_num),
              show (3 : ℝ) * 20 = 60 by norm_num]
          rw [h1]
          refine rpow_le_rat_of_pow_le (by norm_num) (k := 3) (by omega) ?_
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hC_pow : ((4 / 100 : ℝ) ^ ((5 : ℝ) / 6)) ^ 2 ≤ 1 / 200 := by
          rw [← Real.rpow_natCast ((4 / 100 : ℝ) ^ ((5 : ℝ) / 6)) 2, ← Real.rpow_mul (by norm_num),
            show ((5 : ℝ) / 6) * ((2 : ℕ) : ℝ) = 5 / 3 by norm_num]
          refine rpow_le_rat_of_pow_le (by norm_num) (k := 3) (by omega) ?_
          rw [← Real.rpow_natCast ((4 / 100 : ℝ) ^ ((5 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
            show ((5 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        have hU2 : U ^ 2 ≤ 72 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
            (16 * (1 / 200) * 2 * (I : ℝ) ^ ((8 : ℝ) / 9) + 100 * 2 * (I : ℝ) ^ ((1 : ℝ) / 3)) := by
          have hlog_sq : ((Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 6)) ^ 2 =
              (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_nn]; norm_num
          have hI1_sq : ((2 * (I : ℝ)) ^ ((4 : ℝ) / 9)) ^ 2 ≤ 2 * (I : ℝ) ^ ((8 : ℝ) / 9) := by
            rw [← Real.rpow_natCast ((2 * (I : ℝ)) ^ ((4 : ℝ) / 9)) 2,
              ← Real.rpow_mul (by positivity),
              show ((4 : ℝ) / 9) * ((2 : ℕ) : ℝ) = 8 / 9 by norm_num,
              Real.mul_rpow zero_le_two hI_nn]
            exact mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                (Real.rpow_one 2)) (by positivity)
          have hI2_sq : ((2 * (I : ℝ)) ^ ((1 : ℝ) / 6)) ^ 2 ≤ 2 * (I : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast ((2 * (I : ℝ)) ^ ((1 : ℝ) / 6)) 2,
              ← Real.rpow_mul (by positivity),
              show ((1 : ℝ) / 6) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num,
              Real.mul_rpow zero_le_two hI_nn]
            exact mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                (Real.rpow_one 2)) (by positivity)
          have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
            nlinarith [sq_nonneg (u - v)]
          dsimp [U]
          rw [mul_pow, mul_pow, hlog_sq]
          have hsum_sq := hsq2 (4 * (4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (2 * (I : ℝ)) ^ ((4 : ℝ) / 9))
            (10 * (2 * (I : ℝ)) ^ ((1 : ℝ) / 6))
          have ht1_sq : (4 * (4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (2 * (I : ℝ)) ^ ((4 : ℝ) / 9)) ^ 2 ≤
              16 * (1 / 200) * (2 * (I : ℝ) ^ ((8 : ℝ) / 9)) := by
            rw [mul_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hC_pow (by norm_num)) hI1_sq
              (by positivity) (by positivity)
          have ht2_sq : (10 * (2 * (I : ℝ)) ^ ((1 : ℝ) / 6)) ^ 2 ≤
              100 * (2 * (I : ℝ) ^ ((1 : ℝ) / 3)) := by
            rw [mul_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]
            exact mul_le_mul_of_nonneg_left hI2_sq (by norm_num)
          have hrhs :
              (4 * (4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (2 * (I : ℝ)) ^ ((4 : ℝ) / 9) +
                10 * (2 * (I : ℝ)) ^ ((1 : ℝ) / 6)) ^ 2 ≤
              2 * (16 * (1 / 200) * (2 * (I : ℝ) ^ ((8 : ℝ) / 9))) +
                2 * (100 * (2 * (I : ℝ) ^ ((1 : ℝ) / 3))) :=
            hsum_sq.trans (add_le_add (mul_le_mul_of_nonneg_left ht1_sq (by norm_num))
              (mul_le_mul_of_nonneg_left ht2_sq (by norm_num)))
          have hrhs2 :
              6 ^ 2 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
                (4 * (4 / 100 : ℝ) ^ ((5 : ℝ) / 6) * (2 * (I : ℝ)) ^ ((4 : ℝ) / 9) +
                  10 * (2 * (I : ℝ)) ^ ((1 : ℝ) / 6)) ^ 2 ≤
              36 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
                (2 * (16 * (1 / 200) * (2 * (I : ℝ) ^ ((8 : ℝ) / 9))) +
                  2 * (100 * (2 * (I : ℝ) ^ ((1 : ℝ) / 3)))) := by
            rw [show (6 : ℝ) ^ 2 = 36 by norm_num]
            exact mul_le_mul_of_nonneg_left hrhs (by positivity)
          exact hrhs2.trans_eq (by ring)
        have h2cancel :
            (2 : ℝ) ^ (2 * ((5 : ℝ) / 3)) / ((3 : ℝ) - 1) ^ (2 * ((5 : ℝ) / 3)) = 1 := by
          rw [show (3 : ℝ) - 1 = 2 by norm_num]
          exact div_self (Real.rpow_pos_of_pos two_pos _).ne'
        calc (2 : ℝ) ^ (2 * ((5 : ℝ) / 3)) * (3 : ℝ) ^ (2 * ((5 : ℝ) / 3)) *
              (7 - 2 * ((1 : ℝ) / 6)) ^ ((5 : ℝ) / 3) * U ^ 2 /
                ((3 - 1) ^ (2 * ((5 : ℝ) / 3)) * ε ^ (2 * ((5 : ℝ) / 3)))
            = ((2 : ℝ) ^ (2 * ((5 : ℝ) / 3)) / ((3 : ℝ) - 1) ^ (2 * ((5 : ℝ) / 3))) *
                ((3 : ℝ) ^ (2 * ((5 : ℝ) / 3)) * (7 - 2 * ((1 : ℝ) / 6)) ^ ((5 : ℝ) / 3)) *
                U ^ 2 / ε ^ ((10 : ℝ) / 3) := by
              rw [show 2 * ((5 : ℝ) / 3) = 10 / 3 by norm_num]; ring
          _ ≤ 920 * (72 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
                (16 * (1 / 200) * 2 * (I : ℝ) ^ ((8 : ℝ) / 9) +
                  100 * 2 * (I : ℝ) ^ ((1 : ℝ) / 3))) / ε ^ ((10 : ℝ) / 3) := by
              rw [h2cancel, one_mul]
              exact div_le_div_of_nonneg_right (mul_le_mul h320 hU2 (by positivity) (by positivity))
                (by positivity)
          _ ≤ (11000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((8 : ℝ) / 9) +
                13248000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((1 : ℝ) / 3)) /
                  ε ^ ((10 : ℝ) / 3) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have ha_nn : 0 ≤ (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
                  (I : ℝ) ^ ((8 : ℝ) / 9) := by positivity
              have hb_nn : 0 ≤ (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) *
                  (I : ℝ) ^ ((1 : ℝ) / 3) := by positivity
              linarith
      dsimp only [b] at hbase ⊢
      exact hbase.trans (add_le_add le_rfl htail_bound)

/-! ### Corollary 1 (`thm:main_thm`): concrete bounds for `C = 0.04, δ = 1/6` -/

/-- Corollary 1 (`thm:main_thm`), Part 1: uniform finite-horizon time-average expected queue bound
for Algorithm 1–2 with `C = 0.04` and `δ = 1/6` across all horizons `H ∈ ℕ`. -/
theorem phasedQueue_opt_time_avg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε) (H : ℕ) :
    (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) / (H : ℝ) ≤
      1 + 267 / ε + 16846843 / ε ^ 3 +
        2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) / ε ^ 3 := by
  have hε_pos := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  have hε_le := slack_le_one hch hsl
  have h1e : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le
  have hlog_e : 0 ≤ Real.log (1 / ε) := Real.log_nonneg h1e
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp only [Nat.cast_zero, div_zero]
    positivity
  by_cases hH_le : (H : ℝ) ≤ 16846843 / ε ^ 3
  · have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hsum_le : (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) ≤
        (H : ℝ) * (H : ℝ) := by
      calc (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P)
          ≤ ∑ _t ∈ Icc 1 H, (H : ℝ) := Finset.sum_le_sum fun t ht ↦ by
              refine (integral_mono (integrable_phasedQueue hch (4 / 100) (1 / 6)
                (mem_Icc.mp ht).1) (integrable_const (H : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
              have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate (4 / 100) (1 / 6) C)
                (C := C) (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
                (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (mem_Icc.mp ht).1 ω
              rw [← phasedQueue_def] at hq
              have : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast (mem_Icc.mp ht).2
              linarith
        _ = (H : ℝ) * (H : ℝ) := by simp
    have havg : (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) / (H : ℝ) ≤
        (H : ℝ) := by rwa [div_le_iff₀ hH_pos]
    have hnn1 : 0 ≤ 267 / ε := by positivity
    have hnn2 : 0 ≤ 2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) / ε ^ 3 := by positivity
    linarith
  · push Not at hH_le
    let A_c : ℝ := 65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 / ((3 - 1) * ε)
    let R : ℕ → ℝ := fun I ↦
      (11000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((8 : ℝ) / 9) +
        13248000 * (Real.log (2 * (I : ℝ))) ^ ((5 : ℝ) / 3) * (I : ℝ) ^ ((1 : ℝ) / 3)) /
          ε ^ ((10 : ℝ) / 3)
    have hR_nn : ∀ I, 0 ≤ R I := fun I ↦ by
      have hlog_nn : 0 ≤ Real.log (2 * (I : ℝ)) := by
        rcases Nat.eq_zero_or_pos I with rfl | hp
        · simp
        · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * I))
      dsimp [R]; positivity
    have hR_mono : ∀ ⦃I₁ I₂ : ℕ⦄, 1 ≤ I₁ → I₁ ≤ I₂ → R I₁ ≤ R I₂ := fun I₁ I₂ h1 h12 ↦ by
      have hlog1 : 0 ≤ Real.log (2 * (I₁ : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * I₁))
      have hI1_pos : (0 : ℝ) < I₁ := Nat.cast_pos.mpr h1
      have hle_r : (I₁ : ℝ) ≤ (I₂ : ℝ) := by exact_mod_cast h12
      have hlog_le : Real.log (2 * (I₁ : ℝ)) ≤ Real.log (2 * (I₂ : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog2_nn : 0 ≤ Real.log (2 * (I₂ : ℝ)) := hlog1.trans hlog_le
      have hLp : (Real.log (2 * (I₁ : ℝ))) ^ ((5 : ℝ) / 3) ≤
          (Real.log (2 * (I₂ : ℝ))) ^ ((5 : ℝ) / 3) :=
        Real.rpow_le_rpow hlog1 hlog_le (by norm_num)
      have hIp1 : (I₁ : ℝ) ^ ((8 : ℝ) / 9) ≤ (I₂ : ℝ) ^ ((8 : ℝ) / 9) :=
        Real.rpow_le_rpow hI1_pos.le hle_r (by norm_num)
      have hIp2 : (I₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (I₂ : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hI1_pos.le hle_r (by norm_num)
      dsimp [R]
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hLp (by norm_num)) hIp1
          (Real.rpow_nonneg hI1_pos.le _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hLp (by norm_num)) hIp2
          (Real.rpow_nonneg hI1_pos.le _) (by positivity))) (by positivity)
    have hUnif : ∀ I : ℕ, 1 ≤ I →
        let b := stablePhase (4 / 100) (1 / 6) 3 ε
        (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) ≤
          A_c * (I : ℝ) + (2 : ℝ) ^ ((2 : ℝ) / ((5 : ℝ) / 2 - 1)) * (phaseTimeSum b : ℝ) ^ 2 +
            (2 : ℝ) ^ ((2 : ℝ) / ((5 : ℝ) / 2 - 1)) * 3 / ((3 - 1) * ε) *
              posPart ((∫ ω, (phasedQueue (4 / 100) (1 / 6) A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
                ∫ ω, (phasedQueue (4 / 100) (1 / 6) A C (I + 1) ω) ^ 2 ∂P) +
            R I := fun I _ ↦ by
      have h := sum_phasedQueue_unifying_refined_le hch hsl I
      dsimp only at h ⊢
      have h2eq : (2 : ℝ) / ((5 : ℝ) / 2 - 1) = 4 / 3 := by norm_num
      rw [h2eq]
      dsimp only [A_c, R]
      rw [mul_div_right_comm (65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * 3) (I : ℝ) ((3 - 1) * ε)] at h
      linarith [h]
    have havg := phasedQueue_time_avg_of_unifying hch hsl (C_param := 4 / 100) (δ := 1 / 6)
      (γ := 3) (p := 5 / 2) (q := 5 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hH A_c (by positivity) R hR_nn hR_mono hUnif
    have h2_43 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 13 / 5 := by
      refine rpow_le_rat_of_pow_le (by norm_num) (k := 3) (by omega) ?_
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul zero_le_two]
      norm_num
    have hAc_le : A_c ≤ 267 / ε := by
      dsimp [A_c]
      calc 65 * (2 : ℝ) ^ ((4 : ℝ) / 3) * 3 / ((3 - 1) * ε)
          ≤ 65 * (13 / 5) * 3 / ((3 - 1) * ε) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = 2535 / 10 / ε := by ring
        _ ≤ 267 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
    have hBc_le : ((2 : ℝ) ^ (((5 : ℝ) / 2 + 1) / ((5 : ℝ) / 2 - 1)) + 2) *
          (3 : ℝ) ^ (2 / (1 - 2 * ((1 : ℝ) / 6))) /
        (ε ^ (2 / (1 - 2 * ((1 : ℝ) / 6))) * (4 / 100 : ℝ) ^ (2 / (1 - 2 * ((1 : ℝ) / 6)))) ≤
        3037500 / ε ^ 3 := by
      have he1 : ((5 : ℝ) / 2 + 1) / ((5 : ℝ) / 2 - 1) = 7 / 3 := by norm_num
      have he2 : (2 : ℝ) / (1 - 2 * ((1 : ℝ) / 6)) = 3 := by norm_num
      have h2_73 : (2 : ℝ) ^ ((7 : ℝ) / 3) ≤ 26 / 5 := by
        rw [show (7 : ℝ) / 3 = 4 / 3 + 1 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
        linarith
      simp only [he1, he2, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [mul_comm (ε ^ 3) ((4 / 100 : ℝ) ^ 3), ← div_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ((2 : ℝ) ^ ((7 : ℝ) / 3) + 2) * 3 ^ 3 / (4 / 100 : ℝ) ^ 3
          ≤ ((26 / 5 + 2) * 3 ^ 3) / (4 / 100 : ℝ) ^ 3 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            linarith
        _ = 3037500 := by norm_num
    let H₀ : ℝ := 16846843 / ε ^ 3
    have hH₀_pos : 0 < H₀ := by positivity
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hH_ge : H₀ ≤ (H : ℝ) := hH_le.le
    have hexp15 : Real.exp ((5 / 3 : ℝ) / (1 / 9)) / 2 ≤ H₀ := by
      have h15 : Real.exp ((5 / 3 : ℝ) / (1 / 9)) ≤ 3 ^ 15 := by
        rw [show (5 / 3 : ℝ) / (1 / 9) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 15
      have hε1_cub : (1 : ℝ) ≤ 1 / ε ^ 3 := (one_le_div (pow_pos hε_pos 3)).mpr
        (pow_le_one₀ hε_pos.le hε_le)
      calc Real.exp ((5 / 3 : ℝ) / (1 / 9)) / 2 ≤ 3 ^ 15 / 2 := by linarith
        _ ≤ 16846843 * 1 := by norm_num
        _ ≤ 16846843 * (1 / ε ^ 3) := by nlinarith
        _ = H₀ := by dsimp [H₀]; ring
    have hexp52 : Real.exp ((5 / 3 : ℝ) / (2 / 3)) / 2 ≤ H₀ := by
      have hle : Real.exp ((5 / 3 : ℝ) / (2 / 3)) ≤ Real.exp ((5 / 3 : ℝ) / (1 / 9)) :=
        Real.exp_le_exp.mpr (by norm_num)
      linarith
    have ha1 := antitoneOn_log_mul_rpow_div_rpow (a := 5 / 3) (b := 2) (c := 1 / 9)
      (by norm_num) two_pos (by norm_num) (Set.mem_Ici.mpr hexp15)
      (Set.mem_Ici.mpr (hexp15.trans hH_ge)) hH_ge
    have ha2 := antitoneOn_log_mul_rpow_div_rpow (a := 5 / 3) (b := 2) (c := 2 / 3)
      (by norm_num) two_pos (by norm_num) (Set.mem_Ici.mpr hexp52)
      (Set.mem_Ici.mpr (hexp52.trans hH_ge)) hH_ge
    have hL_bound : Real.log (2 * H₀) ≤ 18 + 3 * Real.log (1 / ε) := by
      have hexp_ge : 2 * (16846843 : ℝ) ≤ Real.exp 18 := by
        have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h18 : (27 / 10 : ℝ) ^ 18 ≤ Real.exp 18 := by
          rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h27 18
        linarith [show 2 * (16846843 : ℝ) ≤ (27 / 10 : ℝ) ^ 18 by norm_num]
      calc Real.log (2 * H₀)
          = Real.log (2 * 16846843) + Real.log ((1 / ε) ^ 3) := by
            rw [show 2 * H₀ = (2 * 16846843) * (1 / ε) ^ 3 by dsimp [H₀]; ring]
            exact Real.log_mul (by norm_num) (by positivity)
        _ ≤ Real.log (Real.exp 18) + 3 * Real.log (1 / ε) := by
            rw [Real.log_pow, Nat.cast_ofNat]
            exact add_le_add (Real.log_le_log (by norm_num) hexp_ge) le_rfl
        _ = 18 + 3 * Real.log (1 / ε) := by rw [Real.log_exp]
    have hlogH0_nn : 0 ≤ Real.log (2 * H₀) := Real.log_nonneg (by
      have h1e3 : 1 ≤ 1 / ε ^ 3 := (one_le_div (pow_pos hε_pos 3)).mpr (pow_le_one₀ hε_pos.le hε_le)
      rw [show 2 * H₀ = 2 * 16846843 * (1 / ε ^ 3) by dsimp [H₀]; ring]
      nlinarith)
    have hL_pow : (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) ≤
        2 * (125 + 7 * (Real.log (1 / ε)) ^ ((5 : ℝ) / 3)) := by
      have hp1 : (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) ≤
          (18 + 3 * Real.log (1 / ε)) ^ ((5 : ℝ) / 3) :=
        Real.rpow_le_rpow hlogH0_nn hL_bound (by norm_num)
      have hp2 := add_rpow_le_two_rpow_mul (u := 18) (v := 3 * Real.log (1 / ε)) (d := 5 / 3)
        (by norm_num) (by positivity) (by norm_num)
      have h2_23 : (2 : ℝ) ^ ((5 : ℝ) / 3 - 1) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one 2]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have h18_pow : (18 : ℝ) ^ ((5 : ℝ) / 3) ≤ 125 := by
        refine rpow_le_rat_of_pow_le (by norm_num) (k := 3) (by omega) ?_
        rw [← Real.rpow_natCast ((18 : ℝ) ^ ((5 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
          show ((5 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have h3_pow : (3 : ℝ) ^ ((5 : ℝ) / 3) ≤ 7 := by
        refine rpow_le_rat_of_pow_le (by norm_num) (k := 3) (by omega) ?_
        rw [← Real.rpow_natCast ((3 : ℝ) ^ ((5 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
          show ((5 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      calc (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3)
          ≤ (2 : ℝ) ^ ((5 : ℝ) / 3 - 1) *
              ((18 : ℝ) ^ ((5 : ℝ) / 3) + (3 * Real.log (1 / ε)) ^ ((5 : ℝ) / 3)) := hp1.trans hp2
        _ ≤ 2 * (125 + 7 * (Real.log (1 / ε)) ^ ((5 : ℝ) / 3)) := by
            rw [Real.mul_rpow (by norm_num) hlog_e]
            exact mul_le_mul h2_23 (add_le_add h18_pow (mul_le_mul_of_nonneg_right h3_pow
              (Real.rpow_nonneg hlog_e _))) (by positivity) zero_le_two
    have hH0_19 : (1 : ℝ) / H₀ ^ ((1 : ℝ) / 9) ≤ (1 / 6) * ε ^ ((1 : ℝ) / 3) := by
      have h16_19 : (6 : ℝ) ≤ (16846843 : ℝ) ^ ((1 : ℝ) / 9) := by
        refine rpow_le_rat_of_pow_le (by positivity) (k := 9) (by omega) ?_
        rw [← Real.rpow_natCast ((16846843 : ℝ) ^ ((1 : ℝ) / 9)) 9, ← Real.rpow_mul (by norm_num),
          show ((1 : ℝ) / 9) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        norm_num
      have hpow_eq : H₀ ^ ((1 : ℝ) / 9) = (16846843 : ℝ) ^ ((1 : ℝ) / 9) / ε ^ ((1 : ℝ) / 3) := by
        dsimp [H₀]
        rw [Real.div_rpow (by norm_num) (pow_nonneg hε_pos.le 3), ← Real.rpow_natCast ε 3,
          ← Real.rpow_mul hε_pos.le]
        norm_num
      rw [hpow_eq, one_div_div]
      calc ε ^ ((1 : ℝ) / 3) / (16846843 : ℝ) ^ ((1 : ℝ) / 9)
          ≤ ε ^ ((1 : ℝ) / 3) / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h16_19
        _ = (1 / 6) * ε ^ ((1 : ℝ) / 3) := by ring
    have hH0_23 : (1 : ℝ) / H₀ ^ ((2 : ℝ) / 3) ≤ (1 / 60000) * ε ^ 2 := by
      have h60_23 : (60000 : ℝ) ≤ (16846843 : ℝ) ^ ((2 : ℝ) / 3) := by
        refine rpow_le_rat_of_pow_le (by positivity) (k := 3) (by omega) ?_
        rw [← Real.rpow_natCast ((16846843 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
          show ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hpow_eq : H₀ ^ ((2 : ℝ) / 3) = (16846843 : ℝ) ^ ((2 : ℝ) / 3) / ε ^ 2 := by
        dsimp [H₀]
        rw [Real.div_rpow (by norm_num) (pow_nonneg hε_pos.le 3), ← Real.rpow_natCast ε 3,
          ← Real.rpow_mul hε_pos.le, show ((3 : ℕ) : ℝ) * (2 / 3) = 2 by norm_num, Real.rpow_two]
      rw [hpow_eq, one_div_div]
      calc ε ^ 2 / (16846843 : ℝ) ^ ((2 : ℝ) / 3)
          ≤ ε ^ 2 / 60000 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h60_23
        _ = (1 / 60000) * ε ^ 2 := by ring
    have hRH : R H / (H : ℝ) ≤
        2100 * (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) / ε ^ 3 := by
      have ht1_H : (H : ℝ) ^ ((8 : ℝ) / 9) / (H : ℝ) = 1 / (H : ℝ) ^ ((1 : ℝ) / 9) := by
        rw [div_eq_div_iff hH_pos.ne' (Real.rpow_pos_of_pos hH_pos _).ne', one_mul,
          ← Real.rpow_add hH_pos, show (8 : ℝ) / 9 + 1 / 9 = 1 by norm_num, Real.rpow_one]
      have ht2_H : (H : ℝ) ^ ((1 : ℝ) / 3) / (H : ℝ) = 1 / (H : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [div_eq_div_iff hH_pos.ne' (Real.rpow_pos_of_pos hH_pos _).ne', one_mul,
          ← Real.rpow_add hH_pos, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
      have hε_split : ε ^ ((10 : ℝ) / 3) = ε ^ 3 * ε ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε_pos]
        norm_num
      have hε_2_le : ε ^ 2 ≤ ε ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ε 2]
        exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le (by norm_num)
      have ha1' : (Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3) / (H : ℝ) ^ ((1 : ℝ) / 9) ≤
          (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * ((1 / 6) * ε ^ ((1 : ℝ) / 3)) := by
        calc (Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3) / (H : ℝ) ^ ((1 : ℝ) / 9)
            ≤ (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) / H₀ ^ ((1 : ℝ) / 9) := ha1
          _ = (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * (1 / H₀ ^ ((1 : ℝ) / 9)) := by ring
          _ ≤ (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * ((1 / 6) * ε ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hH0_19 (Real.rpow_nonneg hlogH0_nn _)
      have ha2' : (Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3) / (H : ℝ) ^ ((2 : ℝ) / 3) ≤
          (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * ((1 / 60000) * ε ^ ((1 : ℝ) / 3)) := by
        calc (Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3) / (H : ℝ) ^ ((2 : ℝ) / 3)
            ≤ (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) / H₀ ^ ((2 : ℝ) / 3) := ha2
          _ = (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * (1 / H₀ ^ ((2 : ℝ) / 3)) := by ring
          _ ≤ (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * ((1 / 60000) * ε ^ 2) :=
              mul_le_mul_of_nonneg_left hH0_23 (Real.rpow_nonneg hlogH0_nn _)
          _ ≤ (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * ((1 / 60000) * ε ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hε_2_le (by norm_num)) (Real.rpow_nonneg hlogH0_nn _)
      calc R H / (H : ℝ)
          = (11000 * ((Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3) / (H : ℝ) ^ ((1 : ℝ) / 9)) +
              13248000 * ((Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3) / (H : ℝ) ^ ((2 : ℝ) / 3))) /
                (ε ^ 3 * ε ^ ((1 : ℝ) / 3)) := by
            dsimp [R]
            rw [hε_split, div_div, mul_comm (ε ^ 3 * ε ^ ((1 : ℝ) / 3)) (H : ℝ), ← div_div]
            rw [add_div,
              mul_div_assoc (11000 * (Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3)), ht1_H,
              mul_div_assoc (13248000 * (Real.log (2 * (H : ℝ))) ^ ((5 : ℝ) / 3)), ht2_H]
            ring
        _ ≤ (11000 * ((Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) * ((1 / 6) * ε ^ ((1 : ℝ) / 3))) +
              13248000 * ((Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) *
                ((1 / 60000) * ε ^ ((1 : ℝ) / 3)))) / (ε ^ 3 * ε ^ ((1 : ℝ) / 3)) := by
            refine div_le_div_of_nonneg_right (add_le_add
              (mul_le_mul_of_nonneg_left ha1' (by norm_num))
              (mul_le_mul_of_nonneg_left ha2' (by norm_num))) (by positivity)
        _ = (11000 / 6 + 13248000 / 60000) * (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) / ε ^ 3 := by
            have hε13 : ε ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hε_pos _).ne'
            have hε3 : ε ^ 3 ≠ 0 := (pow_pos hε_pos 3).ne'
            field_simp
        _ ≤ 2100 * (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) / ε ^ 3 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hlogH0_nn _)
    have hL53 : 2100 * (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) ≤
        13809343 + 2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) := by
      have hstep : 2100 * (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) ≤
          525000 + 29400 * (Real.log (1 / ε)) ^ ((5 : ℝ) / 3) := by
        nlinarith [hL_pow]
      by_cases hL8 : Real.log (1 / ε) ≤ 8
      · have h1 : (Real.log (1 / ε)) ^ ((5 : ℝ) / 3) ≤ 32 := by
          calc (Real.log (1 / ε)) ^ ((5 : ℝ) / 3)
              ≤ (8 : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_le_rpow hlog_e hL8 (by norm_num)
            _ = 32 := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num,
                ← Real.rpow_mul zero_le_two,
                show ((3 : ℕ) : ℝ) * (5 / 3) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              norm_num
        have hnn : 0 ≤ 2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) := by positivity
        linarith
      · push Not at hL8
        have h8_inv : (8 : ℝ) ^ (-((11 : ℝ) / 6)) ≤ 1 / 45 := by
          have h1 : (8 : ℝ) ^ (-((11 : ℝ) / 6)) = 1 / (2 : ℝ) ^ ((11 : ℝ) / 2) := by
            rw [Real.rpow_neg (by norm_num), one_div, show (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) by
              norm_num, ← Real.rpow_mul zero_le_two,
              show ((3 : ℕ) : ℝ) * ((11 : ℝ) / 6) = 11 / 2 by norm_num]
          rw [h1, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
          refine rpow_le_rat_of_pow_le (by positivity) (k := 2) (by omega) ?_
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((11 : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
            show ((11 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        have hL_pow' : (Real.log (1 / ε)) ^ ((5 : ℝ) / 3) ≤
            (1 / 45) * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) := by
          have hdec : (Real.log (1 / ε)) ^ (-((11 : ℝ) / 6)) ≤ (8 : ℝ) ^ (-((11 : ℝ) / 6)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hL8.le (by norm_num)
          calc (Real.log (1 / ε)) ^ ((5 : ℝ) / 3)
              = (Real.log (1 / ε)) ^ (-((11 : ℝ) / 6)) * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) := by
                rw [← Real.rpow_add (by linarith)]
                congr 1; norm_num
            _ ≤ (1 / 45) * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right (hdec.trans h8_inv) (by positivity)
        have hmul : 29400 * (Real.log (1 / ε)) ^ ((5 : ℝ) / 3) ≤
            2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) := by
          calc 29400 * (Real.log (1 / ε)) ^ ((5 : ℝ) / 3)
              ≤ 29400 * ((1 / 45) * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hL_pow' (by norm_num)
            _ ≤ 2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hlog_e _)
        linarith
    have hRH' : R H / (H : ℝ) ≤
        13809343 / ε ^ 3 + 2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) / ε ^ 3 := by
      calc R H / (H : ℝ) ≤ 2100 * (Real.log (2 * H₀)) ^ ((5 : ℝ) / 3) / ε ^ 3 := hRH
        _ ≤ (13809343 + 2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2)) / ε ^ 3 :=
            div_le_div_of_nonneg_right hL53 (by positivity)
        _ = 13809343 / ε ^ 3 + 2675 * (Real.log (1 / ε)) ^ ((7 : ℝ) / 2) / ε ^ 3 := add_div ..
    have hadd_eps : 3037500 / ε ^ 3 + 13809343 / ε ^ 3 = 16846843 / ε ^ 3 := by
      rw [← add_div]
      norm_num
    linarith [havg, hAc_le, hBc_le, hRH', hadd_eps]

/-- Corollary 1 (`thm:main_thm`), Part 2: asymptotic `limsup` time-average expected queue bound
`130 / ε` for Algorithm 1–2 with `C = 0.04` and `δ = 1/6`. -/
theorem phasedQueue_opt_limsup_time_avg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε) :
    Filter.limsup (fun H : ℕ ↦
      (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue (4 / 100) (1 / 6) A C t ω ∂P) / (H : ℝ))
      Filter.atTop ≤ 130 / ε := by
  have h := phasedQueue_limsup_time_avg_le hch hsl (C_param := 4 / 100) (δ := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (65 : ℝ) * (2 : ℝ) ^ ((2 - 4 * ((1 : ℝ) / 6)) / (1 + 2 * ((1 : ℝ) / 6))) / ε =
      130 / ε := by
    rw [show (2 - 4 * ((1 : ℝ) / 6)) / (1 + 2 * ((1 : ℝ) / 6)) = (1 : ℝ) by norm_num,
      Real.rpow_one]
    ring
  rwa [heq] at h

end Papers.arxiv_2512_12016
