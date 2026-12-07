module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcello Guarro and Ricardo G. Sanfelice,
   "An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization",
   arXiv:2210.10185 (v1), https://arxiv.org/abs/2210.10185. Original paper copyright (c) 2022
   Marcello Guarro and Ricardo G. Sanfelice, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sender-Receiver Clock Synchronization Preliminaries and Problem Formulation

Lean 4 formalization of Section 2 of Marcello Guarro and Ricardo G. Sanfelice,
*An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization*
(`arXiv:2210.10185v1`, staged at `HySendRec_ClockSync.tex`,
compiled lines 449–689 with `conf` false and `HSLreport` true).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2210_10185`:

* `Papers.arxiv_2210_10185.affineClock`, `Papers.arxiv_2210_10185.affineClock_def`,
  `Papers.arxiv_2210_10185.affineClock_zero`,
  `Papers.arxiv_2210_10185.hasDerivAt_affineClock`: linear affine clock trajectories
  $\tau(t) = a t + \tau_0$ and their derivatives.
* `Papers.arxiv_2210_10185.IsExchangeRound`, `Papers.arxiv_2210_10185.isExchangeRound_def`,
  `Papers.arxiv_2210_10185.isExchangeRound_iff`, `Papers.arxiv_2210_10185.exchangeTime`,
  `Papers.arxiv_2210_10185.exchangeTime_zero`, `Papers.arxiv_2210_10185.exchangeTime_succ`,
  `Papers.arxiv_2210_10185.exchangeTime_succ_even`,
  `Papers.arxiv_2210_10185.exchangeTime_succ_odd`,
  `Papers.arxiv_2210_10185.exchangeTime_two_mul`,
  `Papers.arxiv_2210_10185.exchangeTime_two_mul_add_one`,
  `Papers.arxiv_2210_10185.isExchangeRound_exchangeTime`,
  `Papers.arxiv_2210_10185.exchangeTime_nonneg`,
  `Papers.arxiv_2210_10185.strictMono_exchangeTime`,
  `Papers.arxiv_2210_10185.tendsto_exchangeTime_atTop`:
  six-timestamp sender-receiver exchange rounds and the alternating $(c, d)$ schedule.
* `Papers.arxiv_2210_10185.offsetCorrection`,
  `Papers.arxiv_2210_10185.offsetCorrection_def`,
  `Papers.arxiv_2210_10185.offsetCorrection_affineClock`,
  `Papers.arxiv_2210_10185.timestamp_diff_eq_of_rate_eq`,
  `Papers.arxiv_2210_10185.offsetCorrection_eq_of_rate_eq`,
  `Papers.arxiv_2210_10185.offsetUpdate_erratum`,
  `Papers.arxiv_2210_10185.mismatchedRate_offset_example`,
  `Papers.arxiv_2210_10185.mismatchedRate_offset_exchangeTime`:
  two-way offset correction, exact cancellation under the repaired additive update when clock
  rates coincide, counterexample for the literal sign in the unadjusted subtraction update, and
  nonzero error witness under mismatched rates.
* `Papers.arxiv_2210_10185.rateCorrectionLiteral`,
  `Papers.arxiv_2210_10185.rateCorrectionLiteral_def`,
  `Papers.arxiv_2210_10185.rateCorrection`, `Papers.arxiv_2210_10185.rateCorrection_def`,
  `Papers.arxiv_2210_10185.rateCorrectionLiteral_affineClock`,
  `Papers.arxiv_2210_10185.rateCorrectionLiteral_erratum`,
  `Papers.arxiv_2210_10185.rateCorrection_eq`: adaptive clock-rate correction, erratum witness
  for the ungrouped formula, and exact rate-error proportionality for the parenthesized law.
* `Papers.arxiv_2210_10185.SolvesClockSyncProblem`,
  `Papers.arxiv_2210_10185.solvesClockSyncProblem_def`,
  `Papers.arxiv_2210_10185.solvesClockSyncProblem_iff`,
  `Papers.arxiv_2210_10185.solvesClockSyncProblem_id_add_exp`,
  `Papers.arxiv_2210_10185.solvesClockSyncProblem_affineClock_iff`,
  `Papers.arxiv_2210_10185.not_solvesClockSyncProblem_affineClock_of_ne`: asymptotic clock and
  rate synchronization objective, smooth nontrivial witness, and impossibility for mismatched
  constant affine clocks.

## Source correspondence

* Source: `HySendRec_ClockSync.tex` (lines 449–689,
  `\ifbool{conf}` false, `\ifbool{HSLreport}` true).
* Section 2.1:
  * `\eqref{eqn:clocks_dyn}`, `\eqref{eqn:timestamps}` — `affineClock`, `affineClock_zero`,
    `hasDerivAt_affineClock`.
  * Protocol `(P1)`–`(P6)`, `\eqref{eqn:t_bounds}`, `\eqref{eqn:delay_sym}` — `IsExchangeRound`,
    `exchangeTime`, `isExchangeRound_exchangeTime`, `strictMono_exchangeTime`,
    `tendsto_exchangeTime_atTop`.
  * `\eqref{eqn:twoway2}` — `offsetCorrection_affineClock`.
  * `\eqref{eqn:timestamp_eqn}`, `\eqref{eqn:timestamp_eqn2}` — `timestamp_diff_eq_of_rate_eq`.
  * `\eqref{eqn:offset_law1}` and offset-application step (lines 612–619) — `offsetCorrection`,
    `offsetCorrection_eq_of_rate_eq`, `offsetUpdate_erratum`.
* Section 2.2:
  * Mismatched-rate witness ($a_i = 1$, $a_k = 0.8$, $c = d = 0.5$) —
    `mismatchedRate_offset_example`, `mismatchedRate_offset_exchangeTime`.
* Section 2.3:
  * Problem 2.1 — `SolvesClockSyncProblem`,
    `solvesClockSyncProblem_id_add_exp`, `not_solvesClockSyncProblem_affineClock_of_ne`.
  * `\eqref{eqn:skew_law1}` and `\eqref{eqn:skew_law2}` — `rateCorrectionLiteral`,
    `rateCorrection`, `rateCorrectionLiteral_erratum`, `rateCorrection_eq`.

## Formalization Notes

* Statement discrepancy in `arXiv:2210.10185v1` (`HySendRec_ClockSync.tex`, lines 612–619):
  With $\tilde{o} := \tau_i(0) - \tau_k(0)$ and $K_{\tilde{o}} = \tilde{o}$ from
  `\eqref{eqn:offset_law1}`, lines 615–616 evaluate
  $\tau_i(t_{j+5}) - (\tau_k(t_{j+5}) - K_{\tilde{o}})$ as $a_i t_{j+5} - a_k t_{j+5} = 0$ when
  $a_k = a_i$. Algebraically, subtracting $\tilde{o} = \tau_i(0) - \tau_k(0)$ from $\tau_k$ yields
  $(a_i - a_k) t_{j+5} + 2(\tau_i(0) - \tau_k(0))$, which is nonzero whenever
  $\tau_i(0) \neq \tau_k(0)$ (`offsetUpdate_erratum`). Adding $K_{\tilde{o}}$ to $\tau_k$, i.e.
  $\tau_i(t_{j+5}) - (\tau_k(t_{j+5}) + K_{\tilde{o}})$, cancels the initial offset
  (`offsetCorrection_eq_of_rate_eq`); equivalently, Section 4 (`\eqref{eqn:offset_law2}`) flips
  the sign of $K_{\tilde{o}}$ so that $\tau_k - K_{\tilde{o}}$ adds $\tilde{o}$.
* Statement discrepancy in `arXiv:2210.10185v1` (`HySendRec_ClockSync.tex`, `\eqref{eqn:skew_law1}`
  at lines 658–660 and intermediate substitution at line 666): `\eqref{eqn:skew_law1}` writes
  $K_a = \mu (T_{j+4}^i - T_j^i - T_{j+5}^k - T_{j+1}^k)$ with `- T_{j+1}^k` instead of
  `+ T_{j+1}^k` (missing grouping parentheses around $(T_{j+5}^k - T_{j+1}^k)$, which are
  supplied in `\eqref{eqn:skew_law2}` in Section 4). Without those parentheses,
  `rateCorrectionLiteral` retains $-2 \mu (a_k t_{j+1} + \tau_k(0))$, failing to cancel
  $\tau_k(0)$ or vanish when $a_i = a_k$ (`rateCorrectionLiteral_affineClock`,
  `rateCorrectionLiteral_erratum`). Using the parenthesized form `rateCorrection` cancels
  $\tau_k(0)$ and yields $\mu (2c + 2d) (a_i - a_k)$ as in lines 667–668 (`rateCorrection_eq`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2210_10185

section AffineClock

/-- Linear affine clock trajectory $\tau(t) = a t + \tau_0$ with constant clock rate `a` and
initial offset `τ₀`. -/
def affineClock (a τ₀ t : ℝ) : ℝ :=
  a * t + τ₀

/-- Definitional expansion of `affineClock`. -/
theorem affineClock_def (a τ₀ t : ℝ) : affineClock a τ₀ t = a * t + τ₀ := rfl

/-- Initial value of an affine clock at `t = 0`. -/
@[simp]
theorem affineClock_zero (a τ₀ : ℝ) : affineClock a τ₀ 0 = τ₀ := by
  simp [affineClock_def]

/-- An affine clock with constant rate `a` has derivative `a` at every time `t`. -/
theorem hasDerivAt_affineClock (a τ₀ t : ℝ) : HasDerivAt (affineClock a τ₀) a t := by
  have h : HasDerivAt (fun s : ℝ ↦ a * s + τ₀) (a * 1) t :=
    ((hasDerivAt_id t).const_mul a).add_const τ₀
  rw [mul_one] at h
  exact h

end AffineClock

section ExchangeSchedule

/-- Six timestamps `(t₀, t₁, t₂, t₃, t₄, t₅)` form a sender-receiver exchange round with
residence delay `c` and symmetric propagation delay `d` when consecutive steps alternate
`d, c, d, c, d`. -/
def IsExchangeRound (c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ) : Prop :=
  t₁ - t₀ = d ∧ t₂ - t₁ = c ∧ t₃ - t₂ = d ∧ t₄ - t₃ = c ∧ t₅ - t₄ = d

/-- Definitional expansion of `IsExchangeRound`. -/
theorem isExchangeRound_def (c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ) :
    IsExchangeRound c d t₀ t₁ t₂ t₃ t₄ t₅ ↔
      t₁ - t₀ = d ∧ t₂ - t₁ = c ∧ t₃ - t₂ = d ∧ t₄ - t₃ = c ∧ t₅ - t₄ = d :=
  Iff.rfl

/-- Simp characterization of `IsExchangeRound` in terms of consecutive timestamp differences. -/
@[simp]
theorem isExchangeRound_iff (c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ) :
    IsExchangeRound c d t₀ t₁ t₂ t₃ t₄ t₅ ↔
      t₁ - t₀ = d ∧ t₂ - t₁ = c ∧ t₃ - t₂ = d ∧ t₄ - t₃ = c ∧ t₅ - t₄ = d :=
  Iff.rfl

/-- Alternating timestamp schedule starting at `exchangeTime c d 0 = 0`, stepping by `d` from odd
indices `≥ 1` and by `c` from even indices (including all even indices `≥ 2`). -/
def exchangeTime (c d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => exchangeTime c d n + if n % 2 = 0 then c else d

/-- Initial value of `exchangeTime` at index `0`. -/
@[simp]
theorem exchangeTime_zero (c d : ℝ) : exchangeTime c d 0 = 0 := rfl

/-- Step recurrence for `exchangeTime`. -/
theorem exchangeTime_succ (c d : ℝ) (n : ℕ) :
    exchangeTime c d (n + 1) = exchangeTime c d n + if n % 2 = 0 then c else d := rfl

/-- At every even index `2 * m`, `exchangeTime c d` advances by the residence delay `c`. -/
theorem exchangeTime_succ_even (c d : ℝ) (m : ℕ) :
    exchangeTime c d (2 * m + 1) - exchangeTime c d (2 * m) = c := by
  rw [exchangeTime_succ]
  split_ifs with h
  · ring
  · omega

/-- At every odd index `2 * m + 1`, `exchangeTime c d` advances by the propagation delay `d`. -/
theorem exchangeTime_succ_odd (c d : ℝ) (m : ℕ) :
    exchangeTime c d (2 * m + 2) - exchangeTime c d (2 * m + 1) = d := by
  rw [exchangeTime_succ]
  split_ifs with h
  · omega
  · ring

/-- Closed form of `exchangeTime` at even indices `2 * m`. -/
theorem exchangeTime_two_mul (c d : ℝ) (m : ℕ) :
    exchangeTime c d (2 * m) = (m : ℝ) * (c + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : exchangeTime c d (2 * m + 1) - exchangeTime c d (2 * m) = c :=
        exchangeTime_succ_even c d m
      have h2 : exchangeTime c d (2 * m + 2) - exchangeTime c d (2 * m + 1) = d :=
        exchangeTime_succ_odd c d m
      have hmul : exchangeTime c d (2 * (m + 1)) = exchangeTime c d (2 * m + 2) := rfl
      rw [hmul]
      push_cast
      linarith

/-- Closed form of `exchangeTime` at odd indices `2 * m + 1`. -/
theorem exchangeTime_two_mul_add_one (c d : ℝ) (m : ℕ) :
    exchangeTime c d (2 * m + 1) = (m : ℝ) * (c + d) + c := by
  have h1 := exchangeTime_succ_even c d m
  have h0 := exchangeTime_two_mul c d m
  linarith

/-- For every `m : ℕ`, six consecutive timestamps of `exchangeTime c d` starting at `2 * m + 1`
form an exchange round with parameters `c` and `d`. -/
theorem isExchangeRound_exchangeTime (c d : ℝ) (m : ℕ) :
    IsExchangeRound c d (exchangeTime c d (2 * m + 1)) (exchangeTime c d (2 * m + 2))
      (exchangeTime c d (2 * m + 3)) (exchangeTime c d (2 * m + 4))
      (exchangeTime c d (2 * m + 5)) (exchangeTime c d (2 * m + 6)) := by
  rw [isExchangeRound_iff]
  refine ⟨exchangeTime_succ_odd c d m, ?_, exchangeTime_succ_odd c d (m + 1), ?_,
    exchangeTime_succ_odd c d (m + 2)⟩
  · simpa [Nat.mul_add, Nat.add_assoc] using exchangeTime_succ_even c d (m + 1)
  · simpa [Nat.mul_add, Nat.add_assoc] using exchangeTime_succ_even c d (m + 2)

/-- Every value of `exchangeTime c d` is nonnegative when `0 ≤ c` and `0 ≤ d`. -/
theorem exchangeTime_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ exchangeTime c d n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [exchangeTime_succ]
      split_ifs <;> linarith

/-- When `0 < c` and `0 < d`, `exchangeTime c d` is strictly increasing. -/
theorem strictMono_exchangeTime {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    StrictMono (exchangeTime c d) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [exchangeTime_succ]
  split_ifs <;> linarith

/-- When `0 < c` and `0 < d`, `exchangeTime c d` is unbounded above. -/
theorem tendsto_exchangeTime_atTop {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Filter.Tendsto (exchangeTime c d) Filter.atTop Filter.atTop := by
  have hlower : ∀ n : ℕ, ((n / 2 : ℕ) : ℝ) * (c + d) ≤ exchangeTime c d n := by
    intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 2 * m / 2 = m := by omega
      rw [hm, exchangeTime_two_mul]
    · have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm, exchangeTime_two_mul_add_one]
      linarith
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) * (c + d))
      Filter.atTop Filter.atTop := by
    have hnat : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    exact (tendsto_natCast_atTop_atTop.comp hnat).atTop_mul_const (by linarith)
  exact Filter.tendsto_atTop_mono hlower hdiv

end ExchangeSchedule

section OffsetCorrection

/-- Two-way sender-receiver offset correction
`K_o := (1 / 2) * ((T0i - T1k) + (T3i - T2k))`. -/
def offsetCorrection (T0i T1k T2k T3i : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((T0i - T1k) + (T3i - T2k))

/-- Definitional expansion of `offsetCorrection`. -/
theorem offsetCorrection_def (T0i T1k T2k T3i : ℝ) :
    offsetCorrection T0i T1k T2k T3i = (1 / 2 : ℝ) * ((T0i - T1k) + (T3i - T2k)) :=
  rfl

/-- Exact two-way offset correction identity for affine clocks with arbitrary rates `aᵢ` and
`aₖ`. -/
theorem offsetCorrection_affineClock (aᵢ aₖ τᵢ₀ τₖ₀ t₀ t₁ t₂ t₃ : ℝ) :
    offsetCorrection (affineClock aᵢ τᵢ₀ t₀) (affineClock aₖ τₖ₀ t₁)
      (affineClock aₖ τₖ₀ t₂) (affineClock aᵢ τᵢ₀ t₃) =
      (τᵢ₀ - τₖ₀) + (1 / 2 : ℝ) * ((aᵢ * t₃ - aₖ * t₂) - (aₖ * t₁ - aᵢ * t₀)) := by
  rw [offsetCorrection_def, affineClock_def, affineClock_def, affineClock_def, affineClock_def]
  ring

/-- When both clocks have the same rate (`aₖ = aᵢ`) over an exchange round with propagation
delay `d`, the three pairwise timestamp differences evaluate to `-aᵢ * d + (τᵢ₀ - τₖ₀)`,
`aᵢ * d + (τᵢ₀ - τₖ₀)`, and `-aᵢ * d + (τᵢ₀ - τₖ₀)`. -/
theorem timestamp_diff_eq_of_rate_eq {aᵢ aₖ c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (τᵢ₀ τₖ₀ : ℝ)
    (ha : aₖ = aᵢ) (hround : IsExchangeRound c d t₀ t₁ t₂ t₃ t₄ t₅) :
    affineClock aᵢ τᵢ₀ t₀ - affineClock aₖ τₖ₀ t₁ = -aᵢ * d + (τᵢ₀ - τₖ₀) ∧
    affineClock aᵢ τᵢ₀ t₃ - affineClock aₖ τₖ₀ t₂ = aᵢ * d + (τᵢ₀ - τₖ₀) ∧
    affineClock aᵢ τᵢ₀ t₄ - affineClock aₖ τₖ₀ t₅ = -aᵢ * d + (τᵢ₀ - τₖ₀) := by
  rw [isExchangeRound_iff] at hround
  rcases hround with ⟨h01, _, h23, _, h45⟩
  simp only [affineClock_def, ha]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -aᵢ * h01
  · linear_combination aᵢ * h23
  · linear_combination -aᵢ * h45

/-- When clock rates are equal (`aₖ = aᵢ`) across an exchange round, `offsetCorrection` equals
the exact initial offset `τᵢ₀ - τₖ₀`, and adding it to `affineClock aₖ τₖ₀ t₅` eliminates the
clock error at `t₅`. -/
theorem offsetCorrection_eq_of_rate_eq {aᵢ aₖ c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (τᵢ₀ τₖ₀ : ℝ)
    (ha : aₖ = aᵢ) (hround : IsExchangeRound c d t₀ t₁ t₂ t₃ t₄ t₅) :
    offsetCorrection (affineClock aᵢ τᵢ₀ t₀) (affineClock aₖ τₖ₀ t₁)
      (affineClock aₖ τₖ₀ t₂) (affineClock aᵢ τᵢ₀ t₃) = τᵢ₀ - τₖ₀ ∧
    affineClock aᵢ τᵢ₀ t₅ - (affineClock aₖ τₖ₀ t₅ +
      offsetCorrection (affineClock aᵢ τᵢ₀ t₀) (affineClock aₖ τₖ₀ t₁)
        (affineClock aₖ τₖ₀ t₂) (affineClock aᵢ τᵢ₀ t₃)) = 0 := by
  rw [isExchangeRound_iff] at hround
  rcases hround with ⟨h01, _, h23, _, _⟩
  have hcorr :
      offsetCorrection (affineClock aᵢ τᵢ₀ t₀) (affineClock aₖ τₖ₀ t₁)
        (affineClock aₖ τₖ₀ t₂) (affineClock aᵢ τᵢ₀ t₃) = τᵢ₀ - τₖ₀ := by
    rw [offsetCorrection_affineClock, ha]
    linear_combination (1 / 2 : ℝ) * aᵢ * h23 - (1 / 2 : ℝ) * aᵢ * h01
  refine ⟨hcorr, ?_⟩
  rw [hcorr, affineClock_def, affineClock_def, ha]
  ring

/-- With `offsetCorrection` estimating `τᵢ₀ - τₖ₀`, subtracting `offsetCorrection` from the
receiver clock `τₖ` doubles the initial offset error to `2 * (τᵢ₀ - τₖ₀)` even when `aₖ = aᵢ`,
witnessed explicitly at `aᵢ = aₖ = 1`, `τᵢ₀ = 1`, `τₖ₀ = 0`, `c = d = 1 / 2`. -/
theorem offsetUpdate_erratum :
    (∀ {aᵢ aₖ c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (τᵢ₀ τₖ₀ : ℝ),
      aₖ = aᵢ → IsExchangeRound c d t₀ t₁ t₂ t₃ t₄ t₅ →
      affineClock aᵢ τᵢ₀ t₅ - (affineClock aₖ τₖ₀ t₅ -
        offsetCorrection (affineClock aᵢ τᵢ₀ t₀) (affineClock aₖ τₖ₀ t₁)
          (affineClock aₖ τₖ₀ t₂) (affineClock aᵢ τᵢ₀ t₃)) = 2 * (τᵢ₀ - τₖ₀)) ∧
    let t := exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ)
    IsExchangeRound (1 / 2 : ℝ) (1 / 2 : ℝ) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) ∧
    affineClock 1 1 (t 6) - (affineClock 1 0 (t 6) -
      offsetCorrection (affineClock 1 1 (t 1)) (affineClock 1 0 (t 2))
        (affineClock 1 0 (t 3)) (affineClock 1 1 (t 4))) ≠ 0 := by
  have hgen :
      ∀ {aᵢ aₖ c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (τᵢ₀ τₖ₀ : ℝ),
        aₖ = aᵢ → IsExchangeRound c d t₀ t₁ t₂ t₃ t₄ t₅ →
        affineClock aᵢ τᵢ₀ t₅ - (affineClock aₖ τₖ₀ t₅ -
          offsetCorrection (affineClock aᵢ τᵢ₀ t₀) (affineClock aₖ τₖ₀ t₁)
            (affineClock aₖ τₖ₀ t₂) (affineClock aᵢ τᵢ₀ t₃)) = 2 * (τᵢ₀ - τₖ₀) := by
    intro aᵢ aₖ c d t₀ t₁ t₂ t₃ t₄ t₅ τᵢ₀ τₖ₀ ha hround
    have hcorr := (offsetCorrection_eq_of_rate_eq τᵢ₀ τₖ₀ ha hround).1
    rw [hcorr, affineClock_def, affineClock_def, ha]
    ring
  refine ⟨hgen, ?_⟩
  intro t
  have hround := isExchangeRound_exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ) 0
  refine ⟨hround, ?_⟩
  rw [hgen (aᵢ := 1) (aₖ := 1) 1 0 rfl hround]
  norm_num

/-- With mismatched clock rates `aᵢ = 1`, `aₖ = 4 / 5` and delays `c = d = 1 / 2`, over any
exchange round starting at `0 ≤ t₀`, the two-way offset estimate differs from `τᵢ₀ - τₖ₀`, and
applying the additive offset correction leaves a nonzero clock error at `t₅`. -/
theorem mismatchedRate_offset_example {t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (τᵢ₀ τₖ₀ : ℝ)
    (ht₀ : 0 ≤ t₀) (hround : IsExchangeRound (1 / 2 : ℝ) (1 / 2 : ℝ) t₀ t₁ t₂ t₃ t₄ t₅) :
    offsetCorrection (affineClock 1 τᵢ₀ t₀) (affineClock (4 / 5 : ℝ) τₖ₀ t₁)
      (affineClock (4 / 5 : ℝ) τₖ₀ t₂) (affineClock 1 τᵢ₀ t₃) ≠ τᵢ₀ - τₖ₀ ∧
    affineClock 1 τᵢ₀ t₅ - (affineClock (4 / 5 : ℝ) τₖ₀ t₅ +
      offsetCorrection (affineClock 1 τᵢ₀ t₀) (affineClock (4 / 5 : ℝ) τₖ₀ t₁)
        (affineClock (4 / 5 : ℝ) τₖ₀ t₂) (affineClock 1 τᵢ₀ t₃)) ≠ 0 := by
  rw [isExchangeRound_iff] at hround
  rcases hround with ⟨h01, h12, h23, h34, h45⟩
  have ht1 : t₁ = t₀ + 1 / 2 := by linarith
  have ht2 : t₂ = t₀ + 1 := by linarith
  have ht3 : t₃ = t₀ + 3 / 2 := by linarith
  have ht5 : t₅ = t₀ + 5 / 2 := by linarith
  have hcorr :
      offsetCorrection (affineClock 1 τᵢ₀ t₀) (affineClock (4 / 5 : ℝ) τₖ₀ t₁)
        (affineClock (4 / 5 : ℝ) τₖ₀ t₂) (affineClock 1 τᵢ₀ t₃) =
        (τᵢ₀ - τₖ₀) + (t₀ / 5 + 3 / 20) := by
    rw [offsetCorrection_affineClock, ht1, ht2, ht3]
    ring
  refine ⟨?_, ?_⟩
  · rw [hcorr]
    intro heq
    linarith
  · rw [hcorr, affineClock_def, affineClock_def, ht5]
    intro heq
    linarith

/-- Specialization of `mismatchedRate_offset_example` to every round `2 * m + 1` of the
canonical alternating schedule `exchangeTime (1 / 2) (1 / 2)`. -/
theorem mismatchedRate_offset_exchangeTime (τᵢ₀ τₖ₀ : ℝ) (m : ℕ) :
    let t := exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ)
    offsetCorrection (affineClock 1 τᵢ₀ (t (2 * m + 1)))
      (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 2)))
      (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 3)))
      (affineClock 1 τᵢ₀ (t (2 * m + 4))) ≠ τᵢ₀ - τₖ₀ ∧
    affineClock 1 τᵢ₀ (t (2 * m + 6)) - (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 6)) +
      offsetCorrection (affineClock 1 τᵢ₀ (t (2 * m + 1)))
        (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 2)))
        (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 3)))
        (affineClock 1 τᵢ₀ (t (2 * m + 4)))) ≠ 0 :=
  mismatchedRate_offset_example τᵢ₀ τₖ₀
    (exchangeTime_nonneg (by norm_num) (by norm_num) (2 * m + 1))
    (isExchangeRound_exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ) m)

end OffsetCorrection

section RateCorrection

/-- Literal ungrouped rate-correction formula `μ * (T4i - T0i - T5k - T1k)`. -/
def rateCorrectionLiteral (μ T0i T4i T1k T5k : ℝ) : ℝ :=
  μ * (T4i - T0i - T5k - T1k)

/-- Definitional expansion of `rateCorrectionLiteral`. -/
theorem rateCorrectionLiteral_def (μ T0i T4i T1k T5k : ℝ) :
    rateCorrectionLiteral μ T0i T4i T1k T5k = μ * (T4i - T0i - T5k - T1k) := rfl

/-- Parenthesized adaptive clock-rate correction law `μ * ((T4i - T0i) - (T5k - T1k))`. -/
def rateCorrection (μ T0i T4i T1k T5k : ℝ) : ℝ :=
  μ * ((T4i - T0i) - (T5k - T1k))

/-- Definitional expansion of `rateCorrection`. -/
theorem rateCorrection_def (μ T0i T4i T1k T5k : ℝ) :
    rateCorrection μ T0i T4i T1k T5k = μ * ((T4i - T0i) - (T5k - T1k)) := rfl

/-- Exact discrepancy between the literal ungrouped formula `rateCorrectionLiteral` and the
parenthesized formula `rateCorrection` on affine clock timestamps. -/
theorem rateCorrectionLiteral_affineClock (μ aᵢ aₖ τᵢ₀ τₖ₀ t₀ t₁ t₄ t₅ : ℝ) :
    rateCorrectionLiteral μ (affineClock aᵢ τᵢ₀ t₀) (affineClock aᵢ τᵢ₀ t₄)
      (affineClock aₖ τₖ₀ t₁) (affineClock aₖ τₖ₀ t₅) =
      rateCorrection μ (affineClock aᵢ τᵢ₀ t₀) (affineClock aᵢ τᵢ₀ t₄)
        (affineClock aₖ τₖ₀ t₁) (affineClock aₖ τₖ₀ t₅) - 2 * μ * (aₖ * t₁ + τₖ₀) := by
  rw [rateCorrectionLiteral_def, rateCorrection_def, affineClock_def, affineClock_def,
    affineClock_def, affineClock_def]
  ring

/-- Counterexample witnessing that `rateCorrectionLiteral` fails to cancel `τₖ₀` and produces
a nonzero update even when `aᵢ = aₖ = 1`, with `μ = 1 / 2`, `c = d = 1 / 2`, `τᵢ₀ = 0`, and
`τₖ₀ = 1` over the first round of `exchangeTime (1 / 2) (1 / 2)`. -/
theorem rateCorrectionLiteral_erratum :
    let t := exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ)
    IsExchangeRound (1 / 2 : ℝ) (1 / 2 : ℝ) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) ∧
    rateCorrectionLiteral (1 / 2 : ℝ) (affineClock 1 0 (t 1)) (affineClock 1 0 (t 5))
      (affineClock 1 1 (t 2)) (affineClock 1 1 (t 6)) ≠ 0 ∧
    rateCorrectionLiteral (1 / 2 : ℝ) (affineClock 1 0 (t 1)) (affineClock 1 0 (t 5))
      (affineClock 1 1 (t 2)) (affineClock 1 1 (t 6)) ≠
    rateCorrectionLiteral (1 / 2 : ℝ) (affineClock 1 0 (t 1)) (affineClock 1 0 (t 5))
      (affineClock 1 0 (t 2)) (affineClock 1 0 (t 6)) := by
  intro t
  have hround : IsExchangeRound (1 / 2 : ℝ) (1 / 2 : ℝ) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) :=
    isExchangeRound_exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ) 0
  have ht1 : t 1 = 1 / 2 := by
    rw [show t 1 = exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ) (2 * 0 + 1) from rfl,
      exchangeTime_two_mul_add_one]
    norm_num
  have ht2 : t 2 = 1 := by
    rw [show t 2 = exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ) (2 * 1) from rfl,
      exchangeTime_two_mul]
    norm_num
  have ht5 : t 5 = 5 / 2 := by
    rw [show t 5 = exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ) (2 * 2 + 1) from rfl,
      exchangeTime_two_mul_add_one]
    norm_num
  have ht6 : t 6 = 3 := by
    rw [show t 6 = exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ) (2 * 3) from rfl,
      exchangeTime_two_mul]
    norm_num
  refine ⟨hround, ?_, ?_⟩
  · simp only [rateCorrectionLiteral_def, affineClock_def, ht1, ht2, ht5, ht6]
    norm_num
  · simp only [rateCorrectionLiteral_def, affineClock_def, ht1, ht2, ht5, ht6]
    norm_num

/-- Across any exchange round with parameters `c` and `d`, the parenthesized clock-rate
correction equals `μ * (2 * c + 2 * d) * (aᵢ - aₖ)`, yielding the updated clock rate
`aₖ + μ * (2 * c + 2 * d) * (aᵢ - aₖ)`. -/
theorem rateCorrection_eq {c d t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (μ aᵢ aₖ τᵢ₀ τₖ₀ : ℝ)
    (hround : IsExchangeRound c d t₀ t₁ t₂ t₃ t₄ t₅) :
    rateCorrection μ (affineClock aᵢ τᵢ₀ t₀) (affineClock aᵢ τᵢ₀ t₄)
      (affineClock aₖ τₖ₀ t₁) (affineClock aₖ τₖ₀ t₅) = μ * (2 * c + 2 * d) * (aᵢ - aₖ) ∧
    aₖ + rateCorrection μ (affineClock aᵢ τᵢ₀ t₀) (affineClock aᵢ τᵢ₀ t₄)
      (affineClock aₖ τₖ₀ t₁) (affineClock aₖ τₖ₀ t₅) =
      aₖ + μ * (2 * c + 2 * d) * (aᵢ - aₖ) := by
  rw [isExchangeRound_iff] at hround
  rcases hround with ⟨h01, h12, h23, h34, h45⟩
  have hval :
      rateCorrection μ (affineClock aᵢ τᵢ₀ t₀) (affineClock aᵢ τᵢ₀ t₄)
        (affineClock aₖ τₖ₀ t₁) (affineClock aₖ τₖ₀ t₅) =
        μ * (2 * c + 2 * d) * (aᵢ - aₖ) := by
    rw [rateCorrection_def, affineClock_def, affineClock_def, affineClock_def, affineClock_def]
    linear_combination μ * aᵢ * (h01 + h12 + h23 + h34) - μ * aₖ * (h12 + h23 + h34 + h45)
  refine ⟨hval, ?_⟩
  rw [hval]

end RateCorrection

section ProblemFormulation

/-- Clock and rate synchronization objective for a pair of real-valued clock trajectories
`τᵢ, τₖ : ℝ → ℝ`: both the clock difference `|τᵢ t - τₖ t|` and the difference of their
everywhere-defined derivatives `|aᵢ t - aₖ t|` converge to `0` as `t → ∞`. -/
def SolvesClockSyncProblem (τᵢ τₖ : ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun t ↦ |τᵢ t - τₖ t|) Filter.atTop (nhds 0) ∧
    ∃ aᵢ aₖ : ℝ → ℝ,
      (∀ t, HasDerivAt τᵢ (aᵢ t) t) ∧
      (∀ t, HasDerivAt τₖ (aₖ t) t) ∧
      Filter.Tendsto (fun t ↦ |aᵢ t - aₖ t|) Filter.atTop (nhds 0)

/-- Definitional expansion of `SolvesClockSyncProblem`. -/
theorem solvesClockSyncProblem_def (τᵢ τₖ : ℝ → ℝ) :
    SolvesClockSyncProblem τᵢ τₖ ↔
      Filter.Tendsto (fun t ↦ |τᵢ t - τₖ t|) Filter.atTop (nhds 0) ∧
        ∃ aᵢ aₖ : ℝ → ℝ,
          (∀ t, HasDerivAt τᵢ (aᵢ t) t) ∧
          (∀ t, HasDerivAt τₖ (aₖ t) t) ∧
          Filter.Tendsto (fun t ↦ |aᵢ t - aₖ t|) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Simp characterization of `SolvesClockSyncProblem`. -/
@[simp]
theorem solvesClockSyncProblem_iff (τᵢ τₖ : ℝ → ℝ) :
    SolvesClockSyncProblem τᵢ τₖ ↔
      Filter.Tendsto (fun t ↦ |τᵢ t - τₖ t|) Filter.atTop (nhds 0) ∧
        ∃ aᵢ aₖ : ℝ → ℝ,
          (∀ t, HasDerivAt τᵢ (aᵢ t) t) ∧
          (∀ t, HasDerivAt τₖ (aₖ t) t) ∧
          Filter.Tendsto (fun t ↦ |aᵢ t - aₖ t|) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Nontrivial smooth witness for `SolvesClockSyncProblem`: `τᵢ = id` and
`τₖ(t) = t + exp (-t)` have exponentially decaying clock and rate errors. -/
theorem solvesClockSyncProblem_id_add_exp :
    SolvesClockSyncProblem id (fun t : ℝ ↦ t + Real.exp (-t)) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  rw [solvesClockSyncProblem_iff]
  refine ⟨?_, fun _ ↦ 1, fun t ↦ 1 - Real.exp (-t), hasDerivAt_id, ?_, ?_⟩
  · refine hexp.congr fun t ↦ ?_
    change Real.exp (-t) = |t - (t + Real.exp (-t))|
    rw [show t - (t + Real.exp (-t)) = -Real.exp (-t) by ring, abs_neg,
      abs_of_pos (Real.exp_pos _)]
  · intro t
    have hderiv : HasDerivAt (fun s : ℝ ↦ s + Real.exp (-s)) (1 + Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).add ((hasDerivAt_neg t).exp)
    simpa [sub_eq_add_neg, mul_neg, mul_one] using hderiv
  · refine hexp.congr fun t ↦ ?_
    rw [show (1 : ℝ) - (1 - Real.exp (-t)) = Real.exp (-t) by ring,
      abs_of_pos (Real.exp_pos _)]

/-- A pair of constant affine clocks solves the synchronization problem if and only if both their
rates and their initial offsets coincide. -/
theorem solvesClockSyncProblem_affineClock_iff (aᵢ aₖ τᵢ₀ τₖ₀ : ℝ) :
    SolvesClockSyncProblem (affineClock aᵢ τᵢ₀) (affineClock aₖ τₖ₀) ↔
      aᵢ = aₖ ∧ τᵢ₀ = τₖ₀ := by
  constructor
  · intro h
    rw [solvesClockSyncProblem_iff] at h
    rcases h with ⟨hclk, fᵢ, fₖ, hfᵢ, hfₖ, hrate⟩
    have hrate_const : (fun t : ℝ ↦ |fᵢ t - fₖ t|) = fun _ ↦ |aᵢ - aₖ| := by
      funext t
      rw [(hfᵢ t).unique (hasDerivAt_affineClock aᵢ τᵢ₀ t),
        (hfₖ t).unique (hasDerivAt_affineClock aₖ τₖ₀ t)]
    rw [hrate_const, tendsto_const_nhds_iff] at hrate
    have ha : aᵢ = aₖ := sub_eq_zero.mp (abs_eq_zero.mp hrate)
    have hclk_const :
        (fun t : ℝ ↦ |affineClock aᵢ τᵢ₀ t - affineClock aₖ τₖ₀ t|) = fun _ ↦ |τᵢ₀ - τₖ₀| := by
      funext t
      rw [affineClock_def, affineClock_def, ha]
      ring_nf
    rw [hclk_const, tendsto_const_nhds_iff] at hclk
    exact ⟨ha, sub_eq_zero.mp (abs_eq_zero.mp hclk)⟩
  · rintro ⟨rfl, rfl⟩
    rw [solvesClockSyncProblem_iff]
    refine ⟨?_, fun _ ↦ aᵢ, fun _ ↦ aᵢ,
      hasDerivAt_affineClock aᵢ τᵢ₀, hasDerivAt_affineClock aᵢ τᵢ₀, ?_⟩
    · simp only [sub_self, abs_zero, tendsto_const_nhds_iff]
    · simp only [sub_self, abs_zero, tendsto_const_nhds_iff]

/-- Mismatched constant affine clocks (`aᵢ ≠ aₖ`) fail the clock synchronization objective. -/
theorem not_solvesClockSyncProblem_affineClock_of_ne {aᵢ aₖ : ℝ} (τᵢ₀ τₖ₀ : ℝ)
    (ha : aᵢ ≠ aₖ) :
    ¬ SolvesClockSyncProblem (affineClock aᵢ τᵢ₀) (affineClock aₖ τₖ₀) := by
  intro h
  exact ha ((solvesClockSyncProblem_affineClock_iff aᵢ aₖ τᵢ₀ τₖ₀).mp h).1

end ProblemFormulation

end Papers.arxiv_2210_10185
