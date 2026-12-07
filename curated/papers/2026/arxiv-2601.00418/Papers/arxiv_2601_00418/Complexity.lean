module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, Sahaj Raj Malla, "Secure,
   Verifiable, and Scalable Multi-Client Data Sharing via Consensus-Based Privacy-Preserving
   Data Distribution", arXiv:2601.00418, https://arxiv.org/abs/2601.00418. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Complexity Analysis of CPPDD (Section 5.5)

Formalizes the exact operation, storage, and communication counts and asymptotic complexity
bounds stated in Section 5.5 (`main.tex:438-444`) of Panth and Malla (`arXiv:2601.00418`),
together with an exact count distinguishing the linear relay chain (`§4.2.1`, `§5.5`) from the
from-`L_C` re-execution loop in Algorithm 2 (`main.tex:291-295`).

## Main definitions

- `Papers.arxiv_2601_00418.coordinatorFieldOps`:
  coordinator field operation count (`Obfuscate` + `Encrypt` = `5 · N · D`)
- `Papers.arxiv_2601_00418.clientRelayFieldOps`, `totalRelayFieldOps`:
  per-client (`4 · D`) and total (`4 · N · D`) field operations in the sequential relay chain
- `Papers.arxiv_2601_00418.algorithm2FromLCDecryptOps`:
  total decryption field operations when each client `i` re-runs layers `1..i` from `L_C`
  (`∑_{i=0}^{N-1} (i + 1) · D = N(N + 1)/2 · D`)
- `Papers.arxiv_2601_00418.clientStorageFieldElements`:
  per-client field-element storage count (`4 · D + 1` elements)
- `Papers.arxiv_2601_00418.communicationBits`:
  total protocol bit communication across `N` clients over `𝔽_p^D`

## Main results

- `Papers.arxiv_2601_00418.coordinatorFieldOps_isBigO`: `O(N · D)`
- `Papers.arxiv_2601_00418.clientRelayFieldOps_isBigO`: `O(D)`
- `Papers.arxiv_2601_00418.totalRelayFieldOps_isBigO`: `O(N · D)`
- `Papers.arxiv_2601_00418.clientStorageFieldElements_isBigO`: `O(D)`
- `Papers.arxiv_2601_00418.communicationBits_isBigO`: `O(N · D · log p)` for `p ≥ 2`
- `Papers.arxiv_2601_00418.algorithm2FromLCDecryptOps_eq`:
  exact closed form `N * (N + 1) / 2 * D`, showing quadratic `N` scaling when re-executing
  from `L_C` rather than relaying `L^(i-1)`
-/

public section

namespace Papers.arxiv_2601_00418

open Asymptotics Filter

/-! ### Exact Phase Operation, Storage, and Communication Counts -/

/-- Coordinator field operations during `Obfuscate` (`2 · N · D` for `λ_i · D_i + r_i`) and
`Encrypt` (`N · D` initial additions, `N · D` inverse-layer operations, and `N · D` coordinate
sums for step checksums) (`main.tex:220-258, 440`). -/
def coordinatorFieldOps (N D : ℕ) : ℕ :=
  2 * N * D + (N * D + N * D + N * D)

/-- Exact simplified count of coordinator field operations: `5 · N · D`. -/
theorem coordinatorFieldOps_eq (N D : ℕ) : coordinatorFieldOps N D = 5 * (N * D) := by
  unfold coordinatorFieldOps
  ring

/-- Per-client field operations in one step of the sequential relay chain (`main.tex:265-283, 440`):
`D` decryption operations (`L^(i-1) ∘_{θ_i} k_{c,i}`), `D` coordinate-sum additions for `σ'_{S,i}`,
and `2 · D` deobfuscation operations (`(O_i - r_i) · λ_i⁻¹`). -/
def clientRelayFieldOps (D : ℕ) : ℕ :=
  D + D + 2 * D

/-- Exact simplified per-client relay field operations: `4 · D`. -/
theorem clientRelayFieldOps_eq (D : ℕ) : clientRelayFieldOps D = 4 * D := by
  unfold clientRelayFieldOps
  omega

/-- Total client field operations summed across all `N` steps of the relay chain
(`main.tex:440`). -/
def totalRelayFieldOps (N D : ℕ) : ℕ :=
  ∑ _i : Fin N, clientRelayFieldOps D

/-- Exact simplified total relay field operations: `4 · N · D`. -/
theorem totalRelayFieldOps_eq (N D : ℕ) : totalRelayFieldOps N D = 4 * (N * D) := by
  unfold totalRelayFieldOps
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    clientRelayFieldOps_eq]
  ring

/-- Total decryption field operations if each client `i` re-executes all prior layers
`j = 1, ..., i` starting from `L_C` as written in Algorithm 2 (`main.tex:291-295`). -/
def algorithm2FromLCDecryptOps (N D : ℕ) : ℕ :=
  ∑ i : Fin N, (i.val + 1) * D

/-- Closed form of `algorithm2FromLCDecryptOps`: `N * (N + 1) / 2 * D`, scaling quadratically
in `N` (contrasting with the linear `O(N · D)` relay chain of Section 5.5). -/
theorem algorithm2FromLCDecryptOps_eq (N D : ℕ) :
    algorithm2FromLCDecryptOps N D = N * (N + 1) / 2 * D := by
  unfold algorithm2FromLCDecryptOps
  rw [← Finset.sum_mul]
  congr 1
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hmul : 2 * (n * (n + 1) / 2 + (n + 1)) = (n + 1) * (n + 2) := by
      have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' heven
      linarith
    have hmul2 : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 2) := by
      have heven : 2 ∣ (n + 1) * (n + 2) := Nat.even_mul_succ_self (n + 1) |>.two_dvd
      simpa [Nat.add_assoc] using Nat.mul_div_cancel' heven
    omega

/-- Per-client storage count in field elements (`main.tex:443`): current state vector `L`,
obfuscated contribution `O_i`, additive mask `r_i`, consensus key `k_{c,i}` (`4 · D` elements),
plus scalar multiplier `λ_i` (`1` element). -/
def clientStorageFieldElements (D : ℕ) : ℕ :=
  4 * D + 1

/-- Bit-width of an element of `𝔽_p` (`⌊log₂ p⌋ + 1` bits). -/
def fieldElementBits (p : ℕ) : ℕ :=
  Nat.log 2 p + 1

/-- Total protocol communication in bits across `N` sequential broadcast rounds and setup
key-vector distribution (`4` vectors of length `D` in `𝔽_p` per client: relayed state `L^(i)`,
consensus key `k_{c,i}`, additive mask `r_i`, and obfuscated vector `O_i`; `main.tex:441`). -/
def communicationBits (N D p : ℕ) : ℕ :=
  4 * N * D * fieldElementBits p

/-! ### Asymptotic `IsBigO` Complexity Bounds (Section 5.5, `main.tex:438-444`) -/

/-- Coordinator computation complexity is `O(N · D)` (`main.tex:440`). -/
theorem coordinatorFieldOps_isBigO :
    (fun x : ℕ × ℕ => (coordinatorFieldOps x.1 x.2 : ℝ)) =O[atTop]
      (fun x : ℕ × ℕ => (x.1 * x.2 : ℝ)) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards with x
  rw [coordinatorFieldOps_eq, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Per-client relay computation complexity is `O(D)` (`main.tex:440`). -/
theorem clientRelayFieldOps_isBigO :
    (fun D : ℕ => (clientRelayFieldOps D : ℝ)) =O[atTop] (fun D : ℕ => (D : ℝ)) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards with D
  rw [clientRelayFieldOps_eq, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Total relay-chain computation complexity across all `N` clients is `O(N · D)`
(`main.tex:440`). -/
theorem totalRelayFieldOps_isBigO :
    (fun x : ℕ × ℕ => (totalRelayFieldOps x.1 x.2 : ℝ)) =O[atTop]
      (fun x : ℕ × ℕ => (x.1 * x.2 : ℝ)) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards with x
  rw [totalRelayFieldOps_eq, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Per-client storage complexity is `O(D)` (`main.tex:443`). -/
theorem clientStorageFieldElements_isBigO :
    (fun D : ℕ => (clientStorageFieldElements D : ℝ)) =O[atTop] (fun D : ℕ => (D : ℝ)) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
  unfold clientStorageFieldElements
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  push_cast
  linarith

/-- Total communication complexity is `O(N · D · log p)` bits (`main.tex:441`). -/
theorem communicationBits_isBigO :
    (fun x : ℕ × ℕ × ℕ => (communicationBits x.1 x.2.1 x.2.2 : ℝ)) =O[atTop]
      (fun x : ℕ × ℕ × ℕ => (x.1 : ℝ) * (x.2.1 : ℝ) * Real.log (x.2.2 : ℝ)) := by
  refine IsBigO.of_bound (8 / Real.log 2) ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmem : ∀ᶠ x : ℕ × ℕ × ℕ in atTop, (2 : ℕ) ≤ x.2.2 := by
    rw [Filter.eventually_atTop]
    refine ⟨(0, 0, 2), fun x hx => hx.2.2⟩
  filter_upwards [hmem] with x hp
  rcases x with ⟨N, D, p⟩
  dsimp only at hp ⊢
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlog_le : (Nat.log 2 p : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 p) ≤ (p : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 p)) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hlog2_le_logp : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) hp_real
  have hbits_le : (fieldElementBits p : ℝ) ≤ 2 * (Real.log (p : ℝ) / Real.log 2) := by
    unfold fieldElementBits
    push_cast
    have hone : (1 : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog2_le_logp
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold communicationBits
  push_cast
  have hND : (0 : ℝ) ≤ (N : ℝ) * (D : ℝ) := by positivity
  calc
    4 * (N : ℝ) * (D : ℝ) * (fieldElementBits p : ℝ)
        = (4 * ((N : ℝ) * (D : ℝ))) * (fieldElementBits p : ℝ) := by ring
    _ ≤ (4 * ((N : ℝ) * (D : ℝ))) * (2 * (Real.log (p : ℝ) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hbits_le (by positivity)
    _ = 8 / Real.log 2 * ((N : ℝ) * (D : ℝ) * Real.log (p : ℝ)) := by ring

end Papers.arxiv_2601_00418
