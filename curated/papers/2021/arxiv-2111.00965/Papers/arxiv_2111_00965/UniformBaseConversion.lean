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
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Base Conversion Systems (UBCS)

This module formalizes the Uniform Base Conversion System (UBCS), its state normalization
invariants, multi-symbol first-in-last-out (FILO) round-trip correctness, and codelength upper
bounds from *iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a Uniform
Coder* (`arXiv:2111.00965v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00965.ubcsInitState_c_mem_Ico`, `ubcsRawEncode_mem_Ico`,
  `ubcsEncodeStep_state_mem_Ico`, `ubcsEncodeStep_c_lt_iff_renorm`,
  `ubcsDecodeStep_ubcsEncodeStep`: preservation of $[2^M, 2^{M+K})$, renormalization threshold
  characterization, and single-step round-trip inversion.
* `Papers.arxiv_2111_00965.ubcsEncodeTrace`, `ubcsDecodeTrace`, `ubcsDecodedSymbol`,
  `ubcs_theorem_p1`, `ubcsEncodeAll`, `ubcsDecodeAll`, `ubcsDecodeAll_ubcsEncodeAll`:
  multi-symbol FILO traces, list-based stream coders, and exact symbol/state/bitstream recovery.
* `Papers.arxiv_2111_00965.ubcsPushCount`, `ubcs_nonpush_block_bounds`,
  `ubcs_interpush_range_bounds`, `logb_two_add_one_lt`, `ubcs_interpush_log_bound`,
  `ubcs_applength_bound`, `ubcs_theorem_p2_entropy`, `ubcs_theorem_p2`:
  inter-push product bounds, approximate codelength bound, and codelength upper bounds.
* `Papers.arxiv_2111_00965.one_lt_log_two_mul_two_pow_mul_of_two_le`,
  `ubcs_theorem_p2_of_two_le`, `ubcs_theorem_p2_of_two_le_K`,
  `ubcs_theorem_p2_of_nontrivial_radix`, `practical_ubcs_threshold`, `practical_ubcs_benchmark`:
  parameter-free codelength bounds and instantiation at $K = 32, M = 4$.

## Source correspondence

* Section 3 (`\label{sec:uans}`, lines 441–547), Algorithm 5, Equations
  (8)–(9), Theorem 3 (`\label{the:uans}`, Parts **P1** and **P2**), and $K = 32, M = 4$:
  `ubcsDecodeStep_ubcsEncodeStep`, `ubcs_theorem_p1`, `ubcs_theorem_p2_entropy`,
  `ubcs_theorem_p2`, `ubcs_theorem_p2_of_two_le`, `ubcs_theorem_p2_of_two_le_K`,
  `ubcs_theorem_p2_of_nontrivial_radix`, `practical_ubcs_threshold`, `practical_ubcs_benchmark`.
* Appendix A.5 (`Theorem \ref{the:uans} in UBCS (Alg. \ref{alg:uans})`, lines 822–880),
  Equations (10)–(14): `ubcsEncodeStep_c_nonrenorm_mem_Ico`,
  `ubcsEncodeStep_c_renorm_mem_Ico`, `ubcs_nonpush_block_bounds`, `ubcs_interpush_range_bounds`,
  `ubcs_interpush_log_bound`, `ubcs_applength_bound`,
  `ubcsBitLength_le_approxCodelength_sub_init`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00965

open Finset

/-! ### 1. State Normalization Invariant and Single-Step Round-Trip Inversion -/

private theorem ubcsEncodeStep_of_ge {M K R s : ℕ} {st : UBCSState}
    (hge : 2 ^ (M + K) ≤ st.c * R + s) : ubcsEncodeStep M K R s st =
      ⟨(st.c * R + s) / 2 ^ K, bsPushBack ((st.c * R + s) % 2 ^ K) st.bs⟩ := by
  rw [ubcsEncodeStep_def]; simp only [hge, ↓reduceIte]
private theorem ubcsEncodeStep_of_lt {M K R s : ℕ} {st : UBCSState}
    (hlt : st.c * R + s < 2 ^ (M + K)) : ubcsEncodeStep M K R s st = ⟨st.c * R + s, st.bs⟩ := by
  rw [ubcsEncodeStep_def]; simp only [Nat.not_le_of_gt hlt, ↓reduceIte]
private theorem ubcsDecodeStep_of_lt {M K R : ℕ} {st : UBCSState} (hlt : st.c < 2 ^ M * R) :
    ubcsDecodeStep M K R st = ((2 ^ K * st.c + (bsPopBack st.bs).1) % R,
      ⟨(2 ^ K * st.c + (bsPopBack st.bs).1) / R, (bsPopBack st.bs).2⟩) := by
  rw [ubcsDecodeStep_def]; simp only [hlt, ↓reduceIte]
private theorem ubcsDecodeStep_of_ge {M K R : ℕ} {st : UBCSState} (hge : 2 ^ M * R ≤ st.c) :
    ubcsDecodeStep M K R st = (st.c % R, ⟨st.c / R, st.bs⟩) := by
  rw [ubcsDecodeStep_def]; simp only [Nat.not_lt_of_ge hge, ↓reduceIte]

/-- The initial state $c_0 = 2^M$ belongs to $[2^M, 2^{M+K})$ whenever $K \ge 1$. -/
theorem ubcsInitState_c_mem_Ico (M : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    2 ^ M ≤ (ubcsInitState M).c ∧ (ubcsInitState M).c < 2 ^ (M + K) := by
  rw [ubcsInitState_c]; exact ⟨le_rfl, Nat.pow_lt_pow_right (by decide) (by omega)⟩

/-- Pre-normalized state $c^\circ = c \cdot R + s$ lies in $[2^M \cdot R, 2^{M+K} \cdot R)$. -/
theorem ubcsRawEncode_mem_Ico {M K R s c : ℕ}
    (hc_lo : 2 ^ M ≤ c) (hc_hi : c < 2 ^ (M + K)) (hs : s < R) :
    2 ^ M * R ≤ c * R + s ∧ c * R + s < 2 ^ (M + K) * R :=
  ⟨le_trans (Nat.mul_le_mul_right R hc_lo) (Nat.le_add_right _ _), by nlinarith⟩

/-- In the non-renormalized branch ($c \cdot R + s < 2^{M+K}$), $2^M \cdot R \le c' < 2^{M+K}$. -/
theorem ubcsEncodeStep_c_nonrenorm_mem_Ico {M K R s : ℕ} {st : UBCSState}
    (hc_lo : 2 ^ M ≤ st.c) (hlt : st.c * R + s < 2 ^ (M + K)) :
    2 ^ M * R ≤ (ubcsEncodeStep M K R s st).c ∧ (ubcsEncodeStep M K R s st).c < 2 ^ (M + K) := by
  rw [ubcsEncodeStep_of_lt hlt]
  exact ⟨le_trans (Nat.mul_le_mul_right R hc_lo) (Nat.le_add_right _ _), hlt⟩

/-- In the renormalized branch ($c \cdot R + s \ge 2^{M+K}$), $2^M \le c' < 2^M \cdot R$. -/
theorem ubcsEncodeStep_c_renorm_mem_Ico {M K R s : ℕ} {st : UBCSState}
    (hc_hi : st.c < 2 ^ (M + K)) (hs : s < R) (hge : 2 ^ (M + K) ≤ st.c * R + s) :
    2 ^ M ≤ (ubcsEncodeStep M K R s st).c ∧ (ubcsEncodeStep M K R s st).c < 2 ^ M * R := by
  rw [ubcsEncodeStep_of_ge hge]
  have h2K : 0 < 2 ^ K := Nat.two_pow_pos K
  have hpow : 2 ^ (M + K) = 2 ^ M * 2 ^ K := Nat.pow_add 2 M K
  exact ⟨by rwa [Nat.le_div_iff_mul_le h2K, ← hpow],
    (Nat.div_lt_iff_lt_mul h2K).mpr (by nlinarith)⟩

/-- Pushed word $w = (c \cdot R + s) \bmod 2^K$ satisfies $w < 2^K$ and $2^K c' + w = c R + s$. -/
theorem ubcsEncodeStep_renorm_word {M K R s : ℕ} {st : UBCSState}
    (hge : 2 ^ (M + K) ≤ st.c * R + s) :
    let w := (st.c * R + s) % 2 ^ K
    w < 2 ^ K ∧ 2 ^ K * (ubcsEncodeStep M K R s st).c + w = st.c * R + s := by
  rw [ubcsEncodeStep_of_ge hge]; exact ⟨Nat.mod_lt _ (Nat.two_pow_pos K), Nat.div_add_mod _ _⟩

/-- Preservation of $[2^M, 2^{M+K})$ under `ubcsEncodeStep` for $1 \le R < 2^K$ and $s < R$. -/
theorem ubcsEncodeStep_state_mem_Ico {M K R s : ℕ} {st : UBCSState}
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K))
    (hR_lo : 1 ≤ R) (hR_hi : R < 2 ^ K) (hs : s < R) :
    2 ^ M ≤ (ubcsEncodeStep M K R s st).c ∧ (ubcsEncodeStep M K R s st).c < 2 ^ (M + K) := by
  by_cases hge : 2 ^ (M + K) ≤ st.c * R + s
  · obtain ⟨hlo, hhi⟩ := ubcsEncodeStep_c_renorm_mem_Ico hc_hi hs hge
    refine ⟨hlo, lt_trans hhi ?_⟩
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_left hR_hi (Nat.two_pow_pos M)
  · obtain ⟨hlo, hhi⟩ := ubcsEncodeStep_c_nonrenorm_mem_Ico hc_lo (Nat.lt_of_not_le hge)
    exact ⟨le_trans (by simpa using Nat.mul_le_mul_left (2 ^ M) hR_lo) hlo, hhi⟩

/-- Decoder condition $c' < 2^M \cdot R$ holds iff $c \cdot R + s \ge 2^{M+K}$. -/
theorem ubcsEncodeStep_c_lt_iff_renorm {M K R s : ℕ} {st : UBCSState}
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K)) (hs : s < R) :
    (ubcsEncodeStep M K R s st).c < 2 ^ M * R ↔ 2 ^ (M + K) ≤ st.c * R + s :=
  ⟨fun hlt => Nat.le_of_not_lt fun h => Nat.not_lt_of_ge
    (ubcsEncodeStep_c_nonrenorm_mem_Ico hc_lo h).1 hlt,
    fun hge => (ubcsEncodeStep_c_renorm_mem_Ico hc_hi hs hge).2⟩

/-- Single-step UBCS round-trip: decoding `ubcsEncodeStep M K R s st` recovers `(s, st)`. -/
@[simp] theorem ubcsDecodeStep_ubcsEncodeStep {M K R s : ℕ} {st : UBCSState}
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K)) (hs : s < R) :
    ubcsDecodeStep M K R (ubcsEncodeStep M K R s st) = (s, st) := by
  have hmod := ubcsRawDecodeSymbol_ubcsRawEncode st.c hs
  have hdiv := ubcsRawDecodeState_ubcsRawEncode st.c hs
  simp only [ubcsRawDecodeSymbol_def, ubcsRawDecodeState_def, ubcsRawEncode_def] at hmod hdiv
  by_cases hge : 2 ^ (M + K) ≤ st.c * R + s
  · rw [ubcsDecodeStep_of_lt ((ubcsEncodeStep_c_lt_iff_renorm hc_lo hc_hi hs).mpr hge),
      ubcsEncodeStep_of_ge hge]
    simp only [bsPopBack_bsPushBack, Nat.div_add_mod (st.c * R + s) (2 ^ K), hmod, hdiv]
  · have hnotlt := Nat.le_of_not_lt (mt (ubcsEncodeStep_c_lt_iff_renorm hc_lo hc_hi hs).mp hge)
    rw [ubcsDecodeStep_of_ge hnotlt, ubcsEncodeStep_of_lt (Nat.lt_of_not_le hge), hmod, hdiv]

/-! ### 2. Multi-Symbol FILO Traces, Exact Round-Trip Recovery, and List Coders -/

/-- Sequential encoding state trace $(c_i, \texttt{bs}_i)$ from $(2^M, \texttt{empty})$. -/
def ubcsEncodeTrace (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) : ℕ → UBCSState
  | 0 => ubcsInitState M
  | i + 1 =>
    if h : i < n then ubcsEncodeStep M K (R ⟨i, h⟩) (s ⟨i, h⟩) (ubcsEncodeTrace M K R s i)
    else ubcsEncodeTrace M K R s i

@[simp] theorem ubcsEncodeTrace_zero (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) :
    ubcsEncodeTrace M K R s 0 = ubcsInitState M := by rfl
theorem ubcsEncodeTrace_succ (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) (i : ℕ) :
    ubcsEncodeTrace M K R s (i + 1) =
      if h : i < n then ubcsEncodeStep M K (R ⟨i, h⟩) (s ⟨i, h⟩) (ubcsEncodeTrace M K R s i)
      else ubcsEncodeTrace M K R s i := by rfl
theorem ubcsEncodeTrace_succ_of_lt (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) {i : ℕ} (h : i < n) :
    ubcsEncodeTrace M K R s (i + 1) =
      ubcsEncodeStep M K (R ⟨i, h⟩) (s ⟨i, h⟩) (ubcsEncodeTrace M K R s i) := by
  rw [ubcsEncodeTrace_succ]; simp only [h, ↓reduceDIte]
private theorem ubcsEncodeTrace_succ_of_ge (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) {i : ℕ}
    (h : n ≤ i) : ubcsEncodeTrace M K R s (i + 1) = ubcsEncodeTrace M K R s i := by
  rw [ubcsEncodeTrace_succ]; simp only [Nat.not_lt_of_ge h, ↓reduceDIte]

/-- Sequential reverse (FILO) decoding state trace $(c'_i, \texttt{bs}'_i)$ from $n$ to $0$. -/
def ubcsDecodeTrace (M K : ℕ) {n : ℕ} (R : Fin n → ℕ) (finalSt : UBCSState) (i : ℕ) :
    UBCSState :=
  if h : i < n then (ubcsDecodeStep M K (R ⟨i, h⟩) (ubcsDecodeTrace M K R finalSt (i + 1))).2
  else finalSt
termination_by n - i

theorem ubcsDecodeTrace_def (M K : ℕ) {n : ℕ} (R : Fin n → ℕ) (finalSt : UBCSState) (i : ℕ) :
    ubcsDecodeTrace M K R finalSt i =
      if h : i < n then (ubcsDecodeStep M K (R ⟨i, h⟩) (ubcsDecodeTrace M K R finalSt (i + 1))).2
      else finalSt := by rw [ubcsDecodeTrace.eq_1]
theorem ubcsDecodeTrace_of_ge (M K : ℕ) {n : ℕ} (R : Fin n → ℕ) (finalSt : UBCSState)
    {i : ℕ} (hi : n ≤ i) : ubcsDecodeTrace M K R finalSt i = finalSt := by
  rw [ubcsDecodeTrace_def]; simp only [Nat.not_lt_of_ge hi, ↓reduceDIte]
@[simp] theorem ubcsDecodeTrace_self (M K : ℕ) {n : ℕ} (R : Fin n → ℕ) (finalSt : UBCSState) :
    ubcsDecodeTrace M K R finalSt n = finalSt := ubcsDecodeTrace_of_ge M K R finalSt le_rfl
theorem ubcsDecodeTrace_of_lt (M K : ℕ) {n : ℕ} (R : Fin n → ℕ) (finalSt : UBCSState)
    {i : ℕ} (hi : i < n) : ubcsDecodeTrace M K R finalSt i =
      (ubcsDecodeStep M K (R ⟨i, hi⟩) (ubcsDecodeTrace M K R finalSt (i + 1))).2 := by
  rw [ubcsDecodeTrace_def]; simp only [hi, ↓reduceDIte]

/-- Symbol $s'_i$ decoded at reverse step $i \in \{0, \dots, n - 1\}$ from `ubcsDecodeTrace`. -/
def ubcsDecodedSymbol (M K : ℕ) {n : ℕ} (R : Fin n → ℕ) (finalSt : UBCSState) (i : Fin n) : ℕ :=
  (ubcsDecodeStep M K (R i) (ubcsDecodeTrace M K R finalSt (i.1 + 1))).1

theorem ubcsDecodedSymbol_def (M K : ℕ) {n : ℕ} (R : Fin n → ℕ) (finalSt : UBCSState)
    (i : Fin n) : ubcsDecodedSymbol M K R finalSt i =
      (ubcsDecodeStep M K (R i) (ubcsDecodeTrace M K R finalSt (i.1 + 1))).1 := by rfl

/-- Every state in `ubcsEncodeTrace M K R s i` lies in $[2^M, 2^{M+K})$. -/
theorem ubcsEncodeTrace_c_mem_Ico (M : ℕ) {K n : ℕ} (hK : 1 ≤ K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) (i : ℕ) :
    2 ^ M ≤ (ubcsEncodeTrace M K R s i).c ∧ (ubcsEncodeTrace M K R s i).c < 2 ^ (M + K) := by
  induction i with
  | zero => rw [ubcsEncodeTrace_zero]; exact ubcsInitState_c_mem_Ico M hK
  | succ i ih =>
    by_cases h : i < n
    · rw [ubcsEncodeTrace_succ_of_lt M K R s h]
      exact ubcsEncodeStep_state_mem_Ico ih.1 ih.2 (hR_lo ⟨i, h⟩) (hR_hi ⟨i, h⟩) (hs ⟨i, h⟩)
    · rwa [ubcsEncodeTrace_succ_of_ge M K R s (Nat.le_of_not_lt h)]

/-- Reverse decoding from `ubcsEncodeTrace M K R s n` recovers `ubcsEncodeTrace M K R s i`. -/
theorem ubcsDecodeTrace_ubcsEncodeTrace (M : ℕ) {K n : ℕ} (hK : 1 ≤ K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) {i : ℕ} (hi : i ≤ n) :
    ubcsDecodeTrace M K R (ubcsEncodeTrace M K R s n) i = ubcsEncodeTrace M K R s i := by
  have key : ∀ k, k ≤ n → ubcsDecodeTrace M K R (ubcsEncodeTrace M K R s n) (n - k) =
      ubcsEncodeTrace M K R s (n - k) := by
    intro k hk_le; induction k with
    | zero => simp
    | succ k ih =>
      have hlt : n - (k + 1) < n := by omega
      have hk : n - (k + 1) + 1 = n - k := by omega
      rw [ubcsDecodeTrace_of_lt M K R _ hlt]
      conv_lhs => rw [hk, ih (by omega), ← hk]
      rw [ubcsEncodeTrace_succ_of_lt M K R s hlt]
      have hinv := ubcsEncodeTrace_c_mem_Ico M hK R s hR_lo hR_hi hs (n - (k + 1))
      rw [ubcsDecodeStep_ubcsEncodeStep hinv.1 hinv.2 (hs ⟨n - (k + 1), hlt⟩)]
  have hsub : n - (n - i) = i := by omega
  simpa [hsub] using key (n - i) (Nat.sub_le n i)

/-- Multi-symbol FILO round-trip correctness of UBCS: decoding from $(c_n, \texttt{bs}_n)$
recovers $s'_i = s_{i+1}$, $c'_i = c_i$, and $\texttt{bs}'_i = \texttt{bs}_i$ for all $i < n$. -/
theorem ubcs_theorem_p1 (M : ℕ) {K n : ℕ} (hK : 1 ≤ K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) (i : Fin n) :
    ubcsDecodedSymbol M K R (ubcsEncodeTrace M K R s n) i = s i ∧
      (ubcsDecodeTrace M K R (ubcsEncodeTrace M K R s n) i.1).c =
        (ubcsEncodeTrace M K R s i.1).c ∧
      (ubcsDecodeTrace M K R (ubcsEncodeTrace M K R s n) i.1).bs =
        (ubcsEncodeTrace M K R s i.1).bs := by
  have hst_succ := ubcsDecodeTrace_ubcsEncodeTrace M hK R s hR_lo hR_hi hs i.2
  have hst := ubcsDecodeTrace_ubcsEncodeTrace M hK R s hR_lo hR_hi hs (Nat.le_of_lt i.2)
  refine ⟨?_, by rw [hst], by rw [hst]⟩
  rw [ubcsDecodedSymbol_def, hst_succ, ubcsEncodeTrace_succ_of_lt M K R s i.2]
  have hinv := ubcsEncodeTrace_c_mem_Ico M hK R s hR_lo hR_hi hs i.1
  rw [ubcsDecodeStep_ubcsEncodeStep hinv.1 hinv.2 (hs i)]

/-- List-based multi-symbol UBCS encoder folding `ubcsEncodeStep M K` over `(R, s)` pairs. -/
def ubcsEncodeAll (M K : ℕ) (pairs : List (ℕ × ℕ)) (st : UBCSState) : UBCSState :=
  pairs.foldl (fun acc p => ubcsEncodeStep M K p.1 p.2 acc) st

/-- List-based multi-symbol UBCS decoder decoding `radii` in reverse (FILO) order. -/
def ubcsDecodeAll (M K : ℕ) (radii : List ℕ) (st : UBCSState) : List ℕ × UBCSState :=
  radii.foldr
    (fun R acc => let (s, st') := ubcsDecodeStep M K R acc.2; (s :: acc.1, st')) ([], st)

theorem ubcsEncodeAll_def (M K : ℕ) (ps : List (ℕ × ℕ)) (st : UBCSState) :
    ubcsEncodeAll M K ps st = ps.foldl (fun acc p => ubcsEncodeStep M K p.1 p.2 acc) st := by rfl
theorem ubcsDecodeAll_def (M K : ℕ) (rs : List ℕ) (st : UBCSState) : ubcsDecodeAll M K rs st =
    rs.foldr (fun R acc => let (s, st') := ubcsDecodeStep M K R acc.2; (s :: acc.1, st'))
      ([], st) := by rfl
@[simp] theorem ubcsEncodeAll_nil (M K : ℕ) (st : UBCSState) :
    ubcsEncodeAll M K [] st = st := by rfl
@[simp] theorem ubcsEncodeAll_append_singleton (M K : ℕ) (ps : List (ℕ × ℕ)) (p : ℕ × ℕ)
    (st : UBCSState) : ubcsEncodeAll M K (ps ++ [p]) st =
      ubcsEncodeStep M K p.1 p.2 (ubcsEncodeAll M K ps st) := by
  simp only [ubcsEncodeAll_def, List.foldl_append, List.foldl_cons, List.foldl_nil]
@[simp] theorem ubcsDecodeAll_nil (M K : ℕ) (st : UBCSState) :
    ubcsDecodeAll M K [] st = ([], st) := by rfl
private theorem ubcsDecodeAll_foldr_cons (M K : ℕ) (radii l : List ℕ) (st : UBCSState) :
    radii.foldr (fun R acc => let (s, st') := ubcsDecodeStep M K R acc.2; (s :: acc.1, st'))
      (l, st) = ((ubcsDecodeAll M K radii st).1 ++ l, (ubcsDecodeAll M K radii st).2) := by
  induction radii with
  | nil => rfl
  | cons r rs ih => simp only [ubcsDecodeAll_def, List.foldr_cons] at ih ⊢; rw [ih]; rfl
@[simp] theorem ubcsDecodeAll_append_singleton (M K : ℕ) (radii : List ℕ) (R : ℕ)
    (st : UBCSState) : ubcsDecodeAll M K (radii ++ [R]) st =
      let (s, st1) := ubcsDecodeStep M K R st
      let (syms, st0) := ubcsDecodeAll M K radii st1; (syms ++ [s], st0) := by
  rw [ubcsDecodeAll_def, List.foldr_append]; exact ubcsDecodeAll_foldr_cons M K radii _ _

/-- Preservation of the normalized state interval $[2^M, 2^{M+K})$ across `ubcsEncodeAll`. -/
theorem ubcsEncodeAll_state_mem_Ico (M K : ℕ) (pairs : List (ℕ × ℕ)) (st : UBCSState)
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K))
    (hp : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 < 2 ^ K ∧ p.2 < p.1) :
    2 ^ M ≤ (ubcsEncodeAll M K pairs st).c ∧ (ubcsEncodeAll M K pairs st).c < 2 ^ (M + K) := by
  induction pairs generalizing st with
  | nil => rw [ubcsEncodeAll_nil]; exact ⟨hc_lo, hc_hi⟩
  | cons p ps ih =>
    simp only [ubcsEncodeAll_def, List.foldl_cons] at ih ⊢
    obtain ⟨hR1, hR2, hs⟩ := hp p List.mem_cons_self
    have hstep := ubcsEncodeStep_state_mem_Ico hc_lo hc_hi hR1 hR2 hs
    exact ih (ubcsEncodeStep M K p.1 p.2 st) hstep.1 hstep.2
      (fun q hq => hp q (List.mem_cons_of_mem p hq))

/-- List-based FILO round-trip: `ubcsDecodeAll` on `pairs.map Prod.fst` and `ubcsEncodeAll`
recovers `(pairs.map Prod.snd, st)`. -/
theorem ubcsDecodeAll_ubcsEncodeAll (M K : ℕ) (pairs : List (ℕ × ℕ)) (st : UBCSState)
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K))
    (hp : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 < 2 ^ K ∧ p.2 < p.1) :
    ubcsDecodeAll M K (pairs.map Prod.fst) (ubcsEncodeAll M K pairs st) =
      (pairs.map Prod.snd, st) := by
  induction pairs using List.reverseRecOn generalizing st with
  | nil => simp
  | append_singleton ps p ih =>
    have hps : ∀ q ∈ ps, 1 ≤ q.1 ∧ q.1 < 2 ^ K ∧ q.2 < q.1 :=
      fun q hq => hp q (List.mem_append_left [p] hq)
    obtain ⟨_, _, hs⟩ := hp p (List.mem_append_right ps (List.mem_singleton_self p))
    have hinv := ubcsEncodeAll_state_mem_Ico M K ps st hc_lo hc_hi hps
    simp only [List.map_append, List.map_cons, List.map_nil, ubcsEncodeAll_append_singleton,
      ubcsDecodeAll_append_singleton, ubcsDecodeStep_ubcsEncodeStep hinv.1 hinv.2 hs,
      ih st hc_lo hc_hi hps]

/-! ### 3. Inter-Push Product Bounds and Codelength Upper Bound -/

/-- Number of $K$-bit words pushed to the bitstream after $i$ encoding steps. -/
def ubcsPushCount (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) (i : ℕ) : ℕ :=
  (ubcsEncodeTrace M K R s i).bs.length

theorem ubcsPushCount_def (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) (i : ℕ) :
    ubcsPushCount M K R s i = (ubcsEncodeTrace M K R s i).bs.length := by rfl
@[simp] theorem ubcsPushCount_zero (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) :
    ubcsPushCount M K R s 0 = 0 := by
  rw [ubcsPushCount_def, ubcsEncodeTrace_zero, ubcsInitState_bs, List.length_nil]
@[simp] theorem ubcsBitLength_encodeTrace (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ) (i : ℕ) :
    ubcsBitLength K (ubcsEncodeTrace M K R s i).bs = K * ubcsPushCount M K R s i := by
  rw [ubcsBitLength_def, ubcsPushCount_def]

/-- At a non-push step ($c \cdot R + s < 2^{M+K}$), $c \cdot R \le c'$, $c' + 1 \le (c + 1) R$,
and the bitstream is unchanged. -/
theorem ubcsEncodeStep_nonpush_bounds {M K R s : ℕ} {st : UBCSState}
    (hs : s < R) (hnot : st.c * R + s < 2 ^ (M + K)) :
    st.c * R ≤ (ubcsEncodeStep M K R s st).c ∧
      (ubcsEncodeStep M K R s st).c + 1 ≤ (st.c + 1) * R ∧
      (ubcsEncodeStep M K R s st).bs = st.bs := by
  rw [ubcsEncodeStep_of_lt hnot]; dsimp only
  exact ⟨Nat.le_add_right _ _, by rw [Nat.add_one_mul]; omega, rfl⟩

/-- Across any interval $[a, b)$ of non-push steps, $c_a \prod_{j=a}^{b-1} R_j \le c_b$,
$c_b + 1 \le (c_a + 1) \prod_{j=a}^{b-1} R_j$, and the bitstream is unchanged. -/
theorem ubcs_nonpush_block_bounds (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ)
    (hs : ∀ i : Fin n, s i < R i) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hnonpush : ∀ j : ℕ, (hj : j < n) → a ≤ j → j < b →
      (ubcsEncodeTrace M K R s j).c * R ⟨j, hj⟩ + s ⟨j, hj⟩ < 2 ^ (M + K)) :
    (ubcsEncodeTrace M K R s a).c * (∏ j ∈ Ico a b, (if h : j < n then R ⟨j, h⟩ else 1)) ≤
        (ubcsEncodeTrace M K R s b).c ∧
      (ubcsEncodeTrace M K R s b).c + 1 ≤
        ((ubcsEncodeTrace M K R s a).c + 1) *
          (∏ j ∈ Ico a b, (if h : j < n then R ⟨j, h⟩ else 1)) ∧
      (ubcsEncodeTrace M K R s b).bs = (ubcsEncodeTrace M K R s a).bs := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : a + k < n := by omega
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega) (by omega)
      (fun j hj haj hjb => hnonpush j hj haj (by omega))
    have hstep := ubcsEncodeStep_nonpush_bounds (hs ⟨a + k, hlt⟩)
      (hnonpush (a + k) hlt (by omega) (by omega))
    rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega : a ≤ a + k)]
    simp only [hlt, ↓reduceDIte]; rw [ubcsEncodeTrace_succ_of_lt M K R s hlt]
    exact ⟨by nlinarith [hstep.1], by nlinarith [hstep.2.1], hstep.2.2.trans ih3⟩

/-- Inter-push product range inequality bracketing $c_{b+1}$ between
$\lfloor c_a \prod_{j=a}^b R_j / 2^K \rfloor$ and
$\lfloor ((c_a + 1) \prod_{j=a}^b R_j - 1) / 2^K \rfloor$. -/
theorem ubcs_interpush_range_bounds (M K : ℕ) {n : ℕ} (R s : Fin n → ℕ)
    (hs : ∀ i : Fin n, s i < R i) {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hnonpush : ∀ j : ℕ, (hj : j < n) → a ≤ j → j < b →
      (ubcsEncodeTrace M K R s j).c * R ⟨j, hj⟩ + s ⟨j, hj⟩ < 2 ^ (M + K))
    (hpush : 2 ^ (M + K) ≤ (ubcsEncodeTrace M K R s b).c * R ⟨b, hb⟩ + s ⟨b, hb⟩) :
    ((ubcsEncodeTrace M K R s a).c *
        (∏ j ∈ Ico a (b + 1), (if h : j < n then R ⟨j, h⟩ else 1))) / 2 ^ K ≤
      (ubcsEncodeTrace M K R s (b + 1)).c ∧
    (ubcsEncodeTrace M K R s (b + 1)).c ≤
      (((ubcsEncodeTrace M K R s a).c + 1) *
        (∏ j ∈ Ico a (b + 1), (if h : j < n then R ⟨j, h⟩ else 1)) - 1) / 2 ^ K := by
  obtain ⟨hlo, hhi, _⟩ := ubcs_nonpush_block_bounds M K R s hs hab (Nat.le_of_lt hb) hnonpush
  rw [Finset.prod_Ico_succ_top hab]; simp only [hb, ↓reduceDIte]
  rw [ubcsEncodeTrace_succ_of_lt M K R s hb, ubcsEncodeStep_of_ge hpush]
  have hsb := hs ⟨b, hb⟩
  refine ⟨Nat.div_le_div_right (by nlinarith), Nat.div_le_div_right ?_⟩
  have : (ubcsEncodeTrace M K R s b).c * R ⟨b, hb⟩ + s ⟨b, hb⟩ + 1 ≤
      ((ubcsEncodeTrace M K R s a).c + 1) *
        ((∏ j ∈ Ico a b, if h : j < n then R ⟨j, h⟩ else 1) * R ⟨b, hb⟩) := by nlinarith
  omega

private theorem logb_two_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
    (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (lt_of_lt_of_le hx hxy)) hxy

private theorem logb_two_le_sub_nat {c b K : ℕ} (hc : 1 ≤ c) (h : c * 2 ^ K ≤ b) :
    Real.logb 2 (c : ℝ) ≤ Real.logb 2 (b : ℝ) - (K : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hcast : (c : ℝ) * (2 : ℝ) ^ K ≤ (b : ℝ) := by exact_mod_cast h
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (mul_pos hc_pos h2K_pos) hcast)
  have hmono := logb_two_mono hc_pos ((le_div_iff₀ h2K_pos).mpr hcast)
  rwa [Real.logb_div hb_ne (ne_of_gt h2K_pos), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hmono

private theorem logb_two_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ j ∈ S, 0 < f j) :
    Real.logb 2 (∏ j ∈ S, f j) = ∑ j ∈ S, Real.logb 2 (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a T)
    have hT_pos : ∀ j ∈ T, 0 < f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Real.logb_mul (ne_of_gt ha_pos) (ne_of_gt (Finset.prod_pos hT_pos)), ih hT_pos]

/-- Fundamental logarithmic step bound: for $c \ge 2^M$,
$\log_2(c + 1) < \log_2 c + (\ln 2 \cdot 2^M)^{-1}$. -/
theorem logb_two_add_one_lt {M c : ℕ} (hc : 2 ^ M ≤ c) :
    Real.logb 2 ((c : ℝ) + 1) < Real.logb 2 (c : ℝ) + (Real.log 2 * (2 : ℝ) ^ M)⁻¹ := by
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hc_ge : (2 : ℝ) ^ M ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le h2M_pos hc_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_lt : 1 + 1 / (c : ℝ) < (2 : ℝ) ^ ((Real.log 2 * (2 : ℝ) ^ M)⁻¹) := by
    have hne : (1 / (c : ℝ)) ≠ 0 := by positivity
    have h1 : 1 + 1 / (c : ℝ) < Real.exp (1 / (c : ℝ)) := by linarith [Real.add_one_lt_exp hne]
    have h2 : Real.exp (1 / (c : ℝ)) ≤ Real.exp (1 / (2 : ℝ) ^ M) :=
      Real.exp_le_exp.mpr (one_div_le_one_div_of_le h2M_pos hc_ge)
    have hrpow : Real.exp (1 / (2 : ℝ) ^ M) = (2 : ℝ) ^ ((Real.log 2 * (2 : ℝ) ^ M)⁻¹) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; have := ne_of_gt hlog2_pos; field_simp
    exact hrpow ▸ lt_of_lt_of_le h1 h2
  have hlog_inc : Real.logb 2 (1 + 1 / (c : ℝ)) < (Real.log 2 * (2 : ℝ) ^ M)⁻¹ := by
    have hmono := Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hexp_lt
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hmono
  have hmul : (c : ℝ) + 1 = (c : ℝ) * (1 + 1 / (c : ℝ)) := by field_simp
  rw [hmul, Real.logb_mul (ne_of_gt hc_pos) (by positivity)]; linarith

/-- Inter-push approximate codelength bound across a single push interval $[a, b + 1]$. -/
theorem ubcs_interpush_log_bound (M : ℕ) {K n : ℕ} (hK : 1 ≤ K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hnonpush : ∀ j : ℕ, (hj : j < n) → a ≤ j → j < b →
      (ubcsEncodeTrace M K R s j).c * R ⟨j, hj⟩ + s ⟨j, hj⟩ < 2 ^ (M + K))
    (hpush : 2 ^ (M + K) ≤ (ubcsEncodeTrace M K R s b).c * R ⟨b, hb⟩ + s ⟨b, hb⟩) :
    ubcsApproxCodelength K (ubcsEncodeTrace M K R s (b + 1)) <
      ubcsApproxCodelength K (ubcsEncodeTrace M K R s a) +
        (∑ j ∈ Ico a (b + 1), Real.logb 2 (if h : j < n then (R ⟨j, h⟩ : ℝ) else 1)) +
        (Real.log 2 * (2 : ℝ) ^ M)⁻¹ := by
  obtain ⟨_, hhi⟩ := ubcs_interpush_range_bounds M K R s hs hab hb hnonpush hpush
  obtain ⟨_, _, hbs_eq⟩ := ubcs_nonpush_block_bounds M K R s hs hab (Nat.le_of_lt hb) hnonpush
  have hbs_succ : ubcsBitLength K (ubcsEncodeTrace M K R s (b + 1)).bs =
      ubcsBitLength K (ubcsEncodeTrace M K R s a).bs + K := by
    rw [ubcsEncodeTrace_succ_of_lt M K R s hb, ubcsEncodeStep_of_ge hpush,
      ubcsBitLength_bsPushBack, hbs_eq]
  have hprod_pos : ∀ j ∈ Ico a (b + 1), (0 : ℝ) < (if h : j < n then (R ⟨j, h⟩ : ℝ) else 1) := by
    intro j _; split_ifs with hj
    · exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hR_lo ⟨j, hj⟩)
    · norm_num
  have hlog := logb_two_le_sub_nat
    (le_trans Nat.one_le_two_pow (ubcsEncodeTrace_c_mem_Ico M hK R s hR_lo hR_hi hs (b + 1)).1)
    (le_trans (Nat.mul_le_mul_right _ hhi) (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)))
  have hcast : ((((ubcsEncodeTrace M K R s a).c + 1) *
      (∏ j ∈ Ico a (b + 1), if h : j < n then R ⟨j, h⟩ else 1) : ℕ) : ℝ) =
      (((ubcsEncodeTrace M K R s a).c : ℝ) + 1) *
        (∏ j ∈ Ico a (b + 1), if h : j < n then (R ⟨j, h⟩ : ℝ) else 1) := by
    push_cast; congr 1; exact Finset.prod_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [hcast, Real.logb_mul (by positivity) (ne_of_gt (Finset.prod_pos hprod_pos)),
    logb_two_prod _ _ hprod_pos] at hlog
  have hlog_step := logb_two_add_one_lt
    (ubcsEncodeTrace_c_mem_Ico M hK R s hR_lo hR_hi hs a).1
  rw [ubcsApproxCodelength_def, ubcsApproxCodelength_def, hbs_succ]; push_cast; linarith

private theorem ubcsEncodeStep_potential_bound {M K R s : ℕ} {st : UBCSState}
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K))
    (hR_lo : 1 ≤ R) (hR_hi : R < 2 ^ K) (hs : s < R) :
    Real.logb 2 (((ubcsEncodeStep M K R s st).c : ℝ) + 1) +
        (ubcsBitLength K (ubcsEncodeStep M K R s st).bs : ℝ) ≤
      Real.logb 2 ((st.c : ℝ) + 1) + (ubcsBitLength K st.bs : ℝ) + Real.logb 2 (R : ℝ) +
        (((ubcsEncodeStep M K R s st).bs.length - st.bs.length : ℕ) : ℝ) *
          (Real.log 2 * (2 : ℝ) ^ M)⁻¹ := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR_lo
  by_cases hge : 2 ^ (M + K) ≤ st.c * R + s
  · have hst'_lo := (ubcsEncodeStep_state_mem_Ico hc_lo hc_hi hR_lo hR_hi hs).1
    have hlog_add := le_of_lt (logb_two_add_one_lt hst'_lo)
    have hnat : (ubcsEncodeStep M K R s st).c * 2 ^ K ≤ (st.c + 1) * R := by
      rw [ubcsEncodeStep_of_ge hge]
      exact le_trans (Nat.div_mul_le_self _ _) (by rw [Nat.add_one_mul]; omega)
    have hlog := logb_two_le_sub_nat (le_trans Nat.one_le_two_pow hst'_lo) hnat
    push_cast at hlog
    rw [Real.logb_mul (by positivity) (ne_of_gt hR_pos)] at hlog
    have hbs : (ubcsBitLength K (ubcsEncodeStep M K R s st).bs : ℝ) =
        (ubcsBitLength K st.bs : ℝ) + (K : ℝ) := by
      rw [ubcsEncodeStep_of_ge hge, ubcsBitLength_bsPushBack]; push_cast; ring
    have hlen : (((ubcsEncodeStep M K R s st).bs.length - st.bs.length : ℕ) : ℝ) = 1 := by
      rw [ubcsEncodeStep_of_ge hge, length_bsPushBack, Nat.add_sub_cancel_left, Nat.cast_one]
    rw [hbs, hlen, one_mul]; linarith
  · obtain ⟨_, hhi, hbs_eq⟩ := ubcsEncodeStep_nonpush_bounds hs (Nat.lt_of_not_le hge)
    have hmono := logb_two_mono (by positivity)
      (by exact_mod_cast hhi : ((ubcsEncodeStep M K R s st).c : ℝ) + 1 ≤ ((st.c : ℝ) + 1) * R)
    rw [Real.logb_mul (by positivity) (ne_of_gt hR_pos)] at hmono
    rw [hbs_eq, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]; linarith

private theorem ubcs_potential_trace_bound (M : ℕ) {K n : ℕ} (hK : 1 ≤ K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) {i : ℕ} (hi : i ≤ n) :
    Real.logb 2 (((ubcsEncodeTrace M K R s i).c : ℝ) + 1) +
        (ubcsBitLength K (ubcsEncodeTrace M K R s i).bs : ℝ) <
      ubcsApproxCodelength K (ubcsEncodeTrace M K R s 0) +
        (∑ j ∈ range i, Real.logb 2 (if h : j < n then (R ⟨j, h⟩ : ℝ) else 1)) +
        ((ubcsPushCount M K R s i : ℝ) + 1) * (Real.log 2 * (2 : ℝ) ^ M)⁻¹ := by
  induction i with
  | zero =>
    rw [ubcsApproxCodelength_def, ubcsPushCount_zero]
    simp only [ubcsEncodeTrace_zero, ubcsInitState_c, ubcsInitState_bs, ubcsBitLength_nil,
      Nat.cast_zero, add_zero, sum_range_zero, zero_add, one_mul]
    exact logb_two_add_one_lt le_rfl
  | succ i ih =>
    have hlt : i < n := Nat.lt_of_succ_le hi
    have ih' := ih (Nat.le_of_lt hlt)
    have hinv := ubcsEncodeTrace_c_mem_Ico M hK R s hR_lo hR_hi hs i
    have hstep := ubcsEncodeStep_potential_bound hinv.1 hinv.2
      (hR_lo ⟨i, hlt⟩) (hR_hi ⟨i, hlt⟩) (hs ⟨i, hlt⟩)
    have hlen_le :
        (ubcsEncodeTrace M K R s i).bs.length ≤ (ubcsEncodeTrace M K R s (i + 1)).bs.length := by
      rw [ubcsEncodeTrace_succ_of_lt M K R s hlt, ubcsEncodeStep_def]
      dsimp only; split_ifs <;> simp
    have hpush_diff : (((ubcsEncodeTrace M K R s (i + 1)).bs.length -
        (ubcsEncodeTrace M K R s i).bs.length : ℕ) : ℝ) =
        (ubcsPushCount M K R s (i + 1) : ℝ) - (ubcsPushCount M K R s i : ℝ) := by
      rw [ubcsPushCount_def, ubcsPushCount_def]; exact Nat.cast_sub hlen_le
    rw [Finset.sum_range_succ]; simp only [hlt, ↓reduceDIte]
    rw [← ubcsEncodeTrace_succ_of_lt M K R s hlt] at hstep; rw [hpush_diff] at hstep; linarith

/-- Multi-step approximate codelength bound after $n$ symbols with $T$ bitstream pushes. -/
theorem ubcs_applength_bound (M : ℕ) {K n : ℕ} (hK : 1 ≤ K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) :
    ubcsApproxCodelength K (ubcsEncodeTrace M K R s n) <
      ubcsApproxCodelength K (ubcsEncodeTrace M K R s 0) + (∑ i, Real.logb 2 (R i : ℝ)) +
        ((ubcsPushCount M K R s n : ℝ) + 1) * (Real.log 2 * (2 : ℝ) ^ M)⁻¹ := by
  have hpot := ubcs_potential_trace_bound M hK R s hR_lo hR_hi hs le_rfl
  have hsum : (∑ j ∈ range n, Real.logb 2 (if h : j < n then (R ⟨j, h⟩ : ℝ) else 1)) =
      ∑ i, Real.logb 2 (R i : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => Real.logb 2 (if h : j < n then (R ⟨j, h⟩ : ℝ) else 1))]
    exact Finset.sum_congr rfl (fun i _ => by simp [i.2])
  rw [hsum] at hpot
  have hcn_pos : (0 : ℝ) < ((ubcsEncodeTrace M K R s n).c : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos M)
      (ubcsEncodeTrace_c_mem_Ico M hK R s hR_lo hR_hi hs n).1
  have hlog_le := logb_two_mono hcn_pos (le_add_of_nonneg_right zero_le_one)
  rw [ubcsApproxCodelength_def]; linarith

/-- Total bitstream length $T \cdot K$ is bounded by the approximate codelength increase. -/
theorem ubcsBitLength_le_approxCodelength_sub_init (M : ℕ) {K n : ℕ} (hK : 1 ≤ K)
    (R s : Fin n → ℕ) (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) :
    (K : ℝ) * (ubcsPushCount M K R s n : ℝ) ≤
      ubcsApproxCodelength K (ubcsEncodeTrace M K R s n) -
        (ubcsCodelength K (ubcsInitState M) : ℝ) := by
  have hcast : ((2 ^ M : ℕ) : ℝ) ≤ ((ubcsEncodeTrace M K R s n).c : ℝ) := by
    exact_mod_cast (ubcsEncodeTrace_c_mem_Ico M hK R s hR_lo hR_hi hs n).1
  have h1 := logb_two_mono (by positivity) hcast
  have hlogM : Real.logb 2 ((2 ^ M : ℕ) : ℝ) = (M : ℝ) := by
    push_cast; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [ubcsCodelength_initState, ubcsApproxCodelength_def, ubcsBitLength_encodeTrace]
  push_cast; linarith

/-- Sharp logarithmic entropy codelength bound for UBCS. -/
theorem ubcs_theorem_p2_entropy (M : ℕ) {K n : ℕ} (hK : 1 ≤ K)
    (hMK : 1 < Real.log 2 * (2 : ℝ) ^ M * (K : ℝ)) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) :
    ((ubcsCodelength K (ubcsEncodeTrace M K R s n) -
        ubcsCodelength K (ubcsEncodeTrace M K R s 0) : ℤ) : ℝ) <
      1 / (1 - 1 / (Real.log 2 * (2 : ℝ) ^ M * (K : ℝ))) *
        ((∑ i, Real.logb 2 (R i : ℝ)) + 1 + (Real.log 2 * (2 : ℝ) ^ M)⁻¹) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  have hA_pos : 0 < Real.log 2 * (2 : ℝ) ^ M :=
    mul_pos (Real.log_pos (by norm_num)) (by positivity)
  have hAK_pos : 0 < Real.log 2 * (2 : ℝ) ^ M * (K : ℝ) := lt_trans zero_lt_one hMK
  set α : ℝ := 1 / (Real.log 2 * (2 : ℝ) ^ M * (K : ℝ))
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr ((div_lt_one hAK_pos).mpr hMK)
  have happ := ubcs_applength_bound M hK R s hR_lo hR_hi hs
  have hTK := ubcsBitLength_le_approxCodelength_sub_init M hK R s hR_lo hR_hi hs
  rw [ubcsEncodeTrace_zero, ubcsApproxCodelength_initState] at happ
  rw [ubcsCodelength_initState] at hTK; simp only [Int.cast_natCast] at hTK
  set Δ : ℝ := ubcsApproxCodelength K (ubcsEncodeTrace M K R s n) - (M : ℝ)
  have hT_le : (ubcsPushCount M K R s n : ℝ) ≤ Δ / (K : ℝ) :=
    (le_div_iff₀ hK_pos).mpr (by linarith)
  have hT_term : (ubcsPushCount M K R s n : ℝ) * (Real.log 2 * (2 : ℝ) ^ M)⁻¹ ≤ Δ * α := by
    have := mul_le_mul_of_nonneg_right hT_le (inv_nonneg.mpr (le_of_lt hA_pos))
    have hα : Δ / (K : ℝ) * (Real.log 2 * (2 : ℝ) ^ M)⁻¹ = Δ * α := by simp only [α]; field_simp
    linarith
  set β : ℝ := 1 / (1 - α)
  have hΔ_lt : Δ < β * ((∑ i, Real.logb 2 (R i : ℝ)) + (Real.log 2 * (2 : ℝ) ^ M)⁻¹) := by
    simp only [β, one_div_mul_eq_div]; rw [lt_div_iff₀ h1mα_pos, mul_comm]; linarith
  have hceil : ((ubcsCodelength K (ubcsEncodeTrace M K R s n) -
      ubcsCodelength K (ubcsEncodeTrace M K R s 0) : ℤ) : ℝ) < Δ + 1 := by
    rw [ubcsEncodeTrace_zero, ubcsCodelength_initState, ubcsCodelength_def]
    simp only [Δ, ubcsApproxCodelength_def]; push_cast
    linarith [Int.ceil_lt_add_one (Real.logb 2 ((ubcsEncodeTrace M K R s n).c : ℝ))]
  have hone_lt : 1 < β := (lt_div_iff₀ h1mα_pos).mpr (by linarith [one_div_pos.mpr hAK_pos])
  linarith

private theorem logb_two_nat_le (R : ℕ) (hR : 1 ≤ R) : Real.logb 2 (R : ℝ) ≤ (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR
  have hpow : (R : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast le_of_lt R.lt_two_pow_self
  have hmono := logb_two_mono hR_pos hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hmono

/-- Linear-radix codelength bound for UBCS. -/
theorem ubcs_theorem_p2 (M : ℕ) {K n : ℕ} (hK : 1 ≤ K)
    (hMK : 1 < Real.log 2 * (2 : ℝ) ^ M * (K : ℝ)) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) :
    ((ubcsCodelength K (ubcsEncodeTrace M K R s n) -
        ubcsCodelength K (ubcsEncodeTrace M K R s 0) : ℤ) : ℝ) <
      1 / (1 - 1 / (Real.log 2 * (2 : ℝ) ^ M * (K : ℝ))) *
        ((∑ i, (R i : ℝ)) + 1 + (Real.log 2 * (2 : ℝ) ^ M)⁻¹) := by
  have hent := ubcs_theorem_p2_entropy M hK hMK R s hR_lo hR_hi hs
  have h1mα_pos : 0 < 1 - 1 / (Real.log 2 * (2 : ℝ) ^ M * (K : ℝ)) :=
    sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one hMK)).mpr hMK)
  have hsum_le : (∑ i, Real.logb 2 (R i : ℝ)) ≤ ∑ i, (R i : ℝ) :=
    Finset.sum_le_sum (fun i _ => logb_two_nat_le (R i) (hR_lo i))
  exact lt_of_lt_of_le hent (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Whenever $2^M \cdot K \ge 2$, we have $1 < \ln 2 \cdot 2^M \cdot K$. -/
theorem one_lt_log_two_mul_two_pow_mul_of_two_le {M K : ℕ} (h : 2 ≤ 2 ^ M * K) :
    1 < Real.log 2 * (2 : ℝ) ^ M * (K : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcast : (2 : ℝ) ≤ (2 : ℝ) ^ M * (K : ℝ) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hcast (by positivity : (0 : ℝ) ≤ Real.log 2)]

private theorem one_le_K_of_two_le_two_pow_mul {M K : ℕ} (h : 2 ≤ 2 ^ M * K) : 1 ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hpos; · simp at h
  exact hpos

/-- Linear-radix codelength bound for UBCS under $2 \le 2^M \cdot K$. -/
theorem ubcs_theorem_p2_of_two_le (M : ℕ) {K n : ℕ} (h : 2 ≤ 2 ^ M * K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) :
    ((ubcsCodelength K (ubcsEncodeTrace M K R s n) -
        ubcsCodelength K (ubcsEncodeTrace M K R s 0) : ℤ) : ℝ) <
      1 / (1 - 1 / (Real.log 2 * (2 : ℝ) ^ M * (K : ℝ))) *
        ((∑ i, (R i : ℝ)) + 1 + (Real.log 2 * (2 : ℝ) ^ M)⁻¹) :=
  ubcs_theorem_p2 M (one_le_K_of_two_le_two_pow_mul h)
    (one_lt_log_two_mul_two_pow_mul_of_two_le h) R s hR_lo hR_hi hs

/-- Linear-radix codelength bound for UBCS whenever $K \ge 2$. -/
theorem ubcs_theorem_p2_of_two_le_K (M : ℕ) {K n : ℕ} (hK : 2 ≤ K) (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i) :
    ((ubcsCodelength K (ubcsEncodeTrace M K R s n) -
        ubcsCodelength K (ubcsEncodeTrace M K R s 0) : ℤ) : ℝ) <
      1 / (1 - 1 / (Real.log 2 * (2 : ℝ) ^ M * (K : ℝ))) *
        ((∑ i, (R i : ℝ)) + 1 + (Real.log 2 * (2 : ℝ) ^ M)⁻¹) :=
  ubcs_theorem_p2_of_two_le M (le_trans hK (Nat.le_mul_of_pos_left K (Nat.two_pow_pos M)))
    R s hR_lo hR_hi hs

private theorem two_le_K_of_nontrivial_radix {K n : ℕ} {R : Fin n → ℕ}
    (hR_hi : ∀ i, R i < 2 ^ K) (hRadix : ∃ i, 2 ≤ R i) : 2 ≤ K := by
  obtain ⟨i, hi⟩ := hRadix; have hlt : 2 < 2 ^ K := lt_of_le_of_lt hi (hR_hi i)
  match K with | 0 | 1 => norm_num at hlt | K + 2 => omega

/-- Linear-radix codelength bound for UBCS assuming at least one radix $R_i \ge 2$. -/
theorem ubcs_theorem_p2_of_nontrivial_radix (M : ℕ) {K n : ℕ} (R s : Fin n → ℕ)
    (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K) (hs : ∀ i, s i < R i)
    (hRadix : ∃ i, 2 ≤ R i) :
    ((ubcsCodelength K (ubcsEncodeTrace M K R s n) -
        ubcsCodelength K (ubcsEncodeTrace M K R s 0) : ℤ) : ℝ) <
      1 / (1 - 1 / (Real.log 2 * (2 : ℝ) ^ M * (K : ℝ))) *
        ((∑ i, (R i : ℝ)) + 1 + (Real.log 2 * (2 : ℝ) ^ M)⁻¹) :=
  ubcs_theorem_p2_of_two_le_K M (two_le_K_of_nontrivial_radix hR_hi hRadix) R s hR_lo hR_hi hs

/-! ### 4. Practical UBCS Parameter Instantiation ($K = 32$, $M = 4$) -/

/-- The practical UBCS setting $K = 32, M = 4$ satisfies $1 < \ln 2 \cdot 2^M \cdot K$. -/
theorem practical_ubcs_threshold :
    1 < Real.log 2 * (2 : ℝ) ^ (4 : ℕ) * ((32 : ℕ) : ℝ) :=
  one_lt_log_two_mul_two_pow_mul_of_two_le (by decide)

/-- Non-vacuity benchmark at $K = 32, M = 4$ verifying exact FILO round-trip recovery and the
codelength bound simultaneously on a 3-symbol dynamic uniform sequence. -/
theorem practical_ubcs_benchmark :
    let R : Fin 3 → ℕ := ![256, 1024, 65536]
    let s : Fin 3 → ℕ := ![42, 511, 12345]
    (∀ i : Fin 3,
      ubcsDecodedSymbol 4 32 R (ubcsEncodeTrace 4 32 R s 3) i = s i ∧
        (ubcsDecodeTrace 4 32 R (ubcsEncodeTrace 4 32 R s 3) i.1).c =
          (ubcsEncodeTrace 4 32 R s i.1).c ∧
        (ubcsDecodeTrace 4 32 R (ubcsEncodeTrace 4 32 R s 3) i.1).bs =
          (ubcsEncodeTrace 4 32 R s i.1).bs) ∧
    ((ubcsCodelength 32 (ubcsEncodeTrace 4 32 R s 3) -
        ubcsCodelength 32 (ubcsEncodeTrace 4 32 R s 0) : ℤ) : ℝ) <
      1 / (1 - 1 / (Real.log 2 * (2 : ℝ) ^ (4 : ℕ) * ((32 : ℕ) : ℝ))) *
        ((∑ i, (R i : ℝ)) + 1 + (Real.log 2 * (2 : ℝ) ^ (4 : ℕ))⁻¹) := by
  intro R s
  exact ⟨ubcs_theorem_p1 4 (by decide) R s (by decide) (by decide) (by decide),
    ubcs_theorem_p2_of_nontrivial_radix 4 R s (by decide) (by decide) (by decide) ⟨0, by decide⟩⟩

end Papers.arxiv_2111_00965
