module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "SoK: Authenticated Prefix
   Relations -- A Unified Perspective On Relative Time-Stamping and Append-Only Logs",
   arXiv:2308.13836, https://arxiv.org/abs/2308.13836. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13836.AntimonotoneBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Antimonotone Binary Schemes: `G_ls2`, `G_ls3`, and Crossover (`arXiv:2308.13836`, Section 6.3)

This module instantiates the unified `d`-ary antimonotone framework from `AntimonotoneBounds` at
`d = 2` (`G_ls2`) and `d = 3` (`G_ls3`) (`main.tex:689–765`):

- **Simple Antimonotone Binary Scheme (`G_ls2`, `main.tex:691–737`)**:
  - `gFun`, `f2`, `ls2Graph`, `ls2CertPool`, `ls2DigestPool`, validity, `≤ 3` out-degree, `≤ 3n`
    edges, exact upper bound `≤ 5 * Nat.log 2 n - 3` (`n ≥ 4`, `ls2_certPool_card_le`), exact
    tightness `= 5 * t - 3` at `n = 2^t` (`t ≥ 2`, `ls2_certPool_card_pow_two`), and edge case
    `ls2_certPool_card_two` (`3 > 2` at `n = 2`).
  - Formalization notes: `f2Literal` (`f2Literal_out_of_range`) and `f2_not_globally_antitone`
    (`main.tex:704`).
- **Optimal Antimonotone Binary Scheme (`G_ls3`, `main.tex:738–764`)**:
  - `hFun`, `f3`, `ls3Graph`, `ls3CertPool`, `ls3DigestPool`, validity, `≤ 3` out-degree, `≤ 3n`
    edges, exact upper bound `≤ 7 * Nat.log 3 (2 * n) - 4` (`n ≥ 5`, `ls3_certPool_card_le`),
    exact tightness `= 7 * t - 4` at `n = (3^t - 1)/2 + 1` (`t ≥ 2`, `ls3_certPool_card_sharp`),
    `f3Literal_out_of_range`, and `ls3_p24_redundant` (`main.tex:762`).
- **Crossover Threshold (`main.tex:760`)**:
  - `antimonotone_crossover_128_counterexample`: refutes the claimed `n ≥ 128` threshold at
    `n = 365` and `n = 4095`.
  - `antimonotone_crossover_4096`: proves the sharp repaired bound for all `n ≥ 4096`.
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Simple Antimonotone Binary Scheme (`G_ls2`, `main.tex:691–737`) -/

/-- Order function `g(n)` of `G_ls2` (`main.tex:698`). -/
@[expose] def gFun (n : ℕ) : ℕ := orderFun 2 le_rfl n

/-- Repaired simple antimonotone jump function `f_2(n)` (`main.tex:694`, +1 repair). -/
@[expose] def f2 (n : ℕ) : ℕ := antimonoJump 2 le_rfl n

/-- `f2` satisfies Buldas–Laud laminarity (`IsLaminarJump`). -/
theorem f2_isLaminar : IsLaminarJump f2 := antimonoJump_isLaminar le_rfl

/-- Simple antimonotone binary linking scheme graph `G_ls2` (`main.tex:706`). -/
@[expose] def ls2Graph : LinkingSchemeGraph LinVertex :=
  mkLaminarGraph f2 f2_isLaminar.1

/-- Certificate pool of `G_ls2` (`main.tex:715`). -/
@[expose] def ls2CertPool (n : ℕ) : Finset LinVertex :=
  antimonoCertPool 2 le_rfl n

/-- Digest pool of `G_ls2` (`main.tex:736`). -/
@[expose] def ls2DigestPool (n : ℕ) : Finset LinVertex :=
  antimonoDigestPool 2 le_rfl n

/-- `ls2CertPool` is a valid certificate pool for `G_ls2` (`main.tex:715`). -/
theorem ls2_certPool_valid : IsCertificatePool ls2Graph.toTPAG ls2CertPool :=
  antimono_certPool_valid le_rfl

/-- `ls2DigestPool` is a valid digest pool for `G_ls2` (`main.tex:736`). -/
theorem ls2_digestPool_valid : IsDigestPool ls2Graph.toTPAG ls2DigestPool :=
  antimono_digestPool_valid le_rfl

/-- Every vertex of `G_ls2` has out-degree `≤ 3` (`O(1)` worst-case edges; Table 1). -/
theorem ls2_outDegree_le_three (n : ℕ) :
    (ls2Graph.dag.outFinset (.node n)).card ≤ 3 :=
  laminar_outDegree_le_three f2 f2_isLaminar.1 n

/-- Total edges of `[G_ls2]_n` are at most `3 * n` (`O(n)` amortized edges; Table 1). -/
theorem ls2_edges_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (ls2Graph.dag.outFinset (.node m)).card ≤ 3 * n :=
  laminar_edges_le f2 f2_isLaminar.1 n

/-- **Positional Certificate Bound for `G_ls2` (`main.tex:734`)**:
For every `n ≥ 4`, `|N⁺(ls2CertPool n)| ≤ 5 * Nat.log 2 n - 3`. -/
theorem ls2_certPool_card_le {n : ℕ} (hn : 4 ≤ n) :
    (ls2Graph.dag.outNbhdFinset (ls2CertPool n)).card ≤ 5 * Nat.log 2 n - 3 := by
  have h := antimono_certPool_card_le (d := 2) le_rfl
    (by simp [vertebra_succ, vertebra_zero]; omega : vertebra 2 1 < n)
  rw [genOf_two_eq_log (by omega)] at h
  exact h

/-- **Exact Tightness for `G_ls2` (`main.tex:734`)**:
For every `t ≥ 2`, `|N⁺(ls2CertPool (2^t))| = 5 * t - 3`. -/
theorem ls2_certPool_card_pow_two {t : ℕ} (ht : 2 ≤ t) :
    (ls2Graph.dag.outNbhdFinset (ls2CertPool (2 ^ t))).card = 5 * t - 3 := by
  have hpow : vertebra 2 (t - 1) + 1 = 2 ^ t := by
    rw [vertebra_two]
    have h1 : t - 1 + 1 = t := by omega
    rw [h1]
    have hge : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    omega
  have h := antimono_certPool_card_sharp (d := 2) le_rfl ht
  rw [hpow] at h
  exact h

/-- Boundary note for `G_ls2`: at `n = 2` (generation 1),
`|N⁺(ls2CertPool 2)| = 3 > 2 = 5⌊log₂ 2⌋ - 3`, so `n ≥ 4` in `ls2_certPool_card_le` is sharp. -/
theorem ls2_certPool_card_two :
    (ls2Graph.dag.outNbhdFinset (ls2CertPool 2)).card = 3 ∧ 5 * Nat.log 2 2 - 3 = 2 := by
  constructor
  · change ((laminarDAG (antimonoJump 2 le_rfl) (antimonoJump_isLaminar le_rfl).1).outNbhdFinset
      (antimonoCertPool 2 le_rfl 2)).card = 3
    rw [antimono_certPool_outNbhd_card (d := 2) le_rfl (by decide)]
    have hgen : genOf 2 le_rfl 2 = 1 := by rw [genOf_two_eq_log (by decide)]; decide
    have hf3 : f2 3 = 1 := antimonoJump_vertebra (d := 2) le_rfl 0
    have hf2 : f2 2 = 1 := by
      have h := antimonoJump_shift_spine (d := 2) le_rfl 0 1 1 le_rfl (by decide) le_rfl
        (by simp [vertebra_zero]) ⟨0, rfl⟩
      simpa [f2, vertebra_zero] using h
    have hI : antimonoPoolIdx 2 le_rfl 2 = {1, 2, 3} := by
      have hne : genOf 2 le_rfl 2 ≠ 0 := by omega
      rw [antimonoPoolIdx_of_pos le_rfl hne, hgen]
      simp only [Nat.sub_self, vertebra_succ, vertebra_zero]
      have hp1 : laminarPath f2 f2_isLaminar.1 2 3 = [3, 2] := by
        rw [laminarPath_eq_cons _ _ (by decide) (by decide)]
        have hst : laminarStep f2 2 3 = 2 := by rw [laminarStep_of_lt _ (by rw [hf3]; decide)]
        rw [hst, laminarPath_eq_singleton]
      have hp2 : laminarPath f2 f2_isLaminar.1 1 2 = [2, 1] := by
        rw [laminarPath_eq_cons _ _ le_rfl (by decide)]
        have hst : laminarStep f2 1 2 = 1 := by rw [laminarStep_of_le _ (by rw [hf2]), hf2]
        rw [hst, laminarPath_eq_singleton]
      have hp3 : laminarPath f2 f2_isLaminar.1 1 1 = [1] := laminarPath_eq_singleton ..
      change (laminarPath f2 f2_isLaminar.1 2 3).toFinset ∪
        (laminarPath f2 f2_isLaminar.1 1 2).toFinset ∪
        (laminarPath f2 f2_isLaminar.1 1 1).toFinset = {1, 2, 3}
      rw [hp1, hp2, hp3]
      ext u; simp; omega
    rw [hI]
    decide
  · decide

/-- Literal `f_2` formula from `main.tex:694–696` (off by `-1` in both branches). -/
@[expose] def f2Literal (n : ℕ) : ℕ :=
  let t := genOf 2 le_rfl n
  if n = 2 ^ (t + 1) - 1 then
    n - (2 ^ t + 1)
  else
    n - 2 ^ gFun n

/-- Formalization note (`main.tex:694–696`): the literal `f_2` formula returns `0 ∉ ℕ_{≥ 1}` at
both `n = 2` (non-vertebra branch) and `n = 3` (vertebra branch). -/
theorem f2Literal_out_of_range : f2Literal 2 = 0 ∧ f2Literal 3 = 0 := by
  have hg2 : genOf 2 le_rfl 2 = 1 := by rw [genOf_two_eq_log (by decide)]; decide
  have hg3 : genOf 2 le_rfl 3 = 1 := by rw [genOf_two_eq_log (by decide)]; decide
  have hg1 : genOf 2 le_rfl 1 = 0 := by rw [genOf_two_eq_log (by decide)]; decide
  have hord2 : gFun 2 = 1 := by
    unfold gFun
    rw [orderFun_eq le_rfl (by decide), hg2]
    simp only [vertebra_succ, vertebra_zero, Nat.sub_self, show (2 : ℕ) ≠ 2 * 1 + 1 by decide,
      ↓reduceIte]
    rw [orderFun_eq le_rfl (by decide), hg1]
    simp [vertebra_zero]
  constructor
  · unfold f2Literal; simp [hg2, hord2]
  · unfold f2Literal; simp [hg3]

/-- Formalization note (`main.tex:704`): literal global antitonicity `∀ n < m, f_2(n) ≥ f_2(m)` is
false (`2 < 4`, `f_2(2) = 1 < 3 = f_2(4)`); the true invariant is Buldas–Laud laminarity
`IsLaminarJump f2`. -/
theorem f2_not_globally_antitone : ¬ ∀ n m, 2 ≤ n → n < m → f2 m ≤ f2 n := by
  intro hall
  have hf2 : f2 2 = 1 := by
    have h := antimonoJump_shift_spine (d := 2) le_rfl 0 1 1 le_rfl (by decide) le_rfl
      (by simp [vertebra_zero]) ⟨0, rfl⟩
    simpa [f2, vertebra_zero] using h
  have hf4 : f2 4 = 3 := by
    have h := antimonoJump_shift_spine (d := 2) le_rfl 1 1 1 le_rfl (by decide) le_rfl
      (by simp [vertebra_succ, vertebra_zero]) ⟨0, rfl⟩
    simpa [f2, vertebra_succ, vertebra_zero] using h
  have hle := hall 2 4 le_rfl (by decide)
  omega

/-! ## Optimal Antimonotone Binary Scheme (`G_ls3`, `main.tex:738–764`) -/

/-- Order function `h(n)` of `G_ls3` (`main.tex:745`). -/
@[expose] def hFun (n : ℕ) : ℕ := orderFun 3 (by decide) n

/-- Repaired optimal antimonotone jump function `f_3(n)` (`main.tex:741`, +1 repair). -/
@[expose] def f3 (n : ℕ) : ℕ := antimonoJump 3 (by decide) n

/-- `f3` satisfies Buldas–Laud laminarity (`IsLaminarJump`). -/
theorem f3_isLaminar : IsLaminarJump f3 := antimonoJump_isLaminar (by decide)

/-- Optimal antimonotone binary linking scheme graph `G_ls3` (`main.tex:738`). -/
@[expose] def ls3Graph : LinkingSchemeGraph LinVertex :=
  mkLaminarGraph f3 f3_isLaminar.1

/-- Certificate pool of `G_ls3` (`main.tex:758`). -/
@[expose] def ls3CertPool (n : ℕ) : Finset LinVertex :=
  antimonoCertPool 3 (by decide) n

/-- Digest pool of `G_ls3` (`main.tex:762`). -/
@[expose] def ls3DigestPool (n : ℕ) : Finset LinVertex :=
  antimonoDigestPool 3 (by decide) n

/-- `ls3CertPool` is a valid certificate pool for `G_ls3` (`main.tex:758`). -/
theorem ls3_certPool_valid : IsCertificatePool ls3Graph.toTPAG ls3CertPool :=
  antimono_certPool_valid (by decide)

/-- `ls3DigestPool` is a valid digest pool for `G_ls3` (`main.tex:762`). -/
theorem ls3_digestPool_valid : IsDigestPool ls3Graph.toTPAG ls3DigestPool :=
  antimono_digestPool_valid (by decide)

/-- Every vertex of `G_ls3` has out-degree `≤ 3` (`O(1)` worst-case edges; Table 1). -/
theorem ls3_outDegree_le_three (n : ℕ) :
    (ls3Graph.dag.outFinset (.node n)).card ≤ 3 :=
  laminar_outDegree_le_three f3 f3_isLaminar.1 n

/-- Total edges of `[G_ls3]_n` are at most `3 * n` (`O(n)` amortized edges; Table 1). -/
theorem ls3_edges_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (ls3Graph.dag.outFinset (.node m)).card ≤ 3 * n :=
  laminar_edges_le f3 f3_isLaminar.1 n

/-- **Positional Certificate Bound for `G_ls3` (`main.tex:760`)**:
For every `n ≥ 5`, `|N⁺(ls3CertPool n)| ≤ 7 * Nat.log 3 (2 * n) - 4`. -/
theorem ls3_certPool_card_le {n : ℕ} (hn : 5 ≤ n) :
    (ls3Graph.dag.outNbhdFinset (ls3CertPool n)).card ≤ 7 * Nat.log 3 (2 * n) - 4 := by
  have h := antimono_certPool_card_le (d := 3) (by decide)
    (by simp [vertebra_succ, vertebra_zero]; omega : vertebra 3 1 < n)
  rw [genOf_three_eq_log (by omega)] at h
  exact h

/-- **Exact Tightness for `G_ls3` (`main.tex:760`)**:
For every `t ≥ 2`, `|N⁺(ls3CertPool ((3^t - 1) / 2 + 1))| = 7 * t - 4`. -/
theorem ls3_certPool_card_sharp {t : ℕ} (ht : 2 ≤ t) :
    (ls3Graph.dag.outNbhdFinset (ls3CertPool ((3 ^ t - 1) / 2 + 1))).card = 7 * t - 4 := by
  have hpow : vertebra 3 (t - 1) + 1 = (3 ^ t - 1) / 2 + 1 := by
    rw [vertebra_three]
    have h1 : t - 1 + 1 = t := by omega
    rw [h1]
  have h := antimono_certPool_card_sharp (d := 3) (by decide) ht
  rw [hpow] at h
  exact h

/-- Literal `f_3` formula from `main.tex:741–743` (off by `-1` in both branches). -/
@[expose] def f3Literal (n : ℕ) : ℕ :=
  let t := genOf 3 (by decide) n
  if n = (3 ^ (t + 1) - 1) / 2 then
    n - (3 ^ t + 1)
  else
    n - ((3 ^ hFun n - 1) / 2 + 1)

/-- Formalization note (`main.tex:741–743`): the literal `f_3` formula returns `0 ∉ ℕ_{≥ 1}` at
both `n = 2` (non-vertebra branch) and `n = 4` (vertebra branch). -/
theorem f3Literal_out_of_range : f3Literal 2 = 0 ∧ f3Literal 4 = 0 := by
  have hg2 : genOf 3 (by decide) 2 = 1 := by rw [genOf_three_eq_log (by decide)]; decide
  have hg4 : genOf 3 (by decide) 4 = 1 := by rw [genOf_three_eq_log (by decide)]; decide
  have hg1 : genOf 3 (by decide) 1 = 0 := by rw [genOf_three_eq_log (by decide)]; decide
  have hord2 : hFun 2 = 1 := by
    unfold hFun
    rw [orderFun_eq (by decide) (by decide), hg2]
    simp only [vertebra_succ, vertebra_zero, Nat.sub_self, show (2 : ℕ) ≠ 3 * 1 + 1 by decide,
      ↓reduceIte]
    rw [orderFun_eq (by decide) (by decide), hg1]
    simp [vertebra_zero]
  constructor
  · unfold f3Literal; simp [hg2, hord2]
  · unfold f3Literal; simp [hg4]

/-- **Digest-pool redundancy witness at `p_24` (`main.tex:762`)**:
In `G_ls3`, vertices `p_17`, `p_22`, and `p_23` all belong to `ls3DigestPool 24`, yet no vertex
`p_m` with `m > 24` has an edge to any of them. -/
theorem ls3_p24_redundant :
    (∀ u ∈ ({17, 22, 23} : Finset ℕ), LinVertex.node u ∈ ls3DigestPool 24) ∧
    (∀ m, 24 < m → ∀ u ∈ ({17, 22, 23} : Finset ℕ),
      ¬ ls3Graph.dag.graph.Adj (.node m) (.node u)) := by
  have hV0 : vertebra 3 0 = 1 := vertebra_zero 3
  have hV1 : vertebra 3 1 = 4 := by simp [vertebra_succ, vertebra_zero]
  have hV2 : vertebra 3 2 = 13 := by simp [vertebra_succ, vertebra_zero]
  have hV3 : vertebra 3 3 = 40 := by simp [vertebra_succ, vertebra_zero]
  have hf3_2 : f3 2 = 1 := by
    simpa [f3, hV0] using antimonoJump_shift_spine (d := 3) (by decide) 0 1 1 le_rfl
      (by decide) le_rfl (by omega) ⟨0, rfl⟩
  have hf3_3 : f3 3 = 2 := by
    simpa [f3, hV0] using antimonoJump_shift_spine (d := 3) (by decide) 0 2 1 (by decide)
      (by decide) le_rfl (by omega) ⟨0, rfl⟩
  have hf3_8 : f3 8 = 4 := by
    simpa [f3, hV1] using antimonoJump_shift_spine (d := 3) (by decide) 1 1 4 le_rfl
      (by decide) (by decide) (by omega) ⟨1, rfl⟩
  have hf3_9 : f3 9 = 8 := by
    simpa [f3, hV1] using antimonoJump_shift_spine (d := 3) (by decide) 1 2 1 (by decide)
      (by decide) le_rfl (by omega) ⟨0, rfl⟩
  have hnon_1_4 : ∀ x, 1 < x → x < 4 → ¬ ∃ j, x = vertebra 3 j := by
    rintro x hx1 hx2 ⟨j, rfl⟩
    cases j with
    | zero => omega
    | succ k =>
      have hle : vertebra 3 1 ≤ vertebra 3 (k + 1) :=
        (vertebra_strictMono (by decide)).monotone (by omega)
      omega
  have hf3_10 : f3 10 = 9 := by
    have h := antimonoJump_shift_nonspine (d := 3) (by decide) 1 2 2 (by decide) (by decide)
      (by decide) (by omega) (hnon_1_4 2 (by decide) (by decide))
    have h1 : 2 * vertebra 3 1 + 2 = 10 := by omega
    rw [h1] at h; change f3 10 = 2 * vertebra 3 1 + f3 2 at h
    rw [hf3_2] at h; omega
  have hf3_11 : f3 11 = 10 := by
    have h := antimonoJump_shift_nonspine (d := 3) (by decide) 1 2 3 (by decide) (by decide)
      (by decide) (by omega) (hnon_1_4 3 (by decide) (by decide))
    have h1 : 2 * vertebra 3 1 + 3 = 11 := by omega
    rw [h1] at h; change f3 11 = 2 * vertebra 3 1 + f3 3 at h
    rw [hf3_3] at h; omega
  have hf3_12 : f3 12 = 8 := by
    simpa [f3, hV1] using antimonoJump_shift_spine (d := 3) (by decide) 1 2 4 (by decide)
      (by decide) (by decide) (by omega) ⟨1, rfl⟩
  have hnon_4_13 : ∀ x, 4 < x → x < 13 → ¬ ∃ j, x = vertebra 3 j := by
    rintro x hx1 hx2 ⟨j, rfl⟩
    rcases j with _ | _ | k
    · omega
    · change 4 < vertebra 3 1 at hx1; omega
    · have hle : vertebra 3 2 ≤ vertebra 3 (k + 1 + 1) :=
        (vertebra_strictMono (by decide)).monotone (by omega)
      omega
  have hf3_17 : f3 17 = 13 := by
    simpa [f3, hV2] using antimonoJump_shift_spine (d := 3) (by decide) 2 1 4 le_rfl
      (by decide) (by decide) (by omega) ⟨1, rfl⟩
  have hf3_21 : f3 21 = 17 := by
    have h := antimonoJump_shift_nonspine (d := 3) (by decide) 2 1 8 le_rfl (by decide)
      (by decide) (by omega) (hnon_4_13 8 (by decide) (by decide))
    have h1 : 1 * vertebra 3 2 + 8 = 21 := by omega
    rw [h1] at h; change f3 21 = 1 * vertebra 3 2 + f3 8 at h
    rw [hf3_8] at h; omega
  have hf3_22 : f3 22 = 21 := by
    have h := antimonoJump_shift_nonspine (d := 3) (by decide) 2 1 9 le_rfl (by decide)
      (by decide) (by omega) (hnon_4_13 9 (by decide) (by decide))
    have h1 : 1 * vertebra 3 2 + 9 = 22 := by omega
    rw [h1] at h; change f3 22 = 1 * vertebra 3 2 + f3 9 at h
    rw [hf3_9] at h; omega
  have hf3_23 : f3 23 = 22 := by
    have h := antimonoJump_shift_nonspine (d := 3) (by decide) 2 1 10 le_rfl (by decide)
      (by decide) (by omega) (hnon_4_13 10 (by decide) (by decide))
    have h1 : 1 * vertebra 3 2 + 10 = 23 := by omega
    rw [h1] at h; change f3 23 = 1 * vertebra 3 2 + f3 10 at h
    rw [hf3_10] at h; omega
  have hf3_24 : f3 24 = 23 := by
    have h := antimonoJump_shift_nonspine (d := 3) (by decide) 2 1 11 le_rfl (by decide)
      (by decide) (by omega) (hnon_4_13 11 (by decide) (by decide))
    have h1 : 1 * vertebra 3 2 + 11 = 24 := by omega
    rw [h1] at h; change f3 24 = 1 * vertebra 3 2 + f3 11 at h
    rw [hf3_11] at h; omega
  have hf3_25 : f3 25 = 21 := by
    have h := antimonoJump_shift_nonspine (d := 3) (by decide) 2 1 12 le_rfl (by decide)
      (by decide) (by omega) (hnon_4_13 12 (by decide) (by decide))
    have h1 : 1 * vertebra 3 2 + 12 = 25 := by omega
    rw [h1] at h; change f3 25 = 1 * vertebra 3 2 + f3 12 at h
    rw [hf3_12] at h; omega
  have hf3_26 : f3 26 = 13 := by
    simpa [f3, hV2] using antimonoJump_shift_spine (d := 3) (by decide) 2 1 13 le_rfl
      (by decide) (by decide) (by omega) ⟨2, rfl⟩
  constructor
  · have hg24 : genOf 3 (by decide) 24 = 3 := by rw [genOf_three_eq_log (by decide)]; decide
    have hpath24 : laminarPath f3 f3_isLaminar.1 13 24 = [24, 23, 22, 21, 17, 13] := by
      have s24 : laminarStep f3 13 24 = 23 := by rw [laminarStep_of_le _ (by omega), hf3_24]
      have s23 : laminarStep f3 13 23 = 22 := by rw [laminarStep_of_le _ (by omega), hf3_23]
      have s22 : laminarStep f3 13 22 = 21 := by rw [laminarStep_of_le _ (by omega), hf3_22]
      have s21 : laminarStep f3 13 21 = 17 := by rw [laminarStep_of_le _ (by omega), hf3_21]
      have s17 : laminarStep f3 13 17 = 13 := by rw [laminarStep_of_le _ (by omega), hf3_17]
      rw [laminarPath_eq_cons _ _ (by decide) (by decide), s24,
        laminarPath_eq_cons _ _ (by decide) (by decide), s23,
        laminarPath_eq_cons _ _ (by decide) (by decide), s22,
        laminarPath_eq_cons _ _ (by decide) (by decide), s21,
        laminarPath_eq_cons _ _ (by decide) (by decide), s17,
        laminarPath_eq_singleton]
    intro u hu
    have hne : genOf 3 (by decide) 24 ≠ 0 := by omega
    unfold ls3DigestPool
    rw [antimonoDigestPool_of_pos (by decide) hne, hg24]
    have hv2 : vertebra 3 (3 - 1) = 13 := hV2
    simp only [hv2, List.mem_toFinset, List.mem_map]
    refine ⟨u, ?_, rfl⟩
    change u ∈ laminarPath f3 f3_isLaminar.1 13 24
    rw [hpath24]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> decide
  · intro m hm u hu hadj
    change LinVertex.node u ∈ linExtensionOut (fun r => if 2 ≤ r then {f3 r} else ∅) (.node m)
      at hadj
    have h2 : 2 ≤ m := by omega
    rw [linExtensionOut_of_two_le _ h2] at hadj
    simp only [h2, ↓reduceIte, Finset.image_singleton,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hadj with (h | h) | h
    · cases h
    · have := LinVertex.node.inj h
      rcases hu with rfl | rfl | rfl <;> omega
    · have hu_eq : u = f3 m := LinVertex.node.inj h
      by_cases hm25 : m = 25
      · rw [hm25, hf3_25] at hu_eq; rcases hu with rfl | rfl | rfl <;> omega
      · by_cases hm26 : m = 26
        · rw [hm26, hf3_26] at hu_eq; rcases hu with rfl | rfl | rfl <;> omega
        · by_cases hm40 : m < 40
          · have hm_eq : m = 2 * vertebra 3 2 + (m - 26) := by simp [hV2]; omega
            have hge26 : 26 ≤ f3 m := by
              rw [hm_eq]
              by_cases hsp : ∃ j, m - 26 = vertebra 3 j
              · have h := antimonoJump_shift_spine (d := 3) (by decide) 2 2 (m - 26)
                  (by decide) (by decide) (by omega) (by simp [hV2]; omega) hsp
                change f3 (2 * vertebra 3 2 + (m - 26)) = 2 * vertebra 3 2 at h
                rw [h]; simp [hV2]
              · have h := antimonoJump_shift_nonspine (d := 3) (by decide) 2 2 (m - 26)
                  (by decide) (by decide) (by omega) (by simp [hV2]; omega) hsp
                change f3 (2 * vertebra 3 2 + (m - 26)) = 2 * vertebra 3 2 + f3 (m - 26) at h
                rw [h]; simp [hV2]
            rcases hu with rfl | rfl | rfl <;> omega
          · by_cases hm_eq40 : m = 40
            · have hf40 : f3 40 = 13 := by
                simpa [f3, hV3, hV2] using antimonoJump_vertebra (d := 3) (by decide) 2
              rw [hm_eq40, hf40] at hu_eq; rcases hu with rfl | rfl | rfl <;> omega
            · have hge40 : 40 ≤ f3 m := by
                have := antimonoJump_no_cross_vertebra (d := 3) (by decide) 3 m (by omega)
                simpa [f3, hV3] using this
              rcases hu with rfl | rfl | rfl <;> omega

/-! ## Crossover Threshold Between `G_ls3` and `G_ls2` (`main.tex:760`) -/

/-- Formalization note (`main.tex:760`): the paper's claim
`∀ n ≥ 128, 7⌊log₃(2n)⌋ - 4 < 5⌊log₂ n⌋ - 3` fails at `n = 365` (`38 < 37`) and `n = 4095`
(`52 < 52`). -/
theorem antimonotone_crossover_128_counterexample :
    (¬ 7 * Nat.log 3 (2 * 365) - 4 < 5 * Nat.log 2 365 - 3) ∧
    (¬ 7 * Nat.log 3 (2 * 4095) - 4 < 5 * Nat.log 2 4095 - 3) := by
  have h1 : Nat.log 3 (2 * 365) = 6 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by norm_num, by norm_num⟩
  have h2 : Nat.log 2 365 = 8 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by norm_num, by norm_num⟩
  have h3 : Nat.log 3 (2 * 4095) = 8 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by norm_num, by norm_num⟩
  have h4 : Nat.log 2 4095 = 11 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by norm_num, by norm_num⟩
  rw [h1, h2, h3, h4]
  decide

private theorem two_pow_le_three_pow_crossover :
    ∀ a, 12 ≤ a → 2 ^ (a + 2) ≤ 3 ^ ((5 * a) / 7 + 1) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    by_cases h19 : a < 19
    · interval_cases a <;> norm_num
    · have hih := ih (a - 7) (by omega) (by omega)
      have hdiv : (5 * a) / 7 + 1 = ((5 * (a - 7)) / 7 + 1) + 5 := by omega
      have hpow2 : 2 ^ (a + 2) = 2 ^ 7 * 2 ^ (a - 7 + 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow3 : 3 ^ ((5 * a) / 7 + 1) = 3 ^ 5 * 3 ^ ((5 * (a - 7)) / 7 + 1) := by
        rw [hdiv, add_comm, pow_add]
      rw [hpow2, hpow3]
      exact Nat.mul_le_mul (by norm_num : 2 ^ 7 ≤ 3 ^ 5) hih

/-- **Sharp Crossover Threshold (`main.tex:760`, repaired)**:
For every `n ≥ 4096`, `7 * Nat.log 3 (2 * n) - 4 < 5 * Nat.log 2 n - 3`, and `4096` is exact
(since `n = 4095` ties at `52 = 52`). -/
theorem antimonotone_crossover_4096 {n : ℕ} (hn : 4096 ≤ n) :
    7 * Nat.log 3 (2 * n) - 4 < 5 * Nat.log 2 n - 3 := by
  set a := Nat.log 2 n
  have ha12 : 12 ≤ a := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 12 ≤ n)
  have h2n_lt : 2 * n < 2 ^ (a + 2) := by
    have hlt : n < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by rw [pow_succ']
    omega
  have h2n_lt_3 : 2 * n < 3 ^ ((5 * a) / 7 + 1) :=
    lt_of_lt_of_le h2n_lt (two_pow_le_three_pow_crossover a ha12)
  have hlog3 : Nat.log 3 (2 * n) ≤ (5 * a) / 7 := by
    have hlt := Nat.log_lt_of_lt_pow (by omega : 2 * n ≠ 0) h2n_lt_3
    omega
  omega

end Papers.arxiv_2308_13836
