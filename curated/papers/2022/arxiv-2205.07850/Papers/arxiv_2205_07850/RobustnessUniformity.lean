module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Heddes, Igor Nunes, Tony Givargis,
   Alexandru Nicolau, Alex Veidenbaum, "Hyperdimensional Hashing: A Robust and Efficient Dynamic
   Hash Table", arXiv:2205.07850, https://arxiv.org/abs/2205.07850. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07850.CircularHypervectors
public import Papers.arxiv_2205_07850.Defs
public import Papers.arxiv_2205_07850.HashingAlgorithms
public import Papers.arxiv_2205_07850.HypervectorGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Flip Robustness, Pearson's $\chi^2$ Uniformity, and Witnesses (`arXiv:2205.07850`)

Formalizes Section 5.3 (Robustness and Pearson's $\chi^2$ goodness-of-fit uniformity) and
unconditional non-degenerate intended-domain witnesses for
`main.tex` (`arXiv:2205.07850`) under standard Lean axioms:

* **Zero-mismatch bit-flip robustness theorems** (`main.tex:215, 315, 476-481`):
  - Per-vector error bound (`hdHash_zero_mismatch_of_per_vector_bit_flips`): if every server
    hypervector suffers `≤ bS` bit flips and the request suffers `≤ bR` bit flips with
    `2 * (bS + bR) < Δ`, then the clean server `s*` remains the unique noisy assignment under
    both bipolar cosine similarity and inverse Hamming similarity.
  - Total server burst-error bound (`hdHash_zero_mismatch_of_total_server_bit_flips`): if the
    total bit flips across all server hypervectors is `≤ B < Δ` (clean request), `s*` remains
    the unique noisy assignment.
  - Specialization to even and odd circular-hypervector codebooks (`hdHash_circular_zero_mismatch`,
    `hdHash_oddCircular_zero_mismatch`).
* **Pearson's $\chi^2$ goodness-of-fit statistic** (`main.tex:482-486`):
  nonnegativity, exact characterization `χ² = 0 ↔` perfect uniformity, second-moment closed
  form, sharp worst-case upper bound `|R| * (|S| - 1)` with equality iff all requests hit one
  server, and exact invariance under zero-mismatch bit errors.
* **Unconditional non-degenerate witnesses**:
  concrete Figure 1 / Figure 2 12-node circular-hypervector HD hashing instance (`d = 24`,
  `h = 6`, `w = 2`, 3 servers, 2 requests, tolerating bit-flip noise with 0 mismatches and
  preserved `χ²`), concrete odd-cardinality (`n = 5`) Footnote 1 instance, and concrete
  probabilistic random-flip expectation instance (`d = 10`, `h = 3`, `k = 2`).
-/

public section

namespace Papers.arxiv_2205_07850

/-! ### 1. Zero-Mismatch Bit-Flip Robustness Theorems -/

/-- Per-vector bit-flip robustness (`main.tex:315, 478-480`):
if server `s* ∈ servers` has Hamming separation margin `Δ` from all other servers, and memory
errors flip at most `bS` bits in each server hypervector and `bR` bits in the request hypervector
with `2 * (bS + bR) < Δ`, then `s*` remains the unique noisy HD assignment under bipolar cosine
similarity, linear inverse Hamming similarity, and reciprocal inverse Hamming similarity. -/
theorem hdHash_zero_mismatch_of_per_vector_bit_flips {S : Type*} {d Δ bS bR : ℕ} (hd : 0 < d)
    {servers : Finset S} {cS uS : S → Hypervector d} {cR uR : Hypervector d} {sStar : S}
    (hsStar : sStar ∈ servers)
    (hmargin : ∀ s ∈ servers, s ≠ sStar →
      hammingDist (cS sStar) cR + Δ ≤ hammingDist (cS s) cR)
    (herrS : ∀ s ∈ servers, hammingDist (uS s) (cS s) ≤ bS)
    (herrR : hammingDist uR cR ≤ bR)
    (hgap : 2 * (bS + bR) < Δ) :
    IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ uR) bipolarCosSim () sStar ∧
      IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ uR) invHammingSim () sStar ∧
      IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ uR) recipHammingSim () sStar := by
  have hham : ∀ s ∈ servers, s ≠ sStar → hammingDist (uS sStar) uR < hammingDist (uS s) uR := by
    intro s hs hne
    have hupper : hammingDist (uS sStar) uR ≤ hammingDist (cS sStar) cR + bS + bR := by
      have htri1 := hammingDist_triangle (uS sStar) (cS sStar) uR
      have htri2 := hammingDist_triangle (cS sStar) cR uR
      have hS := herrS sStar hsStar
      rw [hammingDist_comm cR uR] at htri2
      omega
    have hlower : hammingDist (cS s) cR ≤ hammingDist (uS s) uR + bS + bR := by
      have htri1 := hammingDist_triangle (cS s) (uS s) cR
      have htri2 := hammingDist_triangle (uS s) uR cR
      have hS := herrS s hs
      rw [hammingDist_comm (cS s) (uS s)] at htri1
      omega
    have hsep := hmargin s hs hne
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [isStrictNoisyHDAssignment_iff]
    exact ⟨hsStar, fun s hs hne ↦
      (bipolarCosSim_lt_iff_hammingDist_gt hd _ _ _ _).mpr (hham s hs hne)⟩
  · rw [isStrictNoisyHDAssignment_iff]
    exact ⟨hsStar, fun s hs hne ↦
      (invHammingSim_lt_iff_hammingDist_gt _ _ _ _).mpr (hham s hs hne)⟩
  · rw [isStrictNoisyHDAssignment_iff]
    exact ⟨hsStar, fun s hs hne ↦
      (recipHammingSim_lt_iff_hammingDist_gt _ _ _ _).mpr (hham s hs hne)⟩

/-- Total server burst-error robustness (`main.tex:315, 478-480`):
with a clean request hypervector `cR`, if the total number of bit errors summed across all
server hypervectors in `servers` is at most `B < Δ`, then `s*` remains the unique noisy HD
assignment under all three similarity metrics. -/
theorem hdHash_zero_mismatch_of_total_server_bit_flips {S : Type*}
    {d Δ B : ℕ} (hd : 0 < d) {servers : Finset S} {cS uS : S → Hypervector d}
    {cR : Hypervector d} {sStar : S}
    (hsStar : sStar ∈ servers)
    (hmargin : ∀ s ∈ servers, s ≠ sStar →
      hammingDist (cS sStar) cR + Δ ≤ hammingDist (cS s) cR)
    (herrTot : ∑ s ∈ servers, hammingDist (uS s) (cS s) ≤ B)
    (hgap : B < Δ) :
    IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ cR) bipolarCosSim () sStar ∧
      IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ cR) invHammingSim () sStar ∧
      IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ cR) recipHammingSim () sStar := by
  classical
  have hham : ∀ s ∈ servers, s ≠ sStar → hammingDist (uS sStar) cR < hammingDist (uS s) cR := by
    intro s hs hne
    have hpair_le :
        hammingDist (uS sStar) (cS sStar) + hammingDist (uS s) (cS s) ≤
          ∑ x ∈ servers, hammingDist (uS x) (cS x) := by
      have hsub : ({sStar, s} : Finset S) ⊆ servers := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hsStar
        · rw [Finset.mem_singleton.mp hx2]; exact hs
      calc
        hammingDist (uS sStar) (cS sStar) + hammingDist (uS s) (cS s)
          = ∑ x ∈ ({sStar, s} : Finset S), hammingDist (uS x) (cS x) := by
            rw [Finset.sum_pair hne.symm]
        _ ≤ ∑ x ∈ servers, hammingDist (uS x) (cS x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
    have htri1 := hammingDist_triangle (uS sStar) (cS sStar) cR
    have htri2 := hammingDist_triangle (cS s) (uS s) cR
    rw [hammingDist_comm (cS s) (uS s)] at htri2
    have hsep := hmargin s hs hne
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [isStrictNoisyHDAssignment_iff]
    exact ⟨hsStar, fun s hs hne ↦
      (bipolarCosSim_lt_iff_hammingDist_gt hd _ _ _ _).mpr (hham s hs hne)⟩
  · rw [isStrictNoisyHDAssignment_iff]
    exact ⟨hsStar, fun s hs hne ↦
      (invHammingSim_lt_iff_hammingDist_gt _ _ _ _).mpr (hham s hs hne)⟩
  · rw [isStrictNoisyHDAssignment_iff]
    exact ⟨hsStar, fun s hs hne ↦
      (recipHammingSim_lt_iff_hammingDist_gt _ _ _ _).mpr (hham s hs hne)⟩

/-- Zero-mismatch noise robustness for even-cardinality circular-hypervector HD hashing
(`main.tex:381, 478-480`): under disjoint equal-weight supports of weight `w`, whenever server
`s*` is strictly closer on the circle `Fin (2 * h)` than every other server, the clean Hamming
margin is at least `w`, so any per-vector bit errors satisfying `2 * (bS + bR) < w` produce
zero mismatches. -/
theorem hdHash_circular_zero_mismatch {S R : Type*} {h d w bS bR : ℕ}
    (hh : 0 < h) (hd : 0 < d) {servers : Finset S} (c₀ : Hypervector d)
    {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t)
    (hS : S → ℕ) (hR : R → ℕ) (r : R) {sStar : S} (hsStar : sStar ∈ servers)
    (hstrictCyc : ∀ s ∈ servers, s ≠ sStar →
      cycDist (⟨hS sStar % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
          ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ <
        cycDist (⟨hS s % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
          ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩)
    {uS : S → Hypervector d} {uR : Hypervector d}
    (herrS : ∀ s ∈ servers,
      hammingDist (uS s) (hdEncode (by omega : 0 < 2 * h) (circularHypervectors c₀ t) hS s) ≤ bS)
    (herrR :
      hammingDist uR (hdEncode (by omega : 0 < 2 * h) (circularHypervectors c₀ t) hR r) ≤ bR)
    (hgap : 2 * (bS + bR) < w) :
    IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ uR) bipolarCosSim () sStar := by
  have hmargin : ∀ s ∈ servers, s ≠ sStar →
      hammingDist (hdEncode (by omega : 0 < 2 * h) (circularHypervectors c₀ t) hS sStar)
          (hdEncode (by omega : 0 < 2 * h) (circularHypervectors c₀ t) hR r) + w ≤
        hammingDist (hdEncode (by omega : 0 < 2 * h) (circularHypervectors c₀ t) hS s)
          (hdEncode (by omega : 0 < 2 * h) (circularHypervectors c₀ t) hR r) := by
    intro s hs hne
    rw [hdEncode_eq, hdEncode_eq, hdEncode_eq, circularHypervectors_hammingDist_eq c₀ ht,
      circularHypervectors_hammingDist_eq c₀ ht]
    have hlt := hstrictCyc s hs hne
    have hle :
        cycDist (⟨hS sStar % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
            ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ + 1 ≤
          cycDist (⟨hS s % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
            ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ := hlt
    calc
      w * cycDist (⟨hS sStar % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
            ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ + w
        = w * (cycDist (⟨hS sStar % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
            ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ + 1) := by ring
      _ ≤ w * cycDist (⟨hS s % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
            ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ := Nat.mul_le_mul_left w hle
  exact (hdHash_zero_mismatch_of_per_vector_bit_flips hd hsStar hmargin herrS herrR hgap).1

/-- Zero-mismatch noise robustness for repaired Footnote 1 odd/arbitrary-cardinality
circular-hypervector HD hashing (`main.tex:439, 478-480`): margin is at least `2 * w`, so any
per-vector bit errors with `2 * (bS + bR) < 2 * w` produce zero mismatches. -/
theorem hdHash_oddCircular_zero_mismatch {S R : Type*} {n d w bS bR : ℕ}
    (hn : 0 < n) (hd : 0 < d) {servers : Finset S} (c₀ : Hypervector d)
    {t : Fin n → Hypervector d} (ht : HasDisjointEqualSupports w t)
    (hS : S → ℕ) (hR : R → ℕ) (r : R) {sStar : S} (hsStar : sStar ∈ servers)
    (hstrictCyc : ∀ s ∈ servers, s ≠ sStar →
      cycDist (⟨hS sStar % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩ <
        cycDist (⟨hS s % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩)
    {uS : S → Hypervector d} {uR : Hypervector d}
    (herrS : ∀ s ∈ servers,
      hammingDist (uS s) (hdEncode hn (oddCircularHypervectors c₀ t) hS s) ≤ bS)
    (herrR :
      hammingDist uR (hdEncode hn (oddCircularHypervectors c₀ t) hR r) ≤ bR)
    (hgap : 2 * (bS + bR) < 2 * w) :
    IsStrictNoisyHDAssignment servers uS (fun _ : Unit ↦ uR) bipolarCosSim () sStar := by
  have hmargin : ∀ s ∈ servers, s ≠ sStar →
      hammingDist (hdEncode hn (oddCircularHypervectors c₀ t) hS sStar)
          (hdEncode hn (oddCircularHypervectors c₀ t) hR r) + 2 * w ≤
        hammingDist (hdEncode hn (oddCircularHypervectors c₀ t) hS s)
          (hdEncode hn (oddCircularHypervectors c₀ t) hR r) := by
    intro s hs hne
    rw [hdEncode_eq, hdEncode_eq, hdEncode_eq, oddCircularHypervectors_hammingDist_eq c₀ ht,
      oddCircularHypervectors_hammingDist_eq c₀ ht]
    have hlt := hstrictCyc s hs hne
    have hle :
        cycDist (⟨hS sStar % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩ + 1 ≤
          cycDist (⟨hS s % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩ := hlt
    calc
      2 * w * cycDist (⟨hS sStar % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩ +
          2 * w
        = 2 * w * (cycDist (⟨hS sStar % n, Nat.mod_lt _ hn⟩ : Fin n)
            ⟨hR r % n, Nat.mod_lt _ hn⟩ + 1) := by ring
      _ ≤ 2 * w * cycDist (⟨hS s % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩ :=
        Nat.mul_le_mul_left (2 * w) hle
  exact (hdHash_zero_mismatch_of_per_vector_bit_flips hd hsStar hmargin herrS herrR hgap).1

/-! ### 2. Pearson's $\chi^2$ Goodness-of-Fit Uniformity Statistic (`main.tex:482-486`) -/

/-- Total request conservation: when every request in `requests` maps into `servers`, the sum
of server loads `∑_{s ∈ S} R(s)` equals `|R|`. -/
theorem sum_serverLoad_eq_card {S R : Type*} [DecidableEq S] {servers : Finset S}
    {requests : Finset R} {assign : R → S} (hmap : ∀ r ∈ requests, assign r ∈ servers) :
    ∑ s ∈ servers, serverLoad requests assign s = requests.card := by
  classical
  simp_rw [serverLoad_eq]
  have hdisj : (servers : Set S).PairwiseDisjoint
      (fun s ↦ requests.filter (fun r ↦ assign r = s)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext r
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hr, _⟩; exact hr
  · intro hr; exact ⟨assign r, hmap r hr, hr, rfl⟩

/-- Nonnegativity of Pearson's $\chi^2$ statistic (`main.tex:484`). -/
theorem pearsonChiSquared_nonneg {S R : Type*} [DecidableEq S] {servers : Finset S}
    {requests : Finset R} (hS : servers.Nonempty) (hR : requests.Nonempty) (assign : R → S) :
    0 ≤ pearsonChiSquared servers requests assign := by
  rw [pearsonChiSquared_eq]
  have hE : (0 : ℝ) < (requests.card : ℝ) / (servers.card : ℝ) := by
    have hS_pos : (0 : ℝ) < (servers.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hR_pos : (0 : ℝ) < (requests.card : ℝ) := Nat.cast_pos.mpr hR.card_pos
    positivity
  refine Finset.sum_nonneg fun s _ ↦ ?_
  positivity

/-- Exact uniformity characterization (`main.tex:482-486`):
`χ² = 0` if and only if every server receives exactly the uniform load `|R| / |S|`. -/
theorem pearsonChiSquared_eq_zero_iff {S R : Type*} [DecidableEq S] {servers : Finset S}
    {requests : Finset R} (hS : servers.Nonempty) (hR : requests.Nonempty) (assign : R → S) :
    pearsonChiSquared servers requests assign = 0 ↔
      ∀ s ∈ servers, (serverLoad requests assign s : ℝ) =
        (requests.card : ℝ) / (servers.card : ℝ) := by
  rw [pearsonChiSquared_eq]
  set E : ℝ := (requests.card : ℝ) / (servers.card : ℝ)
  have hE : (0 : ℝ) < E := by
    have hS_pos : (0 : ℝ) < (servers.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hR_pos : (0 : ℝ) < (requests.card : ℝ) := Nat.cast_pos.mpr hR.card_pos
    positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ by positivity)]
  constructor
  · intro h s hs
    have hterm := h s hs
    rw [div_eq_zero_iff] at hterm
    rcases hterm with hsq | hE0
    · linarith [sq_eq_zero_iff.mp hsq]
    · exact absurd hE0 hE.ne'
  · intro h s hs
    rw [h s hs, sub_self, zero_pow (by norm_num), zero_div]

/-- Second-moment closed form of Pearson's $\chi^2$ statistic (`main.tex:484`):
`χ² = (|S| / |R|) * ∑_{s ∈ S} R(s)² - |R|`. -/
theorem pearsonChiSquared_eq_second_moment {S R : Type*} [DecidableEq S] {servers : Finset S}
    {requests : Finset R} (hS : servers.Nonempty) (hR : requests.Nonempty) {assign : R → S}
    (hmap : ∀ r ∈ requests, assign r ∈ servers) :
    pearsonChiSquared servers requests assign =
      ((servers.card : ℝ) / (requests.card : ℝ)) *
          (∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2) -
        (requests.card : ℝ) := by
  rw [pearsonChiSquared_eq]
  set E : ℝ := (requests.card : ℝ) / (servers.card : ℝ)
  have hS_ne : (servers.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hR_ne : (requests.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.card_pos.ne'
  have hE_ne : E ≠ 0 := div_ne_zero hR_ne hS_ne
  have hsum_load : ∑ s ∈ servers, (serverLoad requests assign s : ℝ) = (requests.card : ℝ) := by
    exact_mod_cast sum_serverLoad_eq_card hmap
  have hexpand : ∀ s ∈ servers,
      ((serverLoad requests assign s : ℝ) - E) ^ 2 / E =
        (serverLoad requests assign s : ℝ) ^ 2 / E - 2 * (serverLoad requests assign s : ℝ) +
          E := by
    intro s _
    field_simp [hE_ne]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, hsum_load, Finset.sum_const, nsmul_eq_mul]
  have hSE : (servers.card : ℝ) * E = (requests.card : ℝ) := by
    simp only [E]
    field_simp [hS_ne]
  rw [hSE]
  have hinv : (∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2) / E =
      ((servers.card : ℝ) / (requests.card : ℝ)) *
        (∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2) := by
    simp only [E]
    field_simp [hS_ne, hR_ne]
  rw [hinv]
  ring

/-- Sharp upper bound on Pearson's $\chi^2$ statistic (`main.tex:484`):
`χ² ≤ |R| * (|S| - 1)`. -/
theorem pearsonChiSquared_le_max {S R : Type*} [DecidableEq S] {servers : Finset S}
    {requests : Finset R} (hS : servers.Nonempty) (hR : requests.Nonempty) {assign : R → S}
    (hmap : ∀ r ∈ requests, assign r ∈ servers) :
    pearsonChiSquared servers requests assign ≤
      (requests.card : ℝ) * ((servers.card : ℝ) - 1) := by
  rw [pearsonChiSquared_eq_second_moment hS hR hmap]
  have hR_pos : (0 : ℝ) < (requests.card : ℝ) := Nat.cast_pos.mpr hR.card_pos
  have hS_nonneg : (0 : ℝ) ≤ (servers.card : ℝ) := Nat.cast_nonneg _
  have hsum_load : ∑ s ∈ servers, (serverLoad requests assign s : ℝ) = (requests.card : ℝ) := by
    exact_mod_cast sum_serverLoad_eq_card hmap
  have hsq_le :
      ∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2 ≤
        (requests.card : ℝ) * (requests.card : ℝ) := by
    calc
      ∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2
        ≤ ∑ s ∈ servers, (requests.card : ℝ) * (serverLoad requests assign s : ℝ) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hle : serverLoad requests assign s ≤ requests.card := by
              rw [serverLoad_eq]
              exact Finset.card_filter_le requests _
            have hler : (serverLoad requests assign s : ℝ) ≤ (requests.card : ℝ) := by
              exact_mod_cast hle
            have hnonneg : (0 : ℝ) ≤ (serverLoad requests assign s : ℝ) := Nat.cast_nonneg _
            nlinarith
      _ = (requests.card : ℝ) * ∑ s ∈ servers, (serverLoad requests assign s : ℝ) := by
            rw [← Finset.mul_sum]
      _ = (requests.card : ℝ) * (requests.card : ℝ) := by rw [hsum_load]
  have hdiv_nonneg : (0 : ℝ) ≤ (servers.card : ℝ) / (requests.card : ℝ) := by positivity
  calc
    ((servers.card : ℝ) / (requests.card : ℝ)) *
        (∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2) - (requests.card : ℝ)
      ≤ ((servers.card : ℝ) / (requests.card : ℝ)) *
          ((requests.card : ℝ) * (requests.card : ℝ)) - (requests.card : ℝ) := by
            gcongr
    _ = (requests.card : ℝ) * ((servers.card : ℝ) - 1) := by
          field_simp [hR_pos.ne']

/-- Worst-case concentration characterization: `χ² = |R| * (|S| - 1)` if and only if all
requests in `requests` are mapped to a single server `s₀ ∈ servers`. -/
theorem pearsonChiSquared_eq_max_iff {S R : Type*} [DecidableEq S] {servers : Finset S}
    {requests : Finset R} (hS : servers.Nonempty) (hR : requests.Nonempty) {assign : R → S}
    (hmap : ∀ r ∈ requests, assign r ∈ servers) :
    pearsonChiSquared servers requests assign =
        (requests.card : ℝ) * ((servers.card : ℝ) - 1) ↔
      ∃ s₀ ∈ servers, ∀ r ∈ requests, assign r = s₀ := by
  have hR_pos : (0 : ℝ) < (requests.card : ℝ) := Nat.cast_pos.mpr hR.card_pos
  have hS_pos : (0 : ℝ) < (servers.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_load : ∑ s ∈ servers, (serverLoad requests assign s : ℝ) = (requests.card : ℝ) := by
    exact_mod_cast sum_serverLoad_eq_card hmap
  rw [pearsonChiSquared_eq_second_moment hS hR hmap]
  constructor
  · intro heq
    have hsq_eq :
        ∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2 =
          (requests.card : ℝ) * (requests.card : ℝ) := by
      have h1 :
          ((servers.card : ℝ) / (requests.card : ℝ)) *
              (∑ s ∈ servers, (serverLoad requests assign s : ℝ) ^ 2) =
            (requests.card : ℝ) * (servers.card : ℝ) := by linarith
      have h2 := congr_arg (fun x ↦ ((requests.card : ℝ) / (servers.card : ℝ)) * x) h1
      field_simp [hR_pos.ne', hS_pos.ne'] at h2
      linarith
    have hdiff_zero :
        ∑ s ∈ servers,
            ((requests.card : ℝ) - (serverLoad requests assign s : ℝ)) *
              (serverLoad requests assign s : ℝ) = 0 := by
      have hterm : ∀ s ∈ servers,
          ((requests.card : ℝ) - (serverLoad requests assign s : ℝ)) *
              (serverLoad requests assign s : ℝ) =
            (requests.card : ℝ) * (serverLoad requests assign s : ℝ) -
              (serverLoad requests assign s : ℝ) ^ 2 := fun s _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_load,
        hsq_eq, sub_self]
    have hnonneg : ∀ s ∈ servers,
        0 ≤ ((requests.card : ℝ) - (serverLoad requests assign s : ℝ)) *
          (serverLoad requests assign s : ℝ) := by
      intro s _
      have hle : (serverLoad requests assign s : ℝ) ≤ (requests.card : ℝ) := by
        rw [serverLoad_eq]; exact_mod_cast Finset.card_filter_le requests _
      have h0 : (0 : ℝ) ≤ (serverLoad requests assign s : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero
    obtain ⟨r₀, hr₀⟩ := hR
    refine ⟨assign r₀, hmap r₀ hr₀, ?_⟩
    have hpos_load : 0 < serverLoad requests assign (assign r₀) := by
      rw [serverLoad_eq]
      exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, rfl⟩⟩
    have hterm0 := hall (assign r₀) (hmap r₀ hr₀)
    have hpos_r : (0 : ℝ) < (serverLoad requests assign (assign r₀) : ℝ) :=
      Nat.cast_pos.mpr hpos_load
    rcases mul_eq_zero.mp hterm0 with hfull | hzero
    · have hcard_eq : serverLoad requests assign (assign r₀) = requests.card := by
        have hcast : (serverLoad requests assign (assign r₀) : ℝ) = (requests.card : ℝ) := by
          linarith
        exact_mod_cast hcast
      rw [serverLoad_eq] at hcard_eq
      have hfilt_eq : requests.filter (fun r ↦ assign r = assign r₀) = requests :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard_eq])
      intro r hr
      have hmem : r ∈ requests.filter (fun r ↦ assign r = assign r₀) := by
        rw [hfilt_eq]; exact hr
      exact (Finset.mem_filter.mp hmem).2
    · linarith
  · rintro ⟨s₀, hs₀, hall⟩
    have hload : ∀ s ∈ servers,
        (serverLoad requests assign s : ℝ) ^ 2 =
          if s = s₀ then (requests.card : ℝ) ^ 2 else 0 := by
      intro s _
      rw [serverLoad_eq]
      by_cases heq : s = s₀
      · subst heq
        have hfilt : requests.filter (fun r ↦ assign r = s) = requests := by
          ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall r
        rw [hfilt]; simp
      · have hfilt : requests.filter (fun r ↦ assign r = s) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hr hassign
          exact heq (hassign.symm.trans (hall r hr))
        rw [hfilt]; simp [heq]
    rw [Finset.sum_congr rfl hload, Finset.sum_ite_eq' servers s₀]
    simp only [hs₀, ↓reduceIte]
    field_simp [hR_pos.ne']

/-- Zero-mismatch preservation of server loads and Pearson's $\chi^2$ uniformity under noise
(`main.tex:480, 486`): when every request `r ∈ requests` retains its clean server as the unique
noisy HD assignment, noisy HD hashing produces zero mismatches and an identical `χ²` statistic. -/
theorem hdHash_zero_mismatch_preserves_chiSquared {S R : Type*} [DecidableEq S] {d : ℕ}
    {servers : Finset S} {requests : Finset R} {uS : S → Hypervector d} {uR : R → Hypervector d}
    {sim : Hypervector d → Hypervector d → ℝ} {cleanAssign noisyAssign : R → S}
    (hstrict : ∀ r ∈ requests, IsStrictNoisyHDAssignment servers uS uR sim r (cleanAssign r))
    (hnoisy : ∀ r ∈ requests, IsNoisyHDAssignment servers uS uR sim r (noisyAssign r)) :
    (∀ r ∈ requests, noisyAssign r = cleanAssign r) ∧
      (∀ s : S, serverLoad requests noisyAssign s = serverLoad requests cleanAssign s) ∧
      pearsonChiSquared servers requests noisyAssign =
        pearsonChiSquared servers requests cleanAssign := by
  have heq : ∀ r ∈ requests, noisyAssign r = cleanAssign r := fun r hr ↦
    (hstrict r hr).eq_of_isNoisyHDAssignment (hnoisy r hr)
  have hload : ∀ s : S, serverLoad requests noisyAssign s = serverLoad requests cleanAssign s := by
    intro s
    rw [serverLoad_eq, serverLoad_eq]
    congr 1
    exact Finset.filter_congr fun r hr ↦ by rw [heq r hr]
  refine ⟨heq, hload, ?_⟩
  rw [pearsonChiSquared_eq, pearsonChiSquared_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hload s]

/-! ### 3. Unconditional Non-Degenerate Intended-Domain Witnesses -/

/-- Unconditional non-degenerate Figure 1 / Figure 2 witness (`main.tex:361-365, 392-399, 478-486`):
constructs a 12-node circular-hypervector codebook (`h = 6`, `n = 12`, `d = 24`, `w = 2`) using
half-space disjoint blocks (`canonicalHalfBlockTransforms 6 2`), places 3 servers at circle
positions `1, 4, 10` and 2 requests at positions `11, 5`, and verifies:
1. Disjoint equal-weight supports (`w = 2`), wrap-around continuity (`hammingDist = 2`), and
   antipodal orthogonality (`bipolarCosSim = 0`).
2. Clean HD hashing strictly maps request `0` (node `11`) to server `2` (node `10`, closer than
   server `0` at node `1` across the circle seam!) and request `1` (node `5`) to server `1`
   (node `4`).
3. Under a 1-bit memory flip (`B = 1 < 2`) on server `2`, both requests retain their exact
   unique assignments (0 mismatches) and identical Pearson's `χ²` statistic. -/
theorem witness_figure1_figure2_hd_hashing :
    let c₀ : Hypervector 24 := 0
    let t := canonicalHalfBlockTransforms 6 2
    let C := circularHypervectors c₀ t
    let servers : Finset (Fin 3) := Finset.univ
    let requests : Finset (Fin 2) := Finset.univ
    let hS : Fin 3 → ℕ := fun s ↦ if s = 0 then 1 else if s = 1 then 4 else 10
    let hR : Fin 2 → ℕ := fun r ↦ if r = 0 then 11 else 5
    let cleanAssign : Fin 2 → Fin 3 := fun r ↦ if r = 0 then 2 else 1
    let flip0 : Hypervector 24 := fun k ↦ if k.val = 0 then 1 else 0
    let uS : Fin 3 → Hypervector 24 := fun s ↦
      if s = 2 then hdEncode (by omega : 0 < 12) C hS s + flip0
      else hdEncode (by omega : 0 < 12) C hS s
    let uR : Fin 2 → Hypervector 24 := fun r ↦ hdEncode (by omega : 0 < 12) C hR r
    HasDisjointEqualSupports 2 t ∧
      hammingDist (C ⟨11, by omega⟩) (C ⟨0, by omega⟩) = 2 ∧
      bipolarCosSim (C ⟨0, by omega⟩) (C ⟨6, by omega⟩) = 0 ∧
      (∀ r ∈ requests,
        IsStrictNoisyHDAssignment servers uS uR bipolarCosSim r (cleanAssign r)) ∧
      (∀ noisyAssign : Fin 2 → Fin 3,
        (∀ r ∈ requests, IsNoisyHDAssignment servers uS uR bipolarCosSim r (noisyAssign r)) →
        (∀ r ∈ requests, noisyAssign r = cleanAssign r) ∧
        pearsonChiSquared servers requests noisyAssign =
          pearsonChiSquared servers requests cleanAssign) := by
  intro c₀ t C servers requests hS hR cleanAssign flip0 uS uR
  have ht : HasDisjointEqualSupports 2 t :=
    hasDisjointEqualSupports_canonicalHalfBlockTransforms 6 2
  have hwrap : hammingDist (C ⟨11, by omega⟩) (C ⟨0, by omega⟩) = 2 :=
    circularHypervectors_wraparound_hammingDist (h := 6) (by omega) c₀ ht
  have horth : bipolarCosSim (C ⟨0, by omega⟩) (C ⟨6, by omega⟩) = 0 :=
    circularHypervectors_antipodal_orthogonal (h := 6) (w := 2) (by omega) (by omega) c₀ ht
  have hflip_norm : hammingNorm flip0 = 1 := by
    change (Finset.univ.filter (fun k : Fin 24 ↦ flip0 k ≠ 0)).card = 1
    have hfilt : Finset.univ.filter (fun k : Fin 24 ↦ flip0 k ≠ 0) = {⟨0, by omega⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        flip0]
      split_ifs with hk <;> simp [hk]
    rw [hfilt, Finset.card_singleton]
  have herrTot :
      ∑ s ∈ servers, hammingDist (uS s) (hdEncode (by omega : 0 < 12) C hS s) ≤ 1 := by
    have hterm : ∀ s ∈ servers,
        hammingDist (uS s) (hdEncode (by omega : 0 < 12) C hS s) = if s = 2 then 1 else 0 := by
      intro s _
      by_cases hs : s = 2
      · subst hs
        dsimp only [uS]
        simp only [↓reduceIte, hammingDist_eq_hammingNorm_add]
        have hadd : (hdEncode (by omega : 0 < 12) C hS 2 + flip0) +
            hdEncode (by omega : 0 < 12) C hS 2 = flip0 := by
          calc
            (hdEncode (by omega : 0 < 12) C hS 2 + flip0) +
                hdEncode (by omega : 0 < 12) C hS 2
              = (hdEncode (by omega : 0 < 12) C hS 2 +
                  hdEncode (by omega : 0 < 12) C hS 2) + flip0 := by abel
            _ = flip0 := by rw [hypervector_add_self, zero_add]
        rw [hadd, hflip_norm]
      · dsimp only [uS]
        simp only [hs, ↓reduceIte, hammingDist_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' servers 2]
    simp [servers]
  have hstrict :
      ∀ r ∈ requests, IsStrictNoisyHDAssignment servers uS uR bipolarCosSim r (cleanAssign r) := by
    intro r _
    have hmargin : ∀ s ∈ servers, s ≠ cleanAssign r →
        hammingDist (hdEncode (by omega : 0 < 12) C hS (cleanAssign r)) (uR r) + 2 ≤
          hammingDist (hdEncode (by omega : 0 < 12) C hS s) (uR r) := by
      intro s _ hne
      dsimp only [uR]
      rw [hdEncode_eq, hdEncode_eq, hdEncode_eq, circularHypervectors_hammingDist_eq c₀ ht,
        circularHypervectors_hammingDist_eq c₀ ht]
      fin_cases r <;> fin_cases s
      · change 2 * cycDist (⟨10, by omega⟩ : Fin 12) ⟨11, by omega⟩ + 2 ≤
            2 * cycDist (⟨1, by omega⟩ : Fin 12) ⟨11, by omega⟩
        rw [cycDist_of_le (by simp), cycDist_of_le (by simp)]
        simp
      · change 2 * cycDist (⟨10, by omega⟩ : Fin 12) ⟨11, by omega⟩ + 2 ≤
            2 * cycDist (⟨4, by omega⟩ : Fin 12) ⟨11, by omega⟩
        rw [cycDist_of_le (by simp), cycDist_of_le (by simp)]
        simp
      · exfalso; exact hne rfl
      · change 2 * cycDist (⟨4, by omega⟩ : Fin 12) ⟨5, by omega⟩ + 2 ≤
            2 * cycDist (⟨1, by omega⟩ : Fin 12) ⟨5, by omega⟩
        rw [cycDist_of_le (by simp), cycDist_of_le (by simp)]
        simp
      · exfalso; exact hne rfl
      · change 2 * cycDist (⟨4, by omega⟩ : Fin 12) ⟨5, by omega⟩ + 2 ≤
            2 * cycDist (⟨10, by omega⟩ : Fin 12) ⟨5, by omega⟩
        rw [cycDist_of_le (by simp), cycDist_of_gt (by simp)]
        simp
    have hunit := (hdHash_zero_mismatch_of_total_server_bit_flips (d := 24) (Δ := 2) (B := 1)
      (by omega) (Finset.mem_univ _) hmargin herrTot (by omega)).1
    rw [isStrictNoisyHDAssignment_iff] at hunit ⊢
    exact hunit
  refine ⟨ht, hwrap, horth, hstrict, fun noisyAssign hnoisy ↦ ?_⟩
  have hres := hdHash_zero_mismatch_preserves_chiSquared hstrict hnoisy
  exact ⟨hres.1, hres.2.2⟩

/-- Unconditional non-degenerate odd-cardinality witness (`n = 5`, `d = 20`, `w = 2`) for the
repaired Footnote 1 construction (`main.tex:439`). -/
theorem witness_odd_circular_codebook :
    let c₀ : Hypervector 20 := 0
    let t := canonicalHalfBlockTransforms 5 2
    let C := oddCircularHypervectors c₀ t
    HasDisjointEqualSupports 2 t ∧
      hammingDist (C ⟨4, by omega⟩) (C ⟨0, by omega⟩) = 4 ∧
      hammingDist (C ⟨0, by omega⟩) (C ⟨2, by omega⟩) = 8 ∧
      bipolarCosSim (C ⟨4, by omega⟩) (C ⟨0, by omega⟩) = (3 : ℝ) / 5 := by
  intro c₀ t C
  have ht : HasDisjointEqualSupports 2 t :=
    hasDisjointEqualSupports_canonicalHalfBlockTransforms 5 2
  have h40 : hammingDist (C ⟨4, by omega⟩) (C ⟨0, by omega⟩) = 4 := by
    rw [oddCircularHypervectors_hammingDist_eq c₀ ht]
    have hcyc : cycDist (⟨4, by omega⟩ : Fin 5) ⟨0, by omega⟩ = 1 := by
      rw [cycDist_of_gt (by simp)]; simp
    rw [hcyc]
  have h02 : hammingDist (C ⟨0, by omega⟩) (C ⟨2, by omega⟩) = 8 := by
    rw [oddCircularHypervectors_hammingDist_eq c₀ ht]
    have hcyc : cycDist (⟨0, by omega⟩ : Fin 5) ⟨2, by omega⟩ = 2 := by
      rw [cycDist_of_le (by simp)]; simp
    rw [hcyc]
  have hcos : bipolarCosSim (C ⟨4, by omega⟩) (C ⟨0, by omega⟩) = (3 : ℝ) / 5 := by
    rw [bipolarCosSim_eq_hammingDist (by omega), h40]
    norm_num
  exact ⟨ht, h40, h02, hcos⟩

/-- Unconditional non-degenerate probabilistic witness (`d = 10`, `h = 3`, `k = 2`) for the
independent random-flip expectation theorem (`main.tex:423`): adjacent wrap-around pair `(5, 0)`
has expected cosine similarity `3 / 5`, strictly greater than `(3 / 5) ^ 2 = 9 / 25` at cyclic
distance `2`. -/
theorem witness_random_flip_expectation :
    let Ω := Fintype.piFinset (fun _ : Fin 3 ↦ weightKSphere 10 2)
    let c₀ : Hypervector 10 := 0
    (∑ T ∈ Ω, bipolarCosSim (circularHypervectors c₀ T ⟨5, by omega⟩)
        (circularHypervectors c₀ T ⟨0, by omega⟩)) / (Ω.card : ℝ) = (3 : ℝ) / 5 ∧
      (∑ T ∈ Ω, bipolarCosSim (circularHypervectors c₀ T ⟨0, by omega⟩)
        (circularHypervectors c₀ T ⟨2, by omega⟩)) / (Ω.card : ℝ) = (9 : ℝ) / 25 := by
  intro Ω c₀
  constructor
  · rw [expected_circularHypervectors_bipolarCosSim (by omega) (by omega)]
    have hcyc : cycDist (⟨5, by omega⟩ : Fin 6) ⟨0, by omega⟩ = 1 := by
      rw [cycDist_of_gt (by simp)]; simp
    rw [hcyc]
    norm_num
  · rw [expected_circularHypervectors_bipolarCosSim (by omega) (by omega)]
    have hcyc : cycDist (⟨0, by omega⟩ : Fin 6) ⟨2, by omega⟩ = 2 := by
      rw [cycDist_of_le (by simp)]; simp
    rw [hcyc]
    norm_num

end Papers.arxiv_2205_07850
