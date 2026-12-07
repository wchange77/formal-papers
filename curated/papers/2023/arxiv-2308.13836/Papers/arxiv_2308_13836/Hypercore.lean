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

public import Papers.arxiv_2308_13836.MerkleTree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypercore `G_hyper` & Shared Merkle-Tree Prefix Paths (`arXiv:2308.13836`, Section 6.6)

This module formalizes Section 6.6 (`main.tex:809–837`) together with the shared Merkle-tree
prefix-path machinery reused by Certificate Transparency (`CertificateTransparency.lean`):

- **Shared Merkle-Tree Prefix Paths**:
  - `minBit`, `hyperCoverHeight`, `merkleCertPath`: the exact downward path in `G_tree` stopping
    just before `treeRoots len_s`.
  - `treeRoots_subset_pool_union_outNbhd`: every root of `[G_tree]_n` already lies in
    `treeCertPool n ∪ N⁺_{G_tree}(treeCertPool n)`.
  - `merkleCertPath_props`: pool containment, sink avoidance, reachability, root coverage, and
    power-of-two exactness.
- **Section 6.6 — Hypercore (`G_hyper`, `main.tex:809–837`)**:
  - `HyperVertex`, `hyperDAG`, `hypercoreGraph : TPAG HyperVertex`, `hyperCertPool`,
    `hyperDigestPool`.
  - `hypercore_certPool_valid` (`main.tex:826–830`), `hypercore_certPool_card`
    (`= 2 * Nat.clog 2 n` for `n ≥ 2`, `main.tex:824`), `hypercore_digestPool_valid`
    (`main.tex:832`), and `hypercore_edges_superlinear` (`Ω(n log n)`, `main.tex:834`).
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Shared Merkle-Tree Prefix-Path Machinery (`G_hyper` & `G_ct`) -/

/-- Lowest set bit of `n` (minimum element of `natBits n`, or `0` if `n = 0`). -/
@[expose] def minBit (n : ℕ) : ℕ :=
  if hne : (natBits n).Nonempty then (natBits n).min' hne else 0

/-- For `n ≥ 1`, `natBits n` is nonempty. -/
theorem natBits_nonempty {n : ℕ} (hn : 1 ≤ n) : (natBits n).Nonempty := by
  refine ⟨Nat.log 2 n, mem_natBits_iff.mpr ?_⟩
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hle
    · rw [pow_succ'] at hlt; omega
  rw [hdiv]

/-- Specification of `minBit n` for `n ≥ 1`: it is the minimum element of `natBits n`,
`2^(minBit n) ∣ n`, and `treeAnc n (minBit n) = inner n (minBit n) ∈ treeRoots n`. -/
theorem minBit_spec {n : ℕ} (hn : 1 ≤ n) :
    minBit n ∈ natBits n ∧
    (∀ k ∈ natBits n, minBit n ≤ k) ∧
    2 ^ minBit n ∣ n ∧
    treeAnc n (minBit n) = TreeVertex.inner n (minBit n) ∧
    TreeVertex.inner n (minBit n) ∈ treeRoots n := by
  have hne := natBits_nonempty hn
  have hval : minBit n = (natBits n).min' hne := by simp [minBit, hne]
  have hmem : minBit n ∈ natBits n := by rw [hval]; exact Finset.min'_mem _ hne
  have hmin : ∀ k ∈ natBits n, minBit n ≤ k := fun k hk => by
    rw [hval]; exact Finset.min'_le _ k hk
  have hdvd : 2 ^ minBit n ∣ n := by
    conv_rhs => rw [← sum_two_pow_natBits n]
    exact Finset.dvd_sum fun k hk => pow_dvd_pow 2 (hmin k hk)
  have hodd : n / 2 ^ minBit n % 2 = 1 := mem_natBits_iff.mp hmem
  have hpos : 1 ≤ n / 2 ^ minBit n :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; simp at hodd
  have hdiv_eq : (n / 2 ^ minBit n) * 2 ^ minBit n = n := Nat.div_mul_cancel hdvd
  have hanc : treeAnc n (minBit n) = .inner n (minBit n) := by
    rw [treeAnc_eq_inner]
    congr 1
    have hmul : (n / 2 ^ minBit n - 1) * 2 ^ minBit n + 2 ^ minBit n = n := by
      have hsub : (n / 2 ^ minBit n - 1) + 1 = n / 2 ^ minBit n := by omega
      calc
        (n / 2 ^ minBit n - 1) * 2 ^ minBit n + 2 ^ minBit n
            = ((n / 2 ^ minBit n - 1) + 1) * 2 ^ minBit n := by ring
        _ = (n / 2 ^ minBit n) * 2 ^ minBit n := by rw [hsub]
        _ = n := hdiv_eq
    have hdiv_pred : (n - 1) / 2 ^ minBit n = n / 2 ^ minBit n - 1 := by
      apply Nat.div_eq_of_lt_le
      · have := Nat.one_le_pow (minBit n) 2 (by decide); omega
      · rw [add_mul, one_mul, hmul]; omega
    rw [hdiv_pred]
    have : n / 2 ^ minBit n - 1 + 1 = n / 2 ^ minBit n := by omega
    rw [this, hdiv_eq]
  have hroot : TreeVertex.inner n (minBit n) ∈ treeRoots n := by
    refine Finset.mem_image.mpr ⟨minBit n, hmem, ?_⟩
    rw [hdiv_eq]
  exact ⟨hmem, hmin, hdvd, hanc, hroot⟩

/-- For any set bit `k ∈ natBits n` strictly above `minBit n`, subtracting 1 does not borrow past
bit `k`: `(n - 1) / 2^k = n / 2^k`, and `treeSib n k = inner ((n / 2^k) * 2^k) k`. -/
theorem treeSib_eq_treeRoot_of_minBit_lt {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ natBits n) (hzk : minBit n < k) :
    (n - 1) / 2 ^ k = n / 2 ^ k ∧
    treeSib n k = TreeVertex.inner ((n / 2 ^ k) * 2 ^ k) k := by
  have ⟨hz_mem, _, _, _, _⟩ := minBit_spec hn
  have hmod_ge1 : 1 ≤ n % 2 ^ k := by
    have hsum := sum_two_pow_natBits n
    let L := (natBits n).filter (· < k)
    let H := (natBits n).filter (fun j => ¬ j < k)
    have hpart : natBits n = L ∪ H := by
      ext j; simp only [L, H, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint L H := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2; exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    have hsum_split : n = (∑ j ∈ L, 2 ^ j) + (∑ j ∈ H, 2 ^ j) := by
      rw [← hsum, hpart, Finset.sum_union hdisj]
    have hH_dvd : 2 ^ k ∣ ∑ j ∈ H, 2 ^ j :=
      Finset.dvd_sum fun j hj => pow_dvd_pow 2 (by have := (Finset.mem_filter.mp hj).2; omega)
    have hL_pos : 1 ≤ ∑ j ∈ L, 2 ^ j := by
      have hzL : minBit n ∈ L := Finset.mem_filter.mpr ⟨hz_mem, hzk⟩
      have h1 : 2 ^ minBit n ≤ ∑ j ∈ L, 2 ^ j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hzL
      have := Nat.one_le_pow (minBit n) 2 (by decide)
      omega
    have hL_lt : ∑ j ∈ L, 2 ^ j < 2 ^ k := by
      have hsub : L ⊆ Finset.range k := fun j hj =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      have hle : ∑ j ∈ L, 2 ^ j ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
        Finset.sum_le_sum_of_subset hsub
      have hgeom : ∀ t, (∑ j ∈ Finset.range t, 2 ^ j) + 1 = 2 ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, pow_succ']; omega
      have := hgeom k
      omega
    obtain ⟨q, hq⟩ := hH_dvd
    have hmod_eq : n % 2 ^ k = ∑ j ∈ L, 2 ^ j := by
      rw [hsum_split, hq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hL_lt]
    omega
  have hdiv_eq : (n - 1) / 2 ^ k = n / 2 ^ k := by
    have hdm := Nat.div_add_mod n (2 ^ k)
    have hlt := Nat.mod_lt n (Nat.two_pow_pos k)
    have hdecomp : n - 1 = 2 ^ k * (n / 2 ^ k) + (n % 2 ^ k - 1) := by omega
    have hlt' : n % 2 ^ k - 1 < 2 ^ k := by omega
    rw [hdecomp, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt', add_zero]
  refine ⟨hdiv_eq, ?_⟩
  rw [treeSib_of_odd (by rw [hdiv_eq]; exact mem_natBits_iff.mp hk), hdiv_eq]

/-- Every root of `[G_tree]_n` already lies inside `treeCertPool n ∪ N⁺_{G_tree}(treeCertPool n)`
for every `n ≥ 1` (`main.tex:826`). -/
theorem treeRoots_subset_pool_union_outNbhd {n : ℕ} (hn : 1 ≤ n) :
    treeRoots n ⊆ treeCertPool n ∪ merkleTreeDAG.outNbhdFinset (treeCertPool n) := by
  intro v hv
  obtain ⟨i, k, rfl, hk, hi_eq, _, _, _, _⟩ := treeRoots_mem_bounds hv
  set c := Nat.clog 2 n
  have hhi : n ≤ 2 ^ c := Nat.le_pow_clog (by decide) n
  have hmod := mem_natBits_iff.mp hk
  have hpos : 1 ≤ n / 2 ^ k := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; simp at hmod
  have h2k_le : 2 ^ k ≤ n := by simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hpos
  have hk_le_c : k ≤ c := by
    by_contra hgt
    have : 2 ^ c < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have ⟨_, hmin, _, hanc_z, _⟩ := minBit_spec hn
  have hzk : minBit n ≤ k := hmin k hk
  rw [Finset.mem_union]
  by_cases hkz : k = minBit n
  · left
    subst hkz
    have hi_n : i = n := by
      have ⟨_, _, hdvd, _, _⟩ := minBit_spec hn
      rw [hi_eq, Nat.div_mul_cancel hdvd]
    rw [hi_n, ← hanc_z]
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨minBit n, Finset.mem_range.mpr (by omega), rfl⟩)
  · have hzk_lt : minBit n < k := by omega
    have ⟨_, hsib⟩ := treeSib_eq_treeRoot_of_minBit_lt hn hk hzk_lt
    by_cases hkc : k = c
    · subst hkc
      have hn_eq : n = 2 ^ c := by omega
      have hclog_eq : Nat.clog 2 n = c := rfl
      rw [hi_eq, hn_eq, Nat.div_self (Nat.two_pow_pos c), one_mul]
      left
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (by rw [← hn_eq, hclog_eq]; omega),
          treeAnc_one c⟩)
    · by_cases hmem : TreeVertex.inner i k ∈ treeCertPool n
      · exact Or.inl hmem
      · right
        rw [merkleTreeDAG.mem_outNbhdFinset]
        refine ⟨hmem, treeAnc n (k + 1),
          Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
        change TreeVertex.inner i k ∈ treeOut (treeAnc n (k + 1))
        rw [treeOut_treeAnc_succ n k, hsib, hi_eq]
        simp

/-- Unique height `k ∈ natBits len_t` whose tree in `[G_tree]_{len_t}` covers leaf `len_s`
(`1 ≤ len_s ≤ len_t`). -/
@[expose] def hyperCoverHeight (len_s len_t : ℕ) : ℕ :=
  let S := (natBits len_t).filter fun k =>
    ((len_t / 2 ^ k) * 2 ^ k) - 2 ^ k < len_s ∧ len_s ≤ (len_t / 2 ^ k) * 2 ^ k
  if hne : S.Nonempty then S.min' hne else 0

/-- Specification of `hyperCoverHeight len_s len_t` for `1 ≤ len_s ≤ len_t`. -/
theorem hyperCoverHeight_spec {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hle : len_s ≤ len_t) :
    hyperCoverHeight len_s len_t ∈ natBits len_t ∧
    ((len_t / 2 ^ hyperCoverHeight len_s len_t) * 2 ^ hyperCoverHeight len_s len_t) -
      2 ^ hyperCoverHeight len_s len_t < len_s ∧
    len_s ≤ (len_t / 2 ^ hyperCoverHeight len_s len_t) * 2 ^ hyperCoverHeight len_s len_t ∧
    treeAnc len_s (hyperCoverHeight len_s len_t) =
      TreeVertex.inner ((len_t / 2 ^ hyperCoverHeight len_s len_t) *
        2 ^ hyperCoverHeight len_s len_t) (hyperCoverHeight len_s len_t) ∧
    treeAnc len_s (hyperCoverHeight len_s len_t) ∈ treeRoots len_t ∧
    minBit len_s ≤ hyperCoverHeight len_s len_t := by
  let S := (natBits len_t).filter fun k =>
    ((len_t / 2 ^ k) * 2 ^ k) - 2 ^ k < len_s ∧ len_s ≤ (len_t / 2 ^ k) * 2 ^ k
  obtain ⟨k0, hk0, h1, h2⟩ := exists_treeRoot_covering hs hle
  have hne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨hk0, h1, h2⟩⟩
  have hval : hyperCoverHeight len_s len_t = S.min' hne := by simp [hyperCoverHeight, S, hne]
  rw [hval]
  let k := S.min' hne
  have ⟨hk, hlo, hhi⟩ := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hodd : len_t / 2 ^ k % 2 = 1 := mem_natBits_iff.mp hk
  have hpos : 1 ≤ len_t / 2 ^ k := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; simp at hodd
  have hanc : treeAnc len_s k = .inner ((len_t / 2 ^ k) * 2 ^ k) k := by
    rw [treeAnc_eq_inner]
    congr 1
    have hmul : (len_t / 2 ^ k - 1) * 2 ^ k + 2 ^ k = (len_t / 2 ^ k) * 2 ^ k := by
      have hsub : (len_t / 2 ^ k - 1) + 1 = len_t / 2 ^ k := by omega
      calc
        (len_t / 2 ^ k - 1) * 2 ^ k + 2 ^ k = ((len_t / 2 ^ k - 1) + 1) * 2 ^ k := by ring
        _ = (len_t / 2 ^ k) * 2 ^ k := by rw [hsub]
    have hdiv : (len_s - 1) / 2 ^ k = len_t / 2 ^ k - 1 := by
      apply Nat.div_eq_of_lt_le
      · change (len_t / 2 ^ k) * 2 ^ k - 2 ^ k < len_s at hlo; omega
      · rw [add_mul, one_mul, hmul]
        change len_s ≤ (len_t / 2 ^ k) * 2 ^ k at hhi; omega
    rw [hdiv]
    have : len_t / 2 ^ k - 1 + 1 = len_t / 2 ^ k := by omega
    rw [this]
  have hz_le_k : minBit len_s ≤ k := by
    by_contra hgt
    push Not at hgt
    have ⟨_, _, hdvd_z, _, _⟩ := minBit_spec hs
    have hdvd_k1 : 2 ^ (k + 1) ∣ len_s := dvd_trans (pow_dvd_pow 2 (by omega)) hdvd_z
    have hdvd_k : 2 ^ k ∣ len_s := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hdvd_k1
    obtain ⟨a, ha⟩ := hdvd_k
    have hi_eq : len_s = (len_t / 2 ^ k) * 2 ^ k := by
      have hlo' : (len_t / 2 ^ k) * 2 ^ k - 2 ^ k < len_s := hlo
      have hhi' : len_s ≤ (len_t / 2 ^ k) * 2 ^ k := hhi
      have h1 : a ≤ len_t / 2 ^ k :=
        Nat.le_of_mul_le_mul_right (by rw [mul_comm, ← ha]; exact hhi') (Nat.two_pow_pos k)
      have h2 : len_t / 2 ^ k - 1 < a := by
        by_contra hle_a
        have hmul_a : a * 2 ^ k ≤ (len_t / 2 ^ k - 1) * 2 ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul' : (len_t / 2 ^ k - 1) * 2 ^ k + 2 ^ k = (len_t / 2 ^ k) * 2 ^ k := by
          have hsub : (len_t / 2 ^ k - 1) + 1 = len_t / 2 ^ k := by omega
          calc
            (len_t / 2 ^ k - 1) * 2 ^ k + 2 ^ k = ((len_t / 2 ^ k - 1) + 1) * 2 ^ k := by ring
            _ = (len_t / 2 ^ k) * 2 ^ k := by rw [hsub]
        rw [mul_comm] at ha; omega
      have ha_eq : a = len_t / 2 ^ k := by omega
      rw [ha, ha_eq, mul_comm]
    obtain ⟨b, hb⟩ := hdvd_k1
    have hdiv_even : len_t / 2 ^ k = 2 * b := by
      have h1 : (len_t / 2 ^ k) * 2 ^ k = 2 ^ k * (2 * b) := by
        rw [← hi_eq, hb, pow_succ, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
        (by rw [mul_comm (2 ^ k)] at h1; exact h1)
    omega
  exact ⟨hk, hlo, hhi, hanc, by rw [hanc]; exact Finset.mem_image.mpr ⟨k, hk, rfl⟩, hz_le_k⟩

/-- Shared downward tree path stopping just before `treeRoots len_s`:
`{treeAnc len_s j : minBit len_s < j ≤ hyperCoverHeight len_s len_t}`. -/
@[expose] def merkleCertPath (len_s len_t : ℕ) : Finset TreeVertex :=
  (Finset.Ioc (minBit len_s) (hyperCoverHeight len_s len_t)).image (treeAnc len_s)

/-- Core structural properties of `merkleCertPath len_s len_t` (`1 ≤ len_s < len_t`), shared by
both Hypercore and Certificate Transparency (`main.tex:822–831, 849`). -/
theorem merkleCertPath_props {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    (merkleCertPath len_s len_t ⊆ treeCertPool len_s ∪ treeCertPool len_t) ∧
    (∀ w ∈ merkleCertPath len_s len_t, ¬ IsSink merkleTreeDAG.graph w) ∧
    (∀ w (hw : w ∈ merkleCertPath len_s len_t),
      ∃ htop : treeAnc len_s (hyperCoverHeight len_s len_t) ∈ merkleCertPath len_s len_t,
        Relation.ReflTransGen
          (merkleTreeDAG.graph.induce (merkleCertPath len_s len_t : Set TreeVertex)).Adj
          ⟨treeAnc len_s (hyperCoverHeight len_s len_t), Finset.mem_coe.mpr htop⟩
          ⟨w, Finset.mem_coe.mpr hw⟩) ∧
    (∀ r ∈ treeRoots len_s,
      r ∉ merkleCertPath len_s len_t ∧
      (r ∈ treeRoots len_t ∨ r ∈ merkleTreeDAG.outNbhdFinset (merkleCertPath len_s len_t))) ∧
    ((natBits len_t).card = 1 →
      minBit len_s < hyperCoverHeight len_s len_t ∧
      treeRoots len_s ⊆ merkleTreeDAG.outNbhdFinset (merkleCertPath len_s len_t)) := by
  let kStar := hyperCoverHeight len_s len_t
  let z := minBit len_s
  obtain ⟨hk_bits, hlo, hhi, hanc_k, hroot_k, hzk⟩ := hyperCoverHeight_spec hs (le_of_lt hlt)
  change kStar ∈ natBits len_t at hk_bits
  change ((len_t / 2 ^ kStar) * 2 ^ kStar) - 2 ^ kStar < len_s at hlo
  change len_s ≤ (len_t / 2 ^ kStar) * 2 ^ kStar at hhi
  change z ≤ kStar at hzk
  have ⟨hz_bits, hz_min, hz_dvd, hanc_z, _⟩ := minBit_spec hs
  have hk_odd : len_t / 2 ^ kStar % 2 = 1 := mem_natBits_iff.mp hk_bits
  have hk_pos : 1 ≤ len_t / 2 ^ kStar :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk_odd; simp at hk_odd
  have hdiv_above : ∀ k, kStar < k → len_s / 2 ^ k = len_t / 2 ^ k := by
    intro k hk_gt
    set p := (len_t / 2 ^ kStar) / 2
    have hdiv_t : len_t / 2 ^ kStar = 2 * p + 1 := by omega
    have hbase : ((len_t / 2 ^ kStar) * 2 ^ kStar) - 2 ^ kStar = p * 2 ^ (kStar + 1) := by
      have h1 : (2 * p + 1) * 2 ^ kStar = p * 2 ^ (kStar + 1) + 2 ^ kStar := by
        rw [pow_succ]; ring
      rw [hdiv_t, h1]; omega
    have hlt_t : len_t < (p + 1) * 2 ^ (kStar + 1) := by
      have h1 := Nat.lt_div_mul_add (a := len_t) (Nat.two_pow_pos kStar)
      rw [hdiv_t] at h1
      rw [pow_succ]; nlinarith
    have hge_s : p * 2 ^ (kStar + 1) ≤ len_s := by omega
    have hlt_s : len_s < (p + 1) * 2 ^ (kStar + 1) := by omega
    have hge_t : p * 2 ^ (kStar + 1) ≤ len_t := by omega
    have hq_s : len_s / 2 ^ (kStar + 1) = p := Nat.div_eq_of_lt_le hge_s hlt_s
    have hq_t : len_t / 2 ^ (kStar + 1) = p := Nat.div_eq_of_lt_le hge_t hlt_t
    have hpow_split : 2 ^ k = 2 ^ (kStar + 1) * 2 ^ (k - (kStar + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq_s, hq_t]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ioc.mp hj
    by_cases hjs : j ≤ Nat.clog 2 len_s
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
    · have hle_pow : len_s ≤ 2 ^ j :=
        le_trans (Nat.le_pow_clog (by decide) len_s) (Nat.pow_le_pow_right (by decide) (by omega))
      have hanc_eq : treeAnc len_s j = treeAnc 1 j := by
        rw [treeAnc_of_le_pow hs hle_pow, treeAnc_one]
      have h2k_le : 2 ^ kStar ≤ len_t := by
        simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos kStar)).mp hk_pos
      have hk_le_ct : kStar ≤ Nat.clog 2 len_t := by
        have hhi_t : len_t ≤ 2 ^ Nat.clog 2 len_t := Nat.le_pow_clog (by decide) len_t
        by_contra hgt
        have : 2 ^ Nat.clog 2 len_t < 2 ^ kStar := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      rw [hanc_eq]
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
  · intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact merkleTree_inner_not_isSink
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _) |>.trans' (Nat.one_le_pow _ 2 (by decide)))
      (dvd_mul_left _ _)
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ioc.mp hj
    change z < j at hj_lo
    change j ≤ kStar at hj_hi
    have htop : treeAnc len_s kStar ∈ merkleCertPath len_s len_t :=
      Finset.mem_image.mpr ⟨kStar, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    refine ⟨htop, ?_⟩
    have hstep : ∀ d, (hd : j + d ≤ kStar) →
        Relation.ReflTransGen
          (merkleTreeDAG.graph.induce (merkleCertPath len_s len_t : Set TreeVertex)).Adj
          ⟨treeAnc len_s (j + d),
            Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨j + d, Finset.mem_Ioc.mpr ⟨by omega, hd⟩, rfl⟩)⟩
          ⟨treeAnc len_s j, Finset.mem_coe.mpr hw⟩ := by
      intro d
      induction d with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro hle
        have hadj : (merkleTreeDAG.graph.induce (merkleCertPath len_s len_t : Set TreeVertex)).Adj
            ⟨treeAnc len_s (j + d + 1),
              Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨j + d + 1, Finset.mem_Ioc.mpr ⟨by omega, hle⟩, rfl⟩)⟩
            ⟨treeAnc len_s (j + d),
              Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨j + d, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, rfl⟩)⟩ :=
          (Digraph.induce_adj).mpr (merkleTree_adj_treeAnc len_s (j + d))
        exact Relation.ReflTransGen.head hadj (ih (by omega))
    have hreach := hstep (kStar - j) (by omega)
    have hjk : j + (kStar - j) = hyperCoverHeight len_s len_t := by omega
    convert hreach using 1
    exact Subtype.ext (congrArg (treeAnc len_s) hjk.symm)
  · intro r hr
    obtain ⟨i, k, rfl, hk_s, hi_eq, _, _, _, _⟩ := treeRoots_mem_bounds hr
    have hzk_le : z ≤ k := hz_min k hk_s
    have hnot_mem : TreeVertex.inner i k ∉ merkleCertPath len_s len_t := by
      intro hmem
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hj_lo, _⟩ := Finset.mem_Ioc.mp hj
      have hjk : j = k := (TreeVertex.inner.inj heq).2
      subst j
      have ⟨_, hsib⟩ := treeSib_eq_treeRoot_of_minBit_lt hs hk_s hj_lo
      rw [← hi_eq] at hsib
      exact treeSib_ne_treeAnc len_s k (hsib.trans heq.symm)
    refine ⟨hnot_mem, ?_⟩
    rcases lt_trichotomy k kStar with hk_lt | hk_eq | hk_gt
    · right
      rw [merkleTreeDAG.mem_outNbhdFinset]
      refine ⟨hnot_mem, treeAnc len_s (k + 1),
        Finset.mem_image.mpr ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      change TreeVertex.inner i k ∈ treeOut (treeAnc len_s (k + 1))
      rw [treeOut_treeAnc_succ len_s k]
      by_cases hkz : k = z
      · subst hkz
        have hi_s : i = len_s := by rw [hi_eq, Nat.div_mul_cancel hz_dvd]
        rw [hi_s, ← hanc_z]
        exact Finset.mem_insert_self ..
      · have ⟨_, hsib⟩ := treeSib_eq_treeRoot_of_minBit_lt hs hk_s (by omega)
        rw [hi_eq, ← hsib]
        simp
    · subst k
      left
      have hdiv_s : len_s / 2 ^ kStar = len_t / 2 ^ kStar := by
        by_cases heq_s : len_s = (len_t / 2 ^ kStar) * 2 ^ kStar
        · rw [heq_s, Nat.mul_div_cancel _ (Nat.two_pow_pos kStar)]
        · have hdiv_pred : len_s / 2 ^ kStar = len_t / 2 ^ kStar - 1 := by
            have hmul : (len_t / 2 ^ kStar - 1) * 2 ^ kStar + 2 ^ kStar =
                (len_t / 2 ^ kStar) * 2 ^ kStar := by
              have hsub : (len_t / 2 ^ kStar - 1) + 1 = len_t / 2 ^ kStar := by omega
              calc
                (len_t / 2 ^ kStar - 1) * 2 ^ kStar + 2 ^ kStar
                    = ((len_t / 2 ^ kStar - 1) + 1) * 2 ^ kStar := by ring
                _ = (len_t / 2 ^ kStar) * 2 ^ kStar := by rw [hsub]
            apply Nat.div_eq_of_lt_le
            · omega
            · rw [add_mul, one_mul, hmul]; omega
          have hodd_s := mem_natBits_iff.mp hk_s
          omega
      rw [hi_eq, hdiv_s]
      exact Finset.mem_image.mpr ⟨kStar, hk_bits, rfl⟩
    · left
      have hd := hdiv_above k hk_gt
      rw [hi_eq, hd]
      exact Finset.mem_image.mpr
        ⟨k, mem_natBits_iff.mpr (by rw [← hd]; exact mem_natBits_iff.mp hk_s), rfl⟩
  · intro hcard1
    have hsing : natBits len_t = {kStar} := by
      have hsub : ({kStar} : Finset ℕ) ⊆ natBits len_t := Finset.singleton_subset_iff.mpr hk_bits
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, Finset.card_singleton])).symm
    have hlt_eq : len_t = 2 ^ kStar := by
      rw [← sum_two_pow_natBits len_t, hsing, Finset.sum_singleton]
    have hz_lt : z < kStar := by
      by_contra hge
      have hz_eq : z = kStar := by omega
      have hdvd_k : 2 ^ kStar ∣ len_s := hz_eq ▸ hz_dvd
      have hle_s : 2 ^ kStar ≤ len_s := Nat.le_of_dvd (by omega) hdvd_k
      omega
    refine ⟨hz_lt, ?_⟩
    intro r hr
    obtain ⟨i, k, rfl, hk_s, hi_eq, _, _, _, _⟩ := treeRoots_mem_bounds hr
    have hks_pos : 1 ≤ len_s / 2 ^ k := by
      have hmod := mem_natBits_iff.mp hk_s
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; simp at hmod
    have h2k_le_s : 2 ^ k ≤ len_s := by
      simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hks_pos
    have hk_lt_kStar : k < kStar := by
      by_contra hge
      have : 2 ^ kStar ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hnot_mem : TreeVertex.inner i k ∉ merkleCertPath len_s len_t := by
      intro hmem
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hj_lo, _⟩ := Finset.mem_Ioc.mp hj
      have hjk : j = k := (TreeVertex.inner.inj heq).2
      subst j
      have ⟨_, hsib⟩ := treeSib_eq_treeRoot_of_minBit_lt hs hk_s hj_lo
      rw [← hi_eq] at hsib
      exact treeSib_ne_treeAnc len_s k (hsib.trans heq.symm)
    rw [merkleTreeDAG.mem_outNbhdFinset]
    refine ⟨hnot_mem, treeAnc len_s (k + 1),
      Finset.mem_image.mpr
        ⟨k + 1, Finset.mem_Ioc.mpr ⟨by have := hz_min k hk_s; omega, by omega⟩, rfl⟩, ?_⟩
    change TreeVertex.inner i k ∈ treeOut (treeAnc len_s (k + 1))
    rw [treeOut_treeAnc_succ len_s k]
    by_cases hkz : k = z
    · subst hkz
      have hi_s : i = len_s := by rw [hi_eq, Nat.div_mul_cancel hz_dvd]
      rw [hi_s, ← hanc_z]
      exact Finset.mem_insert_self ..
    · have ⟨_, hsib⟩ := treeSib_eq_treeRoot_of_minBit_lt hs hk_s (by have := hz_min k hk_s; omega)
      rw [hi_eq, ← hsib]
      simp

/-- Every vertex in `Q : Finset TreeVertex` (containing no sinks) is label-determined in `G_tree`
by `N⁺_{G_tree}(Q)`. -/
theorem merkleTree_outNbhd_labelDetermines_mem {Q : Finset TreeVertex}
    (hns : ∀ w ∈ Q, ¬ IsSink merkleTreeDAG.graph w) {v : TreeVertex} (hv : v ∈ Q) :
    LabelDetermines merkleTreeDAG.graph (merkleTreeDAG.outNbhdFinset Q : Set TreeVertex) v := by
  intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
  have hs_not : s ∉ Q := fun hsQ => hns s hsQ hs
  have haux : ∀ l : List TreeVertex, l.IsChain merkleTreeDAG.graph.Adj →
      ∀ a b, l.head? = some a → l.getLast? = some b → a ∈ Q → b ∉ Q →
      ∃ u ∈ l, u ∈ merkleTreeDAG.outNbhdFinset Q := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons x xs ih =>
      intro hc a b hh hl ha hb
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        exact (hb ha).elim
      | cons y ys =>
        have hxy : merkleTreeDAG.graph.Adj x y := List.IsChain.rel hc
        by_cases hy : y ∈ Q
        · obtain ⟨u, hu, huOut⟩ := ih hc.tail y b rfl (by simpa using hl) hy hb
          exact ⟨u, List.mem_cons_of_mem x hu, huOut⟩
        · exact ⟨y, List.mem_cons_of_mem x (List.mem_cons_self ..),
            merkleTreeDAG.mem_outNbhdFinset.mpr ⟨hy, x, ha, hxy⟩⟩
  exact haux π hchain v s hhead hlast hv hs_not

/-! ## Section 6.6: Hypercore `G_hyper` (`main.tex:809–837`) -/

/-- Vertices of Hypercore `G_hyper`: vertices of `G_tree` plus digest nodes `digest n` for
non-powers-of-two `n` (`main.tex:813`). -/
inductive HyperVertex : Type
  | tree (v : TreeVertex)
  | digest (n : ℕ)
  deriving DecidableEq, Repr

/-- Injective encoding of `HyperVertex` into `ℕ` for a canonical `LinearOrder`. -/
@[expose] def HyperVertex.toNat : HyperVertex → ℕ
  | .tree v => 2 * v.toNat
  | .digest n => 2 * n + 1

/-- `HyperVertex.toNat` is injective. -/
theorem HyperVertex.toNat_injective : Function.Injective HyperVertex.toNat := by
  intro a b h
  cases a with
  | tree v₁ =>
    cases b with
    | tree v₂ =>
      simp only [HyperVertex.toNat] at h
      exact congrArg HyperVertex.tree (TreeVertex.toNat_injective (by omega))
    | digest _ => simp only [HyperVertex.toNat] at h; omega
  | digest n₁ =>
    cases b with
    | tree _ => simp only [HyperVertex.toNat] at h; omega
    | digest n₂ => simp only [HyperVertex.toNat] at h; congr 1; omega

/-- Canonical `LinearOrder` on `HyperVertex`. -/
instance HyperVertex.instLinearOrder : LinearOrder HyperVertex :=
  LinearOrder.lift' HyperVertex.toNat HyperVertex.toNat_injective

/-- Termination rank for `G_hyper`. -/
@[expose] def HyperVertex.rank : HyperVertex → ℕ
  | .tree v => v.rank
  | .digest n => n + 2

/-- Out-neighbors of `G_hyper` (`main.tex:813`): inherits `G_tree`, and connects `digest n`
(when `2 ≤ (natBits n).card`) to every root in `treeRoots n`. -/
@[expose] def hyperOut : HyperVertex → Finset HyperVertex
  | .tree v => (treeOut v).image HyperVertex.tree
  | .digest n => if 2 ≤ (natBits n).card then (treeRoots n).image HyperVertex.tree else ∅

/-- Out-neighbors of a tree vertex in `G_hyper` are embedded images of `treeOut`. -/
theorem hyperOut_tree (v : TreeVertex) :
    hyperOut (.tree v) = (treeOut v).image HyperVertex.tree :=
  rfl

/-- Out-neighbors of a digest vertex `digest n` in `G_hyper`. -/
theorem hyperOut_digest (n : ℕ) :
    hyperOut (.digest n) =
      if 2 ≤ (natBits n).card then (treeRoots n).image HyperVertex.tree else ∅ :=
  rfl

/-- Every edge of `hyperOut` strictly decreases `HyperVertex.rank`. -/
theorem hyperOut_rank_lt {v w : HyperVertex} (hw : w ∈ hyperOut v) : w.rank < v.rank := by
  cases v with
  | tree u =>
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hw
    exact treeOut_rank_lt hu'
  | digest n =>
    simp only [hyperOut] at hw
    split_ifs at hw with h2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨_, k, rfl, hk, _, _, _, _, _⟩ := treeRoots_mem_bounds hu
      have hmod := mem_natBits_iff.mp hk
      have hpos : 1 ≤ n / 2 ^ k := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; simp at hmod
      have hle : 2 ^ k ≤ n := by simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hpos
      have hlt : k < 2 ^ k := Nat.lt_two_pow_self
      simp only [HyperVertex.rank, TreeVertex.rank_inner]; omega
    · simp at hw

/-- Hypercore underlying DAG `G_hyper` (`main.tex:813`). -/
@[expose] def hyperDAG : FiniteOutDAG HyperVertex where
  graph := ⟨fun v w => w ∈ hyperOut v⟩
  terminating := Subrelation.wf (fun {_ _} h => hyperOut_rank_lt h) (measure HyperVertex.rank).wf
  outFinset := hyperOut
  mem_outFinset := Iff.rfl

/-- Digest vertex of `G_hyper` (`main.tex:822`): the unique root `(n, minBit n)` when `n` is a
power of two (`(natBits n).card = 1`), otherwise `HyperVertex.digest n`. -/
@[expose] def hyperDigestVertex (n : ℕ) : HyperVertex :=
  if (natBits n).card = 1 then
    HyperVertex.tree (TreeVertex.inner n (minBit n))
  else
    HyperVertex.digest n

/-- Certificate path-union of `G_hyper` (`main.tex:822`, stopping just before `dock(len_s)`). -/
@[expose] def hyperCertVertices (len_s len_t : ℕ) : Finset HyperVertex :=
  if (natBits len_t).card = 1 then
    (merkleCertPath len_s len_t).image HyperVertex.tree
  else
    insert (HyperVertex.digest len_t) ((merkleCertPath len_s len_t).image HyperVertex.tree)

/-- Certificate pool of `G_hyper` (`main.tex:824`): embedded `treeCertPool n`. -/
@[expose] def hyperCertPool (n : ℕ) : Finset HyperVertex :=
  (treeCertPool n).image HyperVertex.tree

/-- Digest pool of `G_hyper` (`main.tex:832`): embedded `treeRoots n`. -/
@[expose] def hyperDigestPool (n : ℕ) : Finset HyperVertex :=
  (treeRoots n).image HyperVertex.tree

private theorem hyper_tree_labelDetermines {U : Set TreeVertex} {v : TreeVertex}
    (h : LabelDetermines merkleTreeDAG.graph U v) :
    LabelDetermines hyperDAG.graph (HyperVertex.tree '' U) (.tree v) := by
  intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
  have hall_tree : ∀ l : List HyperVertex, l.IsChain hyperDAG.graph.Adj →
      ∀ a, l.head? = some (.tree a) →
        ∃ l' : List TreeVertex,
          l = l'.map HyperVertex.tree ∧ l'.IsChain merkleTreeDAG.graph.Adj := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro hc a hh
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil => exact ⟨[a], rfl, List.IsChain.singleton a⟩
      | cons y ys =>
        have hxy : y ∈ hyperOut (.tree a) := List.IsChain.rel hc
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxy
        obtain ⟨bs', hbs', hch'⟩ := ih hc.tail b rfl
        refine ⟨a :: bs', by simp [hbs'], ?_⟩
        cases bs' with
        | nil => simp at hbs'
        | cons b' bs'' =>
          have hb_eq : b' = b := HyperVertex.tree.inj (List.cons.inj hbs').1.symm
          subst hb_eq
          exact List.IsChain.cons_cons hb hch'
  obtain ⟨π', rfl, hch'⟩ := hall_tree π hchain v hhead
  cases π' with
  | nil => simp at hhead
  | cons a as =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq, HyperVertex.tree.injEq] at hhead
    subst hhead
    have hne : a :: as ≠ [] := List.cons_ne_nil a as
    have hlast_opt : ∃ s', (a :: as).getLast? = some s' ∧ HyperVertex.tree s' = s := by
      refine ⟨(a :: as).getLast hne, List.getLast?_eq_some_getLast hne, ?_⟩
      have h1 : ((a :: as).map HyperVertex.tree).getLast? =
          some (HyperVertex.tree ((a :: as).getLast hne)) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_map]
      exact Option.some.inj (h1.symm.trans hlast)
    obtain ⟨s', hs'_last, rfl⟩ := hlast_opt
    have hs'_sink : IsSink merkleTreeDAG.graph s' := by
      rw [isSink_iff]
      intro w hw
      exact isSink_iff.mp hs (.tree w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
    obtain ⟨u, hu, huU⟩ := h (a :: as) ⟨s', ⟨hch', rfl, hs'_last⟩, hs'_sink⟩
    exact ⟨.tree u, List.mem_map_of_mem hu, Set.mem_image_of_mem _ huU⟩

private theorem hyper_outNbhd_image (P : Finset TreeVertex) :
    hyperDAG.outNbhdFinset (P.image HyperVertex.tree) =
      (merkleTreeDAG.outNbhdFinset P).image HyperVertex.tree := by
  ext v
  simp only [hyperDAG.mem_outNbhdFinset, Finset.mem_image]
  constructor
  · rintro ⟨hvnot, u, ⟨u', hu', rfl⟩, huv⟩
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp huv
    refine ⟨v', merkleTreeDAG.mem_outNbhdFinset.mpr ⟨?_, u', hu', hv'⟩, rfl⟩
    intro hv_in; exact hvnot ⟨v', hv_in, rfl⟩
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨hvnot, u', hu', huv⟩ := merkleTreeDAG.mem_outNbhdFinset.mp hv'
    refine ⟨?_, .tree u', ⟨u', hu', rfl⟩, Finset.mem_image.mpr ⟨v', huv, rfl⟩⟩
    rintro ⟨w, hw, heq⟩
    exact hvnot (HyperVertex.tree.inj heq ▸ hw)

/-- Hypercore `G_hyper` as a `TPAG HyperVertex` (`main.tex:813–823`). -/
@[expose] def hypercoreGraph : TPAG HyperVertex where
  dag := hyperDAG
  sinkEmbed := fun n => HyperVertex.tree (.sink n)
  sinkEmbed_inj := fun _ _ _ _ h => TreeVertex.sink.inj (HyperVertex.tree.inj h)
  sinkEmbed_isSink := fun n _ => by
    rw [isSink_iff]
    intro w hw
    simp [hyperDAG, hyperOut, treeOut_sink] at hw
  digestVertex := hyperDigestVertex
  commitSet := hyperDigestPool
  certificateVertices := hyperCertVertices
  digestVertex_tight := fun n hn => by
    have hcard_pos : 1 ≤ (natBits n).card := Finset.card_pos.mpr (natBits_nonempty hn)
    have htight := treeRoots_tightCommitment n
    have hsing_roots : (natBits n).card = 1 →
        treeRoots n = {TreeVertex.inner n (minBit n)} := by
      intro h1
      have ⟨_, _, _, _, hmem⟩ := minBit_spec hn
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
        (by rw [treeRoots_card_eq, h1, Finset.card_singleton])).symm
    have hsink_eq : sinkPrefix (fun i => HyperVertex.tree (.sink i)) n =
        HyperVertex.tree '' sinkPrefix TreeVertex.sink n := by
      ext x
      simp only [mem_sinkPrefix_iff, Set.mem_image]
      constructor
      · rintro ⟨i, hi1, hi2, rfl⟩; exact ⟨.sink i, ⟨i, hi1, hi2, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi1, hi2, rfl⟩, rfl⟩; exact ⟨i, hi1, hi2, rfl⟩
    rw [hsink_eq]
    constructor
    · intro x hx
      obtain ⟨s, hs_pref, rfl⟩ := hx
      obtain ⟨r, hr_mem, hreach_r⟩ := Set.mem_iUnion₂.mp (htight.1 hs_pref)
      have hreach_h : Relation.ReflTransGen hyperDAG.graph.Adj (.tree r) (.tree s) := by
        have hlift_r : ∀ a b, Relation.ReflTransGen merkleTreeDAG.graph.Adj a b →
            Relation.ReflTransGen hyperDAG.graph.Adj (.tree a) (.tree b) := by
          intro a b hab
          induction hab with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hadj ih =>
            exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨_, hadj, rfl⟩)
        exact hlift_r r s hreach_r
      refine Set.mem_iUnion₂.mpr ⟨hyperDigestVertex n, Set.mem_singleton _, ?_⟩
      unfold hyperDigestVertex
      split_ifs with h1
      · rw [hsing_roots h1, Finset.coe_singleton, Set.mem_singleton_iff] at hr_mem
        rw [← hr_mem]; exact hreach_h
      · have hge2 : 2 ≤ (natBits n).card := by omega
        have hadj_d : hyperDAG.graph.Adj (.digest n) (.tree r) := by
          change HyperVertex.tree r ∈ hyperOut (.digest n)
          simp [hyperOut, hge2, Finset.mem_coe.mp hr_mem]
        exact Relation.ReflTransGen.head hadj_d hreach_h
    · intro v hv
      rw [Set.mem_singleton_iff.mp hv]
      unfold hyperDigestVertex
      split_ifs with h1
      · have ⟨_, _, _, _, hmem⟩ := minBit_spec hn
        exact hyper_tree_labelDetermines (htight.2 _ (Finset.mem_coe.mpr hmem))
      · have hge2 : 2 ≤ (natBits n).card := by omega
        intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
        cases π with
        | nil => simp at hhead
        | cons a as =>
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
          cases as with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
            have ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (natBits n).card)
            have hr_mem : TreeVertex.inner ((n / 2 ^ r) * 2 ^ r) r ∈ treeRoots n :=
              Finset.mem_image.mpr ⟨r, hr, rfl⟩
            exact (isSink_iff.mp hs (.tree (.inner ((n / 2 ^ r) * 2 ^ r) r))
              (by simp [hyperDAG, hyperOut, hge2, hr_mem])).elim
          | cons b bs =>
            have hab : b ∈ hyperOut (.digest n) := List.IsChain.rel hchain
            simp only [hyperOut, hge2, ↓reduceIte, Finset.mem_image] at hab
            obtain ⟨r, hr_mem, rfl⟩ := hab
            have hmax : IsMaximalPathFrom hyperDAG.graph (.tree r) (.tree r :: bs) :=
              ⟨s, ⟨hchain.tail, rfl, by simpa using hlast⟩, hs⟩
            obtain ⟨u, hu, huU⟩ :=
              hyper_tree_labelDetermines (htight.2 r (Finset.mem_coe.mpr hr_mem)) _ hmax
            exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩
  commitSet_determines := fun n hn => by
    unfold hyperDigestVertex hyperDigestPool
    split_ifs with h1
    · have ⟨_, _, _, _, hmem⟩ := minBit_spec hn
      exact labelDetermines_of_mem (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
    · have hcard_pos : 1 ≤ (natBits n).card := Finset.card_pos.mpr (natBits_nonempty hn)
      have hge2 : 2 ≤ (natBits n).card := by omega
      intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
      cases π with
      | nil => simp at hhead
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          have ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (natBits n).card)
          have hr_mem : TreeVertex.inner ((n / 2 ^ r) * 2 ^ r) r ∈ treeRoots n :=
            Finset.mem_image.mpr ⟨r, hr, rfl⟩
          exact (isSink_iff.mp hs (.tree (.inner ((n / 2 ^ r) * 2 ^ r) r))
            (by simp [hyperDAG, hyperOut, hge2, hr_mem])).elim
        | cons b bs =>
          have hab : b ∈ hyperOut (.digest n) := List.IsChain.rel hchain
          simp only [hyperOut, hge2, ↓reduceIte] at hab
          exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), Finset.mem_coe.mpr hab⟩
  certificateVertices_union := fun {len_s len_t} hs hlt => by
    obtain ⟨_, hns_tree, hreach_tree, _, hpow1⟩ := merkleCertPath_props hs hlt
    have ⟨_, _, _, _, hroot_k, _⟩ := hyperCoverHeight_spec hs (le_of_lt hlt)
    unfold hyperDigestVertex hyperCertVertices
    split_ifs with h1
    · obtain ⟨hz_lt, _⟩ := hpow1 h1
      have hk_eq : treeAnc len_s (hyperCoverHeight len_s len_t) =
          TreeVertex.inner len_t (minBit len_t) := by
        have ⟨_, _, _, _, hmem_t⟩ := minBit_spec (by omega : 1 ≤ len_t)
        have hsing : treeRoots len_t = {TreeVertex.inner len_t (minBit len_t)} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem_t)
            (by rw [treeRoots_card_eq, h1, Finset.card_singleton])).symm
        rw [hsing, Finset.mem_singleton] at hroot_k
        exact hroot_k
      have hk_in : treeAnc len_s (hyperCoverHeight len_s len_t) ∈ merkleCertPath len_s len_t :=
        Finset.mem_image.mpr ⟨hyperCoverHeight len_s len_t, Finset.mem_Ioc.mpr ⟨hz_lt, le_rfl⟩, rfl⟩
      have hv_in : HyperVertex.tree (.inner len_t (minBit len_t)) ∈
          ((merkleCertPath len_s len_t).image HyperVertex.tree : Set HyperVertex) := by
        rw [← hk_eq]; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hk_in, rfl⟩)
      refine ⟨hv_in, ?_, ?_⟩
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        obtain ⟨htop, hr⟩ := hreach_tree u hu
        have hlift : ∀ x y : {v // v ∈ (merkleCertPath len_s len_t : Set TreeVertex)},
            Relation.ReflTransGen
              (merkleTreeDAG.graph.induce (merkleCertPath len_s len_t : Set TreeVertex)).Adj x y →
            Relation.ReflTransGen
              (hyperDAG.graph.induce
                ((merkleCertPath len_s len_t).image HyperVertex.tree : Set HyperVertex)).Adj
              ⟨.tree x.1, Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
              ⟨.tree y.1, Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨y.1, Finset.mem_coe.mp y.2, rfl⟩)⟩ := by
          intro x y hrxy
          induction hrxy with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hadj ih =>
            refine Relation.ReflTransGen.tail ih ((Digraph.induce_adj).mpr ?_)
            exact Finset.mem_image.mpr ⟨_, (Digraph.induce_adj).mp hadj, rfl⟩
        have hres := hlift ⟨_, Finset.mem_coe.mpr htop⟩ ⟨u, Finset.mem_coe.mpr hu⟩ hr
        convert hres using 1
        exact Subtype.ext (congrArg HyperVertex.tree hk_eq.symm)
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        rw [isSink_iff]; intro hsink
        exact hns_tree u hu (isSink_iff.mpr fun x hx =>
          hsink (.tree x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    · have hcard_pos : 1 ≤ (natBits len_t).card :=
        Finset.card_pos.mpr (natBits_nonempty (by omega))
      have hge2 : 2 ≤ (natBits len_t).card := by omega
      set P : Finset HyperVertex :=
        insert (HyperVertex.digest len_t) ((merkleCertPath len_s len_t).image HyperVertex.tree)
      have hv_in : HyperVertex.digest len_t ∈ (P : Set HyperVertex) :=
        Finset.mem_coe.mpr (Finset.mem_insert_self ..)
      refine ⟨hv_in, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw_tree
        · exact Relation.ReflTransGen.refl
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw_tree
          obtain ⟨htop, hr⟩ := hreach_tree u hu
          have hadj_top : (hyperDAG.graph.induce (P : Set HyperVertex)).Adj
              ⟨.digest len_t, hv_in⟩
              ⟨.tree (treeAnc len_s (hyperCoverHeight len_s len_t)),
                Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨_, htop, rfl⟩))⟩ := by
            rw [Digraph.induce_adj]
            change HyperVertex.tree (treeAnc len_s (hyperCoverHeight len_s len_t)) ∈
              hyperOut (.digest len_t)
            simp [hyperOut, hge2, hroot_k]
          have hlift : ∀ x y : {v // v ∈ (merkleCertPath len_s len_t : Set TreeVertex)},
              Relation.ReflTransGen
                (merkleTreeDAG.graph.induce (merkleCertPath len_s len_t : Set TreeVertex)).Adj x y →
              Relation.ReflTransGen (hyperDAG.graph.induce (P : Set HyperVertex)).Adj
                ⟨.tree x.1, Finset.mem_coe.mpr
                  (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩))⟩
                ⟨.tree y.1, Finset.mem_coe.mpr
                  (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨y.1, Finset.mem_coe.mp y.2, rfl⟩))⟩ := by
            intro x y hrxy
            induction hrxy with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hadj ih =>
              refine Relation.ReflTransGen.tail ih ((Digraph.induce_adj).mpr ?_)
              exact Finset.mem_image.mpr ⟨_, (Digraph.induce_adj).mp hadj, rfl⟩
          exact Relation.ReflTransGen.head hadj_top
            (hlift ⟨_, Finset.mem_coe.mpr htop⟩ ⟨u, Finset.mem_coe.mpr hu⟩ hr)
      · intro w hw
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw_tree
        · rw [isSink_iff]; intro hsink
          have ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (natBits len_t).card)
          have hr_mem : TreeVertex.inner ((len_t / 2 ^ r) * 2 ^ r) r ∈ treeRoots len_t :=
            Finset.mem_image.mpr ⟨r, hr, rfl⟩
          exact hsink (.tree (.inner ((len_t / 2 ^ r) * 2 ^ r) r))
            (by simp [hyperDAG, hyperOut, hge2, hr_mem])
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw_tree
          rw [isSink_iff]; intro hsink
          exact hns_tree u hu (isSink_iff.mpr fun x hx =>
            hsink (.tree x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  commitSet_subset_outNbhd := fun {len_s len_t} hs hlt => by
    obtain ⟨_, _, _, hroots_cov, hpow1⟩ := merkleCertPath_props hs hlt
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    rw [hyperDAG.mem_outNbhdFinset]
    unfold hyperCertVertices
    split_ifs with h1
    · have hout := (hpow1 h1).2 hr
      obtain ⟨hnot, u, hu, huv⟩ := merkleTreeDAG.mem_outNbhdFinset.mp hout
      refine ⟨by simp [hnot], .tree u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
        Finset.mem_image.mpr ⟨r, huv, rfl⟩⟩
    · have hcard_pos : 1 ≤ (natBits len_t).card :=
        Finset.card_pos.mpr (natBits_nonempty (by omega))
      have hge2 : 2 ≤ (natBits len_t).card := by omega
      obtain ⟨hnot, hrt | hout⟩ := hroots_cov r hr
      · refine ⟨by simp [hnot], .digest len_t, Finset.mem_insert_self .., ?_⟩
        change HyperVertex.tree r ∈ hyperOut (.digest len_t)
        simp [hyperOut, hge2, hrt]
      · obtain ⟨_, u, hu, huv⟩ := merkleTreeDAG.mem_outNbhdFinset.mp hout
        refine ⟨by simp [hnot], .tree u,
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩),
          Finset.mem_image.mpr ⟨r, huv, rfl⟩⟩

/-- **Exact Positional Certificate Size of Hypercore (`main.tex:824`)**:
for every `n ≥ 2`, `|N⁺_{G_hyper}(hyperCertPool n)| = 2 * Nat.clog 2 n`. -/
theorem hypercore_certPool_card {n : ℕ} (hn : 2 ≤ n) :
    (hypercoreGraph.dag.outNbhdFinset (hyperCertPool n)).card = 2 * Nat.clog 2 n := by
  change (hyperDAG.outNbhdFinset ((treeCertPool n).image HyperVertex.tree)).card = 2 * Nat.clog 2 n
  rw [hyper_outNbhd_image,
    Finset.card_image_of_injective _ (fun _ _ h => HyperVertex.tree.inj h),
    treeCertPool_outNbhd_card hn]

/-- `hyperCertPool` is a valid certificate pool for `G_hyper` (`main.tex:826–830`). -/
theorem hypercore_certPool_valid : IsCertificatePool hypercoreGraph hyperCertPool := by
  intro len_s len_t hs hlt
  have ht1 : 1 ≤ len_t := by omega
  have hpath_sub := (merkleCertPath_props hs hlt).1
  have hroots_sub := treeRoots_subset_pool_union_outNbhd ht1
  have hdet_pool : ∀ n, ∀ v ∈ treeCertPool n ∪ merkleTreeDAG.outNbhdFinset (treeCertPool n),
      LabelDetermines hyperDAG.graph
        (hyperDAG.outNbhdFinset (hyperCertPool n) : Set HyperVertex) (.tree v) := by
    intro n v hv
    have hEq : (hyperDAG.outNbhdFinset (hyperCertPool n) : Set HyperVertex) =
        HyperVertex.tree '' (merkleTreeDAG.outNbhdFinset (treeCertPool n) : Set TreeVertex) := by
      rw [hyperCertPool, hyper_outNbhd_image, Finset.coe_image]
    rw [hEq]
    rcases Finset.mem_union.mp hv with hpool | hout
    · exact hyper_tree_labelDetermines
        (merkleTree_outNbhd_labelDetermines_mem (fun _ hw => treeCertPool_not_isSink hw) hpool)
    · exact labelDetermines_of_mem (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hout))
  intro w hw
  obtain ⟨_, u, hu, huw⟩ := hyperDAG.mem_outNbhdFinset.mp (Finset.mem_coe.mp hw)
  change w ∈ hyperOut u at huw
  have hu_cases : u = .digest len_t ∨ ∃ a ∈ merkleCertPath len_s len_t, u = .tree a := by
    change u ∈ hyperCertVertices len_s len_t at hu
    unfold hyperCertVertices at hu
    split_ifs at hu with h1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; exact Or.inr ⟨a, ha, rfl⟩
    · rcases Finset.mem_insert.mp hu with rfl | hmem
      · exact Or.inl rfl
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem; exact Or.inr ⟨a, ha, rfl⟩
  rcases hu_cases with rfl | ⟨a, ha, rfl⟩
  · simp only [hyperOut] at huw
    split_ifs at huw with h2
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp huw
      exact labelDetermines_mono Set.subset_union_right
        (hdet_pool len_t r (hroots_sub hr))
    · simp at huw
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp huw
    rcases Finset.mem_union.mp (hpath_sub ha) with ha_s | ha_t
    · apply labelDetermines_mono Set.subset_union_left
      by_cases hb_s : b ∈ treeCertPool len_s
      · exact hdet_pool len_s b (Finset.mem_union_left _ hb_s)
      · exact hdet_pool len_s b (Finset.mem_union_right _
          (merkleTreeDAG.mem_outNbhdFinset.mpr ⟨hb_s, a, ha_s, hb⟩))
    · apply labelDetermines_mono Set.subset_union_right
      by_cases hb_t : b ∈ treeCertPool len_t
      · exact hdet_pool len_t b (Finset.mem_union_left _ hb_t)
      · exact hdet_pool len_t b (Finset.mem_union_right _
          (merkleTreeDAG.mem_outNbhdFinset.mpr ⟨hb_t, a, ha_t, hb⟩))

/-- `hyperDigestPool` is a valid digest pool for `G_hyper` (`main.tex:832`). -/
theorem hypercore_digestPool_valid : IsDigestPool hypercoreGraph hyperDigestPool := by
  intro n _
  have hset_eq : (hyperDigestPool n : Set HyperVertex) ∪ {.tree (.sink (n + 1))} =
      HyperVertex.tree '' ((treeRoots n : Set TreeVertex) ∪ {.sink (n + 1)}) := by
    ext x
    simp only [hyperDigestPool, Finset.coe_image, Set.mem_union, Set.mem_image,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨r, hr, rfl⟩ | rfl)
      · exact ⟨r, Or.inl hr, rfl⟩
      · exact ⟨.sink (n + 1), Or.inr rfl, rfl⟩
    · rintro ⟨u, hu | rfl, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr rfl
  have hroots : LabelDeterminesSet hyperDAG.graph
      ((hyperDigestPool n : Set HyperVertex) ∪ {.tree (.sink (n + 1))})
      (hyperDigestPool (n + 1) : Set HyperVertex) := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [hset_eq]
    exact hyper_tree_labelDetermines (treeRoots_labelDetermines_succ n r (Finset.mem_coe.mpr hr))
  refine ⟨?_, hroots⟩
  exact labelDetermines_trans (hypercoreGraph.commitSet_determines (n + 1) (by omega)) hroots

/-- **Super-linear Edge Count of `G_hyper` (`main.tex:834`)**:
for every `k : ℕ`, the digest-node edges for `i < 2^k` satisfy
`2 * ∑_{i < 2^k} |(hyperDAG.outFinset (.digest i))| + 2 * k = k * 2^k` (`Ω(n log n)`). -/
theorem hypercore_edges_superlinear (k : ℕ) :
    2 * (∑ i ∈ Finset.range (2 ^ k), (hyperDAG.outFinset (.digest i)).card) + 2 * k =
      k * 2 ^ k := by
  have hterm : ∀ i,
      (hyperDAG.outFinset (.digest i)).card + (if (natBits i).card = 1 then 1 else 0) =
        (natBits i).card := by
    intro i
    change (hyperOut (.digest i)).card + _ = _
    simp only [hyperOut]
    by_cases h0 : (natBits i).card = 0
    · simp [h0]
    · by_cases h1 : (natBits i).card = 1
      · simp [h1]
      · have h2 : 2 ≤ (natBits i).card := by omega
        simp only [h2, ↓reduceIte, h1, add_zero]
        rw [Finset.card_image_of_injective _ (fun _ _ h => HyperVertex.tree.inj h),
          treeRoots_card_eq]
  have hsum : (∑ i ∈ Finset.range (2 ^ k), (hyperDAG.outFinset (.digest i)).card) +
      (∑ i ∈ Finset.range (2 ^ k), if (natBits i).card = 1 then 1 else 0) =
      ∑ i ∈ Finset.range (2 ^ k), (natBits i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hones : ((Finset.range (2 ^ k)).filter fun i => (natBits i).card = 1) =
      (Finset.range k).image (fun j => 2 ^ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, hcard1⟩
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      have hi_eq : i = 2 ^ j := by
        rw [← sum_two_pow_natBits i, hj, Finset.sum_singleton]
      have hjk : j < k := by
        by_contra hge
        have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact ⟨j, hjk, hi_eq.symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.pow_lt_pow_right (by decide) hj, by rw [natBits_two_pow j, Finset.card_singleton]⟩
  have hsum_ones : ∑ i ∈ Finset.range (2 ^ k), (if (natBits i).card = 1 then 1 else 0) = k := by
    rw [Finset.sum_boole, Nat.cast_id, hones,
      Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide)), Finset.card_range]
  have hfull := two_mul_sum_natBits_card_range k
  omega

end Papers.arxiv_2308_13836
