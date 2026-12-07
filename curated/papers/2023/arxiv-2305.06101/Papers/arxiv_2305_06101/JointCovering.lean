module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2305.06101v2,
   https://arxiv.org/abs/2305.06101, DOI: https://doi.org/10.1109/tit.2024.3425808. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BinarySumComplexity
public import PaperLib.InformationTheory.Coding.AmalgamatedCovering
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2305_06101.Combinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Computation and Generalized Covering Radius

Formalizes joint `{-1, 1}` sign-agreement bounds, joint uncoded-plus-sum universal protocols,
generalized covering radius universal systematic protocols over binary codes, exact generalized
covering radii of binary Hamming codes (`R_θ(ℋ_m) = min θ m`, with
`generalizedCoveringRadius_binaryHammingCode_eq_of_le` for `θ ≤ m` and
`generalizedCoveringRadius_binaryHammingCode_three_four` showing `R_4(ℋ_3) = 3 < 4` at line 1226
of `arXiv:2305.06101v2`), explicit Theorem 5 vs. Theorem 2 + Theorem 4 comparisons
(`theorem5_eq_theorem2_mul_theorem4_of_generalizedCoveringRadius_eq`,
`theorem5_strict_improvement_binaryHammingCode`, `theorem5_strict_improvement_hamming74_four`), and
the `[9, 4]_2` code `code9` achieving `(17 / 9, 5 / 9)` systematic feasibility for complexity-`2`
sets under standard Lean axioms.

## Source correspondence

Section VI (`\label{section:generalized_covering}`, lines 1186–1240) of `Acess_full.tex`
(`arXiv:2305.06101v2`): Lemma 4 (`exists_joint_pmOne_agreement`), Proposition 13
(`jointIdentityProtocol`, `isSystematicUniversalFeasible_joint`), Definition 8 & Theorem 5
(`genCoveringProtocol`, `isSystematicUniversalFeasible_of_generalizedCovering`), Section VI
line-1226 comparison lemmas (`theorem5_eq_theorem2_mul_theorem4_of_generalizedCoveringRadius_eq`,
`theorem5_strict_improvement_binaryHammingCode`, `theorem5_strict_improvement_hamming74_four`),
`[9, 4]_2` code (`code9`, `generalizedCoveringRadius_code9_two`,
`code9_dominates_twoValued_universal`), and concrete non-vacuity witness
(`witness_genCoveringProtocol_code9`).
-/

public section
namespace Papers.arxiv_2305_06101
open Finset Function InformationTheory Matrix TauCeti

private abbrev CoeffSub (A : Finset ℝ) (k : ℕ) :=
  {w : Fin k → ℝ // w ∈ coeffVectors (A : Set ℝ) k}

/-! ### 1. Joint `{-1, 1}` sign agreement and `{-1, 1}` vector decomposition -/

/-- **Joint sign-agreement lemma (integer form)**: `k ≤ 2 ^ θ * B.card` with `s i * W i j = 1`. -/
theorem exists_joint_pmOne_agreement_nat {θ k : ℕ} {W : Fin θ → Fin k → ℝ}
    (hW : ∀ i, W i ∈ coeffVectors pmOneSet k) :
    ∃ (B : Finset (Fin k)) (s : Fin θ → ℝ), s ∈ coeffVectors pmOneSet θ ∧
      k ≤ 2 ^ θ * B.card ∧ ∀ (i : Fin θ), ∀ j ∈ B, s i * W i j = 1 := by
  induction θ with
  | zero => exact ⟨univ, Fin.elim0, mem_coeffVectors.mpr fun i ↦ Fin.elim0 i, by simp,
      fun i ↦ Fin.elim0 i⟩
  | succ θ ih =>
    obtain ⟨B₀, s₀, hs₀, hcard₀, hagree₀⟩ :=
      ih (W := fun i ↦ W (Fin.castSucc i)) (fun i ↦ hW (Fin.castSucc i))
    let Bpos := B₀.filter fun j ↦ W (Fin.last θ) j = 1
    let Bneg := B₀.filter fun j ↦ ¬ W (Fin.last θ) j = 1
    have hpart : Bpos.card + Bneg.card = B₀.card := card_filter_add_card_filter_not _
    by_cases hpos : Bneg.card ≤ Bpos.card
    · refine ⟨Bpos, Fin.snoc s₀ 1, mem_coeffVectors.mpr <| Fin.lastCases (by simp)
        (fun i ↦ by simpa using (mem_coeffVectors.mp hs₀) i), hcard₀.trans
        ((Nat.mul_le_mul_left _ (by omega : B₀.card ≤ 2 * Bpos.card)).trans_eq (by ring)),
        fun i j hj ↦ Fin.lastCases (by simp [(mem_filter.mp hj).2])
          (fun i' ↦ by simpa using hagree₀ i' j (mem_filter.mp hj).1) i⟩
    · refine ⟨Bneg, Fin.snoc s₀ (-1), mem_coeffVectors.mpr <| Fin.lastCases (by simp)
        (fun i ↦ by simpa using (mem_coeffVectors.mp hs₀) i), hcard₀.trans
        ((Nat.mul_le_mul_left _ (by omega : B₀.card ≤ 2 * Bneg.card)).trans_eq (by ring)),
        fun i j hj ↦ ?_⟩
      obtain ⟨hjB₀, hjne⟩ := mem_filter.mp hj
      have hj_n := (mem_pmOneSet.mp ((mem_coeffVectors.mp (hW (Fin.last θ))) j)).resolve_right hjne
      exact Fin.lastCases (by simp [hj_n]) (fun i' ↦ by simpa using hagree₀ i' j hjB₀) i
/-- **Joint sign-agreement lemma**: `(k : ℝ) / 2 ^ θ ≤ B.card` with `s i * W i j = 1` on `B`. -/
theorem exists_joint_pmOne_agreement {θ k : ℕ} {W : Fin θ → Fin k → ℝ}
    (hW : ∀ i, W i ∈ coeffVectors pmOneSet k) :
    ∃ (B : Finset (Fin k)) (s : Fin θ → ℝ), s ∈ coeffVectors pmOneSet θ ∧
      (k : ℝ) / (2 : ℝ) ^ θ ≤ (B.card : ℝ) ∧ ∀ (i : Fin θ), ∀ j ∈ B, s i * W i j = 1 := by
  obtain ⟨B, s, hs, hcard, hagree⟩ := exists_joint_pmOne_agreement_nat hW
  exact ⟨B, s, hs, (div_le_iff₀ (by positivity)).mpr
    (by simpa [mul_comm] using (Nat.cast_le (α := ℝ)).mpr hcard), hagree⟩
private lemma eq_of_pmOne_mul_eq_one {a b : ℝ} (ha : a ∈ pmOneSet) (hab : a * b = 1) : b = a := by
  rcases mem_pmOneSet.mp ha with rfl | rfl <;> linarith
private lemma ceil_div_le_of_le_mul {k d b : ℕ} (hd : 0 < d) (h : k ≤ d * b) :
    (k + d - 1) / d ≤ b := by rw [Nat.div_le_iff_le_mul_add_pred hd]; omega
/-- Decomposes `w ∈ coeffVectors (A : Set ℝ) k` into `A.binarySumComplexity` `{-1, 1}` vectors. -/
theorem exists_pmOne_decomp (A : Finset ℝ) {k : ℕ} {w : Fin k → ℝ}
    (hw : w ∈ coeffVectors (A : Set ℝ) k) : ∃ (W : Fin A.binarySumComplexity → Fin k → ℝ)
      (lam : Fin A.binarySumComplexity → ℝ) (lam₀ : ℝ),
      (∀ i, W i ∈ coeffVectors pmOneSet k) ∧ ∀ j : Fin k, w j = (∑ i, lam i * W i j) + lam₀ := by
  obtain ⟨a, b, hab⟩ := hasBinarySumDecomp_iff.mp (hasBinarySumDecomp_binarySumComplexity A)
  choose I hIj using fun j ↦ mem_binaryPairSumset_iff.mp (hab ((mem_coeffVectors.mp hw) j))
  let W : Fin A.binarySumComplexity → Fin k → ℝ := fun i j ↦ if i ∈ I j then 1 else -1
  refine ⟨W, fun i ↦ (a i - b i) / 2, ∑ i, (a i + b i) / 2,
    fun i ↦ mem_coeffVectors.mpr fun j ↦ by dsimp [W]; split_ifs <;> simp, fun j ↦ ?_⟩
  rw [← hIj j, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp [W]; split_ifs <;> ring
private lemma sum_weighted_pmOne_decomp {θ k : ℕ} {w x : Fin k → ℝ} {W : Fin θ → Fin k → ℝ}
    {lam : Fin θ → ℝ} {lam₀ : ℝ} (hw : ∀ j, w j = (∑ i, lam i * W i j) + lam₀) :
    (∑ i, lam i * ∑ j, W i j * x j) + lam₀ * ∑ j, x j = ∑ j, w j * x j := by
  calc (∑ i, lam i * ∑ j, W i j * x j) + lam₀ * ∑ j, x j
      = (∑ j, ∑ i, lam i * W i j * x j) + ∑ j, lam₀ * x j := by
        rw [mul_sum, ← sum_comm]; congr 1; exact sum_congr rfl fun _ _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j, w j * x j := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by rw [← sum_mul, ← add_mul, hw j]

/-! ### 2. Joint uncoded-plus-sum universal protocol -/

private lemma hasLinearDecoding_of_linearMap {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (L : ∀ w, (P.query w → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ w v, P.decode w v = L w v) : P.HasLinearDecoding := by
  classical
  rw [LinearCompProtocol.hasLinearDecoding_iff]; intro w
  let μ : Fin n → ℝ := fun i ↦ if hi : i ∈ P.query w then L w (Pi.single ⟨i, hi⟩ 1) else 0
  refine ⟨μ, fun i hi ↦ by simp [μ, hi], fun x ↦ ?_⟩
  let u : P.query w → ℝ := fun q ↦ P.encode x q.1
  rw [hL w u]; conv_lhs => rw [show u = ∑ q : P.query w, u q • Pi.single q (1 : ℝ) by
    ext q; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum, ← sum_attach (P.query w) (fun i ↦ μ i * P.encode x i), univ_eq_attach]
  exact sum_congr rfl fun q _ ↦ by rw [(L w).map_smul, smul_eq_mul, mul_comm]; simp [μ, u, q.2]
/-- Universal systematic `(k + 1)`-server encoder storing `x 0, ..., x (k - 1)` and `∑ j, x j`. -/
def jointIdentityEncoder (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] Fin (k + 1) → ℝ := appendAllOnes LinearMap.id
/-- Definitional expansion of `jointIdentityEncoder`. -/
theorem jointIdentityEncoder_def (k : ℕ) :
    jointIdentityEncoder k = appendAllOnes LinearMap.id := by rfl
private noncomputable def mkJointTuple (A : Finset ℝ) {k : ℕ} (w : CoeffSub A k) :=
  let dec := exists_pmOne_decomp A w.2
  let agr := exists_joint_pmOne_agreement_nat dec.choose_spec.choose_spec.choose_spec.1
  (dec.choose, dec.choose_spec.choose, dec.choose_spec.choose_spec.choose,
    agr.choose, agr.choose_spec.choose)
private lemma mkJointTuple_spec (A : Finset ℝ) {k : ℕ} (w : CoeffSub A k) :
    let c := mkJointTuple A w
    (∀ j, w.1 j = (∑ i, c.2.1 i * c.1 i j) + c.2.2.1) ∧
      c.2.2.2.2 ∈ coeffVectors pmOneSet A.binarySumComplexity ∧
      k ≤ 2 ^ A.binarySumComplexity * c.2.2.2.1.card ∧
      ∀ i, ∀ j ∈ c.2.2.2.1, c.2.2.2.2 i * c.1 i j = 1 := by
  dsimp only [mkJointTuple]; let dec := exists_pmOne_decomp A w.2
  let agr := exists_joint_pmOne_agreement_nat dec.choose_spec.choose_spec.choose_spec.1
  exact ⟨dec.choose_spec.choose_spec.choose_spec.2, agr.choose_spec.choose_spec.1,
    agr.choose_spec.choose_spec.2.1, agr.choose_spec.choose_spec.2.2⟩
private noncomputable def jointQuerySet {k : ℕ} (B : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  ((univ \ B).map Fin.castSuccEmb) ∪ {Fin.last k}
private noncomputable def jointDecodeLin (A : Finset ℝ) {k : ℕ} (w : CoeffSub A k) :
    (jointQuerySet (mkJointTuple A w).2.2.2.1 → ℝ) →ₗ[ℝ] ℝ :=
  let c := mkJointTuple A w
  let pLast := LinearMap.proj ⟨Fin.last k, mem_union_right _ (mem_singleton_self _)⟩
  (∑ i, c.2.1 i • (c.2.2.2.2 i • pLast + ∑ j ∈ (univ \ c.2.2.2.1).attach,
    (c.1 i j.1 - c.2.2.2.2 i) • LinearMap.proj
      ⟨Fin.castSucc j.1, mem_union_left _ (mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩)) + c.2.2.1 • pLast
/-- Finite joint-computation protocol for `A : Finset ℝ` using `jointIdentityEncoder k`. -/
noncomputable def jointIdentityProtocol (A : Finset ℝ) (k : ℕ) : AccessProtocol (A : Set ℝ) k
    (k + 1) (k - (k + 2 ^ A.binarySumComplexity - 1) / 2 ^ A.binarySumComplexity + 1) where
  encode := jointIdentityEncoder k
  query w := jointQuerySet (mkJointTuple A w).2.2.2.1
  card_query_le w := by
    have hceil := ceil_div_le_of_le_mul (by positivity) (mkJointTuple_spec A w).2.2.1
    refine (card_union_le _ _).trans ?_
    rw [card_map, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
    omega
  decode w := jointDecodeLin A w
  correct w x := by
    let c := mkJointTuple A w; obtain ⟨hw, hs, _, hagree⟩ := mkJointTuple_spec A w
    change jointDecodeLin A w (fun q ↦ jointIdentityEncoder k x q.1) = ∑ j, w.1 j * x j
    simp only [jointDecodeLin, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, jointIdentityEncoder_def, appendAllOnes_last,
      appendAllOnes_castSucc, LinearMap.id_apply]
    have hrow (i : Fin A.binarySumComplexity) : c.2.2.2.2 i * (∑ j : Fin k, x j) +
        ∑ j ∈ (univ \ c.2.2.2.1).attach, (c.1 i j.1 - c.2.2.2.2 i) * x j.1 =
        ∑ j : Fin k, c.1 i j * x j := by
      rw [sum_attach (univ \ c.2.2.2.1) (fun j ↦ (c.1 i j - c.2.2.2.2 i) * x j), mul_sum,
        ← sum_sdiff (subset_univ c.2.2.2.1) (f := fun j ↦ c.2.2.2.2 i * x j),
        show ∑ j ∈ c.2.2.2.1, c.2.2.2.2 i * x j = ∑ j ∈ c.2.2.2.1, c.1 i j * x j from
          sum_congr rfl fun j hj ↦ by
            rw [eq_of_pmOne_mul_eq_one ((mem_coeffVectors.mp hs) i) (hagree i j hj)],
        add_right_comm, ← sum_add_distrib, show ∑ j ∈ univ \ c.2.2.2.1,
          (c.2.2.2.2 i * x j + (c.1 i j - c.2.2.2.2 i) * x j) = ∑ j ∈ univ \ c.2.2.2.1,
            c.1 i j * x j from sum_congr rfl fun _ _ ↦ by ring, sum_sdiff (subset_univ _)]
    rw [sum_congr rfl fun i _ ↦ by rw [hrow i]]; exact sum_weighted_pmOne_decomp hw
@[simp] theorem jointIdentityProtocol_encode (A : Finset ℝ) (k : ℕ) :
    (jointIdentityProtocol A k).encode = jointIdentityEncoder k := by rfl
/-- `jointIdentityProtocol A k` is systematic for every `A` and `k`. -/
theorem jointIdentityProtocol_isSystematic (A : Finset ℝ) (k : ℕ) :
    (jointIdentityProtocol A k).IsSystematic :=
  LinearCompProtocol.isSystematic_iff.mpr ⟨Fin.castSuccEmb, fun _ _ ↦ by
    simp [jointIdentityEncoder_def]⟩
/-- `jointIdentityProtocol A k` satisfies `HasLinearDecoding` for every `A` and `k`. -/
theorem jointIdentityProtocol_hasLinearDecoding (A : Finset ℝ) (k : ℕ) :
    (jointIdentityProtocol A k).HasLinearDecoding :=
  hasLinearDecoding_of_linearMap (jointIdentityProtocol A k) (jointDecodeLin A) (fun _ _ ↦ rfl)
private lemma tendsto_inv_succ :
    Filter.Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
private lemma tendsto_block_plus_one_div {p m : ℕ} (hp : 0 < p) :
    Filter.Tendsto (fun i : ℕ ↦ ((((i + 1) * m + 1 : ℕ) : ℝ) / (((i + 1) * p : ℕ) : ℝ)))
      Filter.atTop (nhds ((m : ℝ) / (p : ℝ))) := by
  have h1 := (by simpa using tendsto_inv_succ.div_const (p : ℝ) :
    Filter.Tendsto (fun i : ℕ ↦ ((1 : ℝ) / ((i : ℝ) + 1)) / (p : ℝ)) Filter.atTop (nhds 0)
    ).const_add ((m : ℝ) / (p : ℝ))
  rw [add_zero] at h1; refine h1.congr fun i ↦ ?_
  have : ((i : ℝ) + 1) ≠ 0 := by positivity
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'; push_cast; field_simp
/-- **Joint computation universal feasibility**: `(1, 1 - 1 / 2 ^ C(A))` for all `A : Finset ℝ`. -/
theorem isSystematicUniversalFeasible_joint :
    IsSystematicUniversalFeasible 1 (fun A ↦ 1 - 1 / (2 : ℝ) ^ A.binarySumComplexity) := by
  rw [isSystematicUniversalFeasible_iff]
  refine ⟨fun i ↦ i + 1, fun i ↦ (i + 1) + 1, fun i ↦ jointIdentityEncoder (i + 1),
    fun _ _ hij ↦ Nat.add_lt_add_right hij 1,
    fun i ↦ ⟨Fin.castSuccEmb, fun _ _ ↦ by simp [jointIdentityEncoder_def]⟩,
    by simpa using tendsto_block_plus_one_div (p := 1) (m := 1) zero_lt_one, fun A ↦ ?_⟩
  set d : ℕ := 2 ^ A.binarySumComplexity with hd_def
  have hd2 : 2 ≤ d := by
    simpa [hd_def] using Nat.pow_le_pow_right (by decide) (one_le_binarySumComplexity A)
  refine ⟨fun i ↦ (i + 1) - (i + 1 + d - 1) / d + 1,
    fun i ↦ ⟨jointIdentityProtocol A (i + 1), rfl⟩, ?_⟩
  have hcast_d : (d : ℝ) = (2 : ℝ) ^ A.binarySumComplexity := by simp [hd_def]
  have hhi : Filter.Tendsto (fun i : ℕ ↦ 1 - 1 / (d : ℝ) + (1 : ℝ) / ((i : ℝ) + 1)) Filter.atTop
      (nhds (1 - 1 / (2 : ℝ) ^ A.binarySumComplexity)) := by
    simpa [hcast_d] using (tendsto_const_nhds (x := 1 - 1 / (d : ℝ))).add tendsto_inv_succ
  have hlo : Filter.Tendsto (fun _ : ℕ ↦ 1 - 1 / (d : ℝ)) Filter.atTop
      (nhds (1 - 1 / (2 : ℝ) ^ A.binarySumComplexity)) := by simp [hcast_d]
  have hqd (i : ℕ) : i + 1 ≤ (i + 1 + d - 1) / d * d ∧ (i + 1 + d - 1) / d * d ≤ i + 1 + d ∧
      (i + 1 + d - 1) / d ≤ i + 1 := by
    have h1 := Nat.lt_mul_div_succ (i + 1 + d - 1) (by omega : 0 < d)
    have h2 := Nat.div_mul_le_self (i + 1 + d - 1) d
    rw [mul_comm, add_mul, one_mul] at h1; refine ⟨by omega, by omega, ?_⟩
    rw [show i + 1 + d - 1 = i + d by omega, Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun i ↦ ?_) (fun i ↦ ?_)
  · have hq_b : (((i + 1 + d - 1) / d : ℕ) : ℝ) ≤ ((i : ℝ) + 1 + (d : ℝ)) / (d : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (hqd i).2.1)
    rw [Nat.cast_add, Nat.cast_sub (hqd i).2.2, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ (by positivity)]
    linarith [show (1 - 1 / (d : ℝ)) * ((i : ℝ) + 1) =
      ((i : ℝ) + 1) - ((i : ℝ) + 1 + (d : ℝ)) / (d : ℝ) + 1 by field_simp; ring]
  · have hq_b : ((i : ℝ) + 1) / (d : ℝ) ≤ (((i + 1 + d - 1) / d : ℕ) : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (hqd i).1)
    rw [Nat.cast_add, Nat.cast_sub (hqd i).2.2, Nat.cast_add, Nat.cast_one,
      div_le_iff₀ (by positivity)]
    linarith [show (1 - 1 / (d : ℝ) + 1 / ((i : ℝ) + 1)) * ((i : ℝ) + 1) =
      ((i : ℝ) + 1) - ((i : ℝ) + 1) / (d : ℝ) + 1 by field_simp]
/-- Universal feasibility of `(1, 1 - 1 / 2 ^ A.binarySumComplexity)`. -/
theorem isUniversalFeasible_joint :
    IsUniversalFeasible 1 (fun A ↦ 1 - 1 / (2 : ℝ) ^ A.binarySumComplexity) :=
  isSystematicUniversalFeasible_joint.isUniversalFeasible
/-- Systematic `(A : Set ℝ)`-feasibility of `(1, 1 - 1 / 2 ^ A.binarySumComplexity)`. -/
theorem isSystematicFeasible_joint (A : Finset ℝ) :
    IsSystematicFeasible (A : Set ℝ) 1 (1 - 1 / (2 : ℝ) ^ A.binarySumComplexity) :=
  isSystematicUniversalFeasible_joint.isSystematicFeasible A
/-- `(A : Set ℝ)`-feasibility of `(1, 1 - 1 / 2 ^ A.binarySumComplexity)`. -/
theorem isFeasible_joint (A : Finset ℝ) :
    IsFeasible (A : Set ℝ) 1 (1 - 1 / (2 : ℝ) ^ A.binarySumComplexity) :=
  (isSystematicFeasible_joint A).isFeasible

/-! ### 3. Generalized covering radius remarks and universal covering protocol -/

private def bitToSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1
private noncomputable def signToBit (r : ℝ) : ZMod 2 := if r = 1 then 0 else 1
private lemma zmod2_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
private lemma bitToSign_zero : bitToSign 0 = 1 := by simp [bitToSign]
private lemma bitToSign_one : bitToSign 1 = -1 := by
  simp [bitToSign, (by decide : (1 : ZMod 2) ≠ 0)]
private lemma signToBit_one : signToBit 1 = 0 := by simp [signToBit]
private lemma signToBit_neg_one : signToBit (-1) = 1 := by norm_num [signToBit]
private lemma bitToSign_mem_pmOneSet (b : ZMod 2) : bitToSign b ∈ pmOneSet := by
  by_cases hb : b = 0 <;> simp [bitToSign, hb]
private lemma bitToSign_add_one (b : ZMod 2) : bitToSign (b + 1) = -bitToSign b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> [rw [zero_add, bitToSign_one, bitToSign_zero];
    (rw [(by decide : (1 : ZMod 2) + 1 = 0), bitToSign_zero, bitToSign_one]; norm_num)]
private lemma signToBit_bitToSign (b : ZMod 2) : signToBit (bitToSign b) = b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    [rw [bitToSign_zero, signToBit_one]; rw [bitToSign_one, signToBit_neg_one]]
private lemma bitToSign_signToBit {r : ℝ} (hr : r ∈ pmOneSet) : bitToSign (signToBit r) = r := by
  rcases mem_pmOneSet.mp hr with rfl | rfl <;>
    [rw [signToBit_neg_one, bitToSign_one]; rw [signToBit_one, bitToSign_zero]]
/-- **Repetition-code generalized covering bound**: `R_θ(Rep_p) ≤ p - (p + 2 ^ θ - 1) / 2 ^ θ`. -/
theorem generalizedCoveringRadius_repetitionCode_le (p θ : ℕ) :
    generalizedCoveringRadius (repetitionCode (ZMod 2) (Fin p) : Set (Fin p → ZMod 2)) θ ≤
      p - (p + 2 ^ θ - 1) / 2 ^ θ := by
  rw [generalizedCoveringRadius_le_iff ⟨0, (repetitionCode _ _).zero_mem⟩]; intro y
  obtain ⟨B, s, hs, hcard, hagree⟩ := exists_joint_pmOne_agreement_nat (W := fun i j ↦
    bitToSign (y i j)) (fun i ↦ mem_coeffVectors.mpr fun j ↦ bitToSign_mem_pmOneSet (y i j))
  refine ⟨fun i _ ↦ signToBit (s i),
    fun i ↦ (mem_repetitionCode _ _).mpr ⟨signToBit (s i), rfl⟩, ?_⟩
  have hsub : jointDiscrepancySupport y (fun i _ ↦ signToBit (s i)) ⊆ univ \ B := fun j hj ↦ by
    rw [mem_sdiff]; refine ⟨mem_univ j, fun hjB ↦ ?_⟩
    obtain ⟨i, hne_ij⟩ := mem_jointDiscrepancySupport.mp hj
    exact hne_ij (by rw [← eq_of_pmOne_mul_eq_one ((mem_coeffVectors.mp hs) i) (hagree i j hjB),
      signToBit_bitToSign])
  have hceil := ceil_div_le_of_le_mul (by positivity) hcard
  have hsdiff := card_sdiff_of_subset (subset_univ B); rw [card_univ, Fintype.card_fin] at hsdiff
  exact (card_le_card hsub).trans (by omega)
/-- **Exact generalized covering radius of binary Hamming codes**: `R_θ(ℋ_m) = min θ m`. -/
theorem generalizedCoveringRadius_binaryHammingCode (m θ : ℕ) :
    generalizedCoveringRadius (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)) θ =
      min θ m := by
  have hC : (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)).Nonempty :=
    ⟨0, (binaryHammingCode m).zero_mem⟩
  let stdVec (j : Fin m) : NonzeroBitVec m := ⟨Pi.single j (1 : ZMod 2),
    fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h j)⟩
  have hpc_std (j : Fin m) : hammingParityCheck m (Pi.single (stdVec j) 1) = Pi.single j 1 := by
    rw [hammingParityCheck_apply, Fintype.sum_eq_single (stdVec j)
      (fun v hv ↦ by rw [Pi.single_eq_of_ne hv, zero_smul]), Pi.single_eq_same, one_smul]
  refine le_antisymm (le_min ?_ ?_) ?_
  · rcases m with _ | _ | m'
    · exact (generalizedCoveringRadius_le_card _ _).trans (by simp)
    · rcases θ with _ | _ <;> [simp; exact (generalizedCoveringRadius_le_card _ _).trans (by simp)]
    · simpa [coveringRadius_binaryHammingCode (by omega : 2 ≤ m' + 2)] using
        generalizedCoveringRadius_le_mul_coveringRadius
          (binaryHammingCode (m' + 2) : Set (NonzeroBitVec (m' + 2) → ZMod 2)) θ
  · rw [generalizedCoveringRadius_le_iff_exists_subset hC]; intro y
    refine ⟨univ.image stdVec, card_image_le.trans (by simp), fun k ↦ ?_⟩
    let z := ∑ j : Fin m, (hammingParityCheck m (y k) j) • Pi.single (stdVec j) (1 : ZMod 2)
    have hz : hammingParityCheck m z = hammingParityCheck m (y k) := by
      simp only [z, map_sum, map_smul, hpc_std]; ext i
      rw [Finset.sum_apply, Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne' hj])]
      simp
    refine ⟨y k - z, by
      rw [SetLike.mem_coe, binaryHammingCode_def, LinearMap.mem_ker, map_sub, hz, sub_self],
      fun v hv ↦ ?_⟩
    have hvz : z v = 0 := by
      simp only [z, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      exact sum_eq_zero fun j _ ↦ by simp [show v ≠ stdVec j from fun heq ↦
        hv (mem_image.mpr ⟨j, mem_univ j, heq.symm⟩)]
    simp [hvz]
  · let d := min θ m
    let y (k : Fin θ) : NonzeroBitVec m → ZMod 2 :=
      if hk : k.1 < d then Pi.single (stdVec ⟨k.1, hk.trans_le (Nat.min_le_right θ m)⟩) 1 else 0
    obtain ⟨c, hc, hcard⟩ := (generalizedCoveringRadius_le_iff hC).mp le_rfl y
    let T := jointDiscrepancySupport y c
    let extT : (T → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec m → ZMod 2) :=
      { toFun f v := if hv : v ∈ T then f ⟨v, hv⟩ else 0
        map_add' _ _ := by ext v; by_cases hv : v ∈ T <;> simp [hv]
        map_smul' _ _ := by ext v; by_cases hv : v ∈ T <;> simp [hv] }
    let L (f : T → ZMod 2) (j : Fin d) : ZMod 2 :=
      hammingParityCheck m (extT f) ⟨j.1, j.2.trans_le (Nat.min_le_right θ m)⟩
    have hsurj : Surjective L := fun g ↦ by
      let kOf (j : Fin d) : Fin θ := ⟨j.1, j.2.trans_le (Nat.min_le_left θ m)⟩
      have hsyn (j : Fin d) : hammingParityCheck m (extT fun v ↦ y (kOf j) v.1 - c (kOf j) v.1) =
          Pi.single ⟨j.1, j.2.trans_le (Nat.min_le_right θ m)⟩ 1 := by
        have hext : extT (fun v ↦ y (kOf j) v.1 - c (kOf j) v.1) = y (kOf j) - c (kOf j) := by
          ext v; by_cases hv : v ∈ T <;> [simp [extT, hv]; simp [extT, hv, show
            y (kOf j) v = c (kOf j) v by by_contra hne; exact hv (mem_jointDiscrepancySupport.mpr
              ⟨kOf j, hne⟩)]]
        have hc0 : hammingParityCheck m (c (kOf j)) = 0 := by
          have hmem := hc (kOf j); rwa [SetLike.mem_coe, binaryHammingCode_def, LinearMap.mem_ker]
            at hmem
        rw [hext, map_sub, hc0, sub_zero]; simp only [y, kOf, j.2, ↓reduceDIte, hpc_std]
      refine ⟨∑ r : Fin d, g r • fun v : T ↦ y (kOf r) v.1 - c (kOf r) v.1, ?_⟩
      ext j; simp only [L, map_sum, map_smul, hsyn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single j]; · simp
      · intro r hr; simp [show (⟨j.1, j.2.trans_le (Nat.min_le_right θ m)⟩ : Fin m) ≠
          ⟨r.1, r.2.trans_le (Nat.min_le_right θ m)⟩ from fun h ↦
            hr (Fin.ext (Fin.mk.inj h)).symm]
    have hpow : 2 ^ d ≤ 2 ^ T.card := by simpa using Fintype.card_le_of_surjective L hsurj
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow).trans hcard
/-- For `θ ≤ m`, the binary Hamming code `ℋ_m` satisfies `R_θ(ℋ_m) = θ`. -/
theorem generalizedCoveringRadius_binaryHammingCode_eq_of_le {m θ : ℕ} (hθ : θ ≤ m) :
    generalizedCoveringRadius (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)) θ = θ := by
  rw [generalizedCoveringRadius_binaryHammingCode, Nat.min_eq_left hθ]
/-- On the `[7, 4]_2` binary Hamming code `ℋ_3`, `R_4(ℋ_3) = 3 < 4`. -/
theorem generalizedCoveringRadius_binaryHammingCode_three_four :
    generalizedCoveringRadius (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)) 4 = 3 := by
  rw [generalizedCoveringRadius_binaryHammingCode]; decide
/-- When `R_{C(A)}(C) = C(A) * R_1(C)`, the Theorem 5 query ratio `(R_{C(A)}(C) + C(A)) / p`
equals the Theorem 2 + Theorem 4 query ratio `C(A) * (R_1(C) + 1) / p`. Note that `Set.univ`
satisfies this hypothesis for all `A`, and `binaryHammingCode m` satisfies it iff
`A.binarySumComplexity ≤ m` (for `m ≥ 1`). -/
theorem theorem5_eq_theorem2_mul_theorem4_of_generalizedCoveringRadius_eq {p : ℕ}
    {C : Set (Fin p → ZMod 2)} (A : Finset ℝ)
    (hR : generalizedCoveringRadius C A.binarySumComplexity =
      A.binarySumComplexity * coveringRadius C) :
    ((generalizedCoveringRadius C A.binarySumComplexity + A.binarySumComplexity : ℕ) : ℝ) / p =
      (A.binarySumComplexity : ℝ) * (((coveringRadius C + 1 : ℕ) : ℝ) / p) := by
  rw [hR]; push_cast; ring
/-- For `2 ≤ m < θ`, the binary Hamming code `ℋ_m` satisfies `R_θ(ℋ_m) = m < θ`, so the
Theorem 5 query ratio `(R_θ(ℋ_m) + θ) / (2 ^ m - 1)` strictly improves on the Theorem 2 +
Theorem 4 ratio `θ * (R_1(ℋ_m) + 1) / (2 ^ m - 1)`. -/
theorem theorem5_strict_improvement_binaryHammingCode {m θ : ℕ} (hm : 2 ≤ m) (hθ : m < θ) :
    ((generalizedCoveringRadius (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)) θ + θ :
        ℕ) : ℝ) / (2 ^ m - 1 : ℕ) <
      (θ : ℝ) *
        (((coveringRadius (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)) + 1 : ℕ) : ℝ) /
          (2 ^ m - 1 : ℕ)) := by
  rw [generalizedCoveringRadius_binaryHammingCode, coveringRadius_binaryHammingCode hm,
    Nat.min_eq_right hθ.le]
  have hm_lt : (m : ℝ) < (θ : ℝ) := Nat.cast_lt.mpr hθ
  have hpow : 4 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  have hd : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mul_div_assoc', div_lt_div_iff_of_pos_right hd]
  push_cast
  linarith
/-- Explicit Case-1 comparison for `[7, 4]_2` (`m = 3, θ = 4`): `(3 + 4 : ℝ) / 7 = 1 < 8 / 7`. -/
theorem theorem5_strict_improvement_hamming74_four :
    ((generalizedCoveringRadius (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)) 4 + 4 :
        ℕ) : ℝ) / (2 ^ 3 - 1 : ℕ) = 1 ∧
      (4 : ℝ) *
        (((coveringRadius (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)) + 1 : ℕ) : ℝ) /
          (2 ^ 3 - 1 : ℕ)) = 8 / 7 ∧
      ((generalizedCoveringRadius (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)) 4 + 4 :
          ℕ) : ℝ) / (2 ^ 3 - 1 : ℕ) <
        (4 : ℝ) *
          (((coveringRadius (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)) + 1 : ℕ) : ℝ) /
            (2 ^ 3 - 1 : ℕ)) := by
  refine ⟨?_, ?_, theorem5_strict_improvement_binaryHammingCode (by decide) (by decide)⟩
  · rw [generalizedCoveringRadius_binaryHammingCode_three_four]; norm_num
  · rw [coveringRadius_binaryHammingCode (by decide)]; norm_num

private noncomputable def halfCodeEquiv {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2)) :
    Fin (complementFreeCard C) ≃ complementFreeRep C ⟨0, NeZero.pos p⟩ :=
  (Finite.equivFinOfCardEq (natCard_eq_complementFreeCard_of_isComplementFreeRep
    (isComplementFreeRep_complementFreeRep C ⟨0, NeZero.pos p⟩))).symm
private abbrev genCovInl {p c t : ℕ} (b : Fin t) (u : Fin p) : Fin (t * (p + c) + 1) :=
  Fin.castSucc (finProdFinEquiv (b, finSumFinEquiv (Sum.inl u)))
private abbrev genCovInr {p c t : ℕ} (b : Fin t) (r : Fin c) : Fin (t * (p + c) + 1) :=
  Fin.castSucc (finProdFinEquiv (b, finSumFinEquiv (Sum.inr r)))

/-- Universal `t`-block systematic encoder associated to `C : Set (Fin p → ZMod 2)`. -/
noncomputable def genCoveringEncoder {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2)) (t : ℕ) :
    (Fin (t * p) → ℝ) →ₗ[ℝ] (Fin (t * (p + complementFreeCard C) + 1) → ℝ) :=
  appendAllOnes
    { toFun x idx :=
        let bi := finProdFinEquiv.symm idx
        match finSumFinEquiv.symm bi.2 with
        | Sum.inl u => x (finProdFinEquiv (bi.1, u))
        | Sum.inr r =>
            ∑ u : Fin p, bitToSign ((halfCodeEquiv C r).1 u) * x (finProdFinEquiv (bi.1, u))
      map_add' _ _ := by
        ext idx; dsimp
        cases finSumFinEquiv.symm (finProdFinEquiv.symm idx).2 <;> simp [mul_add, sum_add_distrib]
      map_smul' _ _ := by
        ext idx; dsimp
        cases finSumFinEquiv.symm (finProdFinEquiv.symm idx).2 <;> simp [mul_sum, mul_left_comm] }
private lemma genCoveringEncoder_inl {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2)) (t : ℕ)
    (x : Fin (t * p) → ℝ) (b : Fin t) (u : Fin p) :
    genCoveringEncoder C t x (genCovInl b u) = x (finProdFinEquiv (b, u)) := by
  rw [genCoveringEncoder, genCovInl, appendAllOnes_castSucc]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
private lemma genCoveringEncoder_inr {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2)) (t : ℕ)
    (x : Fin (t * p) → ℝ) (b : Fin t) (r : Fin (complementFreeCard C)) :
    genCoveringEncoder C t x (genCovInr b r) =
      ∑ u : Fin p, bitToSign ((halfCodeEquiv C r).1 u) * x (finProdFinEquiv (b, u)) := by
  rw [genCoveringEncoder, genCovInr, appendAllOnes_castSucc]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
private lemma exists_halfCode_index_sign {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    {c : Fin p → ZMod 2} (hc : c ∈ C) : ∃ (r : Fin (complementFreeCard C)) (sgn : ℝ),
      ∀ u : Fin p, sgn * bitToSign ((halfCodeEquiv C r).1 u) = bitToSign (c u) := by
  classical
  have hrep := isComplementFreeRep_iff.mp
    (isComplementFreeRep_complementFreeRep C ⟨0, NeZero.pos p⟩)
  by_cases hcH : c ∈ complementFreeRep C ⟨0, NeZero.pos p⟩
  · exact ⟨(halfCodeEquiv C).symm ⟨c, hcH⟩, 1, fun u ↦ by rw [Equiv.apply_symm_apply, one_mul]⟩
  · refine ⟨(halfCodeEquiv C).symm ⟨c + 1, (hrep.2.1 c hc).resolve_left hcH⟩, -1, fun u ↦ ?_⟩
    rw [Equiv.apply_symm_apply]; change (-1) * bitToSign (c u + 1) = bitToSign (c u)
    rw [bitToSign_add_one]; ring
private noncomputable def mkGenCoverTuple {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) {t : ℕ} (w : CoeffSub A (t * p)) :=
  let dec := exists_pmOne_decomp A w.2
  let cov := fun b : Fin t ↦ (generalizedCoveringRadius_le_iff hC).mp le_rfl
    (fun i u ↦ signToBit (dec.choose i (finProdFinEquiv (b, u))))
  let hhalf := fun b i ↦ exists_halfCode_index_sign ((cov b).choose_spec.1 i)
  (dec.choose, dec.choose_spec.choose, dec.choose_spec.choose_spec.choose, fun b ↦ (cov b).choose,
    fun b i ↦ (hhalf b i).choose, fun b i ↦ (hhalf b i).choose_spec.choose)
private noncomputable def genCoverBlockT {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) {t : ℕ} (w : CoeffSub A (t * p)) (b : Fin t) :
    Finset (Fin p) :=
  let c := mkGenCoverTuple hC A w
  jointDiscrepancySupport (fun i u ↦ signToBit (c.1 i (finProdFinEquiv (b, u)))) (c.2.2.2.1 b)
private lemma mkGenCoverTuple_spec {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) {t : ℕ} (w : CoeffSub A (t * p)) :
    let c := mkGenCoverTuple hC A w
    (∀ i, c.1 i ∈ coeffVectors pmOneSet (t * p)) ∧
      (∀ idx, w.1 idx = (∑ i, c.2.1 i * c.1 i idx) + c.2.2.1) ∧
      (∀ b, (genCoverBlockT hC A w b).card ≤ generalizedCoveringRadius C A.binarySumComplexity) ∧
      ∀ b i u, c.2.2.2.2.2 b i * bitToSign ((halfCodeEquiv C (c.2.2.2.2.1 b i)).1 u) =
        bitToSign (c.2.2.2.1 b i u) := by
  dsimp only [mkGenCoverTuple, genCoverBlockT]; let dec := exists_pmOne_decomp A w.2
  let cov := fun b : Fin t ↦ (generalizedCoveringRadius_le_iff hC).mp le_rfl
    (fun i u ↦ signToBit (dec.choose i (finProdFinEquiv (b, u))))
  let hhalf := fun b i ↦ exists_halfCode_index_sign ((cov b).choose_spec.1 i)
  exact ⟨dec.choose_spec.choose_spec.choose_spec.1, dec.choose_spec.choose_spec.choose_spec.2,
    fun b ↦ (cov b).choose_spec.2, fun b i ↦ (hhalf b i).choose_spec.choose_spec⟩
private noncomputable def genCoverQuerySet {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) {t : ℕ} (w : CoeffSub A (t * p)) :
    Finset (Fin (t * (p + complementFreeCard C) + 1)) :=
  let c := mkGenCoverTuple hC A w
  (univ.biUnion fun b : Fin t ↦ ((genCoverBlockT hC A w b).image (genCovInl b)) ∪
    (univ.image fun i : Fin A.binarySumComplexity ↦ genCovInr b (c.2.2.2.2.1 b i))) ∪
    {Fin.last (t * (p + complementFreeCard C))}
private noncomputable def genCoverDecodeLin {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) {t : ℕ} (w : CoeffSub A (t * p)) :
    (genCoverQuerySet hC A w → ℝ) →ₗ[ℝ] ℝ :=
  let c := mkGenCoverTuple hC A w
  let pLast := LinearMap.proj
    ⟨Fin.last (t * (p + complementFreeCard C)), mem_union_right _ (mem_singleton_self _)⟩
  (∑ i : Fin A.binarySumComplexity, c.2.1 i • ∑ b : Fin t,
    (c.2.2.2.2.2 b i • LinearMap.proj ⟨genCovInr b (c.2.2.2.2.1 b i),
        mem_union_left _ (mem_biUnion.mpr ⟨b, mem_univ b, mem_union_right _
          (mem_image.mpr ⟨i, mem_univ i, rfl⟩)⟩)⟩ +
      ∑ u ∈ (genCoverBlockT hC A w b).attach,
        (c.1 i (finProdFinEquiv (b, u.1)) - bitToSign (c.2.2.2.1 b i u.1)) • LinearMap.proj
          ⟨genCovInl b u.1, mem_union_left _ (mem_biUnion.mpr ⟨b, mem_univ b,
            mem_union_left _ (mem_image.mpr ⟨u.1, u.2, rfl⟩)⟩)⟩)) + c.2.2.1 • pLast

/-- Finite `t`-block generalized-covering protocol for `A : Finset ℝ` over `C`. -/
noncomputable def genCoveringProtocol {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) (t : ℕ) :
    AccessProtocol (A : Set ℝ) (t * p) (t * (p + complementFreeCard C) + 1)
      (t * (generalizedCoveringRadius C A.binarySumComplexity + A.binarySumComplexity) + 1) where
  encode := genCoveringEncoder C t
  query w := genCoverQuerySet hC A w
  card_query_le w := by
    have hT := (mkGenCoverTuple_spec hC A w).2.2.1
    refine (card_union_le _ _).trans ?_; rw [card_singleton]
    refine Nat.add_le_add_right (card_biUnion_le.trans ?_) 1
    calc _ ≤ ∑ _b : Fin t,
          (generalizedCoveringRadius C A.binarySumComplexity + A.binarySumComplexity) :=
        sum_le_sum fun b _ ↦ (card_union_le _ _).trans
          (Nat.add_le_add (card_image_le.trans (hT b)) (card_image_le.trans (by simp)))
      _ = _ := by simp
  decode w := genCoverDecodeLin hC A w
  correct w x := by
    let c := mkGenCoverTuple hC A w; obtain ⟨hW, hw, _, hsgn⟩ := mkGenCoverTuple_spec hC A w
    change genCoverDecodeLin hC A w (fun q ↦ genCoveringEncoder C t x q.1) = ∑ idx, w.1 idx * x idx
    simp only [genCoverDecodeLin, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    have hlast : genCoveringEncoder C t x (Fin.last (t * (p + complementFreeCard C))) =
        ∑ idx : Fin (t * p), x idx := by simp [genCoveringEncoder]
    let bTerm (i : Fin A.binarySumComplexity) (b : Fin t) : ℝ :=
      c.2.2.2.2.2 b i * genCoveringEncoder C t x (genCovInr b (c.2.2.2.2.1 b i)) +
        ∑ u ∈ (genCoverBlockT hC A w b).attach, (c.1 i (finProdFinEquiv (b, u.1)) -
          bitToSign (c.2.2.2.1 b i u.1)) * genCoveringEncoder C t x (genCovInl b u.1)
    have hblock (i : Fin A.binarySumComplexity) (b : Fin t) : bTerm i b =
        ∑ u : Fin p, c.1 i (finProdFinEquiv (b, u)) * x (finProdFinEquiv (b, u)) := by
      dsimp only [bTerm]; rw [genCoveringEncoder_inr, mul_sum]
      have h1 : ∑ u : Fin p, c.2.2.2.2.2 b i *
            (bitToSign ((halfCodeEquiv C (c.2.2.2.2.1 b i)).1 u) * x (finProdFinEquiv (b, u))) =
          ∑ u : Fin p, bitToSign (c.2.2.2.1 b i u) * x (finProdFinEquiv (b, u)) :=
        sum_congr rfl fun u _ ↦ by rw [← mul_assoc, hsgn b i u]
      let f (u : Fin p) := (c.1 i (finProdFinEquiv (b, u)) - bitToSign (c.2.2.2.1 b i u)) *
        x (finProdFinEquiv (b, u))
      have h2 : ∑ u ∈ (genCoverBlockT hC A w b).attach, (c.1 i (finProdFinEquiv (b, u.1)) -
            bitToSign (c.2.2.2.1 b i u.1)) * genCoveringEncoder C t x (genCovInl b u.1) =
          ∑ u : Fin p, f u :=
        (sum_congr rfl fun _ _ ↦ by dsimp [f]; rw [genCoveringEncoder_inl]).trans <|
          (sum_attach _ f).trans <| sum_subset (subset_univ _) fun u _ hu ↦ by
            have hbit : signToBit (c.1 i (finProdFinEquiv (b, u))) = c.2.2.2.1 b i u := by
              by_contra hne; exact hu (mem_jointDiscrepancySupport.mpr ⟨i, hne⟩)
            simp [f, show c.1 i (finProdFinEquiv (b, u)) = bitToSign (c.2.2.2.1 b i u) by
              rw [← hbit]; exact (bitToSign_signToBit ((mem_coeffVectors.mp (hW i)) _)).symm]
      rw [h1, h2, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp [f]; ring
    have hsum_i (i : Fin A.binarySumComplexity) :
        (∑ b : Fin t, bTerm i b) = ∑ idx, c.1 i idx * x idx :=
      (sum_congr rfl fun b _ ↦ hblock i b).trans <| (Fintype.sum_prod_type
        (fun bu : Fin t × Fin p ↦ c.1 i (finProdFinEquiv bu) * x (finProdFinEquiv bu))).symm.trans
        (Equiv.sum_comp finProdFinEquiv (fun idx ↦ c.1 i idx * x idx))
    rw [hlast, sum_congr rfl fun i _ ↦ by
      change c.2.1 i * (∑ b, bTerm i b) = c.2.1 i * ∑ idx, c.1 i idx * x idx; rw [hsum_i i]]
    exact sum_weighted_pmOne_decomp hw
@[simp] theorem genCoveringProtocol_encode {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) (t : ℕ) :
    (genCoveringProtocol hC A t).encode = genCoveringEncoder C t := by rfl
private noncomputable def genCoveringSysEmb {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2))
    (t : ℕ) : Fin (t * p) ↪ Fin (t * (p + complementFreeCard C) + 1) where
  toFun idx := genCovInl (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  inj' a b hab := by
    have h1 := finProdFinEquiv.injective (Fin.castSucc_injective _ hab)
    exact finProdFinEquiv.symm.injective (Prod.ext (Prod.ext_iff.mp h1).1
      (Sum.inl.inj (finSumFinEquiv.injective (Prod.ext_iff.mp h1).2)))
private lemma genCoveringEncoder_sysEmb {p : ℕ} [NeZero p] (C : Set (Fin p → ZMod 2)) (t : ℕ)
    (x : Fin (t * p) → ℝ) (idx : Fin (t * p)) :
    genCoveringEncoder C t x (genCoveringSysEmb C t idx) = x idx := by
  change genCoveringEncoder C t x
    (genCovInl (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) = x idx
  rw [genCoveringEncoder_inl, finProdFinEquiv.apply_symm_apply]
/-- `genCoveringProtocol hC A t` is systematic for all `A` and `t`. -/
theorem genCoveringProtocol_isSystematic {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) (t : ℕ) : (genCoveringProtocol hC A t).IsSystematic :=
  LinearCompProtocol.isSystematic_iff.mpr ⟨genCoveringSysEmb C t, genCoveringEncoder_sysEmb C t⟩
/-- `genCoveringProtocol hC A t` satisfies `HasLinearDecoding` for all `A` and `t`. -/
theorem genCoveringProtocol_hasLinearDecoding {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) (t : ℕ) : (genCoveringProtocol hC A t).HasLinearDecoding :=
  hasLinearDecoding_of_linearMap (genCoveringProtocol hC A t) (genCoverDecodeLin hC A)
    (fun _ _ ↦ rfl)

/-- **Universal systematic generalized-covering theorem**: for nonempty `C : Set (Fin p → ZMod 2)`,
one shared systematic encoder achieves `((p + complementFreeCard C) / p, (R_{C(A)}(C) + C(A)) / p)`.
-/
theorem isSystematicUniversalFeasible_of_generalizedCovering {p : ℕ} [NeZero p]
    {C : Set (Fin p → ZMod 2)} (hC : C.Nonempty) :
    IsSystematicUniversalFeasible (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (fun A ↦ ((generalizedCoveringRadius C A.binarySumComplexity +
        A.binarySumComplexity : ℕ) : ℝ) / p) := by
  rw [isSystematicUniversalFeasible_iff]; have hp : 0 < p := NeZero.pos p
  exact ⟨fun i ↦ (i + 1) * p, fun i ↦ (i + 1) * (p + complementFreeCard C) + 1,
    fun i ↦ genCoveringEncoder C (i + 1),
    fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hp,
    fun i ↦ ⟨genCoveringSysEmb C (i + 1), genCoveringEncoder_sysEmb C (i + 1)⟩,
    tendsto_block_plus_one_div hp, fun A ↦
      ⟨fun i ↦ (i + 1) * (generalizedCoveringRadius C A.binarySumComplexity +
          A.binarySumComplexity) + 1,
        fun i ↦ ⟨genCoveringProtocol hC A (i + 1), rfl⟩, tendsto_block_plus_one_div hp⟩⟩
/-- Universal feasibility from a nonempty binary code `C : Set (Fin p → ZMod 2)`. -/
theorem isUniversalFeasible_of_generalizedCovering {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) : IsUniversalFeasible (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (fun A ↦ ((generalizedCoveringRadius C A.binarySumComplexity +
        A.binarySumComplexity : ℕ) : ℝ) / p) :=
  (isSystematicUniversalFeasible_of_generalizedCovering hC).isUniversalFeasible
/-- Systematic `(A : Set ℝ)`-feasibility from a nonempty `C : Set (Fin p → ZMod 2)`. -/
theorem isSystematicFeasible_of_generalizedCovering {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) : IsSystematicFeasible (A : Set ℝ)
      (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (((generalizedCoveringRadius C A.binarySumComplexity +
        A.binarySumComplexity : ℕ) : ℝ) / p) :=
  (isSystematicUniversalFeasible_of_generalizedCovering hC).isSystematicFeasible A
/-- `(A : Set ℝ)`-feasibility from a nonempty binary code `C : Set (Fin p → ZMod 2)`. -/
theorem isFeasible_of_generalizedCovering {p : ℕ} [NeZero p] {C : Set (Fin p → ZMod 2)}
    (hC : C.Nonempty) (A : Finset ℝ) : IsFeasible (A : Set ℝ)
      (((p + complementFreeCard C : ℕ) : ℝ) / (p : ℝ))
      (((generalizedCoveringRadius C A.binarySumComplexity +
        A.binarySumComplexity : ℕ) : ℝ) / p) :=
  (isSystematicFeasible_of_generalizedCovering hC A).isFeasible

/-! ### 4. Explicit `[9, 4]_2` linear code with `R_2 = 3` and complexity-`2` dominance -/

/-- Generator matrix of the `[9, 4]_2` linear code `code9`. -/
def code9Gen : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1; 0, 0, 1, 0, 0, 1, 1, 0, 1;
     0, 0, 0, 1, 0, 1, 0, 1, 1; 0, 0, 0, 0, 1, 0, 1, 1, 1]
/-- The `[9, 4]_2` binary linear code generated by the rows of `code9Gen`. -/
def code9 : LinearCode (ZMod 2) (Fin 9) := code9Gen.generatedBy
/-- Definitional expansion of `code9`. -/
theorem code9_def : code9 = code9Gen.generatedBy := by rfl
/-- The four rows of `code9Gen` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_code9Gen_row : LinearIndependent (ZMod 2) code9Gen.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hcol (j : Fin 9) : ∑ r : Fin 4, g r * code9Gen r j = 0 := by
    simpa [Finset.sum_apply, row] using congrFun hg j
  have h0 := hcol 0; have h2 := hcol 2; have h3 := hcol 3; have h4 := hcol 4
  simp only [Fin.sum_univ_four, code9Gen, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at h0 h2 h3 h4
  have hg0 : g 0 = 0 := by simpa using h0
  intro r; fin_cases r <;> [exact hg0; (rw [hg0] at h2; simpa using h2);
    (rw [hg0] at h3; simpa using h3); (rw [hg0] at h4; simpa using h4)]
private noncomputable def code9Equiv : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] code9 :=
  (LinearEquiv.ofInjective code9Gen.vecMulLinear fun u v huv ↦ by
    have hsub : ∑ r : Fin 4, (u r - v r) • code9Gen.row r = 0 := by
      ext j; simpa [vecMulLinear_apply, vecMul, dotProduct, Finset.sum_apply, row, sub_mul,
        sum_sub_distrib] using congrFun (sub_eq_zero.mpr huv) j
    ext r; exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp linearIndependent_code9Gen_row)
      _ hsub r)).trans (LinearEquiv.ofEq _ _ (by rw [code9_def, generatedBy_def]))
/-- `code9` has dimension `4` over `ZMod 2`. -/
theorem finrank_code9 : Module.finrank (ZMod 2) code9 = 4 := by
  simpa using code9Equiv.symm.finrank_eq
/-- `code9` contains `16` codewords. -/
theorem natCard_code9 : Nat.card code9 = 16 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_code9, Nat.card_zmod]; norm_num
/-- The all-ones vector `1` belongs to `code9`. -/
theorem one_mem_code9 : (1 : Fin 9 → ZMod 2) ∈ code9 := by
  have hrow : code9Gen.row 0 ∈ code9 := generatedBy_le_iff.mp le_rfl 0
  rwa [show code9Gen.row 0 = (1 : Fin 9 → ZMod 2) by ext j; fin_cases j <;> decide] at hrow
/-- `code9` is closed under bitwise complement (`+ 1`). -/
theorem isComplementClosed_code9 : IsComplementClosed (code9 : Set (Fin 9 → ZMod 2)) :=
  (isComplementClosed_iff_const_one_mem code9).mpr one_mem_code9
/-- `code9` has half-code size `complementFreeCard = 8`. -/
theorem complementFreeCard_code9 : complementFreeCard (code9 : Set (Fin 9 → ZMod 2)) = 8 := by
  have h2 := card_eq_two_mul_complementFreeCard isComplementClosed_code9
  rw [SetLike.coe_sort_coe, natCard_code9] at h2; omega

private abbrev Code9Syn := ZMod 2 × ZMod 2 × (Fin 3 → ZMod 2)
private def code9SynCol : Fin 9 → Code9Syn :=
  ![(1, 0, 0), (1, 1, 0), (0, 1, ![1, 0, 0]), (0, 1, ![0, 1, 0]), (0, 1, ![0, 0, 1]),
    (0, 1, ![1, 1, 0]), (0, 1, ![1, 0, 1]), (0, 1, ![0, 1, 1]), (0, 1, ![1, 1, 1])]
private def code9Syn : (Fin 9 → ZMod 2) →ₗ[ZMod 2] Code9Syn where
  toFun x := ∑ j : Fin 9, x j • code9SynCol j
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, mul_smul]
private lemma code9Syn_single (j : Fin 9) (a : ZMod 2) :
    code9Syn (Pi.single j a) = a • code9SynCol j := by simp [code9Syn, Pi.single_apply]
private lemma code9Syn_surjective : Surjective code9Syn := by
  have hcheck : ∀ s : Code9Syn, ∃ a₀ a₁ a₂ a₃ a₄ : ZMod 2,
      a₀ • code9SynCol 0 + a₁ • code9SynCol 1 + a₂ • code9SynCol 2 +
        a₃ • code9SynCol 3 + a₄ • code9SynCol 4 = s := by decide
  intro s; obtain ⟨a₀, a₁, a₂, a₃, a₄, hs⟩ := hcheck s
  exact ⟨a₀ • Pi.single 0 1 + a₁ • Pi.single 1 1 + a₂ • Pi.single 2 1 + a₃ • Pi.single 3 1 +
    a₄ • Pi.single 4 1, by simpa [map_add, map_smul, code9Syn_single] using hs⟩
private lemma ker_code9Syn : LinearMap.ker code9Syn = code9 := by
  have hle : code9 ≤ LinearMap.ker code9Syn := by
    rw [code9_def, generatedBy_le_iff]; intro r; rw [LinearMap.mem_ker]; fin_cases r <;> decide
  have hrr := LinearMap.finrank_range_add_finrank_ker code9Syn
  rw [LinearMap.range_eq_top.mpr code9Syn_surjective, finrank_top] at hrr
  have hd : Module.finrank (ZMod 2) (Fin 9 → ZMod 2) = 9 ∧
    Module.finrank (ZMod 2) Code9Syn = 5 := ⟨by simp, by simp [Code9Syn]⟩
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_code9]; omega)).symm
private def code9ColIdx (u : Fin 3 → ZMod 2) : Fin 9 :=
  if u 0 = 1 then if u 1 = 1 then (if u 2 = 1 then 8 else 5) else (if u 2 = 1 then 6 else 2)
  else if u 1 = 1 then (if u 2 = 1 then 7 else 3) else 4
private lemma code9SynCol_idx :
    ∀ u : Fin 3 → ZMod 2, u ≠ 0 → code9SynCol (code9ColIdx u) = (0, 1, u) := by decide
private abbrev D4 := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
private def base4 : Fin 5 → D4 :=
  ![(1, 0, 0, 0), (1, 1, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)]
private def indepTable :
    Fin 16 → Fin 5 × Fin 5 × Fin 5 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  ![(2, 3, 4, 0, 1, 1, 1, 0, 1), (2, 3, 4, 0, 1, 1, 0, 1, 0), (1, 3, 4, 0, 1, 1, 1, 1, 0),
    (0, 3, 4, 0, 1, 1, 1, 1, 0), (2, 3, 4, 1, 0, 0, 1, 0, 1), (2, 3, 0, 1, 0, 0, 0, 1, 0),
    (2, 3, 1, 1, 0, 0, 0, 1, 1), (2, 3, 0, 1, 0, 0, 0, 1, 1), (1, 2, 4, 1, 1, 0, 0, 1, 1),
    (1, 2, 3, 1, 1, 0, 0, 0, 1), (1, 2, 3, 1, 1, 0, 1, 0, 1), (0, 3, 4, 1, 1, 1, 1, 1, 0),
    (0, 2, 4, 1, 1, 0, 0, 1, 1), (0, 2, 3, 1, 1, 0, 0, 0, 1), (0, 2, 4, 1, 1, 0, 1, 1, 1),
    (0, 2, 3, 1, 1, 0, 1, 0, 1)]
private def indepWitness (p₁ q₁ p₂ q₂ : ZMod 2) :=
  indepTable ⟨(if p₁ = 1 then 8 else 0) + (if q₁ = 1 then 4 else 0) +
    (if p₂ = 1 then 2 else 0) + (if q₂ = 1 then 1 else 0), by split_ifs <;> omega⟩
private lemma indepWitness_spec : ∀ p₁ q₁ p₂ q₂ : ZMod 2,
    let w := indepWitness p₁ q₁ p₂ q₂
    w.2.2.2.1 • base4 w.1 + w.2.2.2.2.1 • base4 w.2.1 + w.2.2.2.2.2.1 • base4 w.2.2.1 =
      (p₁, q₁, 1, 0) ∧
    w.2.2.2.2.2.2.1 • base4 w.1 + w.2.2.2.2.2.2.2.1 • base4 w.2.1 +
      w.2.2.2.2.2.2.2.2 • base4 w.2.2.1 = (p₂, q₂, 0, 1) := by decide
private lemma exists_three_cols_span_pair (s₁ s₂ : Code9Syn) :
    ∃ (j₁ j₂ j₃ : Fin 9) (a₁ a₂ a₃ b₁ b₂ b₃ : ZMod 2),
      a₁ • code9SynCol j₁ + a₂ • code9SynCol j₂ + a₃ • code9SynCol j₃ = s₁ ∧
      b₁ • code9SynCol j₁ + b₂ • code9SynCol j₂ + b₃ • code9SynCol j₃ = s₂ := by
  classical
  rcases s₁ with ⟨p₁, q₁, u₁⟩; rcases s₂ with ⟨p₂, q₂, u₂⟩
  by_cases hdep : u₁ = 0 ∨ u₂ = 0 ∨ u₁ = u₂
  · have hlin : ∃ (u : Fin 3 → ZMod 2) (x₁ x₂ : ZMod 2), u ≠ 0 ∧ x₁ • u = u₁ ∧ x₂ • u = u₂ := by
      by_cases hu1 : u₁ = 0
      · by_cases hu2 : u₂ = 0 <;> [exact ⟨![1, 0, 0], 0, 0, fun h ↦ (by decide : (1 : ZMod 2) ≠ 0)
          (congrFun h 0), by simp [hu1], by simp [hu2]⟩; exact ⟨u₂, 0, 1, hu2, by simp [hu1],
          one_smul _ _⟩]
      · rcases hdep with rfl | rfl | rfl <;> [exact (hu1 rfl).elim; exact ⟨u₁, 1, 0, hu1,
          one_smul _ _, zero_smul _ _⟩; exact ⟨u₁, 1, 1, hu1, one_smul _ _, one_smul _ _⟩]
    obtain ⟨u, x₁, x₂, hu, hx₁, hx₂⟩ := hlin
    have hpush (p q x : ZMod 2) : (p + q + x) • code9SynCol 0 + (q + x) • code9SynCol 1 +
        x • code9SynCol (code9ColIdx u) = (p, q, x • u) := by
      rw [code9SynCol_idx u hu]; refine Prod.ext ?_ (Prod.ext ?_ (by simp [code9SynCol])) <;>
        (dsimp [code9SynCol]; revert p q x; decide)
    exact ⟨0, 1, code9ColIdx u, p₁ + q₁ + x₁, q₁ + x₁, x₁, p₂ + q₂ + x₂, q₂ + x₂, x₂,
      by rw [hpush, hx₁], by rw [hpush, hx₂]⟩
  · push Not at hdep; obtain ⟨hu1, hu2, hne12⟩ := hdep
    have hu3 : u₁ + u₂ ≠ 0 := fun h0 ↦ hne12 <| funext fun i ↦
      (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (congrFun h0 i)
    let ψ : D4 →ₗ[ZMod 2] Code9Syn :=
      { toFun := fun ⟨a, b, x, y⟩ ↦ (a, b, x • u₁ + y • u₂)
        map_add' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by simp [add_smul, add_add_add_comm]
        map_smul' := fun _ ⟨_, _, _, _⟩ ↦ by simp [smul_add, mul_smul] }
    let colOf : Fin 5 → Fin 9 := ![0, 1, code9ColIdx u₁, code9ColIdx u₂, code9ColIdx (u₁ + u₂)]
    have hψ (k : Fin 5) : ψ (base4 k) = code9SynCol (colOf k) := by
      fin_cases k <;> [simp [ψ, base4, colOf, code9SynCol]; simp [ψ, base4, colOf, code9SynCol];
        simp [ψ, base4, colOf, code9SynCol_idx u₁ hu1]; simp [ψ, base4, colOf, code9SynCol_idx u₂
          hu2]; simp [ψ, base4, colOf, code9SynCol_idx (u₁ + u₂) hu3]]
    let w := indepWitness p₁ q₁ p₂ q₂; obtain ⟨hw1, hw2⟩ := indepWitness_spec p₁ q₁ p₂ q₂
    have h1 := congrArg ψ hw1; rw [map_add, map_add, map_smul, map_smul, map_smul, hψ, hψ, hψ] at h1
    change _ = (p₁, q₁, (1 : ZMod 2) • u₁ + (0 : ZMod 2) • u₂) at h1
    have h2 := congrArg ψ hw2; rw [map_add, map_add, map_smul, map_smul, map_smul, hψ, hψ, hψ] at h2
    change _ = (p₂, q₂, (0 : ZMod 2) • u₁ + (1 : ZMod 2) • u₂) at h2
    rw [one_smul, zero_smul, add_zero] at h1; rw [zero_smul, one_smul, zero_add] at h2
    exact ⟨colOf w.1, colOf w.2.1, colOf w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
      w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2, h1, h2⟩
/-- **Exact second generalized covering radius of `code9`**: `R_2(code9) = 3`. -/
theorem generalizedCoveringRadius_code9_two :
    generalizedCoveringRadius (code9 : Set (Fin 9 → ZMod 2)) 2 = 3 := by
  classical
  have hC : (code9 : Set (Fin 9 → ZMod 2)).Nonempty := ⟨0, code9.zero_mem⟩
  refine le_antisymm ?_ ?_
  · rw [generalizedCoveringRadius_le_iff_exists_subset hC]; intro y
    obtain ⟨j₁, j₂, j₃, a₁, a₂, a₃, b₁, b₂, b₃, hs₁, hs₂⟩ :=
      exists_three_cols_span_pair (code9Syn (y 0)) (code9Syn (y 1))
    refine ⟨{j₁, j₂, j₃}, (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1), fun k ↦ ?_⟩
    let ek : Fin 9 → ZMod 2 := (![a₁, b₁] k) • Pi.single j₁ 1 + (![a₂, b₂] k) • Pi.single j₂ 1 +
      (![a₃, b₃] k) • Pi.single j₃ 1
    have hek : code9Syn ek = code9Syn (y k) := by
      fin_cases k <;> [simpa [ek, map_add, map_smul, code9Syn_single] using hs₁;
        simpa [ek, map_add, map_smul, code9Syn_single] using hs₂]
    refine ⟨y k - ek, by rw [SetLike.mem_coe, ← ker_code9Syn, LinearMap.mem_ker, map_sub, hek,
      sub_self], fun i hi ↦ ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at hi; simp [ek, hi.1, hi.2.1, hi.2.2]
  · by_contra hlt
    have hle2 : generalizedCoveringRadius (code9 : Set (Fin 9 → ZMod 2)) 2 ≤ 2 := by omega
    let P2 : Finset (Finset (Fin 9)) := (univ : Finset (Fin 9)).powersetCard 2
    let Dom := P2 × code9 × code9 × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)
    let Φ : Dom → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) := fun ⟨T, c₁, c₂, e₁, e₂⟩ ↦
      let emb := T.1.orderEmbOfFin (mem_powersetCard.mp T.2).2
      (c₁.1 + ∑ r, e₁ r • Pi.single (emb r) 1, c₂.1 + ∑ r, e₂ r • Pi.single (emb r) 1)
    have hsurj : Surjective Φ := fun ⟨v₁, v₂⟩ ↦ by
      obtain ⟨c, hc, hcard⟩ := (generalizedCoveringRadius_le_iff hC).mp hle2 ![v₁, v₂]
      obtain ⟨T, hsub, hTcard⟩ := exists_superset_card_eq hcard (by simp)
      let emb := T.orderEmbOfFin hTcard
      have hrec (k : Fin 2) : c k + (∑ r : Fin 2, ((![v₁, v₂] k - c k) (emb r)) •
          Pi.single (emb r) 1) = ![v₁, v₂] k := by
        ext i; by_cases hiT : i ∈ T
        · obtain ⟨r, _, rfl⟩ := mem_image.mp
            (by rwa [image_orderEmbOfFin_univ T hTcard] : i ∈ univ.image emb)
          fin_cases r <;> fin_cases k <;> simp [emb.injective.eq_iff]
        · simp [show ∀ r : Fin 2, i ≠ emb r from fun r heq ↦ hiT (heq ▸ orderEmbOfFin_mem T
            hTcard r), show ![v₁, v₂] k i = c k i by
              by_contra hne; exact hiT (hsub (mem_jointDiscrepancySupport.mpr ⟨k, hne⟩))]
      exact ⟨(⟨T, mem_powersetCard.mpr ⟨subset_univ T, hTcard⟩⟩, ⟨c 0, hc 0⟩, ⟨c 1, hc 1⟩,
        fun r ↦ (v₁ - c 0) (emb r), fun r ↦ (v₂ - c 1) (emb r)), Prod.ext (hrec 0) (hrec 1)⟩
    have hcard_le := Fintype.card_le_of_surjective Φ hsurj
    have hP2 : Fintype.card P2 = 36 := by
      rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]; decide
    have hc9 : Fintype.card code9 = 16 := by rw [← Nat.card_eq_fintype_card, natCard_code9]
    have hdom : Fintype.card Dom = 147456 := by
      simp only [Dom, Fintype.card_prod, hP2, hc9, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_num
    have hcod : Fintype.card ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)) = 262144 := by
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    omega
/-- **Systematic `(17 / 9, 5 / 9)` feasibility** for all `A : Finset ℝ` of complexity `2`. -/
theorem isSystematicFeasible_code9_of_complexity_two {A : Finset ℝ}
    (hA : A.binarySumComplexity = 2) : IsSystematicFeasible (A : Set ℝ) (17 / 9) (5 / 9) := by
  have h := isSystematicFeasible_of_generalizedCovering
    (C := (code9 : Set (Fin 9 → ZMod 2))) ⟨0, code9.zero_mem⟩ A
  rw [complementFreeCard_code9, hA, generalizedCoveringRadius_code9_two] at h
  norm_num at h; exact h
/-- `(17 / 9, 5 / 9)` is `(A : Set ℝ)`-feasible for every `A : Finset ℝ` of complexity `2`. -/
theorem isFeasible_code9_of_complexity_two {A : Finset ℝ} (hA : A.binarySumComplexity = 2) :
    IsFeasible (A : Set ℝ) (17 / 9 : ℝ) (5 / 9 : ℝ) :=
  (isSystematicFeasible_code9_of_complexity_two hA).isFeasible
/-- `(17 / 9, 5 / 9)` dominates `(17 / 9, 6 / 9)` and `(15 / 7, 4 / 7)` on `{1, 2, 3, 4}`. -/
theorem code9_dominates_twoValued_universal :
    IsSystematicFeasible (({1, 2, 3, 4} : Finset ℝ) : Set ℝ) (17 / 9 : ℝ) (5 / 9 : ℝ) ∧
      ((17 / 9 : ℝ) ≤ 17 / 9 ∧ (5 / 9 : ℝ) < 6 / 9) ∧
      ((17 / 9 : ℝ) < 15 / 7 ∧ (5 / 9 : ℝ) < 4 / 7) :=
  ⟨isSystematicFeasible_code9_of_complexity_two binarySumComplexity_one_two_three_four,
   ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### 5. Concrete non-vacuity witness -/

/-- Concrete intended-domain non-vacuity witness instantiating `genCoveringProtocol` on `code9`,
`A = {1, 2, 3, 4}`, and `t = 1`, verifying systematicity, linear decoding, the query-access
bound `≤ 6`, and exact inner-product evaluation on concrete query and data vectors. -/
theorem witness_genCoveringProtocol_code9 :
    let P := genCoveringProtocol (C := (code9 : Set (Fin 9 → ZMod 2))) ⟨0, code9.zero_mem⟩
      ({1, 2, 3, 4} : Finset ℝ) 1
    let w : Fin (1 * 9) → ℝ := ![1, 2, 3, 4, 1, 2, 3, 4, 1]
    let x : Fin (1 * 9) → ℝ := ![2, -1, 3, 0, 5, -2, 1, 4, -3]
    ∃ hw : w ∈ coeffVectors (({1, 2, 3, 4} : Finset ℝ) : Set ℝ) (1 * 9),
      P.IsSystematic ∧ P.HasLinearDecoding ∧ (P.query ⟨w, hw⟩).card ≤ 6 ∧
      P.decode ⟨w, hw⟩ (fun i ↦ P.encode x i.1) = 26 := by
  intro P w x
  have hw : w ∈ coeffVectors (({1, 2, 3, 4} : Finset ℝ) : Set ℝ) (1 * 9) :=
    mem_coeffVectors.mpr fun j ↦ by fin_cases j <;> simp [w]
  have hq : (P.query ⟨w, hw⟩).card ≤ 6 := by
    have hc := P.card_query_le ⟨w, hw⟩
    have h6 : 1 * (generalizedCoveringRadius (code9 : Set (Fin 9 → ZMod 2))
        ({1, 2, 3, 4} : Finset ℝ).binarySumComplexity +
        ({1, 2, 3, 4} : Finset ℝ).binarySumComplexity) + 1 = 6 := by
      rw [Finset.binarySumComplexity_one_two_three_four, generalizedCoveringRadius_code9_two]
    omega
  refine ⟨hw, genCoveringProtocol_isSystematic ⟨0, code9.zero_mem⟩ ({1, 2, 3, 4} : Finset ℝ) 1,
    genCoveringProtocol_hasLinearDecoding ⟨0, code9.zero_mem⟩ ({1, 2, 3, 4} : Finset ℝ) 1, hq, ?_⟩
  rw [P.correct ⟨w, hw⟩ x]
  change ∑ j : Fin 9, w j * x j = 26
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w, x]
  norm_num

end Papers.arxiv_2305_06101
