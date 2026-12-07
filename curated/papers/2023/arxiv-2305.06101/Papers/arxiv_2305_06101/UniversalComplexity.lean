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

public import Papers.arxiv_2305_06101.Protocol
public import PaperLib.Combinatorics.Additive.BinarySumComplexity
public import PaperLib.Combinatorics.Additive.BinarySumSpectrum

import Mathlib.Algebra.BigOperators.Fin

/-!
# Universal Quantized Computation Protocols and Additive Complexity

Formalizes finite and asymptotic universal computation protocols built from `pmOneSet` protocols
via additive binary-sum complexity (`Finset.binarySumComplexity`), together with complexity
bounds, two-valued vector decompositions, small-set classifications, affine invariance,
equivalent positive-shift and binary-matrix formulations, arithmetic and geometric progression
complexity, generic highest complexity on `Real.strictMonoCone`, and Sidon / almost-Sidon
connections under standard Lean axioms (`arXiv:2305.06101v2`, Sections IV and V).

## Main declarations

* `Papers.«arxiv-2305.06101».AccessProtocol.universalOfPmOne`,
  `Papers.«arxiv-2305.06101».AccessProtocol.universalCardSubOneOfPmOne`,
  `Papers.«arxiv-2305.06101».isUniversalFeasible_of_pmOne`,
  `Papers.«arxiv-2305.06101».isSystematicUniversalFeasible_of_pmOne`,
  `Papers.«arxiv-2305.06101».isFeasible_universal`,
  `Papers.«arxiv-2305.06101».isFeasible_maxAccess`: finite and asymptotic universal protocols.
* `Papers.«arxiv-2305.06101».clog_le_and_binarySumComplexity_le_card_sub_one`,
  `Papers.«arxiv-2305.06101».binarySumComplexity_le_iff_twoValuedVectors`,
  `Papers.«arxiv-2305.06101».binarySumComplexity_of_card_three`,
  `Papers.«arxiv-2305.06101».binarySumComplexity_triple_distinct`,
  `Papers.«arxiv-2305.06101».binarySumComplexity_quadruple_eq_two_iff`,
  `Papers.«arxiv-2305.06101».binarySumComplexity_quadruple_eq_three_iff`,
  `Papers.«arxiv-2305.06101».equiv_complexity_definitions`,
  `Papers.«arxiv-2305.06101».binarySumComplexity_arithProg_eq_clog`,
  `Papers.«arxiv-2305.06101».measure_strictMonoCone_binarySumComplexity_ne_max_eq_zero`,
  `Papers.«arxiv-2305.06101».abs_det_le_zeroOneDetBound_allOnes`,
  `Papers.«arxiv-2305.06101».binarySumComplexity_geomProg_large_ratio`,
  `Papers.«arxiv-2305.06101».finite_geomProg_not_max_complexity`,
  `Papers.«arxiv-2305.06101».exists_geomProg_submaximal_complexity`,
  `Papers.«arxiv-2305.06101».isAlmostAddSidon_of_max_binarySumComplexity`,
  `Papers.«arxiv-2305.06101».infinite_card_almostAddSidon_low_complexity`: complexity spectrum.

## Source correspondence

Sections IV (`\label{section:general}`, lines 688–778) and V (`\label{section:complexity}`,
lines 779–1185) of `Acess_full.tex` (`arXiv:2305.06101v2`):
* `\label{defn:complexity1}`, `\label{example1}`, `\label{lem:complexity_bounds}`,
  `\label{lemma:complexity}`, `\label{theorem:universal}`, `\label{corollary:maxAccess}`:
  Sections 1–2.
* `\label{prop:set4}`, `\label{defn:complexity2}`, `\label{defn:complexity3}`,
  `\label{proposition:equivalence}`, `\label{prop:allbutzero}`, `\label{prop-9}`: Sections 3–7.
-/

public section

namespace Papers.arxiv_2305_06101

open scoped Matrix Pointwise

/-! ### 1. Additive complexity bounds, examples, and vector decomposition -/

/-- Bounds `Nat.clog 2 A.card ≤ A.binarySumComplexity ≤ A.card - 1` for `2 ≤ A.card`. -/
theorem clog_le_and_binarySumComplexity_le_card_sub_one {A : Finset ℝ} (hA : 2 ≤ A.card) :
    Nat.clog 2 A.card ≤ A.binarySumComplexity ∧ A.binarySumComplexity ≤ A.card - 1 :=
  ⟨Finset.clog_le_binarySumComplexity A, Finset.binarySumComplexity_le_card_sub_one hA⟩

/-- `{1, 2, 3, 4}` has size `4`, equals `{1, 3} + {0, 1}`, and attains `Nat.clog 2 4 = 2`. -/
theorem example_one_two_three_four_complexity :
    ({1, 2, 3, 4} : Finset ℝ).card = 4 ∧
      ({1, 2, 3, 4} : Finset ℝ) = ({1, 3} : Finset ℝ) + ({0, 1} : Finset ℝ) ∧
      ({1, 2, 3, 4} : Finset ℝ).binarySumComplexity = 2 ∧
      Nat.clog 2 ({1, 2, 3, 4} : Finset ℝ).card = 2 := by
  have hcard : ({1, 2, 3, 4} : Finset ℝ).card = 4 := by norm_num
  refine ⟨hcard, ?_, Finset.binarySumComplexity_one_two_three_four, by rw [hcard]; decide⟩
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_add]
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, b, hb, hsum⟩ ↦ ?_⟩
  · rcases h with rfl | rfl | rfl | rfl
    exacts [⟨1, by simp, 0, by simp, by norm_num⟩, ⟨1, by simp, 1, by simp, by norm_num⟩,
      ⟨3, by simp, 0, by simp, by norm_num⟩, ⟨3, by simp, 1, by simp, by norm_num⟩]
  · subst hsum; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- `{1, 2, 3, 5}` has size `4`, lies in `{0, 1} + {0, 2} + {0, 2}`, and attains `4 - 1 = 3`. -/
theorem example_one_two_three_five_complexity :
    ({1, 2, 3, 5} : Finset ℝ).card = 4 ∧
      ({1, 2, 3, 5} : Finset ℝ) ⊆ ({0, 1} : Finset ℝ) + ({0, 2} : Finset ℝ) + {0, 2} ∧
      ({1, 2, 3, 5} : Finset ℝ).binarySumComplexity = 3 ∧
      ({1, 2, 3, 5} : Finset ℝ).card - 1 = 3 := by
  have hcard : ({1, 2, 3, 5} : Finset ℝ).card = 4 := by norm_num
  refine ⟨hcard, fun x hx ↦ ?_, Finset.binarySumComplexity_one_two_three_five, by rw [hcard]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [Finset.mem_add.mpr ⟨1, Finset.mem_add.mpr ⟨1, by simp, 0, by simp, by norm_num⟩,
      0, by simp, by norm_num⟩,
    Finset.mem_add.mpr ⟨2, Finset.mem_add.mpr ⟨0, by simp, 2, by simp, by norm_num⟩,
      0, by simp, by norm_num⟩,
    Finset.mem_add.mpr ⟨3, Finset.mem_add.mpr ⟨1, by simp, 2, by simp, by norm_num⟩,
      0, by simp, by norm_num⟩,
    Finset.mem_add.mpr ⟨3, Finset.mem_add.mpr ⟨1, by simp, 2, by simp, by norm_num⟩,
      2, by simp, by norm_num⟩]

/-- Two-valued vector decomposition characterization of `A.binarySumComplexity ≤ θ` (`1 ≤ θ`,
`A.card ≤ k`) in terms of `coeffVectors` and `twoValuedVectors`. -/
theorem binarySumComplexity_le_iff_twoValuedVectors {A : Finset ℝ} {k θ : ℕ}
    (hk : A.card ≤ k) (hθ : 1 ≤ θ) :
    A.binarySumComplexity ≤ θ ↔ ∀ w ∈ coeffVectors (A : Set ℝ) k,
      ∃ W : Fin θ → Fin k → ℝ, (∀ i, W i ∈ twoValuedVectors k) ∧ w = ∑ i, W i := by
  rw [Finset.binarySumComplexity_le_iff_forall_twoValued hθ hk]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨u, hu, hsum⟩ := h w (fun j ↦ mem_coeffVectors.mp hw j)
    refine ⟨u, fun i ↦ mem_twoValuedVectors.mpr ?_, by ext j; simp [Finset.sum_apply, hsum j]⟩
    rcases hu i with hsub | hab
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨0, 0, fun j ↦ Fin.elim0 j⟩
      · exact ⟨u i ⟨0, hkpos⟩, u i ⟨0, hkpos⟩,
          fun j ↦ Or.inl (hsub (Set.mem_range_self j) (Set.mem_range_self _))⟩
    · exact hab
  · obtain ⟨W, hW, rfl⟩ := h w (mem_coeffVectors.mpr fun j ↦ hw j)
    exact ⟨W, fun i ↦ Or.inr (mem_twoValuedVectors.mp (hW i)), fun j ↦ by simp [Finset.sum_apply]⟩

/-! ### 2. Finite and asymptotic universal protocols -/

private noncomputable def decompX (A : Finset ℝ) : Fin A.binarySumComplexity → ℝ :=
  Classical.choose (Finset.hasBinarySumDecomp_binarySumComplexity A)

private noncomputable def decompY (A : Finset ℝ) : Fin A.binarySumComplexity → ℝ :=
  Classical.choose (Classical.choose_spec (Finset.hasBinarySumDecomp_binarySumComplexity A))

private lemma subset_binaryPairSumset_decomp (A : Finset ℝ) :
    A ⊆ Finset.binaryPairSumset (decompX A) (decompY A) :=
  Classical.choose_spec (Classical.choose_spec (Finset.hasBinarySumDecomp_binarySumComplexity A))

private noncomputable def decompChoice {A : Finset ℝ} {k : ℕ}
    (w : {w : Fin k → ℝ // w ∈ coeffVectors (A : Set ℝ) k}) (j : Fin k) :
    Finset (Fin A.binarySumComplexity) :=
  Classical.choose (Finset.mem_binaryPairSumset_iff.mp
    (subset_binaryPairSumset_decomp A (mem_coeffVectors.mp w.2 j)))

private lemma sum_decompChoice {A : Finset ℝ} {k : ℕ}
    (w : {w : Fin k → ℝ // w ∈ coeffVectors (A : Set ℝ) k}) (j : Fin k) :
    (∑ i : Fin A.binarySumComplexity,
      if i ∈ decompChoice w j then decompX A i else decompY A i) = w.1 j :=
  Classical.choose_spec (Finset.mem_binaryPairSumset_iff.mp
    (subset_binaryPairSumset_decomp A (mem_coeffVectors.mp w.2 j)))

private noncomputable def pmOneComponent {A : Finset ℝ} {k : ℕ}
    (w : {w : Fin k → ℝ // w ∈ coeffVectors (A : Set ℝ) k}) (i : Fin A.binarySumComplexity) :
    {v : Fin k → ℝ // v ∈ coeffVectors pmOneSet k} :=
  ⟨fun j ↦ if i ∈ decompChoice w j then 1 else -1,
    mem_coeffVectors.mpr fun j ↦ by split_ifs <;> simp⟩

private lemma linear_comb_pmOneComponent {A : Finset ℝ} {k : ℕ}
    (w : {w : Fin k → ℝ // w ∈ coeffVectors (A : Set ℝ) k}) (j : Fin k) :
    (∑ i : Fin A.binarySumComplexity, ((decompX A i - decompY A i) / 2) *
        (pmOneComponent w i).1 j) +
      (∑ i : Fin A.binarySumComplexity, (decompX A i + decompY A i) / 2) = w.1 j := by
  rw [← Finset.sum_add_distrib, ← sum_decompChoice w j]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [pmOneComponent]; split_ifs <;> ring

private lemma sum_universal_decode_eq {A : Finset ℝ} {k : ℕ}
    (w : {w : Fin k → ℝ // w ∈ coeffVectors (A : Set ℝ) k}) (x : Fin k → ℝ) :
    (∑ i : Fin A.binarySumComplexity,
        ((decompX A i - decompY A i) / 2) * (∑ j : Fin k, (pmOneComponent w i).1 j * x j)) +
      (∑ i : Fin A.binarySumComplexity, (decompX A i + decompY A i) / 2) * (∑ j : Fin k, x j) =
    ∑ j : Fin k, w.1 j * x j := by
  have h1 : (∑ i : Fin A.binarySumComplexity,
        ((decompX A i - decompY A i) / 2) * (∑ j : Fin k, (pmOneComponent w i).1 j * x j)) =
      ∑ j : Fin k, (∑ i : Fin A.binarySumComplexity,
        ((decompX A i - decompY A i) / 2) * (pmOneComponent w i).1 j) * x j := by
    simp_rw [Finset.mul_sum, ← mul_assoc, Finset.sum_mul]; exact Finset.sum_comm
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, linear_comb_pmOneComponent w j]

/-- Finite universal `A`-protocol obtained from `P` with shared encoder `appendAllOnes P.encode`
and at most `A.binarySumComplexity * l + 1` server accesses. -/
noncomputable def AccessProtocol.universalOfPmOne (A : Finset ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) :
    AccessProtocol (A : Set ℝ) k (n + 1) (A.binarySumComplexity * l + 1) where
  encode := appendAllOnes P.encode
  query w := insert (Fin.last n) ((Finset.univ.biUnion fun i : Fin A.binarySumComplexity ↦
    P.query (pmOneComponent w i)).map Fin.castSuccEmb)
  card_query_le w := by
    refine (Finset.card_insert_le _ _).trans ?_; rw [Finset.card_map]
    exact Nat.add_le_add_right (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦
      P.card_query_le (pmOneComponent w i)).trans_eq (by simp))) 1
  decode w v :=
    (∑ i : Fin A.binarySumComplexity, ((decompX A i - decompY A i) / 2) *
      P.decode (pmOneComponent w i) (fun r ↦ v ⟨Fin.castSucc r.1, Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨r.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, r.2⟩, rfl⟩)⟩)) +
    (∑ i : Fin A.binarySumComplexity, (decompX A i + decompY A i) / 2) *
      v ⟨Fin.last n, Finset.mem_insert_self _ _⟩
  correct w x := by
    dsimp only
    have hc : ∀ i : Fin A.binarySumComplexity,
        P.decode (pmOneComponent w i) (fun r ↦ appendAllOnes P.encode x (Fin.castSucc r.1)) =
          ∑ j : Fin k, (pmOneComponent w i).1 j * x j := fun i ↦ by
      simpa [appendAllOnes_castSucc] using P.correct (pmOneComponent w i) x
    simp_rw [hc, appendAllOnes_last]; exact sum_universal_decode_eq w x

@[simp]
theorem AccessProtocol.universalOfPmOne_encode (A : Finset ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) :
    (P.universalOfPmOne A).encode = appendAllOnes P.encode := by rfl

/-- `AccessProtocol.universalOfPmOne` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.universalOfPmOne (A : Finset ℝ) {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hP : P.IsSystematic) :
    (P.universalOfPmOne A).IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff] at hP ⊢
  obtain ⟨emb, he⟩ := hP; exact ⟨emb.trans Fin.castSuccEmb, fun x j ↦ by simp [he]⟩

/-- `AccessProtocol.universalOfPmOne` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.universalOfPmOne (A : Finset ℝ) {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hP : P.HasLinearDecoding) :
    (P.universalOfPmOne A).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢; intro w
  let U : Finset (Fin n) :=
    Finset.univ.biUnion fun i : Fin A.binarySumComplexity ↦ P.query (pmOneComponent w i)
  choose μi hsuppi hdeci using fun i : Fin A.binarySumComplexity ↦ hP (pmOneComponent w i)
  let μbase : Fin n → ℝ := fun r ↦
    ∑ i : Fin A.binarySumComplexity, ((decompX A i - decompY A i) / 2) * μi i r
  let dlast : ℝ := ∑ i : Fin A.binarySumComplexity, (decompX A i + decompY A i) / 2
  refine ⟨Fin.snoc (α := fun _ ↦ ℝ) μbase dlast, fun idx hidx ↦ ?_, fun x ↦ ?_⟩
  · revert hidx
    refine Fin.lastCases (fun hidx ↦ False.elim (hidx (Finset.mem_insert_self _ _)))
      (fun r hidx ↦ ?_) idx
    simp only [Fin.snoc_castSucc, μbase]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hrU : r ∉ U := fun hm ↦
      hidx (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, hm, rfl⟩))
    rw [hsuppi i r (fun hm ↦ hrU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)), mul_zero]
  · have hnotmem : Fin.last n ∉ U.map Fin.castSuccEmb := by
      intro hm; obtain ⟨r, _, heq⟩ := Finset.mem_map.mp hm; exact (Fin.castSucc_lt_last r).ne heq
    dsimp [AccessProtocol.universalOfPmOne]; simp only [appendAllOnes_castSucc, appendAllOnes_last]
    change _ = ∑ idx ∈ insert (Fin.last n) (U.map Fin.castSuccEmb),
      Fin.snoc (α := fun _ ↦ ℝ) μbase dlast idx * appendAllOnes P.encode x idx
    rw [Finset.sum_insert hnotmem, Finset.sum_map]
    simp only [Fin.snoc_last, appendAllOnes_last, Fin.castSuccEmb_apply, Fin.snoc_castSucc,
      appendAllOnes_castSucc]
    rw [add_comm]; congr 1
    have hsumU : ∀ i : Fin A.binarySumComplexity,
        P.decode (pmOneComponent w i) (fun r ↦ P.encode x r.1) =
          ∑ r ∈ U, μi i r * P.encode x r := fun i ↦ by
      rw [hdeci i x]
      exact Finset.sum_subset (fun r hr ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hr⟩)
        fun r _ hrnot ↦ by rw [hsuppi i r hrnot, zero_mul]
    simp_rw [hsumU, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [μbase]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Universal `A`-protocol with zero extra servers when `P.HasAllOnesServer`. -/
noncomputable def AccessProtocol.universalOfPmOneOfAllOnes (A : Finset ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) (hall : P.HasAllOnesServer) :
    AccessProtocol (A : Set ℝ) k n (A.binarySumComplexity * l + 1) where
  encode := P.encode
  query w := insert (Classical.choose (LinearCompProtocol.hasAllOnesServer_iff.mp hall))
    (Finset.univ.biUnion fun i : Fin A.binarySumComplexity ↦ P.query (pmOneComponent w i))
  card_query_le w := (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
    (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦
      P.card_query_le (pmOneComponent w i)).trans_eq (by simp))) 1
  decode w v :=
    let idx := Classical.choose (LinearCompProtocol.hasAllOnesServer_iff.mp hall)
    (∑ i : Fin A.binarySumComplexity, ((decompX A i - decompY A i) / 2) *
      P.decode (pmOneComponent w i) (fun r ↦ v ⟨r.1, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, r.2⟩)⟩)) +
    (∑ i : Fin A.binarySumComplexity, (decompX A i + decompY A i) / 2) *
      v ⟨idx, Finset.mem_insert_self _ _⟩
  correct w x := by
    dsimp only; let hspec := LinearCompProtocol.hasAllOnesServer_iff.mp hall
    simp_rw [P.correct _ x, Classical.choose_spec hspec x]; exact sum_universal_decode_eq w x

@[simp]
theorem AccessProtocol.universalOfPmOneOfAllOnes_encode (A : Finset ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) (hall : P.HasAllOnesServer) :
    (P.universalOfPmOneOfAllOnes A hall).encode = P.encode := by rfl

/-- Finite universal `A`-protocol achieving access bound `(A.card - 1) * l + 1` with encoder
`appendAllOnes P.encode` for every `A : Finset ℝ` (`1 ≤ k`). -/
noncomputable def AccessProtocol.universalCardSubOneOfPmOne (A : Finset ℝ) {k n l : ℕ}
    (hk : 1 ≤ k) (P : AccessProtocol pmOneSet k n l) :
    AccessProtocol (A : Set ℝ) k (n + 1) ((A.card - 1) * l + 1) :=
  if h2 : 2 ≤ A.card then
    (P.universalOfPmOne A).monoBound (Nat.add_le_add_right
      (Nat.mul_le_mul_right l (Finset.binarySumComplexity_le_card_sub_one h2)) 1)
  else if h1 : A.card = 1 then
    { encode := appendAllOnes P.encode
      query := fun _ ↦ {Fin.last n}
      card_query_le := fun _ ↦ by simp [h1]
      decode := fun _ v ↦ (Classical.choose (Finset.card_eq_one.mp h1)) *
        v ⟨Fin.last n, Finset.mem_singleton_self _⟩
      correct := fun w x ↦ by
        let a := Classical.choose (Finset.card_eq_one.mp h1)
        have ha : A = {a} := Classical.choose_spec (Finset.card_eq_one.mp h1)
        dsimp only; rw [appendAllOnes_last, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        let val : ℝ := w.1 j; have hm : val ∈ A := mem_coeffVectors.mp w.2 j
        rw [ha] at hm; change a * x j = val * x j; rw [Finset.mem_singleton.mp hm] }
  else
    { encode := appendAllOnes P.encode
      query := fun _ ↦ ∅
      card_query_le := fun _ ↦ Nat.zero_le _
      decode := fun _ _ ↦ 0
      correct := fun w _ ↦ by
        have h0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
        let val : ℝ := w.1 ⟨0, hk⟩; have hm : val ∈ A := mem_coeffVectors.mp w.2 ⟨0, hk⟩
        rw [h0] at hm; exact False.elim (Finset.notMem_empty _ hm) }

@[simp]
theorem AccessProtocol.universalCardSubOneOfPmOne_encode (A : Finset ℝ) {k n l : ℕ}
    (hk : 1 ≤ k) (P : AccessProtocol pmOneSet k n l) :
    (P.universalCardSubOneOfPmOne A hk).encode = appendAllOnes P.encode := by
  dsimp [AccessProtocol.universalCardSubOneOfPmOne]; split_ifs <;> simp

/-- `AccessProtocol.universalCardSubOneOfPmOne` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.universalCardSubOneOfPmOne (A : Finset ℝ) {k n l : ℕ}
    (hk : 1 ≤ k) {P : AccessProtocol pmOneSet k n l} (hP : P.IsSystematic) :
    (P.universalCardSubOneOfPmOne A hk).IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff] at hP ⊢
  obtain ⟨emb, he⟩ := hP; exact ⟨emb.trans Fin.castSuccEmb, fun x j ↦ by simp [he]⟩

/-- `AccessProtocol.universalCardSubOneOfPmOne` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.universalCardSubOneOfPmOne (A : Finset ℝ) {k n l : ℕ}
    (hk : 1 ≤ k) {P : AccessProtocol pmOneSet k n l} (hP : P.HasLinearDecoding) :
    (P.universalCardSubOneOfPmOne A hk).HasLinearDecoding := by
  dsimp [AccessProtocol.universalCardSubOneOfPmOne]; split_ifs with h2 h1
  · exact (hP.universalOfPmOne A).monoBound
  · rw [LinearCompProtocol.hasLinearDecoding_iff]; intro _
    let a := Classical.choose (Finset.card_eq_one.mp h1)
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) 0 a, fun idx hidx ↦ ?_, fun x ↦ by simp [a]⟩
    revert hidx
    exact Fin.lastCases (fun h ↦ False.elim (h (Finset.mem_singleton_self _)))
      (fun _ _ ↦ by simp) idx
  · rw [LinearCompProtocol.hasLinearDecoding_iff]; intro w
    have h0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    let val : ℝ := w.1 ⟨0, hk⟩; have hm : val ∈ A := mem_coeffVectors.mp w.2 ⟨0, hk⟩
    rw [h0] at hm; exact False.elim (Finset.notMem_empty _ hm)

private lemma tendsto_universal_ratios {k n l : ℕ → ℕ} {α β : ℝ} (hk : StrictMono k)
    (hlim : Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))) :
    Filter.Tendsto (fun i ↦ ((n (i + 1) + 1 : ℕ) : ℝ) / (k (i + 1) : ℝ))
        Filter.atTop (nhds α) ∧
      ∀ c : ℕ, Filter.Tendsto (fun i ↦ ((c * l (i + 1) + 1 : ℕ) : ℝ) / (k (i + 1) : ℝ))
        Filter.atTop (nhds ((c : ℝ) * β)) := by
  have hk1 : StrictMono (fun i ↦ k (i + 1)) := fun _ _ hij ↦ hk (Nat.add_lt_add_right hij 1)
  have hlim1 := hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hn1 : Filter.Tendsto (fun i ↦ (n (i + 1) : ℝ) / (k (i + 1) : ℝ)) Filter.atTop (nhds α) :=
    (continuous_fst.tendsto (α, β)).comp hlim1
  have hl1 : Filter.Tendsto (fun i ↦ (l (i + 1) : ℝ) / (k (i + 1) : ℝ)) Filter.atTop (nhds β) :=
    (continuous_snd.tendsto (α, β)).comp hlim1
  have hinv : Filter.Tendsto (fun i ↦ (1 : ℝ) / (k (i + 1) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk1.tendsto_atTop)
  refine ⟨by simpa [add_div] using hn1.add hinv, fun c ↦ ?_⟩
  have hsum := (hl1.const_mul (c : ℝ)).add hinv; rw [add_zero] at hsum
  exact hsum.congr fun i ↦ by push_cast; rw [add_div, mul_div_assoc]

/-- Universal protocol theorem from `IsFeasible pmOneSet α β`. -/
theorem isUniversalFeasible_of_pmOne {α β : ℝ} (h : IsFeasible pmOneSet α β) :
    IsUniversalFeasible α (fun A ↦ (A.binarySumComplexity : ℝ) * β) := by
  obtain ⟨k, n, l, hk, hP, hlim⟩ := isFeasibleFamily_iff.mp (isFeasible_iff.mp h)
  obtain ⟨hn_lim, hl_lim⟩ := tendsto_universal_ratios hk hlim
  let P₀ : ∀ i, AccessProtocol pmOneSet (k (i + 1)) (n (i + 1)) (l (i + 1)) :=
    fun i ↦ Classical.choice (hP (i + 1))
  exact isUniversalFeasible_iff.mpr ⟨fun i ↦ k (i + 1), fun i ↦ n (i + 1) + 1,
    fun i ↦ appendAllOnes (P₀ i).encode, fun _ _ hij ↦ hk (Nat.add_lt_add_right hij 1), hn_lim,
    fun A ↦ ⟨fun i ↦ A.binarySumComplexity * l (i + 1) + 1,
      fun i ↦ ⟨(P₀ i).universalOfPmOne A, rfl⟩, hl_lim A.binarySumComplexity⟩⟩

/-- Systematic universal protocol theorem from `IsSystematicFeasible pmOneSet α β`. -/
theorem isSystematicUniversalFeasible_of_pmOne {α β : ℝ} (h : IsSystematicFeasible pmOneSet α β) :
    IsSystematicUniversalFeasible α (fun A ↦ (A.binarySumComplexity : ℝ) * β) := by
  obtain ⟨k, n, l, hk, hP, hlim⟩ := isSystematicFeasible_iff.mp h
  obtain ⟨hn_lim, hl_lim⟩ := tendsto_universal_ratios hk hlim
  refine isSystematicUniversalFeasible_iff.mpr ⟨fun i ↦ k (i + 1), fun i ↦ n (i + 1) + 1,
    fun i ↦ appendAllOnes (hP (i + 1)).choose.encode,
    fun _ _ hij ↦ hk (Nat.add_lt_add_right hij 1), fun i ↦ ?_, hn_lim,
    fun A ↦ ⟨fun i ↦ A.binarySumComplexity * l (i + 1) + 1,
      fun i ↦ ⟨(hP (i + 1)).choose.universalOfPmOne A, rfl⟩, hl_lim A.binarySumComplexity⟩⟩
  obtain ⟨emb, he⟩ := LinearCompProtocol.isSystematic_iff.mp (hP (i + 1)).choose_spec
  exact ⟨emb.trans Fin.castSuccEmb, fun x j ↦ by simp [he]⟩

/-- Individual `(A : Set ℝ)`-feasibility at `(α, A.binarySumComplexity * β)`. -/
theorem isFeasible_universal {α β : ℝ} (h : IsFeasible pmOneSet α β) (A : Finset ℝ) :
    IsFeasible (A : Set ℝ) α ((A.binarySumComplexity : ℝ) * β) :=
  (isUniversalFeasible_of_pmOne h).isFeasible A

/-- Universal worst-case access theorem achieving `(α, ((A.card - 1 : ℕ) : ℝ) * β)`. -/
theorem isUniversalFeasible_card_sub_one_of_pmOne {α β : ℝ} (h : IsFeasible pmOneSet α β) :
    IsUniversalFeasible α (fun A ↦ ((A.card - 1 : ℕ) : ℝ) * β) := by
  obtain ⟨k, n, l, hk, hP, hlim⟩ := isFeasibleFamily_iff.mp (isFeasible_iff.mp h)
  obtain ⟨hn_lim, hl_lim⟩ := tendsto_universal_ratios hk hlim
  let P₀ : ∀ i, AccessProtocol pmOneSet (k (i + 1)) (n (i + 1)) (l (i + 1)) :=
    fun i ↦ Classical.choice (hP (i + 1))
  have hk1 : ∀ i, 1 ≤ k (i + 1) := fun i ↦ (Nat.succ_pos i).trans_le (hk.id_le (i + 1))
  exact isUniversalFeasible_iff.mpr ⟨fun i ↦ k (i + 1), fun i ↦ n (i + 1) + 1,
    fun i ↦ appendAllOnes (P₀ i).encode, fun _ _ hij ↦ hk (Nat.add_lt_add_right hij 1), hn_lim,
    fun A ↦ ⟨fun i ↦ (A.card - 1) * l (i + 1) + 1,
      fun i ↦ ⟨(P₀ i).universalCardSubOneOfPmOne A (hk1 i),
        AccessProtocol.universalCardSubOneOfPmOne_encode A (hk1 i) (P₀ i)⟩,
      hl_lim (A.card - 1)⟩⟩

/-- Shared-encoder `(A.card - 1) * β` universal guarantee across all nonempty `A : Finset ℝ`. -/
theorem exists_shared_encoder_maxAccess_of_pmOne {α β : ℝ} (h : IsFeasible pmOneSet α β) :
    ∃ (k n : ℕ → ℕ) (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)),
      StrictMono k ∧ Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
      ∀ A : Finset ℝ, A.Nonempty → ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol (A : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ))
          Filter.atTop (nhds (((A.card : ℝ) - 1) * β)) := by
  obtain ⟨k, n, enc, hk, hn, hA⟩ :=
    isUniversalFeasible_iff.mp (isUniversalFeasible_card_sub_one_of_pmOne h)
  exact ⟨k, n, enc, hk, hn, fun A hne ↦ let ⟨l, hP, hl⟩ := hA A;
    ⟨l, hP, by simpa [Nat.cast_sub hne.card_pos] using hl⟩⟩

/-- For nonempty `A : Finset ℝ`, `IsFeasible pmOneSet α β` implies `(α, (A.card - 1) * β)`. -/
theorem isFeasible_maxAccess {A : Finset ℝ} (hA : A.Nonempty) {α β : ℝ}
    (h : IsFeasible pmOneSet α β) : IsFeasible (A : Set ℝ) α (((A.card : ℝ) - 1) * β) := by
  simpa [Nat.cast_sub hA.card_pos] using
    (isUniversalFeasible_card_sub_one_of_pmOne h).isFeasible A

/-! ### 3. Small sets and affine invariance -/

/-- Every `A : Finset ℝ` with `A.card = 3` has `A.binarySumComplexity = 2`. -/
theorem binarySumComplexity_of_card_three {A : Finset ℝ} (hA : A.card = 3) :
    A.binarySumComplexity = 2 :=
  Finset.binarySumComplexity_eq_two_of_card_eq_three hA

/-- For pairwise distinct `a, b, c : ℝ`, `({a, b, c} : Finset ℝ).binarySumComplexity = 2`. -/
theorem binarySumComplexity_triple_distinct {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ({a, b, c} : Finset ℝ).binarySumComplexity = 2 :=
  Finset.binarySumComplexity_triple hab hac hbc

/-- Shared-encoder universal corollary achieving `(α, 2 * β)` on distinct triples `{a, b, c}`. -/
theorem exists_universal_triple_of_pmOne {α β : ℝ} (h : IsFeasible pmOneSet α β) :
    ∃ (k n : ℕ → ℕ) (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)),
      StrictMono k ∧ Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
      ∀ {a b c : ℝ}, a ≠ b → a ≠ c → b ≠ c → ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol ({a, b, c} : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (2 * β)) := by
  obtain ⟨k, n, enc, hk, hn, hA⟩ := isUniversalFeasible_iff.mp (isUniversalFeasible_of_pmOne h)
  refine ⟨k, n, enc, hk, hn, fun {a b c} hab hac hbc ↦ ?_⟩
  obtain ⟨l, hP, hl⟩ := hA ({a, b, c} : Finset ℝ)
  have hsub : ({a, b, c} : Set ℝ) ⊆ (({a, b, c} : Finset ℝ) : Set ℝ) := by simp
  have hc : (({a, b, c} : Finset ℝ).binarySumComplexity : ℝ) * β = 2 * β := by
    rw [Finset.binarySumComplexity_triple hab hac hbc]; norm_num
  exact ⟨l, fun i ↦ let ⟨Pi, hPi⟩ := hP i; ⟨Pi.monoAccess hsub,
    (LinearCompProtocol.monoAccess_encode hsub Pi).trans hPi⟩, hc ▸ hl⟩

/-- `(α, 2 * β)` is `{a, b, c}`-feasible for pairwise distinct `a, b, c : ℝ`. -/
theorem isFeasible_triple_of_pmOne {a b c α β : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : IsFeasible pmOneSet α β) : IsFeasible ({a, b, c} : Set ℝ) α (2 * β) := by
  simpa [Finset.binarySumComplexity_triple hab hac hbc] using
    isFeasible_universal h ({a, b, c} : Finset ℝ)

/-- For `a < b < c < d`, `({a, b, c, d} : Finset ℝ).binarySumComplexity = 2 ↔ a + d = b + c`. -/
theorem binarySumComplexity_quadruple_eq_two_iff {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : ({a, b, c, d} : Finset ℝ).binarySumComplexity = 2 ↔ a + d = b + c :=
  Finset.binarySumComplexity_four_eq_two_iff hab hbc hcd

/-- For `a < b < c < d`, `({a, b, c, d} : Finset ℝ).binarySumComplexity = 3 ↔ a + d ≠ b + c`. -/
theorem binarySumComplexity_quadruple_eq_three_iff {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : ({a, b, c, d} : Finset ℝ).binarySumComplexity = 3 ↔ a + d ≠ b + c :=
  Finset.binarySumComplexity_four_eq_three_iff hab hbc hcd

/-- Order-free classification of four-element `A : Finset ℝ` (`A.card = 4`) via `min'` and `max'`.
-/
theorem binarySumComplexity_card_four_dichotomy {A : Finset ℝ} (hA : A.card = 4) :
    let hne : A.Nonempty := Finset.card_pos.mp (by omega)
    (A.binarySumComplexity = 2 ↔
      A.min' hne + A.max' hne = ∑ x ∈ (A.erase (A.min' hne)).erase (A.max' hne), x) ∧
    (A.binarySumComplexity = 3 ↔
      A.min' hne + A.max' hne ≠ ∑ x ∈ (A.erase (A.min' hne)).erase (A.max' hne), x) := by
  intro hne
  have hne_mm : A.min' hne ≠ A.max' hne := fun heq ↦ by
    have hle1 : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      linarith [Finset.le_max' A x hx, Finset.min'_le A x hx,
        Finset.le_max' A y hy, Finset.min'_le A y hy]
    omega
  have hsum : ∑ x ∈ A, x =
      A.min' hne + A.max' hne + ∑ x ∈ (A.erase (A.min' hne)).erase (A.max' hne), x := by
    have h1 := (Finset.add_sum_erase A (fun x ↦ x) (Finset.min'_mem A hne)).symm
    have h2 := (Finset.add_sum_erase (A.erase (A.min' hne)) (fun x ↦ x)
      (Finset.mem_erase.mpr ⟨hne_mm.symm, Finset.max'_mem A hne⟩)).symm
    linarith
  have heq_iff : (2 * (A.min' hne + A.max' hne) = ∑ x ∈ A, x) ↔
      A.min' hne + A.max' hne = ∑ x ∈ (A.erase (A.min' hne)).erase (A.max' hne), x := by
    rw [hsum]; constructor <;> intro h <;> linarith
  exact ⟨(Finset.binarySumComplexity_eq_two_iff_min_max_of_card_eq_four hA).trans heq_iff,
    (Finset.binarySumComplexity_eq_three_iff_min_max_of_card_eq_four hA).trans heq_iff.not⟩

/-- Shared-encoder universal corollary for `{a, b, c, d}` (`2 * β` vs `3 * β`). -/
theorem exists_universal_quadruple_of_pmOne {α β : ℝ} (h : IsFeasible pmOneSet α β) :
    ∃ (k n : ℕ → ℕ) (enc : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] (Fin (n i) → ℝ)),
      StrictMono k ∧ Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds α) ∧
      (∀ {a b c d : ℝ}, a < b → b < c → c < d → a + d = b + c → ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol ({a, b, c, d} : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (2 * β))) ∧
      (∀ {a b c d : ℝ}, a < b → b < c → c < d → a + d ≠ b + c → ∃ l : ℕ → ℕ,
        (∀ i, ∃ P : AccessProtocol ({a, b, c, d} : Set ℝ) (k i) (n i) (l i), P.encode = enc i) ∧
        Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds (3 * β))) := by
  obtain ⟨k, n, enc, hk, hn, hA⟩ := isUniversalFeasible_iff.mp (isUniversalFeasible_of_pmOne h)
  refine ⟨k, n, enc, hk, hn, fun {a b c d} hab hbc hcd heq ↦ ?_,
    fun {a b c d} hab hbc hcd hne ↦ ?_⟩
  · obtain ⟨l, hP, hl⟩ := hA ({a, b, c, d} : Finset ℝ)
    have hsub : ({a, b, c, d} : Set ℝ) ⊆ (({a, b, c, d} : Finset ℝ) : Set ℝ) := by simp
    have hc : (({a, b, c, d} : Finset ℝ).binarySumComplexity : ℝ) * β = 2 * β := by
      rw [(Finset.binarySumComplexity_four_eq_two_iff hab hbc hcd).mpr heq]; norm_num
    exact ⟨l, fun i ↦ let ⟨Pi, hPi⟩ := hP i; ⟨Pi.monoAccess hsub,
      (LinearCompProtocol.monoAccess_encode hsub Pi).trans hPi⟩, hc ▸ hl⟩
  · obtain ⟨l, hP, hl⟩ := hA ({a, b, c, d} : Finset ℝ)
    have hsub : ({a, b, c, d} : Set ℝ) ⊆ (({a, b, c, d} : Finset ℝ) : Set ℝ) := by simp
    have hc : (({a, b, c, d} : Finset ℝ).binarySumComplexity : ℝ) * β = 3 * β := by
      rw [(Finset.binarySumComplexity_four_eq_three_iff hab hbc hcd).mpr hne]; norm_num
    exact ⟨l, fun i ↦ let ⟨Pi, hPi⟩ := hP i; ⟨Pi.monoAccess hsub,
      (LinearCompProtocol.monoAccess_encode hsub Pi).trans hPi⟩, hc ▸ hl⟩

/-- `{a, b, c, d}`-feasibility of `(α, 2 * β)` when `a < b < c < d` and `a + d = b + c`. -/
theorem isFeasible_quadruple_eq_of_pmOne {a b c d α β : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (heq : a + d = b + c) (h : IsFeasible pmOneSet α β) :
    IsFeasible ({a, b, c, d} : Set ℝ) α (2 * β) := by
  simpa [(Finset.binarySumComplexity_four_eq_two_iff hab hbc hcd).mpr heq] using
    isFeasible_universal h ({a, b, c, d} : Finset ℝ)

/-- `{a, b, c, d}`-feasibility of `(α, 3 * β)` when `a < b < c < d` and `a + d ≠ b + c`. -/
theorem isFeasible_quadruple_ne_of_pmOne {a b c d α β : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hne : a + d ≠ b + c) (h : IsFeasible pmOneSet α β) :
    IsFeasible ({a, b, c, d} : Set ℝ) α (3 * β) := by
  simpa [(Finset.binarySumComplexity_four_eq_three_iff hab hbc hcd).mpr hne] using
    isFeasible_universal h ({a, b, c, d} : Finset ℝ)

/-- Shift invariance of additive binary-sum complexity: `C(A + {s}) = C(A)`. -/
theorem binarySumComplexity_translate (A : Finset ℝ) (s : ℝ) :
    (A + ({s} : Finset ℝ)).binarySumComplexity = A.binarySumComplexity ∧
      (A.image (· + s)).binarySumComplexity = A.binarySumComplexity := by
  have himg : A.image (· + s) = s +ᵥ A := by
    ext x; simp only [Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hys⟩ ↦ ⟨y, hy, (add_comm s y).trans hys⟩,
      fun ⟨y, hy, hsy⟩ ↦ ⟨y, hy, (add_comm y s).trans hsy⟩⟩
  have hadd : A + ({s} : Finset ℝ) = A.image (· + s) := by
    ext x; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
    exact ⟨fun ⟨y, hy, _, hzs, hyz⟩ ↦ ⟨y, hy, hzs ▸ hyz⟩, fun ⟨y, hy, hys⟩ ↦ ⟨y, hy, s, rfl, hys⟩⟩
  rw [hadd, himg, Finset.binarySumComplexity_vadd]; exact ⟨rfl, rfl⟩

/-- Scale invariance of additive binary-sum complexity (`s ≠ 0`): `C(s • A) = C(A)`. -/
theorem binarySumComplexity_scale (A : Finset ℝ) {s : ℝ} (hs : s ≠ 0) :
    (s • A).binarySumComplexity = A.binarySumComplexity ∧
      (A.image (s * ·)).binarySumComplexity = A.binarySumComplexity := by
  have himg : A.image (s * ·) = s • A := by ext x; simp [Finset.mem_smul_finset]
  rw [himg, Finset.binarySumComplexity_smul hs]; exact ⟨rfl, rfl⟩

/-! ### 4. Equivalent complexity definitions and concrete matrix witnesses -/

/-- Equivalence of `HasBinarySumDecomp`, `HasPosBinarySumDecomp`, and `HasBinaryMatrixRep`. -/
theorem equiv_complexity_definitions (A : Finset ℝ) :
    (∀ {θ : ℕ}, 1 ≤ θ →
      (A.HasBinarySumDecomp θ ↔ A.HasPosBinarySumDecomp θ) ∧
      (A.HasPosBinarySumDecomp θ ↔ A.HasBinaryMatrixRep θ) ∧
      (A.HasBinarySumDecomp θ ↔ A.HasBinaryMatrixRep θ)) ∧
    A.binarySumComplexity = sInf {θ : ℕ | 0 < θ ∧ A.HasPosBinarySumDecomp θ} ∧
    A.binarySumComplexity = sInf {θ : ℕ | 0 < θ ∧ A.HasBinaryMatrixRep θ} :=
  ⟨fun hθ ↦ ⟨Finset.hasBinarySumDecomp_iff_hasPosBinarySumDecomp hθ,
      Finset.hasPosBinarySumDecomp_iff_hasBinaryMatrixRep,
      Finset.hasBinarySumDecomp_iff_hasBinaryMatrixRep hθ⟩,
    Finset.binarySumComplexity_eq_sInf_hasPosBinarySumDecomp A,
    Finset.binarySumComplexity_eq_sInf_hasBinaryMatrixRep A⟩

/-- Positive-shift decomposition `{1, 2, 3, 4} = {0, 2} + {0, 1} + {1}`. -/
theorem example_pos_decomp_one_two_three_four :
    ({1, 2, 3, 4} : Finset ℝ) = ({0, 2} : Finset ℝ) + ({0, 1} : Finset ℝ) + {1} ∧
      ({1, 2, 3, 4} : Finset ℝ).HasPosBinarySumDecomp 2 := by
  refine ⟨?_, (Finset.hasBinarySumDecomp_iff_hasPosBinarySumDecomp (by decide)).mp
    ((Finset.binarySumComplexity_le_iff (by decide)).mp
      Finset.binarySumComplexity_one_two_three_four.le)⟩
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_add]
  refine ⟨fun h ↦ ?_, fun ⟨u, ⟨a, ha, b, hb, hab⟩, _, hc, huc⟩ ↦ ?_⟩
  · rcases h with rfl | rfl | rfl | rfl
    exacts [⟨0, ⟨0, by simp, 0, by simp, by norm_num⟩, 1, rfl, by norm_num⟩,
      ⟨1, ⟨0, by simp, 1, by simp, by norm_num⟩, 1, rfl, by norm_num⟩,
      ⟨2, ⟨2, by simp, 0, by simp, by norm_num⟩, 1, rfl, by norm_num⟩,
      ⟨3, ⟨2, by simp, 1, by simp, by norm_num⟩, 1, rfl, by norm_num⟩]
  · subst hc hab huc; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Positive-shift inclusion `{1, 2, 3, 5} ⊆ {0, 1} + {0, 2} + {0, 2} + {0}`. -/
theorem example_pos_decomp_one_two_three_five :
    ({1, 2, 3, 5} : Finset ℝ) ⊆ ({0, 1} : Finset ℝ) + ({0, 2} : Finset ℝ) + {0, 2} + {0} ∧
      ({1, 2, 3, 5} : Finset ℝ).HasPosBinarySumDecomp 3 :=
  ⟨fun x hx ↦ Finset.mem_add.mpr ⟨x, example_one_two_three_five_complexity.2.1 hx, 0, by simp,
      add_zero x⟩,
    (Finset.hasBinarySumDecomp_iff_hasPosBinarySumDecomp (by decide)).mp
      ((Finset.binarySumComplexity_le_iff (by decide)).mp
        Finset.binarySumComplexity_one_two_three_five.le)⟩

/-- Concrete `4 × 3` binary-matrix witness `B *ᵥ ![1, 2, 1] = ![1, 2, 3, 4]`. -/
theorem example_matrix_rep_one_two_three_four :
    let B : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 1, 0, 1; 1, 1, 0; 1, 1, 1]
    (∀ r j, B r j = 0 ∨ B r j = 1) ∧ (∀ r, B r 0 = 1) ∧ B *ᵥ ![1, 2, 1] = ![1, 2, 3, 4] ∧
      ({1, 2, 3, 4} : Finset ℝ).HasBinaryMatrixRep 2 :=
  ⟨fun r j ↦ by fin_cases r <;> fin_cases j <;> simp, fun r ↦ by fin_cases r <;> simp,
    by ext r; fin_cases r <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three],
    (Finset.hasBinarySumDecomp_iff_hasBinaryMatrixRep (by decide)).mp
      ((Finset.binarySumComplexity_le_iff (by decide)).mp
        Finset.binarySumComplexity_one_two_three_four.le)⟩

/-- Concrete `4 × 4` binary-matrix witness `B *ᵥ ![0, 1, 2, 2] = ![1, 2, 3, 5]`. -/
theorem example_matrix_rep_one_two_three_five :
    let B : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 0; 1, 1, 1, 1]
    (∀ r j, B r j = 0 ∨ B r j = 1) ∧ (∀ r, B r 0 = 1) ∧ B *ᵥ ![0, 1, 2, 2] = ![1, 2, 3, 5] ∧
      ({1, 2, 3, 5} : Finset ℝ).HasBinaryMatrixRep 3 :=
  ⟨fun r j ↦ by fin_cases r <;> fin_cases j <;> simp, fun r ↦ by fin_cases r <;> simp,
    by ext r; fin_cases r <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four],
    (Finset.hasBinarySumDecomp_iff_hasBinaryMatrixRep (by decide)).mp
      ((Finset.binarySumComplexity_le_iff (by decide)).mp
        Finset.binarySumComplexity_one_two_three_five.le)⟩

/-! ### 5. Sets of lowest complexity and uniform quantization -/

/-- Every `M`-term real arithmetic progression (`2 ≤ M`, `x ≠ 0`) has cardinality `M` and lowest
possible binary-sum complexity `Nat.clog 2 M`. -/
theorem binarySumComplexity_arithProg_eq_clog {M : ℕ} (hM : 2 ≤ M) (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ((Finset.range M).image fun i : ℕ ↦ a + (i : ℝ) * x).card = M ∧
      ((Finset.range M).image fun i : ℕ ↦ a + (i : ℝ) * x).binarySumComplexity = Nat.clog 2 M :=
  ⟨Finset.card_arithProg_real a hx, Finset.binarySumComplexity_arithProg hM a hx⟩

/-- For every `2 ≤ M`, there exists `A : Finset ℝ` of size `M` attaining `Nat.clog 2 M`. -/
theorem exists_finset_card_binarySumComplexity_eq_clog {M : ℕ} (hM : 2 ≤ M) :
    ∃ A : Finset ℝ, A.card = M ∧ A.binarySumComplexity = Nat.clog 2 M :=
  ⟨(Finset.range M).image fun i : ℕ ↦ (0 : ℝ) + (i : ℝ) * 1,
    binarySumComplexity_arithProg_eq_clog hM 0 one_ne_zero⟩

/-- Uniform-quantization feasibility `(α, Nat.clog 2 M * β)` from `IsFeasible pmOneSet α β`. -/
theorem isFeasible_arithProg_of_pmOne {M : ℕ} (hM : 2 ≤ M) (a : ℝ) {x : ℝ} (hx : x ≠ 0)
    {α β : ℝ} (h : IsFeasible pmOneSet α β) :
    IsFeasible (((Finset.range M).image fun i : ℕ ↦ a + (i : ℝ) * x : Finset ℝ) : Set ℝ)
      α ((Nat.clog 2 M : ℝ) * β) := by
  have hu := isFeasible_universal h ((Finset.range M).image fun i : ℕ ↦ a + (i : ℝ) * x)
  rwa [Finset.binarySumComplexity_arithProg hM a hx] at hu

/-! ### 6. Sets of highest complexity: generic sets and geometric progressions -/

/-- `Real.strictMonoCone M` is open and has strictly positive Lebesgue volume. -/
theorem volume_strictMonoCone_pos_and_isOpen (M : ℕ) :
    IsOpen (Real.strictMonoCone M) ∧ 0 < MeasureTheory.volume (Real.strictMonoCone M) :=
  ⟨Real.isOpen_strictMonoCone M, Real.volume_strictMonoCone_pos M⟩

/-- For `2 ≤ M`, almost every `v ∈ Real.strictMonoCone M` yields maximal complexity `M - 1`. -/
theorem measure_strictMonoCone_binarySumComplexity_ne_max_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    MeasureTheory.volume
      {v ∈ Real.strictMonoCone M | (Finset.univ.image v).binarySumComplexity ≠ M - 1} = 0 := by
  have heq : {v ∈ Real.strictMonoCone M | (Finset.univ.image v).binarySumComplexity ≠ M - 1} =
      {v ∈ Real.strictMonoCone M | (Finset.univ.image v).binarySumComplexity < M - 1} := by
    ext v; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hv
    have hcard : (Finset.univ.image v).card = M := by
      rw [Finset.card_image_of_injective _ (Real.mem_strictMonoCone_iff.mp hv).injective,
        Finset.card_univ, Fintype.card_fin]
    have hle : (Finset.univ.image v).binarySumComplexity ≤ (Finset.univ.image v).card - 1 :=
      Finset.binarySumComplexity_le_card_sub_one (by omega)
    rw [hcard] at hle; omega
  rw [heq]; exact Real.measure_strictMonoCone_binarySumComplexity_lt_eq_zero hM

/-- Hadamard determinant bound `|B.det| ≤ Real.zeroOneDetBound t` for `{0, 1}` matrices (`1 ≤ t`)
with an all-ones column. -/
theorem abs_det_le_zeroOneDetBound_allOnes {t : ℕ} (ht : 1 ≤ t) (B : Matrix (Fin t) (Fin t) ℝ)
    (hB01 : ∀ i j, B i j = 0 ∨ B i j = 1) (hj₀ : ∃ j₀, ∀ i, B i j₀ = 1) :
    |B.det| ≤ Real.zeroOneDetBound t :=
  Matrix.abs_det_le_zeroOneDetBound_of_allOnesCol ht B hB01 hj₀

/-- Geometric progressions (`2 ≤ M`, `a ≠ 0`, `Real.zeroOneDetBound (M - 1) + 1 ≤ r`) have
cardinality `M` and maximal complexity `M - 1`. -/
theorem binarySumComplexity_geomProg_large_ratio {M : ℕ} (hM : 2 ≤ M) {a r : ℝ} (ha : a ≠ 0)
    (hr : Real.zeroOneDetBound (M - 1) + 1 ≤ r) :
    (Finset.geomProgFinset a r M).card = M ∧
      (Finset.geomProgFinset a r M).binarySumComplexity = M - 1 := by
  have hr1 : 1 < r := by linarith [Real.one_le_zeroOneDetBound (M - 1)]
  exact ⟨Finset.card_geomProgFinset ha (by linarith) (by linarith) (by linarith) M,
    Finset.binarySumComplexity_geomProg_eq_of_ge hM ha hr⟩

/-- Existential large-ratio threshold for maximal geometric-progression complexity (`2 ≤ M`). -/
theorem exists_threshold_geomProg_max_complexity {M : ℕ} (hM : 2 ≤ M) {a : ℝ} (ha : a ≠ 0) :
    ∃ R > 1, ∀ r ≥ R, (Finset.geomProgFinset a r M).card = M ∧
      (Finset.geomProgFinset a r M).binarySumComplexity = M - 1 :=
  ⟨Real.zeroOneDetBound (M - 1) + 1, by linarith [Real.one_le_zeroOneDetBound (M - 1)],
    fun _ hr ↦ binarySumComplexity_geomProg_large_ratio hM ha hr⟩

/-- For `3 ≤ M` and `a ≠ 0`, at most finitely many ratios `r` fail to attain complexity `M - 1`. -/
theorem finite_geomProg_not_max_complexity {M : ℕ} (hM : 3 ≤ M) {a : ℝ} (ha : a ≠ 0) :
    {r : ℝ | r ∉ ({0, 1, -1} : Set ℝ) ∧
      (Finset.geomProgFinset a r M).binarySumComplexity ≠ M - 1}.Finite ∧
    {r : ℝ | (Finset.geomProgFinset a r M).binarySumComplexity ≠ M - 1}.Finite := by
  have hfin := Finset.finite_geomProg_binarySumComplexity_ne hM ha
  exact ⟨hfin.subset fun _ h ↦ h.2, hfin⟩

/-- For every `5 ≤ M`, there exist `M`-element geometric progressions (in particular with ratio
`Real.goldenRatio`) having binary-sum complexity `< M - 1`. -/
theorem exists_geomProg_submaximal_complexity {M : ℕ} (hM : 5 ≤ M) :
    ((Finset.geomProgFinset 1 Real.goldenRatio M).card = M ∧
      (Finset.geomProgFinset 1 Real.goldenRatio M).binarySumComplexity < M - 1) ∧
    ∃ a r : ℝ, a ≠ 0 ∧ 1 < r ∧ (Finset.geomProgFinset a r M).card = M ∧
      (Finset.geomProgFinset a r M).binarySumComplexity < M - 1 := by
  refine ⟨⟨Finset.card_geomProgFinset_goldenRatio M,
    Finset.binarySumComplexity_geomProg_goldenRatio_lt hM⟩, ?_⟩
  obtain ⟨A, hcard, ⟨a, r, ha, hr, rfl⟩, hlt⟩ := Finset.exists_geomProg_binarySumComplexity_lt hM
  exact ⟨a, r, ha, hr, hcard, hlt⟩

/-! ### 7. Connection to Sidon and almost-Sidon sets -/

/-- `{0, 1, 2} ⊆ ℝ` is almost-Sidon, but not Sidon. -/
theorem zero_one_two_almostSidon_not_sidon :
    Set.IsAlmostAddSidon ({0, 1, 2} : Set ℝ) ∧ ¬ Set.IsAddSidon ({0, 1, 2} : Set ℝ) :=
  ⟨Set.isAlmostAddSidon_zero_one_two_real, Set.not_isAddSidon_zero_one_two_real⟩

/-- `{0, 1, 3} ⊆ ℝ` is Sidon, and hence almost-Sidon. -/
theorem zero_one_three_sidon_and_almostSidon :
    Set.IsAddSidon ({0, 1, 3} : Set ℝ) ∧ Set.IsAlmostAddSidon ({0, 1, 3} : Set ℝ) :=
  ⟨Set.isAddSidon_zero_one_three_real, Set.isAddSidon_zero_one_three_real.isAlmostAddSidon⟩

/-- Every `A : Finset ℝ` of maximal complexity `A.card - 1` is an additive almost-Sidon set. -/
theorem isAlmostAddSidon_of_max_binarySumComplexity {A : Finset ℝ}
    (hmax : A.binarySumComplexity = A.card - 1) : Set.IsAlmostAddSidon (A : Set ℝ) := by
  have h1 : 1 ≤ A.binarySumComplexity := Finset.one_le_binarySumComplexity A
  exact Finset.isAlmostAddSidon_of_binarySumComplexity_eq_card_sub_one (by omega) hmax

/-- Infinitely many `M` admit almost-Sidon `A : Finset ℝ` of size `M` with
`A.binarySumComplexity ≤ 2 * Nat.clog 2 M`. -/
theorem infinite_card_almostAddSidon_low_complexity :
    {M : ℕ | ∃ A : Finset ℝ, A.card = M ∧ Set.IsAlmostAddSidon (A : Set ℝ) ∧
      A.binarySumComplexity ≤ 2 * Nat.clog 2 M}.Infinite := by
  let f : ℕ → ℕ := fun m ↦ 2 ^ (m + 3) - 1
  have hf_strict : StrictMono f := fun a b hab ↦ by
    have hlt : 2 ^ (a + 3) < 2 ^ (b + 3) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.add_lt_add_right hab 3)
    have hpos : 1 ≤ 2 ^ (a + 3) := Nat.one_le_pow _ _ (by decide)
    dsimp [f]; omega
  refine (Set.infinite_range_of_injective hf_strict.injective).mono ?_
  rintro M ⟨m, rfl⟩
  obtain ⟨A, hcard, hsid, hcomp⟩ :=
    Finset.exists_isAlmostAddSidon_binarySumComplexity_le_clog (m := m + 3) (by omega)
  exact ⟨A, hcard, hsid, by simpa [hcard] using hcomp⟩

/-! ### 8. Intended-domain non-vacuity witnesses -/

/-- Concrete end-to-end non-vacuity witness for `AccessProtocol.universalOfPmOne` on
`A = {1, 2, 3, 4}` and `w = ![1, 4, 2, 3]`, `x = ![2, -3, 5, 7]`, plus universal feasibility. -/
theorem witness_universal_protocol_four :
    let A : Finset ℝ := {1, 2, 3, 4}
    let Ppm : AccessProtocol pmOneSet 4 6 4 :=
      (trivialZeroOneProtocol 4).pmOneOfPair (by norm_num : (0 : ℝ) ≠ 1)
    let Pu := Ppm.universalOfPmOne A
    let w : Fin 4 → ℝ := ![1, 4, 2, 3]
    let x : Fin 4 → ℝ := ![2, -3, 5, 7]
    (∃ hw : w ∈ coeffVectors (A : Set ℝ) 4,
      Pu.IsSystematic ∧ Pu.HasLinearDecoding ∧ (Pu.query ⟨w, hw⟩).card ≤ 9 ∧
      Pu.decode ⟨w, hw⟩ (fun i ↦ Pu.encode x i.1) = 21) ∧
    IsUniversalFeasible 1 (fun B ↦ (B.binarySumComplexity : ℝ) * (1 / 2)) := by
  refine ⟨?_, isUniversalFeasible_of_pmOne
    ((isFeasible_pmOne_iff_pair (by norm_num : (0 : ℝ) ≠ 1)).mpr
      isSystematicFeasible_zeroOne_one_half.isFeasible)⟩
  let A : Finset ℝ := {1, 2, 3, 4}
  let Ppm : AccessProtocol pmOneSet 4 6 4 :=
    (trivialZeroOneProtocol 4).pmOneOfPair (by norm_num : (0 : ℝ) ≠ 1)
  let Pu := Ppm.universalOfPmOne A
  have hw : (![1, 4, 2, 3] : Fin 4 → ℝ) ∈ coeffVectors (A : Set ℝ) 4 := by
    rw [mem_coeffVectors]; intro j; fin_cases j <;> simp [A]
  have hq : (Pu.query ⟨![1, 4, 2, 3], hw⟩).card ≤ 9 := by
    have hc := Pu.card_query_le ⟨![1, 4, 2, 3], hw⟩
    have hA2 : A.binarySumComplexity = 2 := Finset.binarySumComplexity_one_two_three_four
    omega
  refine ⟨hw, ((isSystematic_trivialZeroOneProtocol 4).pmOneOfPair (by norm_num)).universalOfPmOne
    A, ((hasLinearDecoding_trivialZeroOneProtocol 4).pmOneOfPair (by norm_num)).universalOfPmOne A,
    hq, ?_⟩
  rw [Pu.correct ⟨![1, 4, 2, 3], hw⟩ ![2, -3, 5, 7]]
  norm_num [Fin.sum_univ_four]

end Papers.arxiv_2305_06101
