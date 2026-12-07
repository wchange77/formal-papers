module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Papers.arxiv_2506_06409.BinaryWater
public import Papers.arxiv_2506_06409.Defs
public import Papers.arxiv_2506_06409.SpikeReduction

/-!
# SimplexWater, Balanced SimplexWater, $Q$-ary Simplex Codes, and Binary Tilting

This module formalizes the binary Simplex code score function (Definition 2, `simplex`),
bridges it canonically to `TauCeti.simplexCode`, analyzes both the raw `SimplexWater` score
and its balanced (complement-doubled) repair establishing minimax optimality (repaired
Theorem 2, `ach`), formalizes the $q$-ary Simplex code (`apdx:qary`), and proves expected-score
monotonicity of binary tilting (`eq:tilt_binary`).

## Main declarations

- `dotDual`, `simplexCodeScore`, `natBitsZMod2`, `simplexScoreFin`,
  `finPowTwoEquivBitVec`, `finPowTwoSubOneEquivNonzeroBitVec`,
  `simplexScoreFin_eq_simplexCodeScore`:
  Definition 2 (`simplex`, `neurips_2025.tex:993-1004`) on both `Fin r → ZMod 2` and
  `Fin (2 ^ r)` × `Fin (2 ^ r - 1)` via `Nat.testBit`.
- `equivProjectivizationZMod2`, `card_simplexCodeScore_true`, `hammingDist_simplexCodeScore`,
  `hammingDist_simplexCodeScore_div_card`:
  canonical bijection with `Projectivization (ZMod 2) (Fin r → ZMod 2)` and constant-weight /
  Plotkin-attaining Hamming distance derived from `TauCeti.hammingNorm_eq_of_mem_simplexCode`.
- `worstCaseDetectionGap_simplexCodeScore`: exact worst-case detection gap
  $(1 - \lambda) \frac{2^r - 2}{2(2^r - 1)}$ of the raw binary Simplex score.
- `balancedSimplexScore`, `posDiffCount_balancedSimplexScore`,
  `negDiffCount_balancedSimplexScore`, `worstCaseDetectionGap_balancedSimplexScore`,
  `maxBinaryDetectionGap_balancedSimplex_eq`, `maxBinaryDetectionGap_balancedSimplex_half`:
  repaired Theorem 2 (`ach`), proving that complement-doubled SimplexWater attains the minimax
  optimal binary detection gap $\min(m / (4(m - 1)),\, 1 - \lambda)$ for every $m = 2^r \ge 2$
  and every $\lambda \in [1/2, 1]$.
- `qarySimplexScore`, `hammingNorm_qarySimplexScore`, `hammingDist_qarySimplexScore`:
  $q$-ary projective Simplex code (`apdx:qary`, `appendix.tex:1464-1483`) bridged to
  `TauCeti.simplexCode` with constant Hamming distance $q^{r - 1}$.
- `binaryTilt_nonneg`, `binaryTilt_sum_pos`, `normalizedBinaryTilt`,
  `binaryTilt_expectation_ge`: validity and expected-score monotonicity of binary tilting
  (`eq:tilt_binary`, `neurips_2025.tex:1027`).

## Source correspondence

- `neurips_2025.tex` Section 3 (`sec:binary`): Definition 2 (`simplex`, lines 993–1004),
  Theorem 2 (`ach`, lines 1010–1020), Equation (`eq:tilt_binary`, line 1027).
- `appendix.tex` Section B.3 (`apdx:proof_thm_2`, lines 380–398) and Appendix (`apdx:qary`,
  lines 1464–1483).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_06409/ErrataCounterexamples.lean`:
the raw binary Simplex code includes the all-zero codeword and therefore has worst-case gap
$(1 - \lambda)\frac{2^r - 2}{2(2^r - 1)}$; complement doubling (`balancedSimplexScore`)
restores minimax optimality across all $\lambda \in [1/2, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal
open TauCeti

/-! ### Coordinate dot-product dual functional and canonical projective bridge -/

section DotDual

variable {F : Type*} [Field F]

/-- Linear functional on `Fin r → F` given by the coordinate dot product with `x`. -/
def dotDual (r : ℕ) (x : Fin r → F) : Module.Dual F (Fin r → F) where
  toFun v := ∑ i : Fin r, x i * v i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

lemma dotDual_apply (r : ℕ) (x v : Fin r → F) :
    dotDual r x v = ∑ i : Fin r, x i * v i := rfl

lemma dotDual_zero (r : ℕ) : dotDual (F := F) r 0 = 0 := by
  ext v
  simp [dotDual_apply]

lemma dotDual_sub (r : ℕ) (x y : Fin r → F) :
    dotDual r (x - y) = dotDual r x - dotDual r y := by
  ext v
  simp [dotDual_apply, sub_mul, Finset.sum_sub_distrib]

lemma dotDual_injective (r : ℕ) : Function.Injective (dotDual (F := F) r) := by
  classical
  intro x y hxy
  funext i
  have hi := congrArg (fun φ : Module.Dual F (Fin r → F) ↦ φ (Pi.single i (1 : F))) hxy
  simpa [dotDual_apply, Pi.single_apply] using hi

lemma dotDual_eq_zero_iff (r : ℕ) {x : Fin r → F} : dotDual r x = 0 ↔ x = 0 := by
  rw [← dotDual_zero (F := F) r]
  exact (dotDual_injective (F := F) r).eq_iff

end DotDual

/-! ### Binary Simplex code (Definition 2) and canonical bridge to `TauCeti.simplexCode` -/

section BinarySimplex

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : a.val < 2 := a.val_lt
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with hv | hv
  · exact Or.inl ((ZMod.val_eq_zero a).mp hv)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_one])

private lemma zmod_two_eq_one_iff_ne_zero (a : ZMod 2) : a = 1 ↔ a ≠ 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

private lemma zmod_two_decide_ne_iff (a b : ZMod 2) :
    (decide (a = 1) ≠ decide (b = 1)) ↔ a - b = 1 := by
  have h01 : (0 : ZMod 2) - 1 = 1 := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by
      rw [one_add_one_eq_two]
      exact_mod_cast ZMod.natCast_self 2
    rw [zero_sub]
    exact (eq_neg_of_add_eq_zero_left h2).symm
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [h01]

private lemma zmod_two_unit_eq_one (a : (ZMod 2)ˣ) : (a : ZMod 2) = 1 :=
  (zmod_two_eq_one_iff_ne_zero (a : ZMod 2)).mpr a.ne_zero

/-- Binary Simplex code score function on `Fin r → ZMod 2` × `{v : Fin r → ZMod 2 // v ≠ 0}`
(Definition 2, `simplex`, `neurips_2025.tex:993-1004`). -/
def simplexCodeScore (r : ℕ) (x : Fin r → ZMod 2)
    (s : {v : Fin r → ZMod 2 // v ≠ 0}) : Bool :=
  decide (∑ i : Fin r, x i * s.1 i = 1)

lemma simplexCodeScore_def (r : ℕ) (x : Fin r → ZMod 2)
    (s : {v : Fin r → ZMod 2 // v ≠ 0}) :
    simplexCodeScore r x s = decide (∑ i : Fin r, x i * s.1 i = 1) := rfl

@[simp]
lemma simplexCodeScore_eq_true_iff (r : ℕ) (x : Fin r → ZMod 2)
    (s : {v : Fin r → ZMod 2 // v ≠ 0}) :
    simplexCodeScore r x s = true ↔ ∑ i : Fin r, x i * s.1 i = 1 := by
  simp [simplexCodeScore_def]

lemma simplexCodeScore_zero (r : ℕ) (s : {v : Fin r → ZMod 2 // v ≠ 0}) :
    simplexCodeScore r 0 s = false := by
  simp [simplexCodeScore_def]

/-- `r`-bit binary representation of a natural number `n` in `Fin r → ZMod 2` using
`Nat.testBit`. -/
def natBitsZMod2 (r n : ℕ) : Fin r → ZMod 2 :=
  fun i ↦ if n.testBit i.1 then 1 else 0

lemma natBitsZMod2_def (r n : ℕ) :
    natBitsZMod2 r n = fun i ↦ if n.testBit i.1 then 1 else 0 := rfl

lemma natBitsZMod2_zero (r : ℕ) : natBitsZMod2 r 0 = 0 := by
  funext i
  simp [natBitsZMod2_def]

private lemma eq_of_natBitsZMod2_eq {r a b : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (h : natBitsZMod2 r a = natBitsZMod2 r b) : a = b := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < r
  · have hi := congrFun h ⟨k, hk⟩
    simp only [natBitsZMod2_def] at hi
    cases h1 : a.testBit k <;> cases h2 : b.testBit k
    · rfl
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Binary Simplex code indexed directly by `Fin (2 ^ r)` and `Fin (2 ^ r - 1)` via binary
representations (`Nat.testBit`), matching Definition 2 (`neurips_2025.tex:993-1004`). -/
def simplexScoreFin (r : ℕ) (x : Fin (2 ^ r)) (s : Fin (2 ^ r - 1)) : Bool :=
  decide (∑ i : Fin r, natBitsZMod2 r x.1 i * natBitsZMod2 r (s.1 + 1) i = 1)

lemma simplexScoreFin_def (r : ℕ) (x : Fin (2 ^ r)) (s : Fin (2 ^ r - 1)) :
    simplexScoreFin r x s =
      decide (∑ i : Fin r, natBitsZMod2 r x.1 i * natBitsZMod2 r (s.1 + 1) i = 1) := rfl

/-- Cardinality of nonzero bit-vectors of length `r`: $|\mathbb{F}_2^r \setminus \{0\}| = 2^r - 1$.
-/
theorem card_nonzero_bitVec (r : ℕ) :
    Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} = 2 ^ r - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_subtype_eq]

/-- Bijection between `Fin (2 ^ r)` and `Fin r → ZMod 2` via `natBitsZMod2`. -/
noncomputable def finPowTwoEquivBitVec (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → ZMod 2) :=
  Equiv.ofBijective (fun x : Fin (2 ^ r) ↦ natBitsZMod2 r x.1) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ Fin.ext (eq_of_natBitsZMod2_eq x.2 y.2 hxy), ?_⟩
    simp [ZMod.card]

/-- Bijection between `Fin (2 ^ r - 1)` and `{v : Fin r → ZMod 2 // v ≠ 0}` via `s ↦ s + 1`
and `natBitsZMod2`. -/
noncomputable def finPowTwoSubOneEquivNonzeroBitVec (r : ℕ) :
    Fin (2 ^ r - 1) ≃ {v : Fin r → ZMod 2 // v ≠ 0} :=
  Equiv.ofBijective
    (fun s : Fin (2 ^ r - 1) ↦
      ⟨natBitsZMod2 r (s.1 + 1), by
        intro h0
        have hlt : s.1 + 1 < 2 ^ r := by omega
        have hpos : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
        have heq := eq_of_natBitsZMod2_eq hlt hpos (h0.trans (natBitsZMod2_zero r).symm)
        omega⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_fin, card_nonzero_bitVec]⟩
    intro s t hst
    have hval : natBitsZMod2 r (s.1 + 1) = natBitsZMod2 r (t.1 + 1) := congrArg Subtype.val hst
    have heq := eq_of_natBitsZMod2_eq (by omega : s.1 + 1 < 2 ^ r)
      (by omega : t.1 + 1 < 2 ^ r) hval
    exact Fin.ext (by omega)

/-- Exact equivalence between the `Fin (2 ^ r)` × `Fin (2 ^ r - 1)` bit-representation form
`simplexScoreFin` and the `ZMod 2` vector form `simplexCodeScore`. -/
theorem simplexScoreFin_eq_simplexCodeScore (r : ℕ) (x : Fin (2 ^ r)) (s : Fin (2 ^ r - 1)) :
    simplexScoreFin r x s =
      simplexCodeScore r (finPowTwoEquivBitVec r x) (finPowTwoSubOneEquivNonzeroBitVec r s) := rfl

/-- Nonemptiness of nonzero binary vectors of length `r ≥ 1`, scoped to this paper's namespace. -/
scoped instance instNonemptyNonzeroBitVec (r : ℕ) [NeZero r] :
    Nonempty {v : Fin r → ZMod 2 // v ≠ 0} :=
  ⟨⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)⟩⟩

/-- Canonical bijection between `{v : Fin r → ZMod 2 // v ≠ 0}` and
`Projectivization (ZMod 2) (Fin r → ZMod 2)`, since `ZMod 2` has unique nonzero scalar `1`. -/
noncomputable def equivProjectivizationZMod2 (r : ℕ) :
    {v : Fin r → ZMod 2 // v ≠ 0} ≃ Projectivization (ZMod 2) (Fin r → ZMod 2) where
  toFun s := Projectivization.mk (ZMod 2) s.1 s.2
  invFun p := ⟨p.rep, p.rep_ne_zero⟩
  left_inv s := by
    ext1
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) s.1 s.2
    have ha1 : (a : ZMod 2) = 1 := zmod_two_unit_eq_one a
    simpa [Units.smul_def, ha1] using ha.symm
  right_inv p := Projectivization.mk_rep p

lemma equivProjectivizationZMod2_rep (r : ℕ) (s : {v : Fin r → ZMod 2 // v ≠ 0}) :
    (equivProjectivizationZMod2 r s).rep = s.1 := by
  have h := (equivProjectivizationZMod2 r).left_inv s
  exact congrArg Subtype.val h

/-- Every codeword of `simplexCodeScore r` agrees with the canonical projective evaluation in
`TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2)` via `equivProjectivizationZMod2 r`. -/
theorem simplexCodeScore_eq_decide_projectiveEval (r : ℕ) (x : Fin r → ZMod 2)
    (s : {v : Fin r → ZMod 2 // v ≠ 0}) :
    simplexCodeScore r x s =
      decide (TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin r → ZMod 2) (dotDual r x)
        (equivProjectivizationZMod2 r s) = 1) := by
  rw [simplexCodeScore_def, TauCeti.projectiveEvalLinearMap_apply,
    equivProjectivizationZMod2_rep, dotDual_apply]

theorem projectiveEval_dotDual_mem_simplexCode (r : ℕ) (x : Fin r → ZMod 2) :
    TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin r → ZMod 2) (dotDual r x) ∈
      TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2) :=
  (TauCeti.mem_simplexCode (ZMod 2) (Fin r → ZMod 2)).mpr ⟨dotDual r x, rfl⟩

/-- Constant Hamming weight $2^{r - 1}$ of every nonzero binary Simplex codeword, derived from
`TauCeti.hammingNorm_eq_of_mem_simplexCode`. -/
theorem card_simplexCodeScore_true {r : ℕ} (hr : 1 ≤ r) {x : Fin r → ZMod 2} (hx : x ≠ 0) :
    (Finset.univ.filter fun s : {v : Fin r → ZMod 2 // v ≠ 0} ↦
      simplexCodeScore r x s = true).card = 2 ^ (r - 1) := by
  classical
  let _ : NeZero r := ⟨by omega⟩
  let _ : Fintype (Projectivization (ZMod 2) (Fin r → ZMod 2)) :=
    Fintype.ofEquiv _ (equivProjectivizationZMod2 r)
  set w := TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin r → ZMod 2) (dotDual r x)
  have hw_mem : w ∈ TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2) :=
    projectiveEval_dotDual_mem_simplexCode r x
  have hw_ne : w ≠ 0 := by
    intro h0
    exact hx ((dotDual_eq_zero_iff r).mp (TauCeti.projectiveEvalLinearMap_injective
      (by simpa [w] using h0)))
  have hnorm : hammingNorm w = 2 ^ (r - 1) := by
    have h := TauCeti.hammingNorm_eq_of_mem_simplexCode hw_mem hw_ne
    simpa [ZMod.card, Module.finrank_fin_fun] using h
  rw [← hnorm, hammingNorm]
  refine Finset.card_bij (fun s _ ↦ equivProjectivizationZMod2 r s) ?_ ?_ ?_
  · intro s hs
    have htrue := (Finset.mem_filter.mp hs).2
    rw [simplexCodeScore_eq_decide_projectiveEval, decide_eq_true_eq,
      zmod_two_eq_one_iff_ne_zero] at htrue
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
  · intro s₁ _ s₂ _ h
    exact (equivProjectivizationZMod2 r).injective h
  · intro p hp
    refine ⟨(equivProjectivizationZMod2 r).symm p, ?_,
      (equivProjectivizationZMod2 r).apply_symm_apply p⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [simplexCodeScore_eq_decide_projectiveEval, (equivProjectivizationZMod2 r).apply_symm_apply,
      decide_eq_true_eq, zmod_two_eq_one_iff_ne_zero]
    exact (Finset.mem_filter.mp hp).2

/-- Constant pairwise Hamming distance $2^{r - 1}$ of the binary Simplex code (`r ≥ 1`). -/
theorem hammingDist_simplexCodeScore {r : ℕ} (hr : 1 ≤ r) {x y : Fin r → ZMod 2} (hxy : x ≠ y) :
    hammingDist (simplexCodeScore r x) (simplexCodeScore r y) = 2 ^ (r - 1) := by
  rw [← card_simplexCodeScore_true hr (sub_ne_zero.mpr hxy), hammingDist]
  congr 1
  ext s
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, simplexCodeScore_def, decide_eq_true_eq]
  have hsub : ∑ i : Fin r, (x - y) i * s.1 i =
      (∑ i : Fin r, x i * s.1 i) - (∑ i : Fin r, y i * s.1 i) := by
    simp [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  exact zmod_two_decide_ne_iff _ _

/-- Constant pairwise Hamming distance $2^{r - 1}$ of `simplexScoreFin r` on `Fin (2 ^ r)`. -/
theorem hammingDist_simplexScoreFin {r : ℕ} (hr : 1 ≤ r) {x y : Fin (2 ^ r)} (hxy : x ≠ y) :
    hammingDist (simplexScoreFin r x) (simplexScoreFin r y) = 2 ^ (r - 1) := by
  have hxy' : finPowTwoEquivBitVec r x ≠ finPowTwoEquivBitVec r y :=
    (finPowTwoEquivBitVec r).injective.ne hxy
  rw [← hammingDist_simplexCodeScore hr hxy', hammingDist, hammingDist]
  refine Finset.card_bij (fun s _ ↦ finPowTwoSubOneEquivNonzeroBitVec r s) ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
  · intro s₁ _ s₂ _ h
    exact (finPowTwoSubOneEquivNonzeroBitVec r).injective h
  · intro t ht
    refine ⟨(finPowTwoSubOneEquivNonzeroBitVec r).symm t, ?_,
      (finPowTwoSubOneEquivNonzeroBitVec r).apply_symm_apply t⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [simplexScoreFin_eq_simplexCodeScore] using (Finset.mem_filter.mp ht).2

/-- The binary Simplex code attains the normalized Plotkin Hamming-distance bound
$\frac{2^r}{2(2^r - 1)}$ (`appendix.tex:389`). -/
theorem hammingDist_simplexCodeScore_div_card {r : ℕ} (hr : 1 ≤ r)
    {x y : Fin r → ZMod 2} (hxy : x ≠ y) :
    (hammingDist (simplexCodeScore r x) (simplexCodeScore r y) : ℝ) /
        Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} =
      (2 ^ r : ℝ) / (2 * ((2 ^ r : ℝ) - 1)) := by
  rw [hammingDist_simplexCodeScore hr hxy, card_nonzero_bitVec]
  have hpow : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hcast_sub : ((2 ^ r - 1 : ℕ) : ℝ) = (2 ^ r : ℝ) - 1 := by
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h2r : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have hden : (2 ^ r : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (2 ^ r : ℝ) := by
      have : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      exact_mod_cast this
    linarith
  rw [hcast_sub, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linarith

/-! ### Exact detection gap of the raw binary Simplex score -/

lemma posDiffCount_simplexCodeScore_zero_left (r : ℕ) (y : Fin r → ZMod 2) :
    posDiffCount (simplexCodeScore r) 0 y = 0 := by
  rw [posDiffCount_def]
  simp [simplexCodeScore_zero]

lemma negDiffCount_simplexCodeScore_zero_left {r : ℕ} (hr : 1 ≤ r)
    {y : Fin r → ZMod 2} (hy : y ≠ 0) :
    negDiffCount (simplexCodeScore r) 0 y = 2 ^ (r - 1) := by
  rw [negDiffCount_def, ← card_simplexCodeScore_true hr hy]
  congr 1
  ext s
  simp [simplexCodeScore_zero]

lemma posDiffCount_eq_negDiffCount_simplexCodeScore {r : ℕ} (hr : 1 ≤ r)
    {x y : Fin r → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0) :
    posDiffCount (simplexCodeScore r) x y = negDiffCount (simplexCodeScore r) x y := by
  classical
  have hsplit (u v : Fin r → ZMod 2) :
      (Finset.univ.filter fun s : {w : Fin r → ZMod 2 // w ≠ 0} ↦
        simplexCodeScore r u s = true).card =
      (Finset.univ.filter fun s : {w : Fin r → ZMod 2 // w ≠ 0} ↦
        simplexCodeScore r u s = true ∧ simplexCodeScore r v s = true).card +
      posDiffCount (simplexCodeScore r) u v := by
    rw [posDiffCount_def]
    have hdisj :
        Disjoint
          (Finset.univ.filter fun s ↦
            simplexCodeScore r u s = true ∧ simplexCodeScore r v s = true)
          (Finset.univ.filter fun s ↦
            simplexCodeScore r u s = true ∧ simplexCodeScore r v s = false) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1 := (Finset.mem_filter.mp hs1).2.2
      have h2 := (Finset.mem_filter.mp hs2).2.2
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases simplexCodeScore r u s <;> cases simplexCodeScore r v s <;> simp
  have h1 := hsplit x y
  have h2 := hsplit y x
  rw [card_simplexCodeScore_true hr hx] at h1
  rw [card_simplexCodeScore_true hr hy, posDiffCount_swap] at h2
  have hcomm :
      (Finset.univ.filter fun s : {w : Fin r → ZMod 2 // w ≠ 0} ↦
        simplexCodeScore r x s = true ∧ simplexCodeScore r y s = true).card =
      (Finset.univ.filter fun s : {w : Fin r → ZMod 2 // w ≠ 0} ↦
        simplexCodeScore r y s = true ∧ simplexCodeScore r x s = true).card := by
    congr 1
    ext s
    simp [and_comm]
  omega

/-- Exact worst-case detection gap of the raw binary Simplex score `simplexCodeScore r`
(`r ≥ 1`, $\lambda \in [1/2, 1]$): attained at any spike distribution $p^{\lambda}_{0, y}$
($y \neq 0$) with value $(1 - \lambda) \frac{2^r - 2}{2(2^r - 1)}$. -/
theorem worstCaseDetectionGap_simplexCodeScore (r : ℕ) [NeZero r] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    worstCaseDetectionGap (boolScore (simplexCodeScore r)) lam =
      (1 - lam) * ((2 ^ r : ℝ) - 2) / (2 * ((2 ^ r : ℝ) - 1)) := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h2r_ge2 : (2 : ℝ) ≤ (2 ^ r : ℝ) := by
    have : 2 ≤ 2 ^ r := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    exact_mod_cast this
  have hM_sub_pos : (0 : ℝ) < (2 ^ r : ℝ) - 1 := by linarith
  have hk_cast : (Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} : ℝ) = (2 ^ r : ℝ) - 1 := by
    rw [card_nonzero_bitVec, Nat.cast_sub (Nat.one_le_pow r 2 (by norm_num)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hhalf_pow : ((2 ^ (r - 1) : ℕ) : ℝ) = (2 ^ r : ℝ) / 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h2r : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    linarith
  have htarget_def :
      (1 - lam) * (1 + ((0 : ℝ) - (2 ^ r : ℝ) / 2) / ((2 ^ r : ℝ) - 1)) =
        (1 - lam) * ((2 ^ r : ℝ) - 2) / (2 * ((2 ^ r : ℝ) - 1)) := by
    field_simp
    ring
  apply le_antisymm
  · obtain ⟨⟨y, hy⟩⟩ := instNonemptyNonzeroBitVec r
    have hle := worstCaseDetectionGap_binary_le (simplexCodeScore r) hlo hhi hy.symm
    rw [posDiffCount_simplexCodeScore_zero_left, negDiffCount_simplexCodeScore_zero_left hr hy,
      binaryPairGap_def, hk_cast, Nat.cast_zero, hhalf_pow] at hle
    exact hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans htarget_def.le))
  · rw [le_worstCaseDetectionGap_binary_iff (simplexCodeScore r) hlo hhi]
    intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y ≠ 0 := hxy.symm
      rw [posDiffCount_simplexCodeScore_zero_left, negDiffCount_simplexCodeScore_zero_left hr hy0,
        binaryPairGap_def, hk_cast, Nat.cast_zero, hhalf_pow, htarget_def]
      refine le_min ?_ (le_min ?_ le_rfl)
      · have hE1 : ((1 - lam) * 0 + lam * ((2 ^ r : ℝ) / 2)) / ((2 ^ r : ℝ) - 1) =
            (lam * (2 ^ r : ℝ)) / (2 * ((2 ^ r : ℝ) - 1)) := by field_simp; ring
        rw [hE1]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      · have hE2 : lam * (1 - (0 - (2 ^ r : ℝ) / 2) / ((2 ^ r : ℝ) - 1)) =
            (lam * (3 * (2 ^ r : ℝ) - 2)) / (2 * ((2 ^ r : ℝ) - 1)) := by
          field_simp; ring
        rw [hE2]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · by_cases hy0 : y = 0
      · subst hy0
        rw [posDiffCount_swap (simplexCodeScore r) 0 x,
          negDiffCount_swap (simplexCodeScore r) 0 x,
          posDiffCount_simplexCodeScore_zero_left,
          negDiffCount_simplexCodeScore_zero_left hr hx0, binaryPairGap_def, hk_cast,
          Nat.cast_zero, hhalf_pow]
        refine le_min ?_ (le_min ?_ ?_)
        · have hE1 : ((1 - lam) * ((2 ^ r : ℝ) / 2) + lam * 0) / ((2 ^ r : ℝ) - 1) =
              ((1 - lam) * (2 ^ r : ℝ)) / (2 * ((2 ^ r : ℝ) - 1)) := by field_simp; ring
          rw [hE1]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        · have hE2 : lam * (1 - ((2 ^ r : ℝ) / 2 - 0) / ((2 ^ r : ℝ) - 1)) =
              (lam * ((2 ^ r : ℝ) - 2)) / (2 * ((2 ^ r : ℝ) - 1)) := by
            field_simp; ring
          rw [hE2]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        · have hE3 : (1 - lam) * (1 + ((2 ^ r : ℝ) / 2 - 0) / ((2 ^ r : ℝ) - 1)) =
              ((1 - lam) * (3 * (2 ^ r : ℝ) - 2)) / (2 * ((2 ^ r : ℝ) - 1)) := by
            field_simp; ring
          rw [hE3]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      · rw [← detectionGapAt_spike_binary (simplexCodeScore r) hxy (by linarith) hhi,
          detectionGapAt_spike_binary_of_balanced (simplexCodeScore r) hxy
            (posDiffCount_eq_negDiffCount_simplexCodeScore hr hx0 hy0) hlo hhi,
          hammingDist_simplexCodeScore hr hxy, hk_cast, hhalf_pow]
        refine le_min ?_ ?_
        · have hfrac : (2 ^ r : ℝ) / 2 / (2 * ((2 ^ r : ℝ) - 1)) =
              ((2 ^ r : ℝ) / 2) / (2 * ((2 ^ r : ℝ) - 1)) := rfl
          rw [hfrac]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        · rw [div_le_iff₀ (by positivity)]
          nlinarith

end BinarySimplex

/-! ### Balanced (complement-doubled) SimplexWater and repaired Theorem 2 (`ach`) -/

section BalancedSimplex

/-- Complement-doubled (balanced) binary Simplex score function on
`{v : Fin r → ZMod 2 // v ≠ 0} × Bool` of blocklength $k = 2(2^r - 1)$, repairing the
all-zero codeword asymmetry of `simplexCodeScore`. -/
def balancedSimplexScore (r : ℕ) (x : Fin r → ZMod 2)
    (sb : {v : Fin r → ZMod 2 // v ≠ 0} × Bool) : Bool :=
  xor (simplexCodeScore r x sb.1) sb.2

lemma balancedSimplexScore_def (r : ℕ) (x : Fin r → ZMod 2)
    (sb : {v : Fin r → ZMod 2 // v ≠ 0} × Bool) :
    balancedSimplexScore r x sb = xor (simplexCodeScore r x sb.1) sb.2 := rfl

/-- For any binary codebook `f`, complement-doubling equalizes `posDiffCount` and `negDiffCount`
to `hammingDist (f i) (f j)` on every pair `(i, j)`. -/
private lemma posDiffCount_xor_prod {ι κ : Type*} [Fintype κ] (f : ι → κ → Bool) (i j : ι) :
    posDiffCount (fun x (sb : κ × Bool) ↦ xor (f x sb.1) sb.2) i j = hammingDist (f i) (f j) := by
  rw [posDiffCount_def, Finset.card_filter, Fintype.sum_prod_type, hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_bool]
  cases f i s <;> cases f j s <;> rfl

private lemma negDiffCount_xor_prod {ι κ : Type*} [Fintype κ] (f : ι → κ → Bool) (i j : ι) :
    negDiffCount (fun x (sb : κ × Bool) ↦ xor (f x sb.1) sb.2) i j = hammingDist (f i) (f j) := by
  rw [← posDiffCount_swap, posDiffCount_xor_prod, hammingDist_comm]

theorem posDiffCount_balancedSimplexScore {r : ℕ} (hr : 1 ≤ r)
    {x y : Fin r → ZMod 2} (hxy : x ≠ y) :
    posDiffCount (balancedSimplexScore r) x y = 2 ^ (r - 1) := by
  change posDiffCount (fun u (sb : {v : Fin r → ZMod 2 // v ≠ 0} × Bool) ↦
    xor (simplexCodeScore r u sb.1) sb.2) x y = 2 ^ (r - 1)
  rw [posDiffCount_xor_prod, hammingDist_simplexCodeScore hr hxy]

theorem negDiffCount_balancedSimplexScore {r : ℕ} (hr : 1 ≤ r)
    {x y : Fin r → ZMod 2} (hxy : x ≠ y) :
    negDiffCount (balancedSimplexScore r) x y = 2 ^ (r - 1) := by
  change negDiffCount (fun u (sb : {v : Fin r → ZMod 2 // v ≠ 0} × Bool) ↦
    xor (simplexCodeScore r u sb.1) sb.2) x y = 2 ^ (r - 1)
  rw [negDiffCount_xor_prod, hammingDist_simplexCodeScore hr hxy]

/-- **Repaired Theorem 2** (`ach`, `neurips_2025.tex:1010-1020`): for every $r \ge 1$ and every
$\lambda \in [1/2, 1]$, `balancedSimplexScore r` attains the worst-case detection gap
$\min\!\left(\frac{2^r}{4(2^r - 1)},\, 1 - \lambda\right)$. -/
theorem worstCaseDetectionGap_balancedSimplexScore (r : ℕ) [NeZero r] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    worstCaseDetectionGap (boolScore (balancedSimplexScore r)) lam =
      min ((2 ^ r : ℝ) / (4 * ((2 ^ r : ℝ) - 1))) (1 - lam) := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hpair : ∀ (x y : Fin r → ZMod 2) (hxy : x ≠ y),
      detectionGapAt (boolScore (balancedSimplexScore r))
        (spikeDist x y hxy lam (by linarith) hhi) =
      min ((2 ^ r : ℝ) / (4 * ((2 ^ r : ℝ) - 1))) (1 - lam) := by
    intro x y hxy
    have hbal : posDiffCount (balancedSimplexScore r) x y =
        negDiffCount (balancedSimplexScore r) x y := by
      rw [posDiffCount_balancedSimplexScore hr hxy, negDiffCount_balancedSimplexScore hr hxy]
    rw [detectionGapAt_spike_binary_of_balanced (balancedSimplexScore r) hxy hbal hlo hhi]
    congr 1
    have hd : hammingDist (balancedSimplexScore r x) (balancedSimplexScore r y) = 2 ^ r := by
      rw [← posDiffCount_add_negDiffCount_eq_hammingDist,
        posDiffCount_balancedSimplexScore hr hxy, negDiffCount_balancedSimplexScore hr hxy,
        ← two_mul, ← pow_succ', Nat.sub_add_cancel hr]
    have hcard : Fintype.card ({v : Fin r → ZMod 2 // v ≠ 0} × Bool) = (2 ^ r - 1) * 2 := by
      rw [Fintype.card_prod, card_nonzero_bitVec, Fintype.card_bool]
    have hcardR : (Fintype.card ({v : Fin r → ZMod 2 // v ≠ 0} × Bool) : ℝ) =
        ((2 ^ r : ℝ) - 1) * 2 := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow r 2 (by norm_num)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hden : (2 ^ r : ℝ) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ r := calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      have : (2 : ℝ) ≤ (2 ^ r : ℝ) := by exact_mod_cast this
      linarith
    rw [hd, hcardR, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  apply le_antisymm
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne (Fin r → ZMod 2)
    rw [← hpair x y hxy]
    exact worstCaseDetectionGap_le _ (spikeDist_mem_lowEntropySet x y hxy hlo hhi)
  · rw [le_worstCaseDetectionGap_iff _ hlo hhi]
    intro x y hxy
    rw [hpair x y hxy]

/-- **Minimax optimality of Balanced SimplexWater** (combining repaired Theorems 1 and 2):
for every $r \ge 1$ and $\lambda \in [1/2, 1]$, the exact minimax binary detection gap for
$m = 2^r$ and $k = 2(2^r - 1)$ equals $\min\!\left(\frac{2^r}{4(2^r - 1)},\, 1 - \lambda\right)$
and is attained by `balancedSimplexScore r`. -/
theorem maxBinaryDetectionGap_balancedSimplex_eq (r : ℕ) [NeZero r] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    maxBinaryDetectionGap (Fin r → ZMod 2) ({v : Fin r → ZMod 2 // v ≠ 0} × Bool) lam =
      min ((2 ^ r : ℝ) / (4 * ((2 ^ r : ℝ) - 1))) (1 - lam) := by
  apply le_antisymm
  · have h := maxBinaryDetectionGap_le (ι := Fin r → ZMod 2)
      (κ := {v : Fin r → ZMod 2 // v ≠ 0} × Bool) hlo hhi
    simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using h
  · rw [← worstCaseDetectionGap_balancedSimplexScore r hlo hhi]
    exact worstCaseDetectionGap_le_maxBinaryDetectionGap (balancedSimplexScore r) lam

/-- At $\lambda = 1/2$, `balancedSimplexScore r` ($r \ge 1$) attains the exact Plotkin bound
$\frac{2^r (1 - 1/2)}{2(2^r - 1)}$. -/
theorem maxBinaryDetectionGap_balancedSimplex_half (r : ℕ) [NeZero r] :
    maxBinaryDetectionGap (Fin r → ZMod 2) ({v : Fin r → ZMod 2 // v ≠ 0} × Bool) (1 / 2) =
      (2 ^ r : ℝ) * (1 - 1 / 2) / (2 * ((2 ^ r : ℝ) - 1)) := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h2r_ge2 : (2 : ℝ) ≤ (2 ^ r : ℝ) := by
    have : 2 ≤ 2 ^ r := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    exact_mod_cast this
  have hden : (0 : ℝ) < (2 ^ r : ℝ) - 1 := by linarith
  rw [maxBinaryDetectionGap_balancedSimplex_eq r (by norm_num) (by norm_num)]
  have hle : (2 ^ r : ℝ) / (4 * ((2 ^ r : ℝ) - 1)) ≤ 1 - 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [min_eq_left hle]
  field_simp
  ring

end BalancedSimplex

/-! ### $Q$-ary projective Simplex code (`apdx:qary`, `appendix.tex:1464-1483`) -/

section QarySimplex

/-- $q$-ary projective Simplex score function (`apdx:qary`, `appendix.tex:1464-1483`),
realized as canonical projective evaluation in `TauCeti.simplexCode (ZMod q) (Fin r → ZMod q)`
(matching Roth (2006) of length $(q^r - 1)/(q - 1)$; note that `appendix.tex:1470-1474` writes
the $(q - 1)$-fold un-quotiented dot-product table on `[1 : q^r - 1]`). -/
noncomputable def qarySimplexScore (q r : ℕ) [Fact (Nat.Prime q)]
    (x : Fin r → ZMod q) (s : Projectivization (ZMod q) (Fin r → ZMod q)) : ZMod q :=
  TauCeti.projectiveEvalLinearMap (ZMod q) (Fin r → ZMod q) (dotDual r x) s

lemma qarySimplexScore_def (q r : ℕ) [Fact (Nat.Prime q)]
    (x : Fin r → ZMod q) (s : Projectivization (ZMod q) (Fin r → ZMod q)) :
    qarySimplexScore q r x s =
      TauCeti.projectiveEvalLinearMap (ZMod q) (Fin r → ZMod q) (dotDual r x) s := rfl

theorem qarySimplexScore_mem_simplexCode (q r : ℕ) [Fact (Nat.Prime q)] (x : Fin r → ZMod q) :
    qarySimplexScore q r x ∈ TauCeti.simplexCode (ZMod q) (Fin r → ZMod q) :=
  (TauCeti.mem_simplexCode (ZMod q) (Fin r → ZMod q)).mpr ⟨dotDual r x, rfl⟩

theorem qarySimplexScore_sub (q r : ℕ) [Fact (Nat.Prime q)] (x y : Fin r → ZMod q) :
    qarySimplexScore q r x - qarySimplexScore q r y = qarySimplexScore q r (x - y) := by
  ext s
  simp [qarySimplexScore_def, dotDual_sub]

theorem qarySimplexScore_injective (q r : ℕ) [Fact (Nat.Prime q)] :
    Function.Injective (qarySimplexScore q r) := by
  intro x y hxy
  exact dotDual_injective r (TauCeti.projectiveEvalLinearMap_injective hxy)

/-- Every nonzero codeword of `qarySimplexScore q r` ($r \ge 1$) has constant Hamming weight
$q^{r - 1}$, directly from `TauCeti.hammingNorm_eq_of_mem_simplexCode`. -/
theorem hammingNorm_qarySimplexScore (q r : ℕ) [Fact (Nat.Prime q)] [NeZero r]
    [Fintype (Projectivization (ZMod q) (Fin r → ZMod q))]
    {x : Fin r → ZMod q} (hx : x ≠ 0) :
    hammingNorm (qarySimplexScore q r x) = q ^ (r - 1) := by
  have hx' : qarySimplexScore q r x ≠ 0 := by
    intro h0
    have hzero : qarySimplexScore q r 0 = 0 := by
      ext s
      simp [qarySimplexScore_def, dotDual_zero]
    exact hx (qarySimplexScore_injective q r (h0.trans hzero.symm))
  have h := TauCeti.hammingNorm_eq_of_mem_simplexCode (qarySimplexScore_mem_simplexCode q r x) hx'
  simpa [ZMod.card, Module.finrank_fin_fun] using h

/-- Distinct codewords of `qarySimplexScore q r` ($r \ge 1$) have constant Hamming distance
$q^{r - 1}$. -/
theorem hammingDist_qarySimplexScore (q r : ℕ) [Fact (Nat.Prime q)] [NeZero r]
    [Fintype (Projectivization (ZMod q) (Fin r → ZMod q))]
    {x y : Fin r → ZMod q} (hxy : x ≠ y) :
    hammingDist (qarySimplexScore q r x) (qarySimplexScore q r y) = q ^ (r - 1) := by
  rw [hammingDist_eq_hammingNorm_sub, qarySimplexScore_sub]
  exact hammingNorm_qarySimplexScore q r (sub_ne_zero.mpr hxy)

end QarySimplex

/-! ### Binary tilting validity and expected-score monotonicity (`eq:tilt_binary`) -/

section BinaryTilt

variable {ι κ : Type*}

lemma binaryTilt_nonneg {p : ι → ℝ} (hp0 : ∀ x, 0 ≤ p x) (f : ι → κ → Bool) (s : κ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : ι) :
    0 ≤ binaryTilt p f s δ x := by
  rw [binaryTilt_apply]
  refine mul_nonneg (hp0 x) ?_
  cases f x s <;> simp <;> linarith

variable [Fintype ι]

/-- Normalized tilted distribution for binary tilting (`eq:tilt_binary`,
`neurips_2025.tex:1027`). -/
noncomputable def normalizedBinaryTilt (p : ι → ℝ) (f : ι → κ → Bool) (s : κ) (δ : ℝ) (x : ι) :
    ℝ :=
  binaryTilt p f s δ x / ∑ y : ι, binaryTilt p f s δ y

lemma normalizedBinaryTilt_def (p : ι → ℝ) (f : ι → κ → Bool) (s : κ) (δ : ℝ) (x : ι) :
    normalizedBinaryTilt p f s δ x =
      binaryTilt p f s δ x / ∑ y : ι, binaryTilt p f s δ y := rfl

lemma binaryTilt_sum_pos {p : ι → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : ι, p x = 1)
    (f : ι → κ → Bool) (s : κ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 < ∑ x : ι, binaryTilt p f s δ x := by
  have hge : 1 - δ ≤ ∑ x : ι, binaryTilt p f s δ x := by
    calc 1 - δ = (1 - δ) * ∑ x : ι, p x := by rw [hp1, mul_one]
      _ = ∑ x : ι, p x * (1 - δ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x : ι, binaryTilt p f s δ x := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [binaryTilt_apply]
          refine mul_le_mul_of_nonneg_left ?_ (hp0 x)
          cases f x s <;> simp
          linarith
  linarith

lemma normalizedBinaryTilt_nonneg {p : ι → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : ι, p x = 1)
    (f : ι → κ → Bool) (s : κ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : ι) :
    0 ≤ normalizedBinaryTilt p f s δ x :=
  div_nonneg (binaryTilt_nonneg hp0 f s hδ0 hδ1 x) (binaryTilt_sum_pos hp0 hp1 f s hδ0 hδ1).le

lemma sum_normalizedBinaryTilt_eq_one {p : ι → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : ι, p x = 1)
    (f : ι → κ → Bool) (s : κ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑ x : ι, normalizedBinaryTilt p f s δ x = 1 := by
  simp only [normalizedBinaryTilt_def, ← Finset.sum_div]
  exact div_self (binaryTilt_sum_pos hp0 hp1 f s hδ0 hδ1).ne'

/-- Expected-score monotonicity of binary tilting (`eq:tilt_binary`, `neurips_2025.tex:1027`):
for any valid distribution `p` and tilt parameter $\delta \in [0, 1)$, the normalized binary
tilting increases expected score by $\frac{2 \delta p_1 (1 - p_1)}{Z} \ge 0$. -/
theorem binaryTilt_expectation_ge {p : ι → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : ι, p x = 1)
    (f : ι → κ → Bool) (s : κ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑ x : ι, p x * boolScore f x s ≤
      ∑ x : ι, normalizedBinaryTilt p f s δ x * boolScore f x s := by
  set p₁ : ℝ := ∑ x : ι, p x * boolScore f x s
  set Z : ℝ := ∑ x : ι, binaryTilt p f s δ x
  have hZ_pos : 0 < Z := binaryTilt_sum_pos hp0 hp1 f s hδ0 hδ1
  have hp₁_nonneg : 0 ≤ p₁ :=
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hp0 x) (by cases h : f x s <;> simp [boolScore_apply, h])
  have hp₁_le_one : p₁ ≤ 1 := by
    calc p₁ ≤ ∑ x : ι, p x := Finset.sum_le_sum fun x _ ↦ by
            cases h : f x s <;> simp [boolScore_apply, h, hp0 x]
      _ = 1 := hp1
  have hZ_eq : Z = 1 + δ * (2 * p₁ - 1) := by
    have hterm : ∀ x : ι, binaryTilt p f s δ x =
        (1 - δ) * p x + (2 * δ) * (p x * boolScore f x s) := by
      intro x
      rw [binaryTilt_apply, boolScore_apply]
      cases f x s <;> simp <;> ring
    simp only [Z]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp1]
    change (1 - δ) * 1 + 2 * δ * p₁ = 1 + δ * (2 * p₁ - 1)
    ring
  have hnum : ∑ x : ι, binaryTilt p f s δ x * boolScore f x s = (1 + δ) * p₁ := by
    have hterm : ∀ x : ι, binaryTilt p f s δ x * boolScore f x s =
        (1 + δ) * (p x * boolScore f x s) := by
      intro x
      rw [binaryTilt_apply, boolScore_apply]
      cases f x s <;> simp
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  have hrhs : ∑ x : ι, normalizedBinaryTilt p f s δ x * boolScore f x s = (1 + δ) * p₁ / Z := by
    simp only [normalizedBinaryTilt_def, div_mul_eq_mul_div, ← Finset.sum_div, hnum]
    rfl
  rw [hrhs, le_div_iff₀ hZ_pos, hZ_eq]
  have hdiff : (1 + δ) * p₁ - p₁ * (1 + δ * (2 * p₁ - 1)) = 2 * δ * p₁ * (1 - p₁) := by ring
  have hnonneg : 0 ≤ 2 * δ * p₁ * (1 - p₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ0) hp₁_nonneg) (sub_nonneg.mpr hp₁_le_one)
  linarith

end BinaryTilt

end Papers.arxiv_2506_06409
