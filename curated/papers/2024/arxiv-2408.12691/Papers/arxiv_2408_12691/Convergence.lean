module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooya Ashtari, Pourya Behmandpoor, Fateme
   Nateghi Haredasht, Jonathan H. Chen, Panagiotis Patrinos, Sabine Van Huffel,
   "Quantization-aware Matrix Factorization for Low Bit Rate Image Compression",
   arXiv:2408.12691 (v2), https://arxiv.org/abs/2408.12691, DOI:
   https://doi.org/10.1016/j.ins.2025.122646. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12691.Monotonicity
public import Papers.arxiv_2408_12691.SurrogatePALM

import Mathlib.Data.Finset.Card

/-!
# Convergence of Block Coordinate Descent for QMF

Boundedness, finite-step stabilization, convergence to locally optimal and critical points for the
block coordinate descent (BCD) algorithm (`Algorithm 1`), surrogate-PALM connection, intended-domain
instantiation, and partial-gradient Lipschitz counterexample for
*Quantization-aware Matrix Factorization for Low Bit Rate Image Compression* (`arXiv:2408.12691v2`).

## Main declarations

- `bcdIter_surrogateObj_eq`, `qmfSurrogateObj_bcdIter_antitone`: surrogate objective evaluation and
  monotonicity along BCD iterates.
- `residualMat_rankOne`, `isPALMSequence_const_of_bcdFixedPoint`: rank-1 residual simplification
  and stationary PALM embedding of feasible BCD fixed points.
- `IsQMFLocalMin`, `isQMFLocalMin_of_isFeasibleFactor`: local optimality predicate for the QMF
  optimization problem and strict local optimality of feasible integer factor pairs.
- `bcdIter_bounded`, `bcdIter_eventually_const`, `thm_convergence`: boundedness, finite-step
  stabilization, metric convergence, local QMF optimality, and surrogate stationarity of BCD
  iterates (`Theorem 2`).
- `qmf_intended_domain_witness`: concrete non-vacuous instantiation of `[-16, 15]` quantization,
  BCD monotonicity, convergence, and reshaping equivalences.
- `qmf_surrogate_palm_witness`: concrete non-vacuous instantiation of Proposition 1 regularity/KL
  properties and Proposition 2 PALM convergence on `[-16, 15]`.
- `errata_partialGrad_lipschitz_factor_two_counterexample`: compiling counterexample demonstrating
  the missing factor of `2` in the partial-gradient Lipschitz modulus of `Proposition 1(2)`.

## Source correspondence

- `sections/method.tex` (`sec:qmf`, `eq:qmf_problem`, `alg:bcd_for_qmf`, `sec:bcd`,
  `thm:convergence`).
- `sections/experiments.tex` (`sec:setup`, default factor bounds `[-16, 15]`).
- `sections/appendix.tex` (`app:convergence_proof`, `eq:qmf_surrogate`, `eq:palm_updates`,
  `prop:assumptions`, `prop:convergence`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_12691

open Filter Set Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius

section SurrogateAndPALMBridge

/-- On feasible iterates `k ≥ 1`, the extended-real surrogate objective `qmfSurrogateObj` agrees
with `(qmfObj : EReal)`. -/
theorem bcdIter_surrogateObj_eq {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (U0 : Matrix (Fin M) (Fin R) ℤ)
    (V0 : Matrix (Fin N) (Fin R) ℤ) {k : ℕ} (hk : 1 ≤ k) :
    qmfSurrogateObj X α β (intMatToReal (bcdIter α β X U0 V0 k).1)
        (intMatToReal (bcdIter α β X U0 V0 k).2) =
      (qmfObj X (bcdIter α β X U0 V0 k).1 (bcdIter α β X U0 V0 k).2 : EReal) := by
  obtain ⟨hU, hV⟩ := bcdIter_isFeasibleFactor_of_one_le hαβ X U0 V0 hk
  exact qmfSurrogateObj_eq_qmfObj X hU hV

/-- Along BCD iterates `k ↦ bcdIter α β X U0 V0 (k + 1)`, the extended-real surrogate objective
`qmfSurrogateObj` is monotonically nonincreasing. -/
theorem qmfSurrogateObj_bcdIter_antitone {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (U0 : Matrix (Fin M) (Fin R) ℤ)
    (V0 : Matrix (Fin N) (Fin R) ℤ) :
    Antitone (fun k ↦
      qmfSurrogateObj X α β (intMatToReal (bcdIter α β X U0 V0 (k + 1)).1)
        (intMatToReal (bcdIter α β X U0 V0 (k + 1)).2)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [bcdIter_surrogateObj_eq hαβ X U0 V0 (Nat.le_add_left 1 (k + 1)),
    bcdIter_surrogateObj_eq hαβ X U0 V0 (Nat.le_add_left 1 k), EReal.coe_le_coe_iff]
  have h1 := bcdIter_isFeasibleFactor_of_one_le hαβ X U0 V0 (Nat.le_add_left 1 k)
  simpa [bcdIter_succ] using qmfObj_bcdStep_le hαβ X h1.1 h1.2

/-- In the rank-1 (`R = 1`) case, the column residual matrix `residualMat X U V 0` equals `X`. -/
theorem residualMat_rankOne {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin M) (Fin 1) ℤ) (V : Matrix (Fin N) (Fin 1) ℤ) :
    residualMat X U V 0 = X := by
  rw [residualMat_def]
  have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [hempty]
  simp

private lemma isMinOn_boxInt_of_feasible_large_step {m r : Type*} [Fintype m] [Fintype r]
    {α β : ℤ} {U_star : Matrix m r ℤ} (hU : IsFeasibleFactor α β U_star)
    (G : Matrix m r ℝ) {γ : ℝ} (hγ : 2 * frobeniusNorm G < γ) :
    IsMinOn (fun U' ↦ boxIntIndicator α β U' +
      ((γ / 2 * frobeniusNormSq (U' - (intMatToReal U_star - (1 / γ) • G)) : ℝ) : EReal))
      Set.univ (intMatToReal U_star) := by
  intro U' _
  rw [Set.mem_ofPred_eq]
  dsimp only
  have hUr : IsRealFeasibleFactor α β (intMatToReal U_star) :=
    isRealFeasibleFactor_intMatToReal_iff.2 hU
  by_cases hU' : IsRealFeasibleFactor α β U'
  · rw [boxIntIndicator_of_feasible hUr, boxIntIndicator_of_feasible hU', zero_add, zero_add,
      EReal.coe_le_coe_iff]
    by_cases heq : U' = intMatToReal U_star
    · subst heq; exact le_rfl
    · have hγ_pos : 0 < γ :=
        (mul_nonneg zero_le_two (frobeniusNorm_nonneg G)).trans_lt hγ
      have hdist : (1 : ℝ) ≤ frobeniusNorm (U' - intMatToReal U_star) := by
        have h1 := one_le_norm_sub_of_realFeasible_ne hU' hUr heq
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at h1
        simp at h1
        rw [frobeniusNorm_def, frobeniusNormSq_def]
        simpa using Real.sqrt_le_sqrt h1
      have hrw : U' - (intMatToReal U_star - (1 / γ) • G) =
          (U' - intMatToReal U_star) + (1 / γ) • G := by abel
      have hsub : intMatToReal U_star - (intMatToReal U_star - (1 / γ) • G) =
          (1 / γ) • G := by abel
      rw [hrw, hsub]
      have hexp : frobeniusNormSq ((U' - intMatToReal U_star) + (1 / γ) • G) =
          frobeniusNormSq (U' - intMatToReal U_star) +
            2 * frobeniusInner (U' - intMatToReal U_star) ((1 / γ) • G) +
            frobeniusNormSq ((1 / γ) • G) := by
        simp only [frobeniusNormSq_def, frobeniusInner_def, Matrix.add_apply]
        have hrow : ∀ i, ∑ j, ((U' - intMatToReal U_star) i j + ((1 / γ) • G) i j) ^ 2 =
            (∑ j, ((U' - intMatToReal U_star) i j) ^ 2) +
              2 * (∑ j, (U' - intMatToReal U_star) i j * ((1 / γ) • G) i j) +
              ∑ j, (((1 / γ) • G) i j) ^ 2 := fun i ↦ by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp]
      have hsmul : frobeniusInner (U' - intMatToReal U_star) ((1 / γ) • G) =
          (1 / γ) * frobeniusInner G (U' - intMatToReal U_star) := by
        simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hcs : -frobeniusInner G (U' - intMatToReal U_star) ≤
          frobeniusNorm G * frobeniusNorm (U' - intMatToReal U_star) := by
        have hneg : -frobeniusInner G (U' - intMatToReal U_star) =
            frobeniusInner (-G) (U' - intMatToReal U_star) := by
          simp only [frobeniusInner_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
        rw [hneg]
        have hnorm_neg : frobeniusNorm (-G) = frobeniusNorm G := by
          rw [frobeniusNorm_def, frobeniusNorm_def]; congr 1
          simp only [frobeniusNormSq_def, Matrix.neg_apply, neg_sq]
        rw [← hnorm_neg]
        exact frobeniusInner_le_mul_frobeniusNorm (-G) (U' - intMatToReal U_star)
      have hsq_ge : frobeniusNorm (U' - intMatToReal U_star) ≤
          frobeniusNormSq (U' - intMatToReal U_star) := by
        rw [← sq_frobeniusNorm]
        nlinarith [frobeniusNorm_nonneg (U' - intMatToReal U_star)]
      rw [hsmul]
      have hcancel : γ / 2 * (2 * ((1 / γ) * frobeniusInner G (U' - intMatToReal U_star))) =
          frobeniusInner G (U' - intMatToReal U_star) := by field_simp [hγ_pos.ne']
      nlinarith [frobeniusNorm_nonneg G, frobeniusNorm_nonneg (U' - intMatToReal U_star)]
  · rw [boxIntIndicator_of_not_feasible hU',
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- Any feasible fixed point `(U_star, V_star)` of `bcdStep α β X` generates a constant PALM
sequence (`IsPALMSequence`) with step sizes `c` and `d` above the partial-gradient Lipschitz
moduli `L_1(V_star)` and `L_2(U_star)`. -/
theorem isPALMSequence_const_of_bcdFixedPoint {M N R : ℕ}
    (X : Matrix (Fin M) (Fin N) ℝ) {α β : ℤ}
    {U_star : Matrix (Fin M) (Fin R) ℤ} {V_star : Matrix (Fin N) (Fin R) ℤ}
    (hU : IsFeasibleFactor α β U_star) (hV : IsFeasibleFactor α β V_star) :
    let Ur := intMatToReal U_star
    let Vr := intMatToReal V_star
    let c0 := 2 * frobeniusNorm (Vrᵀ * Vr) + 2 * frobeniusNorm (gradUObj X Ur Vr) + 1
    let d0 := 2 * frobeniusNorm (Urᵀ * Ur) + 2 * frobeniusNorm (gradVObj X Ur Vr) + 1
    IsPALMSequence X α β (fun _ ↦ c0) (fun _ ↦ d0) (fun _ ↦ Ur) (fun _ ↦ Vr) := by
  dsimp only
  rw [isPALMSequence_iff]
  intro k
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [frobeniusNorm_nonneg (gradUObj X (intMatToReal U_star) (intMatToReal V_star))]
  · linarith [frobeniusNorm_nonneg (gradVObj X (intMatToReal U_star) (intMatToReal V_star))]
  · refine isMinOn_boxInt_of_feasible_large_step hU _ ?_
    linarith [frobeniusNorm_nonneg ((intMatToReal V_star)ᵀ * intMatToReal V_star)]
  · refine isMinOn_boxInt_of_feasible_large_step hV _ ?_
    linarith [frobeniusNorm_nonneg ((intMatToReal U_star)ᵀ * intMatToReal U_star)]

end SurrogateAndPALMBridge

section BCDConvergence

/-- Locally optimal point of the QMF optimization problem `eq:qmf_problem`: a feasible integer
factor pair `(U_star, V_star)` that minimizes `qmfObj X` among all feasible integer factor pairs
in a neighborhood of radius `δ > 0`. -/
def IsQMFLocalMin {M N R : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) (α β : ℤ)
    (U_star : Matrix (Fin M) (Fin R) ℤ) (V_star : Matrix (Fin N) (Fin R) ℤ) : Prop :=
  IsFeasibleFactor α β U_star ∧ IsFeasibleFactor α β V_star ∧
    ∃ δ > (0 : ℝ), ∀ (U' : Matrix (Fin M) (Fin R) ℤ) (V' : Matrix (Fin N) (Fin R) ℤ),
      IsFeasibleFactor α β U' → IsFeasibleFactor α β V' →
      dist (intMatToReal U', intMatToReal V') (intMatToReal U_star, intMatToReal V_star) < δ →
        qmfObj X U_star V_star ≤ qmfObj X U' V'

theorem isQMFLocalMin_def {M N R : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) (α β : ℤ)
    (U_star : Matrix (Fin M) (Fin R) ℤ) (V_star : Matrix (Fin N) (Fin R) ℤ) :
    IsQMFLocalMin X α β U_star V_star ↔
      IsFeasibleFactor α β U_star ∧ IsFeasibleFactor α β V_star ∧
        ∃ δ > (0 : ℝ), ∀ (U' : Matrix (Fin M) (Fin R) ℤ) (V' : Matrix (Fin N) (Fin R) ℤ),
          IsFeasibleFactor α β U' → IsFeasibleFactor α β V' →
          dist (intMatToReal U', intMatToReal V') (intMatToReal U_star, intMatToReal V_star) < δ →
            qmfObj X U_star V_star ≤ qmfObj X U' V' := Iff.rfl

/-- Every feasible integer factor pair `(U_star, V_star)` is isolated in the feasible set and
therefore a locally optimal point of the QMF problem (`δ = 1 / 2`). -/
theorem isQMFLocalMin_of_isFeasibleFactor {M N R : ℕ}
    (X : Matrix (Fin M) (Fin N) ℝ) {α β : ℤ}
    {U_star : Matrix (Fin M) (Fin R) ℤ} {V_star : Matrix (Fin N) (Fin R) ℤ}
    (hU : IsFeasibleFactor α β U_star) (hV : IsFeasibleFactor α β V_star) :
    IsQMFLocalMin X α β U_star V_star := by
  refine ⟨hU, hV, 1 / 2, by norm_num, fun U' V' hU' hV' hdist ↦ ?_⟩
  by_cases heq : (intMatToReal U', intMatToReal V') = (intMatToReal U_star, intMatToReal V_star)
  · have hUeq : U' = U_star := intMatToReal_injective (Prod.mk.inj heq).1
    have hVeq : V' = V_star := intMatToReal_injective (Prod.mk.inj heq).2
    subst hUeq hVeq; exact le_rfl
  · exfalso
    have h1 := one_le_dist_of_realFeasible_ne
      (isRealFeasibleFactor_intMatToReal_iff.2 hU')
      (isRealFeasibleFactor_intMatToReal_iff.2 hV')
      (isRealFeasibleFactor_intMatToReal_iff.2 hU)
      (isRealFeasibleFactor_intMatToReal_iff.2 hV) heq
    linarith

/-- Uniform boundedness of all BCD iterate sequences `(U^k, V^k)` generated by Algorithm 1 for
any `α ≤ β` and arbitrary initial `(U0, V0)`. -/
theorem bcdIter_bounded {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (U0 : Matrix (Fin M) (Fin R) ℤ)
    (V0 : Matrix (Fin N) (Fin R) ℤ) :
    ∃ BU BV : ℝ, 0 ≤ BU ∧ 0 ≤ BV ∧
      (∀ k i r, |(intMatToReal (bcdIter α β X U0 V0 k).1 i r)| ≤ BU) ∧
      (∀ k j r, |(intMatToReal (bcdIter α β X U0 V0 k).2 j r)| ≤ BV) := by
  let BU0 : ℝ := ∑ i : Fin M, ∑ r : Fin R, |(U0 i r : ℝ)|
  let BV0 : ℝ := ∑ j : Fin N, ∑ r : Fin R, |(V0 j r : ℝ)|
  let Bbox : ℝ := max |(α : ℝ)| |(β : ℝ)|
  refine ⟨max BU0 Bbox, max BV0 Bbox,
    le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (le_max_left _ _),
    le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (le_max_left _ _),
    fun k i r ↦ ?_, fun k j r ↦ ?_⟩
  · rcases k with _ | k
    · simp only [bcdIter_zero, intMatToReal_apply]
      have hle : |(U0 i r : ℝ)| ≤ ∑ r' : Fin R, |(U0 i r' : ℝ)| :=
        Finset.single_le_sum (f := fun r' : Fin R ↦ |(U0 i r' : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
      have hle2 : (∑ r' : Fin R, |(U0 i r' : ℝ)|) ≤ BU0 :=
        Finset.single_le_sum (f := fun i' : Fin M ↦ ∑ r' : Fin R, |(U0 i' r' : ℝ)|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact (hle.trans hle2).trans (le_max_left _ _)
    · have hf := (bcdIter_isFeasibleFactor_of_one_le hαβ X U0 V0 (Nat.succ_pos k)).1 i r
      rw [mem_quantizedInterval] at hf
      simp only [intMatToReal_apply]
      have habs : |((bcdIter α β X U0 V0 (k + 1)).1 i r : ℝ)| ≤ Bbox := abs_le.2
        ⟨by have : (α : ℝ) ≤ _ := Int.cast_le.2 hf.1
            linarith [neg_abs_le (α : ℝ), le_max_left |(α : ℝ)| |(β : ℝ)|],
         by have : _ ≤ (β : ℝ) := Int.cast_le.2 hf.2
            linarith [le_abs_self (β : ℝ), le_max_right |(α : ℝ)| |(β : ℝ)|]⟩
      exact habs.trans (le_max_right _ _)
  · rcases k with _ | k
    · simp only [bcdIter_zero, intMatToReal_apply]
      have hle : |(V0 j r : ℝ)| ≤ ∑ r' : Fin R, |(V0 j r' : ℝ)| :=
        Finset.single_le_sum (f := fun r' : Fin R ↦ |(V0 j r' : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
      have hle2 : (∑ r' : Fin R, |(V0 j r' : ℝ)|) ≤ BV0 :=
        Finset.single_le_sum (f := fun j' : Fin N ↦ ∑ r' : Fin R, |(V0 j' r' : ℝ)|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      exact (hle.trans hle2).trans (le_max_left _ _)
    · have hf := (bcdIter_isFeasibleFactor_of_one_le hαβ X U0 V0 (Nat.succ_pos k)).2 j r
      rw [mem_quantizedInterval] at hf
      simp only [intMatToReal_apply]
      have habs : |((bcdIter α β X U0 V0 (k + 1)).2 j r : ℝ)| ≤ Bbox := abs_le.2
        ⟨by have : (α : ℝ) ≤ _ := Int.cast_le.2 hf.1
            linarith [neg_abs_le (α : ℝ), le_max_left |(α : ℝ)| |(β : ℝ)|],
         by have : _ ≤ (β : ℝ) := Int.cast_le.2 hf.2
            linarith [le_abs_self (β : ℝ), le_max_right |(α : ℝ)| |(β : ℝ)|]⟩
      exact habs.trans (le_max_right _ _)

private lemma round_add_one_tie_imp {q z : ℤ}
    (hround : round (((q : ℝ) + (z : ℝ)) / 2) = q) : q = z ∨ q = z + 1 := by
  by_cases hqz : q = z
  · exact Or.inl hqz
  · right
    rw [round_eq] at hround
    have hle : (q : ℝ) ≤ ((q : ℝ) + (z : ℝ)) / 2 + 1 / 2 := by
      have := Int.floor_le (((q : ℝ) + (z : ℝ)) / 2 + 1 / 2)
      rwa [hround] at this
    have hlt : ((q : ℝ) + (z : ℝ)) / 2 + 1 / 2 < (q : ℝ) + 1 := by
      have := Int.lt_floor_add_one (((q : ℝ) + (z : ℝ)) / 2 + 1 / 2)
      rwa [hround] at this
    have h1 : q ≤ z + 1 := by
      have hreal : (q : ℝ) ≤ ((z + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_le.1 hreal
    have h2 : z < q + 1 := by
      have hreal : (z : ℝ) < ((q + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_lt.1 hreal
    omega

private lemma quantize_eq_or_eq_add_one_of_sq_sub_eq {α β : ℤ} (hαβ : α ≤ β)
    (x : ℝ) {z : ℤ} (hz : z ∈ quantizedInterval α β)
    (heq : ((quantize α β x : ℝ) - x) ^ 2 = ((z : ℝ) - x) ^ 2) :
    quantize α β x = z ∨ quantize α β x = z + 1 := by
  set q := quantize α β x
  by_cases hqz : q = z
  · exact Or.inl hqz
  · have hq_mem : q ∈ quantizedInterval α β := quantize_mem_quantizedInterval hαβ x
    have hne_real : (q : ℝ) - x ≠ (z : ℝ) - x := fun h ↦ by
      have hqz_real : (q : ℝ) = (z : ℝ) := by linarith
      exact hqz (Int.cast_injective hqz_real)
    have hmid : x = ((q : ℝ) + (z : ℝ)) / 2 := by
      have hfac : ((q : ℝ) - x - ((z : ℝ) - x)) * ((q : ℝ) - x + ((z : ℝ) - x)) = 0 := by
        linarith
      rcases mul_eq_zero.1 hfac with h0 | h0
      · exact absurd (sub_eq_zero.1 h0) hne_real
      · linarith
    have hx_lo : (α : ℝ) ≤ x := by
      have hαq : (α : ℝ) ≤ (q : ℝ) := Int.cast_le.2 hq_mem.1
      have hαz : (α : ℝ) ≤ (z : ℝ) := Int.cast_le.2 hz.1
      linarith
    have hx_hi : x ≤ (β : ℝ) := by
      have hqβ : (q : ℝ) ≤ (β : ℝ) := Int.cast_le.2 hq_mem.2
      have hzβ : (z : ℝ) ≤ (β : ℝ) := Int.cast_le.2 hz.2
      linarith
    have hr_lo : α ≤ round x := by
      have hmono : round (α : ℝ) ≤ round x := by
        rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)
      simpa using hmono
    have hr_hi : round x ≤ β := by
      have hmono : round x ≤ round (β : ℝ) := by
        rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)
      simpa using hmono
    have hq_eq_round : q = round x := by
      change clampInt α β (round x) = round x
      exact clampInt_of_mem ⟨hr_lo, hr_hi⟩
    have hround_eq : round (((q : ℝ) + (z : ℝ)) / 2) = q := by
      rw [← hmid, ← hq_eq_round]
    exact round_add_one_tie_imp hround_eq

private lemma updateUCol_entry_le_of_obj_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {α β : ℤ} (hαβ : α ≤ β) (X : Matrix m n ℝ)
    {U : Matrix m r ℤ} (hU : IsFeasibleFactor α β U) (V : Matrix n r ℤ) (k : r)
    (hv : vecNormSq (fun j ↦ (V j k : ℝ)) ≠ 0)
    (heq : qmfObj X (updateCol U k (updateUCol α β X U V k)) V = qmfObj X U V) (i : m) :
    U i k ≤ updateUCol α β X U V k i := by
  rw [qmfObj_def, qmfObj_def, sub_mul_transpose_eq_residualMat_sub X _ V k,
    sub_mul_transpose_eq_residualMat_sub X U V k, residualMat_updateCol_left] at heq
  have hcol : (fun i' ↦ (updateCol U k (updateUCol α β X U V k) i' k : ℝ)) =
      intVecToReal (updateUCol α β X U V k) := by ext i'; simp
  rw [hcol, frobeniusNormSq_def, frobeniusNormSq_def] at heq
  have hrow_le : ∀ i' ∈ (Finset.univ : Finset m),
      (∑ j, (residualMat X U V k -
        rankOneOuter (intVecToReal (updateUCol α β X U V k)) (fun j ↦ (V j k : ℝ))) i' j ^ 2) ≤
      (∑ j, (residualMat X U V k -
        rankOneOuter (fun i'' ↦ (U i'' k : ℝ)) (fun j ↦ (V j k : ℝ))) i' j ^ 2) := fun i' _ ↦ by
    simp only [Matrix.sub_apply, rankOneOuter_apply, intVecToReal_apply, updateUCol_def,
      quantizeVec_apply]
    exact sum_sq_sub_quantize_le hαβ (fun j ↦ residualMat X U V k i' j)
      (fun j ↦ (V j k : ℝ)) (hU i' k)
  have hrow_eq := (Finset.sum_eq_sum_iff_of_le hrow_le).1 heq i (Finset.mem_univ i)
  simp only [Matrix.sub_apply, rankOneOuter_apply, intVecToReal_apply, updateUCol_def,
    quantizeVec_apply] at hrow_eq
  set e : n → ℝ := fun j ↦ residualMat X U V k i j
  set v : n → ℝ := fun j ↦ (V j k : ℝ)
  set num := ∑ j, e j * v j
  set den := vecNormSq v
  have hexp : ∀ z : ℤ, (∑ j, (e j - (z : ℝ) * v j) ^ 2) =
      den * ((z : ℝ) - num / den) ^ 2 + ((∑ j, (e j) ^ 2) - num ^ 2 / den) := fun z ↦ by
    have h1 : (∑ j, (e j - (z : ℝ) * v j) ^ 2) =
        (∑ j, (e j) ^ 2) - 2 * (z : ℝ) * num + (z : ℝ) ^ 2 * den := by
      dsimp only [num, den]
      rw [vecNormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; field_simp [hv]; ring
  rw [hexp (quantize α β (num / den)), hexp (U i k)] at hrow_eq
  have hsq : ((quantize α β (num / den) : ℝ) - num / den) ^ 2 =
      ((U i k : ℝ) - num / den) ^ 2 :=
    mul_left_cancel₀ hv (by linarith)
  rw [updateUCol_def, quantizeVec_apply]
  rcases quantize_eq_or_eq_add_one_of_sq_sub_eq hαβ (num / den) (hU i k) hsq with h | h
  · rw [h]
  · rw [h]; omega

private lemma updateVCol_entry_le_of_obj_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {α β : ℤ} (hαβ : α ≤ β) (X : Matrix m n ℝ)
    (U : Matrix m r ℤ) {V : Matrix n r ℤ} (hV : IsFeasibleFactor α β V) (k : r)
    (hu : vecNormSq (fun i ↦ (U i k : ℝ)) ≠ 0)
    (heq : qmfObj X U (updateCol V k (updateVCol α β X U V k)) = qmfObj X U V) (j : n) :
    V j k ≤ updateVCol α β X U V k j := by
  have htr : ∀ V' : Matrix n r ℤ, qmfObj X U V' = qmfObj Xᵀ V' U := fun V' ↦ by
    rw [qmfObj_def, qmfObj_def,
      ← frobeniusNormSq_transpose (X - intMatToReal U * (intMatToReal V')ᵀ),
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hres : residualMat Xᵀ V U k = (residualMat X U V k)ᵀ := by
    rw [residualMat_def, residualMat_def, Matrix.transpose_sub, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (rankOneOuter_transpose _ _).symm
  have hupd : updateVCol α β X U V k = updateUCol α β Xᵀ V U k := by
    ext j'
    simp only [updateVCol_def, updateUCol_def, quantizeVec_apply, hres, Matrix.transpose_apply]
  rw [hupd]
  refine updateUCol_entry_le_of_obj_eq hαβ Xᵀ hV U k hu ?_ j
  rw [← hupd, ← htr, ← htr]
  exact heq

private def activeCols {M N R : ℕ} (U : Matrix (Fin M) (Fin R) ℤ)
    (V : Matrix (Fin N) (Fin R) ℤ) : Finset (Fin R) :=
  Finset.univ.filter fun r ↦ (∃ i, U i r ≠ 0) ∨ (∃ j, V j r ≠ 0)

private lemma quantize_zero_eq_zero {α β : ℤ} (hα : α ≤ 0) (hβ : 0 ≤ β) :
    quantize α β 0 = 0 := by
  rw [quantize_def, round_zero]
  exact clampInt_of_mem ⟨hα, hβ⟩

private lemma updateUCol_eq_zero_of_col_zero {m n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {α β : ℤ} (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix m n ℝ)
    (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) (hv : ∀ j, V j k = 0) :
    updateUCol α β X U V k = 0 := by
  ext i
  rw [updateUCol_def, quantizeVec_apply]
  have hnum : (∑ j, residualMat X U V k i j * (V j k : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hv j]
  simp [hnum, quantize_zero_eq_zero hα hβ]

private lemma updateVCol_eq_zero_of_col_zero {m n r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {α β : ℤ} (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix m n ℝ)
    (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) (hu : ∀ i, U i k = 0) :
    updateVCol α β X U V k = 0 := by
  ext j
  rw [updateVCol_def, quantizeVec_apply]
  have hnum : (∑ i, residualMat X U V k i j * (U i k : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hu i]
  simp [hnum, quantize_zero_eq_zero hα hβ]

private lemma foldl_updateUCol_col_zero_of_v_zero {M N R : ℕ} {α β : ℤ}
    (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin R) ℤ) (s : Fin R) (hv : ∀ j, V j s = 0) :
    ∀ (l : List (Fin R)) (U : Matrix (Fin M) (Fin R) ℤ),
      (s ∈ l ∨ ∀ i, U i s = 0) →
      ∀ i, (l.foldl (fun Ucur r ↦ updateCol Ucur r (updateUCol α β X Ucur V r)) U) i s = 0
  | [], _, hs, i => (hs.resolve_left List.not_mem_nil) i
  | r :: rs, U, hs, i => by
      rw [List.foldl_cons]
      refine foldl_updateUCol_col_zero_of_v_zero hα hβ X V s hv rs _ ?_ i
      by_cases hsr : s = r
      · subst hsr
        exact Or.inr fun i' ↦ by
          rw [updateCol_self, updateUCol_eq_zero_of_col_zero hα hβ X U V s hv]; rfl
      · exact hs.imp (fun h ↦ (List.mem_cons.1 h).resolve_left hsr)
          fun h i' ↦ by rw [updateCol_of_ne U hsr]; exact h i'

private lemma foldl_updateVCol_col_zero_of_u_zero {M N R : ℕ} {α β : ℤ}
    (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin M) (Fin R) ℤ) (s : Fin R) (hu : ∀ i, U i s = 0) :
    ∀ (l : List (Fin R)) (V : Matrix (Fin N) (Fin R) ℤ),
      (s ∈ l ∨ ∀ j, V j s = 0) →
      ∀ j, (l.foldl (fun Vcur r ↦ updateCol Vcur r (updateVCol α β X U Vcur r)) V) j s = 0
  | [], _, hs, j => (hs.resolve_left List.not_mem_nil) j
  | r :: rs, V, hs, j => by
      rw [List.foldl_cons]
      refine foldl_updateVCol_col_zero_of_u_zero hα hβ X U s hu rs _ ?_ j
      by_cases hsr : s = r
      · subst hsr
        exact Or.inr fun j' ↦ by
          rw [updateCol_self, updateVCol_eq_zero_of_col_zero hα hβ X U V s hu]; rfl
      · exact hs.imp (fun h ↦ (List.mem_cons.1 h).resolve_left hsr)
          fun h j' ↦ by rw [updateCol_of_ne V hsr]; exact h j'

private lemma bcdUSweep_col_zero_of_v_zero {M N R : ℕ} {α β : ℤ}
    (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin M) (Fin R) ℤ) (V : Matrix (Fin N) (Fin R) ℤ) (s : Fin R)
    (hv : ∀ j, V j s = 0) (i : Fin M) :
    bcdUSweep α β X U V i s = 0 :=
  foldl_updateUCol_col_zero_of_v_zero hα hβ X V s hv (List.finRange R) U
    (Or.inl (List.mem_finRange s)) i

private lemma bcdVSweep_col_zero_of_u_zero {M N R : ℕ} {α β : ℤ}
    (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin M) (Fin R) ℤ) (V : Matrix (Fin N) (Fin R) ℤ) (s : Fin R)
    (hu : ∀ i, U i s = 0) (j : Fin N) :
    bcdVSweep α β X U V j s = 0 :=
  foldl_updateVCol_col_zero_of_u_zero hα hβ X U s hu (List.finRange R) V
    (Or.inl (List.mem_finRange s)) j

private lemma bcdUSweep_eq_quantize_zero_of_isEmpty {M R : ℕ} {α β : ℤ}
    (X : Matrix (Fin M) (Fin 0) ℝ) (U : Matrix (Fin M) (Fin R) ℤ)
    (V : Matrix (Fin 0) (Fin R) ℤ) (i : Fin M) (r : Fin R) :
    bcdUSweep α β X U V i r = quantize α β 0 := by
  let rec hcol : ∀ (l : List (Fin R)) (U' : Matrix (Fin M) (Fin R) ℤ),
      (r ∈ l ∨ U' i r = quantize α β 0) →
      (l.foldl (fun Ucur r' ↦ updateCol Ucur r' (updateUCol α β X Ucur V r')) U') i r =
        quantize α β 0
    | [], _, hs => hs.resolve_left List.not_mem_nil
    | r' :: rs, U', hs => by
        rw [List.foldl_cons]
        refine hcol rs _ ?_
        by_cases hrr' : r' = r
        · subst hrr'
          right
          rw [updateCol_self, updateUCol_def, quantizeVec_apply]
          simp [vecNormSq_def]
        · exact hs.imp (fun h ↦ (List.mem_cons.1 h).resolve_left (Ne.symm hrr'))
            fun h ↦ by rw [updateCol_of_ne U' (Ne.symm hrr')]; exact h
  exact hcol (List.finRange R) U (Or.inl (List.mem_finRange r))

private lemma bcdVSweep_eq_quantize_zero_of_isEmpty {N R : ℕ} {α β : ℤ}
    (X : Matrix (Fin 0) (Fin N) ℝ) (U : Matrix (Fin 0) (Fin R) ℤ)
    (V : Matrix (Fin N) (Fin R) ℤ) (j : Fin N) (r : Fin R) :
    bcdVSweep α β X U V j r = quantize α β 0 := by
  let rec hcol : ∀ (l : List (Fin R)) (V' : Matrix (Fin N) (Fin R) ℤ),
      (r ∈ l ∨ V' j r = quantize α β 0) →
      (l.foldl (fun Vcur r' ↦ updateCol Vcur r' (updateVCol α β X U Vcur r')) V') j r =
        quantize α β 0
    | [], _, hs => hs.resolve_left List.not_mem_nil
    | r' :: rs, V', hs => by
        rw [List.foldl_cons]
        refine hcol rs _ ?_
        by_cases hrr' : r' = r
        · subst hrr'
          right
          rw [updateCol_self, updateVCol_def, quantizeVec_apply]
          simp [vecNormSq_def]
        · exact hs.imp (fun h ↦ (List.mem_cons.1 h).resolve_left (Ne.symm hrr'))
            fun h ↦ by rw [updateCol_of_ne V' (Ne.symm hrr')]; exact h
  exact hcol (List.finRange R) V (Or.inl (List.mem_finRange r))

private lemma activeCols_bcdStep_subset {M N R : ℕ} {α β : ℤ}
    (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (UV : Matrix (Fin M) (Fin R) ℤ × Matrix (Fin N) (Fin R) ℤ) :
    activeCols (bcdStep α β X UV).1 (bcdStep α β X UV).2 ⊆ activeCols UV.1 UV.2 := by
  intro r hr
  by_contra hnot
  simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
    ne_eq, not_not] at hnot hr
  have hU1 : ∀ i, (bcdStep α β X UV).1 i r = 0 :=
    bcdUSweep_col_zero_of_v_zero hα hβ X UV.1 UV.2 r hnot.2
  have hV1 : ∀ j, (bcdStep α β X UV).2 j r = 0 :=
    bcdVSweep_col_zero_of_u_zero hα hβ X (bcdStep α β X UV).1 UV.2 r hU1
  rcases hr with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact hi (hU1 i)
  · exact hj (hV1 j)

private lemma foldl_updateUCol_noninc {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (V : Matrix (Fin N) (Fin R) ℤ) :
    ∀ (l : List (Fin R)) (U : Matrix (Fin M) (Fin R) ℤ),
      IsFeasibleFactor α β U →
      qmfObj X (l.foldl (fun Ucur r ↦ updateCol Ucur r (updateUCol α β X Ucur V r)) U) V ≤
        qmfObj X U V
  | [], _, _ => le_rfl
  | r :: rs, U, hU => by
      rw [List.foldl_cons]
      have hU1 := updateCol_isFeasibleFactor hU r (updateUCol_mem_quantizedInterval hαβ X U V r)
      exact (foldl_updateUCol_noninc hαβ X V rs _ hU1).trans
        (qmfObj_updateCol_updateUCol_le hαβ X hU V r)

private lemma foldl_updateVCol_noninc {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (U : Matrix (Fin M) (Fin R) ℤ) :
    ∀ (l : List (Fin R)) (V : Matrix (Fin N) (Fin R) ℤ),
      IsFeasibleFactor α β V →
      qmfObj X U (l.foldl (fun Vcur r ↦ updateCol Vcur r (updateVCol α β X U Vcur r)) V) ≤
        qmfObj X U V
  | [], _, _ => le_rfl
  | r :: rs, V, hV => by
      rw [List.foldl_cons]
      have hV1 := updateCol_isFeasibleFactor hV r (updateVCol_mem_quantizedInterval hαβ X U V r)
      exact (foldl_updateVCol_noninc hαβ X U rs _ hV1).trans
        (qmfObj_updateCol_updateVCol_le hαβ X U hV r)

private lemma foldl_updateCol_le_of_obj_eq {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (V : Matrix (Fin N) (Fin R) ℤ)
    (hzero : ∀ r : Fin R, vecNormSq (fun j ↦ (V j r : ℝ)) = 0 →
      ∀ (Ucur : Matrix (Fin M) (Fin R) ℤ), (∀ i, Ucur i r = 0) →
        ∀ i, updateUCol α β X Ucur V r i = 0) :
    ∀ (l : List (Fin R)) (U : Matrix (Fin M) (Fin R) ℤ),
      IsFeasibleFactor α β U →
      (∀ r : Fin R, vecNormSq (fun j ↦ (V j r : ℝ)) = 0 → ∀ i, U i r = 0) →
      qmfObj X (l.foldl (fun Ucur r ↦ updateCol Ucur r (updateUCol α β X Ucur V r)) U) V =
        qmfObj X U V →
      ∀ i s, U i s ≤ (l.foldl (fun Ucur r ↦ updateCol Ucur r (updateUCol α β X Ucur V r)) U) i s
  | [], _, _, _, _, _, _ => le_rfl
  | r :: rs, U, hU, hU0, heq, i, s => by
      rw [List.foldl_cons] at heq ⊢
      have hU1 : IsFeasibleFactor α β (updateCol U r (updateUCol α β X U V r)) :=
        updateCol_isFeasibleFactor hU r (updateUCol_mem_quantizedInterval hαβ X U V r)
      have hle1 : qmfObj X (updateCol U r (updateUCol α β X U V r)) V ≤ qmfObj X U V :=
        qmfObj_updateCol_updateUCol_le hαβ X hU V r
      have hle2 : qmfObj X
          (rs.foldl (fun Ucur r' ↦ updateCol Ucur r' (updateUCol α β X Ucur V r'))
            (updateCol U r (updateUCol α β X U V r))) V ≤
          qmfObj X (updateCol U r (updateUCol α β X U V r)) V :=
        foldl_updateUCol_noninc hαβ X V rs _ hU1
      have heq1 : qmfObj X (updateCol U r (updateUCol α β X U V r)) V = qmfObj X U V :=
        le_antisymm hle1 (heq ▸ hle2)
      have heq2 : qmfObj X
          (rs.foldl (fun Ucur r' ↦ updateCol Ucur r' (updateUCol α β X Ucur V r'))
            (updateCol U r (updateUCol α β X U V r))) V =
          qmfObj X (updateCol U r (updateUCol α β X U V r)) V :=
        heq.trans heq1.symm
      have hstep1 : ∀ i' s', U i' s' ≤ updateCol U r (updateUCol α β X U V r) i' s' := by
        intro i' s'
        by_cases hsr : s' = r
        · subst hsr
          rw [updateCol_self]
          by_cases hv : vecNormSq (fun j ↦ (V j s' : ℝ)) = 0
          · rw [hU0 s' hv i', hzero s' hv U (hU0 s' hv) i']
          · exact updateUCol_entry_le_of_obj_eq hαβ X hU V s' hv heq1 i'
        · rw [updateCol_of_ne U hsr]
      have hU10 : ∀ r' : Fin R, vecNormSq (fun j ↦ (V j r' : ℝ)) = 0 →
          ∀ i', updateCol U r (updateUCol α β X U V r) i' r' = 0 := by
        intro r' hr' i'
        by_cases hrr' : r' = r
        · subst hrr'
          rw [updateCol_self, hzero r' hr' U (hU0 r' hr') i']
        · rw [updateCol_of_ne U hrr', hU0 r' hr' i']
      exact (hstep1 i s).trans
        (foldl_updateCol_le_of_obj_eq hαβ X V hzero rs _ hU1 hU10 heq2 i s)

private lemma foldl_updateVCol_le_of_obj_eq {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (U : Matrix (Fin M) (Fin R) ℤ)
    (hzero : ∀ r : Fin R, vecNormSq (fun i ↦ (U i r : ℝ)) = 0 →
      ∀ (Vcur : Matrix (Fin N) (Fin R) ℤ), (∀ j, Vcur j r = 0) →
        ∀ j, updateVCol α β X U Vcur r j = 0) :
    ∀ (l : List (Fin R)) (V : Matrix (Fin N) (Fin R) ℤ),
      IsFeasibleFactor α β V →
      (∀ r : Fin R, vecNormSq (fun i ↦ (U i r : ℝ)) = 0 → ∀ j, V j r = 0) →
      qmfObj X U (l.foldl (fun Vcur r ↦ updateCol Vcur r (updateVCol α β X U Vcur r)) V) =
        qmfObj X U V →
      ∀ j s, V j s ≤ (l.foldl (fun Vcur r ↦ updateCol Vcur r (updateVCol α β X U Vcur r)) V) j s
  | [], _, _, _, _, _, _ => le_rfl
  | r :: rs, V, hV, hV0, heq, j, s => by
      rw [List.foldl_cons] at heq ⊢
      have hV1 : IsFeasibleFactor α β (updateCol V r (updateVCol α β X U V r)) :=
        updateCol_isFeasibleFactor hV r (updateVCol_mem_quantizedInterval hαβ X U V r)
      have hle1 : qmfObj X U (updateCol V r (updateVCol α β X U V r)) ≤ qmfObj X U V :=
        qmfObj_updateCol_updateVCol_le hαβ X U hV r
      have hle2 : qmfObj X U
          (rs.foldl (fun Vcur r' ↦ updateCol Vcur r' (updateVCol α β X U Vcur r'))
            (updateCol V r (updateVCol α β X U V r))) ≤
          qmfObj X U (updateCol V r (updateVCol α β X U V r)) :=
        foldl_updateVCol_noninc hαβ X U rs _ hV1
      have heq1 : qmfObj X U (updateCol V r (updateVCol α β X U V r)) = qmfObj X U V :=
        le_antisymm hle1 (heq ▸ hle2)
      have heq2 : qmfObj X U
          (rs.foldl (fun Vcur r' ↦ updateCol Vcur r' (updateVCol α β X U Vcur r'))
            (updateCol V r (updateVCol α β X U V r))) =
          qmfObj X U (updateCol V r (updateVCol α β X U V r)) :=
        heq.trans heq1.symm
      have hstep1 : ∀ j' s', V j' s' ≤ updateCol V r (updateVCol α β X U V r) j' s' := by
        intro j' s'
        by_cases hsr : s' = r
        · subst hsr
          rw [updateCol_self]
          by_cases hu : vecNormSq (fun i ↦ (U i s' : ℝ)) = 0
          · rw [hV0 s' hu j', hzero s' hu V (hV0 s' hu) j']
          · exact updateVCol_entry_le_of_obj_eq hαβ X U hV s' hu heq1 j'
        · rw [updateCol_of_ne V hsr]
      have hV10 : ∀ r' : Fin R, vecNormSq (fun i ↦ (U i r' : ℝ)) = 0 →
          ∀ j', updateCol V r (updateVCol α β X U V r) j' r' = 0 := by
        intro r' hr' j'
        by_cases hrr' : r' = r
        · subst hrr'
          rw [updateCol_self, hzero r' hr' V (hV0 r' hr') j']
        · rw [updateCol_of_ne V hrr', hV0 r' hr' j']
      exact (hstep1 j s).trans
        (foldl_updateVCol_le_of_obj_eq hαβ X U hzero rs _ hV1 hV10 heq2 j s)

private lemma bcdStep_entry_le_of_obj_eq_zero_in {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (hα : α ≤ 0) (hβ : 0 ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    {UV : Matrix (Fin M) (Fin R) ℤ × Matrix (Fin N) (Fin R) ℤ}
    (hU : IsFeasibleFactor α β UV.1) (hV : IsFeasibleFactor α β UV.2)
    (heq : qmfObj X (bcdStep α β X UV).1 (bcdStep α β X UV).2 = qmfObj X UV.1 UV.2)
    (hact : activeCols (bcdStep α β X UV).1 (bcdStep α β X UV).2 = activeCols UV.1 UV.2) :
    (∀ i r, UV.1 i r ≤ (bcdStep α β X UV).1 i r) ∧
      (∀ j r, UV.2 j r ≤ (bcdStep α β X UV).2 j r) := by
  have hU1 : IsFeasibleFactor α β (bcdUSweep α β X UV.1 UV.2) :=
    bcdUSweep_isFeasibleFactor hαβ X UV.1 UV.2
  have hleU : qmfObj X (bcdUSweep α β X UV.1 UV.2) UV.2 ≤ qmfObj X UV.1 UV.2 :=
    qmfObj_bcdUSweep_le hαβ X hU UV.2
  have hleV : qmfObj X (bcdUSweep α β X UV.1 UV.2) (bcdStep α β X UV).2 ≤
      qmfObj X (bcdUSweep α β X UV.1 UV.2) UV.2 :=
    qmfObj_bcdVSweep_le hαβ X (bcdUSweep α β X UV.1 UV.2) hV
  have heqU : qmfObj X (bcdUSweep α β X UV.1 UV.2) UV.2 = qmfObj X UV.1 UV.2 :=
    le_antisymm hleU (heq ▸ hleV)
  have heqV : qmfObj X (bcdUSweep α β X UV.1 UV.2) (bcdStep α β X UV).2 =
      qmfObj X (bcdUSweep α β X UV.1 UV.2) UV.2 :=
    heq.trans heqU.symm
  have hzeroU : ∀ r : Fin R, vecNormSq (fun j ↦ (UV.2 j r : ℝ)) = 0 → ∀ i, UV.1 i r = 0 := by
    intro r hv i
    have hv0 : ∀ j, UV.2 j r = 0 := fun j ↦
      Int.cast_eq_zero.1 (congr_fun ((vecNormSq_eq_zero_iff _).1 hv) j)
    have hU10 : ∀ i', (bcdStep α β X UV).1 i' r = 0 :=
      bcdUSweep_col_zero_of_v_zero hα hβ X UV.1 UV.2 r hv0
    have hV10 : ∀ j', (bcdStep α β X UV).2 j' r = 0 :=
      bcdVSweep_col_zero_of_u_zero hα hβ X (bcdStep α β X UV).1 UV.2 r hU10
    have hnot : r ∉ activeCols UV.1 UV.2 := by
      rw [← hact]
      simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
        ne_eq, not_not]
      exact ⟨hU10, hV10⟩
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
      ne_eq, not_not] at hnot
    exact hnot.1 i
  have hzeroV : ∀ r : Fin R, vecNormSq (fun i ↦ ((bcdUSweep α β X UV.1 UV.2) i r : ℝ)) = 0 →
      ∀ j, UV.2 j r = 0 := by
    intro r hu j
    have hu0 : ∀ i, (bcdStep α β X UV).1 i r = 0 := fun i ↦
      Int.cast_eq_zero.1 (congr_fun ((vecNormSq_eq_zero_iff _).1 hu) i)
    have hV10 : ∀ j', (bcdStep α β X UV).2 j' r = 0 :=
      bcdVSweep_col_zero_of_u_zero hα hβ X (bcdStep α β X UV).1 UV.2 r hu0
    have hnot : r ∉ activeCols UV.1 UV.2 := by
      rw [← hact]
      simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
        ne_eq, not_not]
      exact ⟨hu0, hV10⟩
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
      ne_eq, not_not] at hnot
    exact hnot.2 j
  have hstepU0 : ∀ r : Fin R, vecNormSq (fun j ↦ (UV.2 j r : ℝ)) = 0 →
      ∀ Ucur, (∀ i, Ucur i r = 0) → ∀ i, updateUCol α β X Ucur UV.2 r i = 0 := by
    intro r hv Ucur _ i
    have hv0 : ∀ j, UV.2 j r = 0 := fun j ↦
      Int.cast_eq_zero.1 (congr_fun ((vecNormSq_eq_zero_iff _).1 hv) j)
    rw [updateUCol_eq_zero_of_col_zero hα hβ X Ucur UV.2 r hv0]; rfl
  have hstepV0 : ∀ r : Fin R, vecNormSq (fun i ↦ ((bcdUSweep α β X UV.1 UV.2) i r : ℝ)) = 0 →
      ∀ Vcur, (∀ j, Vcur j r = 0) →
        ∀ j, updateVCol α β X (bcdUSweep α β X UV.1 UV.2) Vcur r j = 0 := by
    intro r hu Vcur _ j
    have hu0 : ∀ i, (bcdUSweep α β X UV.1 UV.2) i r = 0 := fun i ↦
      Int.cast_eq_zero.1 (congr_fun ((vecNormSq_eq_zero_iff _).1 hu) i)
    rw [updateVCol_eq_zero_of_col_zero hα hβ X (bcdUSweep α β X UV.1 UV.2) Vcur r hu0]; rfl
  exact ⟨foldl_updateCol_le_of_obj_eq hαβ X UV.2 hstepU0 (List.finRange R) UV.1 hU hzeroU heqU,
    foldl_updateVCol_le_of_obj_eq hαβ X (bcdUSweep α β X UV.1 UV.2) hstepV0
      (List.finRange R) UV.2 hV hzeroV heqV⟩

private lemma nat_antitone_eventually_const (f : ℕ → ℕ) (hf : Antitone f) :
    ∃ T : ℕ, ∀ k ≥ T, f k = f T := by
  let S : Set ℕ := Set.range f
  have hne : S.Nonempty := ⟨f 0, 0, rfl⟩
  rcases Nat.sInf_mem hne with ⟨T, hT⟩
  refine ⟨T, fun k hk ↦ le_antisymm (hf hk) ?_⟩
  rw [hT]
  exact Nat.sInf_le ⟨k, rfl⟩

private lemma antitone_real_finite_range_eventually_const (f : ℕ → ℝ) (hf : Antitone f)
    (hfin : (Set.range f).Finite) : ∃ T : ℕ, ∀ k ≥ T, f k = f T := by
  have hne : hfin.toFinset.Nonempty := ⟨f 0, hfin.mem_toFinset.2 ⟨0, rfl⟩⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, f T = hfin.toFinset.min' hne :=
    hfin.mem_toFinset.1 (Finset.min'_mem hfin.toFinset hne)
  refine ⟨T, fun k hk ↦ le_antisymm (hf hk) ?_⟩
  rw [hT]
  exact Finset.min'_le hfin.toFinset (f k) (hfin.mem_toFinset.2 ⟨k, rfl⟩)

private lemma monotone_nat_bdd_eventually_const (f : ℕ → ℕ) (hf : Monotone f)
    (B : ℕ) (hbdd : ∀ k, f k ≤ B) : ∃ T : ℕ, ∀ k ≥ T, f k = f T := by
  obtain ⟨T, hT⟩ := nat_antitone_eventually_const (fun k ↦ B - f k)
    (fun _ _ hmn ↦ Nat.sub_le_sub_left (hf hmn) B)
  refine ⟨T, fun k hk ↦ ?_⟩
  have h1 := hT k hk
  have h2 := hbdd k
  have h3 := hbdd T
  omega

private lemma finite_feasibleFactor {a b : Type*} [Finite a] [Finite b] (α β : ℤ) :
    Set.Finite {M : Matrix a b ℤ | IsFeasibleFactor α β M} := by
  refine ((Set.Finite.pi fun _ : a ↦ Set.Finite.pi fun _ : b ↦
    (quantizedFinset α β).finite_toSet).image Matrix.of).subset ?_
  intro M hM
  exact ⟨fun i k ↦ M i k, fun i _ k _ ↦ mem_quantizedFinset.2 (hM i k), rfl⟩

private lemma sum_toNat_sub_le_card_mul {a b : Type*} [Fintype a] [Fintype b]
    {α β : ℤ} {A : Matrix a b ℤ} (hA : IsFeasibleFactor α β A) :
    (∑ i : a, ∑ k : b, (A i k - α).toNat) ≤ Fintype.card a * Fintype.card b * (β - α).toNat := by
  have h1 : ∀ i : a, ∑ k : b, (A i k - α).toNat ≤ Fintype.card b * (β - α).toNat := fun i ↦ by
    calc
      ∑ k : b, (A i k - α).toNat
          ≤ ∑ _k : b, (β - α).toNat := Finset.sum_le_sum fun k _ ↦
            Int.toNat_le_toNat (Int.sub_le_sub_right (hA i k).2 α)
      _ = Fintype.card b * (β - α).toNat := by simp
  calc
    ∑ i : a, ∑ k : b, (A i k - α).toNat
        ≤ ∑ _i : a, Fintype.card b * (β - α).toNat := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = Fintype.card a * Fintype.card b * (β - α).toNat := by simp [mul_assoc]

private lemma matrix_eq_of_le_of_sum_toNat_eq {a b : Type*} [Fintype a] [Fintype b]
    {α : ℤ} {A B : Matrix a b ℤ} (hA : ∀ i k, α ≤ A i k) (hB : ∀ i k, α ≤ B i k)
    (hle : ∀ i k, A i k ≤ B i k)
    (hsum : (∑ i : a, ∑ k : b, (B i k - α).toNat) = ∑ i : a, ∑ k : b, (A i k - α).toNat) :
    B = A := by
  ext i k
  have hrow := (Finset.sum_eq_sum_iff_of_le fun i' _ ↦
    Finset.sum_le_sum fun k' _ ↦
      Int.toNat_le_toNat (Int.sub_le_sub_right (hle i' k') α)).1 hsum.symm i (Finset.mem_univ i)
  have hent := (Finset.sum_eq_sum_iff_of_le fun k' _ ↦
    Int.toNat_le_toNat (Int.sub_le_sub_right (hle i k') α)).1 hrow k (Finset.mem_univ k)
  have ha1 : 0 ≤ A i k - α := Int.sub_nonneg.2 (hA i k)
  have ha2 : 0 ≤ B i k - α := Int.sub_nonneg.2 (hB i k)
  have hle_ik := hle i k
  omega

private lemma finite_range_qmfObj_of_feasible {M N R : ℕ} {α β : ℤ}
    (X : Matrix (Fin M) (Fin N) ℝ)
    (seq : ℕ → Matrix (Fin M) (Fin R) ℤ × Matrix (Fin N) (Fin R) ℤ)
    (hfeas : ∀ t, IsFeasibleFactor α β (seq t).1 ∧ IsFeasibleFactor α β (seq t).2) :
    (Set.range fun t ↦ qmfObj X (seq t).1 (seq t).2).Finite := by
  have hprod :
      ({U : Matrix (Fin M) (Fin R) ℤ | IsFeasibleFactor α β U} ×ˢ
        {V : Matrix (Fin N) (Fin R) ℤ | IsFeasibleFactor α β V}).Finite :=
    (finite_feasibleFactor α β).prod (finite_feasibleFactor α β)
  refine (hprod.image fun p ↦ qmfObj X p.1 p.2).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨seq t, ⟨(hfeas t).1, (hfeas t).2⟩, rfl⟩

/-- Finite-step stabilization of Algorithm 1 (`bcdIter`): for any `X`, `α ≤ β`, and initial
`(U0, V0)`, the BCD iterates `(U^k, V^k)` become constant after finitely many iterations. -/
theorem bcdIter_eventually_const {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (U0 : Matrix (Fin M) (Fin R) ℤ)
    (V0 : Matrix (Fin N) (Fin R) ℤ) :
    ∃ (U_star : Matrix (Fin M) (Fin R) ℤ) (V_star : Matrix (Fin N) (Fin R) ℤ) (K₀ : ℕ),
      IsFeasibleFactor α β U_star ∧ IsFeasibleFactor α β V_star ∧
        ∀ k ≥ K₀, bcdIter α β X U0 V0 k = (U_star, V_star) := by
  obtain ⟨seq, hseq_def⟩ :
      ∃ seq : ℕ → Matrix (Fin M) (Fin R) ℤ × Matrix (Fin N) (Fin R) ℤ,
        seq = fun t ↦ bcdIter α β X U0 V0 (t + 1) := ⟨_, rfl⟩
  have hseq_feas : ∀ t, IsFeasibleFactor α β (seq t).1 ∧ IsFeasibleFactor α β (seq t).2 :=
    fun t ↦ hseq_def ▸ bcdIter_isFeasibleFactor_of_one_le hαβ X U0 V0 (Nat.le_add_left 1 t)
  have hseq_succ : ∀ t, seq (t + 1) = bcdStep α β X (seq t) :=
    fun t ↦ hseq_def ▸ bcdIter_succ α β X U0 V0 (t + 1)
  have hobj_fin : (Set.range fun t ↦ qmfObj X (seq t).1 (seq t).2).Finite :=
    finite_range_qmfObj_of_feasible X seq hseq_feas
  rcases antitone_real_finite_range_eventually_const
    (fun t ↦ qmfObj X (seq t).1 (seq t).2)
    (antitone_nat_of_succ_le fun t ↦ by
      rw [hseq_succ t]
      exact qmfObj_bcdStep_le hαβ X (hseq_feas t).1 (hseq_feas t).2)
    hobj_fin with ⟨T1, hT1⟩
  have hobj_const : ∀ t ≥ T1,
      qmfObj X (seq (t + 1)).1 (seq (t + 1)).2 = qmfObj X (seq t).1 (seq t).2 :=
    fun t ht ↦ (hT1 (t + 1) (ht.trans (Nat.le_succ t))).trans (hT1 t ht).symm
  have hmono_after : ∃ T2 ≥ T1, ∀ t ≥ T2,
      (∀ i r, (seq t).1 i r ≤ (seq (t + 1)).1 i r) ∧
      (∀ j r, (seq t).2 j r ≤ (seq (t + 1)).2 j r) := by
    by_cases hzero_in : α ≤ 0 ∧ 0 ≤ β
    · rcases nat_antitone_eventually_const (fun t ↦ (activeCols (seq t).1 (seq t).2).card)
        (antitone_nat_of_succ_le fun t ↦ by
          rw [hseq_succ t]
          exact Finset.card_le_card (activeCols_bcdStep_subset hzero_in.1 hzero_in.2 X (seq t)))
        with ⟨Tc, hTc⟩
      refine ⟨max T1 Tc, le_max_left T1 Tc, fun t ht ↦ ?_⟩
      have heq_obj : qmfObj X (bcdStep α β X (seq t)).1 (bcdStep α β X (seq t)).2 =
          qmfObj X (seq t).1 (seq t).2 := by
        rw [← hseq_succ t]
        exact hobj_const t ((le_max_left T1 Tc).trans ht)
      have hsub := activeCols_bcdStep_subset hzero_in.1 hzero_in.2 X (seq t)
      have hcard_eq : (activeCols (bcdStep α β X (seq t)).1 (bcdStep α β X (seq t)).2).card =
          (activeCols (seq t).1 (seq t).2).card := by
        rw [← hseq_succ t]
        exact (hTc (t + 1) ((le_max_right T1 Tc).trans (ht.trans (Nat.le_succ t)))).trans
          (hTc t ((le_max_right T1 Tc).trans ht)).symm
      rw [hseq_succ t]
      exact bcdStep_entry_le_of_obj_eq_zero_in hαβ hzero_in.1 hzero_in.2 X
        (hseq_feas t).1 (hseq_feas t).2 heq_obj
        (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
    · refine ⟨T1, le_rfl, fun t ht ↦ ?_⟩
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · refine ⟨fun i ↦ Fin.elim0 i, fun j r ↦ le_of_eq ?_⟩
        have h1 : (seq t).2 j r = quantize α β 0 := by
          rw [congr_fun hseq_def t, bcdIter_succ]
          exact bcdVSweep_eq_quantize_zero_of_isEmpty X _ _ j r
        have h2 : (seq (t + 1)).2 j r = quantize α β 0 := by
          rw [congr_fun hseq_def (t + 1), bcdIter_succ]
          exact bcdVSweep_eq_quantize_zero_of_isEmpty X _ _ j r
        exact h1.trans h2.symm
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · refine ⟨fun i r ↦ le_of_eq ?_, fun j ↦ Fin.elim0 j⟩
        have h1 : (seq t).1 i r = quantize α β 0 := by
          rw [congr_fun hseq_def t, bcdIter_succ]
          exact bcdUSweep_eq_quantize_zero_of_isEmpty X _ _ i r
        have h2 : (seq (t + 1)).1 i r = quantize α β 0 := by
          rw [congr_fun hseq_def (t + 1), bcdIter_succ]
          exact bcdUSweep_eq_quantize_zero_of_isEmpty X _ _ i r
        exact h1.trans h2.symm
      have hno0 : ∀ z : ℤ, z ∈ quantizedInterval α β → z ≠ 0 := fun z hz h0 ↦
        hzero_in (h0 ▸ hz)
      have hv_false : ∀ r : Fin R, vecNormSq (fun j ↦ ((seq t).2 j r : ℝ)) = 0 → False :=
        fun r h0 ↦
          hno0 _ ((hseq_feas t).2 ⟨0, hN⟩ r)
            (Int.cast_eq_zero.1 (congr_fun ((vecNormSq_eq_zero_iff _).1 h0) ⟨0, hN⟩))
      have hu1_false : ∀ r : Fin R,
          vecNormSq (fun i ↦ (bcdUSweep α β X (seq t).1 (seq t).2 i r : ℝ)) = 0 → False :=
        fun r h0 ↦ by
          have hU1_feas := bcdUSweep_isFeasibleFactor hαβ X (seq t).1 (seq t).2
          exact hno0 _ (hU1_feas ⟨0, hM⟩ r)
            (Int.cast_eq_zero.1 (congr_fun ((vecNormSq_eq_zero_iff _).1 h0) ⟨0, hM⟩))
      have hleU := qmfObj_bcdUSweep_le hαβ X (hseq_feas t).1 (seq t).2
      have hleV := qmfObj_bcdVSweep_le hαβ X (bcdUSweep α β X (seq t).1 (seq t).2) (hseq_feas t).2
      have heq_step : qmfObj X (bcdStep α β X (seq t)).1 (bcdStep α β X (seq t)).2 =
          qmfObj X (seq t).1 (seq t).2 := by
        rw [← hseq_succ t]
        exact hobj_const t ht
      have heqU : qmfObj X (bcdUSweep α β X (seq t).1 (seq t).2) (seq t).2 =
          qmfObj X (seq t).1 (seq t).2 := le_antisymm hleU (heq_step ▸ hleV)
      have heqV : qmfObj X (bcdUSweep α β X (seq t).1 (seq t).2) (bcdStep α β X (seq t)).2 =
          qmfObj X (bcdUSweep α β X (seq t).1 (seq t).2) (seq t).2 := heq_step.trans heqU.symm
      rw [hseq_succ t]
      exact ⟨foldl_updateCol_le_of_obj_eq hαβ X (seq t).2
          (fun r hv _ _ _ ↦ False.elim (hv_false r hv))
          (List.finRange R) (seq t).1 (hseq_feas t).1
          (fun r hv _ ↦ False.elim (hv_false r hv)) heqU,
        foldl_updateVCol_le_of_obj_eq hαβ X (bcdUSweep α β X (seq t).1 (seq t).2)
          (fun r hu _ _ _ ↦ False.elim (hu1_false r hu))
          (List.finRange R) (seq t).2 (hseq_feas t).2
          (fun r hu _ ↦ False.elim (hu1_false r hu)) heqV⟩
  rcases hmono_after with ⟨T2, _, hmono⟩
  rcases monotone_nat_bdd_eventually_const
    (fun s ↦ (∑ i : Fin M, ∑ r : Fin R, ((seq (T2 + s)).1 i r - α).toNat) +
      (∑ j : Fin N, ∑ r : Fin R, ((seq (T2 + s)).2 j r - α).toNat))
    (monotone_nat_of_le_succ fun s ↦ by
      have hm := hmono (T2 + s) (Nat.le_add_right T2 s)
      have hadd : T2 + (s + 1) = T2 + s + 1 := by omega
      rw [hadd]
      exact add_le_add
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
          Int.toNat_le_toNat (Int.sub_le_sub_right (hm.1 i r) α))
        (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
          Int.toNat_le_toNat (Int.sub_le_sub_right (hm.2 j r) α)))
    ((M * R + N * R) * (β - α).toNat)
    (fun s ↦ by
      have hfeas := hseq_feas (T2 + s)
      have hU_le := sum_toNat_sub_le_card_mul hfeas.1
      have hV_le := sum_toNat_sub_le_card_mul hfeas.2
      simp only [Fintype.card_fin] at hU_le hV_le
      nlinarith) with ⟨S0, hS0⟩
  have hstep_eq : ∀ s ≥ S0, seq (T2 + (s + 1)) = seq (T2 + s) := fun s hs ↦ by
    have hm := hmono (T2 + s) (Nat.le_add_right T2 s)
    have hadd : T2 + (s + 1) = T2 + s + 1 := by omega
    rw [hadd]
    have hfeas1 := hseq_feas (T2 + s)
    have hfeas2 := hseq_feas (T2 + s + 1)
    have hseq_eq := (hS0 (s + 1) (hs.trans (Nat.le_succ s))).trans (hS0 s hs).symm
    rw [hadd] at hseq_eq
    have hU_sum_le :
        (∑ i : Fin M, ∑ r : Fin R, ((seq (T2 + s)).1 i r - α).toNat) ≤
        (∑ i : Fin M, ∑ r : Fin R, ((seq (T2 + s + 1)).1 i r - α).toNat) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
        Int.toNat_le_toNat (Int.sub_le_sub_right (hm.1 i r) α)
    have hV_sum_le :
        (∑ j : Fin N, ∑ r : Fin R, ((seq (T2 + s)).2 j r - α).toNat) ≤
        (∑ j : Fin N, ∑ r : Fin R, ((seq (T2 + s + 1)).2 j r - α).toNat) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
        Int.toNat_le_toNat (Int.sub_le_sub_right (hm.2 j r) α)
    have hU_sum_eq :
        (∑ i : Fin M, ∑ r : Fin R, ((seq (T2 + s + 1)).1 i r - α).toNat) =
        (∑ i : Fin M, ∑ r : Fin R, ((seq (T2 + s)).1 i r - α).toNat) := by omega
    have hV_sum_eq :
        (∑ j : Fin N, ∑ r : Fin R, ((seq (T2 + s + 1)).2 j r - α).toNat) =
        (∑ j : Fin N, ∑ r : Fin R, ((seq (T2 + s)).2 j r - α).toNat) := by omega
    exact Prod.ext
      (matrix_eq_of_le_of_sum_toNat_eq
        (fun i r ↦ (hfeas1.1 i r).1) (fun i r ↦ (hfeas2.1 i r).1) hm.1 hU_sum_eq)
      (matrix_eq_of_le_of_sum_toNat_eq
        (fun j r ↦ (hfeas1.2 j r).1) (fun j r ↦ (hfeas2.2 j r).1) hm.2 hV_sum_eq)
  refine ⟨(seq (T2 + S0)).1, (seq (T2 + S0)).2, T2 + S0 + 1,
    (hseq_feas (T2 + S0)).1, (hseq_feas (T2 + S0)).2, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  have hrew : d + (T2 + S0 + 1) = (T2 + (S0 + d)) + 1 := by omega
  rw [hrew, ← congr_fun hseq_def (T2 + (S0 + d))]
  clear hrew
  induction d with
  | zero => simp
  | succ d ih =>
    have hrew2 : T2 + (S0 + (d + 1)) = T2 + (S0 + d + 1) := by omega
    rw [hrew2, hstep_eq (S0 + d) (Nat.le_add_right S0 d)]
    exact ih

/-- Convergence of the BCD algorithm (`Theorem 2`, `thm:convergence`): for any `X`, `α ≤ β`, and
initial `(U0, V0)`, all factor sequences generated by `Algorithm 1` are bounded and converge to a
feasible point `(U_star, V_star)` that is a locally optimal point of the QMF problem
`eq:qmf_problem` and a critical point of the extended-real surrogate problem `eq:qmf_surrogate`. -/
theorem thm_convergence {M N R : ℕ} {α β : ℤ} (hαβ : α ≤ β)
    (X : Matrix (Fin M) (Fin N) ℝ) (U0 : Matrix (Fin M) (Fin R) ℤ)
    (V0 : Matrix (Fin N) (Fin R) ℤ) :
    (∃ BU BV : ℝ, 0 ≤ BU ∧ 0 ≤ BV ∧
      (∀ k i r, |(intMatToReal (bcdIter α β X U0 V0 k).1 i r)| ≤ BU) ∧
      (∀ k j r, |(intMatToReal (bcdIter α β X U0 V0 k).2 j r)| ≤ BV)) ∧
    ∃ (U_star : Matrix (Fin M) (Fin R) ℤ) (V_star : Matrix (Fin N) (Fin R) ℤ),
      IsFeasibleFactor α β U_star ∧ IsFeasibleFactor α β V_star ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀, bcdIter α β X U0 V0 k = (U_star, V_star)) ∧
      Tendsto (fun k ↦ (intMatToReal (bcdIter α β X U0 V0 k).1,
          intMatToReal (bcdIter α β X U0 V0 k).2))
        atTop (𝓝 (intMatToReal U_star, intMatToReal V_star)) ∧
      IsQMFLocalMin X α β U_star V_star ∧
      (0 : (Matrix (Fin M) (Fin R) ℝ × Matrix (Fin N) (Fin R) ℝ) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun p : Matrix (Fin M) (Fin R) ℝ × Matrix (Fin N) (Fin R) ℝ ↦
            qmfSurrogateObj X α β p.1 p.2)
          (intMatToReal U_star, intMatToReal V_star) := by
  refine ⟨bcdIter_bounded hαβ X U0 V0, ?_⟩
  obtain ⟨U_star, V_star, K₀, hU, hV, hconst⟩ := bcdIter_eventually_const hαβ X U0 V0
  refine ⟨U_star, V_star, hU, hV, ⟨K₀, hconst⟩, tendsto_const_nhds.congr' ?_,
    isQMFLocalMin_of_isFeasibleFactor X hU hV,
    zero_mem_limitingSubdiff_qmfSurrogateObj X
      (isRealFeasibleFactor_intMatToReal_iff.2 hU)
      (isRealFeasibleFactor_intMatToReal_iff.2 hV)⟩
  filter_upwards [Filter.Ici_mem_atTop K₀] with k hk
  rw [hconst k hk]

end BCDConvergence

section NonVacuityAndCounterexample

/-- Concrete non-vacuous intended-domain witness with default quantization bounds `[-16, 15]`
(`sec:setup`), instantiating feasible rank-1 factor matrices, BCD monotonicity, finite-step
convergence to a local QMF minimizer, and bijective reshaping equivalences. -/
theorem qmf_intended_domain_witness :
    let α : ℤ := -16
    let β : ℤ := 15
    let U_init : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
    let V_init : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun j _ ↦ if j.val = 0 then 2 else 1
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.val = 0 then (if j.val = 0 then 6 else 4)
        else (if j.val = 0 then 3 else 2)
    let U_map : Matrix (Fin 1 × Fin 2) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
    let X_patch : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := Matrix.of fun _ _ ↦ 6
    IsFeasibleFactor α β U_init ∧ IsFeasibleFactor α β V_init ∧
      0 < qmfObj X U_init V_init ∧
      (∀ k, qmfObj X (bcdIter α β X U_init V_init (k + 1)).1
          (bcdIter α β X U_init V_init (k + 1)).2 ≤
        qmfObj X (bcdIter α β X U_init V_init k).1
          (bcdIter α β X U_init V_init k).2) ∧
      (∃ (U_star : Matrix (Fin 2) (Fin 1) ℤ) (V_star : Matrix (Fin 2) (Fin 1) ℤ),
        IsQMFLocalMin X α β U_star V_star ∧
        (∃ K₀ : ℕ, ∀ k ≥ K₀, bcdIter α β X U_init V_init k = (U_star, V_star))) ∧
      (factorMapEquiv (Fin 1) (Fin 2) (Fin 1) ℤ).symm
        ((factorMapEquiv (Fin 1) (Fin 2) (Fin 1) ℤ) U_map) = U_map ∧
      (patchifyEquiv (Fin 1) (Fin 1) (Fin 2) (Fin 2) ℝ).symm
        ((patchifyEquiv (Fin 1) (Fin 1) (Fin 2) (Fin 2) ℝ) X_patch) = X_patch := by
  intro α β U_init V_init X U_map X_patch
  have hαβ : α ≤ β := by decide
  have hU : IsFeasibleFactor α β U_init := by
    intro i k; rw [mem_quantizedInterval]; fin_cases i <;> fin_cases k <;> decide
  have hV : IsFeasibleFactor α β V_init := by
    intro i k; rw [mem_quantizedInterval]; fin_cases i <;> fin_cases k <;> decide
  have hpos : 0 < qmfObj X U_init V_init := by
    rw [qmfObj_def, frobeniusNormSq_def]
    simp [X, U_init, V_init, Fin.sum_univ_two, Matrix.mul_apply, intMatToReal_apply]
    norm_num
  have hanti : ∀ k, qmfObj X (bcdIter α β X U_init V_init (k + 1)).1
      (bcdIter α β X U_init V_init (k + 1)).2 ≤
      qmfObj X (bcdIter α β X U_init V_init k).1
        (bcdIter α β X U_init V_init k).2 :=
    fun k ↦ qmfObj_bcdIter_antitone hαβ X hU hV (Nat.le_succ k)
  obtain ⟨_, U_star, V_star, _, _, hconst, _, hloc, _⟩ := thm_convergence hαβ X U_init V_init
  exact ⟨hU, hV, hpos, hanti, ⟨U_star, V_star, hloc, hconst⟩,
    (factorMapEquiv _ _ _ _).symm_apply_apply U_map,
    (patchifyEquiv _ _ _ _ _).symm_apply_apply X_patch⟩

/-- Concrete non-vacuous witness instantiating Proposition 1 (`prop_assumptions_iterates_bounded`,
`prop_assumptions_full_grad_lipschitz`, `qmfSurrogateObj_isSubdiffKLFun`) and Proposition 2
(`prop_convergence` via `isPALMSequence_const_of_bcdFixedPoint`) on the default quantization
bounds `[-16, 15]`. -/
theorem qmf_surrogate_palm_witness :
    let α : ℤ := -16
    let β : ℤ := 15
    let U_init : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
    let V_init : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun j _ ↦ if j.val = 0 then 2 else 1
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.val = 0 then (if j.val = 0 then 6 else 4)
        else (if j.val = 0 then 3 else 2)
    let Useq : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ intMatToReal U_init
    let Vseq : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ intMatToReal V_init
    ((∀ k i s, Useq k i s ∈ Set.Icc (α : ℝ) (β : ℝ)) ∧
      (∀ k j s, Vseq k j s ∈ Set.Icc (α : ℝ) (β : ℝ)) ∧
      ∃ C₁ C₂ : ℝ, ∀ k,
        0 ≤ lipschitzModU (Vseq k) ∧ lipschitzModU (Vseq k) ≤ C₁ ∧
          0 ≤ lipschitzModV (Useq k) ∧ lipschitzModV (Useq k) ≤ C₂) ∧
    (∃ M > (0 : ℝ), ∀ (U₁ U₂ : Matrix (Fin 2) (Fin 1) ℝ) (V₁ V₂ : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ i k, U₁ i k ∈ Set.Icc (α : ℝ) (β : ℝ)) → (∀ i k, U₂ i k ∈ Set.Icc (α : ℝ) (β : ℝ)) →
      (∀ j k, V₁ j k ∈ Set.Icc (α : ℝ) (β : ℝ)) → (∀ j k, V₂ j k ∈ Set.Icc (α : ℝ) (β : ℝ)) →
        jointFrobeniusNorm (gradUObj X U₁ V₁ - gradUObj X U₂ V₂)
            (gradVObj X U₁ V₁ - gradVObj X U₂ V₂) ≤
          M * jointFrobeniusNorm (U₁ - U₂) (V₁ - V₂)) ∧
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
        qmfSurrogateObj X α β p.1 p.2) ∧
    (∃ (U_star : Matrix (Fin 2) (Fin 1) ℝ) (V_star : Matrix (Fin 2) (Fin 1) ℝ),
      IsRealFeasibleFactor α β U_star ∧ IsRealFeasibleFactor α β V_star ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀, (Useq k, Vseq k) = (U_star, V_star)) ∧
      Tendsto (fun k ↦ (Useq k, Vseq k)) atTop (𝓝 (U_star, V_star)) ∧
      (0 : (Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
            qmfSurrogateObj X α β p.1 p.2)
          (U_star, V_star)) := by
  intro α β U_init V_init X Useq Vseq
  have hαβ : α ≤ β := by decide
  have hU : IsFeasibleFactor α β U_init := by
    intro i k; rw [mem_quantizedInterval]; fin_cases i <;> fin_cases k <;> decide
  have hV : IsFeasibleFactor α β V_init := by
    intro i k; rw [mem_quantizedInterval]; fin_cases i <;> fin_cases k <;> decide
  have hUr : ∀ k, IsRealFeasibleFactor α β (Useq k) :=
    fun _ ↦ isRealFeasibleFactor_intMatToReal_iff.2 hU
  have hVr : ∀ k, IsRealFeasibleFactor α β (Vseq k) :=
    fun _ ↦ isRealFeasibleFactor_intMatToReal_iff.2 hV
  let c0 : ℝ := 2 * frobeniusNorm ((intMatToReal V_init)ᵀ * intMatToReal V_init) +
    2 * frobeniusNorm (gradUObj X (intMatToReal U_init) (intMatToReal V_init)) + 1
  let d0 : ℝ := 2 * frobeniusNorm ((intMatToReal U_init)ᵀ * intMatToReal U_init) +
    2 * frobeniusNorm (gradVObj X (intMatToReal U_init) (intMatToReal V_init)) + 1
  have hpalm : IsPALMSequence X α β (fun _ ↦ c0) (fun _ ↦ d0) Useq Vseq :=
    isPALMSequence_const_of_bcdFixedPoint X hU hV
  exact ⟨prop_assumptions_iterates_bounded hUr hVr,
    prop_assumptions_full_grad_lipschitz (r := Fin 1) X α β,
    qmfSurrogateObj_isSubdiffKLFun (r := Fin 1) X α β,
    prop_convergence hαβ hpalm⟩

/-- Compiling counterexample for `prop:assumptions` item 2 (`sections/appendix.tex`, lines 75--80):
the partial gradient `\nabla_U f_0(U, V) = 2(U V^{\mathsf{T}} - X) V` has Lipschitz modulus
`2 \|V^{\mathsf{T}} V\|_{\mathrm{F}}`, and the paper's stated bound
`\|V^{\mathsf{T}} V\|_{\mathrm{F}}` fails by a factor of `2` for `X = 0`, `V = I_1`, `U_1 = I_1`,
`U_2 = 0`. -/
theorem errata_partialGrad_lipschitz_factor_two_counterexample :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 0
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    frobeniusNorm (Vᵀ * V) * frobeniusNorm (U₁ - U₂) <
      frobeniusNorm (gradUObj X U₁ V - gradUObj X U₂ V) ∧
    frobeniusNorm (gradUObj X U₁ V - gradUObj X U₂ V) ≤
      lipschitzModU V * frobeniusNorm (U₁ - U₂) := by
  intro X V U₁ U₂
  have h1 : frobeniusNorm (Vᵀ * V) = 1 := by
    rw [frobeniusNorm_def, frobeniusNormSq_def]
    simp [V]
  have h2 : frobeniusNorm (U₁ - U₂) = 1 := by
    rw [frobeniusNorm_def, frobeniusNormSq_def]
    simp [U₁, U₂]
  have h3 : frobeniusNorm (gradUObj X U₁ V - gradUObj X U₂ V) = 2 := by
    rw [frobeniusNorm_def, frobeniusNormSq_def, gradUObj_def, gradUObj_def]
    simp [X, V, U₁, U₂]
  have h4 : lipschitzModU V = 2 := by
    rw [lipschitzModU_def, h1]
    norm_num
  rw [h1, h2, h3, h4]
  constructor <;> norm_num

end NonVacuityAndCounterexample

end Papers.arxiv_2408_12691
