module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Nguyen, Hassan Tavakoli, An Vuong,
   Thinh Nguyen, Bella Bose, "Cross-Domain Lossy Compression via Constrained Minimum Entropy
   Coupling", arXiv:2605.09833 (v1), https://arxiv.org/abs/2605.09833. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09833.BernoulliMEC
public import Papers.arxiv_2605_09833.ClassificationFormulation

/-!
# Four-Mapping Reduction for Bernoulli Classification-Constrained MEC

Reduction of the discrete Bernoulli rate- and classification-constrained minimum entropy coupling
problem with $U$-conditioned label constraint $H(S \mid Y, U) \le C$ (`iMECBRCCondU`) to the
four-variable optimization program `\eqref{MEC_B_R_C}` (`iMECBRCBernoulli4`).

## Main declarations

- `Papers.arxiv_2605_09833.BernMECBRC4Feasible`: feasibility predicate for the four-mapping
  Bernoulli classification optimization program `\eqref{MEC_B_R_C}`.
- `Papers.arxiv_2605_09833.iMECBRCBernoulli4`: supremum objective
  $\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}}^{(B)}(q_X, q_Y, R, C)$ over
  four-mapping Bernoulli distributions (`\eqref{MEC_B_R_C}`).
- `Papers.arxiv_2605_09833.bern4DetCoupling`,
  `Papers.arxiv_2605_09833.bern4DetCoupling_condUFeasible`: constructive embedding of any
  feasible four-mapping vector into a common-randomness coupling on `Fin 4 × Bool × Bool × Bool`.
- `Papers.arxiv_2605_09833.iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4`: exact equivalence
  `iMECBRCCondU (bernPMF qX) (bernPMF qY) (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C =`
  `iMECBRCBernoulli4 qX qY qS1 R C` for $0 < q_X < 1$.
- `Papers.arxiv_2605_09833.iMECBRC_bernPMF_le_iMECBRCBernoulli4`: upper bound
  `iMECBRC (bernPMF qX) (bernPMF qY) (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C ≤`
  `iMECBRCBernoulli4 qX qY qS1 R C`.

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Appendix C,
  Eq. `\eqref{MEC_B_R_C}` (`\eqref{rate_common_constraint_1_DRC}`–
  `\eqref{rate_common_constraint_5_DRC}`): `BernMECBRC4Feasible`, `iMECBRCBernoulli4`,
  `iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4`.

## Formalization Notes

Appendix C formulates the classification constraint as $H(S \mid Y, U) \le C$ (via the average
over $U$ of $H(S \mid f_u(X))$) while labeling it $H(S \mid Y) \le C$; this module proves the
exact reduction for `iMECBRCCondU` and the upper bound for Definition 2's `iMECBRC`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section PrivateHelpers

private lemma pmf_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 :=
  (tsum_fintype _).symm.trans p.tsum_coe

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    p.map f b = ∑ a : α, if b = f a then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> rfl

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

end PrivateHelpers

section FourMappingObjective

/-- Feasibility predicate for the four-mapping Bernoulli optimization problem
(Eq. `\eqref{MEC_B_R_C}`), where `p 0, p 1, p 2, p 3` correspond to $p_U(1), p_U(2), p_U(3),
p_U(4)$ for `bernDetMap 0, 1, 2, 3`. -/
@[expose] def BernMECBRC4Feasible (qX qY qS1 R C : ℝ) (p : Fin 4 → ℝ) : Prop :=
  Real.binEntropy qX * (p 0 + p 1) ≤ R ∧
  qX * p 0 + (1 - qX) * p 1 + p 3 = qY ∧
  (p 0 + p 1) * Real.binEntropy qS1 +
    (p 2 + p 3) * Real.binEntropy (bernClassificationM qX qS1) ≤ C ∧
  p 0 + p 1 + p 2 + p 3 = 1 ∧
  ∀ i : Fin 4, 0 ≤ p i

/-- Definitional unfolding of `BernMECBRC4Feasible`. -/
lemma bernMECBRC4Feasible_def (qX qY qS1 R C : ℝ) (p : Fin 4 → ℝ) :
    BernMECBRC4Feasible qX qY qS1 R C p =
      (Real.binEntropy qX * (p 0 + p 1) ≤ R ∧
        qX * p 0 + (1 - qX) * p 1 + p 3 = qY ∧
        (p 0 + p 1) * Real.binEntropy qS1 +
          (p 2 + p 3) * Real.binEntropy (bernClassificationM qX qS1) ≤ C ∧
        p 0 + p 1 + p 2 + p 3 = 1 ∧
        ∀ i : Fin 4, 0 ≤ p i) := rfl

/-- Four-mapping Bernoulli classification optimization objective
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}}^{(B)}(q_X, q_Y, R, C)$
(Eq. `\eqref{MEC_B_R_C}`). -/
@[expose] def iMECBRCBernoulli4 (qX qY qS1 R C : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
    v = bernMECBR4Obj qX qY p}

/-- Definitional unfolding of `iMECBRCBernoulli4`. -/
lemma iMECBRCBernoulli4_def (qX qY qS1 R C : ℝ) :
    iMECBRCBernoulli4 qX qY qS1 R C =
      sSup {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
        v = bernMECBR4Obj qX qY p} := rfl

/-- Upper bound `Real.binEntropy qY` on feasible objective values of `iMECBRCBernoulli4`. -/
lemma iMECBRCBernoulli4_bddAbove {qX qY qS1 R C : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) :
    BddAbove {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
      v = bernMECBR4Obj qX qY p} := by
  refine ⟨Real.binEntropy qY, ?_⟩
  rintro v ⟨p, ⟨_, _, _, hsum, hnonneg⟩, rfl⟩
  have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
  have h13 : Real.binEntropy (p 1 + p 3) ≥ 0 :=
    Real.binEntropy_nonneg (by linarith) (by linarith)
  have h03 : Real.binEntropy (p 0 + p 3) ≥ 0 :=
    Real.binEntropy_nonneg (by linarith) (by linarith)
  rw [bernMECBR4Obj_def]
  nlinarith [sub_nonneg.2 hqX1]

end FourMappingObjective

section DeterministicCouplingHelpers

private lemma bernDetMap_entropy (qX : unitInterval) (i : Fin 4) :
    pmfShannonEntropyReal ((bernPMF qX).map (bernDetMap i)) =
      if i = 0 ∨ i = 1 then Real.binEntropy (qX : ℝ) else 0 := by
  have hsum1 : bernPMF qX true + bernPMF qX false = 1 := by
    rw [bernPMF_true, bernPMF_false, ← ENNReal.ofReal_add qX.2.1 (sub_nonneg.2 qX.2.2),
      add_sub_cancel, ENNReal.ofReal_one]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · have hmap : (bernPMF qX).map (bernDetMap 0) = bernPMF qX := by
      ext b; rw [pmf_map_apply_fintype, Fintype.sum_bool]; cases b <;> simp
    rw [hmap, pmfShannonEntropyReal_bernPMF]; simp
  · have ht : (((bernPMF qX).map (bernDetMap 1)) true).toReal = 1 - (qX : ℝ) := by
      rw [pmf_map_apply_fintype, Fintype.sum_bool]; simp [sub_nonneg.2 qX.2.2]
    have hf : (((bernPMF qX).map (bernDetMap 1)) false).toReal = (qX : ℝ) := by
      rw [pmf_map_apply_fintype, Fintype.sum_bool]; simp [qX.2.1]
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool, ht, hf, ← Real.binEntropy_one_sub (qX : ℝ),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [add_comm]
  · have hmap : (bernPMF qX).map (bernDetMap 2) = PMF.pure false := by
      ext b; rw [pmf_map_apply_fintype, Fintype.sum_bool]; cases b
      · simp only [bernDetMap_two, ↓reduceIte, PMF.pure_apply]; exact hsum1
      · simp [bernDetMap_two]
    rw [hmap, pmfShannonEntropyReal_pure]; simp
  · have hmap : (bernPMF qX).map (bernDetMap 3) = PMF.pure true := by
      ext b; rw [pmf_map_apply_fintype, Fintype.sum_bool]; cases b
      · simp [bernDetMap_three]
      · simp only [bernDetMap_three, ↓reduceIte, PMF.pure_apply]; exact hsum1
    rw [hmap, pmfShannonEntropyReal_pure]; simp

private lemma ofReal_sum_four {p : Fin 4 → ℝ} (hnonneg : ∀ i, 0 ≤ p i) :
    ∑ i : Fin 4, ENNReal.ofReal (p i) = ENNReal.ofReal (p 0 + p 1 + p 2 + p 3) := by
  rw [Fin.sum_univ_four,
    ← ENNReal.ofReal_add (hnonneg 0) (hnonneg 1),
    ← ENNReal.ofReal_add (add_nonneg (hnonneg 0) (hnonneg 1)) (hnonneg 2),
    ← ENNReal.ofReal_add
      (add_nonneg (add_nonneg (hnonneg 0) (hnonneg 1)) (hnonneg 2)) (hnonneg 3)]

private def bscMarginalPMF (qX qS1 : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun s : Bool ↦
    if s then ENNReal.ofReal (bscMarginalProb qX qS1)
    else ENNReal.ofReal (bernClassificationM qX qS1)) (by
    rw [Fintype.sum_bool, bscMarginalProb_eq_one_sub_m]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hm := bernClassificationM_mem_Icc qX.2.1 qX.2.2 qS1.2.1 qS1.2.2
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hm.2) hm.1, sub_add_cancel, ENNReal.ofReal_one])

private lemma pmfShannonEntropyReal_bscMarginalPMF (qX qS1 : unitInterval) :
    pmfShannonEntropyReal (bscMarginalPMF qX qS1) =
      Real.binEntropy (bernClassificationM qX qS1) := by
  have hm := bernClassificationM_mem_Icc qX.2.1 qX.2.2 qS1.2.1 qS1.2.2
  simp only [bscMarginalPMF, pmfShannonEntropyReal_def, Fintype.sum_bool, PMF.ofFintype_apply,
    ↓reduceIte, Bool.false_eq_true, bscMarginalProb_eq_one_sub_m]
  rw [ENNReal.toReal_ofReal (sub_nonneg.2 hm.2), ENNReal.toReal_ofReal hm.1,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

private lemma bernPMF_bscChannel_sum (qX qS1 : unitInterval) (s : Bool) :
    bernPMF qX true * binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2 true s +
      bernPMF qX false * binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2 false s =
      bscMarginalPMF qX qS1 s := by
  cases s
  · simp only [bscMarginalPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, bernPMF_true,
      bernPMF_false, binarySymmetricChannel_apply, bernClassificationM_def]
    rw [← ENNReal.ofReal_mul qX.2.1,
      ← ENNReal.ofReal_mul (sub_nonneg.2 qX.2.2),
      ← ENNReal.ofReal_add (mul_nonneg qX.2.1 qS1.2.1)
        (mul_nonneg (sub_nonneg.2 qX.2.2) (sub_nonneg.2 qS1.2.2))]
    congr 1; ring
  · simp only [bscMarginalPMF, PMF.ofFintype_apply, ↓reduceIte, bernPMF_true, bernPMF_false,
      binarySymmetricChannel_apply, Bool.true_eq_false, bscMarginalProb_def]
    rw [← ENNReal.ofReal_mul qX.2.1,
      ← ENNReal.ofReal_mul (sub_nonneg.2 qX.2.2),
      ← ENNReal.ofReal_add (mul_nonneg qX.2.1 (sub_nonneg.2 qS1.2.2))
        (mul_nonneg (sub_nonneg.2 qX.2.2) qS1.2.1)]
    congr 1; ring

private def bernDetCoupling {U : Type*} [Fintype U] (qX : unitInterval)
    (pU : PMF U) (φ : U → Bool → Bool) : PMF (U × Bool × Bool × Bool) :=
  PMF.ofFintype
    (fun t : U × Bool × Bool × Bool ↦
      pU t.1 * bernPMF qX t.2.1 * (if t.2.2.1 = φ t.1 t.2.1 then 1 else 0) *
        (if t.2.2.2 = t.2.2.1 then 1 else 0))
    (by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (pmf_sum_eq_one pU)
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : Bool, (∑ bc : Bool × Bool,
          pU u * bernPMF qX x * (if bc.1 = φ u x then 1 else 0) *
            (if bc.2 = bc.1 then 1 else 0)) = pU u * bernPMF qX x := by
        intro x
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        cases φ u x <;> simp
      simp_rw [h1, ← Finset.mul_sum, pmf_sum_eq_one, mul_one])

private lemma bernDetCoupling_map_xy_apply {U : Type*} [Fintype U] (qX : unitInterval)
    (pU : PMF U) (φ : U → Bool → Bool) (x y : Bool) :
    ((bernDetCoupling qX pU φ).map (fun t ↦ (t.2.1, t.2.2.2))) (x, y) =
      bernPMF qX x * ∑ u : U, pU u * (if y = φ u x then 1 else 0) := by
  simp only [bernDetCoupling, pmf_map_apply_fintype, Fintype.sum_prod_type, PMF.ofFintype_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single x (fun a _ hxa ↦ Finset.sum_eq_zero fun z _ ↦
    Finset.sum_eq_zero fun d _ ↦ by
      have : (x, y) ≠ (a, d) := fun h ↦ hxa (Prod.mk.inj h).1.symm
      simp [this]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases Bool.dichotomy (φ u x) with hφ | hφ <;> cases y <;> simp [hφ, mul_comm]

private lemma bernDetCoupling_fst {U : Type*} [Fintype U] (qX : unitInterval)
    (pU : PMF U) (φ : U → Bool → Bool) :
    (bernDetCoupling qX pU φ).map (fun t ↦ t.2.1) = bernPMF qX := by
  ext x
  simp only [bernDetCoupling, pmf_map_apply_fintype, Fintype.sum_prod_type, PMF.ofFintype_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ a : Bool, (∑ u : U, ∑ z : Bool, ∑ y : Bool,
      if x = a then pU u * bernPMF qX a * (if z = φ u a then 1 else 0) *
        (if y = z then 1 else 0) else 0) = if x = a then bernPMF qX a else 0 := by
    intro a
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have h2 : ∀ u : U, (∑ z : Bool, ∑ y : Bool,
          pU u * bernPMF qX x * (if z = φ u x then 1 else 0) * (if y = z then 1 else 0)) =
          pU u * bernPMF qX x := by
        intro u; rw [Fintype.sum_bool, Fintype.sum_bool]; cases φ u x <;> simp
      simp_rw [h2, ← Finset.sum_mul, pmf_sum_eq_one, one_mul]
    · simp [hxa]
  simp_rw [h1]
  rw [Fintype.sum_bool]
  cases x <;> simp

private lemma bernDetCoupling_snd_true {U : Type*} [Fintype U] (qX : unitInterval)
    (pU : PMF U) (φ : U → Bool → Bool) :
    (bernDetCoupling qX pU φ).map (fun t ↦ t.2.2.2) true =
      ∑ u : U, pU u * ∑ x : Bool, bernPMF qX x * (if true = φ u x then 1 else 0) := by
  simp only [bernDetCoupling, pmf_map_apply_fintype, Fintype.sum_prod_type, PMF.ofFintype_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases Bool.dichotomy (φ u x) with hφ | hφ <;> simp [hφ]

private lemma bernDetCoupling_condEntropy_ZU {U : Type*} [Fintype U]
    (qX : unitInterval) (pU : PMF U) (φ : U → Bool → Bool) :
    pmfCondEntropy ((bernDetCoupling qX pU φ).map (fun t ↦ (t.2.2.1, t.1))) =
      ∑ u : U, (pU u).toReal * pmfShannonEntropyReal ((bernPMF qX).map (φ u)) := by
  classical
  have hk : ∀ z (u : U),
      ((bernDetCoupling qX pU φ).map (fun t ↦ (t.2.2.1, t.1))) (z, u) =
        pU u * ((bernPMF qX).map (φ u)) z := by
    intro z u
    simp only [bernDetCoupling, pmf_map_apply_fintype, Fintype.sum_prod_type, PMF.ofFintype_apply]
    rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hbu])
      (fun h ↦ (h (Finset.mem_univ u)).elim)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases z <;> rcases Bool.dichotomy (φ u x) with hφ | hφ <;> simp [hφ]
  exact pmfCondEntropy_kernel pU (fun u ↦ (bernPMF qX).map (φ u)) _ hk

private lemma bernDetCoupling_condEntropy_SYU {U : Type*} [Fintype U]
    (qX qS1 : unitInterval) (pU : PMF U) (φ : U → Bool → Bool) :
    pmfCondEntropy
        ((extendWithLabel (bernDetCoupling qX pU φ)
            (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2)).map
          (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) =
      ∑ u : U, (pU u).toReal *
        (if boolFunToFin4 (φ u) = 0 ∨ boolFunToFin4 (φ u) = 1 then
          Real.binEntropy (qS1 : ℝ)
        else Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ))) := by
  classical
  let Kchan : DiscreteChannel Bool Bool := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
  let pYU := (bernDetCoupling qX pU φ).map (fun t ↦ (t.2.2.2, t.1))
  let K : Bool × U → PMF Bool := fun ⟨y, u⟩ ↦
    match boolFunToFin4 (φ u) with
    | 0 => Kchan y
    | 1 => Kchan (!y)
    | 2 => bscMarginalPMF qX qS1
    | 3 => bscMarginalPMF qX qS1
  have hpYU_val : ∀ y u, pYU (y, u) =
      pU u * (∑ x : Bool, bernPMF qX x * (if y = φ u x then 1 else 0)) := by
    intro y u
    simp only [pYU, bernDetCoupling, pmf_map_apply_fintype, Fintype.sum_prod_type,
      PMF.ofFintype_apply]
    rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hbu])
      (fun h ↦ (h (Finset.mem_univ u)).elim)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases y <;> rcases Bool.dichotomy (φ u x) with hφ | hφ <;> simp [hφ]
  have hk : ∀ s (yw : Bool × U),
      ((extendWithLabel (bernDetCoupling qX pU φ) Kchan).map
        (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) (s, yw) = pYU yw * K yw s := by
    intro s ⟨y, u⟩
    rw [hpYU_val]
    simp only [extendWithLabel_apply, bernDetCoupling, pmf_map_apply_fintype,
      Fintype.sum_prod_type, PMF.ofFintype_apply]
    rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        simp [Ne.symm hbu]) (fun h ↦ (h (Finset.mem_univ u)).elim)]
    have hlhs : (∑ x : Bool, ∑ z : Bool, ∑ d : Bool, ∑ e : Bool,
        if (s, (y, u)) = (e, (d, u)) then pU u * bernPMF qX x *
          (if z = φ u x then 1 else 0) * (if d = z then 1 else 0) *
          Kchan x e else 0) =
        pU u * (∑ x : Bool, bernPMF qX x * (if y = φ u x then 1 else 0) * Kchan x s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      cases s <;> cases y <;> rcases Bool.dichotomy (φ u x) with hφ | hφ <;> simp [hφ, mul_assoc]
    rw [hlhs, mul_assoc]
    congr 1
    have hphi : ∀ x : Bool, φ u x = bernDetMap (boolFunToFin4 (φ u)) x :=
      fun x ↦ (congr_fun (bernDetMap_boolFunToFin4 (φ u)) x).symm
    have hc := fin4_cases (boolFunToFin4 (φ u))
    simp_rw [hphi]
    rcases hc with hc | hc | hc | hc
    · have hK : K (y, u) = Kchan y := by dsimp [K]; rw [hc]
      rw [hK, hc, Fintype.sum_bool, Fintype.sum_bool]
      cases y <;> simp
    · have hK : K (y, u) = Kchan (!y) := by dsimp [K]; rw [hc]
      rw [hK, hc, Fintype.sum_bool, Fintype.sum_bool]
      cases y <;> simp
    · have hK : K (y, u) = bscMarginalPMF qX qS1 := by dsimp [K]; rw [hc]
      rw [hK, hc, Fintype.sum_bool, Fintype.sum_bool]
      cases y
      · simp only [bernDetMap_two, ↓reduceIte, mul_one]
        have hsum : bernPMF qX true + bernPMF qX false = 1 := by
          rw [← Fintype.sum_bool]; exact pmf_sum_eq_one _
        rw [hsum, one_mul]
        exact bernPMF_bscChannel_sum qX qS1 s
      · simp
    · have hK : K (y, u) = bscMarginalPMF qX qS1 := by dsimp [K]; rw [hc]
      rw [hK, hc, Fintype.sum_bool, Fintype.sum_bool]
      cases y
      · simp
      · simp only [bernDetMap_three, ↓reduceIte, mul_one]
        have hsum : bernPMF qX true + bernPMF qX false = 1 := by
          rw [← Fintype.sum_bool]; exact pmf_sum_eq_one _
        rw [hsum, one_mul]
        exact bernPMF_bscChannel_sum qX qS1 s
  rw [pmfCondEntropy_kernel pYU K _ hk, Fintype.sum_prod_type, Finset.sum_comm]
  have hK_ent : ∀ (y : Bool) (u : U), pmfShannonEntropyReal (K (y, u)) =
      if boolFunToFin4 (φ u) = 0 ∨ boolFunToFin4 (φ u) = 1 then
        Real.binEntropy (qS1 : ℝ)
      else Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) := by
    intro y u
    have hc := fin4_cases (boolFunToFin4 (φ u))
    rcases hc with hc | hc | hc | hc
    · have hK : K (y, u) = Kchan y := by dsimp [K]; rw [hc]
      rw [hK, hc, pmfShannonEntropyReal_binarySymmetricChannel_eq_binEntropy]; simp
    · have hK : K (y, u) = Kchan (!y) := by dsimp [K]; rw [hc]
      rw [hK, hc, pmfShannonEntropyReal_binarySymmetricChannel_eq_binEntropy]; simp
    · have hK : K (y, u) = bscMarginalPMF qX qS1 := by dsimp [K]; rw [hc]
      rw [hK, hc, pmfShannonEntropyReal_bscMarginalPMF]; simp
    · have hK : K (y, u) = bscMarginalPMF qX qS1 := by dsimp [K]; rw [hc]
      rw [hK, hc, pmfShannonEntropyReal_bscMarginalPMF]; simp
  have hsum_y : ∀ u : U, (∑ y : Bool, (pYU (y, u)).toReal) = (pU u).toReal := by
    intro u
    have hsum_e : ∑ y : Bool, pYU (y, u) = pU u := by
      rw [Fintype.sum_bool, hpYU_val, hpYU_val, ← mul_add, ← Finset.sum_add_distrib]
      have h1 : ∀ x : Bool, bernPMF qX x * (if true = φ u x then 1 else 0) +
          bernPMF qX x * (if false = φ u x then 1 else 0) = bernPMF qX x := by
        intro x; rcases Bool.dichotomy (φ u x) with hφ | hφ <;> simp [hφ]
      simp_rw [h1, pmf_sum_eq_one, mul_one]
    rw [← hsum_e, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [hK_ent, ← Finset.sum_mul, hsum_y]

private lemma bernDetCoupling_mutualInfo {U : Type*} [Fintype U]
    (qX qY : unitInterval) (pU : PMF U) (φ : U → Bool → Bool)
    (hY : (bernDetCoupling qX pU φ).map (fun t ↦ t.2.2.2) = bernPMF qY) :
    let q0 := ∑ u : U, if φ u false = true then (pU u).toReal else 0
    let q1 := ∑ u : U, if φ u true = true then (pU u).toReal else 0
    pmfMutualInfo ((bernDetCoupling qX pU φ).map (fun t ↦ (t.2.1, t.2.2.2))) =
      Real.binEntropy (qY : ℝ) - (1 - (qX : ℝ)) * Real.binEntropy q0 -
        (qX : ℝ) * Real.binEntropy q1 := by
  intro q0 q1
  have hq0_le : q0 ≤ 1 :=
    (Finset.sum_le_sum fun u _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]).trans_eq
      (PMF.sum_toReal_eq_one pU)
  have hq1_le : q1 ≤ 1 :=
    (Finset.sum_le_sum fun u _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]).trans_eq
      (PMF.sum_toReal_eq_one pU)
  have hq0_nonneg : 0 ≤ q0 :=
    Finset.sum_nonneg fun u _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hq1_nonneg : 0 ≤ q1 :=
    Finset.sum_nonneg fun u _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hq0_ofReal : ENNReal.ofReal q0 = ∑ u : U, pU u * (if true = φ u false then 1 else 0) := by
    simp only [q0]
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    cases φ u false <;> simp [ENNReal.ofReal_toReal (pU.apply_ne_top u)]
  have hq1_ofReal : ENNReal.ofReal q1 = ∑ u : U, pU u * (if true = φ u true then 1 else 0) := by
    simp only [q1]
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    cases φ u true <;> simp [ENNReal.ofReal_toReal (pU.apply_ne_top u)]
  have h1q0_ofReal : ENNReal.ofReal (1 - q0) =
      ∑ u : U, pU u * (if false = φ u false then 1 else 0) := by
    have heq : (∑ u : U, pU u * (if false = φ u false then 1 else 0)) + ENNReal.ofReal q0 =
        ENNReal.ofReal (1 - q0) + ENNReal.ofReal q0 := by
      calc (∑ u : U, pU u * (if false = φ u false then 1 else 0)) + ENNReal.ofReal q0
          = ∑ u : U, (pU u * (if false = φ u false then 1 else 0) +
              pU u * (if true = φ u false then 1 else 0)) := by
            rw [hq0_ofReal, ← Finset.sum_add_distrib]
        _ = ∑ u : U, pU u := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            cases φ u false <;> simp
        _ = 1 := pmf_sum_eq_one pU
        _ = ENNReal.ofReal (1 - q0) + ENNReal.ofReal q0 := by
            rw [← ENNReal.ofReal_add (sub_nonneg.2 hq0_le) hq0_nonneg, sub_add_cancel,
              ENNReal.ofReal_one]
    exact (WithTop.add_right_cancel ENNReal.ofReal_ne_top heq).symm
  have h1q1_ofReal : ENNReal.ofReal (1 - q1) =
      ∑ u : U, pU u * (if false = φ u true then 1 else 0) := by
    have heq : (∑ u : U, pU u * (if false = φ u true then 1 else 0)) + ENNReal.ofReal q1 =
        ENNReal.ofReal (1 - q1) + ENNReal.ofReal q1 := by
      calc (∑ u : U, pU u * (if false = φ u true then 1 else 0)) + ENNReal.ofReal q1
          = ∑ u : U, (pU u * (if false = φ u true then 1 else 0) +
              pU u * (if true = φ u true then 1 else 0)) := by
            rw [hq1_ofReal, ← Finset.sum_add_distrib]
        _ = ∑ u : U, pU u := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            cases φ u true <;> simp
        _ = 1 := pmf_sum_eq_one pU
        _ = ENNReal.ofReal (1 - q1) + ENNReal.ofReal q1 := by
            rw [← ENNReal.ofReal_add (sub_nonneg.2 hq1_le) hq1_nonneg, sub_add_cancel,
              ENNReal.ofReal_one]
    exact (WithTop.add_right_cancel ENNReal.ofReal_ne_top heq).symm
  rw [pmfMutualInfo_eq_snd_sub_cond_swap, PMF.map_comp]
  have hsnd : (Prod.snd ∘ fun t : U × Bool × Bool × Bool ↦ (t.2.1, t.2.2.2)) =
      fun t ↦ t.2.2.2 := rfl
  rw [hsnd, hY, pmfShannonEntropyReal_bernPMF]
  let pYX := ((bernDetCoupling qX pU φ).map (fun t ↦ (t.2.1, t.2.2.2))).map Prod.swap
  let Kx : Bool → PMF Bool := fun x ↦
    if x then
      PMF.ofFintype (fun y : Bool ↦
        if y then ENNReal.ofReal q1 else ENNReal.ofReal (1 - q1)) (by
        rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hq1_nonneg (sub_nonneg.2 hq1_le), add_sub_cancel,
          ENNReal.ofReal_one])
    else
      PMF.ofFintype (fun y : Bool ↦
        if y then ENNReal.ofReal q0 else ENNReal.ofReal (1 - q0)) (by
        rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hq0_nonneg (sub_nonneg.2 hq0_le), add_sub_cancel,
          ENNReal.ofReal_one])
  have hk : ∀ y x, pYX (y, x) = bernPMF qX x * Kx x y := by
    intro y x
    simp only [pYX, bernDetCoupling, PMF.map_comp, pmf_map_apply_fintype,
      Fintype.sum_prod_type, PMF.ofFintype_apply, Function.comp_apply, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
    have h1 : ∀ a : Bool, (∑ u : U, ∑ z : Bool, ∑ d : Bool,
        if (y, x) = (d, a) then pU u * bernPMF qX a *
          (if z = φ u a then 1 else 0) * (if d = z then 1 else 0) else 0) =
        if x = a then bernPMF qX a * ∑ u : U, pU u * (if y = φ u a then 1 else 0) else 0 := by
      intro a
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Fintype.sum_bool, Fintype.sum_bool]
        cases y <;> rcases Bool.dichotomy (φ u x) with hφ | hφ <;> simp [hφ] <;> ring
      · simp [hxa]
    simp_rw [h1]
    rw [Fintype.sum_bool]
    have hpick : (if x = true then bernPMF qX true * ∑ u : U,
        pU u * (if y = φ u true then 1 else 0) else 0) +
        (if x = false then bernPMF qX false * ∑ u : U,
        pU u * (if y = φ u false then 1 else 0) else 0) =
        bernPMF qX x * ∑ u : U, pU u * (if y = φ u x then 1 else 0) := by
      cases x <;> simp
    rw [hpick]
    congr 1
    cases x <;> cases y <;>
      simp [Kx, PMF.ofFintype_apply, hq0_ofReal, hq1_ofReal, h1q0_ofReal, h1q1_ofReal]
  rw [pmfCondEntropy_kernel (bernPMF qX) Kx pYX hk, Fintype.sum_bool]
  simp only [toReal_bernPMF_true, toReal_bernPMF_false, Kx, ↓reduceIte, Bool.false_eq_true,
    pmfShannonEntropyReal_def, Fintype.sum_bool, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal hq1_nonneg, ENNReal.toReal_ofReal (sub_nonneg.2 hq1_le),
    ENNReal.toReal_ofReal hq0_nonneg, ENNReal.toReal_ofReal (sub_nonneg.2 hq0_le)]
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

private def bern4PMF (p : Fin 4 → ℝ) (hsum : p 0 + p 1 + p 2 + p 3 = 1)
    (hnonneg : ∀ i : Fin 4, 0 ≤ p i) : PMF (Fin 4) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [ofReal_sum_four hnonneg, hsum, ENNReal.ofReal_one])

private lemma bern4ToCoupling_props {qX qY qS1 : unitInterval} {R C : ℝ} {p : Fin 4 → ℝ}
    (hfeas : BernMECBRC4Feasible qX qY qS1 R C p) :
    let pUXZY := bernDetCoupling qX (bern4PMF p hfeas.2.2.2.1 hfeas.2.2.2.2) bernDetMap
    MECBRCCondUFeasible (bernPMF qX) (bernPMF qY)
      (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C pUXZY ∧
    pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) =
      bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
  rcases hfeas with ⟨hR, hmarg, hC, hsum, hnonneg⟩
  let pU := bern4PMF p hsum hnonneg
  let pUXZY := bernDetCoupling qX pU bernDetMap
  change MECBRCCondUFeasible (bernPMF qX) (bernPMF qY)
    (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C pUXZY ∧ _
  have hpU_apply : ∀ i : Fin 4, (pU i).toReal = p i :=
    fun i ↦ ENNReal.toReal_ofReal (hnonneg i)
  have hY : pUXZY.map (fun t ↦ t.2.2.2) = bernPMF qY := by
    have ht : pUXZY.map (fun t ↦ t.2.2.2) true = bernPMF qY true := by
      rw [bernDetCoupling_snd_true, Fin.sum_univ_four]
      simp only [pU, bern4PMF, PMF.ofFintype_apply, Fintype.sum_bool, bernDetMap_zero,
        bernDetMap_one, bernDetMap_two, bernDetMap_three, Bool.not_true, Bool.not_false,
        Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        bernPMF_true, bernPMF_false]
      rw [mul_comm (ENNReal.ofReal (p 0)), ← ENNReal.ofReal_mul qX.2.1,
        mul_comm (ENNReal.ofReal (p 1)), ← ENNReal.ofReal_mul (sub_nonneg.2 qX.2.2),
        ← ENNReal.ofReal_add qX.2.1 (sub_nonneg.2 qX.2.2), add_sub_cancel, ENNReal.ofReal_one,
        mul_one, ← ENNReal.ofReal_add (mul_nonneg qX.2.1 (hnonneg 0))
          (mul_nonneg (sub_nonneg.2 qX.2.2) (hnonneg 1)),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg qX.2.1 (hnonneg 0))
          (mul_nonneg (sub_nonneg.2 qX.2.2) (hnonneg 1))) (hnonneg 3)]
      exact congr_arg ENNReal.ofReal hmarg
    ext y
    cases y
    · have h1 : pUXZY.map (fun t ↦ t.2.2.2) false + pUXZY.map (fun t ↦ t.2.2.2) true = 1 := by
        rw [add_comm, ← Fintype.sum_bool, pmf_sum_eq_one]
      rw [ht] at h1
      rw [bernPMF_true] at h1
      rw [bernPMF_false]
      have h2 : ENNReal.ofReal (1 - (qY : ℝ)) + ENNReal.ofReal (qY : ℝ) = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.2 qY.2.2) qY.2.1, sub_add_cancel, ENNReal.ofReal_one]
      exact WithTop.add_right_cancel ENNReal.ofReal_ne_top (h1.trans h2.symm)
    · exact ht
  have hinM : IsInM (bernPMF qX) (bernPMF qY) pUXZY := by
    refine ⟨bernDetCoupling_fst qX pU bernDetMap, hY, pU,
      fun ⟨i, x⟩ ↦ PMF.pure (bernDetMap i x), fun ⟨_, z⟩ ↦ PMF.pure z, ?_⟩
    intro i x z y
    by_cases hz : z = bernDetMap i x <;> by_cases hy : y = z <;>
      simp [pUXZY, bernDetCoupling, PMF.pure_apply, hz, hy, eq_comm]
  have h2 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
  have h3 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
  have hZU : pmfCondEntropy (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) ≤ R := by
    rw [bernDetCoupling_condEntropy_ZU]
    simp_rw [hpU_apply, bernDetMap_entropy]
    rw [Fin.sum_univ_four]
    simp only [true_or, or_true, ↓reduceIte, h2, h3, mul_zero, add_zero]
    linarith
  have hSYU : pmfCondEntropy
      ((extendWithLabel pUXZY (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2)).map
        (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) ≤
      C := by
    rw [bernDetCoupling_condEntropy_SYU]
    have hcl : ∀ i : Fin 4, boolFunToFin4 (bernDetMap i) = i := boolFunToFin4_bernDetMap
    simp_rw [hpU_apply, hcl]
    rw [Fin.sum_univ_four]
    simp only [true_or, or_true, ↓reduceIte, h2, h3]
    linarith
  have hmi := bernDetCoupling_mutualInfo qX qY pU bernDetMap hY
  dsimp only at hmi
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hmi
  simp only [hpU_apply, bernDetMap_zero, bernDetMap_one, bernDetMap_two, bernDetMap_three,
    Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero] at hmi
  rw [bernMECBR4Obj_def]
  exact ⟨⟨⟨hinM, hZU⟩, hSYU⟩, hmi⟩

/-- Constructive common-randomness coupling `PMF (Fin 4 × Bool × Bool × Bool)` associated with
any non-negative four-mapping probability vector `p : Fin 4 → ℝ` summing to `1`. -/
def bern4DetCoupling (qX : unitInterval) (p : Fin 4 → ℝ)
    (hsum : p 0 + p 1 + p 2 + p 3 = 1) (hnonneg : ∀ i : Fin 4, 0 ≤ p i) :
    PMF (Fin 4 × Bool × Bool × Bool) :=
  bernDetCoupling qX (bern4PMF p hsum hnonneg) bernDetMap

/-- Pointwise mass formula for `bern4DetCoupling`. -/
lemma bern4DetCoupling_apply (qX : unitInterval) (p : Fin 4 → ℝ)
    (hsum : p 0 + p 1 + p 2 + p 3 = 1) (hnonneg : ∀ i : Fin 4, 0 ≤ p i)
    (u : Fin 4) (x z y : Bool) :
    bern4DetCoupling qX p hsum hnonneg (u, x, z, y) =
      ENNReal.ofReal (p u) * bernPMF qX x * (if z = bernDetMap u x then 1 else 0) *
        (if y = z then 1 else 0) := by
  simp only [bern4DetCoupling, bernDetCoupling, bern4PMF, PMF.ofFintype_apply]

/-- Pointwise `(X, Y)` joint marginal formula for `bern4DetCoupling`. -/
lemma bern4DetCoupling_map_xy_apply (qX : unitInterval) (p : Fin 4 → ℝ)
    (hsum : p 0 + p 1 + p 2 + p 3 = 1) (hnonneg : ∀ i : Fin 4, 0 ≤ p i) (x y : Bool) :
    ((bern4DetCoupling qX p hsum hnonneg).map (fun t ↦ (t.2.1, t.2.2.2))) (x, y) =
      bernPMF qX x * ∑ i : Fin 4, ENNReal.ofReal (p i) * (if y = bernDetMap i x then 1 else 0) :=
  bernDetCoupling_map_xy_apply qX (bern4PMF p hsum hnonneg) bernDetMap x y

/-- Any four-mapping vector `p` satisfying `BernMECBR4Feasible` yields a coupling
`bern4DetCoupling qX p ...` feasible for `MECBRFeasible` with matching objective value. -/
lemma bern4DetCoupling_mecbrFeasible (qX qY : unitInterval) {R : ℝ} {p : Fin 4 → ℝ}
    (hfeas : BernMECBR4Feasible (qX : ℝ) (qY : ℝ) R p) :
    MECBRFeasible (bernPMF qX) (bernPMF qY) R
      (bern4DetCoupling qX p hfeas.2.2.1 hfeas.2.2.2) ∧
    pmfMutualInfo ((bern4DetCoupling qX p hfeas.2.2.1 hfeas.2.2.2).map
        (fun t ↦ (t.2.1, t.2.2.2))) =
      bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
  let qS1 : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  have h4 : BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R 1 p := by
    refine ⟨hfeas.1, hfeas.2.1, ?_, hfeas.2.2.1, hfeas.2.2.2⟩
    have hm := bernClassificationM_mem_Icc qX.2.1 qX.2.2 qS1.2.1 qS1.2.2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h1 : Real.binEntropy (qS1 : ℝ) ≤ 1 := Real.binEntropy_le_log_two.trans hlog2
    have h2 : Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) ≤ 1 :=
      Real.binEntropy_le_log_two.trans hlog2
    nlinarith [hfeas.2.2.2 0, hfeas.2.2.2 1, hfeas.2.2.2 2, hfeas.2.2.2 3, hfeas.2.2.1]
  obtain ⟨hcondU, hmi⟩ := bern4ToCoupling_props h4
  exact ⟨hcondU.1, hmi⟩

/-- Any four-mapping vector `p` satisfying `BernMECBRC4Feasible` yields a coupling
`bern4DetCoupling qX p ...` feasible for `MECBRCCondUFeasible` with matching objective value. -/
lemma bern4DetCoupling_condUFeasible (qX qY qS1 : unitInterval) {R C : ℝ} {p : Fin 4 → ℝ}
    (hfeas : BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p) :
    MECBRCCondUFeasible (bernPMF qX) (bernPMF qY)
      (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C
      (bern4DetCoupling qX p hfeas.2.2.2.1 hfeas.2.2.2.2) ∧
    pmfMutualInfo ((bern4DetCoupling qX p hfeas.2.2.2.1 hfeas.2.2.2.2).map
        (fun t ↦ (t.2.1, t.2.2.2))) =
      bernMECBR4Obj (qX : ℝ) (qY : ℝ) p :=
  bern4ToCoupling_props hfeas

end DeterministicCouplingHelpers

section ReductionTheorem

private lemma prod_indicator_eval {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (K : A → PMF B) (a₀ : A) (b₀ : B) :
    (∑ f : A → B, (if b₀ = f a₀ then 1 else 0) * ∏ a : A, K a (f a)) = K a₀ b₀ := by
  let g : A → B → ℝ≥0∞ := fun a b ↦
    if a = a₀ then (if b₀ = b then 1 else 0) * K a b else K a b
  have hrew : ∀ f : A → B, (if b₀ = f a₀ then 1 else 0) * ∏ a : A, K a (f a) =
      ∏ a : A, g a (f a) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
    simp only [g, ↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp [Finset.ne_of_mem_erase ha]
  simp_rw [hrew]
  rw [← Fintype.prod_sum g]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
  have h1 : (∑ b : B, g a₀ b) = K a₀ b₀ := by
    simp only [g, ↓reduceIte]
    rw [Finset.sum_eq_single b₀ (fun b _ hbb ↦ by simp [Ne.symm hbb])
      (fun h ↦ (h (Finset.mem_univ b₀)).elim)]
    simp
  have h2 : (∏ a ∈ Finset.univ.erase a₀, ∑ b : B, g a b) = 1 := by
    refine Finset.prod_eq_one fun a ha ↦ ?_
    simp [g, Finset.ne_of_mem_erase ha, pmf_sum_eq_one]
  rw [h1, h2, mul_one]

private lemma extendWithLabel_map_syu_apply {U X Z Y S : Type*}
    [Fintype U] [Fintype X] [Fintype Z] [Fintype Y] [Fintype S]
    (p : PMF (U × X × Z × Y)) (K : X → PMF S) (s : S) (y : Y) (u : U) :
    ((extendWithLabel p K).map (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) (s, y, u) =
      ∑ x : X, ∑ z : Z, p (u, x, z, y) * K x s := by
  classical
  rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, extendWithLabel_apply]
  refine (Finset.sum_eq_single u
    (fun a _ hau ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff]; intro h
        exact (hau (Prod.mk.inj (Prod.mk.inj h).2).2.symm).elim)
    (fun h ↦ (h (Finset.mem_univ u)).elim)).trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single y (fun b _ hby ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [ite_eq_right_iff]; intro h
      exact (hby (Prod.mk.inj (Prod.mk.inj h).2).1.symm).elim)
    (fun h ↦ (h (Finset.mem_univ y)).elim)]
  rw [Finset.sum_eq_single s (fun c _ hcs ↦ by simp [Ne.symm hcs])
    (fun h ↦ (h (Finset.mem_univ s)).elim)]
  simp

/-- Core four-mapping reduction from any `MECBRFeasible` Bernoulli coupling to a four-mapping
probability vector `p : Fin 4 → ℝ` preserving rate feasibility, `(X, Y)` joint law (via
`bern4DetCoupling`), mutual information, and the Appendix C $H(S \mid Y, U)$ lower bound. -/
lemma bern_mecbr_reduce_to_four {U Z : Type} [Fintype U] [Fintype Z]
    {qX qY : unitInterval} (qS1 : unitInterval) {R : ℝ}
    {pUXZY : PMF (U × Bool × Z × Bool)}
    (hfeas : MECBRFeasible (bernPMF qX) (bernPMF qY) R pUXZY) :
    ∃ p : Fin 4 → ℝ,
      BernMECBR4Feasible (qX : ℝ) (qY : ℝ) R p ∧
      (p 0 + p 1) * Real.binEntropy (qS1 : ℝ) +
        (p 2 + p 3) * Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) ≤
        pmfCondEntropy ((extendWithLabel pUXZY
          (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2)).map
          (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) ∧
      (∃ (hsum : p 0 + p 1 + p 2 + p 3 = 1) (hnonneg : ∀ i : Fin 4, 0 ≤ p i),
        pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)) =
          (bern4DetCoupling qX p hsum hnonneg).map (fun t ↦ (t.2.1, t.2.2.2))) ∧
      pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) =
        bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
  classical
  let Kchan : DiscreteChannel Bool Bool := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
  rcases hfeas with ⟨⟨hX, hY, pU, pZ_XU, pY_ZU, hfac⟩, hR⟩
  let V₁ := (U × Bool) → Z
  let V₂ := (U × Z) → Bool
  let pV₁ : PMF V₁ := PMF.ofFintype (fun f ↦ ∏ a : U × Bool, pZ_XU a (f a)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun a _ ↦ pmf_sum_eq_one (pZ_XU a))
  let pV₂ : PMF V₂ := PMF.ofFintype (fun g ↦ ∏ b : U × Z, pY_ZU b (g b)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun b _ ↦ pmf_sum_eq_one (pY_ZU b))
  let U' := U × V₁ × V₂
  let pU' : PMF U' := PMF.ofFintype (fun w : U' ↦ pU w.1 * pV₁ w.2.1 * pV₂ w.2.2) (by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ u : U, (∑ fg : V₁ × V₂, pU u * pV₁ fg.1 * pV₂ fg.2) = pU u := by
      intro u
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, pmf_sum_eq_one pV₂, mul_one]
      rw [← Finset.mul_sum, pmf_sum_eq_one pV₁, mul_one]
    simp_rw [h1, pmf_sum_eq_one pU])
  let detPhi : U' → Bool → Bool := fun w x ↦ w.2.2 (w.1, w.2.1 (w.1, x))
  let p : Fin 4 → ℝ := fun i ↦
    ∑ w : U', if boolFunToFin4 (detPhi w) = i then (pU' w).toReal else 0
  have hp_nonneg : ∀ i : Fin 4, 0 ≤ p i := fun i ↦
    Finset.sum_nonneg fun w _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hp_sum : p 0 + p 1 + p 2 + p 3 = 1 := by
    rw [← Fin.sum_univ_four p]
    simp only [p]
    rw [Finset.sum_comm]
    have h1 : ∀ w : U', (∑ i : Fin 4,
        if boolFunToFin4 (detPhi w) = i then (pU' w).toReal else 0) = (pU' w).toReal := by
      intro w
      rw [Finset.sum_eq_single (boolFunToFin4 (detPhi w))
        (fun i _ hi ↦ by simp [Ne.symm hi]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    simp_rw [h1, PMF.sum_toReal_eq_one]
  let pU'XZY : PMF (U' × Bool × Z × Bool) :=
    PMF.ofFintype (fun t : U' × Bool × Z × Bool ↦
      pU' t.1 * bernPMF qX t.2.1 * (if t.2.2.1 = t.1.2.1 (t.1.1, t.2.1) then 1 else 0) *
        (if t.2.2.2 = t.1.2.2 (t.1.1, t.2.2.1) then 1 else 0))
      (by
        rw [Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans (pmf_sum_eq_one pU')
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : Bool, (∑ zy : Z × Bool,
            pU' w * bernPMF qX x * (if zy.1 = w.2.1 (w.1, x) then 1 else 0) *
              (if zy.2 = w.2.2 (w.1, zy.1) then 1 else 0)) = pU' w * bernPMF qX x := by
          intro x
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (w.2.1 (w.1, x))
            (fun z _ hz ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hz])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          rw [Fintype.sum_bool]
          rcases Bool.dichotomy (w.2.2 (w.1, w.2.1 (w.1, x))) with h2 | h2 <;> simp [h2]
        simp_rw [h1, ← Finset.mul_sum, pmf_sum_eq_one, mul_one])
  have hproj_orig : pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2)) = pUXZY := by
    ext ⟨u, x, z, y⟩
    rw [hfac]
    simp only [pU'XZY, pU', pmf_map_apply_fintype, PMF.ofFintype_apply]
    dsimp only [U', V₁, V₂]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (fun a _ hau ↦ Finset.sum_eq_zero fun f _ ↦
      Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
      Finset.sum_eq_zero fun d _ ↦ by
        have hne : (u, x, z, y) ≠ (a, b, c, d) := fun h ↦
          hau (Prod.mk.inj h).1.symm
        simp [hne]) (fun h ↦ (h (Finset.mem_univ u)).elim)]
    have hinner : ∀ (f : V₁) (g : V₂),
        (∑ b : Bool, ∑ c : Z, ∑ d : Bool,
          if (u, x, z, y) = (u, b, c, d) then pU u * pV₁ f * pV₂ g * bernPMF qX b *
            (if c = f (u, b) then 1 else 0) * (if d = g (u, c) then 1 else 0) else 0) =
        pU u * bernPMF qX x * ((if z = f (u, x) then 1 else 0) * pV₁ f) *
          ((if y = g (u, z) then 1 else 0) * pV₂ g) := by
      intro f g
      rw [Finset.sum_eq_single x (fun b _ hxb ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun d _ ↦ by
          have hne : (u, x, z, y) ≠ (u, b, c, d) := fun h ↦
            hxb (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          simp [hne]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
      rw [Finset.sum_eq_single z (fun c _ hcz ↦ Finset.sum_eq_zero fun d _ ↦ by
        have hne : (u, x, z, y) ≠ (u, x, c, d) := fun h ↦
          hcz (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
        simp [hne]) (fun h ↦ (h (Finset.mem_univ z)).elim)]
      rw [Fintype.sum_bool]
      cases y <;> simp <;> ac_rfl
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum, mul_assoc]
    dsimp only [pV₁, pV₂]
    simp only [PMF.ofFintype_apply]
    rw [prod_indicator_eval pZ_XU (u, x) z, prod_indicator_eval pY_ZU (u, z) y, ← mul_assoc]
  have hdet_eq : pU'XZY.map (fun t ↦ (t.1, t.2.1, t.2.2.2, t.2.2.2)) =
      bernDetCoupling qX pU' detPhi := by
    ext ⟨w, x, z, y⟩
    simp only [pU'XZY, bernDetCoupling, pmf_map_apply_fintype, Fintype.sum_prod_type,
      PMF.ofFintype_apply]
    rw [Finset.sum_eq_single w (fun a _ haw ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm haw])
      (fun h ↦ (h (Finset.mem_univ w)).elim)]
    rw [Finset.sum_eq_single x (fun b _ hxb ↦ Finset.sum_eq_zero fun c _ ↦
      Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hxb]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
    rw [Finset.sum_eq_single (w.2.1 (w.1, x))
      (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hc])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Fintype.sum_bool]
    rcases Bool.dichotomy (detPhi w x) with hφ | hφ
    · have hφ' : w.2.2 (w.1, w.2.1 (w.1, x)) = false := hφ
      cases z <;> cases y <;> simp [hφ, hφ']
    · have hφ' : w.2.2 (w.1, w.2.1 (w.1, x)) = true := hφ
      cases z <;> cases y <;> simp [hφ, hφ']
  have hXY_eq : (bernDetCoupling qX pU' detPhi).map (fun t ↦ (t.2.1, t.2.2.2)) =
      pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)) := by
    rw [← hdet_eq, ← hproj_orig, PMF.map_comp, PMF.map_comp]; rfl
  have hZU'_le : pmfCondEntropy (pU'XZY.map (fun t ↦ (t.2.2.1, t.1))) ≤ R := by
    let q := pU'XZY.map (fun t ↦ (t.2.2.1, t.1))
    have hle := pmfCondEntropy_le_map_snd q (fun w : U' ↦ w.1)
    have hmap : q.map (Prod.map id (fun w : U' ↦ w.1)) =
        pUXZY.map (fun t ↦ (t.2.2.1, t.1)) := by
      rw [← hproj_orig, PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap] at hle
    exact hle.trans hR
  have hYU'_le : pmfCondEntropy ((bernDetCoupling qX pU' detPhi).map (fun t ↦ (t.2.2.1, t.1))) ≤
      R := by
    rw [bernDetCoupling_condEntropy_ZU]
    have hZU'_eq : pmfCondEntropy (pU'XZY.map (fun t ↦ (t.2.2.1, t.1))) =
        ∑ w : U', (pU' w).toReal *
          pmfShannonEntropyReal ((bernPMF qX).map (fun x ↦ w.2.1 (w.1, x))) := by
      have hk : ∀ z (w : U'), (pU'XZY.map (fun t ↦ (t.2.2.1, t.1))) (z, w) =
          pU' w * ((bernPMF qX).map (fun x ↦ w.2.1 (w.1, x))) z := by
        intro z w
        simp only [pU'XZY, pmf_map_apply_fintype, Fintype.sum_prod_type, PMF.ofFintype_apply]
        rw [Finset.sum_eq_single w (fun a _ haw ↦ Finset.sum_eq_zero fun x _ ↦
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm haw])
          (fun h ↦ (h (Finset.mem_univ w)).elim)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single z
          (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ by
            have hne : (z, w) ≠ (c, w) := fun h ↦ hc (Prod.mk.inj h).1.symm
            simp [hne])
          (fun h ↦ (h (Finset.mem_univ z)).elim)]
        rw [Fintype.sum_bool]
        rcases Bool.dichotomy (w.2.2 (w.1, z)) with h2 | h2 <;> simp [h2]
      exact pmfCondEntropy_kernel pU' (fun w ↦ (bernPMF qX).map (fun x ↦ w.2.1 (w.1, x))) _ hk
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans (hZU'_eq ▸ hZU'_le)
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hcomp : (bernPMF qX).map (detPhi w) =
        ((bernPMF qX).map (fun x ↦ w.2.1 (w.1, x))).map (fun z ↦ w.2.2 (w.1, z)) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp]
    exact pmfShannonEntropyReal_map_le _ _
  have hrate_p : Real.binEntropy (qX : ℝ) * (p 0 + p 1) ≤ R := by
    rw [bernDetCoupling_condEntropy_ZU] at hYU'_le
    have hsum_split : ∑ w : U', (pU' w).toReal *
        pmfShannonEntropyReal ((bernPMF qX).map (detPhi w)) =
        Real.binEntropy (qX : ℝ) * (p 0 + p 1) := by
      have hmap_eq : ∀ w : U', (bernPMF qX).map (detPhi w) =
          (bernPMF qX).map (bernDetMap (boolFunToFin4 (detPhi w))) := by
        intro w; congr 1; exact (bernDetMap_boolFunToFin4 (detPhi w)).symm
      have hterm : ∀ w : U',
          (pU' w).toReal * pmfShannonEntropyReal ((bernPMF qX).map (detPhi w)) =
            Real.binEntropy (qX : ℝ) *
              ((if boolFunToFin4 (detPhi w) = 0 then (pU' w).toReal else 0) +
               (if boolFunToFin4 (detPhi w) = 1 then (pU' w).toReal else 0)) := by
        intro w
        rw [hmap_eq, bernDetMap_entropy]
        rcases fin4_cases (boolFunToFin4 (detPhi w)) with hc | hc | hc | hc <;>
          simp [hc, mul_comm]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      dsimp only [p]
    linarith
  have hSYU'_le : pmfCondEntropy
      ((extendWithLabel (bernDetCoupling qX pU' detPhi) Kchan).map
        (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) ≤
      pmfCondEntropy ((extendWithLabel pUXZY Kchan).map
        (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) := by
    have hmap_det :
        (extendWithLabel (bernDetCoupling qX pU' detPhi) Kchan).map
          (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1))) =
        (extendWithLabel pU'XZY Kchan).map
          (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1))) := by
      rw [← hdet_eq]
      ext ⟨s, y, w⟩
      rw [extendWithLabel_map_syu_apply, extendWithLabel_map_syu_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [← Finset.sum_mul]
      congr 1
      have hsum_z' : (∑ z' : Bool, (pU'XZY.map (fun t ↦ (t.1, t.2.1, t.2.2.2, t.2.2.2)))
          (w, x, z', y)) = ∑ z : Z, pU'XZY (w, x, z, y) := by
        simp_rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single w (fun a _ haw ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by
            split_ifs with h
            · exact (haw (Prod.mk.inj h).1.symm).elim
            · rfl)
          (fun h ↦ (h (Finset.mem_univ w)).elim)]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single x (fun b _ hxb ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            split_ifs with h
            · exact (hxb (Prod.mk.inj (Prod.mk.inj h).2).1.symm).elim
            · rfl)
          (fun h ↦ (h (Finset.mem_univ x)).elim)]
        rw [Fintype.sum_bool]
        cases y
        · refine (congr_arg₂ (· + ·) ?_ ?_).trans (zero_add _)
          · refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
            split_ifs with h
            · have h2 := Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2
              have : (true : Bool) = false := h2.1.trans h2.2.symm
              contradiction
            · rfl
          · refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Fintype.sum_bool]
            simp
        · refine (congr_arg₂ (· + ·) ?_ ?_).trans (add_zero _)
          · refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Fintype.sum_bool]
            simp
          · refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
            split_ifs with h
            · have h2 := Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2
              have : (false : Bool) = true := h2.1.trans h2.2.symm
              contradiction
            · rfl
      exact hsum_z'
    rw [hmap_det]
    let q := (extendWithLabel pU'XZY Kchan).map
      (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))
    have hle := pmfCondEntropy_le_map_snd q (Prod.map id (fun w : U' ↦ w.1))
    have hmap : q.map (Prod.map id (Prod.map id (fun w : U' ↦ w.1))) =
        (extendWithLabel pUXZY Kchan).map
          (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1))) := by
      rw [← hproj_orig]
      ext ⟨s, y, u⟩
      rw [pmf_map_apply_fintype, extendWithLabel_map_syu_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hLHS : (∑ s' : Bool, ∑ y' : Bool, ∑ w : U',
          if (s, y, u) = (Prod.map id (Prod.map id fun w : U' ↦ w.1)) (s', y', w)
          then q (s', y', w) else 0) =
          ∑ w : U', if u = w.1 then ∑ x : Bool, ∑ z : Z,
            pU'XZY (w, x, z, y) * Kchan x s else 0 := by
        rw [Finset.sum_eq_single s (fun a _ has ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm has])
          (fun h ↦ (h (Finset.mem_univ s)).elim)]
        rw [Finset.sum_eq_single y (fun b _ hby ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Ne.symm hby]) (fun h ↦ (h (Finset.mem_univ y)).elim)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hu : u = w.1
        · simp only [hu, Prod.map_apply, id_eq, ↓reduceIte]
          exact extendWithLabel_map_syu_apply pU'XZY Kchan s y w
        · simp [hu]
      have hRHS : (∑ x : Bool, ∑ z : Z,
          (pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2))) (u, x, z, y) *
            Kchan x s) =
          ∑ w : U', if u = w.1 then ∑ x : Bool, ∑ z : Z,
            pU'XZY (w, x, z, y) * Kchan x s else 0 := by
        have hp_eval : ∀ (x : Bool) (z : Z),
            (pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2))) (u, x, z, y) =
              ∑ w : U', if u = w.1 then pU'XZY (w, x, z, y) else 0 := by
          intro x z
          rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hu : u = w.1
          · simp only [hu, ↓reduceIte, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x (fun b _ hxb ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by
                rw [ite_eq_right_iff]; intro h
                exact (hxb (Prod.mk.inj (Prod.mk.inj h).2).1.symm).elim)
              (fun h ↦ (h (Finset.mem_univ x)).elim)]
            rw [Finset.sum_eq_single z (fun c _ hzc ↦ Finset.sum_eq_zero fun _ _ ↦ by
                rw [ite_eq_right_iff]; intro h
                exact (hzc (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm).elim)
              (fun h ↦ (h (Finset.mem_univ z)).elim)]
            rw [Fintype.sum_bool]
            cases y <;> simp
          · simp only [hu, ↓reduceIte, Fintype.sum_prod_type]
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by
                rw [ite_eq_right_iff]
                intro h
                exact (hu (Prod.mk.inj h).1).elim
        simp_rw [hp_eval, Finset.sum_mul]
        have hstep : ∀ x : Bool, (∑ z : Z, ∑ w : U',
            (if u = w.1 then pU'XZY (w, x, z, y) else 0) * Kchan x s) =
            ∑ w : U', ∑ z : Z,
              (if u = w.1 then pU'XZY (w, x, z, y) * Kchan x s else 0) := by
          intro x
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hu : u = w.1 <;> simp [hu]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hu : u = w.1 <;> simp [hu]
      exact hLHS.trans hRHS.symm
    rw [hmap] at hle
    exact hle
  have hclass_p : (p 0 + p 1) * Real.binEntropy (qS1 : ℝ) +
      (p 2 + p 3) * Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) ≤
      pmfCondEntropy ((extendWithLabel pUXZY Kchan).map
        (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) := by
    rw [bernDetCoupling_condEntropy_SYU] at hSYU'_le
    have hsum_split : (∑ w : U', (pU' w).toReal *
        (if boolFunToFin4 (detPhi w) = 0 ∨ boolFunToFin4 (detPhi w) = 1 then
          Real.binEntropy (qS1 : ℝ)
        else Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)))) =
        (p 0 + p 1) * Real.binEntropy (qS1 : ℝ) +
          (p 2 + p 3) * Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) := by
      have hterm : ∀ w : U', (pU' w).toReal *
          (if boolFunToFin4 (detPhi w) = 0 ∨ boolFunToFin4 (detPhi w) = 1 then
            Real.binEntropy (qS1 : ℝ)
          else Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ))) =
          ((if boolFunToFin4 (detPhi w) = 0 then (pU' w).toReal else 0) +
           (if boolFunToFin4 (detPhi w) = 1 then (pU' w).toReal else 0)) *
            Real.binEntropy (qS1 : ℝ) +
          ((if boolFunToFin4 (detPhi w) = 2 then (pU' w).toReal else 0) +
           (if boolFunToFin4 (detPhi w) = 3 then (pU' w).toReal else 0)) *
            Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) := by
        intro w
        rcases fin4_cases (boolFunToFin4 (detPhi w)) with hc | hc | hc | hc <;> simp [hc]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      dsimp only [p]
    linarith
  have hY_det : (bernDetCoupling qX pU' detPhi).map (fun t ↦ t.2.2.2) = bernPMF qY := by
    have h1 : (bernDetCoupling qX pU' detPhi).map (fun t ↦ t.2.2.2) =
        ((bernDetCoupling qX pU' detPhi).map (fun t ↦ (t.2.1, t.2.2.2))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    have h2 : pUXZY.map (fun t ↦ t.2.2.2) =
        (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [h1, hXY_eq, ← h2, hY]
  have hq0_eq : (∑ w : U', if detPhi w false = true then (pU' w).toReal else 0) = p 1 + p 3 := by
    simp only [p, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hphi : detPhi w false = bernDetMap (boolFunToFin4 (detPhi w)) false :=
      congr_fun (bernDetMap_boolFunToFin4 (detPhi w)).symm false
    rw [hphi]
    rcases fin4_cases (boolFunToFin4 (detPhi w)) with hc | hc | hc | hc <;> simp [hc]
  have hq1_eq : (∑ w : U', if detPhi w true = true then (pU' w).toReal else 0) = p 0 + p 3 := by
    simp only [p, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hphi : detPhi w true = bernDetMap (boolFunToFin4 (detPhi w)) true :=
      congr_fun (bernDetMap_boolFunToFin4 (detPhi w)).symm true
    rw [hphi]
    rcases fin4_cases (boolFunToFin4 (detPhi w)) with hc | hc | hc | hc <;> simp [hc]
  have hmarg_p : (qX : ℝ) * p 0 + (1 - (qX : ℝ)) * p 1 + p 3 = (qY : ℝ) := by
    have htrue := congr_arg (fun m : PMF Bool ↦ (m true).toReal) hY_det
    rw [bernDetCoupling_snd_true, toReal_bernPMF_true] at htrue
    have hsplit : (∑ u : U', pU' u *
          ∑ x : Bool, bernPMF qX x * (if true = detPhi u x then 1 else 0)) =
        ENNReal.ofReal ((1 - (qX : ℝ)) * (p 1 + p 3) + (qX : ℝ) * (p 0 + p 3)) := by
      have hterm : ∀ u : U', pU' u *
            ∑ x : Bool, bernPMF qX x * (if true = detPhi u x then 1 else 0) =
          (if detPhi u false = true then pU' u else 0) * ENNReal.ofReal (1 - (qX : ℝ)) +
          (if detPhi u true = true then pU' u else 0) * ENNReal.ofReal (qX : ℝ) := by
        intro u
        rw [Fintype.sum_bool, add_comm]
        rcases Bool.dichotomy (detPhi u false) with h0 | h0 <;>
          rcases Bool.dichotomy (detPhi u true) with h1 | h1 <;>
          simp [h0, h1, mul_add]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hof0 : (∑ u : U', if detPhi u false = true then pU' u else 0) =
          ENNReal.ofReal (p 1 + p 3) := by
        rw [← hq0_eq, ENNReal.ofReal_sum_of_nonneg
          (fun w _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs
        · exact (ENNReal.ofReal_toReal (pU'.apply_ne_top w)).symm
        · exact ENNReal.ofReal_zero.symm
      have hof1 : (∑ u : U', if detPhi u true = true then pU' u else 0) =
          ENNReal.ofReal (p 0 + p 3) := by
        rw [← hq1_eq, ENNReal.ofReal_sum_of_nonneg
          (fun w _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs
        · exact (ENNReal.ofReal_toReal (pU'.apply_ne_top w)).symm
        · exact ENNReal.ofReal_zero.symm
      rw [hof0, hof1, ← ENNReal.ofReal_mul (by linarith [hp_nonneg 1, hp_nonneg 3]),
        ← ENNReal.ofReal_mul (by linarith [hp_nonneg 0, hp_nonneg 3]),
        ← ENNReal.ofReal_add
          (mul_nonneg (by linarith [hp_nonneg 1, hp_nonneg 3]) (sub_nonneg.2 qX.2.2))
          (mul_nonneg (by linarith [hp_nonneg 0, hp_nonneg 3]) qX.2.1)]
      congr 1; ring
    rw [hsplit, ENNReal.toReal_ofReal (by
      nlinarith [qX.2.1, sub_nonneg.2 qX.2.2, hp_nonneg 0, hp_nonneg 1, hp_nonneg 3])] at htrue
    linarith
  have hXY_eq_bern4 :
      pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)) =
        (bern4DetCoupling qX p hp_sum hp_nonneg).map (fun t ↦ (t.2.1, t.2.2.2)) := by
    rw [← hXY_eq]
    ext ⟨x, y⟩
    rw [bernDetCoupling_map_xy_apply, bern4DetCoupling_map_xy_apply]
    congr 1
    have hofReal_p : ∀ i : Fin 4,
        ENNReal.ofReal (p i) = ∑ w : U', if boolFunToFin4 (detPhi w) = i then pU' w else 0 := by
      intro i
      dsimp only [p]
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs
      · exact ENNReal.ofReal_toReal (pU'.apply_ne_top w)
      · exact ENNReal.ofReal_zero
    simp_rw [hofReal_p, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (boolFunToFin4 (detPhi w))]
    · have hphi : bernDetMap (boolFunToFin4 (detPhi w)) x = detPhi w x :=
        congr_fun (bernDetMap_boolFunToFin4 (detPhi w)) x
      simp [hphi]
    · intro i _ hi; simp [hi.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmi_eq : pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) =
      bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
    rw [← hXY_eq]
    have hmi := bernDetCoupling_mutualInfo qX qY pU' detPhi hY_det
    dsimp only at hmi
    rw [hq0_eq, hq1_eq] at hmi
    rw [hmi, bernMECBR4Obj_def]
  exact ⟨p, ⟨hrate_p, hmarg_p, hp_sum, hp_nonneg⟩, hclass_p,
    ⟨hp_sum, hp_nonneg, hXY_eq_bern4⟩, hmi_eq⟩

private lemma bern_condU_le_four {U Z : Type} [Fintype U] [Fintype Z]
    {qX qY qS1 : unitInterval} {R C : ℝ} {pUXZY : PMF (U × Bool × Z × Bool)}
    (hfeas : MECBRCCondUFeasible (bernPMF qX) (bernPMF qY)
      (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C pUXZY) :
    pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) ≤
      iMECBRCBernoulli4 qX qY qS1 R C := by
  obtain ⟨p, h4, hclass, _, hmi⟩ := bern_mecbr_reduce_to_four qS1 hfeas.1
  have hfeas4 : BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p :=
    ⟨h4.1, h4.2.1, hclass.trans hfeas.2, h4.2.2.1, h4.2.2.2⟩
  rw [hmi, iMECBRCBernoulli4_def]
  exact le_csSup (iMECBRCBernoulli4_bddAbove qX.2.1 qX.2.2) ⟨p, hfeas4, rfl⟩

/-- Reduction of the Bernoulli $U$-conditioned classification problem `iMECBRCCondU` to the
four-mapping optimization program `iMECBRCBernoulli4` (Eq. `\eqref{MEC_B_R_C}`) for
$0 < q_X < 1$. -/
theorem iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4
    (qX qY qS1 : unitInterval) (hqX0 : 0 < (qX : ℝ)) (hqX1 : (qX : ℝ) < 1) (R C : ℝ) :
    iMECBRCCondU (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C =
      iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
  have _ := hqX0; have _ := hqX1
  refine le_antisymm ?_ ?_
  · rw [iMECBRCCondU_def]
    set S := {v : ℝ | ∃ (U : Type) (_ : Fintype U) (Z : Type) (_ : Fintype Z)
      (pUXZY : PMF (U × Bool × Z × Bool)),
      MECBRCCondUFeasible (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C pUXZY ∧
      v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}
    by_cases hS : S.Nonempty
    · refine csSup_le hS ?_
      rintro v ⟨U, hU, Z, hZ, pUXZY, hfeas, rfl⟩
      exact @bern_condU_le_four U Z hU hZ qX qY qS1 R C pUXZY hfeas
    · rw [Set.not_nonempty_iff_eq_empty.1 hS, Real.sSup_empty, iMECBRCBernoulli4_def]
      set T := {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
        v = bernMECBR4Obj qX qY p}
      by_cases hT : T.Nonempty
      · obtain ⟨v, p, hp, rfl⟩ := hT
        have hp0 := hp.2.2.2.2 0; have hp1 := hp.2.2.2.2 1
        have hp2 := hp.2.2.2.2 2; have hp3 := hp.2.2.2.2 3
        have hsum := hp.2.2.2.1; have hmarg := hp.2.1
        have hconc := Real.strictConcave_binEntropy.concaveOn
        have h13 : p 1 + p 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h03 : p 0 + p 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hjen := hconc.2 h13 h03 (sub_nonneg.2 qX.2.2) qX.2.1 (by ring)
        simp only [smul_eq_mul] at hjen
        have hcomb : (1 - (qX : ℝ)) * (p 1 + p 3) + (qX : ℝ) * (p 0 + p 3) = (qY : ℝ) := by
          linarith
        rw [hcomb] at hjen
        have hv0 : 0 ≤ bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
          rw [bernMECBR4Obj_def]; linarith
        exact hv0.trans (le_csSup (iMECBRCBernoulli4_bddAbove qX.2.1 qX.2.2) ⟨p, hp, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.1 hT, Real.sSup_empty]
  · rw [iMECBRCBernoulli4_def]
    set T := {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4Feasible qX qY qS1 R C p ∧
      v = bernMECBR4Obj qX qY p}
    by_cases hT : T.Nonempty
    · refine csSup_le hT ?_
      rintro v ⟨p, hp, rfl⟩
      obtain ⟨hfeas, hmi⟩ := bern4ToCoupling_props hp
      rw [← hmi, iMECBRCCondU_def]
      exact le_csSup (iMECBRCCondU_bddAbove _ _ _ _ _)
        ⟨Fin 4, inferInstance, Bool, inferInstance, _, hfeas, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hT, Real.sSup_empty, iMECBRCCondU_def]
      set S := {v : ℝ | ∃ (U : Type) (_ : Fintype U) (Z : Type) (_ : Fintype Z)
        (pUXZY : PMF (U × Bool × Z × Bool)),
        MECBRCCondUFeasible (bernPMF qX) (bernPMF qY)
          (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C pUXZY ∧
        v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}
      by_cases hS : S.Nonempty
      · obtain ⟨v, hv⟩ := hS
        have hv0 : 0 ≤ v := by
          rcases hv with ⟨_, _, _, _, pUXZY, _, rfl⟩
          exact pmfMutualInfo_nonneg _
        exact hv0.trans (le_csSup (iMECBRCCondU_bddAbove _ _ _ _ _) hv)
      · rw [Set.not_nonempty_iff_eq_empty.1 hS, Real.sSup_empty]

/-- Upper bound for Definition 2 (`iMECBRC`) on Bernoulli marginals via `iMECBRC_le_iMECBRCCondU`
and the four-mapping reduction `iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4`. -/
theorem iMECBRC_bernPMF_le_iMECBRCBernoulli4
    (qX qY qS1 : unitInterval) (hqX0 : 0 < (qX : ℝ)) (hqX1 : (qX : ℝ) < 1) (R C : ℝ) :
    iMECBRC (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C ≤
      iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C :=
  (iMECBRC_le_iMECBRCCondU _ _ _ _ _).trans_eq
    (iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4 qX qY qS1 hqX0 hqX1 R C)

end ReductionTheorem

end Papers.arxiv_2605_09833
