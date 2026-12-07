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

public import Papers.arxiv_2605_09833.DeterministicReduction
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Bernoulli Rate-Constrained Minimum Entropy Coupling

Specialization of the common-randomness rate-constrained minimum entropy coupling problem
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$ to Bernoulli marginals
$X \sim \mathrm{Bern}(q_X)$ and $Y \sim \mathrm{Bern}(q_Y)$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_09833.bernDetMap`, `Papers.arxiv_2605_09833.boolFunToFin4`: explicit
  bijection between `Fin 4` and the four Boolean endomorphisms `Bool → Bool`.
- `Papers.arxiv_2605_09833.BernMECBR4Feasible`, `Papers.arxiv_2605_09833.bernMECBR4Obj`,
  `Papers.arxiv_2605_09833.iMECBRBernoulli4`: 4-variable Bernoulli optimization problem
  `\eqref{MEC_B_R}` and equivalence `iMECBR_bernPMF_eq_iMECBRBernoulli4` with `iMECBR`.
- `Papers.arxiv_2605_09833.bernF`, `Papers.arxiv_2605_09833.hasDerivAt_bernF`,
  `Papers.arxiv_2605_09833.bernF_antitoneOn_nonneg`,
  `Papers.arxiv_2605_09833.bernF_monotoneOn_nonpos`: 1-dimensional objective $F(d)$, its
  derivative, and its monotonicity on $d \ge 0$ and $d \le 0$ via concavity of `Real.binEntropy`.
- `Papers.arxiv_2605_09833.bernMECBR4_reduce_p2_zero`,
  `Papers.arxiv_2605_09833.bernMECBR4_reduce_p1_zero`: reduction to $p_U(2) = 0$ on $d \ge 0$
  and $p_U(1) = 0$ on $d \le 0$.
- `Papers.arxiv_2605_09833.bernAlphaPos`, `Papers.arxiv_2605_09833.bernAlphaNeg`,
  `Papers.arxiv_2605_09833.bernMECBRPosClosedForm`,
  `Papers.arxiv_2605_09833.bernMECBRNegClosedForm`,
  `Papers.arxiv_2605_09833.iMECBRBernoulli4Pos_eq_closedForm`,
  `Papers.arxiv_2605_09833.iMECBRBernoulli4Neg_eq_closedForm`,
  `Papers.arxiv_2605_09833.iMECBRBernoulli4_eq_max`,
  `Papers.arxiv_2605_09833.iMECBR_bernPMF_eq_max`,
  `Papers.arxiv_2605_09833.iMECBR_bernPMF_eq_posClosedForm_of_large_rate`: closed-form branch
  solutions, global $\max$ characterization, and large-rate regime matching Theorem 2.
- `Papers.arxiv_2605_09833.bernoulli_pos_branch_suboptimal_counterexample`: strict suboptimality
  of the $p_U(2) = 0$ branch at $q_X = 1/5$, $q_Y = 3/10$, $R = \frac{1}{20} H_b(1/5)$.

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Section III.A.1, Theorem 2 and Appendix B: four-mapping reduction `\eqref{MEC_B_R}`,
  1-dimensional objective `\eqref{eq:mecbr_F_def}`, Lemma 1 (`\eqref{eq:mecbr_tilde12}`), and
  branch closed-form expressions.

## Formalization Notes

In Appendix B, Lemma 1 restricts to $p_U(2) = 0$
($d = p_U(1) - p_U(2) \ge 0$) by setting $\tilde p_U(1) = p_U(1) - p_U(2)$, which requires
$p_U(1) \ge p_U(2)$. When $p_U(1) < p_U(2)$ ($d < 0$), $F(d)$ is nondecreasing in $d$ and the
optimal choice on $d \le 0$ sets $p_U(1) = 0$. At $q_X = 1/5$, $q_Y = 3/10$, and
$R = \frac{1}{20} H_b(1/5)$ (satisfying $0 < q_X, q_Y \le 1/2$), the $p_U(1) = 0$ branch
strictly exceeds the $p_U(2) = 0$ branch (`bernoulli_pos_branch_suboptimal_counterexample`),
while Theorem 2's formula holds in the high-rate regime
$R \ge H_b(q_X)\min\{q_Y/q_X, (1-q_Y)/(1-q_X)\}$
(`iMECBR_bernPMF_eq_posClosedForm_of_large_rate`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section FourBooleanMappings

/-- The four deterministic mappings `Bool → Bool` indexed by `u : Fin 4`:
`0 ↦ id`, `1 ↦ (!·)`, `2 ↦ const false`, `3 ↦ const true`. -/
@[expose] def bernDetMap (u : Fin 4) (x : Bool) : Bool :=
  match u with
  | 0 => x
  | 1 => !x
  | 2 => false
  | 3 => true

/-- Definitional unfolding of `bernDetMap`. -/
lemma bernDetMap_def :
    bernDetMap = fun (u : Fin 4) (x : Bool) ↦
      match u with
      | 0 => x
      | 1 => !x
      | 2 => false
      | 3 => true := rfl

/-- Evaluation of `bernDetMap` at index `0` (identity). -/
@[simp, grind =] lemma bernDetMap_zero (x : Bool) : bernDetMap 0 x = x := rfl

/-- Evaluation of `bernDetMap` at index `1` (negation). -/
@[simp, grind =] lemma bernDetMap_one (x : Bool) : bernDetMap 1 x = !x := rfl

/-- Evaluation of `bernDetMap` at index `2` (constant `false`). -/
@[simp, grind =] lemma bernDetMap_two (x : Bool) : bernDetMap 2 x = false := rfl

/-- Evaluation of `bernDetMap` at index `3` (constant `true`). -/
@[simp, grind =] lemma bernDetMap_three (x : Bool) : bernDetMap 3 x = true := rfl

/-- Inverse index encoding any Boolean function `f : Bool → Bool` as an element of `Fin 4`. -/
@[expose] def boolFunToFin4 (f : Bool → Bool) : Fin 4 :=
  match f false, f true with
  | false, true => 0
  | true, false => 1
  | false, false => 2
  | true, true => 3

/-- Definitional unfolding of `boolFunToFin4`. -/
lemma boolFunToFin4_def :
    boolFunToFin4 = fun f : Bool → Bool ↦
      match f false, f true with
      | false, true => 0
      | true, false => 1
      | false, false => 2
      | true, true => 3 := rfl

/-- `bernDetMap` is a left inverse to `boolFunToFin4`. -/
@[simp, grind =] theorem bernDetMap_boolFunToFin4 (f : Bool → Bool) :
    bernDetMap (boolFunToFin4 f) = f := by
  ext x
  cases x <;> cases h0 : f false <;> cases h1 : f true <;>
    simp [boolFunToFin4_def, bernDetMap_def, h0, h1]

/-- `boolFunToFin4` is a left inverse to `bernDetMap`. -/
@[simp, grind =] theorem boolFunToFin4_bernDetMap (u : Fin 4) :
    boolFunToFin4 (bernDetMap u) = u := by
  fin_cases u <;> rfl

end FourBooleanMappings

section FourVariableBernoulliProblem

/-- Four-coordinate vector constructor on `Fin 4 → ℝ` with definitional indexing. -/
private def vec4 (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Feasibility predicate for the 4-variable Bernoulli optimization problem `\eqref{MEC_B_R}`:
$H_b(q_X)(p_0 + p_1) \le R$, $q_X p_0 + (1 - q_X) p_1 + p_3 = q_Y$, $p_0 + p_1 + p_2 + p_3 = 1$,
and $p_i \ge 0$ for all $i \in \{0, 1, 2, 3\}$. -/
@[expose] def BernMECBR4Feasible (qX qY R : ℝ) (p : Fin 4 → ℝ) : Prop :=
  Real.binEntropy qX * (p 0 + p 1) ≤ R ∧
  qX * p 0 + (1 - qX) * p 1 + p 3 = qY ∧
  p 0 + p 1 + p 2 + p 3 = 1 ∧
  ∀ i, 0 ≤ p i

/-- Definitional unfolding of `BernMECBR4Feasible`. -/
lemma bernMECBR4Feasible_def (qX qY R : ℝ) (p : Fin 4 → ℝ) :
    BernMECBR4Feasible qX qY R p =
      (Real.binEntropy qX * (p 0 + p 1) ≤ R ∧
        qX * p 0 + (1 - qX) * p 1 + p 3 = qY ∧
        p 0 + p 1 + p 2 + p 3 = 1 ∧
        ∀ i, 0 ≤ p i) := rfl

/-- Objective function $H_b(q_Y) - (1 - q_X) H_b(p_1 + p_3) - q_X H_b(p_0 + p_3)$ of the
4-variable Bernoulli optimization problem `\eqref{MEC_B_R}`. -/
@[expose] def bernMECBR4Obj (qX qY : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  Real.binEntropy qY - (1 - qX) * Real.binEntropy (p 1 + p 3) -
    qX * Real.binEntropy (p 0 + p 3)

/-- Definitional unfolding of `bernMECBR4Obj`. -/
lemma bernMECBR4Obj_def (qX qY : ℝ) (p : Fin 4 → ℝ) :
    bernMECBR4Obj qX qY p =
      Real.binEntropy qY - (1 - qX) * Real.binEntropy (p 1 + p 3) -
        qX * Real.binEntropy (p 0 + p 3) := rfl

/-- Optimal value $\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(q_X, q_Y, R)$ of the 4-variable
Bernoulli program `\eqref{MEC_B_R}`. -/
@[expose] def iMECBRBernoulli4 (qX qY R : ℝ) : ℝ :=
  sSup {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ v = bernMECBR4Obj qX qY p}

/-- Definitional unfolding of `iMECBRBernoulli4`. -/
lemma iMECBRBernoulli4_def (qX qY R : ℝ) :
    iMECBRBernoulli4 qX qY R =
      sSup {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ v = bernMECBR4Obj qX qY p} := rfl

/-- Independent coupling witness `vec4 0 0 (1 - qY) qY` is feasible whenever `0 ≤ qY ≤ 1` and
`0 ≤ R`. -/
private lemma bernMECBR4Feasible_indep {qX qY R : ℝ}
    (hqY₀ : 0 ≤ qY) (hqY₁ : qY ≤ 1) (hR : 0 ≤ R) :
    BernMECBR4Feasible qX qY R (vec4 0 0 (1 - qY) qY) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [vec4, hR]
  · simp [vec4]
  · simp [vec4]
  · intro i
    fin_cases i <;> simp [vec4, sub_nonneg.2 hqY₁, hqY₀]

/-- Upper bound `Real.binEntropy qY` on feasible 4-variable objective values. -/
private lemma iMECBRBernoulli4_bddAbove {qX qY R : ℝ} (hqX₀ : 0 ≤ qX) (hqX₁ : qX ≤ 1) :
    BddAbove {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ v = bernMECBR4Obj qX qY p} := by
  refine ⟨Real.binEntropy qY, ?_⟩
  rintro v ⟨p, ⟨_, _, hsum, hnonneg⟩, rfl⟩
  have h1 : 0 ≤ (1 - qX) * Real.binEntropy (p 1 + p 3) :=
    mul_nonneg (sub_nonneg.2 hqX₁) (Real.binEntropy_nonneg
      (by linarith [hnonneg 1, hnonneg 3]) (by linarith [hnonneg 0, hnonneg 2, hsum]))
  have h2 : 0 ≤ qX * Real.binEntropy (p 0 + p 3) :=
    mul_nonneg hqX₀ (Real.binEntropy_nonneg
      (by linarith [hnonneg 0, hnonneg 3]) (by linarith [hnonneg 1, hnonneg 2, hsum]))
  rw [bernMECBR4Obj_def]
  linarith

/-- Triple finite-sum expansion over `U × Bool × Bool` in `ℝ≥0∞`. -/
private lemma sum_uxy_ennreal {U : Type*} [Fintype U] (f : U × Bool × Bool → ℝ≥0∞) :
    (∑ t : U × Bool × Bool, f t) =
      ∑ u : U, ∑ x : Bool, ∑ y : Bool, f (u, x, y) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Finite-sum formula for `PMF.map` using canonical `[DecidableEq β]` equality. -/
private lemma pmf_map_apply_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    p.map f b = ∑ a : α, if b = f a then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> rfl

/-- Mutual information of a product `PMF`: $I(A; B) = 0$ when $p_{A,B} = p_A \otimes p_B$. -/
private lemma pmfMutualInfo_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) :
    pmfMutualInfo (p.prod q) = 0 := by
  have hfst : (p.prod q).map Prod.fst = p := by
    ext a
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single a (fun x _ hxa ↦ Finset.sum_eq_zero fun y _ ↦ by
      simp [Ne.symm hxa]) (fun h ↦ (h (Finset.mem_univ a)).elim)).trans ?_
    simp only [↓reduceIte, PMF.prod_apply, ← Finset.mul_sum]
    have hq : ∑ y : β, q y = 1 := (tsum_fintype _).symm.trans q.tsum_coe
    rw [hq, mul_one]
  have hsnd : (p.prod q).map Prod.snd = q := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_eq_single b (fun y _ hyb ↦ Finset.sum_eq_zero fun x _ ↦ by
      simp [Ne.symm hyb]) (fun h ↦ (h (Finset.mem_univ b)).elim)).trans ?_
    simp only [↓reduceIte, PMF.prod_apply, ← Finset.sum_mul]
    have hp : ∑ x : α, p x = 1 := (tsum_fintype _).symm.trans p.tsum_coe
    rw [hp, one_mul]
  have hent : pmfShannonEntropyReal (p.prod q) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib]
    have hL : (∑ x : α, ∑ y : β, (q y).toReal * (p x).toReal.negMulLog) =
        pmfShannonEntropyReal p := by
      simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, pmfShannonEntropyReal_def]
    have hR : (∑ x : α, ∑ y : β, (p x).toReal * (q y).toReal.negMulLog) =
        pmfShannonEntropyReal q := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, pmfShannonEntropyReal_def]
    rw [hL, hR]
  rw [pmfMutualInfo_def, hfst, hsnd, hent]
  ring

/-- Shannon entropy of `(bernPMF qX).map (bernDetMap u)` for `u : Fin 4`. -/
private lemma pmfShannonEntropyReal_bernPMF_map_det (qX : unitInterval) (u : Fin 4) :
    pmfShannonEntropyReal ((bernPMF qX).map (bernDetMap u)) =
      if u = 0 ∨ u = 1 then Real.binEntropy (qX : ℝ) else 0 := by
  have hsum1 : bernPMF qX true + bernPMF qX false = 1 := by
    rw [bernPMF_true, bernPMF_false, ← ENNReal.ofReal_add qX.2.1 (sub_nonneg.2 qX.2.2),
      add_sub_cancel, ENNReal.ofReal_one]
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
  rcases hu with rfl | rfl | rfl | rfl
  · have hmap : (bernPMF qX).map (bernDetMap 0) = bernPMF qX := by
      ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; cases b <;> simp
    rw [hmap, pmfShannonEntropyReal_bernPMF]; simp
  · have ht : (((bernPMF qX).map (bernDetMap 1)) true).toReal = 1 - (qX : ℝ) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [sub_nonneg.2 qX.2.2]
    have hf : (((bernPMF qX).map (bernDetMap 1)) false).toReal = (qX : ℝ) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [qX.2.1]
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool, ht, hf, ← Real.binEntropy_one_sub (qX : ℝ),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp [add_comm]
  · have hmap : (bernPMF qX).map (bernDetMap 2) = PMF.pure false := by
      ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; cases b
      · simp only [bernDetMap_two, ↓reduceIte, PMF.pure_apply]; exact hsum1
      · simp [bernDetMap_two]
    rw [hmap, pmfShannonEntropyReal_pure]; simp
  · have hmap : (bernPMF qX).map (bernDetMap 3) = PMF.pure true := by
      ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; cases b
      · simp [bernDetMap_three]
      · simp only [bernDetMap_three, ↓reduceIte, PMF.pure_apply]; exact hsum1
    rw [hmap, pmfShannonEntropyReal_pure]; simp

/-- Conditional entropy $H(Y \mid X)$ for a joint `PMF (Bool × Bool)` with $X$-marginal
`bernPMF qX` and conditional `true`-probabilities `r false` and `r true`. -/
private lemma pmfCondEntropy_swap_bernoulli (qX : unitInterval) (pXY : PMF (Bool × Bool))
    (hX : pXY.map Prod.fst = bernPMF qX) (r : Bool → ℝ)
    (htrue : ∀ x : Bool, (pXY (x, true)).toReal = (bernPMF qX x).toReal * r x)
    (hfalse : ∀ x : Bool, (pXY (x, false)).toReal = (bernPMF qX x).toReal * (1 - r x)) :
    pmfCondEntropy (pXY.map Prod.swap) =
      (1 - (qX : ℝ)) * Real.binEntropy (r false) + (qX : ℝ) * Real.binEntropy (r true) := by
  have hsnd : (pXY.map Prod.swap).map Prod.snd = bernPMF qX := by
    rw [PMF.map_comp]; exact hX
  have hswap_apply : ∀ y x, (pXY.map Prod.swap) (y, x) = pXY (x, y) := by
    intro y x
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x (fun a _ hax ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [Ne.symm hax]) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
    refine (Finset.sum_eq_single y (fun b _ hby ↦ by simp [Ne.symm hby])
      (fun h ↦ (h (Finset.mem_univ y)).elim)).trans ?_
    simp
  have hterm : ∀ (c t : ℝ),
      (c * t) * Real.log (c / (c * t)) = c * Real.negMulLog t := by
    intro c t
    by_cases hc : c = 0
    · simp [hc]
    · by_cases ht : t = 0
      · simp [ht]
      · rw [div_mul_cancel_left₀ hc, Real.log_inv, Real.negMulLog]
        ring
  rw [pmfCondEntropy_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hsnd, hswap_apply, htrue, hfalse, toReal_bernPMF_false, toReal_bernPMF_true, hterm,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Objective formula for `pmfMutualInfo` of a joint Bernoulli `PMF (Bool × Bool)` whose
conditional `true`-probabilities are `if x then p 0 + p 3 else p 1 + p 3`. -/
private lemma bernDet_mutualInfo_eq_obj (qX qY : unitInterval) (p : Fin 4 → ℝ)
    (pXY : PMF (Bool × Bool)) (hXY_fst : pXY.map Prod.fst = bernPMF qX)
    (hXY_snd : pXY.map Prod.snd = bernPMF qY)
    (hXY_true : ∀ x : Bool,
      (pXY (x, true)).toReal = (bernPMF qX x).toReal * if x then p 0 + p 3 else p 1 + p 3) :
    pmfMutualInfo pXY = bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
  let r : Bool → ℝ := fun x ↦ if x then p 0 + p 3 else p 1 + p 3
  have hXY_false : ∀ x : Bool,
      (pXY (x, false)).toReal = (bernPMF qX x).toReal * (1 - r x) := by
    intro x
    have hsum_x : (pXY (x, true)).toReal + (pXY (x, false)).toReal = (bernPMF qX x).toReal := by
      conv_rhs => rw [← hXY_fst, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_bool]
        simp only [↓reduceIte]
        exact (ENNReal.toReal_add (pXY.apply_ne_top _) (pXY.apply_ne_top _)).symm
      · intro a _ hax; simp [Ne.symm hax]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hxt := hXY_true x
    linarith
  rw [pmfMutualInfo_eq_snd_sub_cond_swap, hXY_snd, pmfShannonEntropyReal_bernPMF,
    pmfCondEntropy_swap_bernoulli qX pXY hXY_fst r hXY_true hXY_false, bernMECBR4Obj_def]
  simp only [r, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Equivalence between the deterministic common-randomness MEC-B-R problem `iMECBRDet` on
Bernoulli marginals `(bernPMF qX, bernPMF qY)` ($0 < q_X < 1$) and the 4-variable Bernoulli
linear/concave optimization problem `iMECBRBernoulli4` (`\eqref{MEC_B_R}`). -/
theorem iMECBRDet_bernPMF_eq_iMECBRBernoulli4 (qX qY : unitInterval)
    (hqX₀ : 0 < (qX : ℝ)) (hqX₁ : (qX : ℝ) < 1) (R : ℝ) :
    iMECBRDet (bernPMF qX) (bernPMF qY) R =
      iMECBRBernoulli4 (qX : ℝ) (qY : ℝ) R := by
  classical
  have hX_ne : ∀ x : Bool, bernPMF qX x ≠ 0 := by
    intro x hx
    have h0 : 0 < (bernPMF qX x).toReal := by
      cases x
      · rw [toReal_bernPMF_false]; linarith
      · rw [toReal_bernPMF_true]; exact hqX₀
    rw [hx, ENNReal.toReal_zero] at h0
    exact lt_irrefl 0 h0
  have hbdd4 := iMECBRBernoulli4_bddAbove (R := R) (qY := (qY : ℝ)) qX.2.1 qX.2.2
  have hbddDet : BddAbove {v : ℝ | ∃ (U : Type) (_ : Fintype U) (pUXY : PMF (U × Bool × Bool)),
      MECBRDetFeasible (bernPMF qX) (bernPMF qY) R pUXY ∧
      v = pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2)))} := by
    refine ⟨Real.binEntropy (qY : ℝ), ?_⟩
    rintro v ⟨U, _, pUXY, ⟨⟨_, hY, _⟩, _⟩, rfl⟩
    have hm := (le_min_iff.1 (pmfMutualInfo_le_min_entropies
      (pUXY.map (fun t ↦ (t.2.1, t.2.2))))).2
    rw [PMF.map_comp] at hm
    have hf : (Prod.snd ∘ fun t : U × Bool × Bool ↦ (t.2.1, t.2.2)) = fun t ↦ t.2.2 := rfl
    rw [hf, hY, pmfShannonEntropyReal_bernPMF] at hm
    exact hm
  have hle : iMECBRDet (bernPMF qX) (bernPMF qY) R ≤
      iMECBRBernoulli4 (qX : ℝ) (qY : ℝ) R := by
    by_cases hempty : {v : ℝ | ∃ (U : Type) (_ : Fintype U) (pUXY : PMF (U × Bool × Bool)),
        MECBRDetFeasible (bernPMF qX) (bernPMF qY) R pUXY ∧
        v = pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2)))}.Nonempty
    · refine csSup_le hempty ?_
      rintro v ⟨U, hfinU, pUXY, ⟨⟨hX, hY, pU, pY_XU, hfac⟩, hdet, _, hrate⟩, rfl⟩
      have hmarg_xu : ∀ x u, (pUXY.map (fun t ↦ (t.2.1, t.1))) (x, u) = pU u * bernPMF qX x := by
        intro x u
        rw [PMF.map_apply, tsum_fintype, sum_uxy_ennreal]
        refine (Finset.sum_eq_single u (fun u' _ hu' ↦ Finset.sum_eq_zero fun x' _ ↦
          Finset.sum_eq_zero fun y' _ ↦ by simp [Ne.symm hu'])
          (fun h ↦ (h (Finset.mem_univ u)).elim)).trans ?_
        refine (Finset.sum_eq_single x (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦ by
          simp [Ne.symm hx']) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
        simp only [↓reduceIte, hfac, ← Finset.mul_sum]
        have hy : ∑ y : Bool, pY_XU (u, x) y = 1 :=
          (tsum_fintype _).symm.trans (pY_XU (u, x)).tsum_coe
        rw [hy, mul_one]
      have hdet_pt : ∀ u : U, pU u ≠ 0 → ∀ x : Bool, ∃ y : Bool, pY_XU (u, x) = PMF.pure y := by
        intro u hu x
        have hmarg_pos : ((pUXY.map (fun t ↦ (t.2.2, (t.2.1, t.1)))).map Prod.snd) (x, u) ≠ 0 := by
          rw [PMF.map_comp]
          change (pUXY.map (fun t ↦ (t.2.1, t.1))) (x, u) ≠ 0
          rw [hmarg_xu]
          exact mul_ne_zero hu (hX_ne x)
        obtain ⟨y, hy⟩ := (pmfCondEntropy_eq_zero_iff _).1 hdet (x, u) hmarg_pos
        refine ⟨y, ?_⟩
        have h1 : (pUXY.map (fun t ↦ (t.2.2, (t.2.1, t.1)))) (y, (x, u)) = pUXY (u, x, y) := by
          rw [PMF.map_apply, tsum_fintype, sum_uxy_ennreal]
          refine (Finset.sum_eq_single u (fun u' _ hu' ↦ Finset.sum_eq_zero fun x' _ ↦
            Finset.sum_eq_zero fun y' _ ↦ by simp [Ne.symm hu'])
            (fun h ↦ (h (Finset.mem_univ u)).elim)).trans ?_
          refine (Finset.sum_eq_single x (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦ by
            simp [Ne.symm hx']) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
          refine (Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [Ne.symm hy'])
            (fun h ↦ (h (Finset.mem_univ y)).elim)).trans ?_
          simp
        rw [PMF.map_comp] at hy
        change (pUXY.map (fun t ↦ (t.2.2, (t.2.1, t.1)))) (y, (x, u)) =
          (pUXY.map (fun t ↦ (t.2.1, t.1))) (x, u) at hy
        rw [h1, hmarg_xu, hfac] at hy
        have hreal := congr_arg ENNReal.toReal hy
        simp only [ENNReal.toReal_mul] at hreal
        have hc_pos : 0 < (pU u).toReal * (bernPMF qX x).toReal := by
          refine mul_pos ?_ ?_
          · exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦
              hu ((ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (pU.apply_ne_top u)))
          · exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦
              hX_ne x ((ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right
                ((bernPMF qX).apply_ne_top x)))
        have hy1_real : (pY_XU (u, x) y).toReal = 1 :=
          mul_left_cancel₀ hc_pos.ne' (hreal.trans (mul_one _).symm)
        have hy1 : pY_XU (u, x) y = 1 := by
          rw [← ENNReal.ofReal_toReal ((pY_XU (u, x)).apply_ne_top y), hy1_real, ENNReal.ofReal_one]
        ext b
        by_cases hby : b = y
        · subst hby; simp [hy1]
        · have hb0 : pY_XU (u, x) b = 0 := by
            have hsum1 : ∑ z : Bool, pY_XU (u, x) z = 1 :=
              (tsum_fintype _).symm.trans (pY_XU (u, x)).tsum_coe
            rw [Fintype.sum_bool] at hsum1
            cases y <;> cases b <;> simp_all
          simp [hb0, hby]
      choose f hf using fun (u : {u : U // pU u ≠ 0}) (x : Bool) ↦ hdet_pt u.1 u.2 x
      let g : U → Bool → Bool := fun u x ↦ if hu : pU u ≠ 0 then f ⟨u, hu⟩ x else x
      have hg : ∀ u : U, pU u ≠ 0 → ∀ x : Bool, pY_XU (u, x) = PMF.pure (g u x) := by
        intro u hu x; simp [g, hu, hf ⟨u, hu⟩ x]
      let idx : U → Fin 4 := fun u ↦ boolFunToFin4 (g u)
      let p : Fin 4 → ℝ := fun i ↦ ((pU.map idx) i).toReal
      have hp_def : ∀ i : Fin 4, p i = ∑ u : U, if i = idx u then (pU u).toReal else 0 := by
        intro i
        simp only [p, PMF.map_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun u _ ↦ by split_ifs <;> simp [pU.apply_ne_top u])]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs <;> simp
      have hp_nonneg : ∀ i, 0 ≤ p i := fun _ ↦ ENNReal.toReal_nonneg
      have hp_sum : p 0 + p 1 + p 2 + p 3 = 1 := by
        have h1 : ∑ i : Fin 4, p i = 1 := PMF.sum_toReal_eq_one (pU.map idx)
        simpa [Fin.sum_univ_four] using h1
      have hp_marg : (qX : ℝ) * p 0 + (1 - (qX : ℝ)) * p 1 + p 3 = (qY : ℝ) := by
        have hY_true : (pUXY.map (fun t ↦ t.2.2) true).toReal = (qY : ℝ) := by
          rw [hY, toReal_bernPMF_true]
        rw [pmf_map_apply_eq, sum_uxy_ennreal] at hY_true
        dsimp only at hY_true
        rw [ENNReal.toReal_sum (fun u _ ↦ ENNReal.sum_ne_top.2 fun x _ ↦ ENNReal.sum_ne_top.2
          fun y _ ↦ by split_ifs <;> simp [pUXY.apply_ne_top _])] at hY_true
        have hrewrite : (∑ u : U, (∑ x : Bool, ∑ y : Bool,
            if true = y then pUXY (u, x, y) else 0).toReal) =
            ∑ u : U, (pU u).toReal * ∑ x : Bool, (bernPMF qX x).toReal *
              (if true = bernDetMap (idx u) x then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.sum_ne_top.2 fun y _ ↦ by
            split_ifs <;> simp [pUXY.apply_ne_top _]), Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.true_eq_false, add_zero, hfac, ENNReal.toReal_mul, mul_assoc]
          by_cases hu : pU u = 0
          · simp [hu]
          · rw [hg u hu x]
            have hdet_eq : bernDetMap (idx u) x = g u x :=
              congr_fun (bernDetMap_boolFunToFin4 (g u)) x
            rw [hdet_eq]
            by_cases ht : true = g u x <;> simp [ht]
        have hY_true' := hrewrite.symm.trans hY_true
        have hgroup : (∑ u : U, (pU u).toReal * ∑ x : Bool, (bernPMF qX x).toReal *
            (if true = bernDetMap (idx u) x then (1 : ℝ) else 0)) =
            ∑ i : Fin 4, p i * ∑ x : Bool, (bernPMF qX x).toReal *
              (if true = bernDetMap i x then (1 : ℝ) else 0) := by
          simp_rw [hp_def, Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single (idx u)]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hgroup, Fin.sum_univ_four] at hY_true'
        simp only [Fintype.sum_bool, bernDetMap_zero, bernDetMap_one, bernDetMap_two,
          bernDetMap_three, Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte,
          toReal_bernPMF_false, toReal_bernPMF_true] at hY_true'
        linarith
      have hp_rate : Real.binEntropy (qX : ℝ) * (p 0 + p 1) ≤ R := by
        let K : U → PMF Bool := fun u ↦ (bernPMF qX).map (bernDetMap (idx u))
        have hker : ∀ y u, (pUXY.map (fun t ↦ (t.2.2, t.1))) (y, u) = pU u * K u y := by
          intro y u
          by_cases hu : pU u = 0
          · rw [hu, zero_mul, PMF.map_apply, tsum_fintype, sum_uxy_ennreal]
            refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun x' _ ↦
              Finset.sum_eq_zero fun y' _ ↦ ?_
            by_cases hu' : u' = u
            · subst hu'; simp [hfac, hu]
            · have hne : (y, u) ≠ (y', u') := fun h ↦ hu' (Prod.mk.inj h).2.symm
              simp [hne]
          · rw [PMF.map_apply, tsum_fintype, sum_uxy_ennreal]
            refine (Finset.sum_eq_single u (fun u' _ hu' ↦ Finset.sum_eq_zero fun x' _ ↦
              Finset.sum_eq_zero fun y' _ ↦ by simp [Ne.symm hu'])
              (fun h ↦ (h (Finset.mem_univ u)).elim)).trans ?_
            simp only [K, PMF.map_apply, tsum_fintype, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Fintype.sum_bool]
            simp only [Prod.mk.injEq, and_true, hfac, hg u hu x, mul_assoc]
            have hdet_eq : bernDetMap (idx u) x = g u x :=
              congr_fun (bernDetMap_boolFunToFin4 (g u)) x
            rw [hdet_eq]
            by_cases hy : y = g u x <;> cases g u x <;> simp at hy ⊢
        have hcond := pmfCondEntropy_kernel pU K (pUXY.map (fun t ↦ (t.2.2, t.1))) hker
        simp only [K, pmfShannonEntropyReal_bernPMF_map_det] at hcond
        have hgroup : (∑ u : U, (pU u).toReal *
            if idx u = 0 ∨ idx u = 1 then Real.binEntropy (qX : ℝ) else 0) =
            Real.binEntropy (qX : ℝ) * (p 0 + p 1) := by
          simp_rw [hp_def]
          have hsum4 : ∑ i : Fin 4,
              (∑ u : U, if i = idx u then (pU u).toReal else 0) *
                (if i = 0 ∨ i = 1 then Real.binEntropy (qX : ℝ) else 0) =
              ∑ u : U, (pU u).toReal *
                if idx u = 0 ∨ idx u = 1 then Real.binEntropy (qX : ℝ) else 0 := by
            simp_rw [Finset.sum_mul, ite_mul, zero_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_eq_single (idx u)]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [← hsum4, Fin.sum_univ_four]
          simp only [or_true, true_or, ↓reduceIte, Fin.reduceEq, or_self, mul_zero, add_zero]
          ring
        linarith
      have hobj : pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2))) =
          bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
        set pXY := pUXY.map (fun t ↦ (t.2.1, t.2.2))
        have hXY_fst : pXY.map Prod.fst = bernPMF qX := by rw [PMF.map_comp]; exact hX
        have hXY_snd : pXY.map Prod.snd = bernPMF qY := by rw [PMF.map_comp]; exact hY
        refine bernDet_mutualInfo_eq_obj qX qY p pXY hXY_fst hXY_snd fun x ↦ ?_
        rw [show pXY = pUXY.map (fun t ↦ (t.2.1, t.2.2)) from rfl, pmf_map_apply_eq,
          sum_uxy_ennreal, ENNReal.toReal_sum (fun u _ ↦ ENNReal.sum_ne_top.2 fun a _ ↦
            ENNReal.sum_ne_top.2 fun b _ ↦ by split_ifs <;> simp [pUXY.apply_ne_top _])]
        dsimp only
        have hstep : (∑ u : U, (∑ a : Bool, ∑ b : Bool,
            if (x, true) = (a, b) then pUXY (u, a, b) else 0).toReal) =
            ∑ u : U, (pU u).toReal * ((bernPMF qX x).toReal *
              (if true = bernDetMap (idx u) x then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · rw [Fintype.sum_bool]
            simp only [↓reduceIte, Prod.mk.injEq, Bool.true_eq_false, and_false, add_zero,
              hfac, ENNReal.toReal_mul, mul_assoc]
            by_cases hu : pU u = 0
            · simp [hu]
            · rw [hg u hu x]
              have hdet_eq : bernDetMap (idx u) x = g u x :=
                congr_fun (bernDetMap_boolFunToFin4 (g u)) x
              rw [hdet_eq]
              by_cases ht : true = g u x <;> simp [ht]
          · intro a _ hax; simp [Ne.symm hax]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hgroup : (∑ u : U, (pU u).toReal * ((bernPMF qX x).toReal *
            (if true = bernDetMap (idx u) x then (1 : ℝ) else 0))) =
            (bernPMF qX x).toReal * ∑ i : Fin 4, p i *
              (if true = bernDetMap i x then (1 : ℝ) else 0) := by
          simp_rw [hp_def, Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single (idx u)]
          · simp; ring
          · intro i _ hi; simp [hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hstep, hgroup, Fin.sum_univ_four]
        cases x <;> simp [add_comm]
      rw [hobj]
      exact le_csSup hbdd4 ⟨p, ⟨hp_rate, hp_marg, hp_sum, hp_nonneg⟩, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [iMECBRDet_def, hempty, Real.sSup_empty]
      by_cases hR : 0 ≤ R
      · have h0mem : (0 : ℝ) ∈ {w | ∃ p', BernMECBR4Feasible (qX : ℝ) (qY : ℝ) R p' ∧
            w = bernMECBR4Obj (qX : ℝ) (qY : ℝ) p'} := by
          refine ⟨vec4 0 0 (1 - (qY : ℝ)) (qY : ℝ),
            bernMECBR4Feasible_indep qY.2.1 qY.2.2 hR, ?_⟩
          simp [bernMECBR4Obj_def, vec4]; ring
        exact le_csSup hbdd4 h0mem
      · push Not at hR
        have hempty4 : {w | ∃ p', BernMECBR4Feasible (qX : ℝ) (qY : ℝ) R p' ∧
            w = bernMECBR4Obj (qX : ℝ) (qY : ℝ) p'} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro p' ⟨hrate', _, _, hnonneg'⟩ _
          have hpos : 0 ≤ Real.binEntropy (qX : ℝ) * (p' 0 + p' 1) :=
            mul_nonneg (Real.binEntropy_nonneg qX.2.1 qX.2.2)
              (add_nonneg (hnonneg' 0) (hnonneg' 1))
          linarith
        rw [iMECBRBernoulli4_def, hempty4, Real.sSup_empty]
  have hge : iMECBRBernoulli4 (qX : ℝ) (qY : ℝ) R ≤
      iMECBRDet (bernPMF qX) (bernPMF qY) R := by
    by_cases hempty4 : {w | ∃ p, BernMECBR4Feasible (qX : ℝ) (qY : ℝ) R p ∧
        w = bernMECBR4Obj (qX : ℝ) (qY : ℝ) p}.Nonempty
    · refine csSup_le hempty4 ?_
      rintro w ⟨p, ⟨hrate, hmarg, hsum, hnonneg⟩, rfl⟩
      have hp_sum4 : ∑ i : Fin 4, ENNReal.ofReal (p i) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnonneg i), Fin.sum_univ_four, hsum,
          ENNReal.ofReal_one]
      let pU : PMF (Fin 4) := PMF.ofFintype (fun i : Fin 4 ↦ ENNReal.ofReal (p i)) hp_sum4
      have hpU_toReal : ∀ i : Fin 4, (pU i).toReal = p i :=
        fun i ↦ ENNReal.toReal_ofReal (hnonneg i)
      let pUXY : PMF (Fin 4 × Bool × Bool) :=
        PMF.ofFintype (fun t : Fin 4 × Bool × Bool ↦
          pU t.1 * bernPMF qX t.2.1 * if t.2.2 = bernDetMap t.1 t.2.1 then 1 else 0) (by
          rw [sum_uxy_ennreal]
          have h1 : ∀ u : Fin 4, ∀ x : Bool,
              (∑ y : Bool, pU u * bernPMF qX x * if y = bernDetMap u x then (1 : ℝ≥0∞) else 0) =
                pU u * bernPMF qX x := by
            intro u x; rw [Fintype.sum_bool]; cases bernDetMap u x <;> simp
          simp_rw [h1, Fintype.sum_bool, ← mul_add]
          have hX1 : bernPMF qX true + bernPMF qX false = 1 := by
            rw [bernPMF_true, bernPMF_false, ← ENNReal.ofReal_add qX.2.1 (sub_nonneg.2 qX.2.2),
              add_sub_cancel, ENNReal.ofReal_one]
          simp_rw [hX1, mul_one]
          exact (tsum_fintype _).symm.trans pU.tsum_coe)
      have hpUXY_apply : ∀ u x y, pUXY (u, x, y) =
          pU u * bernPMF qX x * if y = bernDetMap u x then 1 else 0 := fun _ _ _ ↦ rfl
      have hX_marg : pUXY.map (fun t ↦ t.2.1) = bernPMF qX := by
        ext x
        rw [PMF.map_apply, tsum_fintype, sum_uxy_ennreal]
        simp_rw [Fintype.sum_bool, hpUXY_apply]
        have hstep : ∀ u : Fin 4,
            ((if x = true then pU u * bernPMF qX true *
                (if true = bernDetMap u true then (1 : ℝ≥0∞) else 0) else 0) +
             (if x = true then pU u * bernPMF qX true *
                (if false = bernDetMap u true then 1 else 0) else 0) +
             ((if x = false then pU u * bernPMF qX false *
                (if true = bernDetMap u false then 1 else 0) else 0) +
              if x = false then pU u * bernPMF qX false *
                (if false = bernDetMap u false then 1 else 0) else 0)) =
            pU u * bernPMF qX x := by
          intro u; cases x <;> cases bernDetMap u false <;> cases bernDetMap u true <;> simp
        simp_rw [hstep, ← Finset.sum_mul]
        have hU1 : ∑ u : Fin 4, pU u = 1 := (tsum_fintype _).symm.trans pU.tsum_coe
        rw [hU1, one_mul]
      have hY_marg : pUXY.map (fun t ↦ t.2.2) = bernPMF qY := by
        have htrue : pUXY.map (fun t ↦ t.2.2) true = bernPMF qY true := by
          rw [pmf_map_apply_eq, sum_uxy_ennreal, bernPMF_true]
          dsimp only
          have hreal : (∑ u : Fin 4, ∑ x : Bool, ∑ y : Bool,
              if true = y then pUXY (u, x, y) else 0).toReal = (qY : ℝ) := by
            rw [ENNReal.toReal_sum (fun u _ ↦ ENNReal.sum_ne_top.2 fun x _ ↦
              ENNReal.sum_ne_top.2 fun y _ ↦ by split_ifs <;> simp [pUXY.apply_ne_top _])]
            have hx_real : ∀ u : Fin 4, (∑ x : Bool, ∑ y : Bool,
                if true = y then pUXY (u, x, y) else 0).toReal =
                (pUXY (u, true, true)).toReal + (pUXY (u, false, true)).toReal := by
              intro u
              rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
              simp only [↓reduceIte, Bool.true_eq_false, add_zero]
              exact ENNReal.toReal_add (pUXY.apply_ne_top _) (pUXY.apply_ne_top _)
            simp_rw [hx_real]
            rw [Fin.sum_univ_four]
            simp only [hpUXY_apply, bernDetMap_zero, bernDetMap_one, bernDetMap_two,
              bernDetMap_three, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte,
              mul_one, mul_zero, ENNReal.toReal_zero, add_zero, zero_add, ENNReal.toReal_mul,
              hpU_toReal, toReal_bernPMF_true, toReal_bernPMF_false]
            linarith
          have hne_top : (∑ u : Fin 4, ∑ x : Bool, ∑ y : Bool,
              if true = y then pUXY (u, x, y) else 0) ≠ ⊤ :=
            ENNReal.sum_ne_top.2 fun u _ ↦ ENNReal.sum_ne_top.2 fun x _ ↦
              ENNReal.sum_ne_top.2 fun y _ ↦ by split_ifs <;> simp [pUXY.apply_ne_top _]
          rw [← ENNReal.ofReal_toReal hne_top, hreal]
        ext y
        cases y
        · have hsum_y : ∑ b : Bool, pUXY.map (fun t ↦ t.2.2) b = 1 :=
            (tsum_fintype _).symm.trans (pUXY.map _).tsum_coe
          have hsum_q : ∑ b : Bool, bernPMF qY b = 1 :=
            (tsum_fintype _).symm.trans (bernPMF qY).tsum_coe
          rw [Fintype.sum_bool, htrue] at hsum_y
          rw [Fintype.sum_bool] at hsum_q
          have hne_top : bernPMF qY true ≠ ⊤ := (bernPMF qY).apply_ne_top true
          exact WithTop.add_left_cancel hne_top (hsum_y.trans hsum_q.symm)
        · exact htrue
      have hInQ : IsInQ (bernPMF qX) (bernPMF qY) pUXY := by
        refine ⟨hX_marg, hY_marg, pU, fun ⟨u, x⟩ ↦ PMF.pure (bernDetMap u x), ?_⟩
        intro u x y
        rw [hpUXY_apply, PMF.pure_apply]
        by_cases hy : y = bernDetMap u x <;> simp [hy]
      have hdet : pmfCondEntropy (pUXY.map (fun t ↦ (t.2.2, (t.2.1, t.1)))) = 0 := by
        rw [pmfCondEntropy_eq_zero_iff]
        rintro ⟨x, u⟩ _
        refine ⟨bernDetMap u x, ?_⟩
        rw [PMF.map_apply, PMF.map_comp, PMF.map_apply, tsum_fintype, tsum_fintype,
          sum_uxy_ennreal, sum_uxy_ennreal]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
        by_cases hux : x = x' ∧ u = u'
        · rcases hux with ⟨rfl, rfl⟩
          rw [Fintype.sum_bool, Fintype.sum_bool]
          simp only [hpUXY_apply]
          cases bernDetMap u x <;> simp
        · rw [Fintype.sum_bool, Fintype.sum_bool]
          have hne1 : ¬((bernDetMap u x, x, u) = (true, x', u')) := fun h ↦
            hux ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
          have hne2 : ¬((bernDetMap u x, x, u) = (false, x', u')) := fun h ↦
            hux ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
          have hne3 : ¬((x, u) = (x', u')) := fun h ↦
            hux ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
          simp [hne1, hne2, hne3]
      have hindep : pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.1))) = 0 := by
        have hprod : pUXY.map (fun t ↦ (t.2.1, t.1)) = (bernPMF qX).prod pU := by
          ext ⟨x, u⟩
          rw [PMF.map_apply, PMF.prod_apply, tsum_fintype, sum_uxy_ennreal]
          refine (Finset.sum_eq_single u (fun u' _ hu' ↦ Finset.sum_eq_zero fun x' _ ↦
            Finset.sum_eq_zero fun y' _ ↦ by simp [Ne.symm hu'])
            (fun h ↦ (h (Finset.mem_univ u)).elim)).trans ?_
          refine (Finset.sum_eq_single x (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦ by
            simp [Ne.symm hx']) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, hpUXY_apply]
          cases bernDetMap u x <;> simp [mul_comm]
        rw [hprod, pmfMutualInfo_prod]
      have hcond_rate : pmfCondEntropy (pUXY.map (fun t ↦ (t.2.2, t.1))) ≤ R := by
        let K : Fin 4 → PMF Bool := fun u ↦ (bernPMF qX).map (bernDetMap u)
        have hker : ∀ y u, (pUXY.map (fun t ↦ (t.2.2, t.1))) (y, u) = pU u * K u y := by
          intro y u
          rw [PMF.map_apply, tsum_fintype, sum_uxy_ennreal]
          refine (Finset.sum_eq_single u (fun u' _ hu' ↦ Finset.sum_eq_zero fun x' _ ↦
            Finset.sum_eq_zero fun y' _ ↦ by simp [Ne.symm hu'])
            (fun h ↦ (h (Finset.mem_univ u)).elim)).trans ?_
          simp only [K, PMF.map_apply, tsum_fintype, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Fintype.sum_bool]
          simp only [Prod.mk.injEq, and_true, hpUXY_apply, mul_assoc]
          by_cases hy : y = bernDetMap u x <;> cases bernDetMap u x <;> simp at hy ⊢
        rw [pmfCondEntropy_kernel pU K (pUXY.map (fun t ↦ (t.2.2, t.1))) hker]
        simp only [K, pmfShannonEntropyReal_bernPMF_map_det, hpU_toReal, Fin.sum_univ_four,
          or_true, true_or, ↓reduceIte, Fin.reduceEq, or_self, mul_zero, add_zero]
        linarith
      have hobj_eq : pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2))) =
          bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
        set pXY := pUXY.map (fun t ↦ (t.2.1, t.2.2))
        have hXY_fst : pXY.map Prod.fst = bernPMF qX := by rw [PMF.map_comp]; exact hX_marg
        have hXY_snd : pXY.map Prod.snd = bernPMF qY := by rw [PMF.map_comp]; exact hY_marg
        refine bernDet_mutualInfo_eq_obj qX qY p pXY hXY_fst hXY_snd fun x ↦ ?_
        rw [show pXY = pUXY.map (fun t ↦ (t.2.1, t.2.2)) from rfl, pmf_map_apply_eq,
          sum_uxy_ennreal, ENNReal.toReal_sum (fun u _ ↦ ENNReal.sum_ne_top.2 fun a _ ↦
            ENNReal.sum_ne_top.2 fun b _ ↦ by split_ifs <;> simp [pUXY.apply_ne_top _])]
        dsimp only
        have hstep : (∑ u : Fin 4, (∑ a : Bool, ∑ b : Bool,
            if (x, true) = (a, b) then pUXY (u, a, b) else 0).toReal) =
            ∑ u : Fin 4, (bernPMF qX x).toReal *
              (p u * (if true = bernDetMap u x then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · rw [Fintype.sum_bool]
            simp only [↓reduceIte, Prod.mk.injEq, Bool.true_eq_false, and_false, add_zero,
              hpUXY_apply, ENNReal.toReal_mul, hpU_toReal]
            by_cases ht : true = bernDetMap u x <;> simp [ht]; ring
          · intro a _ hax; simp [Ne.symm hax]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hstep, ← Finset.mul_sum, Fin.sum_univ_four]
        cases x <;> simp [add_comm]
      rw [← hobj_eq]
      exact le_csSup hbddDet
        ⟨Fin 4, inferInstance, pUXY, ⟨hInQ, hdet, hindep, hcond_rate⟩, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hempty4
      rw [iMECBRBernoulli4_def, hempty4, Real.sSup_empty]
      by_cases hR : 0 ≤ R
      · exfalso
        have h0 : (0 : ℝ) ∈ {w | ∃ p, BernMECBR4Feasible (qX : ℝ) (qY : ℝ) R p ∧
            w = bernMECBR4Obj (qX : ℝ) (qY : ℝ) p} := by
          refine ⟨vec4 0 0 (1 - (qY : ℝ)) (qY : ℝ),
            bernMECBR4Feasible_indep qY.2.1 qY.2.2 hR, ?_⟩
          simp [bernMECBR4Obj_def, vec4]; ring
        rw [hempty4] at h0
        exact h0
      · push Not at hR
        have hemptyDet : {v : ℝ | ∃ (U : Type) (_ : Fintype U) (pUXY : PMF (U × Bool × Bool)),
            MECBRDetFeasible (bernPMF qX) (bernPMF qY) R pUXY ∧
            v = pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2)))} = ∅ := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro U _ pUXY ⟨_, _, _, hcond⟩ _
          have h0 := pmfCondEntropy_nonneg (pUXY.map (fun t ↦ (t.2.2, t.1)))
          linarith
        rw [iMECBRDet_def, hemptyDet, Real.sSup_empty]
  exact le_antisymm hle hge

/-- Equivalence between `iMECBR (bernPMF qX) (bernPMF qY) R` and the 4-variable Bernoulli
optimization problem `iMECBRBernoulli4` (`\eqref{MEC_B_R}`) via Theorem 1
(`iMECBR_eq_iMECBRDet`). -/
theorem iMECBR_bernPMF_eq_iMECBRBernoulli4 (qX qY : unitInterval)
    (hqX₀ : 0 < (qX : ℝ)) (hqX₁ : (qX : ℝ) < 1) (R : ℝ) :
    iMECBR (bernPMF qX) (bernPMF qY) R =
      iMECBRBernoulli4 (qX : ℝ) (qY : ℝ) R :=
  (iMECBR_eq_iMECBRDet (bernPMF qX) (bernPMF qY) R).trans
    (iMECBRDet_bernPMF_eq_iMECBRBernoulli4 qX qY hqX₀ hqX₁ R)

end FourVariableBernoulliProblem

section OneDimensionalReduction

/-- One-dimensional conditional entropy objective
$F(d) = (1 - q_X) H_b(q_Y - q_X d) + q_X H_b(q_Y + (1 - q_X) d)$ (`\eqref{eq:mecbr_F_def}`). -/
@[expose] def bernF (qX qY d : ℝ) : ℝ :=
  (1 - qX) * Real.binEntropy (qY - qX * d) + qX * Real.binEntropy (qY + (1 - qX) * d)

/-- Definitional unfolding of `bernF`. -/
lemma bernF_def (qX qY d : ℝ) :
    bernF qX qY d =
      (1 - qX) * Real.binEntropy (qY - qX * d) + qX * Real.binEntropy (qY + (1 - qX) * d) := rfl

/-- Reduction of the 4-variable objective `bernMECBR4Obj qX qY p` to `H_b(q_Y) - F(p_0 - p_1)`
under the marginal constraint `qX * p 0 + (1 - qX) * p 1 + p 3 = qY`. -/
theorem bernMECBR4Obj_eq_sub_bernF {qX qY : ℝ} {p : Fin 4 → ℝ}
    (hmarg : qX * p 0 + (1 - qX) * p 1 + p 3 = qY) :
    bernMECBR4Obj qX qY p = Real.binEntropy qY - bernF qX qY (p 0 - p 1) := by
  have h1 : p 1 + p 3 = qY - qX * (p 0 - p 1) := by linarith
  have h2 : p 0 + p 3 = qY + (1 - qX) * (p 0 - p 1) := by linarith
  rw [bernMECBR4Obj_def, bernF_def, h1, h2]
  ring

/-- Derivative of $F(d)$ on the open interior where
$q_Y - q_X d, q_Y + (1 - q_X) d \notin \{0, 1\}$:
$F'(d) = q_X (1 - q_X) [H_b'(q_Y + (1 - q_X) d) - H_b'(q_Y - q_X d)]$. -/
theorem hasDerivAt_bernF {qX qY d : ℝ}
    (h1₀ : qY - qX * d ≠ 0) (h1₁ : qY - qX * d ≠ 1)
    (h2₀ : qY + (1 - qX) * d ≠ 0) (h2₁ : qY + (1 - qX) * d ≠ 1) :
    HasDerivAt (bernF qX qY)
      (qX * (1 - qX) *
        ((Real.log (1 - (qY + (1 - qX) * d)) - Real.log (qY + (1 - qX) * d)) -
         (Real.log (1 - (qY - qX * d)) - Real.log (qY - qX * d)))) d := by
  have hg1 : HasDerivAt (fun x ↦ qY - qX * x) (-qX) d := by
    simpa using ((hasDerivAt_id d).const_mul qX).const_sub qY
  have hg2 : HasDerivAt (fun x ↦ qY + (1 - qX) * x) (1 - qX) d := by
    simpa using ((hasDerivAt_id d).const_mul (1 - qX)).const_add qY
  have hf1 : HasDerivAt (fun x ↦ (1 - qX) * Real.binEntropy (qY - qX * x))
      ((1 - qX) * ((Real.log (1 - (qY - qX * d)) - Real.log (qY - qX * d)) * (-qX))) d :=
    ((Real.hasDerivAt_binEntropy h1₀ h1₁).comp d hg1).const_mul (1 - qX)
  have hf2 : HasDerivAt (fun x ↦ qX * Real.binEntropy (qY + (1 - qX) * x))
      (qX * ((Real.log (1 - (qY + (1 - qX) * d)) - Real.log (qY + (1 - qX) * d)) * (1 - qX))) d :=
    ((Real.hasDerivAt_binEntropy h2₀ h2₁).comp d hg2).const_mul qX
  have hsum : HasDerivAt (bernF qX qY)
      ((1 - qX) * ((Real.log (1 - (qY - qX * d)) - Real.log (qY - qX * d)) * (-qX)) +
       qX * ((Real.log (1 - (qY + (1 - qX) * d)) - Real.log (qY + (1 - qX) * d)) * (1 - qX))) d :=
    hf1.add hf2
  convert hsum using 1
  ring

/-- Global upper bound `bernF qX qY d ≤ Real.binEntropy qY` by concavity of `Real.binEntropy`. -/
private lemma bernF_le_binEntropy {qX qY d : ℝ} (hqX₀ : 0 ≤ qX) (hqX₁ : qX ≤ 1)
    (h1 : qY - qX * d ∈ Set.Icc 0 1) (h2 : qY + (1 - qX) * d ∈ Set.Icc 0 1) :
    bernF qX qY d ≤ Real.binEntropy qY := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2 h1 h2 (sub_nonneg.2 hqX₁) hqX₀ (by ring)
  have hcomb : (1 - qX) • (qY - qX * d) + qX • (qY + (1 - qX) * d) = qY := by
    simp only [smul_eq_mul]; ring
  rw [hcomb] at hc
  simpa [bernF_def, smul_eq_mul] using hc

/-- $F(d)$ is antitone on $\{d \ge 0 \mid q_Y - q_X d \in [0, 1],\, q_Y + (1 - q_X) d \in [0, 1]\}$
(extending up to boundary endpoints $0, 1$ via `Real.strictConcave_binEntropy.concaveOn`). -/
theorem bernF_antitoneOn_nonneg {qX qY : ℝ}
    (hqX₀ : 0 ≤ qX) (hqX₁ : qX ≤ 1) (hqY₀ : 0 ≤ qY) (hqY₁ : qY ≤ 1) :
    AntitoneOn (bernF qX qY)
      {d : ℝ | 0 ≤ d ∧ qY - qX * d ∈ Set.Icc 0 1 ∧ qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
  rintro d₁ ⟨hd₁, _, _⟩ d₂ ⟨_, h2a, h2b⟩ hd₁₂
  rcases eq_or_lt_of_le (hd₁.trans hd₁₂) with hd₂0 | hd₂pos
  · have : d₁ = d₂ := le_antisymm hd₁₂ (hd₂0 ▸ hd₁)
    subst this; exact le_rfl
  · set t := d₁ / d₂
    have ht₀ : 0 ≤ t := div_nonneg hd₁ hd₂pos.le
    have ht₁ : t ≤ 1 := (div_le_one hd₂pos).2 hd₁₂
    have hqY_mem : qY ∈ Set.Icc (0 : ℝ) 1 := ⟨hqY₀, hqY₁⟩
    have hc1 := Real.strictConcave_binEntropy.concaveOn.2 hqY_mem h2a
      (sub_nonneg.2 ht₁) ht₀ (by ring)
    have hc2 := Real.strictConcave_binEntropy.concaveOn.2 hqY_mem h2b
      (sub_nonneg.2 ht₁) ht₀ (by ring)
    have hcomb1 : (1 - t) • qY + t • (qY - qX * d₂) = qY - qX * d₁ := by
      simp only [smul_eq_mul, t]; field_simp [hd₂pos.ne']; ring
    have hcomb2 : (1 - t) • qY + t • (qY + (1 - qX) * d₂) = qY + (1 - qX) * d₁ := by
      simp only [smul_eq_mul, t]; field_simp [hd₂pos.ne']; ring
    rw [hcomb1] at hc1
    rw [hcomb2] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    have hF_le := bernF_le_binEntropy hqX₀ hqX₁ h2a h2b
    have hmul1 := mul_le_mul_of_nonneg_left hc1 (sub_nonneg.2 hqX₁)
    have hmul2 := mul_le_mul_of_nonneg_left hc2 hqX₀
    have hstep := mul_le_mul_of_nonneg_left hF_le (sub_nonneg.2 ht₁)
    rw [bernF_def, bernF_def] at *
    linarith

/-- $F(d)$ is monotone on $\{d \le 0 \mid q_Y - q_X d \in [0, 1],\, q_Y + (1 - q_X) d \in [0, 1]\}$
(symmetric to `bernF_antitoneOn_nonneg` via `Real.strictConcave_binEntropy.concaveOn`). -/
theorem bernF_monotoneOn_nonpos {qX qY : ℝ}
    (hqX₀ : 0 ≤ qX) (hqX₁ : qX ≤ 1) (hqY₀ : 0 ≤ qY) (hqY₁ : qY ≤ 1) :
    MonotoneOn (bernF qX qY)
      {d : ℝ | d ≤ 0 ∧ qY - qX * d ∈ Set.Icc 0 1 ∧ qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
  rintro d₁ ⟨_, h1a, h1b⟩ d₂ ⟨hd₂, _, _⟩ hd₁₂
  rcases eq_or_lt_of_le (hd₁₂.trans hd₂) with hd₁0 | hd₁neg
  · have : d₁ = d₂ := le_antisymm hd₁₂ (hd₁0.symm ▸ hd₂)
    subst this; exact le_rfl
  · set t := d₂ / d₁
    have ht₀ : 0 ≤ t := div_nonneg_of_nonpos hd₂ hd₁neg.le
    have ht₁ : t ≤ 1 := (div_le_one_of_neg hd₁neg).2 hd₁₂
    have hqY_mem : qY ∈ Set.Icc (0 : ℝ) 1 := ⟨hqY₀, hqY₁⟩
    have hc1 := Real.strictConcave_binEntropy.concaveOn.2 hqY_mem h1a
      (sub_nonneg.2 ht₁) ht₀ (by ring)
    have hc2 := Real.strictConcave_binEntropy.concaveOn.2 hqY_mem h1b
      (sub_nonneg.2 ht₁) ht₀ (by ring)
    have hcomb1 : (1 - t) • qY + t • (qY - qX * d₁) = qY - qX * d₂ := by
      simp only [smul_eq_mul, t]; field_simp [hd₁neg.ne]; ring
    have hcomb2 : (1 - t) • qY + t • (qY + (1 - qX) * d₁) = qY + (1 - qX) * d₂ := by
      simp only [smul_eq_mul, t]; field_simp [hd₁neg.ne]; ring
    rw [hcomb1] at hc1
    rw [hcomb2] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    have hF_le := bernF_le_binEntropy hqX₀ hqX₁ h1a h1b
    have hmul1 := mul_le_mul_of_nonneg_left hc1 (sub_nonneg.2 hqX₁)
    have hmul2 := mul_le_mul_of_nonneg_left hc2 hqX₀
    have hstep := mul_le_mul_of_nonneg_left hF_le (sub_nonneg.2 ht₁)
    rw [bernF_def, bernF_def] at *
    linarith

end OneDimensionalReduction

section BranchReductionAndClosedForm

/-- Appendix B Lemma 1 (`\eqref{eq:mecbr_tilde12}`): when `p 1 ≤ p 0`, any feasible `p` can be
replaced by a feasible `p'` with `p' 1 = 0` (corresponding to $p_U(2) = 0$) and identical
objective value. -/
theorem bernMECBR4_reduce_p2_zero {qX qY R : ℝ} (hqX₀ : 0 ≤ qX) (hqX₁ : qX ≤ 1)
    {p : Fin 4 → ℝ} (hp : BernMECBR4Feasible qX qY R p) (h10 : p 1 ≤ p 0) :
    ∃ p' : Fin 4 → ℝ,
      p' 1 = 0 ∧ BernMECBR4Feasible qX qY R p' ∧
        bernMECBR4Obj qX qY p' = bernMECBR4Obj qX qY p := by
  rcases hp with ⟨hrate, hmarg, hsum, hnonneg⟩
  let p' : Fin 4 → ℝ := vec4 (p 0 - p 1) 0 (p 1 + p 2) (p 1 + p 3)
  refine ⟨p', rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [p', vec4, add_zero]
    have hle : p 0 - p 1 ≤ p 0 + p 1 := by linarith [hnonneg 1]
    exact (mul_le_mul_of_nonneg_left hle (Real.binEntropy_nonneg hqX₀ hqX₁)).trans hrate
  · simp only [p', vec4]; linarith
  · simp only [p', vec4]; linarith
  · intro i
    fin_cases i <;> simp [p', vec4, sub_nonneg.2 h10, add_nonneg (hnonneg 1) (hnonneg 2),
      add_nonneg (hnonneg 1) (hnonneg 3)]
  · simp only [bernMECBR4Obj_def, p', vec4, zero_add]
    congr 2
    ring

/-- Symmetric reduction on the negative branch (`p 0 ≤ p 1`): any feasible `p` can be replaced by
a feasible `p'` with `p' 0 = 0` (corresponding to $p_U(1) = 0$) and identical objective value. -/
theorem bernMECBR4_reduce_p1_zero {qX qY R : ℝ} (hqX₀ : 0 ≤ qX) (hqX₁ : qX ≤ 1)
    {p : Fin 4 → ℝ} (hp : BernMECBR4Feasible qX qY R p) (h01 : p 0 ≤ p 1) :
    ∃ p' : Fin 4 → ℝ,
      p' 0 = 0 ∧ BernMECBR4Feasible qX qY R p' ∧
        bernMECBR4Obj qX qY p' = bernMECBR4Obj qX qY p := by
  rcases hp with ⟨hrate, hmarg, hsum, hnonneg⟩
  let p' : Fin 4 → ℝ := vec4 0 (p 1 - p 0) (p 0 + p 2) (p 0 + p 3)
  refine ⟨p', rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [p', vec4, zero_add]
    have hle : p 1 - p 0 ≤ p 0 + p 1 := by linarith [hnonneg 0]
    exact (mul_le_mul_of_nonneg_left hle (Real.binEntropy_nonneg hqX₀ hqX₁)).trans hrate
  · simp only [p', vec4]; linarith
  · simp only [p', vec4]; linarith
  · intro i
    fin_cases i <;> simp [p', vec4, sub_nonneg.2 h01, add_nonneg (hnonneg 0) (hnonneg 2),
      add_nonneg (hnonneg 0) (hnonneg 3)]
  · simp only [bernMECBR4Obj_def, p', vec4, zero_add]
    congr 2
    ring

/-- Optimal coupling parameter $\alpha_+(q_X, q_Y, R) = \min\{R / H_b(q_X),\, q_Y / q_X,\,
(1 - q_Y)/(1 - q_X)\}$ on the positive branch $d = p_0 - p_1 \ge 0$. -/
@[expose] def bernAlphaPos (qX qY R : ℝ) : ℝ :=
  min (R / Real.binEntropy qX) (min (qY / qX) ((1 - qY) / (1 - qX)))

/-- Definitional unfolding of `bernAlphaPos`. -/
lemma bernAlphaPos_def (qX qY R : ℝ) :
    bernAlphaPos qX qY R =
      min (R / Real.binEntropy qX) (min (qY / qX) ((1 - qY) / (1 - qX))) := rfl

/-- Optimal coupling parameter $\alpha_-(q_X, q_Y, R) = \min\{R / H_b(q_X),\, q_Y / (1 - q_X),\,
(1 - q_Y)/q_X\}$ on the negative branch $d = p_0 - p_1 \le 0$. -/
@[expose] def bernAlphaNeg (qX qY R : ℝ) : ℝ :=
  min (R / Real.binEntropy qX) (min (qY / (1 - qX)) ((1 - qY) / qX))

/-- Definitional unfolding of `bernAlphaNeg`. -/
lemma bernAlphaNeg_def (qX qY R : ℝ) :
    bernAlphaNeg qX qY R =
      min (R / Real.binEntropy qX) (min (qY / (1 - qX)) ((1 - qY) / qX)) := rfl

/-- Closed-form objective $H_b(q_Y) - F(\alpha_+(q_X, q_Y, R))$ on the positive branch
$p_U(2) = 0$ (Theorem 2). -/
@[expose] def bernMECBRPosClosedForm (qX qY R : ℝ) : ℝ :=
  Real.binEntropy qY - bernF qX qY (bernAlphaPos qX qY R)

/-- Definitional unfolding of `bernMECBRPosClosedForm`. -/
lemma bernMECBRPosClosedForm_def (qX qY R : ℝ) :
    bernMECBRPosClosedForm qX qY R =
      Real.binEntropy qY - bernF qX qY (bernAlphaPos qX qY R) := rfl

/-- Closed-form objective $H_b(q_Y) - F(-\alpha_-(q_X, q_Y, R))$ on the negative branch
$p_U(1) = 0$. -/
@[expose] def bernMECBRNegClosedForm (qX qY R : ℝ) : ℝ :=
  Real.binEntropy qY - bernF qX qY (-bernAlphaNeg qX qY R)

/-- Definitional unfolding of `bernMECBRNegClosedForm`. -/
lemma bernMECBRNegClosedForm_def (qX qY R : ℝ) :
    bernMECBRNegClosedForm qX qY R =
      Real.binEntropy qY - bernF qX qY (-bernAlphaNeg qX qY R) := rfl

/-- Positive-branch supremum of the 4-variable Bernoulli optimization (`p 1 ≤ p 0`). -/
@[expose] def iMECBRBernoulli4Pos (qX qY R : ℝ) : ℝ :=
  sSup {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 1 ≤ p 0 ∧ v = bernMECBR4Obj qX qY p}

/-- Definitional unfolding of `iMECBRBernoulli4Pos`. -/
lemma iMECBRBernoulli4Pos_def (qX qY R : ℝ) :
    iMECBRBernoulli4Pos qX qY R =
      sSup {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 1 ≤ p 0 ∧ v = bernMECBR4Obj qX qY p} := rfl

/-- Negative-branch supremum of the 4-variable Bernoulli optimization (`p 0 ≤ p 1`). -/
@[expose] def iMECBRBernoulli4Neg (qX qY R : ℝ) : ℝ :=
  sSup {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 0 ≤ p 1 ∧ v = bernMECBR4Obj qX qY p}

/-- Definitional unfolding of `iMECBRBernoulli4Neg`. -/
lemma iMECBRBernoulli4Neg_def (qX qY R : ℝ) :
    iMECBRBernoulli4Neg qX qY R =
      sSup {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 0 ≤ p 1 ∧ v = bernMECBR4Obj qX qY p} := rfl

/-- Closed-form evaluation of the positive branch (`p 1 ≤ p 0`):
`iMECBRBernoulli4Pos qX qY R = bernMECBRPosClosedForm qX qY R`. -/
theorem iMECBRBernoulli4Pos_eq_closedForm {qX qY R : ℝ}
    (hqX₀ : 0 < qX) (hqX₁ : qX < 1) (hqY₀ : 0 ≤ qY) (hqY₁ : qY ≤ 1) (hR : 0 ≤ R) :
    iMECBRBernoulli4Pos qX qY R = bernMECBRPosClosedForm qX qY R := by
  have hHb_pos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX₀ hqX₁
  set α := bernAlphaPos qX qY R
  have hα_nonneg : 0 ≤ α := by
    refine le_min (div_nonneg hR hHb_pos.le) (le_min ?_ ?_)
    · exact div_nonneg hqY₀ hqX₀.le
    · exact div_nonneg (sub_nonneg.2 hqY₁) (sub_nonneg.2 hqX₁.le)
  have hα_rate : Real.binEntropy qX * α ≤ R :=
    (le_div_iff₀' hHb_pos).1 (min_le_left _ _)
  have hα_qY : qX * α ≤ qY :=
    (le_div_iff₀' hqX₀).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hα_1qY : (1 - qX) * α ≤ 1 - qY :=
    (le_div_iff₀' (sub_pos.2 hqX₁)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hα_mem : α ∈ {d : ℝ | 0 ≤ d ∧ qY - qX * d ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
    refine ⟨hα_nonneg, ⟨sub_nonneg.2 hα_qY, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [mul_nonneg hqX₀.le hα_nonneg]
    · linarith [mul_nonneg (sub_nonneg.2 hqX₁.le) hα_nonneg]
    · linarith
  have h_upper : ∀ v ∈ {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 1 ≤ p 0 ∧
      v = bernMECBR4Obj qX qY p}, v ≤ bernMECBRPosClosedForm qX qY R := by
    rintro v ⟨p, hp, h10, rfl⟩
    obtain ⟨p', hp1, ⟨hrate', hmarg', hsum', hnonneg'⟩, hobj'⟩ :=
      bernMECBR4_reduce_p2_zero hqX₀.le hqX₁.le hp h10
    have hrate1 : Real.binEntropy qX * p' 0 ≤ R := by
      simpa [hp1] using hrate'
    have hmarg1 : qX * p' 0 + p' 3 = qY := by
      simpa [hp1] using hmarg'
    have hsum1 : p' 0 + p' 2 + p' 3 = 1 := by
      simpa [hp1] using hsum'
    have hd_nonneg : 0 ≤ p' 0 - p' 1 := by linarith [hnonneg' 0, hp1]
    have hd_le_α : p' 0 - p' 1 ≤ α := by
      rw [hp1, sub_zero]
      refine le_min ?_ (le_min ?_ ?_)
      · exact (le_div_iff₀' hHb_pos).2 hrate1
      · exact (le_div_iff₀' hqX₀).2 (by linarith [hnonneg' 3])
      · exact (le_div_iff₀' (sub_pos.2 hqX₁)).2 (by linarith [hnonneg' 2])
    have hd_mem : p' 0 - p' 1 ∈ {d : ℝ | 0 ≤ d ∧ qY - qX * d ∈ Set.Icc 0 1 ∧
        qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
      rw [hp1, sub_zero]
      refine ⟨hnonneg' 0, ⟨by linarith [hnonneg' 3], ?_⟩, ⟨?_, by linarith [hnonneg' 2]⟩⟩
      · linarith [mul_nonneg hqX₀.le (hnonneg' 0)]
      · linarith [mul_nonneg (sub_nonneg.2 hqX₁.le) (hnonneg' 0)]
    have hF_mono := bernF_antitoneOn_nonneg hqX₀.le hqX₁.le hqY₀ hqY₁ hd_mem hα_mem hd_le_α
    rw [← hobj', bernMECBR4Obj_eq_sub_bernF hmarg', bernMECBRPosClosedForm_def]
    linarith
  have hne : {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 1 ≤ p 0 ∧
      v = bernMECBR4Obj qX qY p}.Nonempty := by
    refine ⟨_, vec4 0 0 (1 - qY) qY, bernMECBR4Feasible_indep hqY₀ hqY₁ hR, ?_, rfl⟩
    simp [vec4]
  have hle : iMECBRBernoulli4Pos qX qY R ≤ bernMECBRPosClosedForm qX qY R :=
    csSup_le hne h_upper
  have hge : bernMECBRPosClosedForm qX qY R ≤ iMECBRBernoulli4Pos qX qY R := by
    let p_opt : Fin 4 → ℝ := vec4 α 0 (1 - qY - (1 - qX) * α) (qY - qX * α)
    have hopt_feas : BernMECBR4Feasible qX qY R p_opt := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [p_opt, vec4, add_zero]; exact hα_rate
      · simp only [p_opt, vec4]; ring
      · simp only [p_opt, vec4]; ring
      · intro i
        fin_cases i <;> simp [p_opt, vec4, hα_nonneg, sub_nonneg.2 hα_1qY, sub_nonneg.2 hα_qY]
    have hopt_10 : p_opt 1 ≤ p_opt 0 := by simp [p_opt, vec4, hα_nonneg]
    have hopt_obj : bernMECBR4Obj qX qY p_opt = bernMECBRPosClosedForm qX qY R := by
      rw [bernMECBR4Obj_eq_sub_bernF hopt_feas.2.1, bernMECBRPosClosedForm_def]
      simp only [p_opt, vec4, sub_zero]
      rfl
    exact le_csSup ⟨bernMECBRPosClosedForm qX qY R, h_upper⟩
      ⟨p_opt, hopt_feas, hopt_10, hopt_obj.symm⟩
  exact le_antisymm hle hge

/-- Closed-form evaluation of the negative branch (`p 0 ≤ p 1`):
`iMECBRBernoulli4Neg qX qY R = bernMECBRNegClosedForm qX qY R`. -/
theorem iMECBRBernoulli4Neg_eq_closedForm {qX qY R : ℝ}
    (hqX₀ : 0 < qX) (hqX₁ : qX < 1) (hqY₀ : 0 ≤ qY) (hqY₁ : qY ≤ 1) (hR : 0 ≤ R) :
    iMECBRBernoulli4Neg qX qY R = bernMECBRNegClosedForm qX qY R := by
  have hHb_pos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX₀ hqX₁
  set β := bernAlphaNeg qX qY R
  have hβ_nonneg : 0 ≤ β := by
    refine le_min (div_nonneg hR hHb_pos.le) (le_min ?_ ?_)
    · exact div_nonneg hqY₀ (sub_nonneg.2 hqX₁.le)
    · exact div_nonneg (sub_nonneg.2 hqY₁) hqX₀.le
  have hβ_rate : Real.binEntropy qX * β ≤ R :=
    (le_div_iff₀' hHb_pos).1 (min_le_left _ _)
  have hβ_qY : (1 - qX) * β ≤ qY :=
    (le_div_iff₀' (sub_pos.2 hqX₁)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_1qY : qX * β ≤ 1 - qY :=
    (le_div_iff₀' hqX₀).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hβ_mem : (-β) ∈ {d : ℝ | d ≤ 0 ∧ qY - qX * d ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
    refine ⟨neg_nonpos.2 hβ_nonneg, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [mul_nonneg hqX₀.le hβ_nonneg]
    · linarith
    · linarith
    · linarith [mul_nonneg (sub_nonneg.2 hqX₁.le) hβ_nonneg]
  have h_upper : ∀ v ∈ {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 0 ≤ p 1 ∧
      v = bernMECBR4Obj qX qY p}, v ≤ bernMECBRNegClosedForm qX qY R := by
    rintro v ⟨p, hp, h01, rfl⟩
    obtain ⟨p', hp0, ⟨hrate', hmarg', hsum', hnonneg'⟩, hobj'⟩ :=
      bernMECBR4_reduce_p1_zero hqX₀.le hqX₁.le hp h01
    have hrate1 : Real.binEntropy qX * p' 1 ≤ R := by
      simpa [hp0] using hrate'
    have hmarg1 : (1 - qX) * p' 1 + p' 3 = qY := by
      simpa [hp0] using hmarg'
    have hsum1 : p' 1 + p' 2 + p' 3 = 1 := by
      simpa [hp0] using hsum'
    have hd_nonpos : p' 0 - p' 1 ≤ 0 := by linarith [hnonneg' 1, hp0]
    have hp1_le_β : p' 1 ≤ β := by
      refine le_min ?_ (le_min ?_ ?_)
      · exact (le_div_iff₀' hHb_pos).2 hrate1
      · exact (le_div_iff₀' (sub_pos.2 hqX₁)).2 (by linarith [hnonneg' 3])
      · exact (le_div_iff₀' hqX₀).2 (by linarith [hnonneg' 2])
    have hd_mem : p' 0 - p' 1 ∈ {d : ℝ | d ≤ 0 ∧ qY - qX * d ∈ Set.Icc 0 1 ∧
        qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
      simp only [Set.mem_ofPred_eq, hp0, zero_sub]
      have h1 : qY - qX * -p' 1 = qY + qX * p' 1 := by ring
      have h2 : qY + (1 - qX) * -p' 1 = qY - (1 - qX) * p' 1 := by ring
      rw [h1, h2]
      refine ⟨neg_nonpos.2 (hnonneg' 1), ⟨?_, by linarith [hnonneg' 2]⟩,
        ⟨by linarith [hnonneg' 3], ?_⟩⟩
      · linarith [mul_nonneg hqX₀.le (hnonneg' 1)]
      · linarith [mul_nonneg (sub_nonneg.2 hqX₁.le) (hnonneg' 1)]
    have hF_mono := bernF_monotoneOn_nonpos hqX₀.le hqX₁.le hqY₀ hqY₁ hβ_mem hd_mem
      (by linarith [hp0])
    rw [← hobj', bernMECBR4Obj_eq_sub_bernF hmarg', bernMECBRNegClosedForm_def]
    linarith
  have hne : {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 0 ≤ p 1 ∧
      v = bernMECBR4Obj qX qY p}.Nonempty := by
    refine ⟨_, vec4 0 0 (1 - qY) qY, bernMECBR4Feasible_indep hqY₀ hqY₁ hR, ?_, rfl⟩
    simp [vec4]
  have hle : iMECBRBernoulli4Neg qX qY R ≤ bernMECBRNegClosedForm qX qY R :=
    csSup_le hne h_upper
  have hge : bernMECBRNegClosedForm qX qY R ≤ iMECBRBernoulli4Neg qX qY R := by
    let p_opt : Fin 4 → ℝ := vec4 0 β (1 - qY - qX * β) (qY - (1 - qX) * β)
    have hopt_feas : BernMECBR4Feasible qX qY R p_opt := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [p_opt, vec4, zero_add]; exact hβ_rate
      · simp only [p_opt, vec4]; ring
      · simp only [p_opt, vec4]; ring
      · intro i
        fin_cases i <;> simp [p_opt, vec4, hβ_nonneg, sub_nonneg.2 hβ_1qY, sub_nonneg.2 hβ_qY]
    have hopt_01 : p_opt 0 ≤ p_opt 1 := by simp [p_opt, vec4, hβ_nonneg]
    have hopt_obj : bernMECBR4Obj qX qY p_opt = bernMECBRNegClosedForm qX qY R := by
      rw [bernMECBR4Obj_eq_sub_bernF hopt_feas.2.1, bernMECBRNegClosedForm_def]
      simp only [p_opt, vec4, zero_sub]
      rfl
    exact le_csSup ⟨bernMECBRNegClosedForm qX qY R, h_upper⟩
      ⟨p_opt, hopt_feas, hopt_01, hopt_obj.symm⟩
  exact le_antisymm hle hge

/-- Exact global closed form for the 4-variable Bernoulli MEC-B-R problem:
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(q_X, q_Y, R) =
\max\bigl(I_{\mathrm{pos}}(q_X, q_Y, R),\, I_{\mathrm{neg}}(q_X, q_Y, R)\bigr)$. -/
theorem iMECBRBernoulli4_eq_max {qX qY R : ℝ}
    (hqX₀ : 0 < qX) (hqX₁ : qX < 1) (hqY₀ : 0 ≤ qY) (hqY₁ : qY ≤ 1) (hR : 0 ≤ R) :
    iMECBRBernoulli4 qX qY R =
      max (bernMECBRPosClosedForm qX qY R) (bernMECBRNegClosedForm qX qY R) := by
  set Spos := {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 1 ≤ p 0 ∧ v = bernMECBR4Obj qX qY p}
  set Sneg := {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ p 0 ≤ p 1 ∧ v = bernMECBR4Obj qX qY p}
  have hunion : {v | ∃ p, BernMECBR4Feasible qX qY R p ∧ v = bernMECBR4Obj qX qY p} =
      Spos ∪ Sneg := by
    ext v
    simp only [Spos, Sneg, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases le_total (p 1) (p 0) with h10 | h01
      · exact Or.inl ⟨p, hp, h10, rfl⟩
      · exact Or.inr ⟨p, hp, h01, rfl⟩
    · rintro (⟨p, hp, _, rfl⟩ | ⟨p, hp, _, rfl⟩) <;> exact ⟨p, hp, rfl⟩
  have hne_pos : Spos.Nonempty :=
    ⟨_, vec4 0 0 (1 - qY) qY, bernMECBR4Feasible_indep hqY₀ hqY₁ hR, by simp [vec4], rfl⟩
  have hne_neg : Sneg.Nonempty :=
    ⟨_, vec4 0 0 (1 - qY) qY, bernMECBR4Feasible_indep hqY₀ hqY₁ hR, by simp [vec4], rfl⟩
  have hbdd := iMECBRBernoulli4_bddAbove (R := R) (qY := qY) hqX₀.le hqX₁.le
  have hbdd_pos : BddAbove Spos :=
    hbdd.mono (by rintro v ⟨p, hp, _, rfl⟩; exact ⟨p, hp, rfl⟩)
  have hbdd_neg : BddAbove Sneg :=
    hbdd.mono (by rintro v ⟨p, hp, _, rfl⟩; exact ⟨p, hp, rfl⟩)
  rw [iMECBRBernoulli4_def, hunion, csSup_union hbdd_pos hne_pos hbdd_neg hne_neg,
    ← iMECBRBernoulli4Pos_def, ← iMECBRBernoulli4Neg_def,
    iMECBRBernoulli4Pos_eq_closedForm hqX₀ hqX₁ hqY₀ hqY₁ hR,
    iMECBRBernoulli4Neg_eq_closedForm hqX₀ hqX₁ hqY₀ hqY₁ hR]

/-- Exact global closed form for `iMECBR (bernPMF qX) (bernPMF qY) R`:
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{(B)}(q_X, q_Y, R) =
\max\bigl(I_{\mathrm{pos}}(q_X, q_Y, R),\, I_{\mathrm{neg}}(q_X, q_Y, R)\bigr)$ for
$0 < q_X < 1$ and $R \ge 0$. -/
theorem iMECBR_bernPMF_eq_max (qX qY : unitInterval)
    (hqX₀ : 0 < (qX : ℝ)) (hqX₁ : (qX : ℝ) < 1) {R : ℝ} (hR : 0 ≤ R) :
    iMECBR (bernPMF qX) (bernPMF qY) R =
      max (bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R)
        (bernMECBRNegClosedForm (qX : ℝ) (qY : ℝ) R) :=
  (iMECBR_bernPMF_eq_iMECBRBernoulli4 qX qY hqX₀ hqX₁ R).trans
    (iMECBRBernoulli4_eq_max hqX₀ hqX₁ qY.2.1 qY.2.2 hR)

/-- Auxiliary binary entropy comparison: $H_b(a) \le H_b(b)$ whenever $0 \le a \le b$ and
$a + b \le 1$. -/
private lemma binEntropy_le_of_le_of_add_le_one {a b : ℝ}
    (ha₀ : 0 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ 1) :
    Real.binEntropy a ≤ Real.binEntropy b := by
  rcases le_or_gt b (2⁻¹ : ℝ) with hb | hb
  · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ha₀, hab.trans hb⟩ ⟨ha₀.trans hab, hb⟩ hab
  · have hb1 : b ≤ 1 := by linarith
    have h1b_le : 1 - b ≤ (2⁻¹ : ℝ) := by linarith
    have ha_le_1b : a ≤ 1 - b := by linarith
    rw [← Real.binEntropy_one_sub b]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ha₀, ha_le_1b.trans h1b_le⟩
      ⟨sub_nonneg.2 hb1, h1b_le⟩ ha_le_1b

/-- Theorem 2 holds globally in the high-rate regime
$R \ge H_b(q_X) \min\{q_Y / q_X, (1 - q_Y)/(1 - q_X)\}$ under $0 < q_X, q_Y \le 1/2$. -/
theorem iMECBRBernoulli4_eq_posClosedForm_of_large_rate {qX qY R : ℝ}
    (hqX₀ : 0 < qX) (hqX₁ : qX ≤ 2⁻¹) (hqY₀ : 0 < qY) (hqY₁ : qY ≤ 2⁻¹)
    (hR : Real.binEntropy qX * min (qY / qX) ((1 - qY) / (1 - qX)) ≤ R) :
    iMECBRBernoulli4 qX qY R = bernMECBRPosClosedForm qX qY R := by
  have hqX_lt1 : qX < 1 := by linarith
  have hqY_lt1 : qY < 1 := by linarith
  have hHb_pos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX₀ hqX_lt1
  have hmin_nonneg : 0 ≤ min (qY / qX) ((1 - qY) / (1 - qX)) :=
    le_min (div_nonneg hqY₀.le hqX₀.le)
      (div_nonneg (sub_nonneg.2 hqY_lt1.le) (sub_nonneg.2 hqX_lt1.le))
  have hR_nonneg : 0 ≤ R := (mul_nonneg hHb_pos.le hmin_nonneg).trans hR
  have hα_pos : bernAlphaPos qX qY R = min (qY / qX) ((1 - qY) / (1 - qX)) :=
    min_eq_right ((le_div_iff₀' hHb_pos).2 hR)
  have hβ_le : bernAlphaNeg qX qY R ≤ qY / (1 - qX) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hβ_nonneg : 0 ≤ bernAlphaNeg qX qY R := by
    refine le_min (div_nonneg hR_nonneg hHb_pos.le) (le_min ?_ ?_)
    · exact div_nonneg hqY₀.le (sub_nonneg.2 hqX_lt1.le)
    · exact div_nonneg (sub_nonneg.2 hqY_lt1.le) hqX₀.le
  have hβ_mem : (-bernAlphaNeg qX qY R) ∈ {d : ℝ | d ≤ 0 ∧ qY - qX * d ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
    have hβ1 : (1 - qX) * bernAlphaNeg qX qY R ≤ qY :=
      (le_div_iff₀' (sub_pos.2 hqX_lt1)).1 hβ_le
    have hβ2 : qX * bernAlphaNeg qX qY R ≤ 1 - qY :=
      (le_div_iff₀' hqX₀).1 ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨neg_nonpos.2 hβ_nonneg, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [mul_nonneg hqX₀.le hβ_nonneg]
    · linarith
    · linarith
    · linarith [mul_nonneg (sub_nonneg.2 hqX_lt1.le) hβ_nonneg]
  have hnegβ_mem : (-(qY / (1 - qX))) ∈ {d : ℝ | d ≤ 0 ∧ qY - qX * d ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
    have h1 : qX * (qY / (1 - qX)) ≤ 1 - qY := by
      rw [mul_div_assoc', div_le_iff₀ (sub_pos.2 hqX_lt1)]
      nlinarith
    refine ⟨neg_nonpos.2 (div_nonneg hqY₀.le (sub_nonneg.2 hqX_lt1.le)), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [mul_nonneg hqX₀.le (div_nonneg hqY₀.le (sub_nonneg.2 hqX_lt1.le))]
    · linarith
    · have hcancel : (1 - qX) * (qY / (1 - qX)) = qY :=
        mul_div_cancel₀ qY (sub_pos.2 hqX_lt1).ne'
      linarith
    · linarith [mul_nonneg (sub_nonneg.2 hqX_lt1.le)
        (div_nonneg hqY₀.le (sub_nonneg.2 hqX_lt1.le))]
  have hF_neg_bound : bernF qX qY (-(qY / (1 - qX))) ≤ bernF qX qY (-bernAlphaNeg qX qY R) :=
    bernF_monotoneOn_nonpos hqX₀.le hqX_lt1.le hqY₀.le hqY_lt1.le hnegβ_mem hβ_mem (by linarith)
  have hF_neg_eval : bernF qX qY (-(qY / (1 - qX))) =
      (1 - qX) * Real.binEntropy (qY / (1 - qX)) := by
    rw [bernF_def]
    have h1 : qY - qX * -(qY / (1 - qX)) = qY / (1 - qX) := by
      field_simp [(sub_pos.2 hqX_lt1).ne']; ring
    have h2 : qY + (1 - qX) * -(qY / (1 - qX)) = 0 := by
      field_simp [(sub_pos.2 hqX_lt1).ne']; ring
    rw [h1, h2, Real.binEntropy_zero, mul_zero, add_zero]
  have hF_cmp : bernF qX qY (bernAlphaPos qX qY R) ≤ bernF qX qY (-bernAlphaNeg qX qY R) := by
    rcases le_or_gt qY qX with hYX | hXY
    · have hmin_eq : min (qY / qX) ((1 - qY) / (1 - qX)) = qY / qX := by
        refine min_eq_left ?_
        rw [div_le_div_iff₀ hqX₀ (sub_pos.2 hqX_lt1)]
        nlinarith
      have hα_val : bernAlphaPos qX qY R = qY / qX := hα_pos.trans hmin_eq
      have hF_pos_eval : bernF qX qY (bernAlphaPos qX qY R) = qX * Real.binEntropy (qY / qX) := by
        rw [hα_val, bernF_def]
        have h1 : qY - qX * (qY / qX) = 0 := by field_simp [hqX₀.ne']; ring
        have h2 : qY + (1 - qX) * (qY / qX) = qY / qX := by field_simp [hqX₀.ne']; ring
        rw [h1, h2, Real.binEntropy_zero, mul_zero, zero_add]
      have h_conc : qX * Real.binEntropy (qY / qX) ≤
          (1 - qX) * Real.binEntropy (qY / (1 - qX)) := by
        set r := qX / (1 - qX)
        have hr₀ : 0 ≤ r := div_nonneg hqX₀.le (sub_nonneg.2 hqX_lt1.le)
        have hr₁ : r ≤ 1 := (div_le_one (sub_pos.2 hqX_lt1)).2 (by linarith)
        have hmem_v : qY / qX ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hqY₀.le hqX₀.le, (div_le_one hqX₀).2 hYX⟩
        have hc := Real.strictConcave_binEntropy.concaveOn.2 hmem_v
          ⟨le_rfl, zero_le_one⟩ hr₀ (sub_nonneg.2 hr₁) (by ring)
        have hcomb : r • (qY / qX) + (1 - r) • (0 : ℝ) = qY / (1 - qX) := by
          simp only [smul_eq_mul, r]
          field_simp [hqX₀.ne', (sub_pos.2 hqX_lt1).ne']
          ring
        rw [hcomb, Real.binEntropy_zero] at hc
        simp only [smul_eq_mul, mul_zero, add_zero, r, div_mul_eq_mul_div] at hc
        have hmul := (div_le_iff₀ (sub_pos.2 hqX_lt1)).1 hc
        linarith
      linarith
    · have hmin_eq : min (qY / qX) ((1 - qY) / (1 - qX)) = (1 - qY) / (1 - qX) := by
        refine min_eq_right ?_
        rw [div_le_div_iff₀ (sub_pos.2 hqX_lt1) hqX₀]
        nlinarith
      have hα_val : bernAlphaPos qX qY R = (1 - qY) / (1 - qX) := hα_pos.trans hmin_eq
      have hF_pos_eval : bernF qX qY (bernAlphaPos qX qY R) =
          (1 - qX) * Real.binEntropy ((qY - qX) / (1 - qX)) := by
        rw [hα_val, bernF_def]
        have h1 : qY - qX * ((1 - qY) / (1 - qX)) = (qY - qX) / (1 - qX) := by
          field_simp [(sub_pos.2 hqX_lt1).ne']; ring
        have h2 : qY + (1 - qX) * ((1 - qY) / (1 - qX)) = 1 := by
          field_simp [(sub_pos.2 hqX_lt1).ne']; ring
        rw [h1, h2, Real.binEntropy_one, mul_zero, add_zero]
      have ha₀ : 0 ≤ (qY - qX) / (1 - qX) :=
        div_nonneg (sub_nonneg.2 hXY.le) (sub_nonneg.2 hqX_lt1.le)
      have hab : (qY - qX) / (1 - qX) ≤ qY / (1 - qX) :=
        div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hqX_lt1.le)
      have hsum_ab : (qY - qX) / (1 - qX) + qY / (1 - qX) ≤ 1 := by
        rw [← add_div, div_le_one (sub_pos.2 hqX_lt1)]
        linarith
      have hHb_le := binEntropy_le_of_le_of_add_le_one ha₀ hab hsum_ab
      have hmul := mul_le_mul_of_nonneg_left hHb_le (sub_nonneg.2 hqX_lt1.le)
      linarith
  rw [iMECBRBernoulli4_eq_max hqX₀ hqX_lt1 hqY₀.le hqY_lt1.le hR_nonneg,
    bernMECBRPosClosedForm_def, bernMECBRNegClosedForm_def]
  exact max_eq_left (by linarith)

/-- Theorem 2 on `iMECBR (bernPMF qX) (bernPMF qY) R` in the
high-rate regime $R \ge H_b(q_X) \min\{q_Y / q_X, (1 - q_Y)/(1 - q_X)\}$ under
$0 < q_X, q_Y \le 1/2$. -/
theorem iMECBR_bernPMF_eq_posClosedForm_of_large_rate (qX qY : unitInterval)
    (hqX₀ : 0 < (qX : ℝ)) (hqX₁ : (qX : ℝ) ≤ 2⁻¹) (hqY₀ : 0 < (qY : ℝ)) (hqY₁ : (qY : ℝ) ≤ 2⁻¹)
    {R : ℝ}
    (hR : Real.binEntropy (qX : ℝ) *
      min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) ≤ R) :
    iMECBR (bernPMF qX) (bernPMF qY) R =
      bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R :=
  (iMECBR_bernPMF_eq_iMECBRBernoulli4 qX qY hqX₀ (by linarith) R).trans
    (iMECBRBernoulli4_eq_posClosedForm_of_large_rate hqX₀ hqX₁ hqY₀ hqY₁ hR)

/-- Cubic Taylor upper bound $\log(1 + x) \le x - x^2 / 2 + x^3 / 3$ for $x \ge 0$. -/
private lemma log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) (Real.continuousOn_log.comp (by fun_prop)
        fun t ht ↦ (by linarith [Set.mem_Ici.mp ht] : (0 : ℝ) < 1 + t).ne')
    · refine DifferentiableOn.sub (by fun_prop) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      exact (((hasDerivAt_id t).const_add 1).log (by
        linarith [Set.mem_Ioi.mp ht] : (0 : ℝ) < 1 + t).ne').differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      have ht_pos : 0 < 1 + t := by linarith
      have hd : HasDerivAt g (1 - t + t ^ 2 - (1 + t)⁻¹) t :=
        (((hasDerivAt_id t).sub (by simpa using (hasDerivAt_pow 2 t).div_const 2)).add
          (by simpa using (hasDerivAt_pow 3 t).div_const 3)).sub
          (by simpa using ((hasDerivAt_id t).const_add 1).log ht_pos.ne')
      rw [hd.deriv, show 1 - t + t ^ 2 - (1 + t)⁻¹ = t ^ 3 / (1 + t) by
        field_simp [ht_pos.ne']; ring]
      exact div_nonneg (pow_nonneg ht0 3) ht_pos.le
  have h0 : g 0 ≤ g x := hmono le_rfl hx hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
    add_zero, Real.log_one] at h0
  linarith

/-- Strict suboptimality counterexample to Lemma 1 / Theorem 2 in the low-rate regime:
for $q_X = 1/5$, $q_Y = 3/10$ ($0 < q_X, q_Y \le 1/2$, matching Figure 1 of the paper) and
$R = \frac{1}{20} H_b(1/5)$, the $p_U(2) = 0$ closed form `bernMECBRPosClosedForm` is strictly
smaller than `iMECBRBernoulli4` (which is attained on the $p_U(1) = 0$ branch). -/
theorem bernoulli_pos_branch_suboptimal_counterexample :
    let qX : ℝ := 1 / 5
    let qY : ℝ := 3 / 10
    let R : ℝ := (1 / 20) * Real.binEntropy (1 / 5)
    bernMECBRPosClosedForm qX qY R < iMECBRBernoulli4 qX qY R := by
  intro qX qY R
  have hHb_pos : 0 < Real.binEntropy (1 / 5) := Real.binEntropy_pos (by norm_num) (by norm_num)
  have hR_nonneg : 0 ≤ R := mul_nonneg (by norm_num) hHb_pos.le
  have hdiv : R / Real.binEntropy (1 / 5) = 1 / 20 := by
    simp only [R]; field_simp [hHb_pos.ne']
  have hα_pos : bernAlphaPos qX qY R = 1 / 20 := by
    rw [bernAlphaPos_def]
    change min (R / Real.binEntropy (1 / 5)) (min ((3 / 10 : ℝ) / (1 / 5))
      ((1 - 3 / 10) / (1 - 1 / 5))) = 1 / 20
    rw [hdiv]; norm_num
  have hα_neg : bernAlphaNeg qX qY R = 1 / 20 := by
    rw [bernAlphaNeg_def]
    change min (R / Real.binEntropy (1 / 5)) (min ((3 / 10 : ℝ) / (1 - 1 / 5))
      ((1 - 3 / 10) / (1 / 5))) = 1 / 20
    rw [hdiv]; norm_num
  have hF_pos_val : bernF qX qY (bernAlphaPos qX qY R) =
      (4 / 5) * Real.binEntropy (29 / 100) + (1 / 5) * Real.binEntropy (34 / 100) := by
    rw [hα_pos, bernF_def]; norm_num [qX, qY]
  have hF_neg_val : bernF qX qY (-bernAlphaNeg qX qY R) =
      (4 / 5) * Real.binEntropy (31 / 100) + (1 / 5) * Real.binEntropy (26 / 100) := by
    rw [hα_neg, bernF_def]; norm_num [qX, qY]
  have hlog_id :
      500 * ((4 / 5) * Real.binEntropy (31 / 100) + (1 / 5) * Real.binEntropy (26 / 100) -
        ((4 / 5) * Real.binEntropy (29 / 100) + (1 / 5) * Real.binEntropy (34 / 100))) =
      26 * Real.log (1 + 3 / 26) + 34 * Real.log (1 + 3 / 31) + 210 * Real.log (1 + 2 / 69) -
        (90 * Real.log (1 + 2 / 29) + 66 * Real.log (1 + 1 / 22) + 74 * Real.log (1 + 3 / 71)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]
    norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (26 : ℝ) = 2 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (74 : ℝ) = 2 * 37 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (69 : ℝ) = 3 * 23 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (33 : ℝ) = 3 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hu1 := log_one_add_le_cubic (x := 3 / 26) (by norm_num)
  have hu2 := log_one_add_le_cubic (x := 3 / 31) (by norm_num)
  have hu3 := log_one_add_le_cubic (x := 2 / 69) (by norm_num)
  have hl1 := Real.le_log_one_add_of_nonneg (x := 2 / 29) (by norm_num)
  have hl2 := Real.le_log_one_add_of_nonneg (x := 1 / 22) (by norm_num)
  have hl3 := Real.le_log_one_add_of_nonneg (x := 3 / 71) (by norm_num)
  have hF_lt : bernF qX qY (-bernAlphaNeg qX qY R) < bernF qX qY (bernAlphaPos qX qY R) := by
    rw [hF_pos_val, hF_neg_val]; linarith
  rw [iMECBRBernoulli4_eq_max (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR_nonneg,
    bernMECBRPosClosedForm_def, bernMECBRNegClosedForm_def]
  exact lt_max_of_lt_right (by linarith)

end BranchReductionAndClosedForm

end Papers.arxiv_2605_09833
