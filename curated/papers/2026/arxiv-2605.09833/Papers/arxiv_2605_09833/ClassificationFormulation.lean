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

public import Papers.arxiv_2605_09833.ProblemFormulation
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Classification-Constrained Minimum Entropy Coupling Formulations

Discrete information-theoretic formulations and binary-symmetric-channel feasibility properties for
rate- and classification-constrained minimum entropy coupling with shared common randomness
(MEC-B-R-C).

## Main declarations

- `Papers.arxiv_2605_09833.extendWithLabel`: extends a joint coupling `PMF (U × X × Z × Y)`
  with a downstream label variable $S$ via a conditional channel $p_{S|X}$ under the Markov chain
  $(U, Z, Y) \leftrightarrow X \leftrightarrow S$.
- `Papers.arxiv_2605_09833.MECBRCFeasible`, `Papers.arxiv_2605_09833.iMECBRC`: rate- and
  classification-constrained MEC-B-R formulation (Definition 2,
  Eq. `\eqref{prob:oneshot_random_def_classification}`) with unconditioned $H(S \mid Y) \le C$.
- `Papers.arxiv_2605_09833.MECBRCCondUFeasible`, `Papers.arxiv_2605_09833.iMECBRCCondU`:
  common-randomness-conditioned classification formulation $H(S \mid Y, U) \le C$ analyzed in
  Appendix C, together with `Papers.arxiv_2605_09833.iMECBRC_le_iMECBRCCondU`.
- `Papers.arxiv_2605_09833.bscMarginalProb`, `Papers.arxiv_2605_09833.bernClassificationM`:
  induced label probabilities $q_S$ and $m = 1 - q_S$ under
  `InformationTheory.binarySymmetricChannel`.
- `Papers.arxiv_2605_09833.MECBRCFeasible_imp_binEntropy_le`,
  `Papers.arxiv_2605_09833.MECBRCCondUFeasible_imp_binEntropy_le`: data-processing feasibility
  bound $C \ge H_b(q_{S_1})$ (Theorem 3).
- `Papers.arxiv_2605_09833.bernEntropy_m_ge_binEntropy_qS1`,
  `Papers.arxiv_2605_09833.bernEntropy_m_eq_binEntropy_qS1_iff`: entropy ordering
  $H_b(m) \ge H_b(q_{S_1})$ with exact equality characterization (Lemma 2).

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Section III.B, Definition 2 (`\label{def:DRC_random_oneshot_def_classification}`,
  Eq. `\eqref{prob:oneshot_random_def_classification}`): `extendWithLabel`, `MECBRCFeasible`,
  `iMECBRC`, `MECBRCCondUFeasible`, `iMECBRCCondU`, `iMECBRC_le_iMECBRCCondU`.
- Section III.B.1 & Appendix C,
  Theorem 3 and Lemma 2: `InformationTheory.binarySymmetricChannel`, `bscMarginalProb`,
  `bernClassificationM`, `MECBRCFeasible_imp_binEntropy_le`,
  `MECBRCCondUFeasible_imp_binEntropy_le`, `bernEntropy_m_ge_binEntropy_qS1`,
  `bernEntropy_m_eq_binEntropy_qS1_iff`.

## Formalization Notes

Appendix C evaluates $H(S \mid Y, U)$ while labeling the expression $H(S \mid Y)$; both the exact
Definition 2 objective `iMECBRC` and the $U$-conditioned relaxation `iMECBRCCondU` are formalized
here alongside their comparison inequality `iMECBRC_le_iMECBRCCondU`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section PrivateFiniteHelpers

private lemma pmf_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 :=
  (tsum_fintype _).symm.trans p.tsum_coe

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    p.map f b = ∑ a : α, if b = f a then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> rfl

end PrivateFiniteHelpers

section ClassificationProblemFormulation

universe u v w

/-- Joint extension of a coupling `pUXZY : PMF (U × X × Z × Y)` with a downstream label `S`
generated conditionally on `X` via `pS_X : X → PMF S`, enforcing the Markov chain
$(U, Z, Y) \leftrightarrow X \leftrightarrow S$. -/
@[expose] def extendWithLabel {U X Z Y S : Type*} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]
    [Fintype S] (pUXZY : PMF (U × X × Z × Y)) (pS_X : X → PMF S) :
    PMF (U × X × Z × Y × S) :=
  PMF.ofFintype
    (fun t ↦ pUXZY (t.1, t.2.1, t.2.2.1, t.2.2.2.1) * pS_X t.2.1 t.2.2.2.2)
    (by
      let e : (U × X × Z × Y × S) ≃ ((U × X × Z × Y) × S) :=
        { toFun := fun t ↦ ((t.1, t.2.1, t.2.2.1, t.2.2.2.1), t.2.2.2.2)
          invFun := fun q ↦ (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e
        (fun t ↦ pUXZY (t.1, t.2.1, t.2.2.1, t.2.2.2.1) * pS_X t.2.1 t.2.2.2.2)
        (fun q ↦ pUXZY q.1 * pS_X q.1.2.1 q.2) (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, pmf_sum_eq_one, mul_one, pmf_sum_eq_one])

/-- Definitional unfolding of `extendWithLabel`. -/
lemma extendWithLabel_def {U X Z Y S : Type*} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]
    [Fintype S] (pUXZY : PMF (U × X × Z × Y)) (pS_X : X → PMF S) :
    extendWithLabel pUXZY pS_X =
      PMF.ofFintype
        (fun t ↦ pUXZY (t.1, t.2.1, t.2.2.1, t.2.2.2.1) * pS_X t.2.1 t.2.2.2.2)
        (by
          let e : (U × X × Z × Y × S) ≃ ((U × X × Z × Y) × S) :=
            { toFun := fun t ↦ ((t.1, t.2.1, t.2.2.1, t.2.2.2.1), t.2.2.2.2)
              invFun := fun q ↦ (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [Fintype.sum_equiv e
            (fun t ↦ pUXZY (t.1, t.2.1, t.2.2.1, t.2.2.2.1) * pS_X t.2.1 t.2.2.2.2)
            (fun q ↦ pUXZY q.1 * pS_X q.1.2.1 q.2) (fun _ ↦ rfl), Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, pmf_sum_eq_one, mul_one, pmf_sum_eq_one]) := rfl

/-- Pointwise mass evaluation of `extendWithLabel`. -/
@[simp, grind =] lemma extendWithLabel_apply {U X Z Y S : Type*} [Fintype U] [Fintype X]
    [Fintype Z] [Fintype Y] [Fintype S] (pUXZY : PMF (U × X × Z × Y)) (pS_X : X → PMF S)
    (u : U) (x : X) (z : Z) (y : Y) (s : S) :
    extendWithLabel pUXZY pS_X (u, x, z, y, s) = pUXZY (u, x, z, y) * pS_X x s := rfl

/-- Feasibility predicate for rate- and classification-constrained MEC with shared common
randomness (Definition 2,
Eq. `\eqref{prob:oneshot_random_def_classification}`): `MECBRFeasible pX pY R pUXZY` together
with the unconditioned classification constraint $H(S \mid Y) \le C$. -/
@[expose] def MECBRCFeasible {U X Z Y S : Type*} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]
    [Fintype S] (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ)
    (pUXZY : PMF (U × X × Z × Y)) : Prop :=
  MECBRFeasible pX pY R pUXZY ∧
  pmfCondEntropy ((extendWithLabel pUXZY pS_X).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) ≤ C

/-- Definitional unfolding of `MECBRCFeasible`. -/
lemma mecbrcFeasible_def {U X Z Y S : Type*} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]
    [Fintype S] (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ)
    (pUXZY : PMF (U × X × Z × Y)) :
    MECBRCFeasible pX pY pS_X R C pUXZY =
      (MECBRFeasible pX pY R pUXZY ∧
        pmfCondEntropy
          ((extendWithLabel pUXZY pS_X).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) ≤ C) := rfl

/-- Rate- and classification-constrained minimum entropy coupling objective
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R, C)$
(Definition 2, Eq. `\eqref{prob:oneshot_random_def_classification}`). -/
@[expose] def iMECBRC {X : Type u} {Y : Type v} {S : Type w}
    [Fintype X] [Fintype Y] [Fintype S]
    (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
    (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
    MECBRCFeasible pX pY pS_X R C pUXZY ∧
    v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}

/-- Definitional unfolding of `iMECBRC`. -/
lemma iMECBRC_def {X : Type u} {Y : Type v} {S : Type w} [Fintype X] [Fintype Y] [Fintype S]
    (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ) :
    iMECBRC pX pY pS_X R C =
      sSup {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
        (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
        MECBRCFeasible pX pY pS_X R C pUXZY ∧
        v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} := rfl

/-- Objective set of `iMECBRC` is bounded above by `min (H(pX)) (H(pY))`. -/
lemma iMECBRC_bddAbove {X : Type u} {Y : Type v} {S : Type w}
    [Fintype X] [Fintype Y] [Fintype S]
    (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ) :
    BddAbove {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
      (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
      MECBRCFeasible pX pY pS_X R C pUXZY ∧
      v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} := by
  refine ⟨min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY), ?_⟩
  rintro v ⟨U, _, Z, _, pUXZY, ⟨⟨⟨hX, hY, _⟩, _⟩, _⟩, rfl⟩
  have hm := pmfMutualInfo_le_min_entropies (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))
  rw [PMF.map_comp, PMF.map_comp] at hm
  have hf1 : (Prod.fst ∘ fun t : U × X × Z × Y ↦ (t.2.1, t.2.2.2)) = fun t ↦ t.2.1 := rfl
  have hf2 : (Prod.snd ∘ fun t : U × X × Z × Y ↦ (t.2.1, t.2.2.2)) = fun t ↦ t.2.2.2 := rfl
  rw [hf1, hf2, hX, hY] at hm
  exact hm

/-- Feasibility predicate for the $U$-conditioned classification relaxation in Appendix C,
replacing $H(S \mid Y) \le C$ with $H(S \mid Y, U) \le C$. -/
@[expose] def MECBRCCondUFeasible {U X Z Y S : Type*}
    [Fintype U] [Fintype X] [Fintype Z] [Fintype Y] [Fintype S]
    (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ)
    (pUXZY : PMF (U × X × Z × Y)) : Prop :=
  MECBRFeasible pX pY R pUXZY ∧
  pmfCondEntropy
    ((extendWithLabel pUXZY pS_X).map (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) ≤ C

/-- Definitional unfolding of `MECBRCCondUFeasible`. -/
lemma mecbrcCondUFeasible_def {U X Z Y S : Type*} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]
    [Fintype S] (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ)
    (pUXZY : PMF (U × X × Z × Y)) :
    MECBRCCondUFeasible pX pY pS_X R C pUXZY =
      (MECBRFeasible pX pY R pUXZY ∧
        pmfCondEntropy
          ((extendWithLabel pUXZY pS_X).map
            (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) ≤ C) := rfl

/-- Optimal mutual information under the $U$-conditioned classification constraint
$H(S \mid Y, U) \le C$ analyzed in Appendix C. -/
@[expose] def iMECBRCCondU {X : Type u} {Y : Type v} {S : Type w}
    [Fintype X] [Fintype Y] [Fintype S]
    (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
    (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
    MECBRCCondUFeasible pX pY pS_X R C pUXZY ∧
    v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}

/-- Definitional unfolding of `iMECBRCCondU`. -/
lemma iMECBRCCondU_def {X : Type u} {Y : Type v} {S : Type w}
    [Fintype X] [Fintype Y] [Fintype S]
    (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ) :
    iMECBRCCondU pX pY pS_X R C =
      sSup {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
        (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
        MECBRCCondUFeasible pX pY pS_X R C pUXZY ∧
        v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} := rfl

/-- Objective set of `iMECBRCCondU` is bounded above by `min (H(pX)) (H(pY))`. -/
lemma iMECBRCCondU_bddAbove {X : Type u} {Y : Type v} {S : Type w}
    [Fintype X] [Fintype Y] [Fintype S]
    (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ) :
    BddAbove {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
      (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
      MECBRCCondUFeasible pX pY pS_X R C pUXZY ∧
      v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} := by
  refine ⟨min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY), ?_⟩
  rintro v ⟨U, _, Z, _, pUXZY, ⟨⟨⟨hX, hY, _⟩, _⟩, _⟩, rfl⟩
  have hm := pmfMutualInfo_le_min_entropies (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))
  rw [PMF.map_comp, PMF.map_comp] at hm
  have hf1 : (Prod.fst ∘ fun t : U × X × Z × Y ↦ (t.2.1, t.2.2.2)) = fun t ↦ t.2.1 := rfl
  have hf2 : (Prod.snd ∘ fun t : U × X × Z × Y ↦ (t.2.1, t.2.2.2)) = fun t ↦ t.2.2.2 := rfl
  rw [hf1, hf2, hX, hY] at hm
  exact hm

/-- Every coupling feasible for `MECBRCFeasible` is also feasible for `MECBRCCondUFeasible`,
since conditioning on `U` reduces conditional entropy. -/
lemma mecbrcFeasible_imp_condU {U X Z Y S : Type*} [Fintype U] [Fintype X] [Fintype Z]
    [Fintype Y] [Fintype S] {pX : PMF X} {pY : PMF Y} {pS_X : X → PMF S} {R C : ℝ}
    {pUXZY : PMF (U × X × Z × Y)} (h : MECBRCFeasible pX pY pS_X R C pUXZY) :
    MECBRCCondUFeasible pX pY pS_X R C pUXZY := by
  refine ⟨h.1, ?_⟩
  let q := (extendWithLabel pUXZY pS_X).map (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))
  have hle := pmfCondEntropy_le_map_snd q Prod.fst
  have hmap : q.map (Prod.map id Prod.fst) =
      (extendWithLabel pUXZY pS_X).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1)) := by
    rw [PMF.map_comp]; rfl
  rw [hmap] at hle
  exact hle.trans h.2

/-- Section III.B classification bound: $H(S \mid Y) \le C$ implies $I(S; Y) \ge H(S) - C$. -/
lemma pmfMutualInfo_ge_entropy_sub_of_condEntropy_le {S Y : Type*} [Fintype S] [Fintype Y]
    {pSY : PMF (S × Y)} {C : ℝ} (hC : pmfCondEntropy pSY ≤ C) :
    pmfShannonEntropyReal (pSY.map Prod.fst) - C ≤ pmfMutualInfo pSY := by
  rw [pmfMutualInfo_eq_fst_sub_cond]
  linarith

/-- Because conditioning on common randomness $U$ reduces entropy
($H(S \mid Y, U) \le H(S \mid Y)$), every coupling feasible for Definition 2 (`iMECBRC`) is also
feasible for the Appendix C relaxation (`iMECBRCCondU`), yielding
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R, C)
\le \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{\mathrm{cond}\text{-}U}(p_X, p_Y, R, C)$. -/
theorem iMECBRC_le_iMECBRCCondU {X : Type u} {Y : Type v} {S : Type w} [Fintype X] [Fintype Y]
    [Fintype S] (pX : PMF X) (pY : PMF Y) (pS_X : X → PMF S) (R C : ℝ) :
    iMECBRC pX pY pS_X R C ≤ iMECBRCCondU pX pY pS_X R C := by
  rw [iMECBRC_def, iMECBRCCondU_def]
  set A := {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
    (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
    MECBRCFeasible pX pY pS_X R C pUXZY ∧
    v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}
  set B := {v : ℝ | ∃ (U : Type (max u v w)) (_ : Fintype U)
    (Z : Type (max u v w)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
    MECBRCCondUFeasible pX pY pS_X R C pUXZY ∧
    v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}
  have hAB : A ⊆ B := by
    rintro v ⟨U, hU, Z, hZ, pUXZY, hfeas, rfl⟩
    exact ⟨U, hU, Z, hZ, pUXZY, mecbrcFeasible_imp_condU hfeas, rfl⟩
  by_cases hA : A.Nonempty
  · exact csSup_le_csSup (iMECBRCCondU_bddAbove pX pY pS_X R C) hA hAB
  · rw [Set.not_nonempty_iff_eq_empty.1 hA, Real.sSup_empty]
    by_cases hB : B.Nonempty
    · obtain ⟨v, hv⟩ := hB
      have hv0 : 0 ≤ v := by
        rcases hv with ⟨_, _, _, _, pUXZY, _, rfl⟩
        exact pmfMutualInfo_nonneg _
      exact hv0.trans (le_csSup (iMECBRCCondU_bddAbove pX pY pS_X R C) hv)
    · rw [Set.not_nonempty_iff_eq_empty.1 hB, Real.sSup_empty]

end ClassificationProblemFormulation

section BinarySymmetricClassificationFeasibility

/-- Natural-logarithm binary entropy formula for `InformationTheory.binarySymmetricChannel`,
derived from `pmfShannonEntropyReal_binarySymmetricChannel_apply`. -/
lemma pmfShannonEntropyReal_binarySymmetricChannel_eq_binEntropy (qS1 : unitInterval) (x : Bool) :
    pmfShannonEntropyReal (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2 x) =
      Real.binEntropy (qS1 : ℝ) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfShannonEntropyReal_binarySymmetricChannel_apply, Real.qaryEntropyBase_def,
    Nat.cast_ofNat, Real.qaryEntropy_two, mul_div_cancel₀ _ hlog2]

/-- Induced marginal probability $q_S = \mathbb{P}(S = 1) = q_X + q_{S_1} - 2 q_X q_{S_1}$ when
$X \sim \mathrm{Bern}(q_X)$ passes through a binary symmetric channel with crossover probability
$q_{S_1}$. -/
@[expose] def bscMarginalProb (qX qS1 : ℝ) : ℝ :=
  qX + qS1 - 2 * qX * qS1

/-- Definitional unfolding of `bscMarginalProb`. -/
lemma bscMarginalProb_def (qX qS1 : ℝ) :
    bscMarginalProb qX qS1 = qX + qS1 - 2 * qX * qS1 := rfl

/-- Induced probability $m = \mathbb{P}(S = 0) = (1 - q_X)(1 - q_{S_1}) + q_X q_{S_1} = 1 - q_S$
appearing in the Bernoulli classification constraint (Theorem 3, Eq. `\eqref{MEC_B_R_C}`). -/
@[expose] def bernClassificationM (qX qS1 : ℝ) : ℝ :=
  (1 - qX) * (1 - qS1) + qX * qS1

/-- Definitional unfolding of `bernClassificationM`. -/
lemma bernClassificationM_def (qX qS1 : ℝ) :
    bernClassificationM qX qS1 = (1 - qX) * (1 - qS1) + qX * qS1 := rfl

/-- Identity $q_S = 1 - m$. -/
lemma bscMarginalProb_eq_one_sub_m (qX qS1 : ℝ) :
    bscMarginalProb qX qS1 = 1 - bernClassificationM qX qS1 := by
  simp only [bscMarginalProb_def, bernClassificationM_def]
  ring

/-- Unit-interval containment $m \in [0, 1]$ for $q_X, q_{S_1} \in [0, 1]$. -/
lemma bernClassificationM_mem_Icc {qX qS1 : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) :
    bernClassificationM qX qS1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bernClassificationM_def]
  refine ⟨by nlinarith, ?_⟩
  have h1 : 0 ≤ (1 - qX) * qS1 := mul_nonneg (sub_nonneg.2 hqX1) hqS0
  have h2 : 0 ≤ qX * (1 - qS1) := mul_nonneg hqX0 (sub_nonneg.2 hqS1)
  linarith

private lemma extendWithLabel_bsc_condEntropy_le {U Z Y : Type*}
    [Fintype U] [Fintype Z] [Fintype Y]
    (qS1 : unitInterval) (pUXZY : PMF (U × Bool × Z × Y)) :
    Real.binEntropy (qS1 : ℝ) ≤
      pmfCondEntropy
        ((extendWithLabel pUXZY (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2)).map
          (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) := by
  classical
  let K : DiscreteChannel Bool Bool := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
  let pE := extendWithLabel pUXZY K
  let pSWV : PMF (Bool × (Bool × U) × (Y × U)) :=
    pE.map (fun t ↦ (t.2.2.2.2, (t.2.1, t.1), (t.2.2.2.1, t.1)))
  let pUXY : PMF (U × Bool × Y) := pUXZY.map (fun t ↦ (t.1, t.2.1, t.2.2.2))
  let pUX : PMF (U × Bool) := pUXZY.map (fun t ↦ (t.1, t.2.1))
  have hpUXY_sum_y : ∀ u x, ∑ y : Y, pUXY (u, x, y) = pUX (u, x) := by
    intro u x
    simp only [pUXY, pUX, pmf_map_apply_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hab : u = a ∧ x = b
    · rcases hab with ⟨rfl, rfl⟩
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_eq_single d (fun y _ hyd ↦ by simp [Ne.symm hyd])
        (fun h ↦ (h (Finset.mem_univ d)).elim)]
      simp
    · have hne1 : ¬((u, x) = (a, b)) := fun h ↦ hab ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
      simp only [hne1, ↓reduceIte, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
      have hne2 : ¬((u, x, y) = (a, b, d)) := fun h ↦
        hab ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
      simp [hne2]
  have hpSWV_eq : ∀ s x u y u',
      pSWV (s, (x, u), (y, u')) =
        if u = u' then pUXY (u, x, y) * K x s else 0 := by
    intro s x u y u'
    simp only [pSWV, pUXY, pmf_map_apply_fintype, Fintype.sum_prod_type]
    by_cases hu : u = u'
    · subst hu
      simp only [↓reduceIte]
      have hlhs : (∑ a : U, ∑ b : Bool, ∑ c : Z, ∑ d : Y, ∑ e : Bool,
          if (s, (x, u), (y, u)) = (e, (b, a), (d, a)) then pE (a, b, c, d, e) else 0) =
          (∑ c : Z, pUXZY (u, x, c, y)) * K x s := by
        rw [Finset.sum_eq_single u (fun a _ hau ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦
          Finset.sum_eq_zero fun e _ ↦ by
            have hne : ¬((s, (x, u), (y, u)) = (e, (b, a), (d, a))) := fun h ↦
              hau (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2.symm
            simp [hne]) (fun h ↦ (h (Finset.mem_univ u)).elim)]
        rw [Finset.sum_eq_single x (fun b _ hbx ↦ Finset.sum_eq_zero fun c _ ↦
          Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦ by
            have hne : ¬((s, (x, u), (y, u)) = (e, (b, u), (d, u))) := fun h ↦
              hbx (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1.symm
            simp [hne]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single y (fun d _ hdy ↦ Finset.sum_eq_zero fun e _ ↦ by
          have hne : ¬((s, (x, u), (y, u)) = (e, (x, u), (d, u))) := fun h ↦
            hdy (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
          simp [hne]) (fun h ↦ (h (Finset.mem_univ y)).elim)]
        rw [Finset.sum_eq_single s (fun e _ hes ↦ by
          have hne : ¬((s, (x, u), (y, u)) = (e, (x, u), (y, u))) := fun h ↦
            hes (Prod.mk.inj h).1.symm
          simp [hne]) (fun h ↦ (h (Finset.mem_univ s)).elim)]
        simp [pE]
      have hrhs : (∑ a : U, ∑ b : Bool, ∑ c : Z, ∑ d : Y,
          if (u, x, y) = (a, b, d) then pUXZY (a, b, c, d) else 0) =
          ∑ c : Z, pUXZY (u, x, c, y) := by
        rw [Finset.sum_eq_single u (fun a _ hau ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
            have hne : ¬((u, x, y) = (a, b, d)) := fun h ↦ hau (Prod.mk.inj h).1.symm
            simp [hne]) (fun h ↦ (h (Finset.mem_univ u)).elim)]
        rw [Finset.sum_eq_single x (fun b _ hbx ↦ Finset.sum_eq_zero fun c _ ↦
          Finset.sum_eq_zero fun d _ ↦ by
            have hne : ¬((u, x, y) = (u, b, d)) := fun h ↦
              hbx (Prod.mk.inj (Prod.mk.inj h).2).1.symm
            simp [hne]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single y (fun d _ hdy ↦ by
          have hne : ¬((u, x, y) = (u, x, d)) := fun h ↦
            hdy (Prod.mk.inj (Prod.mk.inj h).2).2.symm
          simp [hne]) (fun h ↦ (h (Finset.mem_univ y)).elim)]
        simp
      rw [hlhs, hrhs]
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : ¬((s, (x, u), (y, u')) = (e, (b, a), (d, a))) := fun h ↦ hu
        ((Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2.trans
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm)
      simp [hne]
  have hpW : ∀ x u, pSWV.map (fun t ↦ t.2.1) (x, u) = pUX (u, x) := by
    intro x u
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpSWV_eq]
    rw [Fintype.sum_bool]
    have hsum_s : ∀ s : Bool, (∑ a : Bool, ∑ b : U, ∑ y : Y, ∑ u' : U,
        if (x, u) = (a, b) then (if b = u' then pUXY (b, a, y) * K a s else 0)
        else 0) = pUX (u, x) * K x s := by
      intro s
      rw [Finset.sum_eq_single x (fun a _ hxa ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun u' _ ↦ by
          have : ¬((x, u) = (a, b)) := fun h ↦ hxa (Prod.mk.inj h).1.symm
          simp [this]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
      rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun y _ ↦
        Finset.sum_eq_zero fun u' _ ↦ by simp [Ne.symm hbu])
        (fun h ↦ (h (Finset.mem_univ u)).elim)]
      simp only [↓reduceIte]
      have h1 : (∑ y : Y, ∑ u' : U,
          if u = u' then pUXY (u, x, y) * K x s else 0) =
          (∑ y : Y, pUXY (u, x, y)) * K x s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single u (fun b _ hbu ↦ by simp [Ne.symm hbu])
          (fun h ↦ (h (Finset.mem_univ u)).elim)]
        simp
      rw [h1, hpUXY_sum_y]
    rw [hsum_s true, hsum_s false, ← mul_add, ← Fintype.sum_bool, pmf_sum_eq_one, mul_one]
  have hpSW : ∀ s x u, pSWV.map (fun t ↦ (t.1, t.2.1)) (s, (x, u)) =
      pUX (u, x) * K x s := by
    intro s x u
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpSWV_eq]
    rw [Fintype.sum_bool]
    have hsplit : ∀ s' : Bool, (∑ a : Bool, ∑ b : U, ∑ y : Y, ∑ u' : U,
        if (s, (x, u)) = (s', (a, b)) then
          (if b = u' then pUXY (b, a, y) * K a s' else 0) else 0) =
        if s = s' then pUX (u, x) * K x s else 0 := by
      intro s'
      by_cases hss' : s = s'
      · subst hss'
        rw [Finset.sum_eq_single x (fun a _ hxa ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun u' _ ↦ by
            have : ¬((s, (x, u)) = (s, (a, b))) := fun h ↦
              hxa (Prod.mk.inj (Prod.mk.inj h).2).1.symm
            simp [this]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
        rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun y _ ↦
          Finset.sum_eq_zero fun u' _ ↦ by simp [Ne.symm hbu])
          (fun h ↦ (h (Finset.mem_univ u)).elim)]
        simp only [↓reduceIte]
        have h1 : (∑ y : Y, ∑ u' : U,
            if u = u' then pUXY (u, x, y) * K x s else 0) =
            (∑ y : Y, pUXY (u, x, y)) * K x s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single u (fun b _ hbu ↦ by simp [Ne.symm hbu])
            (fun h ↦ (h (Finset.mem_univ u)).elim)]
          simp
        rw [h1, hpUXY_sum_y]
      · simp [hss']
    rw [hsplit true, hsplit false]
    cases s <;> simp
  have hpWV : ∀ x u y u', pSWV.map (fun t ↦ (t.2.1, t.2.2)) ((x, u), (y, u')) =
      if u = u' then pUXY (u, x, y) else 0 := by
    intro x u y u'
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpSWV_eq]
    rw [Fintype.sum_bool]
    by_cases hu : u = u'
    · subst hu
      simp only [↓reduceIte]
      have hterm : ∀ s' : Bool, (∑ a : Bool, ∑ b : U, ∑ c : Y, ∑ d : U,
          if ((x, u), (y, u)) = ((a, b), (c, d)) then
            (if b = d then pUXY (b, a, c) * K a s' else 0) else 0) =
          pUXY (u, x, y) * K x s' := by
        intro s'
        rw [Finset.sum_eq_single x (fun a _ hxa ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
            have : ¬(((x, u), (y, u)) = ((a, b), (c, d))) := fun h ↦
              hxa (Prod.mk.inj (Prod.mk.inj h).1).1.symm
            simp [this]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
        rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun c _ ↦
          Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hbu])
          (fun h ↦ (h (Finset.mem_univ u)).elim)]
        rw [Finset.sum_eq_single y (fun c _ hcy ↦ Finset.sum_eq_zero fun d _ ↦ by
          simp [Ne.symm hcy]) (fun h ↦ (h (Finset.mem_univ y)).elim)]
        simp
      rw [hterm true, hterm false, ← mul_add, ← Fintype.sum_bool, pmf_sum_eq_one, mul_one]
    · simp only [hu, ↓reduceIte]
      have hzero : ∀ s' : Bool, (∑ a : Bool, ∑ b : U, ∑ c : Y, ∑ d : U,
          if ((x, u), (y, u')) = ((a, b), (c, d)) then
            (if b = d then pUXY (b, a, c) * K a s' else 0) else 0) = 0 := by
        intro s'
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases hbd : b = d
        · subst hbd
          have hne : ¬(((x, u), (y, u')) = ((a, b), (c, b))) := fun h ↦ hu
            ((Prod.mk.inj (Prod.mk.inj h).1).2.trans (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
          simp [hne]
        · simp [hbd]
      rw [hzero true, hzero false, add_zero]
  have hmc : IsMarkovChainPMF pSWV := by
    intro s ⟨x, u⟩ ⟨y, u'⟩
    rw [hpSWV_eq, hpW, hpSW, hpWV]
    by_cases hu : u = u'
    · subst hu; simp only [↓reduceIte]; ring
    · simp [hu]
  have hmi := hmc.mutualInfo_xy_le_xz
  rw [pmfMutualInfo_eq_fst_sub_cond, pmfMutualInfo_eq_fst_sub_cond] at hmi
  have hfst1 : (pSWV.map (fun t ↦ (t.1, t.2.2))).map Prod.fst =
      pE.map (fun t ↦ t.2.2.2.2) := by
    rw [PMF.map_comp]; dsimp only [pSWV]; rw [PMF.map_comp]; rfl
  have hfst2 : (pSWV.map (fun t ↦ (t.1, t.2.1))).map Prod.fst =
      pE.map (fun t ↦ t.2.2.2.2) := by
    rw [PMF.map_comp]; dsimp only [pSWV]; rw [PMF.map_comp]; rfl
  rw [hfst1, hfst2] at hmi
  have hcond_le : pmfCondEntropy (pSWV.map (fun t ↦ (t.1, t.2.1))) ≤
      pmfCondEntropy (pSWV.map (fun t ↦ (t.1, t.2.2))) := by linarith
  have hmap_syu : pSWV.map (fun t ↦ (t.1, t.2.2)) =
      pE.map (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1))) := by
    rw [PMF.map_comp]; rfl
  rw [hmap_syu] at hcond_le
  have hkernel : pmfCondEntropy (pSWV.map (fun t ↦ (t.1, t.2.1))) = Real.binEntropy (qS1 : ℝ) := by
    let pXU : PMF (Bool × U) := pUX.map Prod.swap
    have hk : ∀ s (w : Bool × U),
        (pSWV.map (fun t ↦ (t.1, t.2.1))) (s, w) = pXU w * K w.1 s := by
      intro s ⟨x, u⟩
      rw [hpSW]
      congr 1
      simp only [pXU, pmf_map_apply_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun a _ ↦ by
        simp [Ne.symm hbu]) (fun h ↦ (h (Finset.mem_univ u)).elim)]
      rw [Finset.sum_eq_single x (fun a _ hax ↦ by simp [Ne.symm hax])
        (fun h ↦ (h (Finset.mem_univ x)).elim)]
      simp
    rw [pmfCondEntropy_kernel pXU (fun w ↦ K w.1) _ hk]
    simp_rw [K, pmfShannonEntropyReal_binarySymmetricChannel_eq_binEntropy, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
  linarith

/-- Theorem 3 feasibility bound: any
coupling feasible for the $U$-conditioned classification problem satisfies $C \ge H_b(q_{S_1})$. -/
theorem MECBRCCondUFeasible_imp_binEntropy_le {U Z Y : Type*} [Fintype U] [Fintype Z] [Fintype Y]
    {pX : PMF Bool} {pY : PMF Y} {qS1 : unitInterval} {R C : ℝ}
    {pUXZY : PMF (U × Bool × Z × Y)}
    (hfeas : MECBRCCondUFeasible pX pY
      (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C pUXZY) :
    Real.binEntropy (qS1 : ℝ) ≤ C :=
  (extendWithLabel_bsc_condEntropy_le qS1 pUXZY).trans hfeas.2

/-- Theorem 3 feasibility bound: any
coupling feasible for Definition 2 satisfies $C \ge H_b(q_{S_1})$ by data processing
$H(S \mid Y) \ge H(S \mid Y, U) \ge H(S \mid X, U) = H_b(q_{S_1})$. -/
theorem MECBRCFeasible_imp_binEntropy_le {U Z Y : Type*} [Fintype U] [Fintype Z] [Fintype Y]
    {pX : PMF Bool} {pY : PMF Y} {qS1 : unitInterval} {R C : ℝ}
    {pUXZY : PMF (U × Bool × Z × Y)}
    (hfeas : MECBRCFeasible pX pY
      (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C pUXZY) :
    Real.binEntropy (qS1 : ℝ) ≤ C :=
  MECBRCCondUFeasible_imp_binEntropy_le (mecbrcFeasible_imp_condU hfeas)

private lemma binEntropy_eq_two_inv_sub_abs (p : ℝ) :
    Real.binEntropy p = Real.binEntropy (2⁻¹ - |p - 2⁻¹|) := by
  by_cases hp : 2⁻¹ ≤ p
  · rw [abs_of_nonneg (sub_nonneg.2 hp)]
    have : 2⁻¹ - (p - 2⁻¹) = 1 - p := by ring
    rw [this, Real.binEntropy_one_sub]
  · push Not at hp
    rw [abs_of_neg (sub_neg.2 hp)]
    congr 1; ring

/-- Lemma 2: for $q_X, q_{S_1} \in [0, 1]$, the induced Bernoulli
entropy satisfies $H_b(m) \ge H_b(q_{S_1})$, where $m = (1 - q_X)(1 - q_{S_1}) + q_X q_{S_1}$. -/
theorem bernEntropy_m_ge_binEntropy_qS1 {qX qS1 : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) :
    Real.binEntropy qS1 ≤ Real.binEntropy (bernClassificationM qX qS1) := by
  rw [binEntropy_eq_two_inv_sub_abs qS1, binEntropy_eq_two_inv_sub_abs (bernClassificationM qX qS1)]
  have hm_sub : bernClassificationM qX qS1 - 2⁻¹ = 2 * (qX - 2⁻¹) * (qS1 - 2⁻¹) := by
    simp only [bernClassificationM_def]; ring
  have hqX_abs : |qX - 2⁻¹| ≤ 2⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  have hqS_abs : |qS1 - 2⁻¹| ≤ 2⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  have habs_le : |bernClassificationM qX qS1 - 2⁻¹| ≤ |qS1 - 2⁻¹| := by
    rw [hm_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (qS1 - 2⁻¹)]
  refine Real.binEntropy_strictMonoOn.monotoneOn ?_ ?_ (by linarith)
  · exact ⟨by linarith, by linarith [abs_nonneg (qS1 - 2⁻¹)]⟩
  · exact ⟨by linarith, by linarith [abs_nonneg (bernClassificationM qX qS1 - 2⁻¹)]⟩

/-- Lemma 2 equality characterization: for $q_X, q_{S_1} \in [0, 1]$,
$H_b(m) = H_b(q_{S_1})$ if and only if $q_X \in \{0, 1\}$ or $q_{S_1} = 1/2$. -/
theorem bernEntropy_m_eq_binEntropy_qS1_iff {qX qS1 : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) :
    Real.binEntropy (bernClassificationM qX qS1) = Real.binEntropy qS1 ↔
      qX = 0 ∨ qX = 1 ∨ qS1 = 2⁻¹ := by
  rw [binEntropy_eq_two_inv_sub_abs qS1, binEntropy_eq_two_inv_sub_abs (bernClassificationM qX qS1)]
  have hm_sub : bernClassificationM qX qS1 - 2⁻¹ = 2 * (qX - 2⁻¹) * (qS1 - 2⁻¹) := by
    simp only [bernClassificationM_def]; ring
  have hqX_abs : |qX - 2⁻¹| ≤ 2⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  have hqS_abs : |qS1 - 2⁻¹| ≤ 2⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  have habs_le : |bernClassificationM qX qS1 - 2⁻¹| ≤ |qS1 - 2⁻¹| := by
    rw [hm_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (qS1 - 2⁻¹)]
  have hmem1 : 2⁻¹ - |qS1 - 2⁻¹| ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
    ⟨by linarith, by linarith [abs_nonneg (qS1 - 2⁻¹)]⟩
  have hmem2 : 2⁻¹ - |bernClassificationM qX qS1 - 2⁻¹| ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
    ⟨by linarith, by linarith [abs_nonneg (bernClassificationM qX qS1 - 2⁻¹)]⟩
  rw [Real.binEntropy_strictMonoOn.injOn.eq_iff hmem2 hmem1]
  have habs_eq : |bernClassificationM qX qS1 - 2⁻¹| = |qS1 - 2⁻¹| ↔
      qX = 0 ∨ qX = 1 ∨ qS1 = 2⁻¹ := by
    rw [hm_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      by_cases hs : |qS1 - 2⁻¹| = 0
      · right; right; linarith [abs_eq_zero.1 hs]
      · have h1 : 2 * |qX - 2⁻¹| = 1 := mul_right_cancel₀ hs (by linarith)
        by_cases hx : 2⁻¹ ≤ qX
        · rw [abs_of_nonneg (sub_nonneg.2 hx)] at h1; right; left; linarith
        · push Not at hx; rw [abs_of_neg (sub_neg.2 hx)] at h1; left; linarith
    · rintro (rfl | rfl | rfl) <;> norm_num
  constructor
  · intro h; exact habs_eq.1 (by linarith)
  · intro h; have := habs_eq.2 h; linarith

private lemma ofReal_four_prod_add {a b c d e f g h i j k l r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (heq : a * b * c + d * e * f + (g * h * i + j * k * l) = r) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c +
      ENNReal.ofReal d * ENNReal.ofReal e * ENNReal.ofReal f +
      (ENNReal.ofReal g * ENNReal.ofReal h * ENNReal.ofReal i +
      ENNReal.ofReal j * ENNReal.ofReal k * ENNReal.ofReal l) = ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb),
    ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (mul_nonneg hd he),
    ← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_mul (mul_nonneg hg hh),
    ← ENNReal.ofReal_mul hj, ← ENNReal.ofReal_mul (mul_nonneg hj hk),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg ha hb) hc) (mul_nonneg (mul_nonneg hd he) hf),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hg hh) hi) (mul_nonneg (mul_nonneg hj hk) hl),
    ← ENNReal.ofReal_add
      (add_nonneg (mul_nonneg (mul_nonneg ha hb) hc) (mul_nonneg (mul_nonneg hd he) hf))
      (add_nonneg (mul_nonneg (mul_nonneg hg hh) hi) (mul_nonneg (mul_nonneg hj hk) hl)),
    heq]

/-- Intended-domain non-vacuity check: for $q_X = 3/10$, $q_Y = 2/5$, $q_{S_1} = 1/100$,
$R = 1$, and $C = 1$, the independent coupling is feasible for `MECBRCFeasible`. -/
theorem exists_mecbrcFeasible_bernoulli_witness :
    let qX : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
    ∃ (U Z : Type) (_ : Fintype U) (_ : Fintype Z) (pUXZY : PMF (U × Bool × Z × Bool)),
      MECBRCFeasible (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) 1 1 pUXZY := by
  intro qX qY qS1
  let K : DiscreteChannel Bool Bool := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
  let pUXZY : PMF (Unit × Bool × Unit × Bool) :=
    ((bernPMF qX).prod (bernPMF qY)).map (fun xy ↦ ((), xy.1, (), xy.2))
  have hp : ∀ x y, pUXZY ((), x, (), y) = bernPMF qX x * bernPMF qY y := by
    intro x y
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x (fun a _ hax ↦ Finset.sum_eq_zero fun b _ ↦ by
      have : ¬(((), x, (), y) = ((), a, (), b)) := fun h ↦
        hax (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      simp [this]) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
    refine (Finset.sum_eq_single y (fun b _ hby ↦ by
      have : ¬(((), x, (), y) = ((), x, (), b)) := fun h ↦
        hby (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
      simp [this]) (fun h ↦ (h (Finset.mem_univ y)).elim)).trans ?_
    simp [PMF.prod_apply]
  have hsumY : ∑ y : Bool, bernPMF qY y = 1 := pmf_sum_eq_one (bernPMF qY)
  have hsumX : ∑ x : Bool, bernPMF qX x = 1 := pmf_sum_eq_one (bernPMF qX)
  have hX : pUXZY.map (fun t ↦ t.2.1) = bernPMF qX := by
    ext x
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, hp, ← Finset.mul_sum, hsumY, mul_one]
    · intro a _ hax; simp [Ne.symm hax]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hY : pUXZY.map (fun t ↦ t.2.2.2) = bernPMF qY := by
    ext y
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    rw [Finset.sum_comm, Finset.sum_eq_single y]
    · simp only [↓reduceIte, hp, ← Finset.sum_mul, hsumX, one_mul]
    · intro b _ hby; simp [Ne.symm hby]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hInM : IsInM (bernPMF qX) (bernPMF qY) pUXZY := by
    refine ⟨hX, hY, PMF.pure (), fun _ ↦ PMF.pure (), fun _ ↦ bernPMF qY, ?_⟩
    intro ⟨⟩ x ⟨⟩ y
    rw [hp]
    simp [PMF.pure_apply]
  have hR : pmfCondEntropy (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) ≤ 1 := by
    have hZ : (pUXZY.map (fun t ↦ (t.2.2.1, t.1))).map Prod.fst = PMF.pure () := by
      ext ⟨⟩
      rw [PMF.map_comp, pmf_map_apply_fintype, PMF.pure_apply_self]
      simp only [↓reduceIte]
      exact pmf_sum_eq_one pUXZY
    exact (pmfCondEntropy_le_shannonEntropy _).trans (by
      rw [hZ, pmfShannonEntropyReal_pure]; norm_num)
  have hC : pmfCondEntropy
      ((extendWithLabel pUXZY K).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) ≤ 1 := by
    have hS_le : pmfShannonEntropyReal
        (((extendWithLabel pUXZY K).map
          (fun t ↦ (t.2.2.2.2, t.2.2.2.1))).map Prod.fst) ≤ Real.log 2 := by
      have hfst : (((extendWithLabel pUXZY K).map
          (fun t ↦ (t.2.2.2.2, t.2.2.2.1))).map Prod.fst) =
          bernPMF (⟨(qS1 : ℝ) + (qX : ℝ) - 2 * (qX : ℝ) * (qS1 : ℝ),
            by norm_num [qX, qS1], by norm_num [qX, qS1]⟩ : unitInterval) := by
        ext s
        rw [PMF.map_comp, pmf_map_apply_fintype]
        simp only [Fintype.sum_prod_type, Fintype.sum_unique, extendWithLabel_apply, hp]
        rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        cases s <;>
          simp only [K, bernPMF_true, bernPMF_false, binarySymmetricChannel_apply] <;>
          dsimp only [qX, qY, qS1] <;>
          norm_num <;>
          (apply ofReal_four_prod_add <;> norm_num)
      rw [hfst, pmfShannonEntropyReal_bernPMF]
      exact Real.binEntropy_le_log_two
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    exact (pmfCondEntropy_le_shannonEntropy _).trans (hS_le.trans hlog2)
  exact ⟨Unit, Unit, inferInstance, inferInstance, pUXZY, ⟨hInM, hR⟩, hC⟩

end BinarySymmetricClassificationFeasibility

end Papers.arxiv_2605_09833
