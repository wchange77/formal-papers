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

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation for Constrained Minimum Entropy Coupling

Discrete information-theoretic formulations of rate-constrained minimum entropy coupling (MEC-B),
rate-constrained MEC with shared common randomness (MEC-B-R), and the deterministic-encoding
coupling formulation on finite discrete alphabets.

## Main declarations

- `Papers.arxiv_2605_09833.pmfMutualInfo`: real-valued mutual information $I(X; Y)$ of a joint
  `PMF (X × Y)`, bridged to `InformationTheory.mutualInfo`.
- `Papers.arxiv_2605_09833.pmfCondEntropy`: real-valued conditional Shannon entropy $H(X \mid Y)$
  of a joint `PMF (X × Y)`, bridged to `InformationTheory.condEntropyReal`.
- `Papers.arxiv_2605_09833.IsMarkovChainPMF`: Markov chain condition $X \leftrightarrow Z
  \leftrightarrow Y$ for a triple `PMF (X × Z × Y)`.
- `Papers.arxiv_2605_09833.MECBFeasible`, `Papers.arxiv_2605_09833.iMECB`: rate-constrained
  minimum entropy coupling objective $\mathcal{I}_{\mathrm{MEC\text{-}B}}(p_X, p_Y, R)$.
- `Papers.arxiv_2605_09833.IsInM`, `Papers.arxiv_2605_09833.MECBRFeasible`,
  `Papers.arxiv_2605_09833.iMECBR`: joint-distribution family $M(p_X, p_Y)$ and rate-constrained
  MEC with shared common randomness $\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$.
- `Papers.arxiv_2605_09833.IsInQ`, `Papers.arxiv_2605_09833.MECBRDetFeasible`,
  `Papers.arxiv_2605_09833.iMECBRDet`: deterministic-given-$(X, U)$ coupling family $Q(p_X, p_Y)$
  and deterministic MEC-B-R objective.
- `Papers.arxiv_2605_09833.iMECB_le_iMECBR`: deterministic MEC-B never exceeds common-randomness
  MEC-B-R.
- `Papers.arxiv_2605_09833.bernPMF`: Bernoulli `PMF Bool` parameterized by `unitInterval`,
  bridged to `ProbabilityTheory.bernoulliMeasure`.

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Section II, Eq. `\eqref{eq:mecb_rewrite}`: `IsMarkovChainPMF`, `MECBFeasible`, `iMECB`,
  `iMECB_mono_rate`, `iMECB_le_min_entropies`.
- Section III.A, Definition 1 (`\label{def:mecb_randomness}`, Eq. `\eqref{prob:mecb_randomness}`):
  `IsInM`, `MECBRFeasible`, `iMECBR`, `iMECB_le_iMECBR`.
- Section III.A, Theorem 1 (`\label{thm:oneshot_random}`,
  Eq. `\eqref{prob:mecb_randomness_deterministic_convert}`): `IsInQ`, `MECBRDetFeasible`,
  `iMECBRDet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section DiscreteInfoHelpers

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Real-valued mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$ of a joint probability mass
function on `α × β`. -/
def pmfMutualInfo (p : PMF (α × β)) : ℝ :=
  pmfShannonEntropyReal (p.map Prod.fst) + pmfShannonEntropyReal (p.map Prod.snd) -
    pmfShannonEntropyReal p

/-- Definitional unfolding of `pmfMutualInfo`. -/
lemma pmfMutualInfo_def (p : PMF (α × β)) :
    pmfMutualInfo p =
      pmfShannonEntropyReal (p.map Prod.fst) + pmfShannonEntropyReal (p.map Prod.snd) -
        pmfShannonEntropyReal p := rfl

/-- Real-valued conditional Shannon entropy $H(X \mid Y)$ of a joint `PMF (α × β)`. -/
def pmfCondEntropy (p : PMF (α × β)) : ℝ :=
  ∑ y : β, ∑ x : α, (p (x, y)).toReal * Real.log ((p.map Prod.snd y).toReal / (p (x, y)).toReal)

/-- Definitional unfolding of `pmfCondEntropy`. -/
lemma pmfCondEntropy_def (p : PMF (α × β)) :
    pmfCondEntropy p =
      ∑ y : β, ∑ x : α,
        (p (x, y)).toReal * Real.log ((p.map Prod.snd y).toReal / (p (x, y)).toReal) := rfl

/-- Bridge between `pmfCondEntropy p` and `InformationTheory.condEntropyReal p.toMeasure`. -/
theorem pmfCondEntropy_eq_condEntropyReal [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    pmfCondEntropy p = condEntropyReal p.toMeasure := by
  rw [pmfCondEntropy_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hxy : p.toMeasure.real {(x, y)} = (p (x, y)).toReal := by
    rw [Measure.real, p.toMeasure_apply_singleton (x, y) (measurableSet_singleton _)]
  have hsnd : p.toMeasure.snd.real {y} = (p.map Prod.snd y).toReal := by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton _),
      p.toMeasure_apply (measurable_snd (measurableSet_singleton _)), PMF.map_apply]
    congr 1
    refine tsum_congr fun z ↦ ?_
    by_cases hzy : y = z.2 <;> simp [hzy, eq_comm]
  rw [hxy, hsnd]

/-- Bridge between `pmfMutualInfo p` and `(InformationTheory.mutualInfo p.toMeasure).toReal`. -/
theorem pmfMutualInfo_eq_toReal_mutualInfo [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    pmfMutualInfo p = (mutualInfo p.toMeasure).toReal := by
  have hfst : p.toMeasure.fst = (p.map Prod.fst).toMeasure := by
    rw [Measure.fst, ← PMF.toMeasure_map _ _ measurable_fst]
  have hsnd : p.toMeasure.snd = (p.map Prod.snd).toMeasure := by
    rw [Measure.snd, ← PMF.toMeasure_map _ _ measurable_snd]
  rw [pmfMutualInfo_def, toReal_mutualInfo_eq, hfst, hsnd,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]

/-- Mutual information of a joint `PMF` is nonnegative. -/
lemma pmfMutualInfo_nonneg (p : PMF (α × β)) : 0 ≤ pmfMutualInfo p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [pmfMutualInfo_eq_toReal_mutualInfo]
  exact ENNReal.toReal_nonneg

/-- Conditional entropy of a joint `PMF` is nonnegative. -/
lemma pmfCondEntropy_nonneg (p : PMF (α × β)) : 0 ≤ pmfCondEntropy p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [pmfCondEntropy_eq_condEntropyReal]
  exact condEntropyReal_nonneg p.toMeasure

/-- Chain rule $H(X, Y) = H(Y) + H(X \mid Y)$ for a joint `PMF (α × β)`. -/
lemma pmfShannonEntropyReal_eq_snd_add_pmfCondEntropy (p : PMF (α × β)) :
    pmfShannonEntropyReal p = pmfShannonEntropyReal (p.map Prod.snd) + pmfCondEntropy p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hsnd : p.toMeasure.snd = (p.map Prod.snd).toMeasure := by
    rw [Measure.snd, ← PMF.toMeasure_map _ _ measurable_snd]
  rw [← shannonEntropyReal_toMeasure, shannonEntropyReal_eq_snd_add_condEntropyReal p.toMeasure,
    hsnd, shannonEntropyReal_toMeasure, pmfCondEntropy_eq_condEntropyReal]

/-- Identity $I(X; Y) = H(X) - H(X \mid Y)$ for a joint `PMF (α × β)`. -/
lemma pmfMutualInfo_eq_fst_sub_cond (p : PMF (α × β)) :
    pmfMutualInfo p = pmfShannonEntropyReal (p.map Prod.fst) - pmfCondEntropy p := by
  rw [pmfMutualInfo_def, pmfShannonEntropyReal_eq_snd_add_pmfCondEntropy]
  ring

/-- Symmetry $I(X; Y) = I(Y; X)$ for a joint `PMF (α × β)`. -/
lemma pmfMutualInfo_swap (p : PMF (α × β)) :
    pmfMutualInfo (p.map Prod.swap) = pmfMutualInfo p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  have hswap : pmfShannonEntropyReal (p.map Prod.swap) = pmfShannonEntropyReal p := by
    rw [← shannonEntropyReal_toMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    exact (shannonEntropyReal_map_equiv MeasurableEquiv.prodComm p.toMeasure).trans
      (shannonEntropyReal_toMeasure p)
  rw [pmfMutualInfo_def, pmfMutualInfo_def, PMF.map_comp, PMF.map_comp,
    show Prod.fst ∘ (Prod.swap : α × β → β × α) = Prod.snd from rfl,
    show Prod.snd ∘ (Prod.swap : α × β → β × α) = Prod.fst from rfl, hswap, add_comm]

/-- Identity $I(X; Y) = H(Y) - H(Y \mid X)$ for a joint `PMF (α × β)`. -/
lemma pmfMutualInfo_eq_snd_sub_cond_swap (p : PMF (α × β)) :
    pmfMutualInfo p =
      pmfShannonEntropyReal (p.map Prod.snd) - pmfCondEntropy (p.map Prod.swap) := by
  rw [← pmfMutualInfo_swap, pmfMutualInfo_eq_fst_sub_cond, PMF.map_comp]
  rfl

/-- Conditioning reduces entropy: $H(X \mid Y) \le H(X)$ for any joint `PMF (α × β)`. -/
lemma pmfCondEntropy_le_shannonEntropy (p : PMF (α × β)) :
    pmfCondEntropy p ≤ pmfShannonEntropyReal (p.map Prod.fst) := by
  linarith [pmfMutualInfo_eq_fst_sub_cond p, pmfMutualInfo_nonneg p]

/-- Mutual information is bounded above by the marginal entropies: $I(X; Y) \le H(X)$ and
$I(X; Y) \le H(Y)$. -/
lemma pmfMutualInfo_le_min_entropies (p : PMF (α × β)) :
    pmfMutualInfo p ≤
      min (pmfShannonEntropyReal (p.map Prod.fst)) (pmfShannonEntropyReal (p.map Prod.snd)) := by
  refine le_min ?_ ?_
  · linarith [pmfMutualInfo_eq_fst_sub_cond p, pmfCondEntropy_nonneg p]
  · linarith [pmfMutualInfo_eq_snd_sub_cond_swap p, pmfCondEntropy_nonneg (p.map Prod.swap)]

/-- Two-sided data-processing inequality for `pmfMutualInfo` under deterministic maps. -/
lemma pmfMutualInfo_map_prodMap_le {δ ε : Type*} [Fintype δ] [Fintype ε]
    (p : PMF (α × β)) (f : α → δ) (g : β → ε) :
    pmfMutualInfo (p.map (Prod.map f g)) ≤ pmfMutualInfo p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace δ := ⊤
  let _ : MeasurableSpace ε := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace δ := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace ε := ⟨fun _ ↦ trivial⟩
  rw [pmfMutualInfo_eq_toReal_mutualInfo, pmfMutualInfo_eq_toReal_mutualInfo,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete]
  exact ENNReal.toReal_mono (mutualInfo_ne_top_of_fintype p.toMeasure)
    (mutualInfo_map_prodMap_le p.toMeasure Measurable.of_discrete Measurable.of_discrete)

/-- Conditional data-processing along the conditioning variable:
$H(X \mid Y) \le H(X \mid g(Y))$. -/
lemma pmfCondEntropy_le_map_snd {ε : Type*} [Fintype ε] (p : PMF (α × β)) (g : β → ε) :
    pmfCondEntropy p ≤ pmfCondEntropy (p.map (Prod.map id g)) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace ε := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace ε := ⟨fun _ ↦ trivial⟩
  have h1 : pmfCondEntropy p = condEntropyRVReal Prod.fst Prod.snd p.toMeasure := by
    rw [pmfCondEntropy_eq_condEntropyReal, condEntropyRVReal_def,
      show (fun ω : α × β ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id]
  have h2 : pmfCondEntropy (p.map (Prod.map id g)) =
      condEntropyRVReal Prod.fst (g ∘ Prod.snd) p.toMeasure := by
    rw [pmfCondEntropy_eq_condEntropyReal, condEntropyRVReal_def,
      ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    rfl
  rw [h1, h2]
  exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete

/-- Data-processing on the target variable: $H(f(X) \mid Y) \le H(X \mid Y)$. -/
lemma pmfCondEntropy_map_fst_le {δ : Type*} [Fintype δ] (p : PMF (α × β)) (f : α → δ) :
    pmfCondEntropy (p.map (Prod.map f id)) ≤ pmfCondEntropy p := by
  have h1 := pmfShannonEntropyReal_eq_snd_add_pmfCondEntropy (p.map (Prod.map f id))
  have h2 := pmfShannonEntropyReal_eq_snd_add_pmfCondEntropy p
  have hsnd : (p.map (Prod.map f id)).map Prod.snd = p.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hle := pmfShannonEntropyReal_map_le p (Prod.map f id)
  rw [hsnd] at h1
  linarith

/-- Decomposition of conditional entropy $H(X \mid Y) = \sum_y p_Y(y) H(X \mid Y = y)$ for a
kernel-generated joint `PMF (α × β)` with $p(x, y) = p_Y(y)\,K(y)(x)$. -/
lemma pmfCondEntropy_kernel (pY : PMF β) (K : β → PMF α) (p : PMF (α × β))
    (hp : ∀ x y, p (x, y) = pY y * K y x) :
    pmfCondEntropy p = ∑ y : β, (pY y).toReal * pmfShannonEntropyReal (K y) := by
  have hsnd : p.map Prod.snd = pY := by
    ext y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_eq_single y (fun b _ hby ↦ Finset.sum_eq_zero fun a _ ↦ by
      simp [Ne.symm hby]) (fun h ↦ (h (Finset.mem_univ y)).elim)).trans ?_
    simp_rw [ite_true, hp, ← Finset.mul_sum]
    have hK : ∑ x : α, K y x = 1 := (tsum_fintype _).symm.trans (K y).tsum_coe
    rw [hK, mul_one]
  rw [pmfCondEntropy_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hsnd, pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp, ENNReal.toReal_mul, Real.negMulLog]
  by_cases hy : (pY y).toReal = 0
  · simp [hy]
  · by_cases hx : (K y x).toReal = 0
    · simp [hx]
    · rw [div_mul_cancel_left₀ hy, Real.log_inv]
      ring

/-- Deterministic vanishing of `pmfCondEntropy`: $H(X \mid Y) = 0$ iff for every $y$ with positive
marginal mass, $X$ is almost surely a single point given $Y = y$. -/
lemma pmfCondEntropy_eq_zero_iff (p : PMF (α × β)) :
    pmfCondEntropy p = 0 ↔
      ∀ y : β, p.map Prod.snd y ≠ 0 → ∃ x : α, p (x, y) = p.map Prod.snd y := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [pmfCondEntropy_eq_condEntropyReal, condEntropyReal_eq_zero_iff]
  refine forall_congr' fun y ↦ ?_
  have hsnd : p.toMeasure.snd {y} = p.map Prod.snd y := by
    rw [Measure.snd_apply (measurableSet_singleton y),
      p.toMeasure_apply (measurable_snd (measurableSet_singleton y)), PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    by_cases hzy : y = z.2 <;> simp [hzy, eq_comm]
  rw [hsnd]
  refine imp_congr_right fun _ ↦ exists_congr fun x ↦ ?_
  rw [p.toMeasure_apply_singleton (x, y) (measurableSet_singleton (x, y))]

end DiscreteInfoHelpers

section ProblemFormulations

universe u v

/-- Markov chain predicate $X \leftrightarrow Z \leftrightarrow Y$ for a triple `PMF (X × Z × Y)`:
for every $(x, z, y)$, $p_{X,Z,Y}(x, z, y) \cdot p_Z(z) = p_{X,Z}(x, z) \cdot p_{Z,Y}(z, y)$. -/
def IsMarkovChainPMF {X Y Z : Type*} (pXZY : PMF (X × Z × Y)) : Prop :=
  ∀ x z y,
    pXZY (x, z, y) * pXZY.map (fun t ↦ t.2.1) z =
      pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) * pXZY.map (fun t ↦ (t.2.1, t.2.2)) (z, y)

/-- Definitional unfolding of `IsMarkovChainPMF`. -/
lemma isMarkovChainPMF_def {X Y Z : Type*} (pXZY : PMF (X × Z × Y)) :
    IsMarkovChainPMF pXZY =
      ∀ x z y,
        pXZY (x, z, y) * pXZY.map (fun t ↦ t.2.1) z =
          pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) *
            pXZY.map (fun t ↦ (t.2.1, t.2.2)) (z, y) := rfl

/-- Feasibility predicate for the rate-constrained MEC problem
(MEC-B, Eq. `\eqref{eq:mecb_rewrite}`): `pXZY` has marginals `pX` and `pY`, satisfies the Markov
chain $X \leftrightarrow Z \leftrightarrow Y$, and satisfies the rate bound $H(Z) \le R$. -/
def MECBFeasible {X Y Z : Type*} [Fintype Z]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) (pXZY : PMF (X × Z × Y)) : Prop :=
  pXZY.map Prod.fst = pX ∧
  pXZY.map (fun t ↦ t.2.2) = pY ∧
  IsMarkovChainPMF pXZY ∧
  pmfShannonEntropyReal (pXZY.map (fun t ↦ t.2.1)) ≤ R

/-- Definitional unfolding of `MECBFeasible`. -/
lemma mecbFeasible_def {X Y Z : Type*} [Fintype Z]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) (pXZY : PMF (X × Z × Y)) :
    MECBFeasible pX pY R pXZY =
      (pXZY.map Prod.fst = pX ∧
        pXZY.map (fun t ↦ t.2.2) = pY ∧
        IsMarkovChainPMF pXZY ∧
        pmfShannonEntropyReal (pXZY.map (fun t ↦ t.2.1)) ≤ R) := rfl

/-- Rate-constrained minimum entropy coupling objective
$\mathcal{I}_{\mathrm{MEC\text{-}B}}(p_X, p_Y, R)$ (Eq. `\eqref{eq:mecb_rewrite}`). -/
def iMECB {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (Z : Type (max u v)) (_ : Fintype Z) (pXZY : PMF (X × Z × Y)),
    MECBFeasible pX pY R pXZY ∧ v = pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.2)))}

/-- Definitional unfolding of `iMECB`. -/
lemma iMECB_def {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) :
    iMECB pX pY R =
      sSup {v : ℝ | ∃ (Z : Type (max u v)) (_ : Fintype Z) (pXZY : PMF (X × Z × Y)),
        MECBFeasible pX pY R pXZY ∧ v = pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.2)))} := rfl

/-- Data-processing inequality along a Markov chain $X \leftrightarrow Z \leftrightarrow Y$:
$I(X; Y) \le I(X; Z)$. -/
lemma IsMarkovChainPMF.mutualInfo_xy_le_xz {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {pXZY : PMF (X × Z × Y)} (hmc : IsMarkovChainPMF pXZY) :
    pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.2))) ≤
      pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.1))) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace Z := ⟨fun _ ↦ trivial⟩
  set P := pXZY.toMeasure
  have hcmi : condMutualInfoRVReal Prod.fst (fun t : X × Z × Y ↦ t.2.2)
      (fun t : X × Z × Y ↦ t.2.1) P = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    intro x y z
    have h1 : P.real (Prod.fst ⁻¹' {x} ∩
        ((fun t : X × Z × Y ↦ t.2.2) ⁻¹' {y} ∩ (fun t : X × Z × Y ↦ t.2.1) ⁻¹' {z})) =
        (pXZY (x, z, y)).toReal := by
      have hset : Prod.fst ⁻¹' {x} ∩
          ((fun t : X × Z × Y ↦ t.2.2) ⁻¹' {y} ∩ (fun t : X × Z × Y ↦ t.2.1) ⁻¹' {z}) =
          ({(x, z, y)} : Set (X × Z × Y)) := by
        ext ⟨a, b, c⟩; simp [and_comm]
      rw [hset, Measure.real, pXZY.toMeasure_apply_singleton (x, z, y) MeasurableSet.of_discrete]
    have h2 : P.real ((fun t : X × Z × Y ↦ t.2.1) ⁻¹' {z}) =
        (pXZY.map (fun t ↦ t.2.1) z).toReal := by
      rw [Measure.real, pXZY.toMeasure_apply MeasurableSet.of_discrete, PMF.map_apply]
      congr 1
      refine tsum_congr fun t ↦ ?_
      by_cases ht : z = t.2.1 <;> simp [ht, eq_comm]
    have h3 : P.real (Prod.fst ⁻¹' {x} ∩ (fun t : X × Z × Y ↦ t.2.1) ⁻¹' {z}) =
        (pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z)).toReal := by
      rw [Measure.real, pXZY.toMeasure_apply MeasurableSet.of_discrete, PMF.map_apply]
      congr 1
      refine tsum_congr fun t ↦ ?_
      by_cases ht : x = t.1 ∧ z = t.2.1 <;> simp [ht, Prod.ext_iff, eq_comm]
    have h4 : P.real ((fun t : X × Z × Y ↦ t.2.2) ⁻¹' {y} ∩
        (fun t : X × Z × Y ↦ t.2.1) ⁻¹' {z}) =
        (pXZY.map (fun t ↦ (t.2.1, t.2.2)) (z, y)).toReal := by
      rw [Measure.real, pXZY.toMeasure_apply MeasurableSet.of_discrete, PMF.map_apply]
      congr 1
      refine tsum_congr fun t ↦ ?_
      by_cases ht1 : z = t.2.1 <;> by_cases ht2 : y = t.2.2 <;>
        simp [ht1, ht2, Prod.ext_iff, eq_comm]
    rw [h1, h2, h3, h4, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hmc x z y]
  have hcond : condEntropyRVReal Prod.fst (fun t : X × Z × Y ↦ t.2.1) P ≤
      condEntropyRVReal Prod.fst (fun t : X × Z × Y ↦ t.2.2) P := by
    have h1 := condEntropyRVReal_prod_right_le
      (U := (Prod.fst : X × Z × Y → X)) (V := fun t : X × Z × Y ↦ t.2.1)
      (W := fun t : X × Z × Y ↦ t.2.2) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
    have h2 := condMutualInfoRVReal_eq_cond_sub
      (U := (Prod.fst : X × Z × Y → X)) (V := fun t : X × Z × Y ↦ t.2.2)
      (W := fun t : X × Z × Y ↦ t.2.1) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
    have hswap : condEntropyRVReal Prod.fst (fun ω : X × Z × Y ↦ (ω.2.2, ω.2.1)) P =
        condEntropyRVReal Prod.fst (fun ω : X × Z × Y ↦ (ω.2.1, ω.2.2)) P := by
      change condEntropyRVReal Prod.fst
        (MeasurableEquiv.prodComm ∘ fun ω : X × Z × Y ↦ (ω.2.1, ω.2.2)) P = _
      exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    linarith
  have hxy : pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.2))) =
      shannonEntropyRVReal Prod.fst P -
        condEntropyRVReal Prod.fst (fun t : X × Z × Y ↦ t.2.2) P := by
    rw [pmfMutualInfo_eq_toReal_mutualInfo,
      ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      ← mutualInfoRV_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hxz : pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.1))) =
      shannonEntropyRVReal Prod.fst P -
        condEntropyRVReal Prod.fst (fun t : X × Z × Y ↦ t.2.1) P := by
    rw [pmfMutualInfo_eq_toReal_mutualInfo,
      ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      ← mutualInfoRV_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  linarith

/-- Objective set of `iMECB` is bounded above by `min R (min (H(pX)) (H(pY)))`. -/
lemma iMECB_bddAbove {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) :
    BddAbove {v : ℝ | ∃ (Z : Type (max u v)) (_ : Fintype Z) (pXZY : PMF (X × Z × Y)),
      MECBFeasible pX pY R pXZY ∧ v = pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.2)))} := by
  refine ⟨min R (min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY)), ?_⟩
  rintro v ⟨Z, _, pXZY, ⟨hX, hY, hmc, hR⟩, rfl⟩
  have h1 : pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.2))) ≤ R := by
    have hm1 := hmc.mutualInfo_xy_le_xz
    have hm2 := (le_min_iff.1 (pmfMutualInfo_le_min_entropies (pXZY.map (fun t ↦ (t.1, t.2.1))))).2
    rw [PMF.map_comp] at hm2
    exact (hm1.trans hm2).trans hR
  have h2 : pmfMutualInfo (pXZY.map (fun t ↦ (t.1, t.2.2))) ≤
      min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY) := by
    have hm := pmfMutualInfo_le_min_entropies (pXZY.map (fun t ↦ (t.1, t.2.2)))
    rw [PMF.map_comp, PMF.map_comp] at hm
    have hf1 : (Prod.fst ∘ fun t : X × Z × Y ↦ (t.1, t.2.2)) = Prod.fst := rfl
    have hf2 : (Prod.snd ∘ fun t : X × Z × Y ↦ (t.1, t.2.2)) = fun t ↦ t.2.2 := rfl
    rw [hf1, hf2, hX, hY] at hm
    exact hm
  exact le_min h1 h2

/-- Upper bound $\mathcal{I}_{\mathrm{MEC\text{-}B}}(p_X, p_Y, R) \le \min(R, H(p_X), H(p_Y))$
whenever the MEC-B feasible set is nonempty. -/
theorem iMECB_le_min_entropies {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ)
    (hne : ∃ (Z : Type (max u v)) (_ : Fintype Z) (pXZY : PMF (X × Z × Y)),
      MECBFeasible pX pY R pXZY) :
    iMECB pX pY R ≤ min R (min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY)) := by
  obtain ⟨Z, hfinZ, pXZY, hfeas⟩ := hne
  refine csSup_le ⟨_, Z, hfinZ, pXZY, hfeas, rfl⟩ ?_
  rintro v ⟨Z', _, pXZY', ⟨hX, hY, hmc, hR⟩, rfl⟩
  have h1 : pmfMutualInfo (pXZY'.map (fun t ↦ (t.1, t.2.2))) ≤ R := by
    have hm1 := hmc.mutualInfo_xy_le_xz
    have hm2 :=
      (le_min_iff.1 (pmfMutualInfo_le_min_entropies (pXZY'.map (fun t ↦ (t.1, t.2.1))))).2
    rw [PMF.map_comp] at hm2
    exact (hm1.trans hm2).trans hR
  have h2 : pmfMutualInfo (pXZY'.map (fun t ↦ (t.1, t.2.2))) ≤
      min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY) := by
    have hm := pmfMutualInfo_le_min_entropies (pXZY'.map (fun t ↦ (t.1, t.2.2)))
    rw [PMF.map_comp, PMF.map_comp] at hm
    have hf1 : (Prod.fst ∘ fun t : X × Z' × Y ↦ (t.1, t.2.2)) = Prod.fst := rfl
    have hf2 : (Prod.snd ∘ fun t : X × Z' × Y ↦ (t.1, t.2.2)) = fun t ↦ t.2.2 := rfl
    rw [hf1, hf2, hX, hY] at hm
    exact hm
  exact le_min h1 h2

/-- Monotonicity of $\mathcal{I}_{\mathrm{MEC\text{-}B}}(p_X, p_Y, R)$ in the rate budget $R$. -/
theorem iMECB_mono_rate {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (hne : ∃ (Z : Type (max u v)) (_ : Fintype Z) (pXZY : PMF (X × Z × Y)),
      MECBFeasible pX pY R₁ pXZY) :
    iMECB pX pY R₁ ≤ iMECB pX pY R₂ := by
  refine csSup_le_csSup (iMECB_bddAbove pX pY R₂) ?_ ?_
  · obtain ⟨Z, hfinZ, pXZY, hfeas⟩ := hne
    exact ⟨_, Z, hfinZ, pXZY, hfeas, rfl⟩
  · rintro v ⟨Z, hfinZ, pXZY, ⟨hX, hY, hmc, hR₁⟩, rfl⟩
    exact ⟨Z, hfinZ, pXZY, ⟨hX, hY, hmc, hR₁.trans hR⟩, rfl⟩

/-- Family $M(p_X, p_Y)$ of joint distributions $p_{U,X,Z,Y} = p_U p_X p_{Z|X,U} p_{Y|Z,U}$ with
marginals $p_X$ and $p_Y$ (Definition 1). -/
def IsInM {U X Z Y : Type*}
    (pX : PMF X) (pY : PMF Y) (pUXZY : PMF (U × X × Z × Y)) : Prop :=
  pUXZY.map (fun t ↦ t.2.1) = pX ∧
  pUXZY.map (fun t ↦ t.2.2.2) = pY ∧
  ∃ (pU : PMF U) (pZ_XU : U × X → PMF Z) (pY_ZU : U × Z → PMF Y),
    ∀ u x z y, pUXZY (u, x, z, y) = pU u * pX x * pZ_XU (u, x) z * pY_ZU (u, z) y

/-- Definitional unfolding of `IsInM`. -/
lemma isInM_def {U X Z Y : Type*}
    (pX : PMF X) (pY : PMF Y) (pUXZY : PMF (U × X × Z × Y)) :
    IsInM pX pY pUXZY =
      (pUXZY.map (fun t ↦ t.2.1) = pX ∧
        pUXZY.map (fun t ↦ t.2.2.2) = pY ∧
        ∃ (pU : PMF U) (pZ_XU : U × X → PMF Z) (pY_ZU : U × Z → PMF Y),
          ∀ u x z y, pUXZY (u, x, z, y) = pU u * pX x * pZ_XU (u, x) z * pY_ZU (u, z) y) := rfl

/-- Feasibility predicate for MEC-B-R (Definition 1, Eq. `\eqref{prob:mecb_randomness}`):
$p_{U,X,Z,Y} \in M(p_X, p_Y)$ and $H(Z \mid U) \le R$. -/
def MECBRFeasible {U X Z Y : Type*} [Fintype U] [Fintype Z]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) (pUXZY : PMF (U × X × Z × Y)) : Prop :=
  IsInM pX pY pUXZY ∧
  pmfCondEntropy (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) ≤ R

/-- Definitional unfolding of `MECBRFeasible`. -/
lemma mecbrFeasible_def {U X Z Y : Type*} [Fintype U] [Fintype Z]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) (pUXZY : PMF (U × X × Z × Y)) :
    MECBRFeasible pX pY R pUXZY =
      (IsInM pX pY pUXZY ∧
        pmfCondEntropy (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) ≤ R) := rfl

/-- Minimum entropy coupling objective with rate constraint and shared common randomness
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$ (Definition 1,
Eq. `\eqref{prob:mecb_randomness}`). -/
def iMECBR {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (U : Type (max u v)) (_ : Fintype U)
    (Z : Type (max u v)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
    MECBRFeasible pX pY R pUXZY ∧
    v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}

/-- Definitional unfolding of `iMECBR`. -/
lemma iMECBR_def {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) :
    iMECBR pX pY R =
      sSup {v : ℝ | ∃ (U : Type (max u v)) (_ : Fintype U)
        (Z : Type (max u v)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
        MECBRFeasible pX pY R pUXZY ∧
        v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} := rfl

/-- Family $Q(p_X, p_Y)$ of joint distributions $p_{U,X,Y} = p_U p_X p_{Y|X,U}$ with marginals
$p_X$ and $p_Y$ (Theorem 1). -/
def IsInQ {U X Y : Type*}
    (pX : PMF X) (pY : PMF Y) (pUXY : PMF (U × X × Y)) : Prop :=
  pUXY.map (fun t ↦ t.2.1) = pX ∧
  pUXY.map (fun t ↦ t.2.2) = pY ∧
  ∃ (pU : PMF U) (pY_XU : U × X → PMF Y),
    ∀ u x y, pUXY (u, x, y) = pU u * pX x * pY_XU (u, x) y

/-- Definitional unfolding of `IsInQ`. -/
lemma isInQ_def {U X Y : Type*}
    (pX : PMF X) (pY : PMF Y) (pUXY : PMF (U × X × Y)) :
    IsInQ pX pY pUXY =
      (pUXY.map (fun t ↦ t.2.1) = pX ∧
        pUXY.map (fun t ↦ t.2.2) = pY ∧
        ∃ (pU : PMF U) (pY_XU : U × X → PMF Y),
          ∀ u x y, pUXY (u, x, y) = pU u * pX x * pY_XU (u, x) y) := rfl

/-- Feasibility predicate for the deterministic common-randomness MEC-B-R problem
(Eq. `\eqref{prob:mecb_randomness_deterministic_convert}`): $p_{U,X,Y} \in Q(p_X, p_Y)$,
$H(Y \mid X, U) = 0$, $I(X; U) = 0$, and $H(Y \mid U) \le R$. -/
def MECBRDetFeasible {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) (pUXY : PMF (U × X × Y)) : Prop :=
  IsInQ pX pY pUXY ∧
  pmfCondEntropy (pUXY.map (fun t ↦ (t.2.2, (t.2.1, t.1)))) = 0 ∧
  pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.1))) = 0 ∧
  pmfCondEntropy (pUXY.map (fun t ↦ (t.2.2, t.1))) ≤ R

/-- Definitional unfolding of `MECBRDetFeasible`. -/
lemma mecbrDetFeasible_def {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) (pUXY : PMF (U × X × Y)) :
    MECBRDetFeasible pX pY R pUXY =
      (IsInQ pX pY pUXY ∧
        pmfCondEntropy (pUXY.map (fun t ↦ (t.2.2, (t.2.1, t.1)))) = 0 ∧
        pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.1))) = 0 ∧
        pmfCondEntropy (pUXY.map (fun t ↦ (t.2.2, t.1))) ≤ R) := rfl

/-- Deterministic common-randomness MEC-B-R objective
(RHS of Eq. `\eqref{prob:mecb_randomness_deterministic_convert}`). -/
def iMECBRDet {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (U : Type (max u v)) (_ : Fintype U) (pUXY : PMF (U × X × Y)),
    MECBRDetFeasible pX pY R pUXY ∧
    v = pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2)))}

/-- Definitional unfolding of `iMECBRDet`. -/
lemma iMECBRDet_def {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) :
    iMECBRDet pX pY R =
      sSup {v : ℝ | ∃ (U : Type (max u v)) (_ : Fintype U) (pUXY : PMF (U × X × Y)),
        MECBRDetFeasible pX pY R pUXY ∧
        v = pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2)))} := rfl

/-- Objective set of `iMECBR` is bounded above by `min (H(pX)) (H(pY))`. -/
lemma iMECBR_bddAbove {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) :
    BddAbove {v : ℝ | ∃ (U : Type (max u v)) (_ : Fintype U)
      (Z : Type (max u v)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
      MECBRFeasible pX pY R pUXZY ∧
      v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} := by
  refine ⟨min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY), ?_⟩
  rintro v ⟨U, _, Z, _, pUXZY, ⟨⟨hX, hY, _⟩, _⟩, rfl⟩
  have hm := pmfMutualInfo_le_min_entropies (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))
  rw [PMF.map_comp, PMF.map_comp] at hm
  have hf1 : (Prod.fst ∘ fun t : U × X × Z × Y ↦ (t.2.1, t.2.2.2)) = fun t ↦ t.2.1 := rfl
  have hf2 : (Prod.snd ∘ fun t : U × X × Z × Y ↦ (t.2.1, t.2.2.2)) = fun t ↦ t.2.2.2 := rfl
  rw [hf1, hf2, hX, hY] at hm
  exact hm

/-- Every feasible MEC-B coupling embeds into MEC-B-R using a trivial single-point common
randomness alphabet `ULift Unit`, giving $\mathcal{I}_{\mathrm{MEC\text{-}B}}(p_X, p_Y, R) \le
\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$. -/
theorem iMECB_le_iMECBR {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ)
    (hne : ∃ (Z : Type (max u v)) (_ : Fintype Z) (pXZY : PMF (X × Z × Y)),
      MECBFeasible pX pY R pXZY) :
    iMECB pX pY R ≤ iMECBR pX pY R := by
  classical
  refine csSup_le_csSup (iMECBR_bddAbove pX pY R) ?_ ?_
  · obtain ⟨Z, hfinZ, pXZY, hfeas⟩ := hne
    exact ⟨_, Z, hfinZ, pXZY, hfeas, rfl⟩
  · rintro v ⟨Z, hfinZ, pXZY, ⟨hX, hY, hmc, hR⟩, rfl⟩
    let U₀ := ULift.{max u v} Unit
    have : Unique U₀ := ⟨⟨⟨()⟩⟩, fun ⟨()⟩ ↦ rfl⟩
    let pUXZY : PMF (U₀ × X × Z × Y) :=
      pXZY.map (fun t ↦ (⟨()⟩, t.1, t.2.1, t.2.2))
    have hmap_xzy : ∀ x z y, pUXZY (⟨()⟩, x, z, y) = pXZY (x, z, y) := fun x z y ↦ by
      rw [PMF.map_apply, tsum_eq_single (x, z, y)]
      · simp
      · rintro ⟨a, b, c⟩ hne'
        have hnot : ¬(a = x ∧ b = z ∧ c = y) := fun h ↦ hne' (by ext <;> simp [h])
        simp only [Prod.mk.injEq, true_and, ite_eq_right_iff]
        exact fun h ↦ (hnot ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩).elim
    have hX' : pUXZY.map (fun t ↦ t.2.1) = pX := by
      rw [PMF.map_comp]; exact hX
    have hY' : pUXZY.map (fun t ↦ t.2.2.2) = pY := by
      rw [PMF.map_comp]; exact hY
    have hCondZ : pmfCondEntropy (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) ≤ R := by
      have heq : pmfCondEntropy (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) =
          pmfShannonEntropyReal (pXZY.map (fun t ↦ t.2.1)) := by
        rw [pmfCondEntropy_def, Fintype.sum_unique, pmfShannonEntropyReal_def]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hsing : (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) (z, (default : U₀)) =
            pXZY.map (fun t ↦ t.2.1) z := by
          simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
          rw [Fintype.sum_unique]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z' _ ↦
            Finset.sum_congr rfl fun y _ ↦ ?_
          have hd : (default : U₀) = ⟨()⟩ := rfl
          rw [hd, hmap_xzy]
          by_cases hbz : z' = z
          · simp [hbz]
          · have hne1 : (z, (⟨()⟩ : U₀)) ≠ (z', ⟨()⟩) := fun h ↦ hbz (Prod.mk.inj h).1.symm
            have hne2 : z ≠ z' := Ne.symm hbz
            simp [hne1, hne2]
        have hsnd : ((pUXZY.map (fun t ↦ (t.2.2.1, t.1))).map Prod.snd) (default : U₀) = 1 := by
          rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
          refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
            ((tsum_fintype _).symm.trans pUXZY.tsum_coe)
          simp [Unique.eq_default t.1]
        rw [hsing, hsnd, ENNReal.toReal_one, one_div, Real.log_inv, Real.negMulLog]
        ring
      linarith
    obtain ⟨z₀, _⟩ := (pXZY.map (fun t ↦ t.2.1)).support_nonempty
    obtain ⟨y₀, _⟩ := pY.support_nonempty
    have : Nonempty Z := ⟨z₀⟩
    have : Nonempty Y := ⟨y₀⟩
    let pZ_XU : U₀ × X → PMF Z := fun ⟨_, x⟩ ↦
      if hx : pX x ≠ 0 then
        PMF.ofFintype (fun z ↦ pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) * (pX x)⁻¹) (by
          rw [← Finset.sum_mul]
          have hsum : ∑ z : Z, pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) = pX x := by
            rw [← hX]
            simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            by_cases hax : x' = x
            · subst hax
              rw [Finset.sum_comm]
              simp
            · have hne : x ≠ x' := Ne.symm hax
              simp [hne]
          rw [hsum, ENNReal.mul_inv_cancel hx (pX.apply_ne_top x)])
      else PMF.uniformFintype Z
    let pY_ZU : U₀ × Z → PMF Y := fun ⟨_, z⟩ ↦
      if hz : pXZY.map (fun t ↦ t.2.1) z ≠ 0 then
        PMF.ofFintype (fun y ↦ pXZY.map (fun t ↦ (t.2.1, t.2.2)) (z, y) *
            (pXZY.map (fun t ↦ t.2.1) z)⁻¹) (by
          rw [← Finset.sum_mul]
          have hsum : ∑ y : Y, pXZY.map (fun t ↦ (t.2.1, t.2.2)) (z, y) =
              pXZY.map (fun t ↦ t.2.1) z := by
            simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z' _ ↦ ?_
            by_cases hbz : z' = z
            · subst hbz
              simp
            · have hne : z ≠ z' := Ne.symm hbz
              simp [hne]
          rw [hsum, ENNReal.mul_inv_cancel hz ((pXZY.map _).apply_ne_top z)])
      else PMF.uniformFintype Y
    have hfac : ∀ u x z y, pUXZY (u, x, z, y) =
        (PMF.pure (⟨()⟩ : U₀)) u * pX x * pZ_XU (u, x) z * pY_ZU (u, z) y := by
      intro ⟨()⟩ x z y
      rw [hmap_xzy, PMF.pure_apply_self, one_mul]
      by_cases hx : pX x = 0
      · have h0 : pXZY (x, z, y) = 0 := by
          have hle : pXZY (x, z, y) ≤ pX x := by
            rw [← hX, PMF.map_apply, tsum_fintype]
            have h1 : pXZY (x, z, y) = if x = (x, z, y).1 then pXZY (x, z, y) else 0 := by simp
            rw [h1]
            exact Finset.single_le_sum (f := fun t : X × Z × Y ↦ if x = t.1 then pXZY t else 0)
              (fun _ _ ↦ zero_le) (Finset.mem_univ (x, z, y))
          exact le_antisymm (hle.trans_eq hx) zero_le
        simp [hx, h0]
      · by_cases hz : pXZY.map (fun t ↦ t.2.1) z = 0
        · have h0 : pXZY (x, z, y) = 0 := by
            have hle : pXZY (x, z, y) ≤ pXZY.map (fun t ↦ t.2.1) z := by
              rw [PMF.map_apply, tsum_fintype]
              have h1 : pXZY (x, z, y) =
                  if z = (x, z, y).2.1 then pXZY (x, z, y) else 0 := by simp
              rw [h1]
              exact Finset.single_le_sum (f := fun t : X × Z × Y ↦ if z = t.2.1 then pXZY t else 0)
                (fun _ _ ↦ zero_le) (Finset.mem_univ (x, z, y))
            exact le_antisymm (hle.trans_eq hz) zero_le
          have hxz0 : pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) = 0 := by
            have hle : pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) ≤ pXZY.map (fun t ↦ t.2.1) z := by
              simp only [PMF.map_apply, tsum_fintype]
              refine Finset.sum_le_sum fun t _ ↦ ?_
              by_cases ht2 : z = t.2.1
              · by_cases ht1 : x = t.1 <;> simp [ht1, ht2]
              · simp [ht2]
            exact le_antisymm (hle.trans_eq hz) zero_le
          have hpZ0 : pZ_XU (⟨()⟩, x) z = 0 := by
            dsimp only [pZ_XU]
            rw [dite_eq_left hx, PMF.ofFintype_apply, hxz0, zero_mul]
          rw [h0, hpZ0, mul_zero, zero_mul]
        · dsimp only [pZ_XU, pY_ZU]
          rw [dite_eq_left hx, dite_eq_left hz, PMF.ofFintype_apply, PMF.ofFintype_apply]
          have hcancel1 : pX x * (pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) * (pX x)⁻¹) =
              pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z) := by
            rw [mul_comm (pX x), mul_assoc, ENNReal.inv_mul_cancel hx (pX.apply_ne_top x), mul_one]
          rw [hcancel1, ← mul_assoc (pXZY.map (fun t ↦ (t.1, t.2.1)) (x, z))
              (pXZY.map (fun t ↦ (t.2.1, t.2.2)) (z, y)) ((pXZY.map (fun t ↦ t.2.1) z)⁻¹),
            ← hmc x z y, mul_assoc, ENNReal.mul_inv_cancel hz ((pXZY.map _).apply_ne_top z),
            mul_one]
    have hxy_eq : pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)) = pXZY.map (fun t ↦ (t.1, t.2.2)) := by
      rw [PMF.map_comp]; rfl
    exact ⟨U₀, inferInstance, Z, hfinZ, pUXZY,
      ⟨⟨hX', hY', PMF.pure ⟨()⟩, pZ_XU, pY_ZU, hfac⟩, hCondZ⟩, by rw [hxy_eq]⟩

end ProblemFormulations

section BernoulliCarrier

/-- Bernoulli probability mass function on `Bool` assigning probability `q : unitInterval` to
`true` (`1`) and `1 - q` to `false` (`0`). -/
def bernPMF (q : unitInterval) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ)))
    (by
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_add q.2.1 (sub_nonneg.2 q.2.2), add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `bernPMF`. -/
lemma bernPMF_def (q : unitInterval) :
    bernPMF q =
      PMF.ofFintype
        (fun b : Bool ↦
          if b then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ)))
        (by
          rw [Fintype.sum_bool]
          simp only [ite_true, Bool.false_eq_true, ite_false]
          rw [← ENNReal.ofReal_add q.2.1 (sub_nonneg.2 q.2.2), add_sub_cancel,
            ENNReal.ofReal_one]) :=
  rfl

/-- Evaluation of `bernPMF q` at `true`. -/
@[simp, grind =] lemma bernPMF_true (q : unitInterval) :
    bernPMF q true = ENNReal.ofReal (q : ℝ) := rfl

/-- Evaluation of `bernPMF q` at `false`. -/
@[simp, grind =] lemma bernPMF_false (q : unitInterval) :
    bernPMF q false = ENNReal.ofReal (1 - (q : ℝ)) := rfl

/-- Real mass of `bernPMF q` at `true`. -/
lemma toReal_bernPMF_true (q : unitInterval) :
    (bernPMF q true).toReal = (q : ℝ) :=
  ENNReal.toReal_ofReal q.2.1

/-- Real mass of `bernPMF q` at `false`. -/
lemma toReal_bernPMF_false (q : unitInterval) :
    (bernPMF q false).toReal = 1 - (q : ℝ) :=
  ENNReal.toReal_ofReal (sub_nonneg.2 q.2.2)

/-- Bridge between `bernPMF q` and Mathlib's `ProbabilityTheory.bernoulliMeasure true false q`. -/
theorem toMeasure_bernPMF (q : unitInterval) :
    (bernPMF q).toMeasure = ProbabilityTheory.bernoulliMeasure true false q := by
  classical
  refine Measure.ext fun s _ ↦ ?_
  rw [(bernPMF q).toMeasure_apply (MeasurableSet.of_discrete),
    ProbabilityTheory.bernoulliMeasure_apply q (MeasurableSet.of_discrete),
    tsum_fintype, Fintype.sum_bool]
  have h1 : ENNReal.ofReal (q : ℝ) = (unitInterval.toNNReal q : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal q.2.1
  have h2 : ENNReal.ofReal (1 - (q : ℝ)) =
      (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 q.2.2)]
    exact ENNReal.coe_inj.2 (NNReal.coe_inj.1 (by simp))
  have h12 : (unitInterval.toNNReal q : ℝ≥0∞) +
      (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
    exact NNReal.coe_inj.1 (by simp)
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, h1, h2, add_comm, h12]

/-- Shannon entropy of `bernPMF q` equals `Real.binEntropy q`. -/
@[simp, grind =] theorem pmfShannonEntropyReal_bernPMF (q : unitInterval) :
    pmfShannonEntropyReal (bernPMF q) = Real.binEntropy (q : ℝ) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, toReal_bernPMF_true, toReal_bernPMF_false,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Intended-domain non-vacuity check: for `qX = 1/5`, `qY = 3/10`, and `R = 1`, the independent
coupling `pX.prod pY` is feasible for `MECBFeasible` (with `Z = Unit`), so `0 ≤ iMECB`. -/
theorem exists_mecbFeasible_bernoulli_witness :
    let qX : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    ∃ (Z : Type) (_ : Fintype Z) (pXZY : PMF (Bool × Z × Bool)),
      MECBFeasible (bernPMF qX) (bernPMF qY) 1 pXZY := by
  intro qX qY
  have hsumX : ∑ x : Bool, bernPMF qX x = 1 := (tsum_fintype _).symm.trans (bernPMF qX).tsum_coe
  have hsumY : ∑ y : Bool, bernPMF qY y = 1 := (tsum_fintype _).symm.trans (bernPMF qY).tsum_coe
  let pXZY : PMF (Bool × Unit × Bool) :=
    PMF.ofFintype (fun t : Bool × Unit × Bool ↦ bernPMF qX t.1 * bernPMF qY t.2.2) (by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fintype.sum_unique]
      simp_rw [← Finset.mul_sum, hsumY, mul_one, hsumX])
  have hp : ∀ x y, pXZY (x, (), y) = bernPMF qX x * bernPMF qY y := fun _ _ ↦ rfl
  have hX : pXZY.map Prod.fst = bernPMF qX := by
    ext x
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x (fun a _ hax ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [Ne.symm hax]) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, ↓reduceIte, hp]
    rw [← Finset.mul_sum, hsumY, mul_one]
  have hY : pXZY.map (fun t ↦ t.2.2) = bernPMF qY := by
    ext y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_single y (fun b _ hby ↦ Finset.sum_eq_zero fun a _ ↦ by
      simp [Ne.symm hby]) (fun h ↦ (h (Finset.mem_univ y)).elim)).trans ?_
    simp only [↓reduceIte, hp]
    rw [← Finset.sum_mul, hsumX, one_mul]
  have hZ : pXZY.map (fun t ↦ t.2.1) = PMF.pure () := by
    ext ⟨⟩
    rw [PMF.map_apply, PMF.pure_apply_self, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, ↓reduceIte, hp, ← Finset.mul_sum,
      hsumY, mul_one, hsumX]
  refine ⟨Unit, inferInstance, pXZY, hX, hY, ?_, ?_⟩
  · intro x ⟨⟩ y
    rw [hZ, PMF.pure_apply_self, mul_one]
    have h1 : pXZY.map (fun t ↦ (t.1, t.2.1)) (x, ()) = bernPMF qX x := by
      rw [← hX, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, Prod.mk.injEq, and_true]
      by_cases hxa : x = a <;> simp [hxa]
    have h2 : pXZY.map (fun t ↦ (t.2.1, t.2.2)) ((), y) = bernPMF qY y := by
      rw [← hY, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, Prod.mk.injEq, true_and]
      by_cases hyb : y = true <;> cases y <;> simp at hyb ⊢
    rw [hp, h1, h2]
  · rw [hZ, pmfShannonEntropyReal_pure]
    norm_num

end BernoulliCarrier

end Papers.arxiv_2605_09833
