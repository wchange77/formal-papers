module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Guyard, Cédric Herzet, Clément Elvira,
   Ayşe-Nur Arslan, "A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
   Problems", arXiv:2406.03504 (v1), https://arxiv.org/abs/2406.03504v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03504.Conjugate

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Tightness of Biconjugate Relaxations and Depth-$L$ Pruning

Analysis of the biconjugate relaxation gap at branch-and-bound leaf nodes and along descending
paths of direct successors from Theo Guyard, Cédric Herzet, Clément Elvira, and Ayşe-Nur Arslan,
*"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems"*
(`arXiv:2406.03504v1`, Section 2.3 and Appendix A.1).

## Main declarations

* `Papers.arxiv_2406_03504.nodeBiconjRegFunc_ne_nodeRegFunc_of_sOne_nonempty`,
  `Papers.arxiv_2406_03504.unrepaired_lemma1_item2_counterexample`:
  refutation of $(g^\nu)^{\star\star} = g^\nu$ when $\mathcal{S}_1 \ne \emptyset$, and a
  counterexample showing $r^\nu = 1 < \top = p^\nu$ under `(H₁)`–`(H₄)` and
  $\mathcal{S}_\bullet = \emptyset$ when $f$ is not full-domain / continuous.
* `Papers.arxiv_2406_03504.nodeBiconjRegFunc_eq_nodeRegFunc_of_sOne_empty`,
  `Papers.arxiv_2406_03504.nodeRelaxVal_eq_nodeOptimalVal_of_sOne_empty`:
  unconditional exactness $(g^\nu)^{\star\star} = g^\nu$ and $r^\nu = p^\nu$ at the all-zero leaf
  $\mathcal{S}_1 = \emptyset$, $\mathcal{S}_\bullet = \emptyset$.
* `Papers.arxiv_2406_03504.continuous_of_inGamma0_of_ne_top`,
  `Papers.arxiv_2406_03504.nodeRelaxVal_eq_nodeOptimalVal_of_continuous`,
  `Papers.arxiv_2406_03504.nodeRelaxVal_eq_nodeOptimalVal_of_sFree_eq_empty`:
  finite-dimensional continuity of full-domain $\Gamma_0$ functionals and the repaired Lemma 1,
  Item 2 ($r^\nu = p^\nu$ when $\mathcal{S}_\bullet = \emptyset$).
* `Papers.arxiv_2406_03504.card_sFree_seq`, `Papers.arxiv_2406_03504.monotone_nodeRelaxVal_seq`,
  `Papers.arxiv_2406_03504.monotone_relaxGap_seq`,
  `Papers.arxiv_2406_03504.ssubset_region_seq_last`,
  `Papers.arxiv_2406_03504.lt_nodeRelaxVal_seq_last`,
  `Papers.arxiv_2406_03504.exists_critical_depth_pruning`,
  `Papers.arxiv_2406_03504.unrepaired_critical_depth_pruning_counterexample`:
  free-set cardinality drop along direct-successor chains, monotonicity of $r^{\nu_\ell}$ and
  $\delta_\ell = r^{\nu_\ell} - \bar{p}$, strict region inclusion
  $\mathcal{X}^{\nu_L} \subsetneq \mathcal{X}^{\nu_0}$, terminal strict positivity
  $\delta_L > 0$, existence of a first critical pruning depth $\ell_c \in \llbracket 1, L
  \rrbracket$ under full-domain continuity of $f$, and a counterexample on $m = n = 2$ showing why
  `(hdom : ∀ y, f y ≠ ⊤)` cannot be omitted.

## Source correspondence

Read against `sections/proofs.tex` (`arXiv:2406.03504v1`):

* `\label{lemma appendix discussion}` Item 2 (`proofs.tex:26, 53`):
  `nodeBiconjRegFunc_ne_nodeRegFunc_of_sOne_nonempty`, `unrepaired_lemma1_item2_counterexample`,
  `nodeRelaxVal_eq_nodeOptimalVal_of_sOne_empty`, `nodeRelaxVal_eq_nodeOptimalVal_of_continuous`,
  `nodeRelaxVal_eq_nodeOptimalVal_of_sFree_eq_empty`.
* `\label{eq:appendix discussion:node passes ideal test}`, `\label{eq:cond-node-sequence}`
  (`proofs.tex:58–88`): `card_sFree_seq`, `monotone_nodeRelaxVal_seq`, `monotone_relaxGap_seq`,
  `ssubset_region_seq_last`, `lt_nodeRelaxVal_seq_last`, `exists_critical_depth_pruning`,
  `unrepaired_critical_depth_pruning_counterexample`.

## Formalization Notes

Discrepancies in `\label{lemma appendix discussion}` Item 2 and the ensuing depth-$L$ pruning
argument (`proofs.tex:26, 53, 58–88`) when $f$ is not full-domain / continuous are documented in
`README.md#formalization-notes` and formalized by
`nodeBiconjRegFunc_ne_nodeRegFunc_of_sOne_nonempty`, `unrepaired_lemma1_item2_counterexample`, and
`unrepaired_critical_depth_pruning_counterexample`.
-/

public section

noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### Private `EReal`, convexity, and operator helpers -/

section PrivateHelpers

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  simp [EReal.add_eq_bot_iff, ha, hb]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {φ : ι → EReal}
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) : (∑ i ∈ s, φ i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EReal.zero_ne_bot
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    exact ereal_add_ne_bot (hφ j (Finset.mem_insert_self j t))
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∑ i ∈ s, (r i : EReal)) = ((∑ i ∈ s, r i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih => rw [Finset.sum_insert hjt, Finset.sum_insert hjt, ih, EReal.coe_add]

private lemma ereal_sub_nonpos_of_le {a b : EReal} (hab : a ≤ b) : a - b ≤ 0 := by
  induction a <;> induction b <;> simp_all [← EReal.coe_sub]

private lemma ereal_sub_pos_of_lt {a b : EReal} (hab : a < b) : 0 < b - a := by
  induction a <;> induction b <;> simp_all [← EReal.coe_sub]

private lemma exists_ne_zero_ne_top_of_accPt {h : ℝ → EReal}
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) : ∃ t₁ : ℝ, t₁ ≠ 0 ∧ h t₁ ≠ ⊤ := by
  obtain ⟨t₁, ⟨-, ht₁_dom⟩, ht₁_ne⟩ := (accPt_iff_nhds.mp hacc) Set.univ Filter.univ_mem
  exact ⟨t₁, ht₁_ne, ht₁_dom⟩

private lemma inGamma0_erealIndicator {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {s : Set E} (hne : s.Nonempty) (hcl : IsClosed s) (hconv : Convex ℝ s) :
    InGamma0 (TauCeti.erealIndicator s) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [inGamma0_iff, isProperPotential_iff]
  exact ⟨⟨TauCeti.erealIndicator_ne_bot s, x₀, by simp [hx₀]⟩,
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hcl,
    TauCeti.convex_epigraph_erealIndicator_iff.2 hconv⟩

private lemma toEuclideanLin_one (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by ext j; simp

private lemma l0RegFunc_ne_bot {n : ℕ} (lam : ℝ) {h : ℝ → EReal} (hbot : ∀ t, h t ≠ ⊥)
    (x : EuclideanSpace ℝ (Fin n)) : l0RegFunc lam h x ≠ ⊥ := by
  rw [l0RegFunc_def]
  exact ereal_add_ne_bot (EReal.coe_ne_bot _) (ereal_sum_ne_bot Finset.univ fun _ _ ↦ hbot _)

private lemma nodeRegFunc_ne_bot {n : ℕ} (lam : ℝ) {h : ℝ → EReal} (hbot : ∀ t, h t ≠ ⊥)
    (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) : nodeRegFunc lam h ν x ≠ ⊥ := by
  rw [nodeRegFunc_def]
  exact ereal_add_ne_bot (l0RegFunc_ne_bot lam hbot x) (TauCeti.erealIndicator_ne_bot _ _)

private lemma nodeScalarBiconjReg_ne_bot {n : ℕ} (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (ν : BnBNode n) (i : Fin n) (t : ℝ) : nodeScalarBiconjReg lam h ν i t ≠ ⊥ := by
  rw [← fenchelConjugate_nodeScalarDualReg lam hh ν i t]
  exact (isProper_nodeScalarDualReg lam hh ν i).fenchelConjugate_ne_bot (innerₗ ℝ) t

private lemma unitBoxIndicator_props :
    InGamma0 (TauCeti.erealIndicator {t : ℝ | |t| ≤ 1}) ∧
      AccPt (0 : ℝ) (𝓟 {t : ℝ | TauCeti.erealIndicator {s : ℝ | |s| ≤ 1} t ≠ ⊤}) ∧
      TauCeti.erealIndicator {t : ℝ | |t| ≤ 1} 0 = 0 := by
  have hset : {t : ℝ | |t| ≤ 1} = Set.Icc (-1 : ℝ) 1 := Set.ext fun t ↦ abs_le (a := t) (b := 1)
  refine ⟨hset.symm ▸ inGamma0_erealIndicator ⟨0, by simp⟩ isClosed_Icc (convex_Icc (-1) 1),
    accPt_iff_nhds.mpr fun U hU ↦ ?_, by simp⟩
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hm_pos : 0 < min (r / 2) 1 := lt_min (half_pos hr_pos) zero_lt_one
  have hm_mem : min (r / 2) 1 ∈ U := hrU <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hm_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hm_abs : |min (r / 2) 1| ≤ 1 := (abs_of_pos hm_pos).trans_le (min_le_right _ _)
  exact ⟨min (r / 2) 1, ⟨hm_mem, by simp [hm_abs]⟩, hm_pos.ne'⟩

private lemma iInf_indicator_zero_add {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : ∀ x, φ x ≠ ⊥) :
    (⨅ x, TauCeti.erealIndicator ({0} : Set (EuclideanSpace ℝ (Fin n)))
      (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x) + φ x) = φ 0 := by
  refine le_antisymm ((iInf_le _ 0).trans_eq (by simp)) (le_iInf fun x ↦ ?_)
  by_cases hx : x = 0
  · subst hx; simp
  · rw [toEuclideanLin_one, TauCeti.erealIndicator_of_notMem hx, EReal.top_add_of_ne_bot (hφ x)]
    exact le_top

end PrivateHelpers

/-! ### 1. Counterexamples to unrepaired Lemma 1, Item 2 and all-zero leaf exactness -/

section CounterexamplesAndAllZeroLeaf

variable {m n : ℕ}

/-- At $\mathbf{x} = \mathbf{0}$, if $\mathcal{S}_1 \neq \emptyset$ and $h$ never takes $\bot$,
then $g^\nu(\mathbf{0}) = +\infty$ because $\mathbf{0} \notin \mathcal{X}^\nu$. -/
theorem nodeRegFunc_zero_eq_top_of_sOne_nonempty (lam : ℝ) {h : ℝ → EReal}
    (hbot : ∀ t, h t ≠ ⊥) {ν : BnBNode n} (hsOne : ν.sOne.Nonempty) :
    nodeRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) = ⊤ := by
  obtain ⟨i, hi⟩ := hsOne
  have hnotmem : (0 : EuclideanSpace ℝ (Fin n)) ∉ ν.region := fun hmem ↦
    (BnBNode.mem_region_iff.mp hmem).2 i hi (by simp)
  rw [nodeRegFunc_def, TauCeti.erealIndicator_of_notMem hnotmem,
    EReal.add_top_of_ne_bot (l0RegFunc_ne_bot lam hbot 0)]

/-- At a leaf $\nu$ with $\mathcal{S}_\bullet = \emptyset$, $(g^\nu)^{\star\star}(\mathbf{0}) =
|\mathcal{S}_1| \lambda$ when $h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point of
$\mathrm{dom}(h)$, and $h(0) = 0$. -/
theorem nodeBiconjRegFunc_zero_of_sFree_eq_empty (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0) {ν : BnBNode n}
    (hleaf : ν.sFree = ∅) :
    nodeBiconjRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) =
      ((ν.sOne.card : ℝ) * lam : EReal) := by
  rw [nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg lam hh hacc hh0 ν]
  simp only [PiLp.zero_apply]
  have hsum : (∑ i : Fin n, nodeScalarBiconjReg lam h ν i 0) =
      ∑ i : Fin n, ((if i ∈ ν.sOne then lam else 0 : ℝ) : EReal) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
    · simp [hi, ν.notMem_sOne_of_mem_sZero hi]
    · simp [hi, hh0]
    · simp [hleaf] at hi
  rw [hsum, ereal_coe_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    EReal.coe_mul]

/-- At the singleton nonzero-branch leaf $\nu = (\llbracket 1, n \rrbracket \setminus \{i\}, \{i\},
\emptyset)$, $(g^\nu)^{\star\star}(\mathbf{0}) = \lambda \ne +\infty$ while
$g^\nu(\mathbf{0}) = +\infty$ when $h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point of
$\mathrm{dom}(h)$, and $h(0) = 0$. -/
theorem nodeBiconjRegFunc_singleton_sOne_zero (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0) (i : Fin n) {ν : BnBNode n}
    (hsOne : ν.sOne = {i}) (hsFree : ν.sFree = ∅) :
    nodeBiconjRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) = (lam : EReal) ∧
      (lam : EReal) ≠ ⊤ ∧
      nodeRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) = ⊤ ∧
      nodeBiconjRegFunc lam h ν ≠ nodeRegFunc lam h ν := by
  have hbiconj : nodeBiconjRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) = (lam : EReal) := by
    rw [nodeBiconjRegFunc_zero_of_sFree_eq_empty lam hh hacc hh0 hsFree, hsOne]; simp
  have hreg : nodeRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) = ⊤ :=
    nodeRegFunc_zero_eq_top_of_sOne_nonempty lam hh.ne_bot (hsOne ▸ Finset.singleton_nonempty i)
  refine ⟨hbiconj, EReal.coe_ne_top lam, hreg, fun heq ↦ ?_⟩
  have h0 := congrFun heq (0 : EuclideanSpace ℝ (Fin n))
  rw [hbiconj, hreg] at h0
  exact EReal.coe_ne_top lam h0

/-- Whenever $\mathcal{S}_1 \ne \emptyset$, $h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation
point of $\mathrm{dom}(h)$, and $h(0) = 0$, we have $(g^\nu)^{\star\star}(\mathbf{0}) \ne +\infty$
while $g^\nu(\mathbf{0}) = +\infty$, so $(g^\nu)^{\star\star} \ne g^\nu$. -/
theorem nodeBiconjRegFunc_ne_nodeRegFunc_of_sOne_nonempty (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {ν : BnBNode n} (hsOne : ν.sOne.Nonempty) :
    nodeBiconjRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) ≠ ⊤ ∧
      nodeRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) = ⊤ ∧
      nodeBiconjRegFunc lam h ν ≠ nodeRegFunc lam h ν := by
  have hterm : ∀ i : Fin n, nodeScalarBiconjReg lam h ν i 0 ≠ ⊤ := fun i ↦ by
    rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
    · simp [hi]
    · simp [hi, hh0]
    · have hle : nodeScalarBiconjReg lam h ν i 0 ≤ nodeScalarReg lam h ν i 0 := by
        rw [← fenchelConjugate_nodeScalarDualReg lam hh ν i 0,
          show nodeScalarDualReg lam h ν i =
              TauCeti.fenchelConjugate (innerₗ ℝ) (nodeScalarReg lam h ν i) from
            funext fun v ↦ (fenchelConjugate_nodeScalarReg lam hh hacc hh0 ν i v).symm]
        simpa only [flip_innerₗ] using
          TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ ℝ) (nodeScalarReg lam h ν i) 0
      exact ne_top_of_le_ne_top EReal.zero_ne_top (hle.trans_eq (by simp [hi, hh0]))
  have hbiconj : nodeBiconjRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) ≠ ⊤ := by
    rw [nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg lam hh hacc hh0 ν]
    exact Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ha hb ↦ EReal.add_ne_top ha hb)
      EReal.zero_ne_top fun i _ ↦ by simpa using hterm i
  have hreg : nodeRegFunc lam h ν (0 : EuclideanSpace ℝ (Fin n)) = ⊤ :=
    nodeRegFunc_zero_eq_top_of_sOne_nonempty lam hh.ne_bot hsOne
  exact ⟨hbiconj, hreg, fun heq ↦ hbiconj (by simpa [heq] using hreg)⟩

/-- Counterexample showing that $r^\nu = p^\nu$ can fail at a leaf $\mathcal{S}_\bullet = \emptyset$
without full-domain continuity of $f$: for $m = n = 1$, $f = \iota_{\{0\}}$,
$h = \iota_{[-1, 1]}$, $\lambda = 1 > 0$, $\mathbf{A} = \mathbf{I}_1$, and
$\nu = (\emptyset, \{0\}, \emptyset)$, we have $f \in \Gamma_0(\mathbb{R}^1)$,
$h \in \Gamma_0(\mathbb{R})$, $0 \in \mathrm{acc}(\mathrm{dom}(h))$, and $h(0) = 0$, yet
$r^\nu = 1 < +\infty = p^\nu$. -/
theorem unrepaired_lemma1_item2_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal) (A : Matrix (Fin 1) (Fin 1) ℝ) (lam : ℝ)
      (h : ℝ → EReal) (ν : BnBNode 1),
      f = TauCeti.erealIndicator ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      A = 1 ∧ lam = 1 ∧ h = TauCeti.erealIndicator {t : ℝ | |t| ≤ 1} ∧
      ν.sZero = ∅ ∧ ν.sOne = {0} ∧ ν.sFree = ∅ ∧
      InGamma0 f ∧ InGamma0 h ∧ AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}) ∧ h 0 = 0 ∧
      0 < lam ∧ nodeRelaxVal f A lam h ν = (1 : EReal) ∧ nodeOptimalVal f A lam h ν = ⊤ ∧
      nodeRelaxVal f A lam h ν < nodeOptimalVal f A lam h ν := by
  let f : EuclideanSpace ℝ (Fin 1) → EReal := TauCeti.erealIndicator {0}
  let h : ℝ → EReal := TauCeti.erealIndicator {t : ℝ | |t| ≤ 1}
  let ν : BnBNode 1 := ⟨∅, {0}, ∅, by decide, by decide, by decide, by decide⟩
  have hf : InGamma0 f :=
    inGamma0_erealIndicator (Set.singleton_nonempty 0) isClosed_singleton (convex_singleton 0)
  obtain ⟨hh, hacc, hh0⟩ := unitBoxIndicator_props
  have hrelax : nodeRelaxVal f (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 h ν = (1 : EReal) := by
    simp only [nodeRelaxVal_def, nodeRelaxObj_def]
    rw [iInf_indicator_zero_add (nodeBiconjRegFunc_ne_bot 1 hh ν),
      nodeBiconjRegFunc_zero_of_sFree_eq_empty 1 hh hacc hh0 rfl]; simp [ν]
  have hopt : nodeOptimalVal f (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 h ν = ⊤ := by
    simp only [nodeOptimalVal_def, nodePrimalObj_def]
    rw [iInf_indicator_zero_add (nodeRegFunc_ne_bot 1 hh.ne_bot ν),
      nodeRegFunc_zero_eq_top_of_sOne_nonempty 1 hh.ne_bot ⟨0, by simp [ν]⟩]
  refine ⟨f, 1, 1, h, ν, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf, hh, hacc, hh0, zero_lt_one,
    hrelax, hopt, ?_⟩
  rw [hrelax, hopt]; exact EReal.coe_lt_top 1

/-- At the all-zero leaf ($\mathcal{S}_1 = \emptyset$ and $\mathcal{S}_\bullet = \emptyset$),
$g^\nu = \iota_{\{\mathbf{0}\}}$ and $(g^\nu)^{\star\star} = g^\nu$ unconditionally whenever $h$
never takes $\bot$ and $h(0) = 0$. -/
theorem nodeBiconjRegFunc_eq_nodeRegFunc_of_sOne_empty (lam : ℝ) {h : ℝ → EReal}
    (hbot : ∀ t, h t ≠ ⊥) (hh0 : h 0 = 0) {ν : BnBNode n}
    (hsOne : ν.sOne = ∅) (hsFree : ν.sFree = ∅) :
    nodeBiconjRegFunc lam h ν = nodeRegFunc lam h ν := by
  have hall : ∀ i : Fin n, i ∈ ν.sZero := fun i ↦ by
    rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
    · exact hi
    · simp [hsOne] at hi
    · simp [hsFree] at hi
  have hregion : ν.region = {(0 : EuclideanSpace ℝ (Fin n))} := by
    ext x; rw [BnBNode.mem_region_iff, Set.mem_singleton_iff, PiLp.ext_iff]
    exact ⟨fun ⟨hx0, _⟩ i ↦ hx0 i (hall i),
      fun hx ↦ ⟨fun i _ ↦ hx i, fun i hi ↦ by simp [hsOne] at hi⟩⟩
  have hreg : nodeRegFunc lam h ν = TauCeti.erealIndicator {(0 : EuclideanSpace ℝ (Fin n))} := by
    ext x; by_cases hx : x = 0
    · subst hx
      rw [nodeRegFunc_def, l0RegFunc_zero_of_eq_zero lam hh0, hregion,
        TauCeti.erealIndicator_of_mem (Set.mem_singleton _), add_zero]
    · have hnot : x ∉ ν.region := by simpa [hregion] using hx
      rw [nodeRegFunc_def, TauCeti.erealIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (l0RegFunc_ne_bot lam hbot x), TauCeti.erealIndicator_of_notMem hx]
  rw [nodeBiconjRegFunc_def, hreg]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0))
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton)
    (TauCeti.erealIndicator_ne_bot {0})

/-- At the all-zero leaf ($\mathcal{S}_1 = \emptyset$ and $\mathcal{S}_\bullet = \emptyset$),
$r^\nu = p^\nu$ holds unconditionally for every $f$ whenever $h$ never takes $\bot$ and
$h(0) = 0$. -/
theorem nodeRelaxVal_eq_nodeOptimalVal_of_sOne_empty (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hbot : ∀ t, h t ≠ ⊥) (hh0 : h 0 = 0) {ν : BnBNode n}
    (hsOne : ν.sOne = ∅) (hsFree : ν.sFree = ∅) :
    nodeRelaxVal f A lam h ν = nodeOptimalVal f A lam h ν := by
  rw [nodeRelaxVal_def, nodeOptimalVal_def]; congr 1; ext x
  rw [nodeRelaxObj_def, nodePrimalObj_def,
    nodeBiconjRegFunc_eq_nodeRegFunc_of_sOne_empty lam hbot hh0 hsOne hsFree]

end CounterexamplesAndAllZeroLeaf

/-! ### 2. Finite-dimensional continuity and repaired Lemma 1, Item 2 -/

section RepairedLemma1Item2

/-- On a finite-dimensional real normed space, the real representative of a full-domain functional
in $\Gamma_0(E)$ is continuous. -/
theorem continuous_toReal_of_inGamma0_of_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : InGamma0 f) (hdom : ∀ y, f y ≠ ⊤) :
    Continuous (fun y ↦ (f y).toReal) := by
  have hconv : ConvexOn ℝ Set.univ (fun y ↦ (f y).toReal) := by
    have hset : {y : E | f y ≠ ⊤} = Set.univ := by ext y; simp [hdom y]
    simpa only [hset] using TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot
  exact continuousOn_univ.mp (hconv.continuousOn isOpen_univ)

/-- On a finite-dimensional real normed space, any full-domain functional in $\Gamma_0(E)$ is
continuous as a map $E \to \overline{\mathbb{R}}$. -/
theorem continuous_of_inGamma0_of_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : InGamma0 f) (hdom : ∀ y, f y ≠ ⊤) :
    Continuous f := by
  rw [show f = fun y ↦ ((f y).toReal : EReal) from
    funext fun y ↦ (EReal.coe_toReal (hdom y) (hf.ne_bot y)).symm]
  exact continuous_coe_real_ereal.comp (continuous_toReal_of_inGamma0_of_ne_top hf hdom)

/-- Leaf relaxation exactness under composite continuity: if $\mathbf{x} \mapsto
f(\mathbf{A}\mathbf{x})$ is continuous, $h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point
of $\mathrm{dom}(h)$, $h(0) = 0$, and $\mathcal{S}_\bullet = \emptyset$, then $r^\nu = p^\nu$. -/
theorem nodeRelaxVal_eq_nodeOptimalVal_of_continuous {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    {h : ℝ → EReal} (hcont : Continuous (fun x ↦ f (Matrix.toEuclideanLin A x)))
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {ν : BnBNode n} (hleaf : ν.sFree = ∅) :
    nodeRelaxVal f A lam h ν = nodeOptimalVal f A lam h ν := by
  refine le_antisymm (nodeRelaxVal_le_nodeOptimalVal f A lam h ν) ?_
  rw [nodeRelaxVal_def]; refine le_iInf fun x ↦ ?_
  by_cases htop : nodeRelaxObj f A lam h ν x = ⊤
  · rw [htop]; exact le_top
  by_cases hbot_fx : f (Matrix.toEuclideanLin A x) = ⊥
  · rw [nodeRelaxObj_def, hbot_fx, EReal.bot_add, nodeOptimalVal_def]
    exact (iInf_le (nodePrimalObj f A lam h ν) x).trans_eq
      (by rw [nodePrimalObj_def, hbot_fx, EReal.bot_add])
  have hbiconj_bot : nodeBiconjRegFunc lam h ν x ≠ ⊥ := nodeBiconjRegFunc_ne_bot lam hh ν x
  have hfx_top : f (Matrix.toEuclideanLin A x) ≠ ⊤ := fun hfx ↦
    htop (by rw [nodeRelaxObj_def, hfx, EReal.top_add_of_ne_bot hbiconj_bot])
  have hbiconj_top : nodeBiconjRegFunc lam h ν x ≠ ⊤ := fun hb ↦
    htop (by rw [nodeRelaxObj_def, hb, EReal.add_top_of_ne_bot hbot_fx])
  have hsum_biconj := nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg lam hh hacc hh0 ν x
  have hx0 : ∀ i ∈ ν.sZero, x i = 0 := fun i hi ↦ by
    have hti : nodeScalarBiconjReg lam h ν i (x i) ≠ ⊤ := fun hit ↦ by
      have hrest := ereal_sum_ne_bot (Finset.univ.erase i) fun j _ ↦
        nodeScalarBiconjReg_ne_bot lam hh ν j (x j)
      rw [hsum_biconj, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hit,
        EReal.top_add_of_ne_bot hrest] at hbiconj_top
      exact hbiconj_top rfl
    rwa [nodeScalarBiconjReg_of_mem_sZero lam h hi, ne_eq, TauCeti.erealIndicator_eq_top_iff,
      not_not, Set.mem_singleton_iff] at hti
  obtain ⟨t₁, ht₁_ne, ht₁_dom⟩ := exists_ne_zero_ne_top_of_accPt hacc
  let xk : ℝ → EuclideanSpace ℝ (Fin n) := fun k ↦
    WithLp.toLp 2 fun i : Fin n ↦ if i ∈ ν.sOne ∧ x i = 0 then k * t₁ else x i
  have hxk_cont : Continuous xk := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    by_cases hc : i ∈ ν.sOne ∧ x i = 0
    · simp only [hc, and_self, ↓reduceIte]; exact continuous_id.mul continuous_const
    · simp only [hc, ↓reduceIte]; exact continuous_const
  have hxk_zero : xk 0 = x := by
    ext i; simp only [xk]
    split_ifs with hc <;> [rw [zero_mul, hc.2]; rfl]
  let S : Finset (Fin n) := ν.sOne.filter (fun i ↦ x i = 0)
  have hreg_bound : ∀ k ∈ Set.Ioo (0 : ℝ) 1, nodeRegFunc lam h ν (xk k) ≤
      nodeBiconjRegFunc lam h ν x + ((k * ((S.card : ℝ) * (h t₁).toReal) : ℝ) : EReal) := by
    intro k hk
    have hkt_le : h (k * t₁) ≤ ((k * (h t₁).toReal : ℝ) : EReal) := by
      have hcomb : k * t₁ = (1 - k) • (0 : ℝ) + k • t₁ := by simp
      have hle := TauCeti.le_coe_of_convex_epigraph hh.convex_epigraph
        (show h 0 ≠ ⊤ by simp [hh0]) ht₁_dom (sub_nonneg.mpr hk.2.le) hk.1.le (by ring)
      rwa [← hcomb, hh0, EReal.toReal_zero, mul_zero, zero_add] at hle
    have hterm_le : ∀ i : Fin n, nodeScalarReg lam h ν i (xk k i) ≤
        nodeScalarBiconjReg lam h ν i (x i) +
          ((if i ∈ S then k * (h t₁).toReal else 0 : ℝ) : EReal) := fun i ↦ by
      rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
      · have hnotS : i ∉ S := fun hm ↦ ν.notMem_sOne_of_mem_sZero hi (Finset.mem_filter.mp hm).1
        have hxki : xk k i = 0 := by simp [xk, ν.notMem_sOne_of_mem_sZero hi, hx0 i hi]
        simp [hi, hnotS, hx0 i hi, hxki]
      · by_cases hxi : x i = 0
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, hxi⟩
          have hxki : xk k i = k * t₁ := by simp [xk, hi, hxi]
          have hmem : k * t₁ ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := mul_ne_zero hk.1.ne' ht₁_ne
          rw [nodeScalarReg_of_mem_sOne lam h hi, hxki, TauCeti.erealIndicator_of_mem hmem,
            add_zero, nodeScalarBiconjReg_of_mem_sOne lam h hi, hxi, hh0, zero_add]
          simp only [hiS, ↓reduceIte]
          exact add_le_add le_rfl hkt_le
        · have hnotS : i ∉ S := fun hm ↦ hxi (Finset.mem_filter.mp hm).2
          have hxki : xk k i = x i := by simp [xk, hi, hxi]
          rw [nodeScalarReg_of_mem_sOne lam h hi, hxki,
            TauCeti.erealIndicator_of_mem (hxi : x i ∈ ({0}ᶜ : Set ℝ)), add_zero,
            nodeScalarBiconjReg_of_mem_sOne lam h hi]
          simp only [hnotS, ↓reduceIte, EReal.coe_zero, add_zero, add_comm (lam : EReal) (h (x i)),
            le_rfl]
      · simp [hleaf] at hi
    rw [nodeRegFunc_eq_sum_nodeScalarReg lam hh.ne_bot hh0 ν (xk k), hsum_biconj]
    refine ((Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq Finset.sum_add_distrib).trans_eq ?_
    congr 1
    rw [ereal_coe_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    congr 1; ring
  set r₁ : ℝ := (f (Matrix.toEuclideanLin A x)).toReal
  set r₂ : ℝ := (nodeBiconjRegFunc lam h ν x).toReal
  have hr₁ : f (Matrix.toEuclideanLin A x) = (r₁ : EReal) := (EReal.coe_toReal hfx_top hbot_fx).symm
  have hr₂ : nodeBiconjRegFunc lam h ν x = (r₂ : EReal) :=
    (EReal.coe_toReal hbiconj_top hbiconj_bot).symm
  rw [nodeRelaxObj_def, hr₁, hr₂, ← EReal.coe_add]
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hz' : r₁ + r₂ < z := EReal.coe_lt_coe_iff.mp hz
  set ε : ℝ := (z - (r₁ + r₂)) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hz') two_pos
  have hlim_fx :
      Tendsto (fun k ↦ f (Matrix.toEuclideanLin A (xk k))) (𝓝[>] (0 : ℝ)) (𝓝 (r₁ : EReal)) :=
    ((hcont.tendsto x).comp
      ((hxk_cont.tendsto' 0 x hxk_zero).mono_left nhdsWithin_le_nhds)).trans_eq (congrArg 𝓝 hr₁)
  have hev_fx :
      ∀ᶠ k in 𝓝[>] (0 : ℝ), f (Matrix.toEuclideanLin A (xk k)) < ((r₁ + ε : ℝ) : EReal) :=
    hlim_fx (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₁ hε)))
  have hev_k : ∀ᶠ k in 𝓝[>] (0 : ℝ), k * ((S.card : ℝ) * (h t₁).toReal) < ε :=
    (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).mono_left
      nhdsWithin_le_nhds) (Iio_mem_nhds hε)
  have hev_Ioo : ∀ᶠ k in 𝓝[>] (0 : ℝ), k ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨k, hk_Ioo, hk_fx, hk_err⟩ := (hev_Ioo.and (hev_fx.and hev_k)).exists
  have hreg_k : nodeRegFunc lam h ν (xk k) ≤ ((r₂ + ε : ℝ) : EReal) :=
    (hreg_bound k hk_Ioo).trans (by
      rw [hr₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact add_le_add le_rfl hk_err.le)
  have hprimal_k : nodePrimalObj f A lam h ν (xk k) ≤ (z : EReal) := by
    have hsum_z : r₁ + ε + (r₂ + ε) = z := by dsimp only [ε]; ring
    rw [nodePrimalObj_def]
    exact (add_le_add hk_fx.le hreg_k).trans (by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, hsum_z])
  rw [nodeOptimalVal_def]
  exact (iInf_le (nodePrimalObj f A lam h ν) (xk k)).trans hprimal_k

/-- Leaf relaxation exactness for full-domain $f$: if $f \in \Gamma_0(\mathbb{R}^m)$ has full
effective domain $\mathrm{dom}(f) = \mathbb{R}^m$, $h \in \Gamma_0(\mathbb{R})$, $0$ is an
accumulation point of $\mathrm{dom}(h)$, and $h(0) = 0$, then $r^\nu = p^\nu$ at any leaf node
$\nu$ with $\mathcal{S}_\bullet = \emptyset$. -/
theorem nodeRelaxVal_eq_nodeOptimalVal_of_sFree_eq_empty {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EReal} (hf : InGamma0 f) (hdom : ∀ y, f y ≠ ⊤)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {ν : BnBNode n} (hleaf : ν.sFree = ∅) :
    nodeRelaxVal f A lam h ν = nodeOptimalVal f A lam h ν :=
  nodeRelaxVal_eq_nodeOptimalVal_of_continuous f A lam
    ((continuous_of_inGamma0_of_ne_top hf hdom).comp
      (Matrix.toEuclideanLin A).continuous_of_finiteDimensional)
    hh hacc hh0 hleaf

end RepairedLemma1Item2

/-! ### 3. Depth-$L$ critical-index analysis along direct-successor chains -/

section DepthTCriticalIndex

variable {m n : ℕ}

/-- Exact free-set cardinality invariant $|\mathcal{S}_\bullet^{(\ell)}| + \ell = L$ along any
chain of direct successors starting at $\nu_0$ with $L = |\mathcal{S}_\bullet^{(0)}|$. -/
theorem card_sFree_seq {ν₀ : BnBNode n} {seq : Fin (ν₀.sFree.card + 1) → BnBNode n}
    (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ))
    (k : Fin (ν₀.sFree.card + 1)) :
    (seq k).sFree.card + (k : ℕ) = ν₀.sFree.card := by
  induction k using Fin.induction with
  | zero => simp [h0]
  | succ ℓ ih =>
    have hcard := (hstep ℓ).card_sFree_add_one
    rw [Fin.val_castSucc] at ih; rw [Fin.val_succ]; omega

/-- The terminal node $\nu_L$ of any length-$L$ direct-successor chain starting at $\nu_0$ is a
leaf with $\mathcal{S}_\bullet^{(L)} = \emptyset$. -/
theorem sFree_seq_last {ν₀ : BnBNode n} {seq : Fin (ν₀.sFree.card + 1) → BnBNode n}
    (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    (seq (Fin.last ν₀.sFree.card)).sFree = ∅ := by
  have hcard := card_sFree_seq h0 hstep (Fin.last ν₀.sFree.card)
  rw [Fin.val_last] at hcard; exact Finset.card_eq_zero.mp (by omega)

/-- Any earlier node along a direct-successor chain has every later node as a successor. -/
theorem isSuccessor_seq_of_le {L : ℕ} {seq : Fin (L + 1) → BnBNode n}
    (hstep : ∀ ℓ : Fin L, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ))
    {j k : Fin (L + 1)} (hjk : j ≤ k) :
    (seq j).IsSuccessor (seq k) := by
  induction k using Fin.induction with
  | zero => obtain rfl : j = 0 := Fin.le_zero_iff.mp hjk; exact BnBNode.IsSuccessor.refl _
  | succ ℓ ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact BnBNode.IsSuccessor.refl _
    · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (hstep ℓ).isSuccessor

/-- Monotonicity of the biconjugate relaxation lower bound $r^{\nu_\ell}$ along any
direct-successor chain. -/
theorem monotone_nodeRelaxVal_seq (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) {L : ℕ}
    {seq : Fin (L + 1) → BnBNode n}
    (hstep : ∀ ℓ : Fin L, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    Monotone (fun k ↦ nodeRelaxVal f A lam h (seq k)) := fun _ _ hjk ↦
  nodeRelaxVal_mono_of_isSuccessor f A lam h (isSuccessor_seq_of_le hstep hjk)

/-- Monotonicity of the pruning gap $\delta_\ell = r^{\nu_\ell} - \bar{p}$ along any
direct-successor chain. -/
theorem monotone_relaxGap_seq (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) (pBar : EReal) {L : ℕ}
    {seq : Fin (L + 1) → BnBNode n}
    (hstep : ∀ ℓ : Fin L, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    Monotone (fun k ↦ nodeRelaxVal f A lam h (seq k) - pBar) := fun _ _ hjk ↦
  EReal.sub_le_sub (monotone_nodeRelaxVal_seq f A lam h hstep hjk) le_rfl

/-- Strict feasible-region inclusion $\mathcal{X}^{\nu_k} \subsetneq \mathcal{X}^{\nu_0}$ for every
positive depth $k \ge 1$ along a direct-successor chain. -/
theorem ssubset_region_seq_of_pos {L : ℕ} {ν₀ : BnBNode n} {seq : Fin (L + 1) → BnBNode n}
    (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin L, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ))
    {k : Fin (L + 1)} (hk : 0 < (k : ℕ)) :
    (seq k).region ⊂ ν₀.region := by
  have hL : 0 < L := lt_of_lt_of_le hk (Nat.le_of_lt_succ k.2)
  have hsub0 : (seq k).region ⊆ (seq 0).region :=
    (isSuccessor_seq_of_le hstep (Fin.zero_le k)).region_subset
  rw [h0] at hsub0
  refine ssubset_iff_subset_ne.mpr ⟨hsub0, fun heq ↦ ?_⟩
  let ℓ₀ : Fin L := ⟨0, hL⟩
  have hstep0 : ν₀.IsDirectSuccessor (seq ℓ₀.succ) := by simpa [ℓ₀, h0] using hstep ℓ₀
  have hk_sub_1 : (seq k).region ⊆ (seq ℓ₀.succ).region :=
    (isSuccessor_seq_of_le hstep (hk : ℓ₀.succ ≤ k)).region_subset
  obtain ⟨i, hi, hchild⟩ :=
    (ν₀.isDirectSuccessor_iff_eq_childZero_or_childOne (seq ℓ₀.succ)).mp hstep0
  rcases hchild with h1 | h1
  · obtain ⟨x, hx⟩ := (ν₀.childOne i hi).region_nonempty
    have hx_c0 : x ∈ (ν₀.childZero i hi).region :=
      h1 ▸ hk_sub_1 (heq.symm ▸ (ν₀.isSuccessor_childOne i hi).region_subset hx)
    exact Set.disjoint_left.mp (ν₀.disjoint_region_childZero_childOne hi) hx_c0 hx
  · obtain ⟨x, hx⟩ := (ν₀.childZero i hi).region_nonempty
    have hx_c1 : x ∈ (ν₀.childOne i hi).region :=
      h1 ▸ hk_sub_1 (heq.symm ▸ (ν₀.isSuccessor_childZero i hi).region_subset hx)
    exact Set.disjoint_right.mp (ν₀.disjoint_region_childZero_childOne hi) hx_c1 hx

/-- Strict feasible-region inclusion $\mathcal{X}^{\nu_L} \subsetneq \mathcal{X}^{\nu_0}$ at the
terminal leaf node when $\mathcal{S}_\bullet^{(0)} \neq \emptyset$. -/
theorem ssubset_region_seq_last {ν₀ : BnBNode n} {seq : Fin (ν₀.sFree.card + 1) → BnBNode n}
    (hL : ν₀.sFree.Nonempty) (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    (seq (Fin.last ν₀.sFree.card)).region ⊂ ν₀.region :=
  ssubset_region_seq_of_pos h0 hstep (by simpa [Fin.val_last] using hL.card_pos)

/-- Terminal strict bound $\bar{p} < r^{\nu_L}$ (hence $\delta_L > 0$) at the end of a length-$L$
direct-successor chain when $\mathbf{x} \mapsto f(\mathbf{A}\mathbf{x})$ is continuous and
$\bar{p} < p^{\nu_0}$. -/
theorem lt_nodeRelaxVal_seq_last_of_continuous (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hcont : Continuous (fun x ↦ f (Matrix.toEuclideanLin A x)))
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {ν₀ : BnBNode n} {pBar : EReal} (hideal : pBar < nodeOptimalVal f A lam h ν₀)
    {seq : Fin (ν₀.sFree.card + 1) → BnBNode n} (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    pBar < nodeRelaxVal f A lam h (seq (Fin.last ν₀.sFree.card)) := by
  have hsucc : ν₀.IsSuccessor (seq (Fin.last ν₀.sFree.card)) := by
    have h0' := isSuccessor_seq_of_le hstep (Fin.zero_le (Fin.last ν₀.sFree.card)); rwa [h0] at h0'
  exact (hideal.trans_le (nodeOptimalVal_mono_of_isSuccessor f A lam h hsucc)).trans_eq
    (nodeRelaxVal_eq_nodeOptimalVal_of_continuous f A lam hcont hh hacc hh0
      (sFree_seq_last h0 hstep)).symm

/-- Terminal strict bound $\bar{p} < r^{\nu_L}$ at the end of a length-$L$ direct-successor chain
when $f \in \Gamma_0(\mathbb{R}^m)$ has full domain, $h \in \Gamma_0(\mathbb{R})$, $0$ is an
accumulation point of $\mathrm{dom}(h)$, $h(0) = 0$, and $\bar{p} < p^{\nu_0}$. -/
theorem lt_nodeRelaxVal_seq_last {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : InGamma0 f) (hdom : ∀ y, f y ≠ ⊤) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    {h : ℝ → EReal} (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}))
    (hh0 : h 0 = 0) {ν₀ : BnBNode n} {pBar : EReal}
    (hideal : pBar < nodeOptimalVal f A lam h ν₀)
    {seq : Fin (ν₀.sFree.card + 1) → BnBNode n} (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    pBar < nodeRelaxVal f A lam h (seq (Fin.last ν₀.sFree.card)) :=
  lt_nodeRelaxVal_seq_last_of_continuous f A lam ((continuous_of_inGamma0_of_ne_top hf hdom).comp
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional) hh hacc hh0 hideal h0 hstep

/-- Critical pruning depth under composite continuity: if $\mathbf{x} \mapsto
f(\mathbf{A}\mathbf{x})$ is continuous, $h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point
of $\mathrm{dom}(h)$, $h(0) = 0$, $\mathcal{S}_\bullet^{(0)} \neq \emptyset$, and
$r^{\nu_0} \le \bar{p} < p^{\nu_0}$, then any direct-successor chain $\{\nu_\ell\}_{\ell=0}^L$ has a
first index $\ell_c \in \llbracket 0, L-1 \rrbracket$ where $r^{\nu_{\ell_c}} \le \bar{p} <
r^{\nu_{\ell_c+1}}$, $\delta_{\ell_c} \le 0 < \delta_{\ell_c+1}$, and $\bar{p} < r^{\nu_k}$ for all
$k \ge \ell_c + 1$. -/
theorem exists_critical_depth_pruning_of_continuous (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hcont : Continuous (fun x ↦ f (Matrix.toEuclideanLin A x)))
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {ν₀ : BnBNode n} (hL : ν₀.sFree.Nonempty) {pBar : EReal}
    (hrelax : nodeRelaxVal f A lam h ν₀ ≤ pBar) (hideal : pBar < nodeOptimalVal f A lam h ν₀)
    {seq : Fin (ν₀.sFree.card + 1) → BnBNode n} (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    ∃ ℓc : Fin ν₀.sFree.card,
      nodeRelaxVal f A lam h (seq ℓc.castSucc) ≤ pBar ∧
      pBar < nodeRelaxVal f A lam h (seq ℓc.succ) ∧
      nodeRelaxVal f A lam h (seq ℓc.castSucc) - pBar ≤ 0 ∧
      0 < nodeRelaxVal f A lam h (seq ℓc.succ) - pBar ∧
      (∀ k : Fin (ν₀.sFree.card + 1), ℓc.succ ≤ k → pBar < nodeRelaxVal f A lam h (seq k)) := by
  classical
  have hlast := lt_nodeRelaxVal_seq_last_of_continuous f A lam hcont hh hacc hh0 hideal h0 hstep
  let S : Finset (Fin ν₀.sFree.card) :=
    Finset.univ.filter fun ℓ : Fin ν₀.sFree.card ↦ pBar < nodeRelaxVal f A lam h (seq ℓ.succ)
  let ℓlast : Fin ν₀.sFree.card := ⟨ν₀.sFree.card - 1, Nat.sub_lt hL.card_pos zero_lt_one⟩
  have hlast_succ : ℓlast.succ = Fin.last ν₀.sFree.card :=
    Fin.ext (by rw [Fin.val_succ, Fin.val_last]; exact Nat.sub_add_cancel hL.card_pos)
  have hS_ne : S.Nonempty := ⟨ℓlast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_succ ▸ hlast⟩⟩
  let ℓc : Fin ν₀.sFree.card := S.min' hS_ne
  have hℓc_gt : pBar < nodeRelaxVal f A lam h (seq ℓc.succ) :=
    (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hℓc_le : nodeRelaxVal f A lam h (seq ℓc.castSucc) ≤ pBar := by
    by_cases hzero : (ℓc : ℕ) = 0
    · simpa [show ℓc.castSucc = 0 from Fin.ext (by simp [hzero]), h0] using hrelax
    · have hpos : 0 < (ℓc : ℕ) := Nat.pos_of_ne_zero hzero
      let ℓprev : Fin ν₀.sFree.card :=
        ⟨(ℓc : ℕ) - 1, (Nat.sub_lt hpos zero_lt_one).trans ℓc.isLt⟩
      have hprev_not : ℓprev ∉ S :=
        fun hm ↦ not_le_of_gt (Nat.sub_lt hpos zero_lt_one) (S.min'_le ℓprev hm)
      have hprev_succ : ℓprev.succ = ℓc.castSucc :=
        Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc]; exact Nat.sub_add_cancel hpos)
      rw [← hprev_succ]
      exact not_lt.mp fun hlt ↦ hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  exact ⟨ℓc, hℓc_le, hℓc_gt, ereal_sub_nonpos_of_le hℓc_le, ereal_sub_pos_of_lt hℓc_gt,
    fun k hk ↦ hℓc_gt.trans_le (monotone_nodeRelaxVal_seq f A lam h hstep hk)⟩

/-- Critical pruning depth for full-domain $f$: if $f \in \Gamma_0(\mathbb{R}^m)$ has full
effective domain $\mathrm{dom}(f) = \mathbb{R}^m$, $h \in \Gamma_0(\mathbb{R})$, $0$ is an
accumulation point of $\mathrm{dom}(h)$, $h(0) = 0$, $\mathcal{S}_\bullet^{(0)} \neq \emptyset$,
and $r^{\nu_0} \le \bar{p} < p^{\nu_0}$, then any length-$L$ direct-successor chain admits a first
critical index $\ell_c \in \llbracket 0, L-1 \rrbracket$ where $\bar{p} < r^{\nu_k}$ holds at
$\nu_{\ell_c+1}$ and all its descendants along the chain. -/
theorem exists_critical_depth_pruning {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : InGamma0 f) (hdom : ∀ y, f y ≠ ⊤) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    {h : ℝ → EReal} (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}))
    (hh0 : h 0 = 0) {ν₀ : BnBNode n} (hL : ν₀.sFree.Nonempty) {pBar : EReal}
    (hrelax : nodeRelaxVal f A lam h ν₀ ≤ pBar) (hideal : pBar < nodeOptimalVal f A lam h ν₀)
    {seq : Fin (ν₀.sFree.card + 1) → BnBNode n} (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    ∃ ℓc : Fin ν₀.sFree.card,
      nodeRelaxVal f A lam h (seq ℓc.castSucc) ≤ pBar ∧
      pBar < nodeRelaxVal f A lam h (seq ℓc.succ) ∧
      nodeRelaxVal f A lam h (seq ℓc.castSucc) - pBar ≤ 0 ∧
      0 < nodeRelaxVal f A lam h (seq ℓc.succ) - pBar ∧
      (∀ k : Fin (ν₀.sFree.card + 1), ℓc.succ ≤ k → pBar < nodeRelaxVal f A lam h (seq k)) :=
  exists_critical_depth_pruning_of_continuous f A lam
    ((continuous_of_inGamma0_of_ne_top hf hdom).comp
      (Matrix.toEuclideanLin A).continuous_of_finiteDimensional)
    hh hacc hh0 hL hrelax hideal h0 hstep

/-- Global-minimizer exclusion past the critical depth: for a valid upper bound
$\bar{p} \ge p^\star$, the critical node $\nu_{\ell_c+1}$ and every subsequent node along a
length-$L$ direct-successor chain satisfy $\bar{p} < r^{\nu_k}$ and therefore exclude every global
minimizer $\mathbf{x}^\star$ of the primal $\ell_0$-regularized problem. -/
theorem notMem_region_of_exists_critical_depth {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : InGamma0 f) (hdom : ∀ y, f y ≠ ⊤) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    {h : ℝ → EReal} (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}))
    (hh0 : h 0 = 0) {ν₀ : BnBNode n} (hL : ν₀.sFree.Nonempty) {pBar : EReal}
    (hUB : l0OptimalVal f A lam h ≤ pBar)
    (hrelax : nodeRelaxVal f A lam h ν₀ ≤ pBar) (hideal : pBar < nodeOptimalVal f A lam h ν₀)
    {seq : Fin (ν₀.sFree.card + 1) → BnBNode n} (h0 : seq 0 = ν₀)
    (hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) :
    ∃ ℓc : Fin ν₀.sFree.card,
      nodeRelaxVal f A lam h (seq ℓc.castSucc) ≤ pBar ∧
      pBar < nodeRelaxVal f A lam h (seq ℓc.succ) ∧
      ∀ ⦃k : Fin (ν₀.sFree.card + 1)⦄, ℓc.succ ≤ k →
        ∀ ⦃xStar : EuclideanSpace ℝ (Fin n)⦄,
          IsMinOn (l0PrimalObj f A lam h) Set.univ xStar → xStar ∉ (seq k).region := by
  obtain ⟨ℓc, hle, hgt, _, _, htail⟩ :=
    exists_critical_depth_pruning hf hdom A lam hh hacc hh0 hL hrelax hideal h0 hstep
  exact ⟨ℓc, hle, hgt, fun k hk xStar hmin ↦
    notMem_region_of_pruning_test hUB (nodeRelaxVal_le_nodeOptimalVal f A lam h (seq k))
      (htail k hk) hmin⟩

/-- Counterexample on $m = n = 2$ showing that a critical pruning depth need not exist along a
direct-successor chain when $f \in \Gamma_0(\mathbb{R}^m)$ does not have full domain: for
$f = \iota_{\{\mathbf{0}\}}$, $\mathbf{A} = \mathbf{I}_2$, $\lambda = 1$, $h = \iota_{[-1, 1]}$,
$\bar{p} = 1 \ge 0 = p^\star$, $\nu_0 = (\emptyset, \{0\}, \{1\})$, and
$\nu_1 = (\{1\}, \{0\}, \emptyset)$, we have $r^{\nu_0} = 1 \le \bar{p} < +\infty = p^{\nu_0}$,
yet $r^{\nu_1} = 1 \le \bar{p}$. -/
theorem unrepaired_critical_depth_pruning_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
      (h : ℝ → EReal) (ν₀ : BnBNode 2) (pBar : EReal)
      (seq : Fin (ν₀.sFree.card + 1) → BnBNode 2),
      InGamma0 f ∧ InGamma0 h ∧ AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}) ∧ h 0 = 0 ∧
      0 < lam ∧ ν₀.sFree.Nonempty ∧
      l0OptimalVal f A lam h = 0 ∧ l0OptimalVal f A lam h ≤ pBar ∧
      nodeRelaxVal f A lam h ν₀ = 1 ∧ nodeRelaxVal f A lam h ν₀ ≤ pBar ∧
      nodeOptimalVal f A lam h ν₀ = ⊤ ∧ pBar < nodeOptimalVal f A lam h ν₀ ∧
      seq 0 = ν₀ ∧
      (∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ)) ∧
      ¬ ∃ ℓc : Fin ν₀.sFree.card, pBar < nodeRelaxVal f A lam h (seq ℓc.succ) := by
  let f : EuclideanSpace ℝ (Fin 2) → EReal := TauCeti.erealIndicator {0}
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let h : ℝ → EReal := TauCeti.erealIndicator {t : ℝ | |t| ≤ 1}
  let ν₀ : BnBNode 2 := ⟨∅, {0}, {1}, by decide, by decide, by decide, by decide⟩
  have hi1 : (1 : Fin 2) ∈ ν₀.sFree := Finset.mem_singleton_self 1; let ν₁ := ν₀.childZero 1 hi1
  let seq : Fin (ν₀.sFree.card + 1) → BnBNode 2 := fun k ↦ if k = 0 then ν₀ else ν₁
  have hf : InGamma0 f :=
    inGamma0_erealIndicator (Set.singleton_nonempty 0) isClosed_singleton (convex_singleton 0)
  obtain ⟨hh, hacc, -⟩ := unitBoxIndicator_props; have hh0 : h 0 = 0 := by simp [h]
  have hstep : ∀ ℓ : Fin ν₀.sFree.card, (seq ℓ.castSucc).IsDirectSuccessor (seq ℓ.succ) := by
    intro ℓ; have hℓ : (ℓ : ℕ) = 0 := by have := ℓ.isLt; simp [ν₀] at this; omega
    simpa [seq, show ℓ.castSucc = 0 from Fin.ext (by simp [hℓ])] using
      (ν₀.isDirectSuccessor_iff_eq_childZero_or_childOne ν₁).mpr ⟨1, hi1, Or.inl rfl⟩
  have hν₁_last : seq (Fin.last ν₀.sFree.card) = ν₁ := by
    simp [seq, show Fin.last ν₀.sFree.card ≠ 0 from fun h ↦ by simpa [ν₀] using congrArg Fin.val h]
  have hl0 : l0OptimalVal f A 1 h = 0 := by
    simp only [l0OptimalVal_def, l0PrimalObj_def]
    rw [iInf_indicator_zero_add (l0RegFunc_ne_bot 1 hh.ne_bot), l0RegFunc_zero_of_eq_zero 1 hh0]
  have hν₁_relax : nodeRelaxVal f A 1 h ν₁ = 1 := by
    simp only [nodeRelaxVal_def, nodeRelaxObj_def]
    rw [iInf_indicator_zero_add (nodeBiconjRegFunc_ne_bot 1 hh ν₁),
      nodeBiconjRegFunc_zero_of_sFree_eq_empty 1 hh hacc hh0
        (hν₁_last ▸ sFree_seq_last rfl hstep)]; simp [ν₁, ν₀]
  have hfree_nonneg : (0 : EReal) ≤ nodeScalarBiconjReg 1 h ν₀ 1 0 := by
    rw [← fenchelConjugate_nodeScalarDualReg 1 hh ν₀ 1 0]
    have hdual0 : nodeScalarDualReg 1 h ν₀ 1 0 ≤ 0 := by
      rw [← fenchelConjugate_nodeScalarReg 1 hh hacc hh0 ν₀ 1 0, TauCeti.fenchelConjugate_apply]
      refine iSup_le fun t ↦ ?_
      have ht_nn : (0 : EReal) ≤ h t := by by_cases ht : t ∈ {s : ℝ | |s| ≤ 1} <;> simp [h, ht]
      have hnn : (0 : EReal) ≤ nodeScalarReg 1 h ν₀ 1 t := by
        simp only [ν₀, nodeScalarReg_of_mem_sFree 1 h hi1, l0ScalarReg_def]
        by_cases ht0 : t = 0 <;> simp [ht0, hh0, ht_nn, add_nonneg]
      simpa using ereal_sub_nonpos_of_le hnn
    rw [TauCeti.fenchelConjugate_apply]; refine le_trans ?_ (le_iSup _ (0 : ℝ))
    simpa using EReal.sub_le_sub (le_refl (0 : EReal)) hdual0
  have hν₀_relax : nodeRelaxVal f A 1 h ν₀ = 1 := by
    refine le_antisymm ?_ ?_
    · simpa only [seq, ↓reduceIte, hν₁_last, hν₁_relax] using
        monotone_nodeRelaxVal_seq f A 1 h hstep (Fin.zero_le (Fin.last ν₀.sFree.card))
    · simp only [nodeRelaxVal_def, nodeRelaxObj_def]
      rw [iInf_indicator_zero_add (nodeBiconjRegFunc_ne_bot 1 hh ν₀),
        nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg 1 hh hacc hh0 ν₀ 0, Fin.sum_univ_two]
      simp only [PiLp.zero_apply]; rw [nodeScalarBiconjReg_of_mem_sOne 1 h (by simp [ν₀]), hh0]
      simpa using add_le_add (le_refl (1 : EReal)) hfree_nonneg
  have hν₀_opt : nodeOptimalVal f A 1 h ν₀ = ⊤ := by
    simp only [nodeOptimalVal_def, nodePrimalObj_def]
    rw [iInf_indicator_zero_add (nodeRegFunc_ne_bot 1 hh.ne_bot ν₀),
      nodeRegFunc_zero_eq_top_of_sOne_nonempty 1 hh.ne_bot ⟨0, by simp [ν₀]⟩]
  refine ⟨f, A, 1, h, ν₀, 1, seq, hf, hh, hacc, hh0, zero_lt_one, ⟨1, hi1⟩, hl0,
    hl0.trans_le zero_le_one, hν₀_relax, hν₀_relax.le, hν₀_opt, hν₀_opt ▸ EReal.coe_lt_top 1,
    rfl, hstep, fun ⟨ℓc, hlt⟩ ↦ ?_⟩
  rw [show seq ℓc.succ = ν₁ by simp [seq], hν₁_relax] at hlt; exact lt_irrefl _ hlt

end DepthTCriticalIndex

end Papers.arxiv_2406_03504

end
