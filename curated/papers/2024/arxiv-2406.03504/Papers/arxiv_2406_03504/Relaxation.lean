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

public import Papers.arxiv_2406_03504.Defs

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Node Subproblems, Biconjugate Relaxation, and Weak Duality

Node primal subproblems $(\mathscr{P}^\nu)$, biconjugate relaxations $(\mathscr{R}^\nu)$,
Fenchel–Rockafellar duals $(\mathscr{D}^\nu)$, weak duality $d^\nu \le r^\nu \le p^\nu$, and
pruning soundness for Theo Guyard, Cédric Herzet, Clément Elvira, and Ayşe-Nur Arslan,
*"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems"*
(`arXiv:2406.03504v1`, Sections 2.1–2.2, 3.1, and Appendix A.1).

## Main declarations

* `Papers.arxiv_2406_03504.nodeScalarReg`, `Papers.arxiv_2406_03504.nodeRegFunc`,
  `Papers.arxiv_2406_03504.nodePrimalObj`, `Papers.arxiv_2406_03504.nodeOptimalVal`,
  `Papers.arxiv_2406_03504.nodeBiconjRegFunc`, `Papers.arxiv_2406_03504.nodeRelaxObj`,
  `Papers.arxiv_2406_03504.nodeRelaxVal`, `Papers.arxiv_2406_03504.nodeDualFunc`,
  `Papers.arxiv_2406_03504.nodeDualVal`:
  node regularizer $g^\nu$, node subproblem $(\mathscr{P}^\nu)$, biconjugate relaxation
  $(\mathscr{R}^\nu)$, and Fenchel–Rockafellar dual $(\mathscr{D}^\nu)$.
* `Papers.arxiv_2406_03504.nodeRelaxVal_le_nodeOptimalVal`,
  `Papers.arxiv_2406_03504.notMem_region_of_lt_nodeOptimalVal`,
  `Papers.arxiv_2406_03504.notMem_region_of_pruning_test`,
  `Papers.arxiv_2406_03504.nodeRelaxVal_root_le_of_le`:
  relaxation lower bound $r^\nu \le p^\nu$, pruning soundness, and root non-pruning.
* `Papers.arxiv_2406_03504.nodeRelaxVal_mono_of_isSuccessor`,
  `Papers.arxiv_2406_03504.nodeOptimalVal_mono_of_isSuccessor`:
  monotonicity of $r^\nu$ (Lemma 1, Item 1) and $p^\nu$ along successors.
* `Papers.arxiv_2406_03504.fenchelConjugate_nodeBiconjRegFunc`,
  `Papers.arxiv_2406_03504.nodeDualVal_le_nodeRelaxVal`,
  `Papers.arxiv_2406_03504.nodeDualFunc_le_nodeOptimalVal`,
  `Papers.arxiv_2406_03504.notMem_region_of_lt_nodeDualFunc`:
  Fenchel–Rockafellar bound ordering $d^\nu \le r^\nu$ (`eq:bound-ordering`), dual lower bound
  validity (`eq:dual-bound`), and dual pruning soundness.

## Source correspondence

Read against `sections/{bnb,screening,proofs}.tex`
(`arXiv:2406.03504v1`):

* `\label{prob:node-prob}`, `\label{prob:relax-node}` (`bnb.tex:30–82`):
  `nodeRegFunc`, `nodePrimalObj`, `nodeOptimalVal`, `nodeBiconjRegFunc`, `nodeRelaxObj`,
  `nodeRelaxVal`, `nodeRelaxVal_le_nodeOptimalVal`, `notMem_region_of_lt_nodeOptimalVal`,
  `notMem_region_of_pruning_test`, `nodeRelaxVal_root_le_of_le`.
* `\label{prob:dual-node}`, `\label{eq:dual-bound}`
  (`screening.tex:16–38`): `nodeDualFunc`, `nodeDualVal`, `fenchelConjugate_nodeBiconjRegFunc`,
  `nodeDualVal_le_nodeRelaxVal`, `nodeDualFunc_le_nodeOptimalVal`,
  `notMem_region_of_lt_nodeDualFunc`.
* `\label{lemma appendix discussion}` Item 1 (`proofs.tex:25, 33–51`):
  `nodeRegFunc_mono_of_isSuccessor`, `nodeBiconjRegFunc_mono_of_isSuccessor`,
  `nodeRelaxVal_mono_of_isSuccessor`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### 1. Node subproblems $(\mathscr{P}^\nu)$, $(\mathscr{R}^\nu)$, and $(\mathscr{D}^\nu)$ -/

section NodeProblems

variable {m n : ℕ}

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  simp [EReal.add_eq_bot_iff, ha, hb]

/-- Coordinatewise component $g_i^\nu : \mathbb{R} \to \overline{\mathbb{R}}$ of the node
regularizer $g^\nu$: $\eta(t = 0)$ on $\mathcal{S}_0$, $\lambda + h(t) + \eta(t \ne 0)$ on
$\mathcal{S}_1$, and $\lambda \|t\|_0 + h(t)$ on $\mathcal{S}_\bullet$. -/
def nodeScalarReg (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (i : Fin n) (t : ℝ) : EReal :=
  if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} t
  else if i ∈ ν.sOne then (lam : EReal) + h t + TauCeti.erealIndicator ({(0 : ℝ)}ᶜ) t
  else l0ScalarReg lam h t

/-- Defining formula of `nodeScalarReg`. -/
theorem nodeScalarReg_def (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (i : Fin n) (t : ℝ) :
    nodeScalarReg lam h ν i t =
      if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} t
      else if i ∈ ν.sOne then (lam : EReal) + h t + TauCeti.erealIndicator ({(0 : ℝ)}ᶜ) t
      else l0ScalarReg lam h t := by rfl

/-- Evaluation of `nodeScalarReg` on `sZero`. -/
@[simp, grind =]
theorem nodeScalarReg_of_mem_sZero (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sZero) (t : ℝ) :
    nodeScalarReg lam h ν i t = TauCeti.erealIndicator {(0 : ℝ)} t := by
  simp [nodeScalarReg_def, hi]

/-- Evaluation of `nodeScalarReg` on `sOne`. -/
@[simp, grind =]
theorem nodeScalarReg_of_mem_sOne (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sOne) (t : ℝ) :
    nodeScalarReg lam h ν i t = (lam : EReal) + h t + TauCeti.erealIndicator ({(0 : ℝ)}ᶜ) t := by
  simp [nodeScalarReg_def, hi, ν.notMem_sZero_of_mem_sOne hi]

/-- Evaluation of `nodeScalarReg` on `sFree`. -/
@[simp, grind =]
theorem nodeScalarReg_of_mem_sFree (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sFree) (t : ℝ) :
    nodeScalarReg lam h ν i t = l0ScalarReg lam h t := by
  simp [nodeScalarReg_def, ν.notMem_sZero_of_mem_sFree hi, ν.notMem_sOne_of_mem_sFree hi]

/-- Node regularizer $g^\nu(\mathbf{x}) = g(\mathbf{x}) + \eta(\mathbf{x} \in \mathcal{X}^\nu)$. -/
def nodeRegFunc (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  l0RegFunc lam h x + TauCeti.erealIndicator ν.region x

/-- Defining formula of `nodeRegFunc`. -/
theorem nodeRegFunc_def (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRegFunc lam h ν x = l0RegFunc lam h x + TauCeti.erealIndicator ν.region x := by rfl

/-- At the root node $\nu_0$, $g^{\nu_0} = g$. -/
@[simp]
theorem nodeRegFunc_root (lam : ℝ) (h : ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRegFunc lam h (BnBNode.root n) x = l0RegFunc lam h x := by
  simp [nodeRegFunc_def]

/-- Separable decomposition $g^\nu(\mathbf{x}) = \sum_{i=1}^n g_i^\nu(x_i)$ when $h$ never takes
$\bot$ and $h(0) = 0$. -/
theorem nodeRegFunc_eq_sum_nodeScalarReg (lam : ℝ) {h : ℝ → EReal}
    (hbot : ∀ t, h t ≠ ⊥) (hh0 : h 0 = 0) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRegFunc lam h ν x = ∑ i : Fin n, nodeScalarReg lam h ν i (x i) := by
  have hterm_ne_bot : ∀ i : Fin n, nodeScalarReg lam h ν i (x i) ≠ ⊥ := fun i ↦ by
    rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
    · simp [hi]
    · rw [nodeScalarReg_of_mem_sOne lam h hi]
      exact ereal_add_ne_bot (ereal_add_ne_bot (EReal.coe_ne_bot lam) (hbot (x i)))
        (TauCeti.erealIndicator_ne_bot _ _)
    · rw [nodeScalarReg_of_mem_sFree lam h hi, l0ScalarReg_def]
      exact ereal_add_ne_bot (by split_ifs <;> simp) (hbot (x i))
  have hl0_ne_bot : l0RegFunc lam h x ≠ ⊥ := by
    rw [l0RegFunc_def]
    refine ereal_add_ne_bot (EReal.coe_ne_bot _) ?_
    exact Finset.sum_induction (fun i : Fin n ↦ h (x i)) (fun z ↦ z ≠ ⊥)
      (fun _ _ ha hb ↦ ereal_add_ne_bot ha hb) EReal.zero_ne_bot (fun i _ ↦ hbot (x i))
  by_cases hx : x ∈ ν.region
  · rw [nodeRegFunc_def, TauCeti.erealIndicator_of_mem hx, add_zero, l0RegFunc_eq_sum_l0ScalarReg]
    obtain ⟨hx0, hx1⟩ := BnBNode.mem_region_iff.mp hx
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
    · have hxi : x i = 0 := hx0 i hi
      simp [hi, hxi, hh0]
    · have hxi : x i ≠ 0 := hx1 i hi
      have hmem : x i ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := hxi
      rw [nodeScalarReg_of_mem_sOne lam h hi, TauCeti.erealIndicator_of_mem hmem, add_zero,
        l0ScalarReg_of_ne_zero lam h hxi]
    · rw [nodeScalarReg_of_mem_sFree lam h hi]
  · rw [nodeRegFunc_def, TauCeti.erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot hl0_ne_bot]
    rw [BnBNode.mem_region_iff, not_and_or] at hx
    obtain ⟨j, hj_top⟩ : ∃ j : Fin n, nodeScalarReg lam h ν j (x j) = ⊤ := by
      rcases hx with hnot0 | hnot1
      · push Not at hnot0
        obtain ⟨j, hj, hxj⟩ := hnot0
        exact ⟨j, by simp [hj, hxj]⟩
      · push Not at hnot1
        obtain ⟨j, hj, hxj⟩ := hnot1
        refine ⟨j, ?_⟩
        rw [nodeScalarReg_of_mem_sOne lam h hj, hxj, hh0, add_zero]
        have hnotmem : (0 : ℝ) ∉ ({(0 : ℝ)}ᶜ : Set ℝ) := by simp
        rw [TauCeti.erealIndicator_of_notMem hnotmem, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    symm
    have hrest_ne_bot : (∑ i ∈ Finset.univ.erase j, nodeScalarReg lam h ν i (x i)) ≠ ⊥ :=
      Finset.sum_induction _ (fun z ↦ z ≠ ⊥) (fun _ _ ha hb ↦ ereal_add_ne_bot ha hb)
        EReal.zero_ne_bot (fun i _ ↦ hterm_ne_bot i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj_top,
      EReal.top_add_of_ne_bot hrest_ne_bot]

/-- Node primal objective $\mathbf{x} \mapsto f(\mathbf{A}\mathbf{x}) + g^\nu(\mathbf{x})$. -/
def nodePrimalObj (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  f (Matrix.toEuclideanLin A x) + nodeRegFunc lam h ν x

/-- Defining formula of `nodePrimalObj`. -/
theorem nodePrimalObj_def (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodePrimalObj f A lam h ν x = f (Matrix.toEuclideanLin A x) + nodeRegFunc lam h ν x := by rfl

/-- Node optimal value $p^\nu = \inf_{\mathbf{x} \in \mathbb{R}^n} f(\mathbf{A}\mathbf{x}) +
g(\mathbf{x}) + \eta(\mathbf{x} \in \mathcal{X}^\nu)$. -/
def nodeOptimalVal (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin n), nodePrimalObj f A lam h ν x

/-- Defining formula of `nodeOptimalVal`. -/
theorem nodeOptimalVal_def (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    nodeOptimalVal f A lam h ν =
      ⨅ x : EuclideanSpace ℝ (Fin n), nodePrimalObj f A lam h ν x := by rfl

/-- At the root node $\nu_0$, $p^{\nu_0} = p^\star$. -/
@[simp]
theorem nodeOptimalVal_root (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) :
    nodeOptimalVal f A lam h (BnBNode.root n) = l0OptimalVal f A lam h := by
  simp [nodeOptimalVal_def, l0OptimalVal_def, nodePrimalObj_def, l0PrimalObj_def]

/-- Biconjugate $(g^\nu)^{\star\star}$ of the node regularizer on `EuclideanSpace ℝ (Fin n)`. -/
def nodeBiconjRegFunc (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν))

/-- Defining formula of `nodeBiconjRegFunc`. -/
theorem nodeBiconjRegFunc_def (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    nodeBiconjRegFunc lam h ν =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν)) := by
  rfl

/-- Relaxed node objective $\mathbf{x} \mapsto f(\mathbf{A}\mathbf{x}) +
(g^\nu)^{\star\star}(\mathbf{x})$. -/
def nodeRelaxObj (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  f (Matrix.toEuclideanLin A x) + nodeBiconjRegFunc lam h ν x

/-- Defining formula of `nodeRelaxObj`. -/
theorem nodeRelaxObj_def (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObj f A lam h ν x =
      f (Matrix.toEuclideanLin A x) + nodeBiconjRegFunc lam h ν x := by rfl

/-- Relaxed node value $r^\nu = \inf_{\mathbf{x} \in \mathbb{R}^n} f(\mathbf{A}\mathbf{x}) +
(g^\nu)^{\star\star}(\mathbf{x})$. -/
def nodeRelaxVal (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin n), nodeRelaxObj f A lam h ν x

/-- Defining formula of `nodeRelaxVal`. -/
theorem nodeRelaxVal_def (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    nodeRelaxVal f A lam h ν =
      ⨅ x : EuclideanSpace ℝ (Fin n), nodeRelaxObj f A lam h ν x := by rfl

/-- Dual objective $D^\nu(\mathbf{u}) = -f^\star(-\mathbf{u}) -
(g^\nu)^\star(\mathbf{A}^\mathrm{T}\mathbf{u})$ of the Fenchel–Rockafellar dual problem at node
$\nu$. -/
def nodeDualFunc (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m)) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u) -
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν)
      (Matrix.toEuclideanLin Aᵀ u)

/-- Defining formula of `nodeDualFunc`. -/
theorem nodeDualFunc_def (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h ν u =
      -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν)
          (Matrix.toEuclideanLin Aᵀ u) := by rfl

/-- Dual optimal value $d^\nu = \sup_{\mathbf{u} \in \mathbb{R}^m} D^\nu(\mathbf{u})$. -/
def nodeDualVal (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) : EReal :=
  ⨆ u : EuclideanSpace ℝ (Fin m), nodeDualFunc f A lam h ν u

/-- Defining formula of `nodeDualVal`. -/
theorem nodeDualVal_def (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    nodeDualVal f A lam h ν = ⨆ u : EuclideanSpace ℝ (Fin m), nodeDualFunc f A lam h ν u := by rfl

end NodeProblems

/-! ### 2. Biconjugate relaxation, weak duality, bound ordering, and pruning soundness -/

section RelaxationAndWeakDuality

variable {m n : ℕ}

private lemma isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : InGamma0 φ) : TauCeti.IsProper φ :=
  TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩

private lemma ereal_add_ne_bot' {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  simp [EReal.add_eq_bot_iff, ha, hb]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {φ : ι → EReal}
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) : (∑ i ∈ s, φ i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EReal.zero_ne_bot
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    exact ereal_add_ne_bot' (hφ j (Finset.mem_insert_self j t))
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt, EReal.coe_add, ih]

/-- Pointwise biconjugate lower bound $(g^\nu)^{\star\star}(\mathbf{x}) \le g^\nu(\mathbf{x})$ on
`EuclideanSpace ℝ (Fin n)`. -/
theorem nodeBiconjRegFunc_le_nodeRegFunc (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n)
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam h ν x ≤ nodeRegFunc lam h ν x := by
  rw [nodeBiconjRegFunc_def]
  simpa only [flip_innerₗ] using
    TauCeti.fenchelConjugate_flip_fenchelConjugate_le
      (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν) x

/-- Pointwise relaxation bound $f(\mathbf{A}\mathbf{x}) + (g^\nu)^{\star\star}(\mathbf{x}) \le
f(\mathbf{A}\mathbf{x}) + g^\nu(\mathbf{x})$. -/
theorem nodeRelaxObj_le_nodePrimalObj (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n)
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObj f A lam h ν x ≤ nodePrimalObj f A lam h ν x := by
  rw [nodeRelaxObj_def, nodePrimalObj_def]
  exact add_le_add le_rfl (nodeBiconjRegFunc_le_nodeRegFunc lam h ν x)

/-- Standard biconjugate lower bound $r^\nu \le p^\nu$. -/
theorem nodeRelaxVal_le_nodeOptimalVal (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    nodeRelaxVal f A lam h ν ≤ nodeOptimalVal f A lam h ν := by
  rw [nodeRelaxVal_def, nodeOptimalVal_def]
  exact iInf_mono (nodeRelaxObj_le_nodePrimalObj f A lam h ν)

/-- Global optimal value $p^\star$ never exceeds any node optimal value $p^\nu$. -/
theorem l0OptimalVal_le_nodeOptimalVal (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    l0OptimalVal f A lam h ≤ nodeOptimalVal f A lam h ν := by
  rw [l0OptimalVal_def, nodeOptimalVal_def]
  refine iInf_mono fun x ↦ ?_
  rw [l0PrimalObj_def, nodePrimalObj_def, nodeRegFunc_def]
  refine add_le_add le_rfl ?_
  simpa only [add_zero] using add_le_add (le_refl (l0RegFunc lam h x))
    (TauCeti.erealIndicator_nonneg ν.region x)

/-- At the root node $\nu_0$, $r^{\nu_0} \le \bar{p}$ for every valid upper bound $\bar{p} \ge
p^\star$, so the standard pruning test $r^{\nu_0} > \bar{p}$ never holds at the root. -/
theorem nodeRelaxVal_root_le_of_le {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {h : ℝ → EReal} {pBar : EReal}
    (hUB : l0OptimalVal f A lam h ≤ pBar) :
    nodeRelaxVal f A lam h (BnBNode.root n) ≤ pBar :=
  ((nodeRelaxVal_le_nodeOptimalVal f A lam h (BnBNode.root n)).trans_eq
    (nodeOptimalVal_root f A lam h)).trans hUB

/-- Ideal pruning test soundness: if $p^\nu > p^\star$, then no global minimizer $\mathbf{x}^\star$
of `l0PrimalObj f A lam h` belongs to $\mathcal{X}^\nu$. -/
theorem notMem_region_of_lt_nodeOptimalVal {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {h : ℝ → EReal} {ν : BnBNode n}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hlt : l0OptimalVal f A lam h < nodeOptimalVal f A lam h ν)
    (hmin : IsMinOn (l0PrimalObj f A lam h) Set.univ xStar) :
    xStar ∉ ν.region := by
  intro hx
  have hstar_le : l0PrimalObj f A lam h xStar ≤ l0OptimalVal f A lam h := by
    rw [l0OptimalVal_def]
    exact le_iInf (isMinOn_univ_iff.mp hmin)
  have hnode_le : nodeOptimalVal f A lam h ν ≤ l0PrimalObj f A lam h xStar := by
    rw [nodeOptimalVal_def]
    refine (iInf_le (nodePrimalObj f A lam h ν) xStar).trans_eq ?_
    rw [nodePrimalObj_def, nodeRegFunc_def, TauCeti.erealIndicator_of_mem hx, add_zero,
      l0PrimalObj_def]
  exact not_lt_of_ge (hnode_le.trans hstar_le) hlt

/-- Relaxed pruning test soundness: if $\tilde{p}^\nu > \bar{p}$ for a valid upper bound
$\bar{p} \ge p^\star$ and lower bound $\tilde{p}^\nu \le p^\nu$, then no global minimizer
$\mathbf{x}^\star$ of `l0PrimalObj f A lam h` belongs to $\mathcal{X}^\nu$. -/
theorem notMem_region_of_pruning_test {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {h : ℝ → EReal} {ν : BnBNode n}
    {pBar pLow : EReal} {xStar : EuclideanSpace ℝ (Fin n)}
    (hUB : l0OptimalVal f A lam h ≤ pBar) (hLB : pLow ≤ nodeOptimalVal f A lam h ν)
    (hlt : pBar < pLow) (hmin : IsMinOn (l0PrimalObj f A lam h) Set.univ xStar) :
    xStar ∉ ν.region :=
  notMem_region_of_lt_nodeOptimalVal ((hUB.trans_lt hlt).trans_le hLB) hmin

/-- Monotonicity $g^\nu(\mathbf{x}) \le g^{\nu'}(\mathbf{x})$ along any successor $\nu'$ of
$\nu$. -/
theorem nodeRegFunc_mono_of_isSuccessor (lam : ℝ) (h : ℝ → EReal) {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') (x : EuclideanSpace ℝ (Fin n)) :
    nodeRegFunc lam h ν x ≤ nodeRegFunc lam h ν' x := by
  rw [nodeRegFunc_def, nodeRegFunc_def]
  exact add_le_add le_rfl (TauCeti.erealIndicator_anti hsucc.region_subset x)

/-- Monotonicity $(g^\nu)^{\star\star}(\mathbf{x}) \le (g^{\nu'})^{\star\star}(\mathbf{x})$ along
any successor $\nu'$ of $\nu$. -/
theorem nodeBiconjRegFunc_mono_of_isSuccessor (lam : ℝ) (h : ℝ → EReal) {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam h ν x ≤ nodeBiconjRegFunc lam h ν' x := by
  rw [nodeBiconjRegFunc_def, nodeBiconjRegFunc_def]
  exact TauCeti.fenchelConjugate_antitone _
    (TauCeti.fenchelConjugate_antitone _ (nodeRegFunc_mono_of_isSuccessor lam h hsucc)) x

/-- Monotonicity $r^\nu \le r^{\nu'}$ of biconjugate relaxation values along any successor $\nu'$
of $\nu$. -/
theorem nodeRelaxVal_mono_of_isSuccessor (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') :
    nodeRelaxVal f A lam h ν ≤ nodeRelaxVal f A lam h ν' := by
  rw [nodeRelaxVal_def, nodeRelaxVal_def]
  refine iInf_mono fun x ↦ ?_
  rw [nodeRelaxObj_def, nodeRelaxObj_def]
  exact add_le_add le_rfl (nodeBiconjRegFunc_mono_of_isSuccessor lam h hsucc x)

/-- Monotonicity $p^\nu \le p^{\nu'}$ of node optimal values along any successor $\nu'$ of $\nu$. -/
theorem nodeOptimalVal_mono_of_isSuccessor (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') :
    nodeOptimalVal f A lam h ν ≤ nodeOptimalVal f A lam h ν' := by
  rw [nodeOptimalVal_def, nodeOptimalVal_def]
  refine iInf_mono fun x ↦ ?_
  rw [nodePrimalObj_def, nodePrimalObj_def]
  exact add_le_add le_rfl (nodeRegFunc_mono_of_isSuccessor lam h hsucc x)

/-- Triple-conjugate identity $((g^\nu)^{\star\star})^\star = (g^\nu)^\star$. -/
theorem fenchelConjugate_nodeBiconjRegFunc (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeBiconjRegFunc lam h ν) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν) := by
  rw [nodeBiconjRegFunc_def]
  simpa only [flip_innerₗ] using
    TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν)

private lemma inner_toEuclideanLin_eq_inner_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin A x, u⟫_ℝ = ⟪x, Matrix.toEuclideanLin Aᵀ u⟫_ℝ := by
  have hadj : (Matrix.toEuclideanLin Aᵀ) = (Matrix.toEuclideanLin A).adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma neg_conj_sub_conj_le_add {f : EuclideanSpace ℝ (Fin m) → EReal}
    {g : EuclideanSpace ℝ (Fin n) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : f (Matrix.toEuclideanLin A x) ≠ ⊥) (hg : g x ≠ ⊥)
    (u : EuclideanSpace ℝ (Fin m)) :
    -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u) -
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g
        (Matrix.toEuclideanLin Aᵀ u) ≤
      f (Matrix.toEuclideanLin A x) + g x := by
  rcases eq_or_ne (f (Matrix.toEuclideanLin A x)) ⊤ with hft | hft
  · rw [hft, EReal.top_add_of_ne_bot hg]
    exact le_top
  rcases eq_or_ne (g x) ⊤ with hgt | hgt
  · rw [hgt, EReal.add_top_of_ne_bot hf]
    exact le_top
  set r₁ := (f (Matrix.toEuclideanLin A x)).toReal
  set r₂ := (g x).toReal
  have hr₁ : f (Matrix.toEuclideanLin A x) = (r₁ : EReal) := (EReal.coe_toReal hft hf).symm
  have hr₂ : g x = (r₂ : EReal) := (EReal.coe_toReal hgt hg).symm
  have hfy₁ := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f
    (Matrix.toEuclideanLin A x) (-u)
  rw [innerₗ_apply_apply, inner_neg_right, inner_toEuclideanLin_eq_inner_transpose A x u,
    hr₁, ← EReal.coe_sub] at hfy₁
  have hfy₂ := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g x
    (Matrix.toEuclideanLin Aᵀ u)
  rw [innerₗ_apply_apply, hr₂, ← EReal.coe_sub] at hfy₂
  have hn₁ := EReal.neg_le_neg_iff.mpr hfy₁
  have hn₂ := EReal.neg_le_neg_iff.mpr hfy₂
  rw [sub_eq_add_neg, hr₁, hr₂, ← EReal.coe_add]
  refine (add_le_add hn₁ hn₂).trans_eq ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
  congr 1
  ring

private lemma nodeRegFunc_ne_bot_of_ne_bot (lam : ℝ) {h : ℝ → EReal} (hh : ∀ t, h t ≠ ⊥)
    (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRegFunc lam h ν x ≠ ⊥ := by
  rw [nodeRegFunc_def, l0RegFunc_def]
  exact ereal_add_ne_bot'
    (ereal_add_ne_bot' (EReal.coe_ne_bot _) (ereal_sum_ne_bot Finset.univ fun i _ ↦ hh (x i)))
    (TauCeti.erealIndicator_ne_bot ν.region x)

/-- Weak duality $D^\nu(\mathbf{u}) \le f(\mathbf{A}\mathbf{x}) + g^\nu(\mathbf{x})$ when neither
$f$ nor $h$ takes the value $\bot$. -/
theorem nodeDualFunc_le_nodePrimalObj {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : ∀ y, f y ≠ ⊥) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : ∀ t, h t ≠ ⊥) (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeDualFunc f A lam h ν u ≤ nodePrimalObj f A lam h ν x := by
  rw [nodeDualFunc_def, nodePrimalObj_def]
  exact neg_conj_sub_conj_le_add A (hf _) (nodeRegFunc_ne_bot_of_ne_bot lam hh ν x) u

/-- Weak duality $d^\nu \le p^\nu$ when neither $f$ nor $h$ takes the value $\bot$. -/
theorem nodeDualVal_le_nodeOptimalVal {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : ∀ y, f y ≠ ⊥) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : ∀ t, h t ≠ ⊥) (ν : BnBNode n) :
    nodeDualVal f A lam h ν ≤ nodeOptimalVal f A lam h ν := by
  rw [nodeDualVal_def, nodeOptimalVal_def]
  exact iSup_le fun u ↦ le_iInf (nodeDualFunc_le_nodePrimalObj hf A lam hh ν u)

/-- When $h \in \Gamma_0(\mathbb{R})$, $(g^\nu)^{\star\star}$ is bounded below by a continuous
affine minorant and therefore never takes the value $\bot$. -/
theorem nodeBiconjRegFunc_ne_bot (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam h ν x ≠ ⊥ := by
  obtain ⟨v₀, c, hc⟩ := (TauCeti.isProper_fenchelConjugate_innerₗ
    (isProper_of_inGamma0 hh) hh.convex_epigraph hh.lowerSemicontinuous).exists_eq_coe
  have hminor_h : ∀ t : ℝ, ((innerₗ ℝ t v₀ - c : ℝ) : EReal) ≤ h t := fun t ↦ by
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h t v₀
    rw [hc, EReal.coe_sub_le_comm, ← EReal.coe_sub] at hsub
    exact hsub
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ v₀)
  set c₀ : ℝ := (n : ℝ) * (min 0 lam - c)
  have hminor : ∀ z : EuclideanSpace ℝ (Fin n),
      ((innerₗ (EuclideanSpace ℝ (Fin n)) z w + c₀ : ℝ) : EReal) ≤ nodeRegFunc lam h ν z := by
    intro z
    have hl0 : (n : ℝ) * min 0 lam ≤ lam * (EuclideanSpace.l0Norm z : ℝ) := by
      have hcard : EuclideanSpace.l0Norm z ≤ n :=
        (EuclideanSpace.l0Norm_le_card z).trans_eq (Fintype.card_fin n)
      have hle₁ : (n : ℝ) * min 0 lam ≤ (EuclideanSpace.l0Norm z : ℝ) * min 0 lam :=
        mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hcard) (min_le_left 0 lam)
      have hle₂ : (EuclideanSpace.l0Norm z : ℝ) * min 0 lam ≤
          (EuclideanSpace.l0Norm z : ℝ) * lam :=
        mul_le_mul_of_nonneg_left (min_le_right 0 lam) (Nat.cast_nonneg _)
      linarith
    have hsum_h : ((∑ i : Fin n, (innerₗ ℝ (z i) v₀ - c) : ℝ) : EReal) ≤
        ∑ i : Fin n, h (z i) := by
      rw [ereal_coe_sum]
      exact Finset.sum_le_sum fun i _ ↦ hminor_h (z i)
    have hinner : innerₗ (EuclideanSpace ℝ (Fin n)) z w + c₀ =
        (n : ℝ) * min 0 lam + ∑ i : Fin n, (innerₗ ℝ (z i) v₀ - c) := by
      rw [innerₗ_apply_apply, PiLp.inner_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hw : (∑ i : Fin n, ⟪z i, w i⟫_ℝ) = ∑ i : Fin n, innerₗ ℝ (z i) v₀ :=
        Finset.sum_congr rfl fun i _ ↦ by simp [w]
      rw [hw]
      simp only [c₀]
      ring
    rw [hinner, EReal.coe_add, nodeRegFunc_def, l0RegFunc_def]
    have hreg : (((n : ℝ) * min 0 lam : ℝ) : EReal) +
        ((∑ i : Fin n, (innerₗ ℝ (z i) v₀ - c) : ℝ) : EReal) ≤
        ((lam * (EuclideanSpace.l0Norm z : ℝ) : ℝ) : EReal) + ∑ i : Fin n, h (z i) :=
      add_le_add (EReal.coe_le_coe_iff.mpr hl0) hsum_h
    refine hreg.trans ?_
    simpa only [add_zero] using add_le_add le_rfl (TauCeti.erealIndicator_nonneg ν.region z)
  have hle_biconj : ((innerₗ (EuclideanSpace ℝ (Fin n)) x w + c₀ : ℝ) : EReal) ≤
      nodeBiconjRegFunc lam h ν x := by
    rw [nodeBiconjRegFunc_def]
    simpa only [flip_innerₗ] using
      TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin n))) hminor x
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle_biconj

/-- Fenchel–Rockafellar weak duality $D^\nu(\mathbf{u}) \le f(\mathbf{A}\mathbf{x}) +
(g^\nu)^{\star\star}(\mathbf{x})$ when $f \in \Gamma_0(\mathbb{R}^m)$ and
$h \in \Gamma_0(\mathbb{R})$. -/
theorem nodeDualFunc_le_nodeRelaxObj {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : InGamma0 f) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeDualFunc f A lam h ν u ≤ nodeRelaxObj f A lam h ν x := by
  rw [nodeDualFunc_def, ← fenchelConjugate_nodeBiconjRegFunc lam h ν, nodeRelaxObj_def]
  exact neg_conj_sub_conj_le_add A (hf.ne_bot _) (nodeBiconjRegFunc_ne_bot lam hh ν x) u

/-- Weak duality $D^\nu(\mathbf{u}) \le r^\nu$ when $f \in \Gamma_0(\mathbb{R}^m)$ and
$h \in \Gamma_0(\mathbb{R})$. -/
theorem nodeDualFunc_le_nodeRelaxVal {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : InGamma0 f) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h ν u ≤ nodeRelaxVal f A lam h ν := by
  rw [nodeRelaxVal_def]
  exact le_iInf (nodeDualFunc_le_nodeRelaxObj hf A lam hh ν u)

/-- Bound ordering $d^\nu \le r^\nu$: when $f \in \Gamma_0(\mathbb{R}^m)$ and
$h \in \Gamma_0(\mathbb{R})$, the dual optimal value $d^\nu$ never exceeds the biconjugate
relaxation value $r^\nu$. -/
theorem nodeDualVal_le_nodeRelaxVal {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : InGamma0 f) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (ν : BnBNode n) :
    nodeDualVal f A lam h ν ≤ nodeRelaxVal f A lam h ν := by
  rw [nodeDualVal_def]
  exact iSup_le (nodeDualFunc_le_nodeRelaxVal hf A lam hh ν)

/-- Dual lower bound validity: when $f \in \Gamma_0(\mathbb{R}^m)$ and
$h \in \Gamma_0(\mathbb{R})$, $D^\nu(\mathbf{u}) \le p^\nu$ holds for every dual vector
$\mathbf{u} \in \mathbb{R}^m$. -/
theorem nodeDualFunc_le_nodeOptimalVal {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : InGamma0 f) (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h ν u ≤ nodeOptimalVal f A lam h ν :=
  (nodeDualFunc_le_nodeRelaxVal hf A lam hh ν u).trans (nodeRelaxVal_le_nodeOptimalVal f A lam h ν)

/-- Dual pruning test soundness: when $f \in \Gamma_0(\mathbb{R}^m)$ and
$h \in \Gamma_0(\mathbb{R})$, if $D^\nu(\mathbf{u}) > \bar{p}$ for an upper bound
$\bar{p} \ge p^\star$, then no global minimizer $\mathbf{x}^\star$ of `l0PrimalObj f A lam h`
belongs to $\mathcal{X}^\nu$. -/
theorem notMem_region_of_lt_nodeDualFunc {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {h : ℝ → EReal} {ν : BnBNode n}
    {u : EuclideanSpace ℝ (Fin m)} {pBar : EReal} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : InGamma0 f) (hh : InGamma0 h)
    (hUB : l0OptimalVal f A lam h ≤ pBar) (hlt : pBar < nodeDualFunc f A lam h ν u)
    (hmin : IsMinOn (l0PrimalObj f A lam h) Set.univ xStar) :
    xStar ∉ ν.region :=
  notMem_region_of_pruning_test hUB (nodeDualFunc_le_nodeOptimalVal hf A lam hh ν u) hlt hmin

/-- Factored negation formula $D^\nu(\mathbf{u}) = -(f^\star(-\mathbf{u}) +
(g^\nu)^\star(\mathbf{A}^\mathrm{T}\mathbf{u}))$ whenever $f$ is proper and $\mathrm{dom}(g^\nu)$
is nonempty. -/
theorem nodeDualFunc_eq_neg_add {f : EuclideanSpace ℝ (Fin m) → EReal} (hf : TauCeti.IsProper f)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n)
    (hg : ∃ x, nodeRegFunc lam h ν x ≠ ⊤) (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h ν u =
      -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u) +
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν)
          (Matrix.toEuclideanLin Aᵀ u)) := by
  obtain ⟨x₀, hx₀⟩ := hg
  have hf_bot := hf.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin m))) (-u)
  have hg_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n))) hx₀
    (Matrix.toEuclideanLin Aᵀ u)
  rw [nodeDualFunc_def, (EReal.neg_add (.inl hf_bot) (.inr hg_bot)).symm]

end RelaxationAndWeakDuality

end Papers.arxiv_2406_03504

end
