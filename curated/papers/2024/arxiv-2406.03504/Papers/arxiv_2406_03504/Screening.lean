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

/-!
# Dual Screening Pivots, Dual Link, and Test Propagation

Dual screening pivots $\Delta_0, \Delta_1$, direct-successor and general-successor dual-function
linking identities (Lemma 3, Eq. `(19)`, and Proposition 2), bounded-domain specialization,
unbounded-domain discrepancy counterexample, unconditional dual-objective monotonicity, and
propagation of pruning tests (Proposition 3) for Theo Guyard, Cédric Herzet, Clément Elvira, and
Ayşe-Nur Arslan, *"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems"*
(`arXiv:2406.03504v1`, Sections 3.1, 3.3, A.3, and A.4).

## Main declarations

* `Papers.arxiv_2406_03504.pivotZero`, `Papers.arxiv_2406_03504.pivotOne`:
  dual screening pivots $\Delta_0(v) = [h^\star(v) - \lambda]_+$ and
  $\Delta_1(v) = [\lambda - h^\star(v)]_+$ (`eq:pivot-zero`, `eq:pivot-one`).
* `Papers.arxiv_2406_03504.nodeDualFunc_eq_sub_sum`,
  `Papers.arxiv_2406_03504.nodeDualFunc_childOne_eq`,
  `Papers.arxiv_2406_03504.nodeDualFunc_childZero_eq`,
  `Papers.arxiv_2406_03504.nodeDualFunc_isDirectSuccessor_eq`:
  expanded node dual formula and direct-successor dual-link relation (Lemma 3,
  `lemma:dual-link direct successor`, and Eq. `(19)`, `eq:dual-function-direct`).
* `Papers.arxiv_2406_03504.nodeDualFunc_isSuccessor_eq`,
  `Papers.arxiv_2406_03504.nodeDualFunc_isSuccessor_eq_of_bdd_dom`,
  `Papers.arxiv_2406_03504.unrepaired_dual_link_counterexample`:
  general-successor dual-link formula (Proposition 2, `prop:dual-link`), bounded-domain
  unconditional form, and finite-vs-infinite discrepancy witness.
* `Papers.arxiv_2406_03504.nodeDualFunc_mono_of_isSuccessor`,
  `Papers.arxiv_2406_03504.nodeDualFunc_childZero_le_isSuccessor_childZero`,
  `Papers.arxiv_2406_03504.nodeDualFunc_childOne_le_isSuccessor_childOne`,
  `Papers.arxiv_2406_03504.lt_nodeDualFunc_childZero_of_isSuccessor`,
  `Papers.arxiv_2406_03504.lt_nodeDualFunc_childOne_of_isSuccessor`,
  `Papers.arxiv_2406_03504.propagation_tests_of_isSuccessor`:
  unconditional dual monotonicity and pruning-test propagation (Proposition 3,
  `prop:propagation-tests`).

## Source correspondence

Read against `sections/{screening,proofs,proofs_dual_link}.tex`
(`arXiv:2406.03504v1`):

* `\label{eq:pivot-zero}`, `\label{eq:pivot-one}` (`screening.tex:80–87`):
  `pivotZero`, `pivotOne`.
* `\label{lemma:dual-link direct successor}`, `\label{eq:dual-function-direct}`
  (`proofs_dual_link.tex:22–37`, `screening.tex:109–118`):
  `nodeDualFunc_childOne_eq`, `nodeDualFunc_childZero_eq`, `nodeDualFunc_isDirectSuccessor_eq`.
* `\label{prop:dual-link}`, `\label{eq:dual-function}` (`screening.tex:89–100`,
  `proofs_dual_link.tex:40–87`): `nodeDualFunc_isSuccessor_eq`,
  `nodeDualFunc_isSuccessor_eq_of_bdd_dom`, `unrepaired_dual_link_counterexample`.
* `\label{prop:propagation-tests}` (`screening.tex:177–189`, `proofs.tex:263–303`):
  `nodeDualFunc_mono_of_isSuccessor`, `nodeDualFunc_childZero_le_isSuccessor_childZero`,
  `nodeDualFunc_childOne_le_isSuccessor_childOne`, `lt_nodeDualFunc_childZero_of_isSuccessor`,
  `lt_nodeDualFunc_childOne_of_isSuccessor`, `propagation_tests_of_isSuccessor`.

## Formalization Notes

In `arXiv:2406.03504v1`, Lemma 3 (`lemma:dual-link direct successor`, `proofs_dual_link.tex:22–37`)
and Proposition 2 (`prop:dual-link`, `screening.tex:89–100`) state the additive dual-link formula
without ruling out $h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) = +\infty$ on newly
zero-fixed indices $i \in \mathcal{S}_0' \setminus \mathcal{S}_0$. Under extended-real arithmetic
($-\infty + (+\infty) = -\infty$), if $h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) = +\infty$,
then $D^\nu(\mathbf{u}) = -\infty$ and $\Delta_0(\langle \mathbf{a}_i, \mathbf{u} \rangle) =
+\infty$, so $D^\nu(\mathbf{u}) + \Delta_0(\langle \mathbf{a}_i, \mathbf{u} \rangle) = -\infty$,
whereas $D^{\nu_{0,i}}(\mathbf{u})$ can be finite (`unrepaired_dual_link_counterexample` for
$m = n = 1$, $f(\mathbf{z}) = \frac{1}{2}\|\mathbf{z}\|^2$, $h(t) = |t|$, $\lambda = 1$,
$\mathbf{A} = 1$, $\mathbf{u} = 2$). Requiring
$h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) \ne \top$ for
$i \in \mathcal{S}_0' \setminus \mathcal{S}_0$ restores exact equality, and holds automatically
for all $\mathbf{u}$ when $\mathrm{dom}(h)$ is bounded (`nodeDualFunc_isSuccessor_eq_of_bdd_dom`).
On `childOne`, the formula holds unconditionally without a finiteness guard.
-/

public section

noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### Private `EReal` helpers -/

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

private lemma ereal_coe_max (a b : ℝ) :
    max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  cases le_total a b with
  | inl h => simp [h]
  | inr h => simp [h]

private lemma ereal_sub_coe_add_coe {a b : EReal} {r : ℝ} (hb : b ≠ ⊥) :
    a - (b + (r : EReal)) + (r : EReal) = a - b := by
  induction a with
  | bot => simp [sub_eq_add_neg]
  | coe x =>
    induction b with
    | bot => exact absurd rfl hb
    | coe s => norm_cast; ring
    | top => simp
  | top =>
    induction b with
    | bot => exact absurd rfl hb
    | coe s => simp [← EReal.coe_add]
    | top => simp

private lemma ereal_pivot_step_one (a b c : EReal) (lam : ℝ) (hb : b ≠ ⊥) (hc : c ≠ ⊥) :
    a - (b + (c - (lam : EReal))) =
      a - (b + max 0 (c - (lam : EReal))) + max 0 ((lam : EReal) - c) := by
  induction c with
  | bot => exact absurd rfl hc
  | top =>
    rw [EReal.top_sub_coe, EReal.add_top_of_ne_bot hb, EReal.sub_top, max_eq_right le_top,
      EReal.add_top_of_ne_bot hb, EReal.sub_top, EReal.sub_top, max_eq_left bot_le, add_zero]
  | coe r =>
    set p₀ : ℝ := max 0 (r - lam)
    set p₁ : ℝ := max 0 (lam - r)
    have hdecomp : r - lam = p₀ - p₁ := by
      cases le_total r lam with
      | inl h => simp [p₀, p₁, h]
      | inr h => simp [p₀, p₁, h]
    have hmax0 : max (0 : EReal) ((r : EReal) - (lam : EReal)) = (p₀ : EReal) := by
      rw [← EReal.coe_sub, ← EReal.coe_zero, ereal_coe_max]
    have hmax1 : max (0 : EReal) ((lam : EReal) - (r : EReal)) = (p₁ : EReal) := by
      rw [← EReal.coe_sub, ← EReal.coe_zero, ereal_coe_max]
    rw [hmax0, hmax1, show (r : EReal) - (lam : EReal) = ((p₀ - p₁ : ℝ) : EReal) by
      rw [← EReal.coe_sub, hdecomp]]
    induction a with
    | bot => simp [sub_eq_add_neg]
    | coe x =>
      induction b with
      | bot => exact absurd rfl hb
      | coe s => norm_cast; ring
      | top => simp [-EReal.coe_sub]
    | top =>
      induction b with
      | bot => exact absurd rfl hb
      | coe s => simp [← EReal.coe_add, -EReal.coe_sub]
      | top => simp [-EReal.coe_sub]

end PrivateHelpers

/-! ### 1. Dual screening pivots $\Delta_0$ and $\Delta_1$ -/

section DualPivots

variable {n : ℕ}

/-- Zero-branch dual screening pivot $\Delta_0(v) = [h^\star(v) - \lambda]_+$. -/
def pivotZero (h : ℝ → EReal) (lam : ℝ) (v : ℝ) : EReal :=
  max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal))

/-- Defining formula of `pivotZero`. -/
theorem pivotZero_def (h : ℝ → EReal) (lam : ℝ) (v : ℝ) :
    pivotZero h lam v =
      max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)) := by rfl

/-- Nonnegativity of `pivotZero`. -/
theorem pivotZero_nonneg (h : ℝ → EReal) (lam : ℝ) (v : ℝ) :
    0 ≤ pivotZero h lam v := by
  rw [pivotZero_def]
  exact le_max_left _ _

/-- `pivotZero` never takes the value `⊥`. -/
theorem pivotZero_ne_bot (h : ℝ → EReal) (lam : ℝ) (v : ℝ) :
    pivotZero h lam v ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (pivotZero_nonneg h lam v)

/-- On free indices `i ∈ ν.sFree`, `nodeScalarDualReg lam h ν i v` equals `pivotZero h lam v`. -/
theorem nodeScalarDualReg_eq_pivotZero_of_mem_sFree (lam : ℝ) (h : ℝ → EReal)
    {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sFree) (v : ℝ) :
    nodeScalarDualReg lam h ν i v = pivotZero h lam v := by
  rw [nodeScalarDualReg_of_mem_sFree lam h hi, pivotZero_def]

/-- Nonzero-branch dual screening pivot $\Delta_1(v) = [\lambda - h^\star(v)]_+$. -/
def pivotOne (h : ℝ → EReal) (lam : ℝ) (v : ℝ) : EReal :=
  max 0 ((lam : EReal) - TauCeti.fenchelConjugate (innerₗ ℝ) h v)

/-- Defining formula of `pivotOne`. -/
theorem pivotOne_def (h : ℝ → EReal) (lam : ℝ) (v : ℝ) :
    pivotOne h lam v =
      max 0 ((lam : EReal) - TauCeti.fenchelConjugate (innerₗ ℝ) h v) := by rfl

/-- Nonnegativity of `pivotOne`. -/
theorem pivotOne_nonneg (h : ℝ → EReal) (lam : ℝ) (v : ℝ) :
    0 ≤ pivotOne h lam v := by
  rw [pivotOne_def]
  exact le_max_left _ _

/-- `pivotOne` never takes the value `⊥`. -/
theorem pivotOne_ne_bot (h : ℝ → EReal) (lam : ℝ) (v : ℝ) :
    pivotOne h lam v ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (pivotOne_nonneg h lam v)

private lemma fenchelConjugate_nonneg_of_zero {h : ℝ → EReal} (hh0 : h 0 = 0) (v : ℝ) :
    0 ≤ TauCeti.fenchelConjugate (innerₗ ℝ) h v := by
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h 0 v
  simpa [hh0] using hsub

private lemma fenchelConjugate_ne_bot_of_zero {h : ℝ → EReal} (hh0 : h 0 = 0) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (fenchelConjugate_nonneg_of_zero hh0 v)

end DualPivots

/-! ### 2. Expanded node dual formula and successor dual-link identities -/

section DualLink

variable {m n : ℕ}

/-- Expanded coordinate-sum representation of the node dual objective $D^\nu(\mathbf{u})$ when
`InGamma0 h`, `0` is an accumulation point of $\mathrm{dom}(h)$, and `h 0 = 0`. -/
theorem nodeDualFunc_eq_sub_sum (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h ν u =
      -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u) -
        ((∑ j ∈ ν.sOne,
            (TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A j, u⟫_ℝ - (lam : EReal))) +
          ∑ j ∈ ν.sFree, pivotZero h lam ⟪matrixCol A j, u⟫_ℝ) := by
  rw [nodeDualFunc_def, fenchelConjugate_nodeRegFunc lam hh hacc hh0 ν]
  have hpart :
      (∑ j : Fin n, nodeScalarDualReg lam h ν j (Matrix.toEuclideanLin Aᵀ u j)) =
        (∑ j ∈ ν.sZero, nodeScalarDualReg lam h ν j (Matrix.toEuclideanLin Aᵀ u j)) +
          (∑ j ∈ ν.sOne, nodeScalarDualReg lam h ν j (Matrix.toEuclideanLin Aᵀ u j)) +
          (∑ j ∈ ν.sFree, nodeScalarDualReg lam h ν j (Matrix.toEuclideanLin Aᵀ u j)) := by
    have h01f : Disjoint (ν.sZero ∪ ν.sOne) ν.sFree :=
      Finset.disjoint_union_left.mpr ⟨ν.disjoint_sZero_sFree, ν.disjoint_sOne_sFree⟩
    rw [← ν.union_eq_univ, Finset.sum_union h01f, Finset.sum_union ν.disjoint_sZero_sOne]
  have hz : (∑ j ∈ ν.sZero, nodeScalarDualReg lam h ν j (Matrix.toEuclideanLin Aᵀ u j)) = 0 :=
    Finset.sum_eq_zero fun _ hj ↦ nodeScalarDualReg_of_mem_sZero lam h hj _
  have h1 : (∑ j ∈ ν.sOne, nodeScalarDualReg lam h ν j (Matrix.toEuclideanLin Aᵀ u j)) =
      ∑ j ∈ ν.sOne,
        (TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A j, u⟫_ℝ - (lam : EReal)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [nodeScalarDualReg_of_mem_sOne lam h hj, toEuclideanLin_transpose_apply]
  have hf' : (∑ j ∈ ν.sFree, nodeScalarDualReg lam h ν j (Matrix.toEuclideanLin Aᵀ u j)) =
      ∑ j ∈ ν.sFree, pivotZero h lam ⟪matrixCol A j, u⟫_ℝ :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [nodeScalarDualReg_eq_pivotZero_of_mem_sFree lam h hj, toEuclideanLin_transpose_apply]
  rw [hpart, hz, zero_add, h1, hf']

private lemma sum_sOne_ne_bot {A : Matrix (Fin m) (Fin n) ℝ} (lam : ℝ) {h : ℝ → EReal}
    (hh0 : h 0 = 0) (s : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (∑ j ∈ s, (TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A j, u⟫_ℝ - (lam : EReal))) ≠
      ⊥ := by
  refine ereal_sum_ne_bot s fun j _ ↦ ?_
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact ereal_add_ne_bot (fenchelConjugate_ne_bot_of_zero hh0 _) (EReal.coe_ne_bot _)

private lemma sum_pivotZero_ne_bot {A : Matrix (Fin m) (Fin n) ℝ} (lam : ℝ) (h : ℝ → EReal)
    (s : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (∑ j ∈ s, pivotZero h lam ⟪matrixCol A j, u⟫_ℝ) ≠ ⊥ :=
  ereal_sum_ne_bot s fun _ _ ↦ pivotZero_ne_bot h lam _

/-- Direct-successor dual-link identity on the nonzero branch: when `InGamma0 h`, `0` is an
accumulation point of $\mathrm{dom}(h)$, and `h 0 = 0`, we have
$D^{\nu_{1,i}}(\mathbf{u}) = D^\nu(\mathbf{u}) +
\Delta_1(\langle \mathbf{a}_i, \mathbf{u} \rangle)$ unconditionally for every
$i \in \mathcal{S}_\bullet$ and $\mathbf{u} \in \mathbb{R}^m$ (including when
$h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) = \top$). -/
theorem nodeDualFunc_childOne_eq (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    (ν : BnBNode n) {i : Fin n} (hi : i ∈ ν.sFree) (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h (ν.childOne i hi) u =
      nodeDualFunc f A lam h ν u + pivotOne h lam ⟪matrixCol A i, u⟫_ℝ := by
  rw [nodeDualFunc_eq_sub_sum f A lam hh hacc hh0 (ν.childOne i hi) u,
    nodeDualFunc_eq_sub_sum f A lam hh hacc hh0 ν u, pivotOne_def]
  simp only [BnBNode.childOne_sOne, BnBNode.childOne_sFree, Finset.sdiff_singleton_eq_erase]
  have hi_not_sOne : i ∉ ν.sOne := ν.notMem_sOne_of_mem_sFree hi
  rw [Finset.union_singleton, Finset.sum_insert hi_not_sOne, ← Finset.add_sum_erase _ _ hi]
  set a := -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u)
  set B₁ := ∑ j ∈ ν.sOne,
    (TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A j, u⟫_ℝ - (lam : EReal))
  set B₀' := ∑ j ∈ ν.sFree.erase i, pivotZero h lam ⟪matrixCol A j, u⟫_ℝ
  set c := TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ
  have hB₁_bot : B₁ ≠ ⊥ := sum_sOne_ne_bot lam hh0 ν.sOne u
  have hB₀'_bot : B₀' ≠ ⊥ := sum_pivotZero_ne_bot lam h (ν.sFree.erase i) u
  have hc_bot : c ≠ ⊥ := fenchelConjugate_ne_bot_of_zero hh0 _
  have hassoc₁ : (c - (lam : EReal) + B₁) + B₀' = (B₁ + B₀') + (c - (lam : EReal)) := by ac_rfl
  have hassoc₂ : B₁ + (pivotZero h lam ⟪matrixCol A i, u⟫_ℝ + B₀') =
      (B₁ + B₀') + max 0 (c - (lam : EReal)) := by
    rw [pivotZero_def]; ac_rfl
  rw [hassoc₁, hassoc₂]
  exact ereal_pivot_step_one a (B₁ + B₀') c lam (ereal_add_ne_bot hB₁_bot hB₀'_bot) hc_bot

/-- Direct-successor dual-link identity on the zero branch: when `InGamma0 h`, `0` is an
accumulation point of $\mathrm{dom}(h)$, `h 0 = 0`, and
$h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) \ne \top$, we have
$D^{\nu_{0,i}}(\mathbf{u}) = D^\nu(\mathbf{u}) +
\Delta_0(\langle \mathbf{a}_i, \mathbf{u} \rangle)$. -/
theorem nodeDualFunc_childZero_eq (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    (ν : BnBNode n) {i : Fin n} (hi : i ∈ ν.sFree) (u : EuclideanSpace ℝ (Fin m))
    (hfin : TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ ≠ ⊤) :
    nodeDualFunc f A lam h (ν.childZero i hi) u =
      nodeDualFunc f A lam h ν u + pivotZero h lam ⟪matrixCol A i, u⟫_ℝ := by
  rw [nodeDualFunc_eq_sub_sum f A lam hh hacc hh0 (ν.childZero i hi) u,
    nodeDualFunc_eq_sub_sum f A lam hh hacc hh0 ν u]
  simp only [BnBNode.childZero_sOne, BnBNode.childZero_sFree, Finset.sdiff_singleton_eq_erase]
  rw [← Finset.add_sum_erase _ _ hi]
  set B₁ := ∑ j ∈ ν.sOne,
    (TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A j, u⟫_ℝ - (lam : EReal))
  set B₀' := ∑ j ∈ ν.sFree.erase i, pivotZero h lam ⟪matrixCol A j, u⟫_ℝ
  have hB₁_bot : B₁ ≠ ⊥ := sum_sOne_ne_bot lam hh0 ν.sOne u
  have hB₀'_bot : B₀' ≠ ⊥ := sum_pivotZero_ne_bot lam h (ν.sFree.erase i) u
  have hc_bot : TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ ≠ ⊥ :=
    fenchelConjugate_ne_bot_of_zero hh0 _
  set r : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ).toReal
  have hr : TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ = (r : EReal) :=
    (EReal.coe_toReal hfin hc_bot).symm
  have hp0 : pivotZero h lam ⟪matrixCol A i, u⟫_ℝ = ((max 0 (r - lam) : ℝ) : EReal) := by
    rw [pivotZero_def, hr, ← EReal.coe_sub, ← EReal.coe_zero, ereal_coe_max]
  rw [hp0, show B₁ + (((max 0 (r - lam) : ℝ) : EReal) + B₀') =
      (B₁ + B₀') + ((max 0 (r - lam) : ℝ) : EReal) by ac_rfl]
  exact (ereal_sub_coe_add_coe (ereal_add_ne_bot hB₁_bot hB₀'_bot)).symm

/-- Combined direct-successor dual-link identity expressing $D^{\nu'}(\mathbf{u})$ via
$\Delta_0(\langle \mathbf{a}_i, \mathbf{u} \rangle)$ when $i \in \mathcal{S}_0'$ and
$\Delta_1(\langle \mathbf{a}_i, \mathbf{u} \rangle)$ when $i \in \mathcal{S}_1'$. -/
theorem nodeDualFunc_isDirectSuccessor_eq (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {ν ν' : BnBNode n} (hdir : ν.IsDirectSuccessor ν')
    {i : Fin n} (hi : (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) = {i})
    (u : EuclideanSpace ℝ (Fin m))
    (hfin : i ∈ ν'.sZero →
      TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ ≠ ⊤) :
    nodeDualFunc f A lam h ν' u =
      nodeDualFunc f A lam h ν u +
        if i ∈ ν'.sZero then pivotZero h lam ⟪matrixCol A i, u⟫_ℝ
        else pivotOne h lam ⟪matrixCol A i, u⟫_ℝ := by
  obtain ⟨j, hj, rfl | rfl⟩ := (ν.isDirectSuccessor_iff_eq_childZero_or_childOne ν').mp hdir
  · have hji : j = i := Finset.singleton_injective (by
      simpa [BnBNode.childZero_sZero, BnBNode.childZero_sOne,
        ν.notMem_sZero_of_mem_sFree hj] using hi)
    subst hji
    have hj0 : j ∈ (ν.childZero j hj).sZero := by simp
    simp only [hj0, ↓reduceIte]
    exact nodeDualFunc_childZero_eq f A lam hh hacc hh0 ν hj u (hfin hj0)
  · have hji : j = i := Finset.singleton_injective (by
      simpa [BnBNode.childOne_sZero, BnBNode.childOne_sOne,
        ν.notMem_sOne_of_mem_sFree hj] using hi)
    subst hji
    have hj0 : j ∉ (ν.childOne j hj).sZero := by
      simpa [BnBNode.childOne_sZero] using ν.notMem_sZero_of_mem_sFree hj
    simp only [hj0, ↓reduceIte]
    exact nodeDualFunc_childOne_eq f A lam hh hacc hh0 ν hj u

private def parentLift (ν' : BnBNode n) (i₀ : Fin n) : BnBNode n where
  sZero := ν'.sZero.erase i₀
  sOne := ν'.sOne.erase i₀
  sFree := insert i₀ ν'.sFree
  disjoint_sZero_sOne :=
    ν'.disjoint_sZero_sOne.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  disjoint_sZero_sFree := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_erase _ _, ν'.disjoint_sZero_sFree.mono_left (Finset.erase_subset _ _)⟩
  disjoint_sOne_sFree := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_erase _ _, ν'.disjoint_sOne_sFree.mono_left (Finset.erase_subset _ _)⟩
  union_eq_univ := by
    ext j
    have hj := ν'.mem_sZero_or_mem_sOne_or_mem_sFree j
    by_cases hji : j = i₀ <;> simp_all

private lemma isSuccessor_parentLift {ν ν' : BnBNode n} (hsucc : ν.IsSuccessor ν')
    {i₀ : Fin n} (hi₀ : i₀ ∈ ν.sFree \ ν'.sFree) :
    ν.IsSuccessor (parentLift ν' i₀) := by
  have hi₀_free : i₀ ∈ ν.sFree := (Finset.mem_sdiff.mp hi₀).1
  have hs := BnBNode.isSuccessor_iff.mp hsucc
  refine BnBNode.isSuccessor_iff.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · exact Finset.mem_erase.mpr
      ⟨fun hji ↦ ν.notMem_sZero_of_mem_sFree hi₀_free (hji ▸ hj), hs.1 hj⟩
  · exact Finset.mem_erase.mpr
      ⟨fun hji ↦ ν.notMem_sOne_of_mem_sFree hi₀_free (hji ▸ hj), hs.2 hj⟩

private lemma nodeDualFunc_isSuccessor_eq_aux (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    (ν : BnBNode n) (u : EuclideanSpace ℝ (Fin m)) :
    ∀ (k : ℕ) (ν' : BnBNode n),
      ν.IsSuccessor ν' → (ν.sFree \ ν'.sFree).card = k →
      (∀ i ∈ ν'.sZero \ ν.sZero,
        TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ ≠ ⊤) →
      nodeDualFunc f A lam h ν' u =
        nodeDualFunc f A lam h ν u +
          (∑ i ∈ ν'.sZero \ ν.sZero, pivotZero h lam ⟪matrixCol A i, u⟫_ℝ) +
          (∑ i ∈ ν'.sOne \ ν.sOne, pivotOne h lam ⟪matrixCol A i, u⟫_ℝ) := by
  intro k
  induction k with
  | zero =>
    intro ν' hsucc hcard _
    have hsfree_eq : ν'.sFree = ν.sFree := Finset.Subset.antisymm hsucc.sFree_subset
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    have hs0_empty : ν'.sZero \ ν.sZero = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
      have hi_free : i ∈ ν'.sFree := hsfree_eq ▸ hsucc.sZero_sdiff_subset_sFree hi
      exact ν'.notMem_sZero_of_mem_sFree hi_free (Finset.mem_sdiff.mp hi).1
    have hs1_empty : ν'.sOne \ ν.sOne = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
      have hi_free : i ∈ ν'.sFree := hsfree_eq ▸ hsucc.sOne_sdiff_subset_sFree hi
      exact ν'.notMem_sOne_of_mem_sFree hi_free (Finset.mem_sdiff.mp hi).1
    have hs := BnBNode.isSuccessor_iff.mp hsucc
    have hν_eq : ν = ν' := BnBNode.ext_sZero_sOne
      (Finset.Subset.antisymm hs.1 (Finset.sdiff_eq_empty_iff_subset.mp hs0_empty))
      (Finset.Subset.antisymm hs.2 (Finset.sdiff_eq_empty_iff_subset.mp hs1_empty))
    subst hν_eq
    simp
  | succ k ih =>
    intro ν' hsucc hcard hfin
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    have hi₀_free : i₀ ∈ ν.sFree := (Finset.mem_sdiff.mp hi₀).1
    have hi₀_not_free' : i₀ ∉ ν'.sFree := (Finset.mem_sdiff.mp hi₀).2
    let μ := parentLift ν' i₀
    have hμ_succ : ν.IsSuccessor μ := isSuccessor_parentLift hsucc hi₀
    have hμ_card : (ν.sFree \ μ.sFree).card = k := by
      have hsdiff : ν.sFree \ μ.sFree = (ν.sFree \ ν'.sFree).erase i₀ := by
        ext j
        simp only [μ, parentLift, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hsdiff]
      exact Nat.succ.inj ((Finset.card_erase_add_one hi₀).trans hcard)
    have hμ_sZero_sub : μ.sZero \ ν.sZero ⊆ ν'.sZero \ ν.sZero :=
      Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) Finset.Subset.rfl
    have hih := ih μ hμ_succ hμ_card fun i hi ↦ hfin i (hμ_sZero_sub hi)
    have hi₀_mem_free_μ : i₀ ∈ μ.sFree := Finset.mem_insert_self i₀ ν'.sFree
    rcases ν'.mem_sZero_or_mem_sOne_or_mem_sFree i₀ with hi₀_0 | hi₀_1 | hi₀_f
    · have hν'_eq : ν' = μ.childZero i₀ hi₀_mem_free_μ := by
        refine BnBNode.ext_sZero_sOne ?_ ?_
        · ext j; simp [μ, parentLift, hi₀_0]
        · ext j
          simp only [μ, parentLift, BnBNode.childZero_sOne, Finset.mem_erase, ne_eq]
          exact ⟨fun hj ↦ ⟨fun hji ↦ ν'.notMem_sOne_of_mem_sZero hi₀_0 (hji ▸ hj), hj⟩,
            fun h ↦ h.2⟩
      have hi₀_sdiff : i₀ ∈ ν'.sZero \ ν.sZero :=
        Finset.mem_sdiff.mpr ⟨hi₀_0, ν.notMem_sZero_of_mem_sFree hi₀_free⟩
      have hs0_erase : (ν'.sZero \ ν.sZero).erase i₀ = μ.sZero \ ν.sZero := by
        ext j; simp only [μ, parentLift, Finset.mem_erase, Finset.mem_sdiff]; tauto
      have hs1_eq : ν'.sOne \ ν.sOne = μ.sOne \ ν.sOne := by
        ext j
        simp only [μ, parentLift, Finset.mem_sdiff, Finset.mem_erase, ne_eq]
        exact ⟨fun ⟨hj, hj1⟩ ↦ ⟨⟨fun hji ↦ ν'.notMem_sOne_of_mem_sZero hi₀_0 (hji ▸ hj), hj⟩,
          hj1⟩, fun ⟨⟨_, hj⟩, hj1⟩ ↦ ⟨hj, hj1⟩⟩
      have hstep : nodeDualFunc f A lam h ν' u =
          nodeDualFunc f A lam h μ u + pivotZero h lam ⟪matrixCol A i₀, u⟫_ℝ := by
        rw [hν'_eq]
        exact nodeDualFunc_childZero_eq f A lam hh hacc hh0 μ hi₀_mem_free_μ u
          (hfin i₀ hi₀_sdiff)
      rw [hstep, hih, hs1_eq, ← Finset.add_sum_erase _ _ hi₀_sdiff, hs0_erase]
      ac_rfl
    · have hν'_eq : ν' = μ.childOne i₀ hi₀_mem_free_μ := by
        refine BnBNode.ext_sZero_sOne ?_ ?_
        · ext j
          simp only [μ, parentLift, BnBNode.childOne_sZero, Finset.mem_erase, ne_eq]
          exact ⟨fun hj ↦ ⟨fun hji ↦ ν'.notMem_sZero_of_mem_sOne hi₀_1 (hji ▸ hj), hj⟩,
            fun h ↦ h.2⟩
        · ext j; simp [μ, parentLift, hi₀_1]
      have hi₀_sdiff : i₀ ∈ ν'.sOne \ ν.sOne :=
        Finset.mem_sdiff.mpr ⟨hi₀_1, ν.notMem_sOne_of_mem_sFree hi₀_free⟩
      have hs0_eq : ν'.sZero \ ν.sZero = μ.sZero \ ν.sZero := by
        ext j
        simp only [μ, parentLift, Finset.mem_sdiff, Finset.mem_erase, ne_eq]
        exact ⟨fun ⟨hj, hj0⟩ ↦ ⟨⟨fun hji ↦ ν'.notMem_sZero_of_mem_sOne hi₀_1 (hji ▸ hj), hj⟩,
          hj0⟩, fun ⟨⟨_, hj⟩, hj0⟩ ↦ ⟨hj, hj0⟩⟩
      have hs1_erase : (ν'.sOne \ ν.sOne).erase i₀ = μ.sOne \ ν.sOne := by
        ext j; simp only [μ, parentLift, Finset.mem_erase, Finset.mem_sdiff]; tauto
      have hstep : nodeDualFunc f A lam h ν' u =
          nodeDualFunc f A lam h μ u + pivotOne h lam ⟪matrixCol A i₀, u⟫_ℝ := by
        rw [hν'_eq]
        exact nodeDualFunc_childOne_eq f A lam hh hacc hh0 μ hi₀_mem_free_μ u
      rw [hstep, hih, hs0_eq, ← Finset.add_sum_erase _ _ hi₀_sdiff, hs1_erase]
      ac_rfl
    · exact absurd hi₀_f hi₀_not_free'

/-- Additive pivot formula for dual node evaluations along any successor $\nu'$ of $\nu$: when
$h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point of $\mathrm{dom}(h)$, $h(0) = 0$, and
$h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) \ne \top$ on newly zero-fixed indices
$i \in \mathcal{S}_0' \setminus \mathcal{S}_0$,
$$D^{\nu'}(\mathbf{u}) = D^\nu(\mathbf{u})
  + \sum_{i \in \mathcal{S}_0' \setminus \mathcal{S}_0}
    \Delta_0(\langle \mathbf{a}_i, \mathbf{u} \rangle)
  + \sum_{i \in \mathcal{S}_1' \setminus \mathcal{S}_1}
    \Delta_1(\langle \mathbf{a}_i, \mathbf{u} \rangle).$$ -/
theorem nodeDualFunc_isSuccessor_eq (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    {ν ν' : BnBNode n} (hsucc : ν.IsSuccessor ν') (u : EuclideanSpace ℝ (Fin m))
    (hfin : ∀ i ∈ ν'.sZero \ ν.sZero,
      TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A i, u⟫_ℝ ≠ ⊤) :
    nodeDualFunc f A lam h ν' u =
      nodeDualFunc f A lam h ν u +
        (∑ i ∈ ν'.sZero \ ν.sZero, pivotZero h lam ⟪matrixCol A i, u⟫_ℝ) +
        (∑ i ∈ ν'.sOne \ ν.sOne, pivotOne h lam ⟪matrixCol A i, u⟫_ℝ) :=
  nodeDualFunc_isSuccessor_eq_aux f A lam hh hacc hh0 ν u (ν.sFree \ ν'.sFree).card ν'
    hsucc rfl hfin

/-- When $\mathrm{dom}(h)$ is bounded and $h \in \Gamma_0(\mathbb{R})$, $h^\star(v) \ne \top$ for
all $v \in \mathbb{R}$. -/
theorem fenchelConjugate_ne_top_of_bdd_dom {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h) (hbdd : ∃ M : ℝ, ∀ t : ℝ, h t ≠ ⊤ → |t| ≤ M)
    (v : ℝ) : TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  have hh_conj := hh.fenchelConjugate
  obtain ⟨v₀, hv₀⟩ := hh_conj.exists_ne_top
  set c : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ) h v₀).toReal
  have hc : TauCeti.fenchelConjugate (innerₗ ℝ) h v₀ = (c : EReal) :=
    (EReal.coe_toReal hv₀ (hh_conj.ne_bot v₀)).symm
  have hle : TauCeti.fenchelConjugate (innerₗ ℝ) h v ≤
      ((M * |v| + M * |v₀| + c : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun t ↦ ?_
    rcases eq_or_ne (h t) ⊤ with ht_top | ht_dom
    · rw [ht_top, EReal.sub_top]
      exact bot_le
    · have ht_abs : |t| ≤ M := hM t ht_dom
      have hminor : ((t * v₀ - c : ℝ) : EReal) ≤ h t := by
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h t v₀
        rw [innerₗ_apply_apply, hc, EReal.coe_sub_le_comm, ← EReal.coe_sub] at hsub
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hsub
      set s : ℝ := (h t).toReal
      have hs : h t = (s : EReal) := (EReal.coe_toReal ht_dom (hh.ne_bot t)).symm
      rw [hs, EReal.coe_le_coe_iff] at hminor
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, hs, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have htv : v * t ≤ M * |v| := (le_abs_self (v * t)).trans
        (by rw [abs_mul, mul_comm |v|]; exact mul_le_mul_of_nonneg_right ht_abs (abs_nonneg v))
      have htv0 : -M * |v₀| ≤ t * v₀ := by
        have h1 : |t * v₀| ≤ M * |v₀| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht_abs (abs_nonneg v₀)
        linarith [neg_abs_le (t * v₀)]
      linarith
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Bounded-domain specialization of `nodeDualFunc_isSuccessor_eq`: if $\mathrm{dom}(h)$ is
bounded, the additive dual-link identity holds unconditionally for every
$\mathbf{u} \in \mathbb{R}^m$ with no conjugate-finiteness guard. -/
theorem nodeDualFunc_isSuccessor_eq_of_bdd_dom (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {h : ℝ → EReal}
    (hh : VariationalAnalysis.InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, h t ≠ ⊤ → |t| ≤ M)
    {ν ν' : BnBNode n} (hsucc : ν.IsSuccessor ν') (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h ν' u =
      nodeDualFunc f A lam h ν u +
        (∑ i ∈ ν'.sZero \ ν.sZero, pivotZero h lam ⟪matrixCol A i, u⟫_ℝ) +
        (∑ i ∈ ν'.sOne \ ν.sOne, pivotOne h lam ⟪matrixCol A i, u⟫_ℝ) :=
  nodeDualFunc_isSuccessor_eq f A lam hh hacc hh0 hsucc u fun _ _ ↦
    fenchelConjugate_ne_top_of_bdd_dom hh hbdd _

/-- Counterexample to the unguarded dual-link identity: for $m = n = 1$,
$f(\mathbf{z}) = \frac{1}{2}\|\mathbf{z}\|^2$, $h(t) = |t|$, $\lambda = 1 > 0$,
$\mathbf{A} = (1)$, $\nu = \nu_0$, $\nu' = \nu_{0,0}$, and $\mathbf{u} = (2)$, both $f$ and $h$
belong to $\Gamma_0$, $0$ is an accumulation point of $\mathrm{dom}(h)$, and $h(0) = 0$, yet
$D^{\nu'}(\mathbf{u}) = -2 \ne \perp = D^\nu(\mathbf{u}) +
\Delta_0(\langle \mathbf{a}_0, \mathbf{u} \rangle)$. -/
theorem unrepaired_dual_link_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal) (A : Matrix (Fin 1) (Fin 1) ℝ) (lam : ℝ)
      (h : ℝ → EReal) (ν ν' : BnBNode 1) (u : EuclideanSpace ℝ (Fin 1)),
      VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 h ∧
        AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}) ∧ h 0 = 0 ∧ 0 < lam ∧
        ν.IsDirectSuccessor ν' ∧ (∃ hi : 0 ∈ ν.sFree, ν' = ν.childZero 0 hi) ∧
        nodeDualFunc f A lam h ν' u = (-2 : EReal) ∧ nodeDualFunc f A lam h ν u = ⊥ ∧
        pivotZero h lam ⟪matrixCol A 0, u⟫_ℝ = ⊤ ∧
        nodeDualFunc f A lam h ν' u ≠
          nodeDualFunc f A lam h ν u + pivotZero h lam ⟪matrixCol A 0, u⟫_ℝ := by
  let f : EuclideanSpace ℝ (Fin 1) → EReal := VariationalAnalysis.halfNormSq
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let lam : ℝ := 1
  let h : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
  let ν : BnBNode 1 := BnBNode.root 1
  have hi : (0 : Fin 1) ∈ ν.sFree := by simp [ν]
  let ν' : BnBNode 1 := ν.childZero 0 hi
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 2)
  have hf_g0 : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_halfNormSq
  have hh_g0 : VariationalAnalysis.InGamma0 h := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous, ?_⟩
    intro ⟨t₁, r₁⟩ h₁ ⟨t₂, r₂⟩ h₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h,
      EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    calc |a * t₁ + b * t₂| ≤ |a * t₁| + |b * t₂| := abs_add_le _ _
      _ = a * |t₁| + b * |t₂| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r₁ + b * r₂ := by nlinarith
  have hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}) := by
    rw [accPt_iff_nhds]; intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, ⟨hball ?_, by simp [h]⟩, (half_pos hε).ne'⟩
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, Nat.abs_ofNat, abs_of_pos hε]
    linarith
  have hh0 : h 0 = 0 := by simp [h]
  have hf_conj : -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) f (-u) =
      (-2 : EReal) := by
    rw [VariationalAnalysis.fenchelConjugate_halfNormSq, VariationalAnalysis.halfNormSq_neg,
      VariationalAnalysis.halfNormSq_apply]
    have hnorm : ‖u‖ ^ 2 = 4 := by rw [PiLp.norm_sq_eq_of_L2]; simp [u]; norm_num
    rw [hnorm]; norm_num; rfl
  have hinner : ⟪matrixCol A 0, u⟫_ℝ = 2 := by
    rw [PiLp.inner_apply]; simp [A, u, matrixCol_apply]
  have hh_conj_top : TauCeti.fenchelConjugate (innerₗ ℝ) h ⟪matrixCol A 0, u⟫_ℝ = ⊤ := by
    rw [hinner, TauCeti.fenchelConjugate_apply]
    refine top_le_iff.mp (le_iSup_iff.mpr fun b hb ↦ ?_)
    induction b with
    | bot =>
      have h0 := hb 0
      simp only [h, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_zero, abs_zero,
        EReal.coe_zero, sub_zero, le_bot_iff] at h0
      exact absurd h0 EReal.zero_ne_bot
    | top => exact le_rfl
    | coe r =>
      have hmem := hb (max r 0 + 1)
      have hpos : 0 ≤ max r 0 + 1 := by linarith [le_max_right r 0]
      simp only [h, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, abs_of_nonneg hpos,
        ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmem
      linarith [le_max_left r 0]
  have hpivot_top : pivotZero h lam ⟪matrixCol A 0, u⟫_ℝ = ⊤ := by
    rw [pivotZero_def, hh_conj_top, EReal.top_sub_coe, max_eq_right le_top]
  have hdual_ν' : nodeDualFunc f A lam h ν' u = (-2 : EReal) := by
    rw [nodeDualFunc_eq_sub_sum f A lam hh_g0 hacc hh0 ν' u, hf_conj]; simp [ν', ν]
  have hdual_ν : nodeDualFunc f A lam h ν u = ⊥ := by
    rw [nodeDualFunc_eq_sub_sum f A lam hh_g0 hacc hh0 ν u, hf_conj]; simp [ν, hpivot_top]
  refine ⟨f, A, lam, h, ν, ν', u, hf_g0, hh_g0, hacc, hh0, one_pos,
    ν.isDirectSuccessor_childZero 0 hi, ⟨hi, rfl⟩, hdual_ν', hdual_ν, hpivot_top, ?_⟩
  rw [hdual_ν', hdual_ν, hpivot_top, EReal.bot_add]
  exact EReal.coe_ne_bot (-2)

end DualLink

/-! ### 3. Unconditional dual monotonicity and pruning-test propagation (Proposition 3) -/

section PropagationTests

variable {m n : ℕ}

/-- Unconditional dual monotonicity: for any successor $\nu'$ of $\nu$ and any
$\mathbf{u} \in \mathbb{R}^m$, $D^\nu(\mathbf{u}) \le D^{\nu'}(\mathbf{u})$ with no extra
assumptions. -/
theorem nodeDualFunc_mono_of_isSuccessor (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h ν u ≤ nodeDualFunc f A lam h ν' u := by
  rw [nodeDualFunc_def, nodeDualFunc_def, sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add le_rfl (EReal.neg_le_neg_iff.mpr ?_)
  exact TauCeti.fenchelConjugate_antitone _ (nodeRegFunc_mono_of_isSuccessor lam h hsucc) _

/-- Zero-branch dual monotonicity on shared free indices: for any successor $\nu'$ of $\nu$ and
$i \in \mathcal{S}_\bullet'$, $D^{\nu_{0,i}}(\mathbf{u}) \le D^{\nu'_{0,i}}(\mathbf{u})$. -/
theorem nodeDualFunc_childZero_le_isSuccessor_childZero (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') {i : Fin n} (hi' : i ∈ ν'.sFree)
    (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h (ν.childZero i (hsucc.sFree_subset hi')) u ≤
      nodeDualFunc f A lam h (ν'.childZero i hi') u :=
  nodeDualFunc_mono_of_isSuccessor f A lam h (hsucc.childZero hi') u

/-- Nonzero-branch dual monotonicity on shared free indices: for any successor $\nu'$ of $\nu$ and
$i \in \mathcal{S}_\bullet'$, $D^{\nu_{1,i}}(\mathbf{u}) \le D^{\nu'_{1,i}}(\mathbf{u})$. -/
theorem nodeDualFunc_childOne_le_isSuccessor_childOne (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') {i : Fin n} (hi' : i ∈ ν'.sFree)
    (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualFunc f A lam h (ν.childOne i (hsucc.sFree_subset hi')) u ≤
      nodeDualFunc f A lam h (ν'.childOne i hi') u :=
  nodeDualFunc_mono_of_isSuccessor f A lam h (hsucc.childOne hi') u

/-- Zero-branch dual pruning test propagation: if $D^{\nu_{0,i}}(\mathbf{u}) > \bar{p}$ for
$i \in \mathcal{S}_\bullet'$, then $D^{\nu'_{0,i}}(\mathbf{u}) > \bar{p}$ for every successor
$\nu'$ of $\nu$. -/
theorem lt_nodeDualFunc_childZero_of_isSuccessor {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {h : ℝ → EReal} {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') {i : Fin n} (hi' : i ∈ ν'.sFree)
    {u : EuclideanSpace ℝ (Fin m)} {pBar : EReal}
    (hlt : pBar < nodeDualFunc f A lam h (ν.childZero i (hsucc.sFree_subset hi')) u) :
    pBar < nodeDualFunc f A lam h (ν'.childZero i hi') u :=
  hlt.trans_le (nodeDualFunc_childZero_le_isSuccessor_childZero f A lam h hsucc hi' u)

/-- Nonzero-branch dual pruning test propagation: if $D^{\nu_{1,i}}(\mathbf{u}) > \bar{p}$ for
$i \in \mathcal{S}_\bullet'$, then $D^{\nu'_{1,i}}(\mathbf{u}) > \bar{p}$ for every successor
$\nu'$ of $\nu$. -/
theorem lt_nodeDualFunc_childOne_of_isSuccessor {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {h : ℝ → EReal} {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') {i : Fin n} (hi' : i ∈ ν'.sFree)
    {u : EuclideanSpace ℝ (Fin m)} {pBar : EReal}
    (hlt : pBar < nodeDualFunc f A lam h (ν.childOne i (hsucc.sFree_subset hi')) u) :
    pBar < nodeDualFunc f A lam h (ν'.childOne i hi') u :=
  hlt.trans_le (nodeDualFunc_childOne_le_isSuccessor_childOne f A lam h hsucc hi' u)

/-- Simultaneous zero- and nonzero-branch dual pruning test propagation from node $\nu$ to any
successor $\nu'$ on every shared free index $i \in \mathcal{S}_\bullet'$. -/
theorem propagation_tests_of_isSuccessor {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {h : ℝ → EReal} {ν ν' : BnBNode n}
    (hsucc : ν.IsSuccessor ν') {i : Fin n} (hi' : i ∈ ν'.sFree)
    {u : EuclideanSpace ℝ (Fin m)} {pBar : EReal} :
    (pBar < nodeDualFunc f A lam h (ν.childZero i (hsucc.sFree_subset hi')) u →
      pBar < nodeDualFunc f A lam h (ν'.childZero i hi') u) ∧
    (pBar < nodeDualFunc f A lam h (ν.childOne i (hsucc.sFree_subset hi')) u →
      pBar < nodeDualFunc f A lam h (ν'.childOne i hi') u) :=
  ⟨lt_nodeDualFunc_childZero_of_isSuccessor hsucc hi',
    lt_nodeDualFunc_childOne_of_isSuccessor hsucc hi'⟩

end PropagationTests

end Papers.arxiv_2406_03504

end
