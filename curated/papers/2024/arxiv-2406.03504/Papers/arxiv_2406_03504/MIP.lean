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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2406_03504.LossPenalties

/-!
# Mixed-Integer Programming Formulations

Mixed-integer programming (MIP) reformulations of the Section 4 synthetic and real-world
$\ell_0$-regularized problems from Appendix B.1 of Theo Guyard, Cédric Herzet, Clément Elvira,
and Ayşe-Nur Arslan, *"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
Problems"* (`arXiv:2406.03504v1`), using `Optimization.IsBinary` for binary indicators
$\mathbf{z} \in \{0, 1\}^n$.

## Main declarations

* `Papers.arxiv_2406_03504.l0RegFunc_boxPenalty_eq_mip_iInf`,
  `Papers.arxiv_2406_03504.l0RegFunc_boxL1Penalty_eq_mip_iInf`,
  `Papers.arxiv_2406_03504.l0RegFunc_boxL2Penalty_eq_mip_iInf`,
  `Papers.arxiv_2406_03504.logisticLoss_eq_mip_iInf`,
  `Papers.arxiv_2406_03504.squaredHingeLoss_eq_mip_iInf`:
  compositional epigraph MIP characterizations for each penalty and non-quadratic loss.
* `Papers.arxiv_2406_03504.mipBoxOptimalVal`,
  `Papers.arxiv_2406_03504.mipBoxOptimalVal_eq_l0OptimalVal`:
  synthetic big-$M$ MIP equivalence with `l0OptimalVal`.
* `Papers.arxiv_2406_03504.mipLeastSquaresBoxL1Val`, `...BoxL2Val`,
  `Papers.arxiv_2406_03504.mipLogisticBoxL1Val`, `...BoxL2Val`,
  `Papers.arxiv_2406_03504.mipSquaredHingeBoxL1Val`, `...BoxL2Val` and `*_eq`:
  repaired MIP formulations for all six real-world problem classes.
* `Papers.arxiv_2406_03504.unrepairedMipLeastSquaresBoxL2_eq_bot`,
  `Papers.arxiv_2406_03504.unrepairedLogisticEpigraph_eq_neg_and_ne`:
  counterexample witnesses for formulation discrepancies in `\label{table:mip}`.

## Source correspondence

Read against `sections/supp_numerics.tex` (`arXiv:2406.03504v1`):
`\label{sec:supp_numerics:mip}` (`supp_numerics.tex:12–20`) and `\label{table:mip}`
(`supp_numerics.tex:25–129`).

## Formalization Notes

In `arXiv:2406.03504v1`, `\label{table:mip}` (`supp_numerics.tex:25–129`) has three
formulation discrepancies repaired below: (1) `x_i^2 <= s_i z_i` omits `0 <= s_i`
(`supp_numerics.tex:50, 84, 116`, witnessed by `unrepairedMipLeastSquaresBoxL2_eq_bot`);
(2) the logistic epigraph prints `+ y_j (A x)_j` rather than `- y_j (A x)_j`
(`supp_numerics.tex:65, 82`, witnessed by `unrepairedLogisticEpigraph_eq_neg_and_ne`; the
positivity condition `0 < v_j, 0 < w_j` is the standard real-logarithm domain convention made
explicit in Lean); (3) the squared-hinge auxiliary `w` is typed in `ℝ^n` rather than `ℝ^m`
(`supp_numerics.tex:105, 120`).
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### 1. Compositional big-$M$ and epigraph MIP characterizations -/

section CompositionalMIP

private lemma abs_le_of_binary_bigM {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, Optimization.IsBinary (z i)) {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hxz : ∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i)
    (i : Fin n) : |x i| ≤ M := by
  have hlo := (hxz i).1; have hhi := (hxz i).2
  rcases (Optimization.isBinary_iff _).mp (hz i) with h0 | h1
  · rw [h0, mul_zero] at hlo hhi
    simpa [le_antisymm hhi hlo] using hM
  · rw [h1, mul_one] at hlo hhi
    exact abs_le.mpr ⟨hlo, hhi⟩

private lemma l0Norm_le_sum_of_binary_bigM {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, Optimization.IsBinary (z i)) {M : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hxz : ∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i) :
    (EuclideanSpace.l0Norm x : ℝ) ≤ ∑ i : Fin n, z i := by
  classical
  have hcard : (EuclideanSpace.l0Norm x : ℝ) = ∑ i : Fin n, (if x i = 0 then (0 : ℝ) else 1) := by
    rw [EuclideanSpace.l0Norm_def, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hxi : x i = 0
  · rcases (Optimization.isBinary_iff _).mp (hz i) with h0 | h1
    · simp [hxi, h0]
    · simp [hxi, h1]
  · rcases (Optimization.isBinary_iff _).mp (hz i) with h0 | h1
    · have hlo := (hxz i).1; have hhi := (hxz i).2
      rw [h0, mul_zero] at hlo hhi
      exact absurd (le_antisymm hhi hlo) hxi
    · simp [hxi, h1]

private lemma supportIndicator_spec {n : ℕ} {M : ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin n, |x i| ≤ M) :
    let z : Fin n → ℝ := fun i ↦ if x i = 0 then 0 else 1
    (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      (∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i) ∧
      ∑ i : Fin n, z i = (EuclideanSpace.l0Norm x : ℝ) := by
  classical
  intro z
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · by_cases hxi : x i = 0 <;> simp [z, hxi]
  · by_cases hxi : x i = 0
    · simp [z, hxi]
    · have hbd := abs_le.mp (hx i)
      simp only [z, hxi, ↓reduceIte, mul_one]
      exact ⟨hbd.1, hbd.2⟩
  · rw [EuclideanSpace.l0Norm_def, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ∑ i ∈ s, ((r i : ℝ) : EReal) = ((∑ i ∈ s, r i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt, ih, EReal.coe_add]

private lemma sum_top_of_exists_eq_top {n : ℕ} {φ : Fin n → EReal}
    (hbot : ∀ i : Fin n, φ i ≠ ⊥) {i₀ : Fin n} (htop : φ i₀ = ⊤) :
    ∑ i : Fin n, φ i = ⊤ := by
  have hrest : (∑ i ∈ Finset.univ.erase i₀, φ i) ≠ ⊥ :=
    Finset.sum_induction φ (fun z ↦ z ≠ ⊥)
      (fun _ _ ha hb ↦ by simp [EReal.add_eq_bot_iff, ha, hb])
      EReal.zero_ne_bot (fun i _ ↦ hbot i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), htop, EReal.top_add_of_ne_bot hrest]

private lemma prop_iInf₃_add_prop_iInf₂ {α₁ α₂ α₃ β₁ β₂ : Type*} {P : α₁ → α₂ → α₃ → Prop}
    {Q : β₁ → β₂ → Prop} {F : α₁ → α₂ → α₃ → ℝ} {G : β₁ → β₂ → ℝ} {r : ℝ}
    (hF : (⨅ (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (_ : P a₁ a₂ a₃), (F a₁ a₂ a₃ : EReal)) =
      (r : EReal)) :
    (⨅ (b₁ : β₁) (b₂ : β₂) (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (_ : P a₁ a₂ a₃ ∧ Q b₁ b₂),
        ((F a₁ a₂ a₃ + G b₁ b₂ : ℝ) : EReal)) =
      (r : EReal) + (⨅ (b₁ : β₁) (b₂ : β₂) (_ : Q b₁ b₂), (G b₁ b₂ : EReal)) := by
  refine le_antisymm ?_ ?_
  · refine EReal.le_add_of_forall_gt (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r))
      fun a' ha' b' hb' ↦ ?_
    rw [← hF] at ha'
    obtain ⟨a₁, ha₁⟩ := iInf_lt_iff.mp ha'; obtain ⟨a₂, ha₂⟩ := iInf_lt_iff.mp ha₁
    obtain ⟨a₃, ha₃⟩ := iInf_lt_iff.mp ha₂; obtain ⟨hp, hfa⟩ := iInf_lt_iff.mp ha₃
    obtain ⟨b₁, hb₁⟩ := iInf_lt_iff.mp hb'; obtain ⟨b₂, hb₂⟩ := iInf_lt_iff.mp hb₁
    obtain ⟨hq, hgb⟩ := iInf_lt_iff.mp hb₂
    refine iInf_le_of_le b₁ (iInf_le_of_le b₂ (iInf_le_of_le a₁
      (iInf_le_of_le a₂ (iInf_le_of_le a₃ (iInf_le_of_le ⟨hp, hq⟩ ?_)))))
    rw [EReal.coe_add]
    exact add_le_add hfa.le hgb.le
  · refine le_iInf fun b₁ ↦ le_iInf fun b₂ ↦ le_iInf fun a₁ ↦ le_iInf fun a₂ ↦
      le_iInf fun a₃ ↦ le_iInf fun ⟨hp, hq⟩ ↦ ?_
    rw [EReal.coe_add, ← hF]
    exact add_le_add (iInf_le_of_le a₁ (iInf_le_of_le a₂ (iInf_le_of_le a₃ (iInf_le _ hp))))
      (iInf_le_of_le b₁ (iInf_le_of_le b₂ (iInf_le _ hq)))

private lemma prop_iInf_add_prop_iInf₂ {α β₁ β₂ : Type*} {P : α → Prop} {Q : β₁ → β₂ → Prop}
    {F : α → ℝ} {G : β₁ → β₂ → ℝ} {r : ℝ}
    (hF : (⨅ (a : α) (_ : P a), (F a : EReal)) = (r : EReal)) :
    (⨅ (b₁ : β₁) (b₂ : β₂) (a : α) (_ : P a ∧ Q b₁ b₂), ((F a + G b₁ b₂ : ℝ) : EReal)) =
      (r : EReal) + (⨅ (b₁ : β₁) (b₂ : β₂) (_ : Q b₁ b₂), (G b₁ b₂ : EReal)) := by
  have hF' : (⨅ (a : α) (_ : Unit) (_ : Unit) (_ : P a), (F a : EReal)) = (r : EReal) := by
    simpa [iInf_unique] using hF
  simpa [iInf_unique] using prop_iInf₃_add_prop_iInf₂ (Q := Q) (G := G) hF'

private lemma coe_add_prop_iInf₂ {β₁ β₂ : Type*} (r : ℝ) (Q : β₁ → β₂ → Prop)
    (G : β₁ → β₂ → ℝ) :
    (r : EReal) + (⨅ (b₁ : β₁) (b₂ : β₂) (_ : Q b₁ b₂), (G b₁ b₂ : EReal)) =
      ⨅ (b₁ : β₁) (b₂ : β₂) (_ : Q b₁ b₂), ((r + G b₁ b₂ : ℝ) : EReal) := by
  have hF : (⨅ (_ : Unit) (_ : True), (r : EReal)) = (r : EReal) := by simp
  simpa [iInf_unique] using (prop_iInf_add_prop_iInf₂ (Q := Q) (G := G) hF).symm

private lemma coe_add_prop_iInf {β : Type*} (r : ℝ) (Q : β → Prop) (G : β → ℝ) :
    (r : EReal) + (⨅ (b : β) (_ : Q b), (G b : EReal)) =
      ⨅ (b : β) (_ : Q b), ((r + G b : ℝ) : EReal) := by
  simpa [iInf_unique] using
    coe_add_prop_iInf₂ r (fun (b : β) (_ : Unit) ↦ Q b) (fun b _ ↦ G b)

/-- Mixed-integer characterization of `l0RegFunc lam (boxPenalty M) x` via binary big-$M$
constraints $-\mathbf{M}\mathbf{z} \le \mathbf{x} \le \mathbf{M}\mathbf{z}$. -/
theorem l0RegFunc_boxPenalty_eq_mip_iInf {n : ℕ} {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ (z : Fin n → ℝ)
        (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i),
      ((lam * ∑ i : Fin n, z i : ℝ) : EReal)) =
      l0RegFunc lam (boxPenalty M) x := by
  by_cases hx : ∀ i : Fin n, |x i| ≤ M
  · have hrhs : l0RegFunc lam (boxPenalty M) x =
        ((lam * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) := by
      rw [l0RegFunc_def, Finset.sum_eq_zero fun i _ ↦ boxPenalty_of_abs_le (hx i), add_zero]
    rw [hrhs]
    refine le_antisymm ?_ ?_
    · obtain ⟨hz, hxz, hsum⟩ := supportIndicator_spec x hx
      refine iInf_le_of_le (fun i ↦ if x i = 0 then 0 else 1) (iInf_le_of_le ⟨hz, hxz⟩ ?_)
      rw [hsum]
    · refine le_iInf fun z ↦ le_iInf fun ⟨hz, hxz⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
      exact mul_le_mul_of_nonneg_left (l0Norm_le_sum_of_binary_bigM hz hxz) hlam
  · push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    rw [iInf_eq_top.mpr fun z ↦ iInf_eq_top.mpr fun ⟨hz, hxz⟩ ↦
        absurd (abs_le_of_binary_bigM hz hM hxz i₀) (not_le_of_gt hi₀),
      l0RegFunc_def, sum_top_of_exists_eq_top (fun i ↦ boxPenalty_ne_bot M (x i))
        (boxPenalty_of_lt_abs hi₀), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Mixed-integer characterization of `l0RegFunc lam (boxL1Penalty alpha M) x` via linear
epigraph and big-$M$ constraints. -/
theorem l0RegFunc_boxL1Penalty_eq_mip_iInf {n : ℕ} {lam alpha M : ℝ}
    (hlam : 0 ≤ lam) (halpha : 0 ≤ alpha) (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
      ((lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)) =
      l0RegFunc lam (boxL1Penalty alpha M) x := by
  by_cases hx : ∀ i : Fin n, |x i| ≤ M
  · have hrhs : l0RegFunc lam (boxL1Penalty alpha M) x =
        ((lam * (EuclideanSpace.l0Norm x : ℝ) + alpha * ∑ i : Fin n, |x i| : ℝ) : EReal) := by
      rw [l0RegFunc_def, show (∑ i : Fin n, boxL1Penalty alpha M (x i)) =
          ((alpha * ∑ i : Fin n, |x i| : ℝ) : EReal) by
        rw [Finset.sum_congr rfl fun i _ ↦ boxL1Penalty_of_abs_le alpha (hx i),
          ereal_coe_sum Finset.univ _, Finset.mul_sum], ← EReal.coe_add]
    rw [hrhs]
    refine le_antisymm ?_ ?_
    · obtain ⟨hz, hxz, hsum⟩ := supportIndicator_spec x hx
      let s₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |x i|)
      have hs₀ : ∀ i : Fin n,
          -s₀ i ≤ x i ∧ x i ≤ s₀ i ∧ -M * (if x i = 0 then 0 else 1) ≤ x i ∧
            x i ≤ M * (if x i = 0 then 0 else 1) := fun i ↦
        ⟨neg_abs_le (x i), le_abs_self (x i), (hxz i).1, (hxz i).2⟩
      refine iInf_le_of_le (fun i ↦ if x i = 0 then 0 else 1)
        (iInf_le_of_le s₀ (iInf_le_of_le ⟨hz, hs₀⟩ ?_))
      rw [hsum]
    · refine le_iInf fun z ↦ le_iInf fun s ↦ le_iInf fun ⟨hz, hzs⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
      have hxz : ∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i :=
        fun i ↦ ⟨(hzs i).2.2.1, (hzs i).2.2.2⟩
      have hs_ge : ∑ i : Fin n, |x i| ≤ ∑ i : Fin n, s i :=
        Finset.sum_le_sum fun i _ ↦ abs_le.mpr ⟨(hzs i).1, (hzs i).2.1⟩
      exact add_le_add (mul_le_mul_of_nonneg_left (l0Norm_le_sum_of_binary_bigM hz hxz) hlam)
        (mul_le_mul_of_nonneg_left hs_ge halpha)
  · push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    rw [iInf_eq_top.mpr fun z ↦ iInf_eq_top.mpr fun s ↦ iInf_eq_top.mpr fun ⟨hz, hzs⟩ ↦
        absurd (abs_le_of_binary_bigM hz hM (fun i ↦ ⟨(hzs i).2.2.1, (hzs i).2.2.2⟩) i₀)
          (not_le_of_gt hi₀),
      l0RegFunc_def, sum_top_of_exists_eq_top (fun i ↦ boxL1Penalty_ne_bot alpha M (x i))
        (boxL1Penalty_of_lt_abs alpha hi₀), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Mixed-integer characterization of `l0RegFunc lam (boxL2Penalty alpha M) x` via rotated-quadratic
perspective constraints $(x_i)^2 \le s_i z_i$, $0 \le s_i$, and big-$M$ bounds. -/
theorem l0RegFunc_boxL2Penalty_eq_mip_iInf {n : ℕ} {lam alpha M : ℝ}
    (hlam : 0 ≤ lam) (halpha : 0 ≤ alpha) (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
      ((lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)) =
      l0RegFunc lam (boxL2Penalty alpha M) x := by
  by_cases hx : ∀ i : Fin n, |x i| ≤ M
  · have hrhs : l0RegFunc lam (boxL2Penalty alpha M) x =
        ((lam * (EuclideanSpace.l0Norm x : ℝ) + alpha * ∑ i : Fin n, (x i) ^ 2 : ℝ) : EReal) := by
      rw [l0RegFunc_def, show (∑ i : Fin n, boxL2Penalty alpha M (x i)) =
          ((alpha * ∑ i : Fin n, (x i) ^ 2 : ℝ) : EReal) by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [boxL2Penalty_of_abs_le alpha (hx i), sq_abs],
          ereal_coe_sum Finset.univ _, Finset.mul_sum], ← EReal.coe_add]
    rw [hrhs]
    refine le_antisymm ?_ ?_
    · obtain ⟨hz, hxz, hsum⟩ := supportIndicator_spec x hx
      let s₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (x i) ^ 2)
      have hs₀ : ∀ i : Fin n,
          (x i) ^ 2 ≤ s₀ i * (if x i = 0 then 0 else 1) ∧ 0 ≤ s₀ i ∧
            -M * (if x i = 0 then 0 else 1) ≤ x i ∧
            x i ≤ M * (if x i = 0 then 0 else 1) := fun i ↦ by
        refine ⟨?_, sq_nonneg (x i), (hxz i).1, (hxz i).2⟩
        by_cases hxi : x i = 0 <;> simp [s₀, hxi]
      refine iInf_le_of_le (fun i ↦ if x i = 0 then 0 else 1)
        (iInf_le_of_le s₀ (iInf_le_of_le ⟨hz, hs₀⟩ ?_))
      rw [hsum]
    · refine le_iInf fun z ↦ le_iInf fun s ↦ le_iInf fun ⟨hz, hzs⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
      have hxz : ∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i :=
        fun i ↦ ⟨(hzs i).2.2.1, (hzs i).2.2.2⟩
      have hs_ge : ∑ i : Fin n, (x i) ^ 2 ≤ ∑ i : Fin n, s i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases (Optimization.isBinary_iff _).mp (hz i) with h0 | h1
        · have hsq0 : (x i) ^ 2 ≤ 0 := by simpa [h0] using (hzs i).1
          linarith [(hzs i).2.1]
        · simpa [h1] using (hzs i).1
      exact add_le_add (mul_le_mul_of_nonneg_left (l0Norm_le_sum_of_binary_bigM hz hxz) hlam)
        (mul_le_mul_of_nonneg_left hs_ge halpha)
  · push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    rw [iInf_eq_top.mpr fun z ↦ iInf_eq_top.mpr fun s ↦ iInf_eq_top.mpr fun ⟨hz, hzs⟩ ↦
        absurd (abs_le_of_binary_bigM hz hM (fun i ↦ ⟨(hzs i).2.2.1, (hzs i).2.2.2⟩) i₀)
          (not_le_of_gt hi₀),
      l0RegFunc_def, sum_top_of_exists_eq_top (fun i ↦ boxL2Penalty_ne_bot alpha M (x i))
        (boxL2Penalty_of_lt_abs alpha hi₀), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Exponential-cone epigraph characterization of `logisticLoss y z` over positive auxiliary
vectors $v_j, w_j > 0$ satisfying $v_j + w_j \le 1$, $-\log(v_j) - y_j z_j \le u_j$, and
$-\log(w_j) \le u_j$. -/
theorem logisticLoss_eq_mip_iInf {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    (⨅ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
        (w : EuclideanSpace ℝ (Fin m))
        (_ : ∀ j : Fin m, 0 < v j ∧ 0 < w j ∧ v j + w j ≤ 1 ∧
          -Real.log (v j) - y j * z j ≤ u j ∧ -Real.log (w j) ≤ u j),
      ((∑ j : Fin m, u j : ℝ) : EReal)) =
      logisticLoss y z := by
  rw [logisticLoss_def]
  refine le_antisymm ?_ ?_
  · let u₀ : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun j ↦ Real.log (1 + Real.exp (-(y j * z j))))
    let v₀ : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun j ↦ Real.exp (-(y j * z j)) / (1 + Real.exp (-(y j * z j))))
    let w₀ : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun j ↦ 1 / (1 + Real.exp (-(y j * z j))))
    have hfeas : ∀ j : Fin m, 0 < v₀ j ∧ 0 < w₀ j ∧ v₀ j + w₀ j ≤ 1 ∧
        -Real.log (v₀ j) - y j * z j ≤ u₀ j ∧ -Real.log (w₀ j) ≤ u₀ j := fun j ↦ by
      have hden : 0 < 1 + Real.exp (-(y j * z j)) := by positivity
      refine ⟨div_pos (Real.exp_pos _) hden, div_pos zero_lt_one hden, ?_, ?_, ?_⟩
      · simp only [v₀, w₀, ← add_div]
        rw [add_comm, div_self hden.ne']
      · simp only [u₀, v₀]
        rw [Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
        linarith
      · simp only [u₀, w₀]
        rw [Real.log_div one_ne_zero hden.ne', Real.log_one, zero_sub, neg_neg]
    exact iInf_le_of_le u₀ (iInf_le_of_le v₀ (iInf_le_of_le w₀ (iInf_le_of_le hfeas le_rfl)))
  · refine le_iInf fun u ↦ le_iInf fun v ↦ le_iInf fun w ↦ le_iInf fun h ↦
      EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun j _ ↦ ?_)
    obtain ⟨hv, hw, hvw, huv, huw⟩ := h j
    have hexp_v : Real.exp (-u j) * Real.exp (-(y j * z j)) ≤ v j := by
      rw [← Real.exp_add, show -u j + -(y j * z j) = -(u j + y j * z j) by ring,
        ← Real.exp_log hv]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_w : Real.exp (-u j) ≤ w j := by
      rw [← Real.exp_log hw]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsum_le : Real.exp (-u j) * (1 + Real.exp (-(y j * z j))) ≤ 1 := by linarith
    have h1_le_exp : 1 + Real.exp (-(y j * z j)) ≤ Real.exp (u j) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (u j)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact (Real.log_le_iff_le_exp (by positivity)).mpr h1_le_exp

/-- Quadratic-epigraph characterization of `squaredHingeLoss y z` over
`w : EuclideanSpace ℝ (Fin m)` satisfying $1 - y_j z_j \le w_j$ and $0 \le w_j$. -/
theorem squaredHingeLoss_eq_mip_iInf {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    (⨅ (w : EuclideanSpace ℝ (Fin m))
        (_ : ∀ j : Fin m, 1 - y j * z j ≤ w j ∧ 0 ≤ w j),
      ((‖w‖ ^ 2 : ℝ) : EReal)) =
      squaredHingeLoss y z := by
  refine le_antisymm ?_ ?_
  · let w₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ max 0 (1 - y j * z j))
    have hw₀ : ∀ j : Fin m, 1 - y j * z j ≤ w₀ j ∧ 0 ≤ w₀ j := fun j ↦
      ⟨le_max_right 0 _, le_max_left 0 _⟩
    refine iInf_le_of_le w₀ (iInf_le_of_le hw₀ ?_)
    rw [squaredHingeLoss_eq_norm_sq]
  · rw [squaredHingeLoss_def]
    refine le_iInf fun w ↦ le_iInf fun hw ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (le_max_left 0 _) (max_le (hw j).2 (hw j).1) 2

end CompositionalMIP

/-! ### 2. Mixed-integer optimal values and exact equivalences -/

section Table2MIPs

/-- Big-$M$ MIP optimal value for the least-squares plus box-constraint problem
$\min_{\mathbf{x} \in \mathbb{R}^n, \mathbf{z} \in \{0,1\}^n}
\tfrac{1}{2}\|\mathbf{y} - \mathbf{A}\mathbf{x}\|_2^2 + \lambda \mathbf{1}^\mathrm{T}\mathbf{z}$
subject to $-M\mathbf{z} \le \mathbf{x} \le M\mathbf{z}$. -/
def mipBoxOptimalVal {m n : ℕ} (y : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam M : ℝ) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i),
    (((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A x‖ ^ 2 + lam * ∑ i : Fin n, z i : ℝ) : EReal)

/-- Defining formula of `mipBoxOptimalVal`. -/
theorem mipBoxOptimalVal_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam M : ℝ) :
    mipBoxOptimalVal y A lam M =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
        (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, -M * z i ≤ x i ∧ x i ≤ M * z i),
        (((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A x‖ ^ 2 +
          lam * ∑ i : Fin n, z i : ℝ) : EReal) := by rfl

/-- Exact optimal-value equivalence between the big-$M$ MIP `mipBoxOptimalVal` and
`l0OptimalVal (leastSquaresLoss y) A lam (boxPenalty M)`. -/
theorem mipBoxOptimalVal_eq_l0OptimalVal {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 < M) :
    mipBoxOptimalVal y A lam M = l0OptimalVal (leastSquaresLoss y) A lam (boxPenalty M) := by
  rw [mipBoxOptimalVal_def, l0OptimalVal_def]
  refine iInf_congr fun x ↦ ?_
  rw [l0PrimalObj_def, leastSquaresLoss_def, ← l0RegFunc_boxPenalty_eq_mip_iInf hlam hM.le x,
    coe_add_prop_iInf]

/-- MIP optimal value for `leastSquaresLoss` with `boxL1Penalty`. -/
def mipLeastSquaresBoxL1Val {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
    (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
    (((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A x‖ ^ 2 +
      lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)

/-- Defining formula of `mipLeastSquaresBoxL1Val`. -/
theorem mipLeastSquaresBoxL1Val_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) :
    mipLeastSquaresBoxL1Val y A lam alpha M =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
        (((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A x‖ ^ 2 +
          lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal) := by rfl

/-- Exact equivalence of `mipLeastSquaresBoxL1Val` with
`l0OptimalVal (leastSquaresLoss y) A lam (boxL1Penalty alpha M)`. -/
theorem mipLeastSquaresBoxL1Val_eq {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) :
    mipLeastSquaresBoxL1Val y A lam alpha M =
      l0OptimalVal (leastSquaresLoss y) A lam (boxL1Penalty alpha M) := by
  rw [mipLeastSquaresBoxL1Val_def, l0OptimalVal_def]
  refine iInf_congr fun x ↦ ?_
  rw [l0PrimalObj_def, leastSquaresLoss_def,
    ← l0RegFunc_boxL1Penalty_eq_mip_iInf hlam.le halpha.le hM.le x, coe_add_prop_iInf₂]
  simp_rw [← add_assoc]

/-- MIP optimal value for `leastSquaresLoss` with `boxL2Penalty`, including the perspective
nonnegativity constraint `0 ≤ s i`. -/
def mipLeastSquaresBoxL2Val {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
    (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
    (((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A x‖ ^ 2 +
      lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)

/-- Defining formula of `mipLeastSquaresBoxL2Val`. -/
theorem mipLeastSquaresBoxL2Val_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) :
    mipLeastSquaresBoxL2Val y A lam alpha M =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (_ : (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
        (((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A x‖ ^ 2 +
          lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal) := by rfl

/-- Exact equivalence of `mipLeastSquaresBoxL2Val` with
`l0OptimalVal (leastSquaresLoss y) A lam (boxL2Penalty alpha M)`. -/
theorem mipLeastSquaresBoxL2Val_eq {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) :
    mipLeastSquaresBoxL2Val y A lam alpha M =
      l0OptimalVal (leastSquaresLoss y) A lam (boxL2Penalty alpha M) := by
  rw [mipLeastSquaresBoxL2Val_def, l0OptimalVal_def]
  refine iInf_congr fun x ↦ ?_
  rw [l0PrimalObj_def, leastSquaresLoss_def,
    ← l0RegFunc_boxL2Penalty_eq_mip_iInf hlam.le halpha.le hM.le x, coe_add_prop_iInf₂]
  simp_rw [← add_assoc]

/-- Exponential-cone MIP optimal value for `logisticLoss` with `boxL1Penalty`, using
`- y j * (A x j)` and explicit positivity `0 < v j, 0 < w j`. -/
def mipLogisticBoxL1Val {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin m))
    (_ : (∀ j : Fin m, 0 < v j ∧ 0 < w j ∧ v j + w j ≤ 1 ∧
            -Real.log (v j) - y j * Matrix.toEuclideanLin A x j ≤ u j ∧
            -Real.log (w j) ≤ u j) ∧
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
    ((∑ j : Fin m, u j + lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)

/-- Defining formula of `mipLogisticBoxL1Val`. -/
theorem mipLogisticBoxL1Val_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) :
    mipLogisticBoxL1Val y A lam alpha M =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
        (w : EuclideanSpace ℝ (Fin m))
        (_ : (∀ j : Fin m, 0 < v j ∧ 0 < w j ∧ v j + w j ≤ 1 ∧
                -Real.log (v j) - y j * Matrix.toEuclideanLin A x j ≤ u j ∧
                -Real.log (w j) ≤ u j) ∧
          (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
        ((∑ j : Fin m, u j + lam * ∑ i : Fin n, z i +
          alpha * ∑ i : Fin n, s i : ℝ) : EReal) := by rfl

/-- Exact equivalence of `mipLogisticBoxL1Val` with
`l0OptimalVal (logisticLoss y) A lam (boxL1Penalty alpha M)`. -/
theorem mipLogisticBoxL1Val_eq {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) :
    mipLogisticBoxL1Val y A lam alpha M =
      l0OptimalVal (logisticLoss y) A lam (boxL1Penalty alpha M) := by
  rw [mipLogisticBoxL1Val_def, l0OptimalVal_def]
  refine iInf_congr fun x ↦ ?_
  have hlog := logisticLoss_eq_mip_iInf y (Matrix.toEuclideanLin A x)
  rw [logisticLoss_def] at hlog
  have hcomb := prop_iInf₃_add_prop_iInf₂
    (Q := fun (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) ↦
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i)
    (G := fun z s ↦ lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i) hlog
  rw [l0PrimalObj_def, logisticLoss_def,
    ← l0RegFunc_boxL1Penalty_eq_mip_iInf hlam.le halpha.le hM.le x, ← hcomb]
  simp_rw [← add_assoc]

/-- Exponential-cone MIP optimal value for `logisticLoss` with `boxL2Penalty`, using
`- y j * (A x j)`, explicit positivity `0 < v j, 0 < w j`, and `0 ≤ s i`. -/
def mipLogisticBoxL2Val {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin m))
    (_ : (∀ j : Fin m, 0 < v j ∧ 0 < w j ∧ v j + w j ≤ 1 ∧
            -Real.log (v j) - y j * Matrix.toEuclideanLin A x j ≤ u j ∧
            -Real.log (w j) ≤ u j) ∧
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
    ((∑ j : Fin m, u j + lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)

/-- Defining formula of `mipLogisticBoxL2Val`. -/
theorem mipLogisticBoxL2Val_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) :
    mipLogisticBoxL2Val y A lam alpha M =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
        (w : EuclideanSpace ℝ (Fin m))
        (_ : (∀ j : Fin m, 0 < v j ∧ 0 < w j ∧ v j + w j ≤ 1 ∧
                -Real.log (v j) - y j * Matrix.toEuclideanLin A x j ≤ u j ∧
                -Real.log (w j) ≤ u j) ∧
          (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
        ((∑ j : Fin m, u j + lam * ∑ i : Fin n, z i +
          alpha * ∑ i : Fin n, s i : ℝ) : EReal) := by rfl

/-- Exact equivalence of `mipLogisticBoxL2Val` with
`l0OptimalVal (logisticLoss y) A lam (boxL2Penalty alpha M)`. -/
theorem mipLogisticBoxL2Val_eq {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) :
    mipLogisticBoxL2Val y A lam alpha M =
      l0OptimalVal (logisticLoss y) A lam (boxL2Penalty alpha M) := by
  rw [mipLogisticBoxL2Val_def, l0OptimalVal_def]
  refine iInf_congr fun x ↦ ?_
  have hlog := logisticLoss_eq_mip_iInf y (Matrix.toEuclideanLin A x)
  rw [logisticLoss_def] at hlog
  have hcomb := prop_iInf₃_add_prop_iInf₂
    (Q := fun (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) ↦
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i)
    (G := fun z s ↦ lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i) hlog
  rw [l0PrimalObj_def, logisticLoss_def,
    ← l0RegFunc_boxL2Penalty_eq_mip_iInf hlam.le halpha.le hM.le x, ← hcomb]
  simp_rw [← add_assoc]

/-- Quadratic-epigraph MIP optimal value for `squaredHingeLoss` with `boxL1Penalty` over
`w : EuclideanSpace ℝ (Fin m)`. -/
def mipSquaredHingeBoxL1Val {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m))
    (_ : (∀ j : Fin m, 1 - y j * Matrix.toEuclideanLin A x j ≤ w j ∧ 0 ≤ w j) ∧
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
    ((‖w‖ ^ 2 + lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)

/-- Defining formula of `mipSquaredHingeBoxL1Val`. -/
theorem mipSquaredHingeBoxL1Val_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) :
    mipSquaredHingeBoxL1Val y A lam alpha M =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (w : EuclideanSpace ℝ (Fin m))
        (_ : (∀ j : Fin m, 1 - y j * Matrix.toEuclideanLin A x j ≤ w j ∧ 0 ≤ w j) ∧
          (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
        ((‖w‖ ^ 2 + lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal) := by rfl

/-- Exact equivalence of `mipSquaredHingeBoxL1Val` with
`l0OptimalVal (squaredHingeLoss y) A lam (boxL1Penalty alpha M)`. -/
theorem mipSquaredHingeBoxL1Val_eq {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) :
    mipSquaredHingeBoxL1Val y A lam alpha M =
      l0OptimalVal (squaredHingeLoss y) A lam (boxL1Penalty alpha M) := by
  rw [mipSquaredHingeBoxL1Val_def, l0OptimalVal_def]
  refine iInf_congr fun x ↦ ?_
  have hsh := squaredHingeLoss_eq_mip_iInf y (Matrix.toEuclideanLin A x)
  rw [squaredHingeLoss_def] at hsh
  have hcomb := prop_iInf_add_prop_iInf₂
    (Q := fun (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) ↦
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, -s i ≤ x i ∧ x i ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i)
    (G := fun z s ↦ lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i) hsh
  rw [l0PrimalObj_def, squaredHingeLoss_def,
    ← l0RegFunc_boxL1Penalty_eq_mip_iInf hlam.le halpha.le hM.le x, ← hcomb]
  simp_rw [← add_assoc]

/-- Quadratic-epigraph MIP optimal value for `squaredHingeLoss` with `boxL2Penalty` over
`w : EuclideanSpace ℝ (Fin m)` and `0 ≤ s i`. -/
def mipSquaredHingeBoxL2Val {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m))
    (_ : (∀ j : Fin m, 1 - y j * Matrix.toEuclideanLin A x j ≤ w j ∧ 0 ≤ w j) ∧
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
    ((‖w‖ ^ 2 + lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal)

/-- Defining formula of `mipSquaredHingeBoxL2Val`. -/
theorem mipSquaredHingeBoxL2Val_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (lam alpha M : ℝ) :
    mipSquaredHingeBoxL2Val y A lam alpha M =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n))
        (w : EuclideanSpace ℝ (Fin m))
        (_ : (∀ j : Fin m, 1 - y j * Matrix.toEuclideanLin A x j ≤ w j ∧ 0 ≤ w j) ∧
          (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
          ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
        ((‖w‖ ^ 2 + lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i : ℝ) : EReal) := by rfl

/-- Exact equivalence of `mipSquaredHingeBoxL2Val` with
`l0OptimalVal (squaredHingeLoss y) A lam (boxL2Penalty alpha M)`. -/
theorem mipSquaredHingeBoxL2Val_eq {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) :
    mipSquaredHingeBoxL2Val y A lam alpha M =
      l0OptimalVal (squaredHingeLoss y) A lam (boxL2Penalty alpha M) := by
  rw [mipSquaredHingeBoxL2Val_def, l0OptimalVal_def]
  refine iInf_congr fun x ↦ ?_
  have hsh := squaredHingeLoss_eq_mip_iInf y (Matrix.toEuclideanLin A x)
  rw [squaredHingeLoss_def] at hsh
  have hcomb := prop_iInf_add_prop_iInf₂
    (Q := fun (z : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) ↦
      (∀ i : Fin n, Optimization.IsBinary (z i)) ∧
      ∀ i : Fin n, (x i) ^ 2 ≤ s i * z i ∧ 0 ≤ s i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i)
    (G := fun z s ↦ lam * ∑ i : Fin n, z i + alpha * ∑ i : Fin n, s i) hsh
  rw [l0PrimalObj_def, squaredHingeLoss_def,
    ← l0RegFunc_boxL2Penalty_eq_mip_iInf hlam.le halpha.le hM.le x, ← hcomb]
  simp_rw [← add_assoc]

end Table2MIPs

/-! ### 3. Discrepancy witnesses for unrepaired formulations in `table:mip` -/

section DiscrepancyWitnesses

private lemma ereal_eq_bot_of_forall_coe_lt {u : EReal} (h : ∀ B : ℝ, u < (B : EReal)) :
    u = ⊥ := by
  induction u with
  | bot => rfl
  | coe r => exact absurd (h r) (lt_irrefl _)
  | top => exact absurd (h 0) (not_lt_of_ge le_top)

/-- In any positive feature dimension `n + 1`, omitting `0 ≤ s i` from the rotated-quadratic
constraint `(x i) ^ 2 ≤ s i * z i` makes the least-squares plus box-$\ell_2$ MIP unbounded below
(`= ⊥`), whereas `l0OptimalVal` is finite and bounded in `[0, (1 / 2) * ‖y‖ ^ 2]`. -/
theorem unrepairedMipLeastSquaresBoxL2_eq_bot {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ) {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) :
    (⨅ (x : EuclideanSpace ℝ (Fin (n + 1))) (z : Fin (n + 1) → ℝ)
        (s : EuclideanSpace ℝ (Fin (n + 1)))
        (_ : (∀ i : Fin (n + 1), Optimization.IsBinary (z i)) ∧
          ∀ i : Fin (n + 1), (x i) ^ 2 ≤ s i * z i ∧ -M * z i ≤ x i ∧ x i ≤ M * z i),
      (((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A x‖ ^ 2 +
        lam * ∑ i : Fin (n + 1), z i + alpha * ∑ i : Fin (n + 1), s i : ℝ) : EReal)) = ⊥ ∧
      0 ≤ l0OptimalVal (leastSquaresLoss y) A lam (boxL2Penalty alpha M) ∧
      l0OptimalVal (leastSquaresLoss y) A lam (boxL2Penalty alpha M) ≤
        (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  refine ⟨ereal_eq_bot_of_forall_coe_lt fun B ↦ ?_, ?_, ?_⟩
  · let t : ℝ := (B - 1 - (1 / 2 : ℝ) * ‖y‖ ^ 2) / alpha
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := 0
    let z₀ : Fin (n + 1) → ℝ := 0
    let s₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun i ↦ if i = 0 then t else 0)
    have hfeas : (∀ i : Fin (n + 1), Optimization.IsBinary (z₀ i)) ∧
        ∀ i : Fin (n + 1),
          (x₀ i) ^ 2 ≤ s₀ i * z₀ i ∧ -M * z₀ i ≤ x₀ i ∧ x₀ i ≤ M * z₀ i :=
      ⟨fun _ ↦ Optimization.isBinary_zero, fun i ↦ by simp [x₀, z₀]⟩
    refine lt_of_le_of_lt
      (iInf_le_of_le x₀ (iInf_le_of_le z₀ (iInf_le_of_le s₀ (iInf_le _ hfeas)))) ?_
    rw [EReal.coe_lt_coe_iff]
    have hsum_s : (∑ i : Fin (n + 1), s₀ i) = t := by simp [s₀]
    have hmul : alpha * t = B - 1 - (1 / 2 : ℝ) * ‖y‖ ^ 2 := mul_div_cancel₀ _ halpha.ne'
    simp only [x₀, z₀, map_zero, sub_zero, Pi.zero_apply, Finset.sum_const_zero, mul_zero,
      add_zero, hsum_s]
    linarith
  · rw [l0OptimalVal_def]
    refine le_iInf fun x ↦ ?_
    rw [l0PrimalObj_def, l0RegFunc_def]
    refine add_nonneg (leastSquaresLoss_nonneg y _)
      (add_nonneg (EReal.coe_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun i _ ↦ ?_))
    by_cases hx : |x i| ≤ M
    · rw [boxL2Penalty_of_abs_le alpha hx, EReal.coe_nonneg]; positivity
    · rw [boxL2Penalty_of_lt_abs alpha (lt_of_not_ge hx)]; exact le_top
  · refine (l0OptimalVal_le (leastSquaresLoss y) A lam (boxL2Penalty alpha M) 0).trans_eq ?_
    rw [l0PrimalObj_def, map_zero, leastSquaresLoss_def, sub_zero,
      l0RegFunc_zero_of_eq_zero lam (boxL2Penalty_zero_of_nonneg alpha hM.le), add_zero]

/-- Replacing `- y j * z j` with `+ y j * z j` in the exponential-cone logistic epigraph
evaluates to `logisticLoss (-y) z`, which strictly disagrees with `logisticLoss y z` on `m = 1` at
`y 0 = 1`, `z 0 = 1`. -/
theorem unrepairedLogisticEpigraph_eq_neg_and_ne :
    (∀ {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)),
      (⨅ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
          (w : EuclideanSpace ℝ (Fin m))
          (_ : ∀ j : Fin m, 0 < v j ∧ 0 < w j ∧ v j + w j ≤ 1 ∧
            -Real.log (v j) + y j * z j ≤ u j ∧ -Real.log (w j) ≤ u j),
        ((∑ j : Fin m, u j : ℝ) : EReal)) = logisticLoss (-y) z) ∧
      ∃ (y z : EuclideanSpace ℝ (Fin 1)), logisticLoss (-y) z ≠ logisticLoss y z := by
  refine ⟨fun {m} y z ↦ ?_, ?_⟩
  · convert logisticLoss_eq_mip_iInf (-y) z using 6 with u v w
    ext j
    simp [PiLp.neg_apply, sub_neg_eq_add]
  · let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    refine ⟨e₁, e₁, ?_⟩
    simp only [logisticLoss_def, ne_eq, EReal.coe_eq_coe_iff, Fin.sum_univ_one, PiLp.neg_apply,
      e₁, mul_one, neg_neg]
    intro heq
    have hexp := congrArg Real.exp heq
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
    have hlt : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith

end DiscrepancyWitnesses

end Papers.arxiv_2406_03504

end
