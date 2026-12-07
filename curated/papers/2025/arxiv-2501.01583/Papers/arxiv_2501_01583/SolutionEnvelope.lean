module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keziban Saloglu, Ehsan Taheri,
   "Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
   Trajectories", arXiv:2501.01583 (v1), https://arxiv.org/abs/2501.01583v1. Original paper
   copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2501_01583.BaseSelection

/-!
# Multi-Anchor LP Period Polytopes, 2D Solution Envelopes, and Exact Corner Extrema

Formalization of the linear-programming period polytope, 2D solution envelope projections, exact
closed-form corner extrema across three anchor positions, and compiled-source discrepancy
counterexamples for Keziban Saloglu and Ehsan Taheri, *"Classification and Feasibility Assessment
of Infinitely Many Iso-Impulse Three-Dimensional Trajectories"* (`arXiv:2501.01583v1`), under
standard Lean axioms.

## Main declarations
- `EnvelopePolytope` (`envelopePolytope_def`, `mem_envelopePolytope_iff`),
  `convex_envelopePolytope`, `isCompact_envelopePolytope`, `envelopePolytope_nonempty_iff`,
  `SolutionEnvelope2D` (`solutionEnvelope2D_def`, `mem_solutionEnvelope2D_iff`),
  `convex_solutionEnvelope2D`, `isCompact_solutionEnvelope2D`.
- `MonoBlock` (`monoBlock_def`, `mem_monoBlock_iff`), `monoBlock_nonempty_iff`,
  `isLeast_monoBlock_eval`, `isGreatest_monoBlock_eval`.
- `envConstC1` (`envConstC1_def`), `envConstC2` (`envConstC2_def`), `envConstC3` (`envConstC3_def`),
  `envConstC4` (`envConstC4_def`), `ap1SliceMin` (`ap1SliceMin_def`), `isLeast_ap1SliceMin`,
  `ap1SliceMin_last`, `ap1SliceMax` (`ap1SliceMax_def`), `isGreatest_ap1SliceMax`,
  `ap1FirstMax` (`ap1FirstMax_def`), `isGreatest_ap1FirstMax`.
- `ap23SliceMax` (`ap23SliceMax_def`), `isGreatest_ap23SliceMax`, `ap23SliceMin`
  (`ap23SliceMin_def`), `isLeast_ap23SliceMin`, `ap23SliceMin_last`, `ap23FirstMax`
  (`ap23FirstMax_def`), `isGreatest_ap23FirstMax`, `isGreatest_ap23FirstMax_unconstrained`.
- `ap1Corner4MaxT1` (`ap1Corner4MaxT1_def`), `isGreatest_ap1Corner4MaxT1`, `ap1Corner5Diag`
  (`ap1Corner5Diag_def`), `isLeast_ap1Corner5Diag`, `ap1Corner5Diag_last`, `ap23Corner4MaxT1`
  (`ap23Corner4MaxT1_def`), `isGreatest_ap23Corner4MaxT1`, `ap23Corner5MinT1`
  (`ap23Corner5MinT1_def`), `isLeast_ap23Corner5MinT1`, `ap23Corner5MinT1_last`.
- `paperLiteralA4Min` (`paperLiteralA4Min_def`), `paperLiteralA9MinT1` (`paperLiteralA9MinT1_def`),
  `biEllipticChain3D_one_four_eight_bounds`, `discrepancy3_a4_multiplicity_counterexample`,
  `discrepancy3_a4_ap3_upper_limit_counterexample`, `discrepancy3_a9_multiplicity_counterexample`,
  `discrepancy3_a9_unit_revs_counterexample`.

## Source correspondence
- `Methods.tex` Sec. III.C (lines 258–293, Fig. `\ref{fig:solenv_sketch}`, Fig. 7) in
  `arXiv:2501.01583v1`: `EnvelopePolytope`, `SolutionEnvelope2D`.
- `Appendix.tex` lines 4–84, Eqs. (A1)–(A9)
  (`\eqref{eq:env_min_ap1}`–`\eqref{eq:env_corner2_ap2_ap3}`) in `arXiv:2501.01583v1`:
  `envConstC1`–`envConstC4`, `ap1SliceMin`–`ap23Corner5MinT1`.

## Formalization notes
In `arXiv:2501.01583v1`, `Appendix.tex` Eq. (A4, line 31) writes $\sum_{k=s+1}^{n_{p,2}}
N_{n_{p,i}, i} T_{n_{p,i}, i}^{\max}$ instead of $\sum_{k > s} N_{k,i} U_i$, and Eq. (A9, lines
80–81) subtracts $T_{n_{p,1}, 1}^{\max}$ and divides by $\sum_{k=1}^{n_{p,1}-1} N_{k,1}$ instead of
subtracting $\sum_{k=2}^{n_{p,1}} N_{k,1} T_{k,1}^{\max}$ and dividing by $N_{1,1}$; see the four
`discrepancy3_*` counterexample theorems below.
-/

public section
namespace Papers.arxiv_2501_01583
open scoped InnerProductSpace BigOperators

/-! ### Multi-anchor LP period polytope and 2D solution envelopes -/

section MultiAnchor
variable {n_i : ℕ}
/-- Multi-anchor LP polytope: monotone tuples `T i k ∈ [L i, U i]` with weighted sum `tofP`. -/
def EnvelopePolytope (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) : Set ((i : Fin n_i) → Fin (n_p i) → ℝ) :=
  {T | (∀ i, Monotone (T i)) ∧ (∀ i k, T i k ∈ Set.Icc (L i) (U i)) ∧
    (∑ i, ∑ k, (N i k : ℝ) * T i k) = tofP}
lemma envelopePolytope_def (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) : EnvelopePolytope L U n_p N tofP =
    {T | (∀ i, Monotone (T i)) ∧ (∀ i k, T i k ∈ Set.Icc (L i) (U i)) ∧
      (∑ i, ∑ k, (N i k : ℝ) * T i k) = tofP} := by rfl
@[simp, grind =] lemma mem_envelopePolytope_iff {L U : Fin n_i → ℝ} {n_p : Fin n_i → ℕ}
    {N : (i : Fin n_i) → Fin (n_p i) → ℕ} {tofP : ℝ} {T : (i : Fin n_i) → Fin (n_p i) → ℝ} :
    T ∈ EnvelopePolytope L U n_p N tofP ↔ (∀ i, Monotone (T i)) ∧
      (∀ i k, T i k ∈ Set.Icc (L i) (U i)) ∧ (∑ i, ∑ k, (N i k : ℝ) * T i k) = tofP := by rfl
private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] :
    ∀ {m : ℕ} (f : Fin m → α → ℝ), (∀ k, Continuous (f k)) → Continuous (fun x ↦ ∑ k, f k x)
  | 0, _, _ => by simp only [Fin.sum_univ_zero]; exact continuous_const
  | _ + 1, f, hf => by
    simp only [Fin.sum_univ_succ]; exact (hf 0).add (continuous_sum_fin _ fun i ↦ hf i.succ)
/-- Convexity of the multi-anchor phasing-period polytope `EnvelopePolytope`. -/
theorem convex_envelopePolytope (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) : Convex ℝ (EnvelopePolytope L U n_p N tofP) :=
  by intro T₁ h₁ T₂ h₂ a b ha hb hab; rw [mem_envelopePolytope_iff] at h₁ h₂ ⊢
     refine ⟨fun i k₁ k₂ hk ↦ add_le_add (mul_le_mul_of_nonneg_left (h₁.1 i hk) ha)
       (mul_le_mul_of_nonneg_left (h₂.1 i hk) hb),
       fun i k ↦ convex_Icc (L i) (U i) (h₁.2.1 i k) (h₂.2.1 i k) ha hb hab, ?_⟩
     calc ∑ i, ∑ k, (N i k : ℝ) * (a * T₁ i k + b * T₂ i k)
         = a * (∑ i, ∑ k, (N i k : ℝ) * T₁ i k) + b * (∑ i, ∑ k, (N i k : ℝ) * T₂ i k) := by
           simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
       _ = tofP := by rw [h₁.2.2, h₂.2.2, ← add_mul, hab, one_mul]
/-- Compactness of the multi-anchor phasing-period polytope `EnvelopePolytope`. -/
theorem isCompact_envelopePolytope (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) :
    IsCompact (EnvelopePolytope L U n_p N tofP) := by
  refine (isCompact_univ_pi fun i : Fin n_i ↦ isCompact_univ_pi fun _ : Fin (n_p i) ↦
    isCompact_Icc (a := L i) (b := U i)).of_isClosed_subset ?_ fun T hT i _ k _ ↦ hT.2.1 i k
  have hmono : IsClosed {T : (i : Fin n_i) → Fin (n_p i) → ℝ | ∀ i, Monotone (T i)} := by
    simp only [Monotone, Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_iInter fun k₁ ↦
      isClosed_iInter fun k₂ ↦ isClosed_iInter fun _ ↦ isClosed_le
        ((continuous_apply k₁).comp (continuous_apply i))
        ((continuous_apply k₂).comp (continuous_apply i))
  have hbnd : IsClosed
      {T : (i : Fin n_i) → Fin (n_p i) → ℝ | ∀ i k, T i k ∈ Set.Icc (L i) (U i)} := by
    simp only [Set.ofPred_forall]; refine isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ ?_
    change IsClosed ((fun T : (i : Fin n_i) → Fin (n_p i) → ℝ ↦ T i k) ⁻¹' Set.Icc (L i) (U i))
    exact isClosed_Icc.preimage ((continuous_apply k).comp (continuous_apply i))
  have hsum : IsClosed {T : (i : Fin n_i) → Fin (n_p i) → ℝ |
      (∑ i, ∑ k, (N i k : ℝ) * T i k) = tofP} := isClosed_eq
    (continuous_sum_fin _ fun i ↦ continuous_sum_fin _ fun k ↦
      continuous_const.mul ((continuous_apply k).comp (continuous_apply i))) continuous_const
  rw [envelopePolytope_def]; exact hmono.inter (hbnd.inter hsum)
/-- Exact nonemptiness characterization of `EnvelopePolytope` when `L i ≤ U i` at every anchor. -/
theorem envelopePolytope_nonempty_iff {L U : Fin n_i → ℝ} (hLU : ∀ i, L i ≤ U i)
    (n_p : Fin n_i → ℕ) (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) :
    (EnvelopePolytope L U n_p N tofP).Nonempty ↔
      (∑ i, (∑ k, (N i k : ℝ)) * L i) ≤ tofP ∧ tofP ≤ ∑ i, (∑ k, (N i k : ℝ)) * U i := by
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rw [mem_envelopePolytope_iff] at hT; rw [← hT.2.2]
    exact ⟨Finset.sum_le_sum fun i _ ↦ (Finset.sum_mul _ _ _).trans_le
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hT.2.1 i k).1 (Nat.cast_nonneg _)),
      Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hT.2.1 i k).2 (Nat.cast_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm⟩
  · let A := ∑ i, (∑ k, (N i k : ℝ)) * L i; let B := ∑ i, (∑ k, (N i k : ℝ)) * U i
    rcases eq_or_lt_of_le (hlo.trans hhi) with hAB | hAB
    · exact ⟨fun i _ ↦ L i, fun _ ↦ monotone_const, fun i _ ↦ ⟨le_rfl, hLU i⟩,
        by simp only [← Finset.sum_mul]; change A = tofP; linarith⟩
    · let θ := (tofP - A) / (B - A); have hBA : 0 < B - A := sub_pos.mpr hAB
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hBA.le
      have hθ1 : θ ≤ 1 := (div_le_one hBA).mpr (by linarith)
      refine ⟨fun i _ ↦ (1 - θ) * L i + θ * U i, fun _ ↦ monotone_const,
        fun i _ ↦ ⟨by nlinarith [hLU i], by nlinarith [hLU i]⟩, ?_⟩
      have hlin : (∑ i, ∑ k, (N i k : ℝ) * ((1 - θ) * L i + θ * U i)) = (1 - θ) * A + θ * B := by
        dsimp [A, B]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin]; dsimp [θ]; field_simp [hBA.ne']; ring
/-- Two-dimensional solution envelope projecting `EnvelopePolytope` onto `(T i₀ k₀, T i k)`. -/
def SolutionEnvelope2D (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) (i₀ : Fin n_i) (k₀ : Fin (n_p i₀))
    (i : Fin n_i) (k : Fin (n_p i)) : Set (ℝ × ℝ) :=
  (fun T ↦ (T i₀ k₀, T i k)) '' EnvelopePolytope L U n_p N tofP
lemma solutionEnvelope2D_def (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) (i₀ : Fin n_i) (k₀ : Fin (n_p i₀))
    (i : Fin n_i) (k : Fin (n_p i)) : SolutionEnvelope2D L U n_p N tofP i₀ k₀ i k =
      (fun T ↦ (T i₀ k₀, T i k)) '' EnvelopePolytope L U n_p N tofP := by rfl
@[simp, grind =] lemma mem_solutionEnvelope2D_iff {L U : Fin n_i → ℝ} {n_p : Fin n_i → ℕ}
    {N : (i : Fin n_i) → Fin (n_p i) → ℕ} {tofP : ℝ} {i₀ : Fin n_i} {k₀ : Fin (n_p i₀)}
    {i : Fin n_i} {k : Fin (n_p i)} {p : ℝ × ℝ} : p ∈ SolutionEnvelope2D L U n_p N tofP i₀ k₀ i k ↔
      ∃ T ∈ EnvelopePolytope L U n_p N tofP, (T i₀ k₀, T i k) = p := by rfl
/-- Convexity of the 2D solution envelope projection `SolutionEnvelope2D`. -/
theorem convex_solutionEnvelope2D (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) (i₀ : Fin n_i) (k₀ : Fin (n_p i₀))
    (i : Fin n_i) (k : Fin (n_p i)) : Convex ℝ (SolutionEnvelope2D L U n_p N tofP i₀ k₀ i k) :=
  (convex_envelopePolytope L U n_p N tofP).linear_image
    { toFun := fun T ↦ (T i₀ k₀, T i k), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Compactness of the 2D solution envelope projection `SolutionEnvelope2D`. -/
theorem isCompact_solutionEnvelope2D (L U : Fin n_i → ℝ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (tofP : ℝ) (i₀ : Fin n_i) (k₀ : Fin (n_p i₀))
    (i : Fin n_i) (k : Fin (n_p i)) : IsCompact (SolutionEnvelope2D L U n_p N tofP i₀ k₀ i k) :=
  (isCompact_envelopePolytope L U n_p N tofP).image (((continuous_apply k₀).comp
    (continuous_apply i₀)).prodMk ((continuous_apply k).comp (continuous_apply i)))
end MultiAnchor
/-! ### Single-block weighted monotone box LP master lemmas -/
/-- Single-anchor monotone box `{x | Monotone x ∧ (∀ k, x k ∈ [L, U]) ∧ ∑ w_k x_k = S}`. -/
def MonoBlock {n : ℕ} (L U : ℝ) (w : Fin n → ℝ) (S : ℝ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ (∀ k, x k ∈ Set.Icc L U) ∧ (∑ k, w k * x k) = S}
lemma monoBlock_def {n : ℕ} (L U : ℝ) (w : Fin n → ℝ) (S : ℝ) : MonoBlock L U w S =
    {x | Monotone x ∧ (∀ k, x k ∈ Set.Icc L U) ∧ (∑ k, w k * x k) = S} := by rfl
@[simp, grind =] lemma mem_monoBlock_iff {n : ℕ} {L U : ℝ} {w : Fin n → ℝ} {S : ℝ} {x : Fin n → ℝ} :
    x ∈ MonoBlock L U w S ↔ Monotone x ∧ (∀ k, x k ∈ Set.Icc L U) ∧ (∑ k, w k * x k) = S := by rfl
private lemma sum_univ_rev {n : ℕ} (f : Fin n → ℝ) : (∑ k : Fin n, f k.rev) = ∑ k : Fin n, f k :=
  Equiv.sum_comp Fin.revPerm f
private lemma sum_filter_rev {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P k.rev ↔ Q k) (f : Fin n → ℝ) : (∑ k with P k, f k.rev) = ∑ k with Q k, f k := by
  simp only [Finset.sum_filter]
  exact (sum_univ_rev fun k ↦ if P k then f k.rev else 0).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ by simp [hPQ k])
private lemma sum_filter_le_add_gt {n : ℕ} (s : Fin n) (f : Fin n → ℝ) :
    (∑ k with k.val ≤ s.val, f k) + (∑ k with s.val < k.val, f k) = ∑ k, f k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.val ≤ s.val) f]
  exact congrArg (_ + ·) (Finset.sum_congr (by ext k; simp [not_le]) fun _ _ ↦ rfl)
private lemma sum_filter_lt_add_ge {n : ℕ} (m : Fin n) (f : Fin n → ℝ) :
    (∑ k with k.val < m.val, f k) + (∑ k with m.val ≤ k.val, f k) = ∑ k, f k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.val < m.val) f]
  exact congrArg (_ + ·) (Finset.sum_congr (by ext k; simp [not_lt]) fun _ _ ↦ rfl)
private lemma sum_filter_le_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (s : Fin n) :
    0 < ∑ k with k.val ≤ s.val, w k :=
  lt_of_lt_of_le (hw s) (Finset.single_le_sum (fun k _ ↦ (hw k).le) (by simp))
private lemma sum_filter_ge_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (m : Fin n) :
    0 < ∑ k with m.val ≤ k.val, w k :=
  lt_of_lt_of_le (hw m) (Finset.single_le_sum (fun k _ ↦ (hw k).le) (by simp))
private lemma monoBlock_step_mem {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x y, x ≤ y → P y → P x) {L U a b S : ℝ} {w : Fin n → ℝ} (hab : a ≤ b)
    (ha : a ∈ Set.Icc L U) (hb : b ∈ Set.Icc L U)
    (hS : (∑ k : Fin n with P k.val, w k) * a + (∑ k : Fin n with ¬ P k.val, w k) * b = S) :
    (fun k : Fin n ↦ if P k.val then a else b) ∈ MonoBlock L U w S := by
  refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ by dsimp only; split_ifs <;> assumption, ?_⟩
  · by_cases h1 : P k₁.val <;> by_cases h2 : P k₂.val <;> simp only [h1, h2, ↓reduceIte]
    exacts [le_rfl, hab, absurd (hP _ _ (Fin.le_iff_val_le_val.mp hk) h2) h1, le_rfl]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ P k.val), ← hS,
      Finset.sum_mul, Finset.sum_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
      (Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
/-- Exact nonemptiness characterization of `MonoBlock` for `L ≤ U` and nonnegative weights. -/
theorem monoBlock_nonempty_iff {n : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k)
    (S : ℝ) : (MonoBlock L U w S).Nonempty ↔ (∑ k, w k) * L ≤ S ∧ S ≤ (∑ k, w k) * U := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rw [mem_monoBlock_iff] at hx; rw [← hx.2.2, Finset.sum_mul, Finset.sum_mul]
    exact ⟨Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx.2.1 k).1 (hw k),
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx.2.1 k).2 (hw k)⟩
  · let W := ∑ k, w k; rcases eq_or_lt_of_le (hlo.trans hhi) with hWU | hWU
    · exact ⟨fun _ ↦ L, monotone_const, fun _ ↦ ⟨le_rfl, hLU⟩, by rw [← Finset.sum_mul]; linarith⟩
    · have hW : 0 < W := by have : 0 ≤ W := Finset.sum_nonneg fun k _ ↦ hw k; nlinarith
      exact ⟨fun _ ↦ S / W, monotone_const,
        fun _ ↦ ⟨(le_div_iff₀ hW).mpr (by linarith), (div_le_iff₀ hW).mpr (by linarith)⟩,
        by rw [← Finset.sum_mul]; exact mul_div_cancel₀ S hW.ne'⟩
private lemma exists_monoBlock_prefix_eq_min {n : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin n → ℝ}
    (hw : ∀ k, 0 < w k) {S : ℝ} (hS : (∑ k, w k) * L ≤ S ∧ S ≤ (∑ k, w k) * U) (s : Fin n) :
    let v := max L ((S - (∑ k with s.val < k.val, w k) * U) / ∑ k with k.val ≤ s.val, w k)
    (∀ x ∈ MonoBlock L U w S, v ≤ x s) ∧
      ∃ y ∈ MonoBlock L U w S, (∀ k : Fin n, k.val ≤ s.val → y k = v) := by
  let W₁ := ∑ k with k.val ≤ s.val, w k; let W₂ := ∑ k with s.val < k.val, w k
  let raw := (S - W₂ * U) / W₁; have hW₁ : 0 < W₁ := sum_filter_le_pos hw s
  have hnot : (∑ k : Fin n with ¬ k.val ≤ s.val, w k) = W₂ :=
    Finset.sum_congr (by ext k; simp [not_le]) fun _ _ ↦ rfl
  have hS_lo : (W₁ + W₂) * L ≤ S := by dsimp [W₁, W₂]; rw [sum_filter_le_add_gt s w]; exact hS.1
  have hS_hi : S ≤ (W₁ + W₂) * U := by dsimp [W₁, W₂]; rw [sum_filter_le_add_gt s w]; exact hS.2
  have hraw_U : raw ≤ U := (div_le_iff₀ hW₁).mpr (by linarith)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [mem_monoBlock_iff] at hx; refine max_le (hx.2.1 s).1 ((div_le_iff₀ hW₁).mpr ?_)
    have h₁ : (∑ k with k.val ≤ s.val, w k * x k) ≤ W₁ * x s := by
      dsimp [W₁]; rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (hx.1 (Finset.mem_filter.mp hk).2) (hw k).le
    have h₂ : (∑ k with s.val < k.val, w k * x k) ≤ W₂ * U := by
      dsimp [W₂]; rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hx.2.1 k).2 (hw k).le
    linarith [sum_filter_le_add_gt s (fun k ↦ w k * x k), hx.2.2]
  · rcases le_or_gt L raw with hLr | hLr
    · exact ⟨fun k ↦ if k.val ≤ s.val then raw else U,
        monoBlock_step_mem (· ≤ s.val) (fun _ _ ↦ le_trans) hraw_U ⟨hLr, hraw_U⟩ ⟨hLU, le_rfl⟩
          (by rw [hnot]; change W₁ * raw + W₂ * U = S; dsimp [raw]
              rw [mul_div_cancel₀ _ hW₁.ne']; ring),
        fun k hk ↦ by dsimp only; split_ifs; exact (max_eq_right hLr).symm⟩
    · have hSU : S < W₁ * L + W₂ * U := by linarith [(div_lt_iff₀ hW₁).mp hLr]
      have hW₂ : 0 < W₂ := by have : 0 ≤ W₂ := Finset.sum_nonneg fun k _ ↦ (hw k).le; nlinarith
      let c := (S - W₁ * L) / W₂; exact ⟨fun k ↦ if k.val ≤ s.val then L else c,
        monoBlock_step_mem (· ≤ s.val) (fun _ _ ↦ le_trans) ((le_div_iff₀ hW₂).mpr (by linarith))
          ⟨le_rfl, hLU⟩ ⟨(le_div_iff₀ hW₂).mpr (by linarith), ((div_lt_iff₀ hW₂).mpr
            (by linarith)).le⟩ (by rw [hnot]; change W₁ * L + W₂ * c = S; dsimp [c]
                                   rw [mul_div_cancel₀ _ hW₂.ne']; ring),
        fun k hk ↦ by dsimp only; split_ifs; exact (max_eq_left hLr.le).symm⟩
/-- **Master Lemma 1 (Coordinate Minimum)**: exact `IsLeast` of `x s` on `MonoBlock L U w S`. -/
theorem isLeast_monoBlock_eval {n : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin n → ℝ}
    (hw : ∀ k, 0 < w k) {S : ℝ} (hS : (∑ k, w k) * L ≤ S ∧ S ≤ (∑ k, w k) * U) (s : Fin n) :
    IsLeast ((fun x ↦ x s) '' MonoBlock L U w S)
      (max L ((S - (∑ k with s.val < k.val, w k) * U) / ∑ k with k.val ≤ s.val, w k)) := by
  obtain ⟨hlb, y, hy, hys⟩ := exists_monoBlock_prefix_eq_min hLU hw hS s
  exact ⟨⟨y, hy, hys s le_rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx⟩
private lemma monoBlock_neg_rev_iff {n : ℕ} {L U S : ℝ} {w : Fin n → ℝ} {x : Fin n → ℝ} :
    (fun k : Fin n ↦ -x k.rev) ∈ MonoBlock (-U) (-L) (fun k ↦ w k.rev) (-S) ↔
      x ∈ MonoBlock L U w S := by
  have hsum : (∑ k : Fin n, w k.rev * (-x k.rev)) = -∑ k : Fin n, w k * x k := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (sum_univ_rev fun k ↦ w k * x k)
  simp only [mem_monoBlock_iff, hsum, neg_inj, Set.mem_Icc, neg_le_neg_iff]
  refine ⟨fun ⟨hm, hb, hs⟩ ↦ ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ by simpa using (hb k.rev).symm, hs⟩,
    fun ⟨hm, hb, hs⟩ ↦ ⟨fun k₁ k₂ hk ↦ neg_le_neg (hm (Fin.rev_le_rev.mpr hk)),
      fun k ↦ (hb k.rev).symm, hs⟩⟩
  have := hm (Fin.rev_le_rev.mpr hk); simp only [Fin.rev_rev, neg_le_neg_iff] at this; exact this
/-- **Master Lemma 2 (Coordinate Maximum)**: exact `IsGreatest` of `x m` on `MonoBlock L U w S`. -/
theorem isGreatest_monoBlock_eval {n : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin n → ℝ}
    (hw : ∀ k, 0 < w k) {S : ℝ} (hS : (∑ k, w k) * L ≤ S ∧ S ≤ (∑ k, w k) * U) (m : Fin n) :
    IsGreatest ((fun x ↦ x m) '' MonoBlock L U w S)
      (min U ((S - (∑ k with k.val < m.val, w k) * L) / ∑ k with m.val ≤ k.val, w k)) := by
  have hS' : (∑ k : Fin n, w k.rev) * (-U) ≤ -S ∧ -S ≤ (∑ k : Fin n, w k.rev) * (-L) := by
    rw [sum_univ_rev]; exact ⟨by linarith [hS.2], by linarith [hS.1]⟩
  obtain ⟨⟨y, hy, hym⟩, hlb⟩ := isLeast_monoBlock_eval (neg_le_neg hLU) (fun k ↦ hw k.rev) hS' m.rev
  have h1 : (∑ k : Fin n with m.rev.val < k.val, w k.rev) = ∑ k : Fin n with k.val < m.val, w k :=
    sum_filter_rev _ _ (fun k ↦ by simp [Fin.val_rev]; have := k.isLt; have := m.isLt; omega) w
  have h2 : (∑ k : Fin n with k.val ≤ m.rev.val, w k.rev) = ∑ k : Fin n with m.val ≤ k.val, w k :=
    sum_filter_rev _ _ (fun k ↦ by simp [Fin.val_rev]; have := k.isLt; have := m.isLt; omega) w
  have hval : max (-U) ((-S - (∑ k : Fin n with m.rev.val < k.val, w k.rev) * (-L)) /
      ∑ k : Fin n with k.val ≤ m.rev.val, w k.rev) =
      -min U ((S - (∑ k with k.val < m.val, w k) * L) / ∑ k with m.val ≤ k.val, w k) := by
    rw [h1, h2, show (-S - (∑ k with k.val < m.val, w k) * -L) / ∑ k with m.val ≤ k.val, w k =
      -((S - (∑ k with k.val < m.val, w k) * L) / ∑ k with m.val ≤ k.val, w k) by ring, max_neg_neg]
  rw [hval] at hym hlb; refine ⟨⟨fun k ↦ -y k.rev,
    monoBlock_neg_rev_iff.mp (by simpa [Fin.rev_rev] using hy), by change -y m.rev = _; linarith⟩,
    by rintro _ ⟨x, hx, rfl⟩; have h := hlb ⟨fun k ↦ -x k.rev, monoBlock_neg_rev_iff.mpr hx, rfl⟩
       simp only [Fin.rev_rev] at h; linarith⟩
/-! ### Pinned single-block helpers and three-anchor slice extremum combinators -/
private lemma sum_filter_fin_succ {m : ℕ} (P : ℕ → Prop) [DecidablePred P] (g : Fin (m + 1) → ℝ) :
    (∑ k with P k.val, g k) = (if P 0 then g 0 else 0) + ∑ i : Fin m with P (i.val + 1), g i.succ :=
  by simp only [Finset.sum_filter]
     exact (Fin.sum_univ_succ fun k ↦ if P k.val then g k else 0).trans
       (by simp [Fin.val_succ]; rfl)
private lemma sum_zero_add_pos {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    f 0 + (∑ k with 0 < k.val, f k) = ∑ k, f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [sum_filter_fin_succ (0 < ·) f, Fin.sum_univ_succ]; simp
private lemma sum_val_le_zero_fin {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∑ k : Fin n with k.val ≤ (0 : Fin n).val, f k) = f 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [sum_filter_fin_succ (· ≤ (0 : Fin (m + 1)).val) f]; simp
private lemma sum_val_gt_zero_fin {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∑ k : Fin n with (0 : Fin n).val < k.val, f k) = ∑ k : Fin n with 0 < k.val, f k :=
  Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
private lemma cons_mem_monoBlock_iff {m : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin (m + 1) → ℝ}
    {S : ℝ} {y : Fin m → ℝ} :
    Fin.cons L y ∈ MonoBlock L U w S ↔ y ∈ MonoBlock L U (fun i ↦ w i.succ) (S - w 0 * L) := by
  simp only [mem_monoBlock_iff, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  refine ⟨fun ⟨hm, hb, hs⟩ ↦ ⟨fun i j hij ↦ by simpa using hm (Fin.succ_le_succ_iff.mpr hij),
      fun i ↦ hb i.succ, by linarith⟩, fun ⟨hm, hb, hs⟩ ↦ ⟨fun k₁ k₂ hk ↦ ?_,
      fun k ↦ by cases k using Fin.cases; exacts [⟨le_rfl, hLU⟩, hb _], by linarith⟩⟩
  cases k₁ using Fin.cases <;> cases k₂ using Fin.cases
  exacts [le_rfl, by simpa using (hb _).1, absurd (Fin.le_iff_val_le_val.mp hk) (Nat.not_lt_zero _),
    by simpa using hm (Fin.succ_le_succ_iff.mp hk)]
private lemma cons_tail_eq {m : ℕ} {x : Fin (m + 1) → ℝ} {L : ℝ} (hx0 : x 0 = L) :
    Fin.cons L (fun i ↦ x i.succ) = x := funext fun k ↦ by cases k using Fin.cases <;> simp [hx0]
private lemma monoBlock_sum_bounds {n : ℕ} {L U : ℝ} {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k)
    {S : ℝ} {x : Fin n → ℝ} (hx : x ∈ MonoBlock L U w S) :
    S ∈ Set.Icc ((∑ k, w k) * L) ((∑ k, w k) * U) := by
  rw [mem_monoBlock_iff] at hx; rw [← hx.2.2, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx.2.1 k).1 (hw k),
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx.2.1 k).2 (hw k)⟩
private lemma monoBlock_pin_upper_bounds {n : ℕ} {L U : ℝ} {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k)
    {S : ℝ} {j : Fin n} {x : Fin n → ℝ} (hx : x ∈ MonoBlock L U w S) (hxj : x j = U) :
    S ∈ Set.Icc ((∑ k with k.val < j.val, w k) * L + (∑ k with j.val ≤ k.val, w k) * U)
      ((∑ k, w k) * U) := by
  refine ⟨?_, (monoBlock_sum_bounds hw hx).2⟩; rw [mem_monoBlock_iff] at hx
  rw [← hx.2.2, ← sum_filter_lt_add_ge j (fun k ↦ w k * x k)]; refine add_le_add ?_ ?_
  · rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hx.2.1 k).1 (hw k)
  · rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (hxj ▸ hx.1 (Finset.mem_filter.mp hk).2) (hw k)
private lemma exists_monoBlock_pin_upper {n : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin n → ℝ}
    (hw : ∀ k, 0 < w k) {j : Fin n} {S : ℝ} (hS : S ∈ Set.Icc ((∑ k with k.val < j.val, w k) * L +
      (∑ k with j.val ≤ k.val, w k) * U) ((∑ k, w k) * U)) : ∃ x ∈ MonoBlock L U w S, x j = U ∧
      (∀ _ : 0 < j.val, x ⟨0, j.pos⟩ = (S - (∑ k with j.val ≤ k.val, w k) * U) /
        ∑ k with k.val < j.val, w k) := by
  rcases hS with ⟨hlo, hhi⟩; let W₁ := ∑ k with k.val < j.val, w k
  let W₂ := ∑ k with j.val ≤ k.val, w k
  have hnot : (∑ k : Fin n with ¬ k.val < j.val, w k) = W₂ :=
    Finset.sum_congr (by ext k; simp [not_lt]) fun _ _ ↦ rfl
  have hS_hi : S ≤ (W₁ + W₂) * U := by dsimp [W₁, W₂]; rw [sum_filter_lt_add_ge j w]; exact hhi
  by_cases hj : 0 < j.val
  · have hW₁ : 0 < W₁ := lt_of_lt_of_le (hw ⟨0, j.pos⟩) (Finset.single_le_sum (fun k _ ↦ (hw k).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    let c := (S - W₂ * U) / W₁; have hcU : c ≤ U := (div_le_iff₀ hW₁).mpr (by linarith)
    have hcL : L ≤ c := (le_div_iff₀ hW₁).mpr (by dsimp [W₁, W₂]; linarith)
    exact ⟨fun k ↦ if k.val < j.val then c else U,
      monoBlock_step_mem (· < j.val) (fun _ _ ↦ Nat.lt_of_le_of_lt) hcU ⟨hcL, hcU⟩ ⟨hLU, le_rfl⟩
        (by rw [hnot]; change W₁ * c + W₂ * U = S; dsimp [c]; rw [mul_div_cancel₀ _ hW₁.ne']; ring),
      by simp, fun _ ↦ by change (if (⟨0, j.pos⟩ : Fin n).val < j.val then c else U) = c; simp [hj]⟩
  · have hW₁0 : W₁ = 0 := Finset.sum_eq_zero fun k hk ↦ by
      exfalso; have := (Finset.mem_filter.mp hk).2; omega
    have hSU : S = W₂ * U := by change W₁ * L + W₂ * U ≤ S at hlo; rw [hW₁0] at hlo hS_hi; linarith
    refine ⟨fun _ ↦ U, ⟨monotone_const, fun _ ↦ ⟨hLU, le_rfl⟩, ?_⟩, rfl, fun h ↦ absurd h hj⟩
    rw [← Finset.sum_mul, ← sum_filter_lt_add_ge j w]; change (W₁ + W₂) * U = S; rw [hW₁0, zero_add,
      hSU]
private lemma monoBlock_pin_lower_bounds {n : ℕ} {L U : ℝ} {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k)
    {S : ℝ} {j : Fin n} {x : Fin n → ℝ} (hx : x ∈ MonoBlock L U w S) (hxj : x j = L) :
    S ∈ Set.Icc ((∑ k, w k) * L)
      ((∑ k with k.val ≤ j.val, w k) * L + (∑ k with j.val < k.val, w k) * U) := by
  refine ⟨(monoBlock_sum_bounds hw hx).1, ?_⟩; rw [mem_monoBlock_iff] at hx
  rw [← hx.2.2, ← sum_filter_le_add_gt j (fun k ↦ w k * x k)]; refine add_le_add ?_ ?_
  · rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (hxj ▸ hx.1 (Finset.mem_filter.mp hk).2) (hw k)
  · rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hx.2.1 k).2 (hw k)
private lemma exists_monoBlock_pin_lower {n : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin n → ℝ}
    (hw : ∀ k, 0 < w k) {j : Fin n} {S : ℝ} (hS : S ∈ Set.Icc ((∑ k, w k) * L)
      ((∑ k with k.val ≤ j.val, w k) * L + (∑ k with j.val < k.val, w k) * U)) :
    ∃ x ∈ MonoBlock L U w S, x j = L := by
  have h1 : (∑ k : Fin n with k.val < j.rev.val, w k.rev) = ∑ k : Fin n with j.val < k.val, w k :=
    sum_filter_rev _ _ (fun k ↦ by simp [Fin.val_rev]; have := k.isLt; have := j.isLt; omega) w
  have h2 : (∑ k : Fin n with j.rev.val ≤ k.val, w k.rev) = ∑ k : Fin n with k.val ≤ j.val, w k :=
    sum_filter_rev _ _ (fun k ↦ by simp [Fin.val_rev]; have := k.isLt; have := j.isLt; omega) w
  obtain ⟨y, hy, hyj, _⟩ := exists_monoBlock_pin_upper (neg_le_neg hLU) (fun k ↦ hw k.rev)
    (j := j.rev) (S := -S) ⟨by rw [h1, h2]; linarith [hS.2], by rw [sum_univ_rev]; linarith [hS.1]⟩
  exact ⟨fun k ↦ -y k.rev, monoBlock_neg_rev_iff.mp (by simpa [Fin.rev_rev] using hy),
    by simp [hyj]⟩
private lemma exists_monoBlock_pin_zero_min {n : ℕ} [NeZero n] {L U : ℝ} (hLU : L ≤ U)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {s : Fin n} (hs : 0 < s.val) {S : ℝ}
    (hS : S ∈ Set.Icc ((∑ k, w k) * L) ((∑ k with k.val ≤ (0 : Fin n).val, w k) * L +
      (∑ k with (0 : Fin n).val < k.val, w k) * U)) :
    let v := max L ((S - w 0 * L - (∑ k with s.val < k.val, w k) * U) /
      ∑ k with 0 < k.val ∧ k.val ≤ s.val, w k)
    (∀ x ∈ MonoBlock L U w S, x 0 = L → v ≤ x s) ∧ ∃ y ∈ MonoBlock L U w S, y 0 = L ∧ y s = v := by
  rw [sum_val_le_zero_fin, sum_val_gt_zero_fin, ← sum_zero_add_pos w] at hS
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨s', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hs.ne')
  have hle : (∑ k : Fin (m + 1) with 0 < k.val ∧ k.val ≤ s'.succ.val, w k) =
      ∑ i : Fin m with i.val ≤ s'.val, w i.succ := by
    rw [sum_filter_fin_succ (fun t ↦ 0 < t ∧ t ≤ s'.succ.val) w]; simp [Fin.val_succ]
  have hgt : (∑ k : Fin (m + 1) with s'.succ.val < k.val, w k) =
      ∑ i : Fin m with s'.val < i.val, w i.succ := by
    rw [sum_filter_fin_succ (s'.succ.val < ·) w]; simp [Fin.val_succ]
  rw [show (∑ k : Fin (m + 1) with 0 < k.val, w k) = ∑ i : Fin m, w i.succ by
    rw [sum_filter_fin_succ (0 < ·) w]; simp] at hS
  obtain ⟨⟨y, hy, hys⟩, hlb⟩ := isLeast_monoBlock_eval hLU (fun i ↦ hw i.succ)
    (S := S - w 0 * L) ⟨by linarith [hS.1], by linarith [hS.2]⟩ s'
  refine ⟨fun x hx hx0 ↦ ?_, Fin.cons L y, (cons_mem_monoBlock_iff hLU).mpr hy, rfl, ?_⟩
  · rw [hle, hgt]
    exact hlb ⟨fun i ↦ x i.succ, (cons_mem_monoBlock_iff hLU).mp (cons_tail_eq hx0 ▸ hx), rfl⟩
  · change y s' = _; rw [hle, hgt]; exact hys
private lemma exists_monoBlock_pin_zero_max {n : ℕ} [NeZero n] {L U : ℝ} (hLU : L ≤ U)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {m : Fin n} (hm : 0 < m.val) {S : ℝ}
    (hS : S ∈ Set.Icc ((∑ k, w k) * L) ((∑ k with k.val ≤ (0 : Fin n).val, w k) * L +
      (∑ k with (0 : Fin n).val < k.val, w k) * U)) :
    let v := min U ((S - (∑ k with k.val < m.val, w k) * L) / ∑ k with m.val ≤ k.val, w k)
    (∀ x ∈ MonoBlock L U w S, x 0 = L → x m ≤ v) ∧ ∃ y ∈ MonoBlock L U w S, y 0 = L ∧ y m = v := by
  rw [sum_val_le_zero_fin, sum_val_gt_zero_fin, ← sum_zero_add_pos w] at hS
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hm.ne')
  have hlt : (∑ k : Fin (r + 1) with k.val < m'.succ.val, w k) =
      w 0 + ∑ i : Fin r with i.val < m'.val, w i.succ := by
    rw [sum_filter_fin_succ (· < m'.succ.val) w]; simp [Fin.val_succ]
  have hge : (∑ k : Fin (r + 1) with m'.succ.val ≤ k.val, w k) =
      ∑ i : Fin r with m'.val ≤ i.val, w i.succ := by
    rw [sum_filter_fin_succ (m'.succ.val ≤ ·) w]; simp [Fin.val_succ]
  rw [show (∑ k : Fin (r + 1) with 0 < k.val, w k) = ∑ i : Fin r, w i.succ by
    rw [sum_filter_fin_succ (0 < ·) w]; simp] at hS
  obtain ⟨⟨y, hy, hym⟩, hub⟩ := isGreatest_monoBlock_eval hLU (fun i ↦ hw i.succ)
    (S := S - w 0 * L) ⟨by linarith [hS.1], by linarith [hS.2]⟩ m'
  have heq : S - w 0 * L - (∑ i : Fin r with i.val < m'.val, w i.succ) * L =
      S - (∑ k : Fin (r + 1) with k.val < m'.succ.val, w k) * L := by rw [hlt]; ring
  rw [heq, ← hge] at hym hub; exact ⟨fun x hx hx0 ↦ hub ⟨fun i ↦ x i.succ,
    (cons_mem_monoBlock_iff hLU).mp (cons_tail_eq hx0 ▸ hx), rfl⟩,
    Fin.cons L y, (cons_mem_monoBlock_iff hLU).mpr hy, rfl, by simpa⟩
private lemma max_div_of_le {L W D A R : ℝ} (hW : 0 < W) (hAD : A ≤ W * L + D) :
    max L ((max A R - D) / W) = max L ((R - D) / W) := by
  rcases le_or_gt A R with h | h; · rw [max_eq_right h]
  rw [max_eq_left h.le, max_eq_left ((div_le_iff₀ hW).mpr (by linarith)),
    max_eq_left ((div_le_iff₀ hW).mpr (by linarith))]
private lemma min_div_of_ge {U W D B R : ℝ} (hW : 0 < W) (hBD : W * U + D ≤ B) :
    min U ((min B R - D) / W) = min U ((R - D) / W) := by
  rcases le_or_gt R B with h | h; · rw [min_eq_right h]
  rw [min_eq_left h.le, min_eq_left ((le_div_iff₀ hW).mpr (by linarith)),
    min_eq_left ((le_div_iff₀ hW).mpr (by linarith))]
private lemma split_three_sums_min {A₀ B₀ A₁ B₁ A₂ B₂ t₀ t₁ t₂ tofP : ℝ}
    (ht₀ : t₀ ∈ Set.Icc A₀ B₀) (ht₁ : t₁ ∈ Set.Icc A₁ B₁) (ht₂ : t₂ ∈ Set.Icc A₂ B₂)
    (htot : t₀ + t₁ + t₂ = tofP) : ∃ s₁ ∈ Set.Icc A₁ B₁, ∃ s₂ ∈ Set.Icc A₂ B₂,
      max A₀ (tofP - (B₁ + B₂)) ∈ Set.Icc A₀ B₀ ∧ max A₀ (tofP - (B₁ + B₂)) + s₁ + s₂ = tofP := by
  let s₀ := max A₀ (tofP - (B₁ + B₂)); let s₁ := max A₁ ((tofP - s₀) - B₂)
  have hs₀ : s₀ ∈ Set.Icc A₀ B₀ := ⟨le_max_left _ _,
    max_le (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.2, ht₁.2, ht₂.2])⟩
  have hrem_lo : A₁ + A₂ ≤ tofP - s₀ := by
    dsimp [s₀]; rcases le_total A₀ (tofP - (B₁ + B₂)) with h | h
    · rw [max_eq_right h]; linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    · rw [max_eq_left h]; linarith [ht₀.1, ht₁.1, ht₂.1]
  have hrem_hi : tofP - s₀ ≤ B₁ + B₂ := by linarith [le_max_right A₀ (tofP - (B₁ + B₂))]
  refine ⟨s₁, ⟨le_max_left _ _, max_le (by linarith [ht₁.1, ht₁.2]) (by linarith [ht₂.1])⟩,
    (tofP - s₀) - s₁, ⟨?_, by linarith [le_max_right A₁ ((tofP - s₀) - B₂)]⟩, hs₀, by ring⟩
  dsimp [s₁]; rcases le_total A₁ ((tofP - s₀) - B₂) with h | h
  · rw [max_eq_right h]; linarith [ht₂.1, ht₂.2]
  · rw [max_eq_left h]; linarith
private lemma split_three_sums_max {A₀ B₀ A₁ B₁ A₂ B₂ t₀ t₁ t₂ tofP : ℝ}
    (ht₀ : t₀ ∈ Set.Icc A₀ B₀) (ht₁ : t₁ ∈ Set.Icc A₁ B₁) (ht₂ : t₂ ∈ Set.Icc A₂ B₂)
    (htot : t₀ + t₁ + t₂ = tofP) : ∃ s₁ ∈ Set.Icc A₁ B₁, ∃ s₂ ∈ Set.Icc A₂ B₂,
      min B₀ (tofP - (A₁ + A₂)) ∈ Set.Icc A₀ B₀ ∧ min B₀ (tofP - (A₁ + A₂)) + s₁ + s₂ = tofP := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hs₀, heq⟩ := split_three_sums_min
    (A₀ := -B₀) (B₀ := -A₀) (A₁ := -B₁) (B₁ := -A₁) (A₂ := -B₂) (B₂ := -A₂)
    ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ (by linarith : -t₀ + -t₁ + -t₂ = -tofP)
  have hneg : max (-B₀) (-tofP - (-A₁ + -A₂)) = -min B₀ (tofP - (A₁ + A₂)) := by
    rw [show -tofP - (-A₁ + -A₂) = -(tofP - (A₁ + A₂)) by ring, max_neg_neg]
  rw [hneg] at hs₀ heq
  exact ⟨-s₁, ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩, -s₂, ⟨by linarith [hs₂.2],
    by linarith [hs₂.1]⟩, ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩, by linarith⟩
private def mkThreeAPTuple {n_p : Fin 3 → ℕ} (x₀ : Fin (n_p 0) → ℝ) (x₁ : Fin (n_p 1) → ℝ)
    (x₂ : Fin (n_p 2) → ℝ) : (a : Fin 3) → Fin (n_p a) → ℝ
  | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => x₁ | ⟨2, _⟩ => x₂
private lemma mkThreeAPTuple_mem_envelopePolytope {L U : Fin 3 → ℝ} {n_p : Fin 3 → ℕ}
    {N : (i : Fin 3) → Fin (n_p i) → ℕ} {tofP s₀ s₁ s₂ : ℝ} {x₀ : Fin (n_p 0) → ℝ}
    {x₁ : Fin (n_p 1) → ℝ} {x₂ : Fin (n_p 2) → ℝ}
    (hx₀ : x₀ ∈ MonoBlock (L 0) (U 0) (fun k ↦ (N 0 k : ℝ)) s₀)
    (hx₁ : x₁ ∈ MonoBlock (L 1) (U 1) (fun k ↦ (N 1 k : ℝ)) s₁)
    (hx₂ : x₂ ∈ MonoBlock (L 2) (U 2) (fun k ↦ (N 2 k : ℝ)) s₂) (htot : s₀ + s₁ + s₂ = tofP) :
    mkThreeAPTuple x₀ x₁ x₂ ∈ EnvelopePolytope L U n_p N tofP := by
  rw [mem_monoBlock_iff] at hx₀ hx₁ hx₂; rw [mem_envelopePolytope_iff]
  refine ⟨fun a ↦ by fin_cases a; exacts [hx₀.1, hx₁.1, hx₂.1],
    fun a k ↦ by fin_cases a; exacts [hx₀.2.1 k, hx₁.2.1 k, hx₂.2.1 k], ?_⟩
  rw [Fin.sum_univ_three]; simpa [mkThreeAPTuple, hx₀.2.2, hx₁.2.2, hx₂.2.2] using htot
private lemma envelopePolytope_block_mem {n_i : ℕ} {L U : Fin n_i → ℝ} {n_p : Fin n_i → ℕ}
    {N : (i : Fin n_i) → Fin (n_p i) → ℕ} {tofP : ℝ} {T : (i : Fin n_i) → Fin (n_p i) → ℝ}
    (hT : T ∈ EnvelopePolytope L U n_p N tofP) (a : Fin n_i) :
    T a ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) (∑ k, (N a k : ℝ) * T a k) :=
  ⟨hT.1 a, hT.2.1 a, rfl⟩
private def IsPerm3 (a b c : Fin 3) : Prop := (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
  (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1)
private lemma sum_of_isPerm3 {a b c : Fin 3} (habc : IsPerm3 a b c) (f : Fin 3 → ℝ) :
    ∑ i : Fin 3, f i = f a + f b + f c := by
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rw [Fin.sum_univ_three]; exacts [by ring, by ring, by ring]
private lemma exists_tuple_of_isPerm3 {L U : Fin 3 → ℝ} {n_p : Fin 3 → ℕ}
    {N : (i : Fin 3) → Fin (n_p i) → ℕ} {tofP sa sb sc : ℝ} {a b c : Fin 3} (habc : IsPerm3 a b c)
    {xa : Fin (n_p a) → ℝ} {xb : Fin (n_p b) → ℝ} {xc : Fin (n_p c) → ℝ}
    (hxa : xa ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) sa)
    (hxb : xb ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) sb)
    (hxc : xc ∈ MonoBlock (L c) (U c) (fun k ↦ (N c k : ℝ)) sc) (htot : sa + sb + sc = tofP) :
    ∃ T ∈ EnvelopePolytope L U n_p N tofP, T a = xa ∧ T b = xb ∧ T c = xc := by
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [⟨_, mkThreeAPTuple_mem_envelopePolytope hxa hxb hxc htot, rfl, rfl, rfl⟩,
    ⟨_, mkThreeAPTuple_mem_envelopePolytope hxa hxc hxb (by linarith), rfl, rfl, rfl⟩,
    ⟨_, mkThreeAPTuple_mem_envelopePolytope hxb hxa hxc (by linarith), rfl, rfl, rfl⟩,
    ⟨_, mkThreeAPTuple_mem_envelopePolytope hxb hxc hxa (by linarith), rfl, rfl, rfl⟩]
private lemma threeBlock_isLeast {L U : Fin 3 → ℝ} {n_p : Fin 3 → ℕ}
    {N : (i : Fin 3) → Fin (n_p i) → ℕ} {tofP : ℝ} (hLU : ∀ i, L i ≤ U i) {a b c : Fin 3}
    (habc : IsPerm3 a b c) (k₀ : Fin (n_p a)) {Q : ((i : Fin 3) → Fin (n_p i) → ℝ) → Prop}
    {Pa : (Fin (n_p a) → ℝ) → Prop} {Pb : (Fin (n_p b) → ℝ) → Prop}
    (hQ : ∀ T, Q T ↔ Pa (T a) ∧ Pb (T b)) {Aa Ba Wa Da Ab Bb val : ℝ}
    (hPa_sum : ∀ x S, x ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) S → Pa x → S ∈ Set.Icc Aa Ba)
    (hPa_min : ∀ S ∈ Set.Icc Aa Ba, (∀ x ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) S, Pa x →
      max (L a) ((S - Da) / Wa) ≤ x k₀) ∧
      ∃ y ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) S, Pa y ∧ y k₀ = max (L a) ((S - Da) / Wa))
    (hPb_sum : ∀ x S, x ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S → Pb x → S ∈ Set.Icc Ab Bb)
    (hPb_ex : ∀ S ∈ Set.Icc Ab Bb, ∃ y ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S, Pb y)
    (hWa : 0 < Wa) (hAD : Aa ≤ Wa * L a + Da)
    (hval : max (L a) ((tofP - (Bb + (∑ k, (N c k : ℝ)) * U c) - Da) / Wa) = val)
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | Q T}.Nonempty) :
    IsLeast ((fun T ↦ T a k₀) '' {T ∈ EnvelopePolytope L U n_p N tofP | Q T}) val := by
  have htsum : ∀ T ∈ EnvelopePolytope L U n_p N tofP,
      (∑ k, (N a k : ℝ) * T a k) + (∑ k, (N b k : ℝ) * T b k) + (∑ k, (N c k : ℝ) * T c k) = tofP :=
    fun T hT ↦ (sum_of_isPerm3 habc fun i ↦ ∑ k, (N i k : ℝ) * T i k).symm.trans hT.2.2
  obtain ⟨T₀, hT₀, hQT₀⟩ := hslice; obtain ⟨hPa₀, hPb₀⟩ := (hQ T₀).mp hQT₀
  obtain ⟨sb, hsb, sc, hsc, hsa, htot⟩ := split_three_sums_min
    (hPa_sum _ _ (envelopePolytope_block_mem hT₀ a) hPa₀)
    (hPb_sum _ _ (envelopePolytope_block_mem hT₀ b) hPb₀) (monoBlock_sum_bounds
      (fun _ ↦ Nat.cast_nonneg _) (envelopePolytope_block_mem hT₀ c)) (htsum T₀ hT₀)
  obtain ⟨xa, hxa, hPxa, hxak⟩ := (hPa_min _ hsa).2; obtain ⟨xb, hxb, hPxb⟩ := hPb_ex sb hsb
  obtain ⟨xc, hxc⟩ := (monoBlock_nonempty_iff (hLU c) (fun _ ↦ Nat.cast_nonneg _) sc).mpr hsc
  obtain ⟨Tw, hTw, hTa, hTb, _⟩ := exists_tuple_of_isPerm3 habc hxa hxb hxc htot
  refine ⟨⟨Tw, ⟨hTw, (hQ Tw).mpr ⟨hTa ▸ hPxa, hTb ▸ hPxb⟩⟩,
    by change Tw a k₀ = val; rw [hTa, hxak, max_div_of_le hWa hAD, hval]⟩, ?_⟩
  rintro _ ⟨T, ⟨hT, hQT⟩, rfl⟩; obtain ⟨hPa, hPb⟩ := (hQ T).mp hQT
  have hlb := (hPa_min _ (hPa_sum _ _ (envelopePolytope_block_mem hT a) hPa)).1
    (T a) (envelopePolytope_block_mem hT a) hPa
  have hSb := (hPb_sum _ _ (envelopePolytope_block_mem hT b) hPb).2
  have hSc := (monoBlock_sum_bounds (fun _ ↦ Nat.cast_nonneg _) (envelopePolytope_block_mem hT c)).2
  rw [← hval]; exact le_trans (max_le_max_left (L a)
    ((div_le_div_iff_of_pos_right hWa).mpr (by linarith [htsum T hT]))) hlb
private lemma threeBlock_isGreatest {L U : Fin 3 → ℝ} {n_p : Fin 3 → ℕ}
    {N : (i : Fin 3) → Fin (n_p i) → ℕ} {tofP : ℝ} (hLU : ∀ i, L i ≤ U i) {a b c : Fin 3}
    (habc : IsPerm3 a b c) (k₀ : Fin (n_p a)) {Q : ((i : Fin 3) → Fin (n_p i) → ℝ) → Prop}
    {Pa : (Fin (n_p a) → ℝ) → Prop} {Pb : (Fin (n_p b) → ℝ) → Prop}
    (hQ : ∀ T, Q T ↔ Pa (T a) ∧ Pb (T b)) {Aa Ba Wa Da Ab Bb val : ℝ}
    (hPa_sum : ∀ x S, x ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) S → Pa x → S ∈ Set.Icc Aa Ba)
    (hPa_max : ∀ S ∈ Set.Icc Aa Ba, (∀ x ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) S, Pa x →
      x k₀ ≤ min (U a) ((S - Da) / Wa)) ∧
      ∃ y ∈ MonoBlock (L a) (U a) (fun k ↦ (N a k : ℝ)) S, Pa y ∧ y k₀ = min (U a) ((S - Da) / Wa))
    (hPb_sum : ∀ x S, x ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S → Pb x → S ∈ Set.Icc Ab Bb)
    (hPb_ex : ∀ S ∈ Set.Icc Ab Bb, ∃ y ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S, Pb y)
    (hWa : 0 < Wa) (hBD : Wa * U a + Da ≤ Ba)
    (hval : min (U a) ((tofP - (Ab + (∑ k, (N c k : ℝ)) * L c) - Da) / Wa) = val)
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | Q T}.Nonempty) :
    IsGreatest ((fun T ↦ T a k₀) '' {T ∈ EnvelopePolytope L U n_p N tofP | Q T}) val := by
  have htsum : ∀ T ∈ EnvelopePolytope L U n_p N tofP,
      (∑ k, (N a k : ℝ) * T a k) + (∑ k, (N b k : ℝ) * T b k) + (∑ k, (N c k : ℝ) * T c k) = tofP :=
    fun T hT ↦ (sum_of_isPerm3 habc fun i ↦ ∑ k, (N i k : ℝ) * T i k).symm.trans hT.2.2
  obtain ⟨T₀, hT₀, hQT₀⟩ := hslice; obtain ⟨hPa₀, hPb₀⟩ := (hQ T₀).mp hQT₀
  obtain ⟨sb, hsb, sc, hsc, hsa, htot⟩ := split_three_sums_max
    (hPa_sum _ _ (envelopePolytope_block_mem hT₀ a) hPa₀)
    (hPb_sum _ _ (envelopePolytope_block_mem hT₀ b) hPb₀) (monoBlock_sum_bounds
      (fun _ ↦ Nat.cast_nonneg _) (envelopePolytope_block_mem hT₀ c)) (htsum T₀ hT₀)
  obtain ⟨xa, hxa, hPxa, hxak⟩ := (hPa_max _ hsa).2; obtain ⟨xb, hxb, hPxb⟩ := hPb_ex sb hsb
  obtain ⟨xc, hxc⟩ := (monoBlock_nonempty_iff (hLU c) (fun _ ↦ Nat.cast_nonneg _) sc).mpr hsc
  obtain ⟨Tw, hTw, hTa, hTb, _⟩ := exists_tuple_of_isPerm3 habc hxa hxb hxc htot
  refine ⟨⟨Tw, ⟨hTw, (hQ Tw).mpr ⟨hTa ▸ hPxa, hTb ▸ hPxb⟩⟩,
    by change Tw a k₀ = val; rw [hTa, hxak, min_div_of_ge hWa hBD, hval]⟩, ?_⟩
  rintro _ ⟨T, ⟨hT, hQT⟩, rfl⟩; obtain ⟨hPa, hPb⟩ := (hQ T).mp hQT
  have hub := (hPa_max _ (hPa_sum _ _ (envelopePolytope_block_mem hT a) hPa)).1
    (T a) (envelopePolytope_block_mem hT a) hPa
  have hSb := (hPb_sum _ _ (envelopePolytope_block_mem hT b) hPb).1
  have hSc := (monoBlock_sum_bounds (fun _ ↦ Nat.cast_nonneg _) (envelopePolytope_block_mem hT c)).1
  rw [← hval]; exact le_trans hub (min_le_min_left (U a)
    ((div_le_div_iff_of_pos_right hWa).mpr (by linarith [htsum T hT])))

/-! ### Closed-form three-anchor solution envelope corner equations -/
section ThreeAnchorCorners
variable (L U : Fin 3 → ℝ) (n_p : Fin 3 → ℕ) (N : (i : Fin 3) → Fin (n_p i) → ℕ) (tofP : ℝ)
/-- Upper-bound cross-anchor time sum $C_1 = \sum_k N_{2,k} U_2 + \sum_k N_{3,k} U_3$. -/
def envConstC1 : ℝ := (∑ k, (N 1 k : ℝ) * U 1) + ∑ k, (N 2 k : ℝ) * U 2
lemma envConstC1_def : envConstC1 U n_p N = (∑ k, (N 1 k : ℝ) * U 1) +
    ∑ k, (N 2 k : ℝ) * U 2 := by rfl
/-- Lower-bound cross-anchor time sum $C_2 = \sum_k N_{2,k} L_2 + \sum_k N_{3,k} L_3$. -/
def envConstC2 : ℝ := (∑ k, (N 1 k : ℝ) * L 1) + ∑ k, (N 2 k : ℝ) * L 2
lemma envConstC2_def : envConstC2 L n_p N = (∑ k, (N 1 k : ℝ) * L 1) +
    ∑ k, (N 2 k : ℝ) * L 2 := by rfl
/-- Lower-bound cross-anchor time sum $C_{3,q} = \sum_k N_{1,k} L_1 + \sum_k N_{q,k} L_q$. -/
def envConstC3 (q : Fin 3) : ℝ := (∑ k, (N 0 k : ℝ) * L 0) + ∑ k, (N q k : ℝ) * L q
lemma envConstC3_def (q : Fin 3) :
    envConstC3 L n_p N q = (∑ k, (N 0 k : ℝ) * L 0) + ∑ k, (N q k : ℝ) * L q := by rfl
/-- Upper-bound cross-anchor time sum $C_{4,q} = \sum_{k > 0} N_{1,k} U_1 + \sum_k N_{q,k} U_q$. -/
def envConstC4 (q : Fin 3) : ℝ := (∑ k with 0 < k.val, (N 0 k : ℝ) * U 0) + ∑ k, (N q k : ℝ) * U q
lemma envConstC4_def (q : Fin 3) : envConstC4 U n_p N q =
    (∑ k with 0 < k.val, (N 0 k : ℝ) * U 0) + ∑ k, (N q k : ℝ) * U q := by rfl
/-- Closed-form minimum of `T 0 s` (`0 < s.val`) on `{T ∈ EnvelopePolytope | T 0 0 = L 0}`. -/
noncomputable def ap1SliceMin [NeZero (n_p 0)] (s : Fin (n_p 0)) : ℝ := max (L 0) ((tofP -
  (N 0 0 : ℝ) * L 0 - (∑ k with s.val < k.val, (N 0 k : ℝ) * U 0) - envConstC1 U n_p N) /
  ∑ k with 0 < k.val ∧ k.val ≤ s.val, (N 0 k : ℝ))
lemma ap1SliceMin_def [NeZero (n_p 0)] (s : Fin (n_p 0)) : ap1SliceMin L U n_p N tofP s =
    max (L 0) ((tofP - (N 0 0 : ℝ) * L 0 - (∑ k with s.val < k.val, (N 0 k : ℝ) * U 0) -
      envConstC1 U n_p N) / ∑ k with 0 < k.val ∧ k.val ≤ s.val, (N 0 k : ℝ)) := by rfl
/-- Closed-form maximum of `T 0 m` (`0 < m.val`) on `{T ∈ EnvelopePolytope | T 0 0 = L 0}`. -/
noncomputable def ap1SliceMax (m : Fin (n_p 0)) : ℝ := min (U 0) ((tofP -
  (∑ k with k.val < m.val, (N 0 k : ℝ) * L 0) - envConstC2 L n_p N) /
  ∑ k with m.val ≤ k.val, (N 0 k : ℝ))
lemma ap1SliceMax_def (m : Fin (n_p 0)) : ap1SliceMax L U n_p N tofP m = min (U 0) ((tofP -
    (∑ k with k.val < m.val, (N 0 k : ℝ) * L 0) - envConstC2 L n_p N) /
    ∑ k with m.val ≤ k.val, (N 0 k : ℝ)) := by rfl
/-- Closed-form global maximum of `T 0 0` over `EnvelopePolytope`. -/
noncomputable def ap1FirstMax : ℝ := min (U 0) ((tofP - envConstC2 L n_p N) / ∑ k, (N 0 k : ℝ))
lemma ap1FirstMax_def : ap1FirstMax L U n_p N tofP =
    min (U 0) ((tofP - envConstC2 L n_p N) / ∑ k, (N 0 k : ℝ)) := by rfl
/-- Closed-form maximum of `T i m` at `i ∈ {1, 2}` on `{T ∈ EnvelopePolytope | T 0 0 = L 0}`. -/
noncomputable def ap23SliceMax (i q : Fin 3) (m : Fin (n_p i)) : ℝ := min (U i) ((tofP -
  (∑ k with k.val < m.val, (N i k : ℝ) * L i) - envConstC3 L n_p N q) /
  ∑ k with m.val ≤ k.val, (N i k : ℝ))
lemma ap23SliceMax_def (i q : Fin 3) (m : Fin (n_p i)) : ap23SliceMax L U n_p N tofP i q m =
    min (U i) ((tofP - (∑ k with k.val < m.val, (N i k : ℝ) * L i) - envConstC3 L n_p N q) /
      ∑ k with m.val ≤ k.val, (N i k : ℝ)) := by rfl
/-- Sharp repaired closed-form minimum of `T i s` at `i ∈ {1, 2}` on `T 0 0 = L 0`. -/
noncomputable def ap23SliceMin [NeZero (n_p 0)] (i q : Fin 3) (s : Fin (n_p i)) : ℝ := max (L i)
  ((tofP - (N 0 0 : ℝ) * L 0 - (∑ k with s.val < k.val, (N i k : ℝ) * U i) -
    envConstC4 U n_p N q) / ∑ k with k.val ≤ s.val, (N i k : ℝ))
lemma ap23SliceMin_def [NeZero (n_p 0)] (i q : Fin 3) (s : Fin (n_p i)) :
    ap23SliceMin L U n_p N tofP i q s = max (L i) ((tofP - (N 0 0 : ℝ) * L 0 -
      (∑ k with s.val < k.val, (N i k : ℝ) * U i) - envConstC4 U n_p N q) /
      ∑ k with k.val ≤ s.val, (N i k : ℝ)) := by rfl
/-- Closed-form maximum of the first phasing orbit `T i 0` at anchor `i ∈ {1, 2}`. -/
noncomputable def ap23FirstMax (i q : Fin 3) : ℝ :=
  min (U i) ((tofP - envConstC3 L n_p N q) / ∑ k, (N i k : ℝ))
lemma ap23FirstMax_def (i q : Fin 3) : ap23FirstMax L U n_p N tofP i q =
    min (U i) ((tofP - envConstC3 L n_p N q) / ∑ k, (N i k : ℝ)) := by rfl
/-- Closed-form maximum of `T 0 0` when orbit `j` (`0 < j.val`) sits at `T 0 j = U 0`. -/
noncomputable def ap1Corner4MaxT1 (j : Fin (n_p 0)) : ℝ := min (U 0) ((tofP -
  (∑ k with j.val ≤ k.val, (N 0 k : ℝ) * U 0) - envConstC2 L n_p N) /
  ∑ k with k.val < j.val, (N 0 k : ℝ))
lemma ap1Corner4MaxT1_def (j : Fin (n_p 0)) : ap1Corner4MaxT1 L U n_p N tofP j = min (U 0)
    ((tofP - (∑ k with j.val ≤ k.val, (N 0 k : ℝ) * U 0) - envConstC2 L n_p N) /
      ∑ k with k.val < j.val, (N 0 k : ℝ)) := by rfl
/-- Closed-form minimum diagonal period `T 0 0 = T 0 j` at the first anchor position. -/
noncomputable def ap1Corner5Diag (j : Fin (n_p 0)) : ℝ := max (L 0) ((tofP -
  (∑ k with j.val < k.val, (N 0 k : ℝ) * U 0) - envConstC1 U n_p N) /
  ∑ k with k.val ≤ j.val, (N 0 k : ℝ))
lemma ap1Corner5Diag_def (j : Fin (n_p 0)) : ap1Corner5Diag L U n_p N tofP j = max (L 0) ((tofP -
    (∑ k with j.val < k.val, (N 0 k : ℝ) * U 0) - envConstC1 U n_p N) /
    ∑ k with k.val ≤ j.val, (N 0 k : ℝ)) := by rfl
/-- Closed-form maximum of `T 0 0` when orbit `j` at anchor `i ∈ {1, 2}` sits at `T i j = U i`. -/
noncomputable def ap23Corner4MaxT1 (i q : Fin 3) (j : Fin (n_p i)) : ℝ := min (U 0) ((tofP -
  (∑ k with j.val ≤ k.val, (N i k : ℝ) * U i) - (∑ k with k.val < j.val, (N i k : ℝ) * L i) -
  ∑ k, (N q k : ℝ) * L q) / ∑ k, (N 0 k : ℝ))
lemma ap23Corner4MaxT1_def (i q : Fin 3) (j : Fin (n_p i)) : ap23Corner4MaxT1 L U n_p N tofP i q j =
    min (U 0) ((tofP - (∑ k with j.val ≤ k.val, (N i k : ℝ) * U i) - (∑ k with k.val < j.val,
      (N i k : ℝ) * L i) - ∑ k, (N q k : ℝ) * L q) / ∑ k, (N 0 k : ℝ)) := by rfl
/-- Sharp repaired closed-form minimum of `T 0 0` when `T i j = L i` at `i ∈ {1, 2}`. -/
noncomputable def ap23Corner5MinT1 [NeZero (n_p 0)] (i q : Fin 3) (j : Fin (n_p i)) : ℝ := max (L 0)
  ((tofP - (∑ k with k.val ≤ j.val, (N i k : ℝ) * L i) - (∑ k with j.val < k.val,
    (N i k : ℝ) * U i) - (∑ k with 0 < k.val, (N 0 k : ℝ) * U 0) - ∑ k, (N q k : ℝ) * U q) /
    (N 0 0 : ℝ))
lemma ap23Corner5MinT1_def [NeZero (n_p 0)] (i q : Fin 3) (j : Fin (n_p i)) :
    ap23Corner5MinT1 L U n_p N tofP i q j = max (L 0) ((tofP -
      (∑ k with k.val ≤ j.val, (N i k : ℝ) * L i) - (∑ k with j.val < k.val, (N i k : ℝ) * U i) -
      (∑ k with 0 < k.val, (N 0 k : ℝ) * U 0) - ∑ k, (N q k : ℝ) * U q) / (N 0 0 : ℝ)) := by rfl
private lemma sum_gt_last_zero {m : ℕ} {j : Fin m} (hj : j.val + 1 = m) (f : Fin m → ℝ) :
    (∑ k with j.val < k.val, f k) = 0 :=
  Finset.sum_eq_zero fun k hk ↦ absurd (Finset.mem_filter.mp hk).2 (by have := k.isLt; omega)
private lemma sum_le_last_all {m : ℕ} {j : Fin m} (hj : j.val + 1 = m) (f : Fin m → ℝ) :
    (∑ k with k.val ≤ j.val, f k) = ∑ k, f k := Finset.sum_congr (by ext k; simp; omega)
  fun _ _ ↦ rfl
private lemma sum_pos_split_le {n : ℕ} {s : Fin n} (hs : 0 < s.val) (f : Fin n → ℝ) :
    (∑ k with 0 < k.val ∧ k.val ≤ s.val, f k) + (∑ k with s.val < k.val, f k) =
      ∑ k with 0 < k.val, f k := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.filter (fun k : Fin n ↦ 0 < k.val) Finset.univ) (fun k ↦ k.val ≤ s.val)]
  refine congrArg₂ (· + ·) (Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl)
    (Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      fun _ _ ↦ rfl)
/-- At the final orbit `s` (`s.val + 1 = n_p 0`), `ap1SliceMin` drops the empty upper-tail sum. -/
theorem ap1SliceMin_last [NeZero (n_p 0)] {s : Fin (n_p 0)} (hlast : s.val + 1 = n_p 0) :
    ap1SliceMin L U n_p N tofP s = max (L 0)
      ((tofP - (N 0 0 : ℝ) * L 0 - envConstC1 U n_p N) / ∑ k with 0 < k.val, (N 0 k : ℝ)) := by
  rw [ap1SliceMin_def, sum_gt_last_zero hlast, sub_zero]
  refine congrArg (max (L 0)) (congrArg (_ / ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl))
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := k.isLt; omega
/-- At the final orbit `s` (`s.val + 1 = n_p i`), `ap23SliceMin` drops the empty upper-tail sum. -/
theorem ap23SliceMin_last [NeZero (n_p 0)] (i q : Fin 3) {s : Fin (n_p i)}
    (hlast : s.val + 1 = n_p i) : ap23SliceMin L U n_p N tofP i q s =
      max (L i) ((tofP - (N 0 0 : ℝ) * L 0 - envConstC4 U n_p N q) / ∑ k, (N i k : ℝ)) := by
  rw [ap23SliceMin_def, sum_gt_last_zero hlast, sub_zero, sum_le_last_all hlast]
/-- At the final orbit `j` (`j.val + 1 = n_p 0`), `ap1Corner5Diag` drops the empty tail sum. -/
theorem ap1Corner5Diag_last {j : Fin (n_p 0)} (hlast : j.val + 1 = n_p 0) :
    ap1Corner5Diag L U n_p N tofP j = max (L 0) ((tofP - envConstC1 U n_p N) / ∑ k, (N 0 k : ℝ)) :=
  by rw [ap1Corner5Diag_def, sum_gt_last_zero hlast, sub_zero, sum_le_last_all hlast]
/-- At the final orbit `j` (`j.val + 1 = n_p i`), `ap23Corner5MinT1` drops the empty `k > j` sum. -/
theorem ap23Corner5MinT1_last [NeZero (n_p 0)] (i q : Fin 3) {j : Fin (n_p i)}
    (hlast : j.val + 1 = n_p i) : ap23Corner5MinT1 L U n_p N tofP i q j = max (L 0) ((tofP -
      (∑ k, (N i k : ℝ) * L i) - (∑ k with 0 < k.val, (N 0 k : ℝ) * U 0) -
        ∑ k, (N q k : ℝ) * U q) / (N 0 0 : ℝ)) := by
  rw [ap23Corner5MinT1_def, sum_gt_last_zero hlast, sub_zero, sum_le_last_all hlast]
variable {L U n_p N tofP}
private lemma isPerm3_hiq {i q : Fin 3} (hiq : (i = 1 ∧ q = 2) ∨ (i = 2 ∧ q = 1)) :
    IsPerm3 i 0 q ∧ IsPerm3 0 i q := by
  rcases hiq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), Or.inl ⟨rfl, rfl, rfl⟩⟩,
    ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩]
private lemma monoBlock_true_ex {n : ℕ} {L U : ℝ} (hLU : L ≤ U) {w : Fin n → ℝ}
    (hw : ∀ k, 0 ≤ w k) : ∀ S ∈ Set.Icc ((∑ k, w k) * L) ((∑ k, w k) * U),
      ∃ y ∈ MonoBlock L U w S, True :=
  fun S hS ↦ let ⟨y, hy⟩ := (monoBlock_nonempty_iff hLU hw S).mpr hS; ⟨y, hy, trivial⟩
private lemma threeBlock_eval_min (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k) {a b c : Fin 3}
    (habc : IsPerm3 a b c) (s : Fin (n_p a)) {Pb : (Fin (n_p b) → ℝ) → Prop} {Ab Bb val : ℝ}
    (hPb_sum : ∀ x S, x ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S → Pb x → S ∈ Set.Icc Ab Bb)
    (hPb_ex : ∀ S ∈ Set.Icc Ab Bb, ∃ y ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S, Pb y)
    (hval : max (L a) ((tofP - (Bb + (∑ k, (N c k : ℝ)) * U c) -
      (∑ k with s.val < k.val, (N a k : ℝ)) * U a) / ∑ k with k.val ≤ s.val, (N a k : ℝ)) = val)
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | Pb (T b)}.Nonempty) :
    IsLeast ((fun T ↦ T a s) '' {T ∈ EnvelopePolytope L U n_p N tofP | Pb (T b)}) val := by
  have hw : ∀ i k, 0 < (N i k : ℝ) := fun i k ↦ Nat.cast_pos.mpr (hN i k)
  have hgt_nn : 0 ≤ ∑ k with s.val < k.val, (N a k : ℝ) := Finset.sum_nonneg fun k _ ↦ (hw a k).le
  refine threeBlock_isLeast hLU habc s (Pa := fun _ ↦ True) (Pb := Pb)
    (fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun k ↦ (hw a k).le) hx)
    (fun S hS ↦ let ⟨⟨y, hy, hys⟩, hlb⟩ := isLeast_monoBlock_eval (hLU a) (hw a) hS s
                ⟨fun x hx _ ↦ hlb ⟨x, hx, rfl⟩, y, hy, trivial, hys⟩)
    hPb_sum hPb_ex (sum_filter_le_pos (hw a) s)
    (by rw [← sum_filter_le_add_gt s (fun k ↦ (N a k : ℝ))]; nlinarith [hLU a]) hval hslice
private lemma threeBlock_eval_max (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k) {a b c : Fin 3}
    (habc : IsPerm3 a b c) (m : Fin (n_p a)) {Pb : (Fin (n_p b) → ℝ) → Prop} {Ab Bb val : ℝ}
    (hPb_sum : ∀ x S, x ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S → Pb x → S ∈ Set.Icc Ab Bb)
    (hPb_ex : ∀ S ∈ Set.Icc Ab Bb, ∃ y ∈ MonoBlock (L b) (U b) (fun k ↦ (N b k : ℝ)) S, Pb y)
    (hval : min (U a) ((tofP - (Ab + (∑ k, (N c k : ℝ)) * L c) -
      (∑ k with k.val < m.val, (N a k : ℝ)) * L a) / ∑ k with m.val ≤ k.val, (N a k : ℝ)) = val)
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | Pb (T b)}.Nonempty) :
    IsGreatest ((fun T ↦ T a m) '' {T ∈ EnvelopePolytope L U n_p N tofP | Pb (T b)}) val := by
  have hw : ∀ i k, 0 < (N i k : ℝ) := fun i k ↦ Nat.cast_pos.mpr (hN i k)
  have hlt_nn : 0 ≤ ∑ k with k.val < m.val, (N a k : ℝ) := Finset.sum_nonneg fun k _ ↦ (hw a k).le
  refine threeBlock_isGreatest hLU habc m (Pa := fun _ ↦ True) (Pb := Pb)
    (fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun k ↦ (hw a k).le) hx)
    (fun S hS ↦ let ⟨⟨y, hy, hym⟩, hub⟩ := isGreatest_monoBlock_eval (hLU a) (hw a) hS m
                ⟨fun x hx _ ↦ hub ⟨x, hx, rfl⟩, y, hy, trivial, hym⟩)
    hPb_sum hPb_ex (sum_filter_ge_pos (hw a) m)
    (by rw [← sum_filter_lt_add_ge m (fun k ↦ (N a k : ℝ))]; nlinarith [hLU a]) hval hslice
/-- **First-AP Leftmost Minimum**: exact `IsLeast` of `T 0 s` (`0 < s.val`) on `T 0 0 = L 0`. -/
theorem isLeast_ap1SliceMin [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {s : Fin (n_p 0)} (hs : 0 < s.val)
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0}.Nonempty) : IsLeast
      ((fun T ↦ T 0 s) '' {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0})
      (ap1SliceMin L U n_p N tofP s) := by
  have hw : ∀ i k, 0 < (N i k : ℝ) := fun i k ↦ Nat.cast_pos.mpr (hN i k)
  have hWa : 0 < ∑ k with 0 < k.val ∧ k.val ≤ s.val, (N 0 k : ℝ) := lt_of_lt_of_le (hw 0 s)
    (Finset.single_le_sum (fun k _ ↦ (hw 0 k).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs,
      le_rfl⟩))
  have hgt_nn : 0 ≤ ∑ k with s.val < k.val, (N 0 k : ℝ) := Finset.sum_nonneg fun k _ ↦ (hw 0 k).le
  refine threeBlock_isLeast hLU (Or.inl ⟨rfl, rfl, rfl⟩) s
    (Pa := fun x ↦ x 0 = L 0) (Pb := fun _ ↦ True) (fun _ ↦ ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩)
    (fun _ _ hx hx0 ↦ monoBlock_pin_lower_bounds (fun k ↦ (hw 0 k).le) hx hx0)
    (fun _ hS ↦ by simpa only [sub_sub] using exists_monoBlock_pin_zero_min (hLU 0) (hw 0) hs hS)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun k ↦ (hw 1 k).le) hx)
    (monoBlock_true_ex (hLU 1) (fun k ↦ (hw 1 k).le)) hWa (by
      rw [← sum_zero_add_pos (fun k ↦ (N 0 k : ℝ)), ← sum_pos_split_le hs (fun k ↦ (N 0 k : ℝ))]
      nlinarith [hLU 0]) ?_ hslice
  rw [ap1SliceMin_def, envConstC1_def]; simp only [Finset.sum_mul]
  exact congrArg (max (L 0)) (congrArg (· / _) (by ring))
/-- **First-AP Leftmost Maximum**: exact `IsGreatest` of `T 0 m` (`0 < m.val`) on `T 0 0 = L 0`. -/
theorem isGreatest_ap1SliceMax [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {m : Fin (n_p 0)} (hm : 0 < m.val)
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0}.Nonempty) : IsGreatest
      ((fun T ↦ T 0 m) '' {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0})
      (ap1SliceMax L U n_p N tofP m) := by
  have hw : ∀ i k, 0 < (N i k : ℝ) := fun i k ↦ Nat.cast_pos.mpr (hN i k)
  have hge : (N 0 0 : ℝ) ≤ ∑ k with k.val < m.val, (N 0 k : ℝ) := Finset.single_le_sum
    (fun k _ ↦ (hw 0 k).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hm⟩)
  refine threeBlock_isGreatest hLU (Or.inl ⟨rfl, rfl, rfl⟩) m
    (Pa := fun x ↦ x 0 = L 0) (Pb := fun _ ↦ True) (fun _ ↦ ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩)
    (fun _ _ hx hx0 ↦ monoBlock_pin_lower_bounds (fun k ↦ (hw 0 k).le) hx hx0)
    (fun _ hS ↦ exists_monoBlock_pin_zero_max (hLU 0) (hw 0) hm hS)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun k ↦ (hw 1 k).le) hx)
    (monoBlock_true_ex (hLU 1) (fun k ↦ (hw 1 k).le)) (sum_filter_ge_pos (hw 0) m) (by
      rw [sum_val_le_zero_fin, sum_val_gt_zero_fin]
      have hid : (∑ k with 0 < k.val, (N 0 k : ℝ)) = (∑ k with k.val < m.val, (N 0 k : ℝ)) +
          (∑ k with m.val ≤ k.val, (N 0 k : ℝ)) - (N 0 0 : ℝ) := by
        linarith [sum_filter_lt_add_ge m fun k ↦ (N 0 k : ℝ),
          sum_zero_add_pos fun k ↦ (N 0 k : ℝ)]
      have hsub : (∑ k with 0 < k.val, (N 0 k : ℝ)) * U 0 + (N 0 0 : ℝ) * L 0 -
          ((∑ k with m.val ≤ k.val, (N 0 k : ℝ)) * U 0 +
            (∑ k with k.val < m.val, (N 0 k : ℝ)) * L 0) =
          ((∑ k with k.val < m.val, (N 0 k : ℝ)) - (N 0 0 : ℝ)) * (U 0 - L 0) := by rw [hid]; ring
      linarith [mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (hLU 0))]) ?_ hslice
  rw [ap1SliceMax_def, envConstC2_def]; simp only [Finset.sum_mul]
  exact congrArg (min (U 0)) (congrArg (· / _) (by ring))
/-- **First-AP Rightmost Maximum**: exact `IsGreatest` of `T 0 0` over `EnvelopePolytope`. -/
theorem isGreatest_ap1FirstMax [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    (hpoly : (EnvelopePolytope L U n_p N tofP).Nonempty) : IsGreatest
      ((fun T ↦ T 0 0) '' EnvelopePolytope L U n_p N tofP) (ap1FirstMax L U n_p N tofP) := by
  have heq := (Set.sep_true (s := EnvelopePolytope L U n_p N tofP)).symm
  rw [heq]; refine threeBlock_eval_max hLU hN (Or.inl ⟨rfl, rfl, rfl⟩) 0 (Pb := fun _ ↦ True)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun _ ↦ Nat.cast_nonneg _) hx)
    (monoBlock_true_ex (hLU 1) (fun _ ↦ Nat.cast_nonneg _)) ?_ (heq ▸ hpoly)
  rw [ap1FirstMax_def, envConstC2_def]; simp [Finset.sum_mul]
/-- **Second/Third-AP Leftmost Maximum**: exact `IsGreatest` of `T i m` on `T 0 0 = L 0`. -/
theorem isGreatest_ap23SliceMax [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {i q : Fin 3} (hiq : (i = 1 ∧ q = 2) ∨ (i = 2 ∧ q = 1)) (m : Fin (n_p i))
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0}.Nonempty) : IsGreatest
      ((fun T ↦ T i m) '' {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0})
      (ap23SliceMax L U n_p N tofP i q m) := by
  refine threeBlock_eval_max hLU hN (isPerm3_hiq hiq).1 m (Pb := fun x ↦ x 0 = L 0)
    (fun _ _ hx hx0 ↦ monoBlock_pin_lower_bounds (fun _ ↦ Nat.cast_nonneg _) hx hx0)
    (fun _ hS ↦ exists_monoBlock_pin_lower (hLU 0) (fun k ↦ Nat.cast_pos.mpr (hN 0 k)) hS) ?_ hslice
  rw [ap23SliceMax_def, envConstC3_def]; simp only [Finset.sum_mul]
  exact congrArg (min (U i)) (congrArg (· / _) (by ring))
/-- **Second/Third-AP Leftmost Minimum (Repaired)**: exact `IsLeast` of `T i s` on `T 0 0 = L 0`. -/
theorem isLeast_ap23SliceMin [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {i q : Fin 3} (hiq : (i = 1 ∧ q = 2) ∨ (i = 2 ∧ q = 1)) (s : Fin (n_p i))
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0}.Nonempty) : IsLeast
      ((fun T ↦ T i s) '' {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0})
      (ap23SliceMin L U n_p N tofP i q s) := by
  refine threeBlock_eval_min hLU hN (isPerm3_hiq hiq).1 s (Pb := fun x ↦ x 0 = L 0)
    (fun _ _ hx hx0 ↦ monoBlock_pin_lower_bounds (fun _ ↦ Nat.cast_nonneg _) hx hx0)
    (fun _ hS ↦ exists_monoBlock_pin_lower (hLU 0) (fun k ↦ Nat.cast_pos.mpr (hN 0 k)) hS) ?_ hslice
  rw [sum_val_le_zero_fin, sum_val_gt_zero_fin, ap23SliceMin_def, envConstC4_def]
  simp only [Finset.sum_mul]; exact congrArg (max (L i)) (congrArg (· / _) (by ring))
/-- **Second/Third-AP First-Orbit Maximum**: exact `IsGreatest` of `T i 0` on `T 0 0 = L 0`. -/
theorem isGreatest_ap23FirstMax [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {i q : Fin 3} [NeZero (n_p i)] (hiq : (i = 1 ∧ q = 2) ∨ (i = 2 ∧ q = 1))
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0}.Nonempty) : IsGreatest
      ((fun T ↦ T i 0) '' {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = L 0})
      (ap23FirstMax L U n_p N tofP i q) := by
  rw [show ap23FirstMax L U n_p N tofP i q = ap23SliceMax L U n_p N tofP i q 0 by
    rw [ap23FirstMax_def, ap23SliceMax_def]; simp]
  exact isGreatest_ap23SliceMax hLU hN hiq 0 hslice
/-- Global maximum of `T i 0` over `EnvelopePolytope` coincides with `ap23FirstMax`. -/
theorem isGreatest_ap23FirstMax_unconstrained (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {i q : Fin 3} [NeZero (n_p i)] (hiq : (i = 1 ∧ q = 2) ∨ (i = 2 ∧ q = 1))
    (hpoly : (EnvelopePolytope L U n_p N tofP).Nonempty) : IsGreatest
      ((fun T ↦ T i 0) '' EnvelopePolytope L U n_p N tofP) (ap23FirstMax L U n_p N tofP i q) := by
  have heq := (Set.sep_true (s := EnvelopePolytope L U n_p N tofP)).symm
  rw [heq]; refine threeBlock_eval_max hLU hN (isPerm3_hiq hiq).1 0 (Pb := fun _ ↦ True)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun _ ↦ Nat.cast_nonneg _) hx)
    (monoBlock_true_ex (hLU 0) (fun _ ↦ Nat.cast_nonneg _)) ?_ (heq ▸ hpoly)
  rw [ap23FirstMax_def, envConstC3_def]; simp [Finset.sum_mul]
/-- **First-AP Upper Corner (Corner 4)**: exact `IsGreatest` of `T 0 0` on `T 0 j = U 0`. -/
theorem isGreatest_ap1Corner4MaxT1 [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {j : Fin (n_p 0)} (hj : 0 < j.val)
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T 0 j = U 0}.Nonempty) : IsGreatest
      ((fun T ↦ T 0 0) '' {T ∈ EnvelopePolytope L U n_p N tofP | T 0 j = U 0})
      (ap1Corner4MaxT1 L U n_p N tofP j) := by
  have hw : ∀ i k, 0 < (N i k : ℝ) := fun i k ↦ Nat.cast_pos.mpr (hN i k)
  let W₁ := ∑ k with k.val < j.val, (N 0 k : ℝ); let W₂ := ∑ k with j.val ≤ k.val, (N 0 k : ℝ)
  have hW₁ : 0 < W₁ := lt_of_lt_of_le (hw 0 0) (Finset.single_le_sum (fun k _ ↦ (hw 0 k).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa only [Fin.val_zero] using hj⟩))
  have hW_sum := sum_filter_lt_add_ge j (fun k ↦ (N 0 k : ℝ))
  refine threeBlock_isGreatest hLU (Or.inl ⟨rfl, rfl, rfl⟩) 0 (Pa := fun x ↦ x j = U 0)
    (Pb := fun _ ↦ True) (fun _ ↦ ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩)
    (Aa := W₁ * L 0 + W₂ * U 0) (Ba := (∑ k, (N 0 k : ℝ)) * U 0) (Wa := W₁) (Da := W₂ * U 0)
    (fun _ _ hx hxj ↦ monoBlock_pin_upper_bounds (fun k ↦ (hw 0 k).le) hx hxj)
    (fun S hS ↦ ⟨fun x hx hxj ↦ ?_, ?_⟩)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun k ↦ (hw 1 k).le) hx)
    (monoBlock_true_ex (hLU 1) (fun k ↦ (hw 1 k).le)) hW₁
    (by dsimp [W₁, W₂]; rw [← hW_sum]; linarith) ?_ hslice
  · rw [mem_monoBlock_iff] at hx; refine le_min (hx.2.1 0).2 ((le_div_iff₀ hW₁).mpr ?_)
    have h1 : W₁ * x 0 ≤ ∑ k with k.val < j.val, (N 0 k : ℝ) * x k := by
      dsimp [W₁]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx.1 (Fin.zero_le k)) (hw 0 k).le
    have h2 : W₂ * U 0 ≤ ∑ k with j.val ≤ k.val, (N 0 k : ℝ) * x k := by
      dsimp [W₂]; rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (hxj ▸ hx.1 (Finset.mem_filter.mp hk).2) (hw 0 k).le
    linarith [sum_filter_lt_add_ge j (fun k ↦ (N 0 k : ℝ) * x k), hx.2.2]
  · obtain ⟨y, hy, hyj, hy0⟩ := exists_monoBlock_pin_upper (hLU 0) (hw 0) hS
    have hraw : (S - W₂ * U 0) / W₁ ≤ U 0 :=
      (div_le_iff₀ hW₁).mpr (by dsimp [W₁, W₂]; rw [← hW_sum] at hS; linarith [hS.2])
    have hy0' := hy0 hj; rw [show (⟨0, j.pos⟩ : Fin (n_p 0)) = 0 from Fin.ext rfl] at hy0'
    exact ⟨y, hy, hyj, hy0'.trans (min_eq_right hraw).symm⟩
  · rw [ap1Corner4MaxT1_def, envConstC2_def]; dsimp [W₁, W₂]; simp only [Finset.sum_mul]
    exact congrArg (min (U 0)) (congrArg (· / _) (by ring))
/-- **First-AP Diagonal Corner (Corner 5)**: exact `IsLeast` of `T 0 0` on `T 0 0 = T 0 j`. -/
theorem isLeast_ap1Corner5Diag [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    (j : Fin (n_p 0)) (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = T 0 j}.Nonempty) :
    IsLeast ((fun T ↦ T 0 0) '' {T ∈ EnvelopePolytope L U n_p N tofP | T 0 0 = T 0 j})
      (ap1Corner5Diag L U n_p N tofP j) := by
  have hw : ∀ i k, 0 < (N i k : ℝ) := fun i k ↦ Nat.cast_pos.mpr (hN i k)
  have hgt_nn : 0 ≤ ∑ k with j.val < k.val, (N 0 k : ℝ) := Finset.sum_nonneg fun k _ ↦ (hw 0 k).le
  refine threeBlock_isLeast hLU (Or.inl ⟨rfl, rfl, rfl⟩) 0 (Pa := fun x ↦ x 0 = x j)
    (Pb := fun _ ↦ True) (fun _ ↦ ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun k ↦ (hw 0 k).le) hx) (fun S hS ↦ by
      obtain ⟨hlb, y, hy, hpre⟩ := exists_monoBlock_prefix_eq_min (hLU 0) (hw 0) hS j
      exact ⟨fun x hx hxj ↦ hxj ▸ hlb x hx, y, hy,
        (hpre 0 (by simp)).trans (hpre j le_rfl).symm, hpre 0 (by simp)⟩)
    (fun _ _ hx _ ↦ monoBlock_sum_bounds (fun k ↦ (hw 1 k).le) hx)
    (monoBlock_true_ex (hLU 1) (fun k ↦ (hw 1 k).le)) (sum_filter_le_pos (hw 0) j)
    (by rw [← sum_filter_le_add_gt j (fun k ↦ (N 0 k : ℝ))]; nlinarith [hLU 0]) ?_ hslice
  rw [ap1Corner5Diag_def, envConstC1_def]; simp only [Finset.sum_mul]
  exact congrArg (max (L 0)) (congrArg (· / _) (by ring))
/-- **Second/Third-AP Upper Corner (Corner 4)**: exact `IsGreatest` of `T 0 0` on `T i j = U i`. -/
theorem isGreatest_ap23Corner4MaxT1 [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {i q : Fin 3} (hiq : (i = 1 ∧ q = 2) ∨ (i = 2 ∧ q = 1)) (j : Fin (n_p i))
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T i j = U i}.Nonempty) : IsGreatest
      ((fun T ↦ T 0 0) '' {T ∈ EnvelopePolytope L U n_p N tofP | T i j = U i})
      (ap23Corner4MaxT1 L U n_p N tofP i q j) := by
  refine threeBlock_eval_max hLU hN (isPerm3_hiq hiq).2 0 (Pb := fun x ↦ x j = U i)
    (fun _ _ hx hxj ↦ monoBlock_pin_upper_bounds (fun _ ↦ Nat.cast_nonneg _) hx hxj)
    (fun _ hS ↦ let ⟨y, hy, hyj, _⟩ := exists_monoBlock_pin_upper (hLU i) (fun k ↦
      Nat.cast_pos.mpr (hN i k)) hS; ⟨y, hy, hyj⟩) ?_ hslice
  rw [ap23Corner4MaxT1_def]; simp only [Fin.val_zero, Nat.not_lt_zero, Finset.filter_false,
    Finset.sum_empty, zero_mul, sub_zero, zero_le, Finset.filter_true, Finset.sum_mul]
  exact congrArg (min (U 0)) (congrArg (· / _) (by ring))
/-- **Second/Third-AP Lower Corner (Corner 5)**: exact `IsLeast` of `T 0 0` on `T i j = L i`. -/
theorem isLeast_ap23Corner5MinT1 [NeZero (n_p 0)] (hLU : ∀ i, L i ≤ U i) (hN : ∀ i k, 1 ≤ N i k)
    {i q : Fin 3} (hiq : (i = 1 ∧ q = 2) ∨ (i = 2 ∧ q = 1)) (j : Fin (n_p i))
    (hslice : {T ∈ EnvelopePolytope L U n_p N tofP | T i j = L i}.Nonempty) : IsLeast
      ((fun T ↦ T 0 0) '' {T ∈ EnvelopePolytope L U n_p N tofP | T i j = L i})
      (ap23Corner5MinT1 L U n_p N tofP i q j) := by
  refine threeBlock_eval_min hLU hN (isPerm3_hiq hiq).2 0 (Pb := fun x ↦ x j = L i)
    (fun _ _ hx hxj ↦ monoBlock_pin_lower_bounds (fun _ ↦ Nat.cast_nonneg _) hx hxj)
    (fun _ hS ↦ exists_monoBlock_pin_lower (hLU i) (fun k ↦ Nat.cast_pos.mpr (hN i k)) hS) ?_ hslice
  rw [sum_val_le_zero_fin, sum_val_gt_zero_fin, ap23Corner5MinT1_def]
  simp only [Finset.sum_mul]; exact congrArg (max (L 0)) (congrArg (· / _) (by ring))
end ThreeAnchorCorners
/-! ### Compiled-source literal formulas and separating counterexamples on genuine 3D chains -/
section Counterexamples
variable (L U : Fin 3 → ℝ) (n_p : Fin 3 → ℕ) (N : (i : Fin 3) → Fin (n_p i) → ℕ) (tofP : ℝ)
/-- Paper's literal unclamped expression for the minimum of `T i s` on `T 0 0 = L 0`. -/
noncomputable def paperLiteralA4Min [NeZero (n_p 0)] (i q : Fin 3) (s : Fin (n_p i)) : ℝ :=
  (tofP - (N 0 0 : ℝ) * L 0 - ((n_p 1 - (s.val + 1) : ℕ) : ℝ) * (N i ⟨n_p i - 1,
    Nat.sub_lt s.pos zero_lt_one⟩ : ℝ) * U i - envConstC4 U n_p N q) /
    ∑ k with k.val ≤ s.val, (N i k : ℝ)
lemma paperLiteralA4Min_def [NeZero (n_p 0)] (i q : Fin 3) (s : Fin (n_p i)) :
    paperLiteralA4Min L U n_p N tofP i q s = (tofP - (N 0 0 : ℝ) * L 0 - ((n_p 1 -
      (s.val + 1) : ℕ) : ℝ) * (N i ⟨n_p i - 1, Nat.sub_lt s.pos zero_lt_one⟩ : ℝ) * U i -
      envConstC4 U n_p N q) / ∑ k with k.val ≤ s.val, (N i k : ℝ) := by rfl
/-- Paper's literal unclamped formula (Eq. `(A9)`) for the minimum of `T 0 0` when
`T 1 j = L 1`. -/
noncomputable def paperLiteralA9MinT1 (j : Fin (n_p 1)) : ℝ :=
  (tofP - (∑ k with k.val ≤ j.val, (N 1 k : ℝ) * L 1) - (∑ k with j.val < k.val,
    (N 1 k : ℝ) * U 1) - U 0 - ∑ k, (N 2 k : ℝ) * U 2) /
    ∑ k with k.val + 1 < n_p 0, (N 0 k : ℝ)
lemma paperLiteralA9MinT1_def (j : Fin (n_p 1)) : paperLiteralA9MinT1 L U n_p N tofP j =
    (tofP - (∑ k with k.val ≤ j.val, (N 1 k : ℝ) * L 1) - (∑ k with j.val < k.val,
      (N 1 k : ℝ) * U 1) - U 0 - ∑ k, (N 2 k : ℝ) * U 2) /
      ∑ k with k.val + 1 < n_p 0, (N 0 k : ℝ) := by rfl
end Counterexamples
private lemma mid_mem_Ioo {a b : ℝ} (h : a < b) : (a + b) / 2 ∈ Set.Ioo a b :=
  ⟨by linarith, by linarith⟩
private lemma monoBlock_one_mem {L U a : ℝ} (ha : a ∈ Set.Icc L U) (w : Fin 1 → ℝ) :
    ![a] ∈ MonoBlock L U w (w 0 * a) := ⟨fun k₁ k₂ _ ↦ by fin_cases k₁; fin_cases k₂; exact le_rfl,
  fun k ↦ by fin_cases k; exact ha, by simp⟩
private lemma monoBlock_two_mem {L U a b : ℝ} (hab : a ≤ b) (ha : a ∈ Set.Icc L U)
    (hb : b ∈ Set.Icc L U) (w : Fin 2 → ℝ) : ![a, b] ∈ MonoBlock L U w (w 0 * a + w 1 * b) :=
  ⟨fun k₁ k₂ hk ↦ by fin_cases k₁ <;> fin_cases k₂; exacts [le_rfl, hab, absurd hk (by decide),
    le_rfl], fun k ↦ by fin_cases k <;> [exact ha; exact hb], by simp [Fin.sum_univ_two]⟩
private lemma monoBlock_three_mem {L U a b : ℝ} (hab : a ≤ b) (ha : a ∈ Set.Icc L U)
    (hb : b ∈ Set.Icc L U) (w : Fin 3 → ℝ) :
    ![a, b, b] ∈ MonoBlock L U w (w 0 * a + w 1 * b + w 2 * b) :=
  ⟨fun k₁ k₂ hk ↦ by
    fin_cases k₁ <;> fin_cases k₂
    exacts [le_rfl, hab, hab, absurd hk (by decide), le_rfl, le_rfl,
      absurd hk (by decide), absurd hk (by decide), le_rfl],
    fun k ↦ by fin_cases k <;> [exact ha; exact hb; exact hb], by simp [Fin.sum_univ_three]⟩
private lemma a4_eval_pair {L_c U_c : Fin 3 → ℝ} {i q : Fin 3} (hLi : L_c i < U_c i)
    {n_p : Fin 3 → ℕ} [NeZero (n_p 0)] [NeZero (n_p i)] {N : (a : Fin 3) → Fin (n_p a) → ℕ}
    (hN00 : N 0 0 = 1) (hNi0 : N i 0 = 1) (hC4 : envConstC4 U_c n_p N q = U_c 0 + U_c q)
    (tail : ℝ) (htail : (∑ k : Fin (n_p i) with (0 : Fin (n_p i)).val < k.val,
      (N i k : ℝ) * U_c i) = tail) :
    let mid := (L_c i + U_c i) / 2; let tofP := L_c 0 + U_c 0 + U_c q + mid + tail
    ap23SliceMin L_c U_c n_p N tofP i q 0 = mid ∧ paperLiteralA4Min L_c U_c n_p N tofP i q 0 =
      mid + tail - ((n_p 1 - 1 : ℕ) : ℝ) * (N i ⟨n_p i - 1, Nat.sub_lt (NeZero.pos _)
        zero_lt_one⟩ : ℝ) * U_c i := by
  intro mid tofP
  have hle : (∑ k : Fin (n_p i) with k.val ≤ (0 : Fin (n_p i)).val, (N i k : ℝ)) = 1 :=
    (sum_val_le_zero_fin _).trans (by simp [hNi0])
  refine ⟨?_, ?_⟩
  · rw [ap23SliceMin_def, hC4, hle, div_one, htail, hN00, Nat.cast_one, one_mul,
      show tofP - L_c 0 - tail - (U_c 0 + U_c q) = mid by dsimp [tofP]; ring]
    exact max_eq_right (mid_mem_Ioo hLi).1.le
  · rw [paperLiteralA4Min_def, hC4, hle, div_one, hN00, Nat.cast_one, one_mul]; dsimp [tofP]; ring
private lemma a9_eval_pair {L_c U_c : Fin 3 → ℝ} (hL0 : L_c 0 < U_c 0) {n_p : Fin 3 → ℕ}
    [NeZero (n_p 0)] [NeZero (n_p 1)] {N : (i : Fin 3) → Fin (n_p i) → ℕ}
    (hN00 : N 0 0 = 1) (hN10 : N 1 0 = 1) (hs1 : (∑ k, (N 1 k : ℝ) * L_c 1) = L_c 1)
    (hs2 : (∑ k, (N 2 k : ℝ) * U_c 2) = U_c 2) (hlast1 : (0 : Fin (n_p 1)).val + 1 = n_p 1)
    (hpos0 : (∑ k : Fin (n_p 0) with 0 < k.val, (N 0 k : ℝ) * U_c 0) = 2 * U_c 0) :
    let mid := (L_c 0 + U_c 0) / 2; let tofP := mid + 2 * U_c 0 + L_c 1 + U_c 2
    ap23Corner5MinT1 L_c U_c n_p N tofP 1 2 0 = mid ∧ paperLiteralA9MinT1 L_c U_c n_p N tofP 0 =
      (mid + U_c 0) / ∑ k : Fin (n_p 0) with k.val + 1 < n_p 0, (N 0 k : ℝ) := by
  intro mid tofP; refine ⟨?_, ?_⟩
  · rw [ap23Corner5MinT1_last L_c U_c n_p N tofP 1 2 hlast1, hs1, hs2, hpos0, hN00, Nat.cast_one,
      div_one, show tofP - L_c 1 - 2 * U_c 0 - U_c 2 = mid by dsimp [tofP]; ring]
    exact max_eq_right (mid_mem_Ioo hL0).1.le
  · rw [paperLiteralA9MinT1_def, hs2, sum_val_le_zero_fin, sum_gt_last_zero hlast1, hN10]
    exact congrArg (· / _) (by dsimp [tofP]; ring)
/-- Bound 3D Keplerian validity and strict period bounds $0 < L_i < U_i$ on `biEllipticChain3D`. -/
theorem biEllipticChain3D_one_four_eight_bounds :
    let c := biEllipticChain3D 1 1 4 8
    IsBoundKeplerChain 1 c ∧ c.initialPeriod 1 < c.targetPeriod 1 ∧
      ∀ i : Fin 3, 0 < min (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i) ∧
        min (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i) <
          max (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i) := by
  intro c; have hc := isBoundKeplerChain_biEllipticChain3D (r₀ := 1) (r_f := 4) (r_b := 8)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨hp0, _, _, hp3⟩ := segPeriod_biEllipticInclinedChain3D (mu := 1) (r₀ := 1) (r_f := 4)
    (r_b := 8) zero_lt_one zero_lt_one (by norm_num) (by norm_num) 0
  obtain ⟨hlt0, hlt1, hlt2⟩ := anchorPeriod_lt_biEllipticInclinedChain3D (mu := 1) (r₀ := 1)
    (r_f := 4) (r_b := 8) zero_lt_one zero_lt_one (by norm_num) (by norm_num) 0
  refine ⟨hc, ?_, fun i ↦ ⟨lt_min ?_ ?_, min_lt_max.mpr ?_⟩⟩
  · rw [initialPeriod_def, targetPeriod_def]; change c.segPeriod 1 0 < c.segPeriod 1 3
    rw [hp0, hp3, Dynamics.keplerPeriodOfSma_def, Dynamics.keplerPeriodOfSma_def]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      (mul_pos two_pos Real.pi_pos)
  · simpa only [anchorPeriodAt_zero] using hc.anchorPeriodAt_pos i ⟨le_rfl, zero_le_one⟩
  · simpa only [anchorPeriodAt_one] using hc.anchorPeriodAt_pos i ⟨zero_le_one, le_rfl⟩
  · fin_cases i; exacts [hlt0.ne, hlt1.ne, hlt2.ne']
/-- **Discrepancy 3 Counterexample 1**: `paperLiteralA4Min < ap23SliceMin` on `N 1 = ![1,1,2]`. -/
theorem discrepancy3_a4_multiplicity_counterexample :
    let c := biEllipticChain3D 1 1 4 8
    let L_c := fun i ↦ min (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let U_c := fun i ↦ max (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let n_p : Fin 3 → ℕ := fun i ↦ ![1, 2, 0] i + 1
    let N : (i : Fin 3) → Fin (n_p i) → ℕ
      | ⟨0, _⟩ => ![1, 1] | ⟨1, _⟩ => ![1, 1, 2] | ⟨2, _⟩ => ![1]
    n_p = ![2, 3, 1] ∧ ∃ tofP : ℝ,
      {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 0 0 = L_c 0}.Nonempty ∧
        ap23SliceMin L_c U_c n_p N tofP 1 2 0 ∈ Set.Ioo (L_c 1) (U_c 1) ∧
        IsLeast ((fun T ↦ T 1 0) '' {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 0 0 = L_c 0})
          (ap23SliceMin L_c U_c n_p N tofP 1 2 0) ∧
        paperLiteralA4Min L_c U_c n_p N tofP 1 2 0 < ap23SliceMin L_c U_c n_p N tofP 1 2 0 := by
  intro c L_c U_c n_p N; obtain ⟨_, _, hbnd⟩ := biEllipticChain3D_one_four_eight_bounds
  have hLU : ∀ i, L_c i ≤ U_c i := fun i ↦ (hbnd i).2.le
  let mid := (L_c 1 + U_c 1) / 2; let tofP := L_c 0 + U_c 0 + U_c 2 + mid + 3 * U_c 1
  have hmid : mid ∈ Set.Ioo (L_c 1) (U_c 1) := mid_mem_Ioo (hbnd 1).2
  have hslice : {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 0 0 = L_c 0}.Nonempty :=
    ⟨mkThreeAPTuple ![L_c 0, U_c 0] ![mid, U_c 1, U_c 1] ![U_c 2],
      mkThreeAPTuple_mem_envelopePolytope (monoBlock_two_mem (hLU 0) ⟨le_rfl, hLU 0⟩ ⟨hLU 0,
        le_rfl⟩ _) (monoBlock_three_mem hmid.2.le ⟨hmid.1.le, hmid.2.le⟩ ⟨hLU 1, le_rfl⟩ _)
        (monoBlock_one_mem ⟨hLU 2, le_rfl⟩ _) (by simp [N, tofP]; ring), rfl⟩
  obtain ⟨hmin, hlit⟩ := a4_eval_pair (L_c := L_c) (U_c := U_c) (i := 1) (q := 2) (hbnd 1).2
    (N := N) rfl rfl (by
      rw [envConstC4_def, Finset.sum_filter]; exact congrArg₂ HAdd.hAdd
        ((Fin.sum_univ_two _).trans (by simp [N])) ((Fin.sum_univ_one _).trans (by simp [N])))
    (3 * U_c 1) (by rw [Finset.sum_filter]; exact (Fin.sum_univ_three _).trans (by simp [N]; ring))
  exact ⟨funext fun i ↦ by fin_cases i <;> rfl, tofP, hslice, hmin ▸ hmid, isLeast_ap23SliceMin hLU
    (fun i k ↦ by fin_cases i <;> fin_cases k <;> decide) (Or.inl ⟨rfl, rfl⟩) 0 hslice,
    by rw [hlit, hmin]; simp [n_p, N]; linarith [(hbnd 1).1.trans (hbnd 1).2]⟩
/-- **Discrepancy 3 Counterexample 2**: `ap23SliceMin < paperLiteralA4Min` on `n_p = ![2,1,2]`. -/
theorem discrepancy3_a4_ap3_upper_limit_counterexample :
    let c := biEllipticChain3D 1 1 4 8
    let L_c := fun i ↦ min (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let U_c := fun i ↦ max (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let n_p : Fin 3 → ℕ := fun i ↦ ![1, 0, 1] i + 1
    let N : (i : Fin 3) → Fin (n_p i) → ℕ := fun _ _ ↦ 1
    n_p = ![2, 1, 2] ∧ ∃ tofP : ℝ,
      {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 0 0 = L_c 0}.Nonempty ∧
        ap23SliceMin L_c U_c n_p N tofP 2 1 0 ∈ Set.Ioo (L_c 2) (U_c 2) ∧
        IsLeast ((fun T ↦ T 2 0) '' {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 0 0 = L_c 0})
          (ap23SliceMin L_c U_c n_p N tofP 2 1 0) ∧
        ap23SliceMin L_c U_c n_p N tofP 2 1 0 < paperLiteralA4Min L_c U_c n_p N tofP 2 1 0 := by
  intro c L_c U_c n_p N; obtain ⟨_, _, hbnd⟩ := biEllipticChain3D_one_four_eight_bounds
  have hLU : ∀ i, L_c i ≤ U_c i := fun i ↦ (hbnd i).2.le
  let mid := (L_c 2 + U_c 2) / 2; let tofP := L_c 0 + U_c 0 + U_c 1 + mid + U_c 2
  have hmid : mid ∈ Set.Ioo (L_c 2) (U_c 2) := mid_mem_Ioo (hbnd 2).2
  have hslice : {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 0 0 = L_c 0}.Nonempty :=
    ⟨mkThreeAPTuple ![L_c 0, U_c 0] ![U_c 1] ![mid, U_c 2], mkThreeAPTuple_mem_envelopePolytope
      (monoBlock_two_mem (hLU 0) ⟨le_rfl, hLU 0⟩ ⟨hLU 0, le_rfl⟩ _) (monoBlock_one_mem ⟨hLU 1,
        le_rfl⟩ _) (monoBlock_two_mem hmid.2.le ⟨hmid.1.le, hmid.2.le⟩ ⟨hLU 2, le_rfl⟩ _)
      (by simp [N, tofP]; ring), rfl⟩
  obtain ⟨hmin, hlit⟩ := a4_eval_pair (L_c := L_c) (U_c := U_c) (i := 2) (q := 1) (hbnd 2).2
    (N := N) rfl rfl (by
      rw [envConstC4_def, Finset.sum_filter]; exact congrArg₂ HAdd.hAdd
        ((Fin.sum_univ_two _).trans (by simp [N])) ((Fin.sum_univ_one _).trans (by simp [N])))
    (U_c 2) (by rw [Finset.sum_filter]; exact (Fin.sum_univ_two _).trans (by simp [N]))
  exact ⟨funext fun i ↦ by fin_cases i <;> rfl, tofP, hslice, hmin ▸ hmid, isLeast_ap23SliceMin hLU
    (fun _ _ ↦ le_rfl) (Or.inr ⟨rfl, rfl⟩) 0 hslice,
    by rw [hmin, hlit]; simp [n_p, N]; linarith [(hbnd 2).1.trans (hbnd 2).2]⟩
/-- **Discrepancy 3 Counterexample 3a**: `paperLiteralA9MinT1 ≠ ap23Corner5MinT1` on `![1,2]`. -/
theorem discrepancy3_a9_multiplicity_counterexample :
    let c := biEllipticChain3D 1 1 4 8
    let L_c := fun i ↦ min (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let U_c := fun i ↦ max (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let n_p : Fin 3 → ℕ := fun i ↦ ![1, 0, 0] i + 1
    let N : (i : Fin 3) → Fin (n_p i) → ℕ | ⟨0, _⟩ => ![1, 2] | ⟨1, _⟩ => ![1] | ⟨2, _⟩ => ![1]
    n_p = ![2, 1, 1] ∧ ∃ tofP : ℝ,
      {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 1 0 = L_c 1}.Nonempty ∧
        ap23Corner5MinT1 L_c U_c n_p N tofP 1 2 0 ∈ Set.Ioo (L_c 0) (U_c 0) ∧
        IsLeast ((fun T ↦ T 0 0) '' {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 1 0 = L_c 1})
          (ap23Corner5MinT1 L_c U_c n_p N tofP 1 2 0) ∧
        paperLiteralA9MinT1 L_c U_c n_p N tofP 0 ≠ ap23Corner5MinT1 L_c U_c n_p N tofP 1 2 0 := by
  intro c L_c U_c n_p N; obtain ⟨_, _, hbnd⟩ := biEllipticChain3D_one_four_eight_bounds
  have hLU : ∀ i, L_c i ≤ U_c i := fun i ↦ (hbnd i).2.le
  let mid := (L_c 0 + U_c 0) / 2; let tofP := mid + 2 * U_c 0 + L_c 1 + U_c 2
  have hmid : mid ∈ Set.Ioo (L_c 0) (U_c 0) := mid_mem_Ioo (hbnd 0).2
  have hslice : {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 1 0 = L_c 1}.Nonempty :=
    ⟨mkThreeAPTuple ![mid, U_c 0] ![L_c 1] ![U_c 2], mkThreeAPTuple_mem_envelopePolytope
      (monoBlock_two_mem hmid.2.le ⟨hmid.1.le, hmid.2.le⟩ ⟨hLU 0, le_rfl⟩ _)
      (monoBlock_one_mem ⟨le_rfl, hLU 1⟩ _) (monoBlock_one_mem ⟨hLU 2, le_rfl⟩ _)
      (by simp [N, tofP]), rfl⟩
  obtain ⟨hmin, hlit⟩ := a9_eval_pair (L_c := L_c) (U_c := U_c) (hbnd 0).2 (N := N) rfl rfl
    ((Fin.sum_univ_one _).trans (by simp [N])) ((Fin.sum_univ_one _).trans (by simp [N])) rfl
    (by rw [Finset.sum_filter]; exact (Fin.sum_univ_two _).trans (by simp [N]))
  have hden : (∑ k : Fin (n_p 0) with k.val + 1 < n_p 0, (N 0 k : ℝ)) = 1 :=
    (Finset.sum_filter _ _).trans ((Fin.sum_univ_two _).trans (by simp [n_p, N]))
  exact ⟨funext fun i ↦ by fin_cases i <;> rfl, tofP, hslice, hmin ▸ hmid,
    isLeast_ap23Corner5MinT1 hLU (fun i k ↦ by fin_cases i <;> fin_cases k <;> decide)
      (Or.inl ⟨rfl, rfl⟩) 0 hslice,
    by rw [hlit, hden, div_one, hmin]; linarith [(hbnd 0).1.trans (hbnd 0).2]⟩
/-- **Discrepancy 3 Counterexample 3b**: `paperLiteralA9MinT1 ≠ ap23Corner5MinT1` for unit `N`. -/
theorem discrepancy3_a9_unit_revs_counterexample :
    let c := biEllipticChain3D 1 1 4 8
    let L_c := fun i ↦ min (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let U_c := fun i ↦ max (c.anchorPeriodZero 1 i) (c.anchorPeriodOne 1 i)
    let n_p : Fin 3 → ℕ := fun i ↦ ![2, 0, 0] i + 1
    let N : (i : Fin 3) → Fin (n_p i) → ℕ := fun _ _ ↦ 1
    n_p = ![3, 1, 1] ∧ ∃ tofP : ℝ,
      {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 1 0 = L_c 1}.Nonempty ∧
        ap23Corner5MinT1 L_c U_c n_p N tofP 1 2 0 ∈ Set.Ioo (L_c 0) (U_c 0) ∧
        paperLiteralA9MinT1 L_c U_c n_p N tofP 0 ∈ Set.Ioo (L_c 0) (U_c 0) ∧
        IsLeast ((fun T ↦ T 0 0) '' {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 1 0 = L_c 1})
          (ap23Corner5MinT1 L_c U_c n_p N tofP 1 2 0) ∧
        paperLiteralA9MinT1 L_c U_c n_p N tofP 0 ≠ ap23Corner5MinT1 L_c U_c n_p N tofP 1 2 0 := by
  intro c L_c U_c n_p N; obtain ⟨_, _, hbnd⟩ := biEllipticChain3D_one_four_eight_bounds
  have hLU : ∀ i, L_c i ≤ U_c i := fun i ↦ (hbnd i).2.le
  let mid := (L_c 0 + U_c 0) / 2; let tofP := mid + 2 * U_c 0 + L_c 1 + U_c 2
  have hmid : mid ∈ Set.Ioo (L_c 0) (U_c 0) := mid_mem_Ioo (hbnd 0).2
  have hslice : {T ∈ EnvelopePolytope L_c U_c n_p N tofP | T 1 0 = L_c 1}.Nonempty :=
    ⟨mkThreeAPTuple ![mid, U_c 0, U_c 0] ![L_c 1] ![U_c 2], mkThreeAPTuple_mem_envelopePolytope
      (monoBlock_three_mem hmid.2.le ⟨hmid.1.le, hmid.2.le⟩ ⟨hLU 0, le_rfl⟩ _)
      (monoBlock_one_mem ⟨le_rfl, hLU 1⟩ _) (monoBlock_one_mem ⟨hLU 2, le_rfl⟩ _)
      (by simp [N, tofP]; ring), rfl⟩
  obtain ⟨hmin, hlit⟩ := a9_eval_pair (L_c := L_c) (U_c := U_c) (hbnd 0).2 (N := N) rfl rfl
    ((Fin.sum_univ_one _).trans (by simp [N])) ((Fin.sum_univ_one _).trans (by simp [N])) rfl
    (by rw [Finset.sum_filter]; exact (Fin.sum_univ_three _).trans (by simp [N]; ring))
  have hden : (∑ k : Fin (n_p 0) with k.val + 1 < n_p 0, (N 0 k : ℝ)) = 2 :=
    (Finset.sum_filter _ _).trans ((Fin.sum_univ_three _).trans (by simp [n_p, N]; norm_num))
  exact ⟨funext fun i ↦ by fin_cases i <;> rfl, tofP, hslice, hmin ▸ hmid,
    by rw [hlit, hden]; exact ⟨by linarith [(hbnd 0).2], by linarith [(hbnd 0).2]⟩,
    isLeast_ap23Corner5MinT1 hLU (fun _ _ ↦ le_rfl) (Or.inl ⟨rfl, rfl⟩) 0 hslice,
    by rw [hlit, hden, hmin]; linarith [(hbnd 0).2]⟩
end Papers.arxiv_2501_01583
