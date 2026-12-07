module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Lie Zhang, Xiang Chen, Guoxiang Gu,
   "State Consensus for Discrete-time Multi-agent Systems over Time-varying Graphs",
   arXiv:1710.03398 (v2), https://arxiv.org/abs/1710.03398. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_03398.Formulation

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Main Consensus Theorems for Neutrally Stable and Neutrally Unstable MASs

Formalization of the main consensus theorems in Sections III and IV of `arXiv:1710.03398v2`:

1. **Theorem 1 — Neutrally stable multi-agent systems**:
   - `theorem1_necessity_zero` and `theorem1_necessity`: under Assumptions (A) and (L) and the
     unitary Lyapunov pair $(X, F)$ with $X = A^\top X A > 0$, $B^\top X B \le I$, and
     $F = B^\top X A$, global state consensus implies positive definiteness of the initial
     observability Gramian $O(0, T_o)$ for some $T_o > 0$, and full weak uniform observability
     when $\mathcal{L}(k)$ is periodic.
   - `theorem1_sufficiency_strong`: sharp repaired sufficiency showing that strong uniform
     observability (`IsStronglyUniformlyObservable`) guarantees exponential global state consensus.
   - `theorem1_sufficiency_finiteSwitching`: when `Set.range L` is finite, weak uniform
     observability implies strong uniform observability and therefore suffices for consensus.
2. **Theorem 2 — Neutrally unstable multi-agent systems**:
   - `are_kyp_step_ineq`: discrete-time KYP quadratic dissipation inequality for any ARE solution
     $(X, \gamma, \varepsilon_\gamma)$ with gain $F$.
   - `theorem2_consensus_neutrallyUnstable`: exponential state consensus for neutrally unstable
     MASs under the Riccati gain $F$ and small-gain persistency condition
     $\gamma \sqrt{1 - \varepsilon \mu (\overline{\mu} - \mu)} \le 1$.

## Main declarations

- `Papers.arxiv_1710_03398.theorem1_necessity_zero`
- `Papers.arxiv_1710_03398.theorem1_necessity`
- `Papers.arxiv_1710_03398.theorem1_sufficiency_strong`
- `Papers.arxiv_1710_03398.`
  `isStronglyUniformlyObservable_of_isWeaklyUniformlyObservable_of_finite_range`
- `Papers.arxiv_1710_03398.theorem1_sufficiency_finiteSwitching`
- `Papers.arxiv_1710_03398.are_kyp_step_ineq`
- `Papers.arxiv_1710_03398.theorem2_consensus_neutrallyUnstable`

## Source correspondence

Compiled source `Discrete2017_draft_one_colume.tex` (`arXiv:1710.03398v2`, Sections III & IV):
- Theorem 1 (Eqs. (12) and (19)): `theorem1_necessity_zero`, `theorem1_necessity`,
  `theorem1_sufficiency_strong`, `theorem1_sufficiency_finiteSwitching`.
- Definition $2'$ (Eq. (21)) and Theorem 2 (Eq. (24)):
  `are_kyp_step_ineq`, `theorem2_consensus_neutrallyUnstable`.
-/

public section

open Filter Matrix
open scoped Topology Kronecker ComplexOrder

namespace Papers.arxiv_1710_03398

/-! ### 1. Private quadratic-form, Kronecker, and window-decay helpers -/

section Helpers

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_self_star_nonneg x

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (x : n → ℝ) :
    x ⬝ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h i (Finset.mem_univ i))

private lemma mulVec_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) (w : m → ℝ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x

private lemma posDef_quad_eq_zero_iff {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (x : n → ℝ) : x ⬝ᵥ (P *ᵥ x) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact hP.mulVec_injective
    (by simpa using hP.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h))

private lemma posDef_quad_pos {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (P *ᵥ x) :=
  hP.dotProduct_mulVec_pos hx

private lemma exists_quad_bounds_of_posDef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : n → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ c₂ * (x ⬝ᵥ x) := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  refine ⟨c₁, c₂, hc₁, hc₂, fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using hbds () (WithLp.toLp 2 x)

private lemma kronecker_one_quad_eq {V_red S : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] (P : Matrix S S ℝ) (x : V_red × S → ℝ) :
    x ⬝ᵥ (((1 : Matrix V_red V_red ℝ) ⊗ₖ P) *ᵥ x) =
      ∑ r : V_red, (fun s ↦ x (r, s)) ⬝ᵥ (P *ᵥ fun s ↦ x (r, s)) := by
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    congrArg (x (r, s) * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Finset.sum_eq_zero, add_zero]
  · simp
  · intro r' hr'
    have hne : r ≠ r' := (Finset.ne_of_mem_erase hr').symm
    simp [hne]

private lemma kronecker_one_posDef {V_red S : Type*} [Finite V_red] [DecidableEq V_red]
    [Finite S] {P : Matrix S S ℝ} (hP : P.PosDef) :
    ((1 : Matrix V_red V_red ℝ) ⊗ₖ P).PosDef := by
  let _ := Fintype.ofFinite V_red
  let _ := Fintype.ofFinite S
  have hsymm : ((1 : Matrix V_red V_red ℝ) ⊗ₖ P).IsSymm := by
    rw [IsSymm, ← kroneckerMap_transpose, transpose_one, hP.isHermitian.isSymm.eq]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  rw [star_trivial, kronecker_one_quad_eq]
  obtain ⟨⟨r₀, s₀⟩, hrs₀⟩ : ∃ p : V_red × S, x p ≠ 0 := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun r _ ↦ posSemidef_quad_nonneg hP.posSemidef _)
    ⟨r₀, Finset.mem_univ r₀, posDef_quad_pos hP fun h0 ↦ hrs₀ (congrFun h0 s₀)⟩

private lemma kronecker_one_posSemidef {V_red S : Type*} [Finite V_red] [DecidableEq V_red]
    [Finite S] {P : Matrix S S ℝ} (hP : P.PosSemidef) :
    ((1 : Matrix V_red V_red ℝ) ⊗ₖ P).PosSemidef := by
  let _ := Fintype.ofFinite V_red
  let _ := Fintype.ofFinite S
  have hsymm : ((1 : Matrix V_red V_red ℝ) ⊗ₖ P).IsSymm := by
    rw [IsSymm, ← kroneckerMap_transpose, transpose_one, hP.isHermitian.isSymm.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  rw [star_trivial, kronecker_one_quad_eq]
  exact Finset.sum_nonneg fun r _ ↦ posSemidef_quad_nonneg hP _

private lemma kronecker_one_mulVec_apply {V_red m n : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype n] (M : Matrix m n ℝ) (x : V_red × n → ℝ) (r : V_red) :
    (fun i : m ↦ (((1 : Matrix V_red V_red ℝ) ⊗ₖ M) *ᵥ x) (r, i)) =
      M *ᵥ (fun j : n ↦ x (r, j)) := by
  ext i
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Finset.sum_eq_zero, add_zero]
  · simp
  · intro r' hr'
    have hne : r ≠ r' := (Finset.ne_of_mem_erase hr').symm
    simp [hne]

private lemma mulVec_norm_sq_le_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ i : m, ∑ j : n, M i j ^ 2) * (x ⬝ᵥ x) := by
  calc (M *ᵥ x) ⬝ᵥ (M *ᵥ x)
      = ∑ i : m, ((M *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : m, (∑ j : n, M i j ^ 2) * (x ⬝ᵥ x) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [mulVec, dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) x
    _ = (∑ i : m, ∑ j : n, M i j ^ 2) * (x ⬝ᵥ x) := by rw [← Finset.sum_mul]

private lemma norm_sq_add_le {n : Type*} [Fintype n] (x y : n → ℝ) :
    (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  have hnn : 0 ≤ (x - y) ⬝ᵥ (x - y) := dotProduct_self_nonneg (x - y)
  have hid : (x + y) ⬝ᵥ (x + y) + (x - y) ⬝ᵥ (x - y) =
      2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma norm_sq_finset_sum_le {ι n : Type*} [Fintype n] (s : Finset ι) (f : ι → n → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ (∑ i ∈ s, f i) ≤ (s.card : ℝ) * ∑ i ∈ s, (f i ⬝ᵥ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one]
    by_cases hs : s = ∅
    · subst hs; simp
    · have hcard : (0 : ℝ) < s.card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
      set S := ∑ i ∈ s, f i
      have hsq : 0 ≤ ∑ j : n, ((Real.sqrt (s.card : ℝ)) * f a j -
          (Real.sqrt (s.card : ℝ))⁻¹ * S j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hexp : ∑ j : n, ((Real.sqrt (s.card : ℝ)) * f a j -
          (Real.sqrt (s.card : ℝ))⁻¹ * S j) ^ 2 =
          (s.card : ℝ) * (f a ⬝ᵥ f a) - 2 * (f a ⬝ᵥ S) + ((s.card : ℝ)⁻¹) * (S ⬝ᵥ S) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : Real.sqrt (s.card : ℝ) ^ 2 = (s.card : ℝ) := Real.sq_sqrt hcard.le
        have h2 : ((Real.sqrt (s.card : ℝ))⁻¹) ^ 2 = (s.card : ℝ)⁻¹ := by rw [inv_pow, h1]
        have h3 : Real.sqrt (s.card : ℝ) * (Real.sqrt (s.card : ℝ))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hcard)
        calc ((Real.sqrt (s.card : ℝ)) * f a j - (Real.sqrt (s.card : ℝ))⁻¹ * S j) ^ 2
            = (Real.sqrt (s.card : ℝ) ^ 2) * (f a j * f a j) -
                2 * (Real.sqrt (s.card : ℝ) * (Real.sqrt (s.card : ℝ))⁻¹) * (f a j * S j) +
                (((Real.sqrt (s.card : ℝ))⁻¹) ^ 2) * (S j * S j) := by ring
          _ = (s.card : ℝ) * (f a j * f a j) - 2 * (f a j * S j) +
                ((s.card : ℝ)⁻¹) * (S j * S j) := by rw [h1, h2, h3]; ring
      have hquad : (f a + S) ⬝ᵥ (f a + S) = f a ⬝ᵥ f a + 2 * (f a ⬝ᵥ S) + S ⬝ᵥ S := by
        simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hS_le : (s.card : ℝ)⁻¹ * (S ⬝ᵥ S) ≤ ∑ i ∈ s, (f i ⬝ᵥ f i) :=
        (inv_mul_le_iff₀ hcard).mpr ih
      have hcoeff : (1 + (s.card : ℝ)⁻¹) * (S ⬝ᵥ S) =
          ((s.card : ℝ) + 1) * ((s.card : ℝ)⁻¹ * (S ⬝ᵥ S)) := by
        field_simp [hcard.ne']
      have hstep1 : (f a + S) ⬝ᵥ (f a + S) ≤
          ((s.card : ℝ) + 1) * (f a ⬝ᵥ f a) + (1 + (s.card : ℝ)⁻¹) * (S ⬝ᵥ S) := by linarith
      calc (f a + S) ⬝ᵥ (f a + S)
          ≤ ((s.card : ℝ) + 1) * (f a ⬝ᵥ f a) + (1 + (s.card : ℝ)⁻¹) * (S ⬝ᵥ S) := hstep1
        _ = ((s.card : ℝ) + 1) * (f a ⬝ᵥ f a) +
              ((s.card : ℝ) + 1) * ((s.card : ℝ)⁻¹ * (S ⬝ᵥ S)) := by rw [hcoeff]
        _ ≤ ((s.card : ℝ) + 1) * (f a ⬝ᵥ f a) +
              ((s.card : ℝ) + 1) * ∑ i ∈ s, (f i ⬝ᵥ f i) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hS_le (by positivity)) _
        _ = ((s.card : ℝ) + 1) * (f a ⬝ᵥ f a + ∑ i ∈ s, (f i ⬝ᵥ f i)) := by ring

private lemma reducedLaplacianM_quad_ineq {V V_red U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {L : ℕ → Matrix V V ℝ} {μ μBar : ℝ} (hL : AssumptionL L μ μBar)
    (k : ℕ) (w : V_red × U → ℝ) :
    let LHat_m := reducedLaplacianM (U := U) (reducedLaplacian frame (L k))
    μBar * ((LHat_m *ᵥ w) ⬝ᵥ (LHat_m *ᵥ w)) ≤ 2 * (w ⬝ᵥ (LHat_m *ᵥ w)) := by
  intro LHat_m
  let LHat_k := reducedLaplacian frame (L k)
  have hPSD := remark1_reducedLaplacian_ineq frame hL k
  have hmul_apply : ∀ r : V_red, ∀ u : U,
      (LHat_m *ᵥ w) (r, u) = (LHat_k *ᵥ fun r' ↦ w (r', u)) r := by
    intro r u
    simp only [LHat_m, reducedLaplacianM_def, mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    simp [LHat_k, Matrix.one_apply]
  have hnorm_sum : (LHat_m *ᵥ w) ⬝ᵥ (LHat_m *ᵥ w) =
      ∑ u : U, (LHat_k *ᵥ fun r ↦ w (r, u)) ⬝ᵥ (LHat_k *ᵥ fun r ↦ w (r, u)) := by
    simp only [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hmul_apply]
  have hcross_sum : w ⬝ᵥ (LHat_m *ᵥ w) =
      ∑ u : U, (fun r ↦ w (r, u)) ⬝ᵥ (LHat_k *ᵥ fun r ↦ w (r, u)) := by
    simp only [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hmul_apply]
  rw [hnorm_sum, hcross_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  let wu : V_red → ℝ := fun r ↦ w (r, u)
  have hq := posSemidef_quad_nonneg hPSD wu
  rw [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← mulVec_dotProduct_mulVec LHat_k wu wu,
    dotProduct_comm (LHat_k *ᵥ wu) wu, ← mulVec_mulVec,
    ← mulVec_dotProduct_mulVec LHat_k wu (LHat_k *ᵥ wu)] at hq
  linarith

private lemma reducedLaplacianM_opNorm_bound {V V_red U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {L : ℕ → Matrix V V ℝ} {μ μBar : ℝ} (hL : AssumptionL L μ μBar)
    (k : ℕ) (w : V_red × U → ℝ) :
    let LHat_m := reducedLaplacianM (U := U) (reducedLaplacian frame (L k))
    (LHat_m *ᵥ w) ⬝ᵥ (LHat_m *ᵥ w) ≤ (4 / μBar ^ 2) * (w ⬝ᵥ w) := by
  intro LHat_m
  have hμBar : 0 < μBar := lt_trans hL.1 hL.2.1
  set u := LHat_m *ᵥ w
  have hquad : μBar * (u ⬝ᵥ u) ≤ 2 * (w ⬝ᵥ u) := reducedLaplacianM_quad_ineq frame hL k w
  by_cases hu0 : u ⬝ᵥ u = 0
  · rw [hu0]
    exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg μBar)) (dotProduct_self_nonneg w)
  · have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dotProduct_self_nonneg u) (Ne.symm hu0)
    have hcs : (w ⬝ᵥ u) ^ 2 ≤ (w ⬝ᵥ w) * (u ⬝ᵥ u) := by
      have hinner : @inner ℝ (EuclideanSpace ℝ (V_red × U)) _
          (WithLp.toLp 2 w) (WithLp.toLp 2 u) = w ⬝ᵥ u := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have hnw : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (V_red × U))‖ ^ 2 = w ⬝ᵥ w := by
        simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 w)
      have hnu : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (V_red × U))‖ ^ 2 = u ⬝ᵥ u := by
        simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u)
      rw [← hinner, ← hnw, ← hnu, ← mul_pow]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _)
    have hsq : (μBar * (u ⬝ᵥ u)) ^ 2 ≤ (2 * (w ⬝ᵥ u)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hμBar.le hu_pos.le) hquad 2
    have hmul : μBar ^ 2 * (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ 4 * (w ⬝ᵥ w) * (u ⬝ᵥ u) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hμBar)]
    exact le_of_mul_le_mul_right hmul hu_pos

private lemma reducedDeltaM_quad_ineq {V V_red U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {L : ℕ → Matrix V V ℝ} {μ μBar : ℝ} (hL : AssumptionL L μ μBar)
    (k : ℕ) (y : V_red × U → ℝ) :
    let LHat_k := reducedLaplacian frame (L k)
    let Δ_m := reducedDeltaM (U := U) μ LHat_k
    let LHat_m := reducedLaplacianM (U := U) LHat_k
    (Δ_m *ᵥ y) ⬝ᵥ (Δ_m *ᵥ y) ≤
      y ⬝ᵥ y - μ * (μBar - μ) * ((LHat_m *ᵥ y) ⬝ᵥ (LHat_m *ᵥ y)) := by
  intro LHat_k Δ_m LHat_m
  have hquad := reducedLaplacianM_quad_ineq frame hL k y
  have hexp : (Δ_m *ᵥ y) ⬝ᵥ (Δ_m *ᵥ y) =
      y ⬝ᵥ y - 2 * μ * (y ⬝ᵥ (LHat_m *ᵥ y)) + μ ^ 2 * ((LHat_m *ᵥ y) ⬝ᵥ (LHat_m *ᵥ y)) := by
    have hstep : Δ_m *ᵥ y = y - μ • (LHat_m *ᵥ y) := by
      dsimp only [Δ_m, LHat_m]; rw [reducedDeltaM_def, sub_mulVec, one_mulVec, smul_mulVec]
    rw [hstep]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp]
  nlinarith [hL.1]

private lemma reducedA_isometry {V_red S : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] {A X : Matrix S S ℝ} (hlyap : X = Aᵀ * X * A) :
    (reducedA (V_red := V_red) A)ᵀ * ((1 : Matrix V_red V_red ℝ) ⊗ₖ X) *
      reducedA (V_red := V_red) A = (1 : Matrix V_red V_red ℝ) ⊗ₖ X := by
  rw [reducedA_def, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← hlyap]

private lemma reducedA_pow_quad_eq {V_red S : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] {A X : Matrix S S ℝ} (hlyap : X = Aᵀ * X * A)
    (k : ℕ) (z : V_red × S → ℝ) :
    ((reducedA (V_red := V_red) A ^ k) *ᵥ z) ⬝ᵥ
        (((1 : Matrix V_red V_red ℝ) ⊗ₖ X) *ᵥ ((reducedA (V_red := V_red) A ^ k) *ᵥ z)) =
      z ⬝ᵥ (((1 : Matrix V_red V_red ℝ) ⊗ₖ X) *ᵥ z) := by
  have hiso := reducedA_isometry (V_red := V_red) hlyap
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    set w := (reducedA (V_red := V_red) A ^ k) *ᵥ z
    calc (reducedA (V_red := V_red) A *ᵥ w) ⬝ᵥ
            (((1 : Matrix V_red V_red ℝ) ⊗ₖ X) *ᵥ (reducedA (V_red := V_red) A *ᵥ w))
        = w ⬝ᵥ (((reducedA (V_red := V_red) A)ᵀ *
            ((1 : Matrix V_red V_red ℝ) ⊗ₖ X) * reducedA (V_red := V_red) A) *ᵥ w) := by
            rw [mulVec_dotProduct_mulVec (reducedA (V_red := V_red) A) w
              (((1 : Matrix V_red V_red ℝ) ⊗ₖ X) *ᵥ (reducedA (V_red := V_red) A *ᵥ w)),
              mulVec_mulVec, mulVec_mulVec]
      _ = z ⬝ᵥ (((1 : Matrix V_red V_red ℝ) ⊗ₖ X) *ᵥ z) := by rw [hiso, ih]

private lemma reducedA_pow_surjective {V_red S : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] {A X : Matrix S S ℝ}
    (hX : X.PosDef) (hlyap : X = Aᵀ * X * A) (k : ℕ) :
    Function.Surjective (fun z : V_red × S → ℝ ↦ (reducedA (V_red := V_red) A ^ k) *ᵥ z) := by
  have hXHat : ((1 : Matrix V_red V_red ℝ) ⊗ₖ X).PosDef := kronecker_one_posDef hX
  let f : (V_red × S → ℝ) →ₗ[ℝ] (V_red × S → ℝ) := Matrix.toLin' (reducedA (V_red := V_red) A)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hq := reducedA_pow_quad_eq (V_red := V_red) hlyap 1 v
    simp only [pow_one, show reducedA (V_red := V_red) A *ᵥ v = 0 from hv, mulVec_zero,
      dotProduct_zero] at hq
    exact (posDef_quad_eq_zero_iff hXHat v).mp hq.symm
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  have hsurj_pow : Function.Surjective (f ^ k) := by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => rw [pow_succ']; exact hsurj.comp ih
  intro y
  obtain ⟨z, hz⟩ := hsurj_pow y
  have hz' : Matrix.toLin' (reducedA (V_red := V_red) A ^ k) z = y := by
    rwa [Matrix.toLin'_pow]
  rw [Matrix.toLin'_apply'] at hz'
  exact ⟨z, hz'⟩

private lemma obsGramian_isSymm {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ)
    (k₀ To : ℕ) : (obsGramian A F LHat k₀ To).IsSymm := by
  rw [IsSymm, obsGramian_def, transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [transpose_mul, transpose_transpose, transpose_pow, Matrix.mul_assoc]

private lemma obsGramian_quad_eq {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ)
    (k₀ To : ℕ) (z : V_red × S → ℝ) :
    z ⬝ᵥ (obsGramian A F LHat k₀ To *ᵥ z) =
      ∑ k ∈ Finset.Icc k₀ (k₀ + To),
        (reducedLaplacianM (U := U) (LHat k) *ᵥ
            (reducedF F *ᵥ ((reducedA (V_red := V_red) A ^ k) *ᵥ z))) ⬝ᵥ
          (reducedLaplacianM (U := U) (LHat k) *ᵥ
            (reducedF F *ᵥ ((reducedA (V_red := V_red) A ^ k) *ᵥ z))) := by
  rw [obsGramian_def, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← transpose_pow, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose,
    dotProduct_mulVec, vecMul_transpose]

private lemma obsGramian_quad_eq_range {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ)
    (k₀ To : ℕ) (z : V_red × S → ℝ) :
    z ⬝ᵥ (obsGramian A F LHat k₀ To *ᵥ z) =
      ∑ m ∈ Finset.range (To + 1),
        (reducedLaplacianM (U := U) (LHat (k₀ + m)) *ᵥ
            (reducedF F *ᵥ ((reducedA (V_red := V_red) A ^ m) *ᵥ
              ((reducedA (V_red := V_red) A ^ k₀) *ᵥ z)))) ⬝ᵥ
          (reducedLaplacianM (U := U) (LHat (k₀ + m)) *ᵥ
            (reducedF F *ᵥ ((reducedA (V_red := V_red) A ^ m) *ᵥ
              ((reducedA (V_red := V_red) A ^ k₀) *ᵥ z)))) := by
  rw [obsGramian_quad_eq]
  refine Finset.sum_bij (fun k _ ↦ k - k₀)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
    (fun m hm ↦ ⟨k₀ + m, Finset.mem_Icc.mpr ⟨Nat.le_add_right k₀ m, by
      have := Finset.mem_range.mp hm; omega⟩, Nat.add_sub_cancel_left k₀ m⟩)
    (fun k hk ↦ ?_)
  have hge : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_eq : k₀ + (k - k₀) = k := Nat.add_sub_cancel' hge
  have hpow : (reducedA (V_red := V_red) A ^ k) *ᵥ z =
      (reducedA (V_red := V_red) A ^ (k - k₀)) *ᵥ ((reducedA (V_red := V_red) A ^ k₀) *ᵥ z) := by
    rw [mulVec_mulVec, ← pow_add, Nat.sub_add_cancel hge]
  simp only [hk_eq, hpow]

private lemma sum_Icc_sub (f : ℕ → ℝ) (k₀ T : ℕ) :
    ∑ k ∈ Finset.Icc k₀ (k₀ + T), (f (k + 1) - f k) = f (k₀ + T + 1) - f k₀ := by
  have hbij : ∑ k ∈ Finset.Icc k₀ (k₀ + T), (f (k + 1) - f k) =
      ∑ j ∈ Finset.range (T + 1), (f (k₀ + j + 1) - f (k₀ + j)) := by
    refine Finset.sum_bij (fun k _ ↦ k - k₀)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
      (fun j hj ↦ ⟨k₀ + j, Finset.mem_Icc.mpr ⟨Nat.le_add_right k₀ j, by
        have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel_left k₀ j⟩)
      (fun k hk ↦ by simp only [Nat.add_sub_cancel' (Finset.mem_Icc.mp hk).1])
  rw [hbij]
  simpa [Nat.add_assoc] using Finset.sum_range_sub (fun j ↦ f (k₀ + j)) (T + 1)

private lemma tendsto_zero_of_window_decay {V : ℕ → ℝ} (hV_nn : ∀ k, 0 ≤ V k)
    {C : ℝ} (hC : 1 ≤ C) (hstep : ∀ k, V (k + 1) ≤ C * V k)
    {T : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hwin : ∀ k₀, V (k₀ + T + 1) ≤ (1 - δ) * V k₀) :
    Tendsto V atTop (𝓝 0) := by
  let r : ℝ := 1 - δ
  have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hblock : ∀ m : ℕ, V (m * (T + 1)) ≤ r ^ m * V 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hidx : (m + 1) * (T + 1) = m * (T + 1) + T + 1 := by ring
      rw [hidx]
      calc V (m * (T + 1) + T + 1) ≤ r * V (m * (T + 1)) := hwin (m * (T + 1))
        _ ≤ r * (r ^ m * V 0) := mul_le_mul_of_nonneg_left ih hr_nn
        _ = r ^ (m + 1) * V 0 := by ring
  have hrem : ∀ a d : ℕ, V (a + d) ≤ C ^ d * V a := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, pow_succ']
      calc V (a + d + 1) ≤ C * V (a + d) := hstep (a + d)
        _ ≤ C * (C ^ d * V a) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * C ^ d * V a := by ring
  let Ctop : ℝ := C ^ T * V 0
  have hpow : Tendsto (fun k : ℕ ↦ r ^ (k / (T + 1)) * Ctop) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ k / (T + 1)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      exact fun b ↦ Filter.eventually_atTop.mpr
        ⟨b * (T + 1), fun k hk ↦ (Nat.le_div_iff_mul_le (Nat.succ_pos T)).mpr hk⟩
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp hdiv).mul_const Ctop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow hV_nn fun k ↦ ?_
  have hsplit : (k / (T + 1)) * (T + 1) + (k % (T + 1)) = k := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod k (T + 1)
  have hrem_le : k % (T + 1) ≤ T := Nat.lt_succ_iff.mp (Nat.mod_lt k (Nat.succ_pos T))
  calc V k = V ((k / (T + 1)) * (T + 1) + (k % (T + 1))) := by rw [hsplit]
    _ ≤ C ^ (k % (T + 1)) * V ((k / (T + 1)) * (T + 1)) := hrem _ _
    _ ≤ C ^ T * (r ^ (k / (T + 1)) * V 0) :=
        mul_le_mul (pow_le_pow_right₀ hC hrem_le) (hblock (k / (T + 1))) (hV_nn _) (by positivity)
    _ = r ^ (k / (T + 1)) * Ctop := by dsimp only [Ctop]; ring

private lemma tendsto_zero_of_quad_tendsto_zero {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {x : ℕ → n → ℝ}
    (hV : Tendsto (fun k ↦ x k ⬝ᵥ (P *ᵥ x k)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  classical
  obtain ⟨c₁, _, hc₁, _, hP_bds⟩ := exists_quad_bounds_of_posDef hP
  have hnorm : Tendsto (fun k ↦ x k ⬝ᵥ x k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hV.const_mul c₁⁻¹) (fun k ↦ dotProduct_self_nonneg (x k)) fun k ↦ ?_
    rw [inv_mul_eq_div, le_div_iff₀' hc₁]
    exact (hP_bds (x k)).1
  rw [tendsto_pi_nhds]
  intro i
  change Tendsto (fun k ↦ x k i) atTop (𝓝 0)
  rw [Metric.tendsto_atTop] at hnorm ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hnorm (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_lt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dotProduct_self_nonneg (x k))] at hk_lt
  have hsq : |x k i| ^ 2 ≤ x k ⬝ᵥ x k := by
    rw [sq_abs]
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x k j)) (Finset.mem_univ i)
  rw [Real.dist_eq, sub_zero]
  nlinarith [abs_nonneg (x k i)]

end Helpers

/-! ### 2. Section III: Theorem 1 necessity, sharp sufficiency, and finite switching -/

section Theorem1Section

/-- **Theorem 1** (initial-window observability necessity, Section III): under
Assumptions (A) and (L) and the neutral-stability Lyapunov pair $(X, F)$ with $X = A^\top X A > 0$,
$B^\top X B \le I$, and $F = B^\top X A$, global state consensus implies that there exists a
finite horizon $T_o > 0$ such that the initial observability Gramian $O(0, T_o)$ is positive
definite. -/
theorem theorem1_necessity_zero {V V_red S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {F : Matrix U S ℝ} {X : Matrix S S ℝ}
    {μ μBar : ℝ} {L : ℕ → Matrix V V ℝ}
    (hL : AssumptionL L μ μBar)
    (hX : X.PosDef) (hlyap : X = Aᵀ * X * A)
    (hcons : AchievesGlobalStateConsensus A B F μ L) :
    ∃ To : ℕ, 0 < To ∧
      (obsGramian A F (fun k ↦ reducedLaplacian frame (L k)) 0 To).PosDef := by
  by_contra hnot
  push Not at hnot
  let LHat : ℕ → Matrix V_red V_red ℝ := fun k ↦ reducedLaplacian frame (L k)
  let AHat := reducedA (V_red := V_red) A
  let FHat := reducedF (V_red := V_red) F
  let LHat_m := fun k ↦ reducedLaplacianM (U := U) (LHat k)
  let XHat : Matrix (V_red × S) (V_red × S) ℝ := (1 : Matrix V_red V_red ℝ) ⊗ₖ X
  have hXHat : XHat.PosDef := kronecker_one_posDef hX
  let E := EuclideanSpace ℝ (V_red × S)
  let t : ℕ → Set E := fun T ↦
    Metric.sphere (0 : E) 1 ∩
      { x : E | ∀ k ∈ Finset.Icc 0 T,
        LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ x.ofLp)) = 0 }
  have hclosed_cond : ∀ T : ℕ, IsClosed
      { x : E | ∀ k ∈ Finset.Icc 0 T,
        LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ x.ofLp)) = 0 } := by
    intro T
    have heq : { x : E | ∀ k ∈ Finset.Icc 0 T,
        LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ x.ofLp)) = 0 } =
        ⋂ k ∈ Finset.Icc 0 T,
          { x : E | LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ x.ofLp)) = 0 } := by ext x; simp
    rw [heq]
    refine isClosed_biInter fun k _ ↦ isClosed_eq ?_ continuous_const
    have hcont_mul : Continuous (fun v : V_red × S → ℝ ↦
        LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v))) := by fun_prop
    exact hcont_mul.comp (PiLp.continuous_ofLp 2 _)
  have htd : ∀ T : ℕ, t (T + 1) ⊆ t T := fun T x hx ↦
    ⟨hx.1, fun k hk ↦ hx.2 k (Finset.Icc_subset_Icc_right (Nat.le_succ _) hk)⟩
  have htn : ∀ T : ℕ, (t T).Nonempty := by
    intro T
    let To := max 1 T
    have hnot_pd := hnot To (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 T))
    have hex_v : ∃ v : V_red × S → ℝ, v ≠ 0 ∧ v ⬝ᵥ (obsGramian A F LHat 0 To *ᵥ v) ≤ 0 := by
      by_contra hall
      push Not at hall
      exact hnot_pd (PosDef.of_dotProduct_mulVec_pos (obsGramian_isSymm A F LHat 0 To)
        fun v hv ↦ by rw [star_trivial]; exact hall v hv)
    obtain ⟨v, hv_ne, hv_le⟩ := hex_v
    rw [obsGramian_quad_eq, Nat.zero_add] at hv_le
    have hterm_zero : ∀ k ∈ Finset.Icc 0 To,
        LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v)) = 0 := by
      intro k hk
      have hnn : ∀ j ∈ Finset.Icc 0 To,
          0 ≤ (LHat_m j *ᵥ (FHat *ᵥ ((AHat ^ j) *ᵥ v))) ⬝ᵥ
            (LHat_m j *ᵥ (FHat *ᵥ ((AHat ^ j) *ᵥ v))) := fun j _ ↦ dotProduct_self_nonneg _
      exact (dotProduct_self_eq_zero_iff _).mp
        (le_antisymm ((Finset.single_le_sum hnn hk).trans hv_le) (hnn k hk))
    let ve : E := WithLp.toLp 2 v
    have hnorm_ne : ‖ve‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
    refine ⟨‖ve‖⁻¹ • ve, ?_, fun k hk ↦ ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hnorm_ne]
    · have hk' : k ∈ Finset.Icc 0 To := Finset.Icc_subset_Icc_right (le_max_right 1 T) hk
      have hv_smul : (‖ve‖⁻¹ • ve).ofLp = ‖ve‖⁻¹ • v := rfl
      rw [hv_smul, mulVec_smul, mulVec_smul, mulVec_smul, hterm_zero k hk', smul_zero]
  obtain ⟨x_inf, hx_inf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t htd htn ((isCompact_sphere (0 : E) 1).inter_right (hclosed_cond 0))
    (fun T ↦ Metric.isClosed_sphere.inter (hclosed_cond T))
  have hx_norm : ‖x_inf‖ = 1 := mem_sphere_zero_iff_norm.mp (Set.mem_iInter.mp hx_inf 0).1
  have hx_ne : x_inf.ofLp ≠ 0 := by
    intro h0
    have : x_inf = 0 := WithLp.ofLp_injective _ h0
    rw [this, norm_zero] at hx_norm
    norm_num at hx_norm
  have hall_k : ∀ k : ℕ, LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ x_inf.ofLp)) = 0 := fun k ↦
    (Set.mem_iInter.mp hx_inf k).2 k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, le_rfl⟩)
  let xHat₀ : V_red × S → ℝ := x_inf.ofLp
  let xHat := reducedTrajectory A B F μ LHat xHat₀
  have htraj_free : ∀ k : ℕ, xHat k = (AHat ^ k) *ᵥ xHat₀ := by
    intro k
    induction k with
    | zero => dsimp only [xHat]; rw [reducedTrajectory_zero, pow_zero, one_mulVec]
    | succ k ih =>
      dsimp only [xHat] at ih ⊢
      rw [reducedTrajectory_succ, ih,
        (remark2_reducedClosedLoopMatrix_eq A B F μ (LHat k)).1, sub_mulVec, smul_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec, hall_k k, mulVec_zero, smul_zero, sub_zero,
        pow_succ', mulVec_mulVec]
  have hstab := (lemma1_consensus_iff_reduced_asymp_stable frame A B F μ hL).mp hcons xHat₀
  have hquad_tendsto : Tendsto (fun k : ℕ ↦ xHat k ⬝ᵥ (XHat *ᵥ xHat k)) atTop (𝓝 0) := by
    have hcont : Continuous (fun v : V_red × S → ℝ ↦ v ⬝ᵥ (XHat *ᵥ v)) := by fun_prop
    have h0_eq : (0 : V_red × S → ℝ) ⬝ᵥ (XHat *ᵥ 0) = 0 := by simp
    have hcomp := (hcont.tendsto 0).comp hstab
    rwa [h0_eq] at hcomp
  have hconst_pos : 0 < xHat₀ ⬝ᵥ (XHat *ᵥ xHat₀) := posDef_quad_pos hXHat hx_ne
  have hconst_eq : (fun k : ℕ ↦ xHat k ⬝ᵥ (XHat *ᵥ xHat k)) =
      fun _ : ℕ ↦ xHat₀ ⬝ᵥ (XHat *ᵥ xHat₀) := by
    funext k; rw [htraj_free k]; exact reducedA_pow_quad_eq (V_red := V_red) hlyap k xHat₀
  rw [hconst_eq] at hquad_tendsto
  have heq0 : xHat₀ ⬝ᵥ (XHat *ᵥ xHat₀) = 0 := tendsto_nhds_unique tendsto_const_nhds hquad_tendsto
  linarith

/-- **Theorem 1** (necessity for periodic switching topologies, Section III): when
the digraph Laplacian sequence $\mathcal{L}(k)$ is periodic of period $p > 0$, global state
consensus implies weak uniform observability (`IsWeaklyUniformlyObservable`). -/
theorem theorem1_necessity {V V_red S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {F : Matrix U S ℝ} {X : Matrix S S ℝ}
    {μ μBar : ℝ} {L : ℕ → Matrix V V ℝ}
    (hL : AssumptionL L μ μBar)
    (hX : X.PosDef) (hlyap : X = Aᵀ * X * A)
    (hper : ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, L (k + p) = L k)
    (hcons : AchievesGlobalStateConsensus A B F μ L) :
    IsWeaklyUniformlyObservable A F (fun k ↦ reducedLaplacian frame (L k)) := by
  obtain ⟨p, hp_pos, hp_eq⟩ := hper
  let LHat : ℕ → Matrix V_red V_red ℝ := fun k ↦ reducedLaplacian frame (L k)
  let AHat := reducedA (V_red := V_red) A
  let FHat := reducedF (V_red := V_red) F
  let LHat_m := fun k ↦ reducedLaplacianM (U := U) (LHat k)
  obtain ⟨To₀, hTo₀_pos, hTo₀_pd⟩ :=
    theorem1_necessity_zero frame hL hX hlyap hcons
  have hshift_p : ∀ a : ℕ, (obsGramian A F LHat a To₀).PosDef →
      (obsGramian A F LHat (a + p) To₀).PosDef := by
    intro a hpda
    refine PosDef.of_dotProduct_mulVec_pos (obsGramian_isSymm A F LHat (a + p) To₀) fun v hv ↦ ?_
    rw [star_trivial, obsGramian_quad_eq]
    have hAp_inj : Function.Injective (fun u : V_red × S → ℝ ↦ (AHat ^ p) *ᵥ u) := by
      intro u₁ u₂ heq
      dsimp only at heq
      have hq := reducedA_pow_quad_eq (V_red := V_red) hlyap p (u₁ - u₂)
      rw [mulVec_sub, heq, sub_self, mulVec_zero, dotProduct_zero] at hq
      exact sub_eq_zero.mp ((posDef_quad_eq_zero_iff (kronecker_one_posDef hX) _).mp hq.symm)
    have hApv_ne : (AHat ^ p) *ᵥ v ≠ 0 :=
      fun h0 ↦ hv (hAp_inj (by dsimp only; rw [h0, mulVec_zero]))
    have hpos_a := posDef_quad_pos hpda hApv_ne
    rw [obsGramian_quad_eq] at hpos_a
    have hsum_eq : ∑ k ∈ Finset.Icc (a + p) (a + p + To₀),
        (LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v))) ⬝ᵥ
          (LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v))) =
        ∑ k ∈ Finset.Icc a (a + To₀),
        (LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ ((AHat ^ p) *ᵥ v)))) ⬝ᵥ
          (LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ ((AHat ^ p) *ᵥ v)))) := by
      refine Finset.sum_bij (fun k _ ↦ k - p)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
          by have := (Finset.mem_Icc.mp hk).2; omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
        (fun k hk ↦ ⟨k + p, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
          by have := (Finset.mem_Icc.mp hk).2; omega⟩, Nat.add_sub_cancel k p⟩)
        (fun k hk ↦ ?_)
      have hge : p ≤ k := le_trans (Nat.le_add_left p a) (Finset.mem_Icc.mp hk).1
      have hL_per : LHat_m k = LHat_m (k - p) := by
        dsimp only [LHat_m, LHat]
        have hLp := hp_eq (k - p)
        rw [Nat.sub_add_cancel hge] at hLp; rw [hLp]
      have hpow_eq : (AHat ^ k) *ᵥ v = (AHat ^ (k - p)) *ᵥ ((AHat ^ p) *ᵥ v) := by
        rw [mulVec_mulVec, ← pow_add, Nat.sub_add_cancel hge]
      rw [hL_per, hpow_eq]
    rw [hsum_eq]; exact hpos_a
  have hstep_q : ∀ q : ℕ, (obsGramian A F LHat (p * q) To₀).PosDef := by
    intro q
    induction q with
    | zero => simpa using hTo₀_pd
    | succ q ih => rw [show p * (q + 1) = p * q + p by ring]; exact hshift_p _ ih
  refine ⟨To₀ + p, Nat.add_pos_left hTo₀_pos p, fun k₀ ↦ ?_⟩
  let q : ℕ := k₀ / p + 1
  have hk_lo : k₀ ≤ p * q := le_of_lt (Nat.lt_mul_div_succ k₀ hp_pos)
  have hk_hi : p * q + To₀ ≤ k₀ + (To₀ + p) := by
    have := Nat.div_add_mod k₀ p
    have : p * q = p * (k₀ / p) + p := by dsimp only [q]; ring
    omega
  refine PosDef.of_dotProduct_mulVec_pos (obsGramian_isSymm A F LHat k₀ (To₀ + p)) fun v hv ↦ ?_
  rw [star_trivial, obsGramian_quad_eq]
  have hq_pos := posDef_quad_pos (hstep_q q) hv
  rw [obsGramian_quad_eq] at hq_pos
  exact lt_of_lt_of_le hq_pos (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc hk_lo hk_hi) fun _ _ _ ↦ dotProduct_self_nonneg _)

/-- **Theorem 1** (sharp repaired sufficiency, Section III): under Assumptions (A)
and (L) and the neutral-stability Lyapunov pair $(X, F)$ with $X = A^\top X A > 0$,
$B^\top X B \le I$, and $F = B^\top X A$, strong uniform observability
(`IsStronglyUniformlyObservable`) guarantees global state consensus (with exponential decay of the
reduced quadratic energy). -/
theorem theorem1_sufficiency_strong {V V_red S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {F : Matrix U S ℝ} {X : Matrix S S ℝ}
    {μ μBar : ℝ} {L : ℕ → Matrix V V ℝ}
    (hL : AssumptionL L μ μBar)
    (hX : X.PosDef) (hlyap : X = Aᵀ * X * A)
    (hBXB : ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef)
    (hF : F = Bᵀ * X * A)
    (hobs : IsStronglyUniformlyObservable A F (fun k ↦ reducedLaplacian frame (L k))) :
    AchievesGlobalStateConsensus A B F μ L := by
  rw [lemma1_consensus_iff_reduced_asymp_stable frame A B F μ hL]
  intro xHat₀
  by_cases hVred : Nonempty V_red
  · obtain ⟨To, _, εo, hεo_pos, hgram_lb⟩ := hobs
    let LHat : ℕ → Matrix V_red V_red ℝ := fun k ↦ reducedLaplacian frame (L k)
    let AHat := reducedA (V_red := V_red) A
    let BHat := reducedB (V_red := V_red) B
    let FHat := reducedF (V_red := V_red) F
    let LHat_m := fun k ↦ reducedLaplacianM (U := U) (LHat k)
    let XHat : Matrix (V_red × S) (V_red × S) ℝ := (1 : Matrix V_red V_red ℝ) ⊗ₖ X
    have hXHat : XHat.PosDef := kronecker_one_posDef hX
    obtain ⟨_, cX_max, _, hcX_max, hX_bds⟩ := exists_quad_bounds_of_posDef hXHat
    let xHat := reducedTrajectory A B F μ LHat xHat₀
    let w : ℕ → V_red × U → ℝ := fun k ↦ LHat_m k *ᵥ (FHat *ᵥ xHat k)
    let Ven : ℕ → ℝ := fun k ↦ xHat k ⬝ᵥ (XHat *ᵥ xHat k)
    have hVen_nonneg : ∀ k : ℕ, 0 ≤ Ven k := fun k ↦ posSemidef_quad_nonneg hXHat.posSemidef _
    have hstep_diss : ∀ k : ℕ, Ven (k + 1) - Ven k ≤ -μ * (μBar - μ) * (w k ⬝ᵥ w k) := by
      intro k
      have hx_next : xHat (k + 1) = AHat *ᵥ xHat k - μ • (BHat *ᵥ w k) := by
        dsimp only [xHat, w]
        rw [reducedTrajectory_succ, (remark2_reducedClosedLoopMatrix_eq A B F μ (LHat k)).1,
          sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      have hXHat_symm : XHatᵀ = XHat := hXHat.isHermitian.isSymm.eq
      have hA_iso := reducedA_isometry (V_red := V_red) hlyap
      have hBXA : BHatᵀ * XHat * AHat = FHat := by
        dsimp only [BHat, XHat, AHat, FHat]
        rw [reducedB_def, reducedA_def, reducedF_def, ← kroneckerMap_transpose, transpose_one,
          ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← hF]
      have hAXB : AHatᵀ * XHat * BHat = FHatᵀ := by
        have htr := congrArg Matrix.transpose hBXA
        rwa [transpose_mul, transpose_mul, transpose_transpose, hXHat_symm,
          ← Matrix.mul_assoc] at htr
      have hBXB_hat : BHatᵀ * XHat * BHat = (1 : Matrix V_red V_red ℝ) ⊗ₖ (Bᵀ * X * B) := by
        dsimp only [BHat, XHat]
        rw [reducedB_def, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hquad_exp : Ven (k + 1) = Ven k - 2 * μ * ((FHat *ᵥ xHat k) ⬝ᵥ w k) +
          μ ^ 2 * ((w k) ⬝ᵥ (((1 : Matrix V_red V_red ℝ) ⊗ₖ (Bᵀ * X * B)) *ᵥ w k)) := by
        have ht1 : (AHat *ᵥ xHat k) ⬝ᵥ (XHat *ᵥ (AHat *ᵥ xHat k)) = Ven k := by
          rw [mulVec_dotProduct_mulVec AHat (xHat k) (XHat *ᵥ (AHat *ᵥ xHat k)),
            mulVec_mulVec, mulVec_mulVec, hA_iso]
        have ht2 : (AHat *ᵥ xHat k) ⬝ᵥ (XHat *ᵥ (BHat *ᵥ w k)) = (FHat *ᵥ xHat k) ⬝ᵥ w k := by
          rw [mulVec_dotProduct_mulVec AHat (xHat k) (XHat *ᵥ (BHat *ᵥ w k)),
            mulVec_mulVec, mulVec_mulVec, hAXB]
          exact (mulVec_dotProduct_mulVec FHat (xHat k) (w k)).symm
        have ht3 : (BHat *ᵥ w k) ⬝ᵥ (XHat *ᵥ (AHat *ᵥ xHat k)) = (FHat *ᵥ xHat k) ⬝ᵥ w k := by
          rw [mulVec_dotProduct_mulVec BHat (w k) (XHat *ᵥ (AHat *ᵥ xHat k)),
            mulVec_mulVec, mulVec_mulVec, hBXA, dotProduct_comm (w k) (FHat *ᵥ xHat k)]
        have ht4 : (BHat *ᵥ w k) ⬝ᵥ (XHat *ᵥ (BHat *ᵥ w k)) =
            (w k) ⬝ᵥ (((1 : Matrix V_red V_red ℝ) ⊗ₖ (Bᵀ * X * B)) *ᵥ w k) := by
          rw [mulVec_dotProduct_mulVec BHat (w k) (XHat *ᵥ (BHat *ᵥ w k)),
            mulVec_mulVec, mulVec_mulVec, hBXB_hat]
        dsimp only [Ven]
        rw [hx_next, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ht1, ht2, ht3, ht4]
        ring
      have hBXB_le : (w k) ⬝ᵥ (((1 : Matrix V_red V_red ℝ) ⊗ₖ (Bᵀ * X * B)) *ᵥ w k) ≤
          w k ⬝ᵥ w k := by
        have hq := posSemidef_quad_nonneg (kronecker_one_posSemidef (V_red := V_red) hBXB) (w k)
        have hsub_kron : (1 : Matrix V_red V_red ℝ) ⊗ₖ ((1 : Matrix U U ℝ) - Bᵀ * X * B) =
            1 - (1 : Matrix V_red V_red ℝ) ⊗ₖ (Bᵀ * X * B) := by
          ext ⟨r, u⟩ ⟨r', u'⟩
          by_cases hr : r = r' <;> by_cases hu : u = u' <;> simp [kroneckerMap_apply, hr, hu]
        rw [hsub_kron, sub_mulVec, one_mulVec, dotProduct_sub] at hq
        linarith
      have hLap_q := reducedLaplacianM_quad_ineq frame hL k (FHat *ᵥ xHat k)
      rw [hquad_exp]
      nlinarith [hL.1, sq_nonneg μ]
    have hstep_le : ∀ k : ℕ, Ven (k + 1) ≤ 1 * Ven k := by
      intro k
      have hd := hstep_diss k
      have hnn : 0 ≤ μ * (μBar - μ) * (w k ⬝ᵥ w k) :=
        mul_nonneg (mul_nonneg hL.1.le (sub_nonneg.mpr hL.2.1.le)) (dotProduct_self_nonneg (w k))
      linarith
    have hvoc : ∀ k₀ m : ℕ,
        xHat (k₀ + m) = (AHat ^ m) *ᵥ xHat k₀ -
          μ • ∑ j ∈ Finset.range m, (AHat ^ (m - 1 - j)) *ᵥ (BHat *ᵥ w (k₀ + j)) := by
      intro k₀ m
      induction m with
      | zero => simp
      | succ m ih =>
        dsimp only [xHat] at ih ⊢
        rw [← Nat.add_assoc, reducedTrajectory_succ]
        dsimp only [AHat, BHat, FHat]
        rw [(remark2_reducedClosedLoopMatrix_eq A B F μ (LHat (k₀ + m))).1, sub_mulVec, smul_mulVec,
          ← mulVec_mulVec, ← mulVec_mulVec]
        change AHat *ᵥ reducedTrajectory A B F μ LHat xHat₀ (k₀ + m) -
          μ • (BHat *ᵥ w (k₀ + m)) = _
        rw [ih, mulVec_sub, mulVec_smul, mulVec_sum, Finset.sum_range_succ, Nat.add_sub_cancel,
          Nat.sub_self, pow_zero, one_mulVec, smul_add, pow_succ', ← mulVec_mulVec]
        have hsum_shift :
            ∑ j ∈ Finset.range m, AHat *ᵥ ((AHat ^ (m - 1 - j)) *ᵥ (BHat *ᵥ w (k₀ + j))) =
            ∑ j ∈ Finset.range m, (AHat ^ (m + 1 - 1 - j)) *ᵥ (BHat *ᵥ w (k₀ + j)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : j < m := Finset.mem_range.mp hj
          rw [Nat.add_sub_cancel, show m - j = (m - 1 - j) + 1 by omega, pow_succ',
            ← mulVec_mulVec]
        rw [hsum_shift, Nat.add_sub_cancel, sub_sub, ← smul_add]
    let KA : ℝ := ∑ i : V_red × S, ∑ j : V_red × S, AHat i j ^ 2 + 1
    let KB : ℝ := ∑ i : V_red × S, ∑ j : V_red × U, BHat i j ^ 2
    let KF : ℝ := ∑ i : V_red × U, ∑ j : V_red × S, FHat i j ^ 2
    have hKA_ge : 1 ≤ KA := by
      have : 0 ≤ ∑ i : V_red × S, ∑ j : V_red × S, AHat i j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hApow_bound : ∀ d ≤ To, ∀ u : V_red × S → ℝ,
        ((AHat ^ d) *ᵥ u) ⬝ᵥ ((AHat ^ d) *ᵥ u) ≤ KA ^ To * (u ⬝ᵥ u) := by
      intro d hd u
      have hd_le : ∀ r : ℕ, ∀ v : V_red × S → ℝ,
          ((AHat ^ r) *ᵥ v) ⬝ᵥ ((AHat ^ r) *ᵥ v) ≤ KA ^ r * (v ⬝ᵥ v) := by
        intro r
        induction r with
        | zero => intro v; simp
        | succ r ih =>
          intro v
          rw [pow_succ', ← mulVec_mulVec]
          have h1 : (AHat *ᵥ ((AHat ^ r) *ᵥ v)) ⬝ᵥ (AHat *ᵥ ((AHat ^ r) *ᵥ v)) ≤
              KA * (((AHat ^ r) *ᵥ v) ⬝ᵥ ((AHat ^ r) *ᵥ v)) := by
            have := mulVec_norm_sq_le_sum_sq AHat ((AHat ^ r) *ᵥ v)
            nlinarith [dotProduct_self_nonneg ((AHat ^ r) *ᵥ v)]
          calc (AHat *ᵥ ((AHat ^ r) *ᵥ v)) ⬝ᵥ (AHat *ᵥ ((AHat ^ r) *ᵥ v))
              ≤ KA * (((AHat ^ r) *ᵥ v) ⬝ᵥ ((AHat ^ r) *ᵥ v)) := h1
            _ ≤ KA * (KA ^ r * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left (ih v) (by linarith)
            _ = KA ^ (r + 1) * (v ⬝ᵥ v) := by ring
      exact (hd_le d u).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKA_ge hd) (dotProduct_self_nonneg u))
    let Cstep : ℝ := (4 / μBar ^ 2) * KF * (KA ^ To) * KB
    have hCstep_nn : 0 ≤ Cstep := by
      have : 0 ≤ KF := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have : 0 ≤ KB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    let Ctot : ℝ := 2 + 2 * μ ^ 2 * (To : ℝ) * ((To : ℝ) + 1) * Cstep
    have hCtot_pos : 0 < Ctot := by
      have : 0 ≤ 2 * μ ^ 2 * (To : ℝ) * ((To : ℝ) + 1) * Cstep := by positivity
      linarith
    set δ : ℝ := min (1 / 2) (μ * (μBar - μ) * εo / (cX_max * Ctot))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by
      have : 0 < μ * (μBar - μ) := mul_pos hL.1 (sub_pos.mpr hL.2.1)
      positivity)
    have hwin_decay : ∀ k₀ : ℕ, Ven (k₀ + To + 1) ≤ (1 - δ) * Ven k₀ := by
      intro k₀
      obtain ⟨z₀, hz₀⟩ := reducedA_pow_surjective (V_red := V_red) hX hlyap k₀ (xHat k₀)
      dsimp only at hz₀
      have hz₀_en : z₀ ⬝ᵥ (XHat *ᵥ z₀) = Ven k₀ := by
        dsimp only [Ven]; rw [← hz₀]; exact (reducedA_pow_quad_eq (V_red := V_red) hlyap k₀ z₀).symm
      let wFree : ℕ → V_red × U → ℝ :=
        fun m ↦ LHat_m (k₀ + m) *ᵥ (FHat *ᵥ ((AHat ^ m) *ᵥ xHat k₀))
      have hgram_eq : z₀ ⬝ᵥ (obsGramian A F LHat k₀ To *ᵥ z₀) =
          ∑ m ∈ Finset.range (To + 1), (wFree m ⬝ᵥ wFree m) := by
        rw [obsGramian_quad_eq_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [wFree, LHat_m, FHat, AHat]; rw [hz₀]
      have hfree_lb : (εo / cX_max) * Ven k₀ ≤
          ∑ m ∈ Finset.range (To + 1), (wFree m ⬝ᵥ wFree m) := by
        have hpsd := posSemidef_quad_nonneg (hgram_lb k₀) z₀
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          hgram_eq] at hpsd
        have hz_norm_lb : (1 / cX_max) * Ven k₀ ≤ z₀ ⬝ᵥ z₀ := by
          rw [one_div, inv_mul_le_iff₀ hcX_max, ← hz₀_en]; exact (hX_bds z₀).2
        have h1 : εo * ((1 / cX_max) * Ven k₀) ≤ εo * (z₀ ⬝ᵥ z₀) :=
          mul_le_mul_of_nonneg_left hz_norm_lb hεo_pos.le
        calc (εo / cX_max) * Ven k₀ = εo * ((1 / cX_max) * Ven k₀) := by ring
          _ ≤ εo * (z₀ ⬝ᵥ z₀) := h1
          _ ≤ ∑ m ∈ Finset.range (To + 1), (wFree m ⬝ᵥ wFree m) := by linarith
      have hwFree_split : ∀ m ∈ Finset.range (To + 1),
          wFree m ⬝ᵥ wFree m ≤ 2 * (w (k₀ + m) ⬝ᵥ w (k₀ + m)) +
            2 * μ ^ 2 * (To : ℝ) * Cstep *
              ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
        intro m hm
        have hm_le : m ≤ To := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        let f : ℕ → V_red × U → ℝ := fun j ↦
          LHat_m (k₀ + m) *ᵥ (FHat *ᵥ ((AHat ^ (m - 1 - j)) *ᵥ (BHat *ᵥ w (k₀ + j))))
        let corr : V_red × U → ℝ := μ • ∑ j ∈ Finset.range m, f j
        have hrel : wFree m = w (k₀ + m) + corr := by
          dsimp only [wFree, w, corr, f]
          rw [hvoc k₀ m, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_sum, mulVec_sum]
          abel
        have hcorr_dot : corr ⬝ᵥ corr =
            μ ^ 2 * ((∑ j ∈ Finset.range m, f j) ⬝ᵥ (∑ j ∈ Finset.range m, f j)) := by
          simp only [corr, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hf_bound : ∀ j ∈ Finset.range m, f j ⬝ᵥ f j ≤ Cstep * (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
          intro j hj
          have hj_lt : j < m := Finset.mem_range.mp hj
          have h1 := reducedLaplacianM_opNorm_bound frame hL (k₀ + m)
            (FHat *ᵥ ((AHat ^ (m - 1 - j)) *ᵥ (BHat *ᵥ w (k₀ + j))))
          have h2 := mulVec_norm_sq_le_sum_sq FHat ((AHat ^ (m - 1 - j)) *ᵥ (BHat *ᵥ w (k₀ + j)))
          have h3 := hApow_bound (m - 1 - j) (by omega) (BHat *ᵥ w (k₀ + j))
          have h4 := mulVec_norm_sq_le_sum_sq BHat (w (k₀ + j))
          have hKF_nn : 0 ≤ KF :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          calc f j ⬝ᵥ f j
              ≤ (4 / μBar ^ 2) * (KF * (KA ^ To * (KB * (w (k₀ + j) ⬝ᵥ w (k₀ + j))))) := by
                refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                refine h2.trans (mul_le_mul_of_nonneg_left ?_ hKF_nn)
                exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
            _ = Cstep * (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by dsimp only [Cstep]; ring
        have hsum_f : (∑ j ∈ Finset.range m, f j) ⬝ᵥ (∑ j ∈ Finset.range m, f j) ≤
            (To : ℝ) * Cstep * ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
          calc (∑ j ∈ Finset.range m, f j) ⬝ᵥ (∑ j ∈ Finset.range m, f j)
              ≤ ((Finset.range m).card : ℝ) * ∑ j ∈ Finset.range m, (f j ⬝ᵥ f j) :=
                norm_sq_finset_sum_le (Finset.range m) f
            _ ≤ (To : ℝ) * ∑ j ∈ Finset.range m, (Cstep * (w (k₀ + j) ⬝ᵥ w (k₀ + j))) := by
                rw [Finset.card_range]
                exact mul_le_mul (Nat.cast_le.mpr hm_le) (Finset.sum_le_sum hf_bound)
                  (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _) (Nat.cast_nonneg To)
            _ = (To : ℝ) * Cstep * ∑ j ∈ Finset.range m, (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (To : ℝ) * Cstep * ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) fun _ _ _ ↦ dotProduct_self_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg To) hCstep_nn)
        have hcorr_bound : corr ⬝ᵥ corr ≤
            μ ^ 2 * (To : ℝ) * Cstep * ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
          rw [hcorr_dot]
          exact (mul_le_mul_of_nonneg_left hsum_f (sq_nonneg μ)).trans_eq (by ring)
        rw [hrel]
        have h2 := norm_sq_add_le (w (k₀ + m)) corr
        nlinarith
      have hsum_free : ∑ m ∈ Finset.range (To + 1), (wFree m ⬝ᵥ wFree m) ≤
          Ctot * ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
        calc ∑ m ∈ Finset.range (To + 1), (wFree m ⬝ᵥ wFree m)
            ≤ ∑ m ∈ Finset.range (To + 1), (2 * (w (k₀ + m) ⬝ᵥ w (k₀ + m)) +
                2 * μ ^ 2 * (To : ℝ) * Cstep *
                  ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j))) :=
              Finset.sum_le_sum hwFree_split
          _ = 2 * ∑ m ∈ Finset.range (To + 1), (w (k₀ + m) ⬝ᵥ w (k₀ + m)) +
                ((To : ℝ) + 1) * (2 * μ ^ 2 * (To : ℝ) * Cstep *
                  ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          _ = Ctot * ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
              dsimp only [Ctot]; ring
      have htele : Ven (k₀ + To + 1) - Ven k₀ ≤
          -μ * (μBar - μ) * ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
        have hsum_d := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (To + 1)) ↦
          hstep_diss (k₀ + j)
        have htele_eq : ∑ j ∈ Finset.range (To + 1), (Ven (k₀ + j + 1) - Ven (k₀ + j)) =
            Ven (k₀ + To + 1) - Ven k₀ := by
          simpa [Nat.add_assoc] using Finset.sum_range_sub (fun j ↦ Ven (k₀ + j)) (To + 1)
        rw [htele_eq, ← Finset.mul_sum] at hsum_d; exact hsum_d
      have hμ_diff_pos : 0 < μ * (μBar - μ) := mul_pos hL.1 (sub_pos.mpr hL.2.1)
      have hw_sum_lb : (εo / (cX_max * Ctot)) * Ven k₀ ≤
          ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
        set S_w := ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j))
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hcX_max hCtot_pos)]
        calc εo * Ven k₀ = cX_max * ((εo / cX_max) * Ven k₀) := by field_simp [hcX_max.ne']
          _ ≤ cX_max * ∑ m ∈ Finset.range (To + 1), (wFree m ⬝ᵥ wFree m) :=
              mul_le_mul_of_nonneg_left hfree_lb hcX_max.le
          _ ≤ cX_max * (Ctot * S_w) := mul_le_mul_of_nonneg_left hsum_free hcX_max.le
          _ = S_w * (cX_max * Ctot) := by ring
      have hα_le : μ * (μBar - μ) * (εo / (cX_max * Ctot)) * Ven k₀ ≤
          μ * (μBar - μ) * ∑ j ∈ Finset.range (To + 1), (w (k₀ + j) ⬝ᵥ w (k₀ + j)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hw_sum_lb hμ_diff_pos.le
      have hδ_le : δ * Ven k₀ ≤ μ * (μBar - μ) * (εo / (cX_max * Ctot)) * Ven k₀ := by
        rw [show μ * (μBar - μ) * (εo / (cX_max * Ctot)) =
          μ * (μBar - μ) * εo / (cX_max * Ctot) by ring]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hVen_nonneg k₀)
      linarith
    exact tendsto_zero_of_quad_tendsto_zero hXHat
      (tendsto_zero_of_window_decay hVen_nonneg le_rfl hstep_le hδ_pos (min_le_left _ _) hwin_decay)
  · rw [not_nonempty_iff] at hVred
    have hzero : reducedTrajectory A B F μ (fun k ↦ reducedLaplacian frame (L k)) xHat₀ =
        fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hzero]
    exact tendsto_const_nhds

/-- **Finite-switching equivalence of weak and strong uniform observability**: when the time-varying
graph takes values in a finite set (`(Set.range L).Finite`), weak uniform observability implies
strong uniform observability. -/
theorem isStronglyUniformlyObservable_of_isWeaklyUniformlyObservable_of_finite_range
    {V V_red S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {A : Matrix S S ℝ} {F : Matrix U S ℝ} {X : Matrix S S ℝ}
    {L : ℕ → Matrix V V ℝ}
    (hX : X.PosDef) (hlyap : X = Aᵀ * X * A)
    (hfinite : (Set.range L).Finite)
    (hobs : IsWeaklyUniformlyObservable A F (fun k ↦ reducedLaplacian frame (L k))) :
    IsStronglyUniformlyObservable A F (fun k ↦ reducedLaplacian frame (L k)) := by
  let LHat : ℕ → Matrix V_red V_red ℝ := fun k ↦ reducedLaplacian frame (L k)
  let AHat := reducedA (V_red := V_red) A
  let FHat := reducedF (V_red := V_red) F
  let LHat_m := fun k ↦ reducedLaplacianM (U := U) (LHat k)
  let XHat : Matrix (V_red × S) (V_red × S) ℝ := (1 : Matrix V_red V_red ℝ) ⊗ₖ X
  have hXHat : XHat.PosDef := kronecker_one_posDef hX
  obtain ⟨cX_min, cX_max, hcX_min, hcX_max, hX_bds⟩ := exists_quad_bounds_of_posDef hXHat
  obtain ⟨To, hTo_pos, hgram_pd⟩ := hobs
  have hLHat_finite : (Set.range LHat).Finite := by
    have heq : Set.range LHat = (fun M ↦ reducedLaplacian frame M) '' Set.range L := by
      ext M; simp [LHat]
    rw [heq]; exact hfinite.image _
  have : Finite (Set.range LHat) := hLHat_finite.to_subtype
  let relGram : (Fin (To + 1) → Set.range LHat) → Matrix (V_red × S) (V_red × S) ℝ :=
    fun seq ↦ ∑ m : Fin (To + 1),
      ((AHatᵀ ^ (m : ℕ)) * FHatᵀ * (reducedLaplacianM (U := U) (seq m).1)ᵀ *
        reducedLaplacianM (U := U) (seq m).1 * FHat * (AHat ^ (m : ℕ)))
  let seqOf : ℕ → (Fin (To + 1) → Set.range LHat) :=
    fun k₀ m ↦ ⟨LHat (k₀ + m), ⟨k₀ + m, rfl⟩⟩
  have hgram_rel : ∀ k₀ : ℕ, ∀ v : V_red × S → ℝ,
      v ⬝ᵥ (obsGramian A F LHat k₀ To *ᵥ v) =
        ((AHat ^ k₀) *ᵥ v) ⬝ᵥ (relGram (seqOf k₀) *ᵥ ((AHat ^ k₀) *ᵥ v)) := by
    intro k₀ v
    rw [obsGramian_quad_eq_range]
    symm
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp only [relGram, seqOf]
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    set u := LHat_m (k₀ + m) *ᵥ (FHat *ᵥ ((AHat ^ (m : ℕ)) *ᵥ ((AHat ^ k₀) *ᵥ v)))
    have hterm : ((AHatᵀ ^ (m : ℕ)) * FHatᵀ * (LHat_m (k₀ + m))ᵀ *
        LHat_m (k₀ + m) * FHat * (AHat ^ (m : ℕ))) *ᵥ ((AHat ^ k₀) *ᵥ v) =
        ((AHat ^ (m : ℕ))ᵀ * FHatᵀ * (LHat_m (k₀ + m))ᵀ) *ᵥ u := by
      rw [transpose_pow]; simp only [u, LHat_m, ← mulVec_mulVec]
    rw [hterm, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
  have hrel_pd : ∀ k₀ : ℕ, (relGram (seqOf k₀)).PosDef := by
    intro k₀
    have hsymm : (relGram (seqOf k₀)).IsSymm := by
      rw [IsSymm]; dsimp only [relGram]; rw [transpose_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [transpose_mul, transpose_transpose, transpose_pow, Matrix.mul_assoc]
    refine PosDef.of_dotProduct_mulVec_pos hsymm fun w hw ↦ ?_
    obtain ⟨v, hv⟩ := reducedA_pow_surjective (V_red := V_red) hX hlyap k₀ w
    dsimp only at hv
    have hv_ne : v ≠ 0 := fun h0 ↦ hw (by rw [← hv, h0, mulVec_zero])
    rw [star_trivial, ← hv, ← hgram_rel k₀ v]
    exact posDef_quad_pos (hgram_pd k₀) hv_ne
  let S_mat : Set (Matrix (V_red × S) (V_red × S) ℝ) := Set.range (fun k₀ ↦ relGram (seqOf k₀))
  have hS_finite : S_mat.Finite :=
    (Set.finite_range relGram).subset (by rintro _ ⟨k₀, rfl⟩; exact ⟨seqOf k₀, rfl⟩)
  let F_mat : Finset (Matrix (V_red × S) (V_red × S) ℝ) := hS_finite.toFinset
  have hF_nonempty : F_mat.Nonempty := ⟨relGram (seqOf 0), hS_finite.mem_toFinset.mpr ⟨0, rfl⟩⟩
  have hex_c : ∀ M : Matrix (V_red × S) (V_red × S) ℝ,
      ∃ c : ℝ, 0 < c ∧ (M.PosDef → ∀ w : V_red × S → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)) := by
    intro M
    by_cases hM : M.PosDef
    · obtain ⟨c₁, _, hc₁, _, hbds⟩ := exists_quad_bounds_of_posDef hM
      exact ⟨c₁, hc₁, fun _ w ↦ (hbds w).1⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hM h).elim⟩
  choose c_of hc_pos hc_bound using hex_c
  let c_min : ℝ := F_mat.inf' hF_nonempty c_of
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff hF_nonempty).mpr fun M _ ↦ hc_pos M
  let εo : ℝ := c_min * cX_min / cX_max
  refine ⟨To, hTo_pos, εo, by positivity, fun k₀ ↦ ?_⟩
  have hsymm :
      (obsGramian A F LHat k₀ To - εo • (1 : Matrix (V_red × S) (V_red × S) ℝ)).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_smul, transpose_one]
    exact congrArg (· - εo • 1) (obsGramian_isSymm A F LHat k₀ To)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hgram_rel k₀ v]
  set w := (AHat ^ k₀) *ᵥ v
  have hmem : relGram (seqOf k₀) ∈ F_mat := hS_finite.mem_toFinset.mpr ⟨k₀, rfl⟩
  have hw_lb : c_min * (w ⬝ᵥ w) ≤ w ⬝ᵥ (relGram (seqOf k₀) *ᵥ w) :=
    (mul_le_mul_of_nonneg_right (Finset.inf'_le c_of hmem) (dotProduct_self_nonneg w)).trans
      (hc_bound (relGram (seqOf k₀)) (hrel_pd k₀) w)
  have hw_norm_lb : (cX_min / cX_max) * (v ⬝ᵥ v) ≤ w ⬝ᵥ w := by
    have h1 : cX_min * (v ⬝ᵥ v) ≤ w ⬝ᵥ (XHat *ᵥ w) :=
      (reducedA_pow_quad_eq (V_red := V_red) hlyap k₀ v) ▸ (hX_bds v).1
    have h2 : w ⬝ᵥ (XHat *ᵥ w) ≤ cX_max * (w ⬝ᵥ w) := (hX_bds w).2
    rw [div_mul_eq_mul_div, div_le_iff₀' hcX_max]; linarith
  have hcomb : εo * (v ⬝ᵥ v) ≤ w ⬝ᵥ (relGram (seqOf k₀) *ᵥ w) := by
    calc εo * (v ⬝ᵥ v) = c_min * ((cX_min / cX_max) * (v ⬝ᵥ v)) := by dsimp only [εo]; ring
      _ ≤ c_min * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left hw_norm_lb hc_min_pos.le
      _ ≤ w ⬝ᵥ (relGram (seqOf k₀) *ᵥ w) := hw_lb
  linarith

/-- **Theorem 1** (finite-switching corollary, Section III): when the time-varying
graph switches among finitely many digraphs (`(Set.range L).Finite`), weak uniform observability
suffices for global state consensus. -/
theorem theorem1_sufficiency_finiteSwitching {V V_red S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {F : Matrix U S ℝ} {X : Matrix S S ℝ}
    {μ μBar : ℝ} {L : ℕ → Matrix V V ℝ}
    (hL : AssumptionL L μ μBar)
    (hX : X.PosDef) (hlyap : X = Aᵀ * X * A)
    (hBXB : ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef)
    (hF : F = Bᵀ * X * A)
    (hfinite : (Set.range L).Finite)
    (hobs : IsWeaklyUniformlyObservable A F (fun k ↦ reducedLaplacian frame (L k))) :
    AchievesGlobalStateConsensus A B F μ L :=
  theorem1_sufficiency_strong frame hL hX hlyap hBXB hF
    (isStronglyUniformlyObservable_of_isWeaklyUniformlyObservable_of_finite_range
      frame hX hlyap hfinite hobs)

end Theorem1Section

/-! ### 3. Section IV: KYP quadratic inequality and Theorem 2 -/

section Theorem2Section

/-- **Discrete-time KYP dissipation inequality for ARE solutions**: for any positive definite ARE
solution $X > 0$ (`IsAreSolution A B γ εγ X`) with feedback gain
$F = \text{areFeedbackGain}(A, B, X, \gamma)$ and closed-loop matrix $A_{\mathrm{cl}} = A - B F$,
$$(A_{\mathrm{cl}} \xi + B u)^\top X (A_{\mathrm{cl}} \xi + B u) - \xi^\top X \xi \le
  \gamma^2 \|u\|_2^2 - \|F \xi\|_2^2 - \varepsilon_\gamma \|\xi\|_2^2.$$ -/
theorem are_kyp_step_ineq {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {γ εγ : ℝ} {X : Matrix S S ℝ}
    (hare : IsAreSolution A B γ εγ X) (ξ : S → ℝ) (u : U → ℝ) :
    let F := areFeedbackGain A B X γ
    let Acl := A - B * F
    (Acl *ᵥ ξ + B *ᵥ u) ⬝ᵥ (X *ᵥ (Acl *ᵥ ξ + B *ᵥ u)) - ξ ⬝ᵥ (X *ᵥ ξ) ≤
      γ ^ 2 * (u ⬝ᵥ u) - (F *ᵥ ξ) ⬝ᵥ (F *ᵥ ξ) - εγ * (ξ ⬝ᵥ ξ) := by
  intro F Acl
  obtain ⟨hγ, -, hX, hBXB, hricc⟩ := hare
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hγ2_gt : 1 < γ ^ 2 := by nlinarith
  let α : ℝ := 1 - γ ^ (-2 : ℤ)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [_root_.zpow_neg, zpow_ofNat, sub_pos]; exact inv_lt_one_of_one_lt₀ hγ2_gt
  let M_U : Matrix U U ℝ := 1 + α • (Bᵀ * X * B)
  have hM_U : M_U.PosDef :=
    PosDef.one.add_posSemidef ((hX.posSemidef.conjTranspose_mul_mul_same B).smul hα_pos.le)
  have hMU_mul : M_U * M_U⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_U.isUnit)
  have hMU_F : M_U * F = Bᵀ * X * A := by
    dsimp only [F, M_U, α]; rw [areFeedbackGain_def, ← Matrix.mul_assoc, hMU_mul, Matrix.one_mul]
  have hX_symm : Xᵀ = X := hX.isHermitian.isSymm.eq
  have hMU_symm : M_Uᵀ = M_U := by
    dsimp only [M_U]
    simp only [transpose_add, transpose_one, transpose_smul, transpose_mul, transpose_transpose,
      hX_symm, Matrix.mul_assoc]
  have hFT_MU : Fᵀ * M_U = Aᵀ * X * B := by
    have htr := congrArg Matrix.transpose hMU_F
    rwa [Matrix.transpose_mul, hMU_symm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX_symm, ← Matrix.mul_assoc] at htr
  have hpush : ((1 : Matrix S S ℝ) + α • (B * Bᵀ * X))⁻¹ =
      1 - α • (B * M_U⁻¹ * Bᵀ * X) := by
    refine Matrix.inv_eq_right_inv ?_
    have hprod : ((1 : Matrix S S ℝ) + α • (B * Bᵀ * X)) *
        (1 - α • (B * M_U⁻¹ * Bᵀ * X)) =
        1 + α • (B * ((1 - M_U * M_U⁻¹) * (Bᵀ * X))) := by
      dsimp only [M_U]
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc,
        smul_add, smul_sub, _root_.smul_smul]
      abel_nf
    rw [hprod, hMU_mul, sub_self, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero]
  have hX_are : X = Aᵀ * X * A - α • (Fᵀ * M_U * F) + εγ • (1 : Matrix S S ℝ) := by
    calc X = Aᵀ * X * ((1 : Matrix S S ℝ) + α • (B * Bᵀ * X))⁻¹ * A + εγ • 1 := hricc
      _ = Aᵀ * X * (1 - α • (B * M_U⁻¹ * Bᵀ * X)) * A + εγ • 1 := by rw [hpush]
      _ = Aᵀ * X * A - α • (Aᵀ * X * B * (M_U⁻¹ * (Bᵀ * X * A))) + εγ • 1 := by
            simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
              Matrix.smul_mul, Matrix.mul_assoc]
      _ = Aᵀ * X * A - α • (Fᵀ * M_U * F) + εγ • 1 := by
            rw [← hMU_F, ← Matrix.mul_assoc M_U⁻¹ M_U F,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_U.isUnit),
              Matrix.one_mul, ← hFT_MU]
  let K : Matrix U U ℝ := (1 : Matrix U U ℝ) - (γ ^ (-2 : ℤ)) • (Bᵀ * X * B)
  have hK : K.PosDef := by
    have heq : K = (γ ^ (-2 : ℤ)) • ((γ ^ 2) • (1 : Matrix U U ℝ) - Bᵀ * X * B) := by
      dsimp only [K]
      rw [smul_sub, smul_smul, _root_.zpow_neg, zpow_ofNat,
        inv_mul_cancel₀ (pow_ne_zero 2 hγ_ne), one_smul]
    rw [heq]; exact hBXB.smul (zpow_pos hγ_pos _)
  have hK_symm : Kᵀ = K := hK.isHermitian.isSymm.eq
  have hBXAcl : Bᵀ * X * Acl = K * F := by
    dsimp only [Acl, K]
    rw [Matrix.mul_sub, ← hMU_F, Matrix.mul_assoc]
    dsimp only [M_U, α]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, sub_smul, one_smul,
      Matrix.mul_assoc]
    abel_nf
  have hAclXB : Aclᵀ * X * B = Fᵀ * K := by
    have htr := congrArg Matrix.transpose hBXAcl
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hX_symm,
      ← Matrix.mul_assoc, Matrix.transpose_mul, hK_symm] at htr
  let W : Matrix U U ℝ := 1 + (γ ^ (-2 : ℤ)) • K
  have hstein_cl : X - Aclᵀ * X * Acl = εγ • (1 : Matrix S S ℝ) + Fᵀ * W * F := by
    have hcl : Aclᵀ * X * Acl =
        Aᵀ * X * A - Fᵀ * M_U * F - Fᵀ * M_U * F + Fᵀ * (Bᵀ * X * B) * F := by
      calc Aclᵀ * X * Acl = (Aᵀ - Fᵀ * Bᵀ) * X * (A - B * F) := by
              dsimp only [Acl]; rw [Matrix.transpose_sub, Matrix.transpose_mul]
        _ = Aᵀ * X * A - Aᵀ * X * B * F - Fᵀ * (Bᵀ * X * A) + Fᵀ * (Bᵀ * X * B) * F := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel_nf
        _ = Aᵀ * X * A - Fᵀ * M_U * F - Fᵀ * M_U * F + Fᵀ * (Bᵀ * X * B) * F := by
              rw [← hFT_MU, ← hMU_F, Matrix.mul_assoc Fᵀ M_U F]
    have hmid : (2 - α) • M_U - Bᵀ * X * B = W := by
      dsimp only [M_U, W, K]
      rw [smul_add, smul_smul]
      have hsc1 : (2 - α) • (1 : Matrix U U ℝ) = (1 + γ ^ (-2 : ℤ)) • (1 : Matrix U U ℝ) := by
        congr 1; dsimp only [α]; ring
      have hsc2 : ((2 - α) * α) • (Bᵀ * X * B) - Bᵀ * X * B =
          -(γ ^ (-2 : ℤ) * γ ^ (-2 : ℤ)) • (Bᵀ * X * B) := by
        calc ((2 - α) * α) • (Bᵀ * X * B) - Bᵀ * X * B
            = ((2 - α) * α - 1) • (Bᵀ * X * B) := by rw [sub_smul, one_smul]
          _ = -(γ ^ (-2 : ℤ) * γ ^ (-2 : ℤ)) • (Bᵀ * X * B) := by congr 1; dsimp only [α]; ring
      rw [add_sub_assoc, hsc1, hsc2, add_smul, one_smul, smul_sub, smul_smul, neg_smul,
        sub_eq_add_neg, add_assoc]
    have hF_mid : Fᵀ * ((2 - α) • M_U - Bᵀ * X * B) * F =
        Fᵀ * M_U * F + Fᵀ * M_U * F - α • (Fᵀ * M_U * F) - Fᵀ * (Bᵀ * X * B) * F := by
      rw [sub_smul, two_smul]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul]
    calc X - Aclᵀ * X * Acl
        = (Aᵀ * X * A - α • (Fᵀ * M_U * F) + εγ • 1) -
            (Aᵀ * X * A - Fᵀ * M_U * F - Fᵀ * M_U * F + Fᵀ * (Bᵀ * X * B) * F) := by
            rw [hcl, ← hX_are]
      _ = εγ • 1 + Fᵀ * ((2 - α) • M_U - Bᵀ * X * B) * F := by
            rw [hF_mid]; abel_nf
      _ = εγ • (1 : Matrix S S ℝ) + Fᵀ * W * F := by rw [hmid]
  have hBXB_eq : Bᵀ * X * B = (γ ^ 2) • ((1 : Matrix U U ℝ) - K) := by
    dsimp only [K]
    rw [sub_sub_cancel, smul_smul, _root_.zpow_neg, zpow_ofNat,
      mul_inv_cancel₀ (pow_ne_zero 2 hγ_ne), one_smul]
  set y := F *ᵥ ξ
  let d : U → ℝ := γ • u - (γ⁻¹) • y
  have hd_nonneg : 0 ≤ d ⬝ᵥ (K *ᵥ d) := posSemidef_quad_nonneg hK.posSemidef d
  have hd_exp : d ⬝ᵥ (K *ᵥ d) = γ ^ 2 * (u ⬝ᵥ (K *ᵥ u)) - 2 * (y ⬝ᵥ (K *ᵥ u)) +
      (γ ^ (-2 : ℤ)) * (y ⬝ᵥ (K *ᵥ y)) := by
    have hKd : K *ᵥ d = γ • (K *ᵥ u) - (γ⁻¹) • (K *ᵥ y) := by
      dsimp only [d]; rw [mulVec_sub, mulVec_smul, mulVec_smul]
    have hsym_q : u ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ u) := by
      rw [dotProduct_comm u (K *ᵥ y), mulVec_dotProduct_mulVec, hK_symm]
    have h1 : γ * (γ * (u ⬝ᵥ (K *ᵥ u))) = γ ^ 2 * (u ⬝ᵥ (K *ᵥ u)) := by ring
    have h2 : γ⁻¹ * (γ * (y ⬝ᵥ (K *ᵥ u))) = y ⬝ᵥ (K *ᵥ u) := by
      rw [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul]
    have h3 : γ * (γ⁻¹ * (y ⬝ᵥ (K *ᵥ u))) = y ⬝ᵥ (K *ᵥ u) := by
      rw [← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    have h4 : γ⁻¹ * (γ⁻¹ * (y ⬝ᵥ (K *ᵥ y))) = γ ^ (-2 : ℤ) * (y ⬝ᵥ (K *ᵥ y)) := by
      rw [← mul_assoc, _root_.zpow_neg, zpow_ofNat, ← mul_inv, sq]
    rw [hKd, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul]
    simp only [smul_eq_mul]
    rw [hsym_q, h1, h2, h3, h4]
    ring
  have hstep_exp : (Acl *ᵥ ξ + B *ᵥ u) ⬝ᵥ (X *ᵥ (Acl *ᵥ ξ + B *ᵥ u)) - ξ ⬝ᵥ (X *ᵥ ξ) =
      γ ^ 2 * (u ⬝ᵥ u) - y ⬝ᵥ y - εγ * (ξ ⬝ᵥ ξ) - d ⬝ᵥ (K *ᵥ d) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have ht1 : (Acl *ᵥ ξ) ⬝ᵥ (X *ᵥ (Acl *ᵥ ξ)) - ξ ⬝ᵥ (X *ᵥ ξ) =
        -εγ * (ξ ⬝ᵥ ξ) - y ⬝ᵥ y - (γ ^ (-2 : ℤ)) * (y ⬝ᵥ (K *ᵥ y)) := by
      have hsub : (Acl *ᵥ ξ) ⬝ᵥ (X *ᵥ (Acl *ᵥ ξ)) - ξ ⬝ᵥ (X *ᵥ ξ) =
          -(ξ ⬝ᵥ ((X - Aclᵀ * X * Acl) *ᵥ ξ)) := by
        rw [mulVec_dotProduct_mulVec Acl ξ (X *ᵥ (Acl *ᵥ ξ)), mulVec_mulVec, mulVec_mulVec,
          sub_mulVec X (Aclᵀ * X * Acl) ξ, dotProduct_sub]; ring
      rw [hsub, hstein_cl, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        ← mulVec_dotProduct_mulVec F ξ (W *ᵥ (F *ᵥ ξ)),
        show W *ᵥ y = y + (γ ^ (-2 : ℤ)) • (K *ᵥ y) by
          dsimp only [W]; rw [add_mulVec, one_mulVec, smul_mulVec],
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have ht2 : (Acl *ᵥ ξ) ⬝ᵥ (X *ᵥ (B *ᵥ u)) = y ⬝ᵥ (K *ᵥ u) := by
      rw [mulVec_dotProduct_mulVec Acl ξ (X *ᵥ (B *ᵥ u)), mulVec_mulVec, mulVec_mulVec, hAclXB,
        ← mulVec_mulVec, ← mulVec_dotProduct_mulVec F ξ (K *ᵥ u)]
    have ht3 : (B *ᵥ u) ⬝ᵥ (X *ᵥ (Acl *ᵥ ξ)) = y ⬝ᵥ (K *ᵥ u) := by
      rw [mulVec_dotProduct_mulVec B u (X *ᵥ (Acl *ᵥ ξ)), mulVec_mulVec, mulVec_mulVec, hBXAcl,
        ← mulVec_mulVec, dotProduct_comm u (K *ᵥ y), mulVec_dotProduct_mulVec K y u, hK_symm]
    have ht4 : (B *ᵥ u) ⬝ᵥ (X *ᵥ (B *ᵥ u)) = γ ^ 2 * (u ⬝ᵥ u) - γ ^ 2 * (u ⬝ᵥ (K *ᵥ u)) := by
      rw [mulVec_dotProduct_mulVec B u (X *ᵥ (B *ᵥ u)), mulVec_mulVec, mulVec_mulVec, hBXB_eq,
        smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]; ring
    rw [hd_exp]; linarith
  linarith

/-- **Theorem 2** (Section IV — State consensus for neutrally unstable
MASs): under Assumptions (A) and (L), let $X > 0$ solve the ARE (Eq. (22)) with $\gamma > 1$,
$\varepsilon_\gamma > 0$, and gain $F = [I + (1 - \gamma^{-2}) B^\top X B]^{-1} B^\top X A$
(Eq. (23)). If there exist $T_c > 0$ and $\varepsilon > 0$ such that
$\gamma \sqrt{1 - \varepsilon \mu (\overline{\mu} - \mu)} \le 1$ and the persistency-of-excitation
inequality (Eq. (24)) holds over every window $[k_0, k_0 + T_c]$,
then the feedback MAS achieves global state consensus exponentially fast. -/
theorem theorem2_consensus_neutrallyUnstable {V V_red S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (frame : OrthogonalConsensusFrame V V_red)
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {F : Matrix U S ℝ} {X : Matrix S S ℝ}
    {γ εγ μ μBar : ℝ} {L : ℕ → Matrix V V ℝ}
    (hL : AssumptionL L μ μBar)
    (hare : IsAreSolution A B γ εγ X)
    (hF : F = areFeedbackGain A B X γ)
    (Tc : ℕ) (hTc : 0 < Tc) (ε : ℝ) (hε : 0 < ε)
    (hγ_small : γ * Real.sqrt (1 - ε * μ * (μBar - μ)) ≤ 1)
    (hpersist : ∀ xHat₀ : V_red × S → ℝ, ∀ k₀ : ℕ,
      let xHat := reducedTrajectory A B F μ (fun k ↦ reducedLaplacian frame (L k)) xHat₀
      let yHat := fun k ↦ reducedF F *ᵥ xHat k
      ε * ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k) ≤
        ∑ k ∈ Finset.Icc k₀ (k₀ + Tc),
          ((reducedLaplacianM (reducedLaplacian frame (L k)) *ᵥ yHat k) ⬝ᵥ
            (reducedLaplacianM (reducedLaplacian frame (L k)) *ᵥ yHat k))) :
    AchievesGlobalStateConsensus A B F μ L := by
  rw [lemma1_consensus_iff_reduced_asymp_stable frame A B F μ hL]
  intro xHat₀
  by_cases hVred : Nonempty V_red
  · have ⟨hγ, hεγ, hX, _, _⟩ := hare
    have hγ_pos : 0 < γ := by linarith
    let LHat : ℕ → Matrix V_red V_red ℝ := fun k ↦ reducedLaplacian frame (L k)
    let AHat := reducedA (V_red := V_red) A
    let BHat := reducedB (V_red := V_red) B
    let FHat := reducedF (V_red := V_red) F
    let LHat_m := fun k ↦ reducedLaplacianM (U := U) (LHat k)
    let Δ_m := fun k ↦ reducedDeltaM (U := U) μ (LHat k)
    let XHat : Matrix (V_red × S) (V_red × S) ℝ := (1 : Matrix V_red V_red ℝ) ⊗ₖ X
    have hXHat : XHat.PosDef := kronecker_one_posDef hX
    obtain ⟨cX_min, cX_max, hcX_min, hcX_max, hX_bds⟩ := exists_quad_bounds_of_posDef hXHat
    let xHat := reducedTrajectory A B F μ LHat xHat₀
    let yHat : ℕ → V_red × U → ℝ := fun k ↦ FHat *ᵥ xHat k
    let vHat : ℕ → V_red × U → ℝ := fun k ↦ Δ_m k *ᵥ yHat k
    let Wen : ℕ → ℝ := fun k ↦ xHat k ⬝ᵥ (XHat *ᵥ xHat k)
    have hWen_nonneg : ∀ k : ℕ, 0 ≤ Wen k := fun k ↦ posSemidef_quad_nonneg hXHat.posSemidef _
    have hx_step : ∀ k : ℕ, xHat (k + 1) = (AHat - BHat * FHat) *ᵥ xHat k + BHat *ᵥ vHat k := by
      intro k
      dsimp only [xHat, AHat, BHat, FHat, vHat, yHat, Δ_m]
      rw [reducedTrajectory_succ, (remark2_reducedClosedLoopMatrix_eq A B F μ (LHat k)).2,
        add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hstep_kyp : ∀ k : ℕ,
        Wen (k + 1) - Wen k ≤
          γ ^ 2 * (vHat k ⬝ᵥ vHat k) - (yHat k ⬝ᵥ yHat k) - εγ * (xHat k ⬝ᵥ xHat k) := by
      intro k
      have hAcl_kron : AHat - BHat * FHat = (1 : Matrix V_red V_red ℝ) ⊗ₖ (A - B * F) := by
        dsimp only [AHat, BHat, FHat]
        rw [reducedA_def, reducedB_def, reducedF_def, ← mul_kronecker_mul, Matrix.one_mul]
        ext ⟨r, s⟩ ⟨r', s'⟩
        simp [kroneckerMap_apply, Matrix.one_apply, mul_sub]
      dsimp only [Wen]
      rw [kronecker_one_quad_eq X (xHat (k + 1)), kronecker_one_quad_eq X (xHat k),
        show vHat k ⬝ᵥ vHat k = ∑ r : V_red, (fun a ↦ vHat k (r, a)) ⬝ᵥ (fun a ↦ vHat k (r, a)) by
          simp only [dotProduct, Fintype.sum_prod_type],
        show yHat k ⬝ᵥ yHat k = ∑ r : V_red, (fun a ↦ yHat k (r, a)) ⬝ᵥ (fun a ↦ yHat k (r, a)) by
          simp only [dotProduct, Fintype.sum_prod_type],
        show xHat k ⬝ᵥ xHat k = ∑ r : V_red, (fun s ↦ xHat k (r, s)) ⬝ᵥ (fun s ↦ xHat k (r, s)) by
          simp only [dotProduct, Fintype.sum_prod_type],
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hrow_x : (fun s ↦ xHat (k + 1) (r, s)) =
          (A - B * F) *ᵥ (fun s ↦ xHat k (r, s)) + B *ᵥ (fun a ↦ vHat k (r, a)) := by
        ext s
        rw [hx_step k, Pi.add_apply, hAcl_kron]
        exact congrFun (kronecker_one_mulVec_apply (A - B * F) (xHat k) r) s ▸
          congrFun (kronecker_one_mulVec_apply B (vHat k) r) s ▸ rfl
      have hrow_y : (fun a ↦ yHat k (r, a)) = F *ᵥ (fun s ↦ xHat k (r, s)) :=
        kronecker_one_mulVec_apply F (xHat k) r
      have hkyp := are_kyp_step_ineq hare (fun s ↦ xHat k (r, s)) (fun a ↦ vHat k (r, a))
      rw [← hF] at hkyp
      rwa [hrow_x, hrow_y]
    have hγ_coeff : γ ^ 2 * (1 - ε * μ * (μBar - μ)) ≤ 1 := by
      set r := 1 - ε * μ * (μBar - μ)
      by_cases hr : r ≤ 0
      · have : γ ^ 2 * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) hr; linarith
      · push Not at hr
        have hsq := pow_le_pow_left₀ (mul_nonneg hγ_pos.le (Real.sqrt_nonneg r)) hγ_small 2
        rwa [mul_pow, Real.sq_sqrt hr.le, one_pow] at hsq
    set δ : ℝ := min (1 / 2) (εγ / cX_max)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hεγ hcX_max)
    have hwin_decay : ∀ k₀ : ℕ, Wen (k₀ + Tc + 1) ≤ (1 - δ) * Wen k₀ := by
      intro k₀
      have hsum_kyp := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc k₀ (k₀ + Tc)) ↦ hstep_kyp k
      rw [sum_Icc_sub Wen k₀ Tc, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_kyp
      have hv_bound : ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (vHat k ⬝ᵥ vHat k) ≤
          (1 - ε * μ * (μBar - μ)) *
            ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k) := by
        have hsum_v := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc k₀ (k₀ + Tc)) ↦
          reducedDeltaM_quad_ineq frame hL k (yHat k)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_v
        have hmul_per := mul_le_mul_of_nonneg_left (hpersist xHat₀ k₀)
          (mul_nonneg hL.1.le (sub_nonneg.mpr hL.2.1.le))
        calc ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (vHat k ⬝ᵥ vHat k)
            ≤ ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k) -
                μ * (μBar - μ) *
                  ∑ k ∈ Finset.Icc k₀ (k₀ + Tc),
                    ((LHat_m k *ᵥ yHat k) ⬝ᵥ (LHat_m k *ᵥ yHat k)) := hsum_v
          _ ≤ ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k) -
                μ * (μBar - μ) *
                  (ε * ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k)) := by linarith
          _ = (1 - ε * μ * (μBar - μ)) *
                ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k) := by ring
      have hy_term_le : γ ^ 2 * ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (vHat k ⬝ᵥ vHat k) -
          ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k) ≤ 0 := by
        have hpos_prod : 0 < ε * μ * (μBar - μ) :=
          mul_pos (mul_pos hε hL.1) (sub_pos.mpr hL.2.1)
        have hmul := mul_le_mul_of_nonneg_left hv_bound (sq_nonneg γ)
        calc γ ^ 2 * ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (vHat k ⬝ᵥ vHat k) -
              ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k)
            ≤ (γ ^ 2 * (1 - ε * μ * (μBar - μ)) - 1) *
                ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (yHat k ⬝ᵥ yHat k) := by linarith [hpos_prod]
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
                (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
      have hεγ_x : εγ * (xHat k₀ ⬝ᵥ xHat k₀) ≤
          εγ * ∑ k ∈ Finset.Icc k₀ (k₀ + Tc), (xHat k ⬝ᵥ xHat k) :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun _ _ ↦ dotProduct_self_nonneg _)
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hεγ.le
      have hx_norm_lb : (1 / cX_max) * Wen k₀ ≤ xHat k₀ ⬝ᵥ xHat k₀ := by
        rw [one_div, inv_mul_le_iff₀ hcX_max]; exact (hX_bds (xHat k₀)).2
      have hδ_le : δ * Wen k₀ ≤ εγ * (xHat k₀ ⬝ᵥ xHat k₀) := by
        calc δ * Wen k₀ ≤ (εγ / cX_max) * Wen k₀ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (hWen_nonneg k₀)
          _ = εγ * ((1 / cX_max) * Wen k₀) := by ring
          _ ≤ εγ * (xHat k₀ ⬝ᵥ xHat k₀) := mul_le_mul_of_nonneg_left hx_norm_lb hεγ.le
      linarith
    let Kcl : ℝ := ∑ i : V_red × S, ∑ j : V_red × S, (AHat - BHat * FHat) i j ^ 2
    let KB : ℝ := ∑ i : V_red × S, ∑ j : V_red × U, BHat i j ^ 2
    let KF : ℝ := ∑ i : V_red × U, ∑ j : V_red × S, FHat i j ^ 2
    let Cv : ℝ := 2 + 2 * μ ^ 2 * (4 / μBar ^ 2)
    let Cx : ℝ := 2 * Kcl + 2 * KB * Cv * KF
    let Cone : ℝ := max 1 ((cX_max / cX_min) * Cx)
    have hstep_growth : ∀ k : ℕ, Wen (k + 1) ≤ Cone * Wen k := by
      intro k
      have hv_b : vHat k ⬝ᵥ vHat k ≤ Cv * (yHat k ⬝ᵥ yHat k) := by
        have hstep_v : vHat k = yHat k + (-μ) • (LHat_m k *ᵥ yHat k) := by
          dsimp only [vHat, Δ_m, LHat_m]
          rw [reducedDeltaM_def, sub_mulVec, one_mulVec, smul_mulVec, neg_smul, sub_eq_add_neg]
        have h1 := norm_sq_add_le (yHat k) ((-μ) • (LHat_m k *ᵥ yHat k))
        have hsm : ((-μ) • (LHat_m k *ᵥ yHat k)) ⬝ᵥ ((-μ) • (LHat_m k *ᵥ yHat k)) =
            μ ^ 2 * ((LHat_m k *ᵥ yHat k) ⬝ᵥ (LHat_m k *ᵥ yHat k)) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 := reducedLaplacianM_opNorm_bound frame hL k (yHat k)
        rw [← hstep_v, hsm] at h1
        dsimp only [Cv]; nlinarith [sq_nonneg μ]
      have hKB_nn : 0 ≤ KB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hx_norm_next : xHat (k + 1) ⬝ᵥ xHat (k + 1) ≤ Cx * (xHat k ⬝ᵥ xHat k) := by
        have h1 := norm_sq_add_le ((AHat - BHat * FHat) *ᵥ xHat k) (BHat *ᵥ vHat k)
        have h2 := mulVec_norm_sq_le_sum_sq (AHat - BHat * FHat) (xHat k)
        have h3 := mulVec_norm_sq_le_sum_sq BHat (vHat k)
        have h4 : yHat k ⬝ᵥ yHat k ≤ KF * (xHat k ⬝ᵥ xHat k) :=
          mulVec_norm_sq_le_sum_sq FHat (xHat k)
        rw [← hx_step k] at h1
        have h34 : BHat *ᵥ vHat k ⬝ᵥ (BHat *ᵥ vHat k) ≤ KB * Cv * KF * (xHat k ⬝ᵥ xHat k) := by
          calc BHat *ᵥ vHat k ⬝ᵥ (BHat *ᵥ vHat k) ≤ KB * (vHat k ⬝ᵥ vHat k) := h3
            _ ≤ KB * (Cv * (yHat k ⬝ᵥ yHat k)) := mul_le_mul_of_nonneg_left hv_b hKB_nn
            _ ≤ KB * (Cv * (KF * (xHat k ⬝ᵥ xHat k))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hKB_nn
            _ = KB * Cv * KF * (xHat k ⬝ᵥ xHat k) := by ring
        dsimp only [Cx]; linarith
      calc Wen (k + 1)
          ≤ cX_max * (xHat (k + 1) ⬝ᵥ xHat (k + 1)) := (hX_bds (xHat (k + 1))).2
        _ ≤ cX_max * (Cx * (xHat k ⬝ᵥ xHat k)) := mul_le_mul_of_nonneg_left hx_norm_next hcX_max.le
        _ ≤ cX_max * (Cx * (Wen k / cX_min)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                hcX_max.le
              rw [le_div_iff₀' hcX_min]; exact (hX_bds (xHat k)).1
        _ = (cX_max / cX_min) * Cx * Wen k := by ring
        _ ≤ Cone * Wen k := mul_le_mul_of_nonneg_right (le_max_right _ _) (hWen_nonneg k)
    exact tendsto_zero_of_quad_tendsto_zero hXHat
      (tendsto_zero_of_window_decay hWen_nonneg (le_max_left 1 _) hstep_growth hδ_pos
        (min_le_left _ _) hwin_decay)
  · rw [not_nonempty_iff] at hVred
    have hzero : reducedTrajectory A B F μ (fun k ↦ reducedLaplacian frame (L k)) xHat₀ =
        fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hzero]
    exact tendsto_const_nhds

end Theorem2Section

end Papers.arxiv_1710_03398
