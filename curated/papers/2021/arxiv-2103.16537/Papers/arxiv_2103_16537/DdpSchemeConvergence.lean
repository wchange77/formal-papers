module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.ValueFunctionPaths
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.ViscosityHJB
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence of Fully Discretised Dynamic Programming `(DDP)` Schemes

Formalisation of Section 5.4 (`chapters/dphjb.tex`) and Appendix B (`chapters/appendix.tex`) for
`arXiv:2103.16537` under standard Lean axioms: DAG existence and uniqueness for `(DDP)` schemes,
sharp boundary-overshoot stability bounds and counterexample to the claimed `‖f‖_∞` bound, the
canonical discrete cone-ball family `discreteConeBall` (plus `(0, 0)` erratum on the unpunctured
expression), and Barles–Souganidis convergence (Theorem 5) for both exact
and locally uniformly convergent perturbed forcing sequences.

## Main declarations

* `Papers.arxiv_2103_16537.ddpSweepOp`, `exists_unique_ddpSchemeSolution`: DAG existence and
  uniqueness for `(DDP)`.
* `Papers.arxiv_2103_16537.ddpScheme_le_sharp_bound`, `ddpScheme_exceeds_sup_norm`: sharp
  stability bound $0 \le u_h(x) \le \|f\|_\infty ((x_1 + x_2)/2 + \eta_h)$ and explicit
  counterexample to `0 ≤ u_h ≤ ‖f‖_∞` (`chapters/appendix.tex:85`).
* `Papers.arxiv_2103_16537.discreteConeBall`, `discreteConeBallPaper`,
  `zero_mem_discreteConeBallPaper`, `isDiscreteDirectionFamily_discreteConeBall`: canonical
  discrete cone-ball family $A_h = \{\alpha \in \mathbb{N}_0^2 \setminus \{0\} :
  |\alpha| \le k h^{-r}\}$ ($k > 0, 0 < r < 1$) and $(0, 0)$ erratum (`chapters/dphjb.tex:526`).
* `Papers.arxiv_2103_16537.ddpScheme_convergesOnGrid_of_perturbedForcing`,
  `ddpScheme_convergesOnGrid`: Barles–Souganidis convergence of `(DDP)` (Theorem 5).

## Source correspondence

* `chapters/dphjb.tex`: Section 5.4.
* `chapters/appendix.tex`: Appendix B.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Discrete Direction Families and DAG Solvability -/

theorem natVec2_eq_zero_iff (p : ℕ × ℕ) : natVec2 p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    have h0 : (p.1 : ℝ) = 0 := by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    have h1 : (p.2 : ℝ) = 0 := by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    ext <;> [exact_mod_cast h0; exact_mod_cast h1]
  · rintro rfl; ext i; fin_cases i <;> simp

theorem norm_natVec2_pos {p : ℕ × ℕ} (hp : p ≠ (0, 0)) : 0 < ‖natVec2 p‖ :=
  norm_pos_iff.mpr (mt (natVec2_eq_zero_iff p).mp hp)

theorem unit_natVec2_mem_lp2 {p : ℕ × ℕ} (hp : p ≠ (0, 0)) :
    (‖natVec2 p‖)⁻¹ • natVec2 p ∈ lpDirectionSphere 2 1 := by
  have hpos := norm_natVec2_pos hp
  rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff]
  refine ⟨⟨by simp only [PiLp.smul_apply, smul_eq_mul, natVec2_zero_apply]; positivity,
    by simp only [PiLp.smul_apply, smul_eq_mul, natVec2_one_apply]; positivity⟩, ?_⟩
  have heq : WithLp.toLp 2 (WithLp.ofLp ((‖natVec2 p‖)⁻¹ • natVec2 p)) =
      (‖natVec2 p‖)⁻¹ • natVec2 p := rfl
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem IsDiscreteDirectionFamily.nonempty_eventually {Ah : ℝ → Finset (ℕ × ℕ)}
    (hAh : IsDiscreteDirectionFamily Ah) :
    ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → (Ah h).Nonempty := by
  have he1 : vec2 1 0 ∈ lpDirectionSphere 2 1 := by
    rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff]
    refine ⟨by simp, ?_⟩
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs]
  obtain ⟨h₀, hh₀, hdens⟩ :=
    (isDiscreteDirectionFamily_iff.mp hAh).2.2 (vec2 1 0) he1 1 zero_lt_one
  exact ⟨h₀, hh₀, fun h hh hh0 ↦ let ⟨p, hp, _⟩ := hdens h hh hh0; ⟨p, hp⟩⟩

theorem ddpSchemeRhs_bddAbove (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    BddAbove ((fun p : ℕ × ℕ ↦ let α := natVec2 p;
      u (x - gridStep N • α) + gridStep N * f x * Real.sqrt (α 0 * α 1)) ''
      (Ah (gridStep N) : Set (ℕ × ℕ))) :=
  ((Ah (gridStep N)).finite_toSet.image _).bddAbove

/-- Single-sweep update operator for the fully discretised dynamic programming `(DDP)` scheme. -/
def ddpSweepOp (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite ℝ (x ∈ gridInterior N) (Classical.propDecidable _) (ddpSchemeRhs Ah f N x u) 0

/-- Definitional unfolding of `ddpSweepOp`. -/
theorem ddpSweepOp_def (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ddpSweepOp Ah f N u x =
      @ite ℝ (x ∈ gridInterior N) (Classical.propDecidable _) (ddpSchemeRhs Ah f N x u) 0 := by rfl

private lemma ddpSweepOp_of_mem {Ah : ℝ → Finset (ℕ × ℕ)} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {N : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridInterior N) :
    ddpSweepOp Ah f N u x = ddpSchemeRhs Ah f N x u := by
  rw [ddpSweepOp_def]; split_ifs; rfl

private lemma ddpSweepOp_of_not_mem {Ah : ℝ → Finset (ℕ × ℕ)} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {N : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ gridInterior N) :
    ddpSweepOp Ah f N u x = 0 := by
  rw [ddpSweepOp_def]; split_ifs; rfl

private lemma ddp_step_coord_cases {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    {p : ℕ × ℕ} (hp0 : p ≠ (0, 0)) :
    let x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
    let y := x - gridStep N • natVec2 p
    (y 0 ≤ 0 ∨ y 1 ≤ 0) ∨
      (∃ i' j' : ℕ, i' ≤ N ∧ j' ≤ N ∧ i' + j' < i + j ∧
        y = vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) := by
  intro x y
  have hh := gridStep_pos hN
  have hy0 : y 0 = ((i : ℝ) - (p.1 : ℝ)) * gridStep N := by
    simp only [y, x, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero_apply,
      natVec2_zero_apply]
    ring
  have hy1 : y 1 = ((j : ℝ) - (p.2 : ℝ)) * gridStep N := by
    simp only [y, x, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_one_apply,
      natVec2_one_apply]
    ring
  by_cases hle : i ≤ p.1 ∨ j ≤ p.2
  · left
    rcases hle with hi_le | hj_le
    · left; rw [hy0]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hi_le)) hh.le
    · right; rw [hy1]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hj_le)) hh.le
  · right
    push Not at hle
    have hsum : 1 ≤ p.1 + p.2 := by
      rcases p with ⟨a, b⟩
      by_contra h0; exact hp0 (by ext <;> dsimp <;> omega)
    refine ⟨i - p.1, j - p.2, by omega, by omega, by omega, ?_⟩
    ext k; fin_cases k
    · dsimp; rw [hy0, vec2_zero_apply, Nat.cast_sub hle.1.le]
    · dsimp; rw [hy1, vec2_one_apply, Nat.cast_sub hle.2.le]

/-- DAG existence and uniqueness for `(DDP)`: whenever $(0, 0) \notin A_{1/N}$ and $N \ge 1$,
there exists a solution to `IsDdpSchemeSolution Ah f N`, and any two solutions agree everywhere on
`[0, 1]_{1/N}^2` and on `{x | x 0 ≤ 0 ∨ x 1 ≤ 0}`. -/
theorem exists_unique_ddpSchemeSolution {Ah : ℝ → Finset (ℕ × ℕ)}
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (h0 : (0, 0) ∉ Ah (gridStep N)) :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsDdpSchemeSolution Ah f N u) ∧
    (∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDdpSchemeSolution Ah f N u₁ → IsDdpSchemeSolution Ah f N u₂ →
        ∀ y : EuclideanSpace ℝ (Fin 2), (y ∈ grid01 N ∨ y 0 ≤ 0 ∨ y 1 ≤ 0) → u₁ y = u₂ y) := by
  classical
  have hstep_congr : ∀ (s : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ z : EuclideanSpace ℝ (Fin 2), (z 0 ≤ 0 ∨ z 1 ≤ 0) → u z = v z) →
      (∀ i' j' : ℕ, i' ≤ N → j' ≤ N → i' + j' ≤ s →
        u (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) =
          v (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N))) →
      ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s + 1 →
        ddpSweepOp Ah f N u (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) =
          ddpSweepOp Ah f N v (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s u v hzero huv i j hi hj hij
    rw [ddpSweepOp_def, ddpSweepOp_def]
    split_ifs with hint
    · rw [ddpSchemeRhs_def, ddpSchemeRhs_def]
      congr 1; ext val; constructor <;>
      · rintro ⟨p, hp, rfl⟩
        refine ⟨p, hp, ?_⟩
        have hp0 : p ≠ (0, 0) := fun heq ↦ h0 (heq ▸ hp)
        have hcases := ddp_step_coord_cases hN hi hj hp0
        rcases hcases with hbd_y | ⟨i', j', hi'N, hj'N, hlt, hy_eq⟩
        · dsimp only; rw [hzero _ hbd_y]
        · dsimp only; rw [hy_eq, huv i' j' hi'N hj'N (by omega)]
    · rfl
  let T := ddpSweepOp Ah f N
  have hT_zero : ∀ (m : ℕ) (z : EuclideanSpace ℝ (Fin 2)), (z 0 ≤ 0 ∨ z 1 ≤ 0) →
      (T^[m] 0) z = 0 := by
    intro m z hz
    cases m with
    | zero => rfl
    | succ k =>
        rw [Function.iterate_succ_apply']
        refine ddpSweepOp_of_not_mem fun hz_int ↦ ?_
        have hd := mem_hjbDomain_iff.mp (gridInterior_subset_hjbDomain hN hz_int)
        rcases hz with h0z | h1z <;> linarith
  have hstab_iter : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      (T^[s + 1] 0) (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) =
        (T^[s] 0) (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s
    induction s with
    | zero =>
        intro i j _ _ hij
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        have hnot : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∉ gridInterior N := by
          intro hm
          have hd := mem_hjbDomain_iff.mp (gridInterior_subset_hjbDomain hN hm)
          simp at hd
        rw [Function.iterate_one, Function.iterate_zero_apply, Pi.zero_apply]
        exact ddpSweepOp_of_not_mem hnot
    | succ s ih =>
        intro i j hi hj hij
        rw [Function.iterate_succ_apply' T (s + 1) 0, Function.iterate_succ_apply' T s 0]
        exact hstep_congr s (T (T^[s] 0)) (T^[s] 0)
          (fun z hz ↦ by
            rw [← Function.iterate_succ_apply' T s 0, hT_zero (s + 1) z hz, hT_zero s z hz])
          (fun i' j' hi' hj' hs' ↦ by
            rw [← Function.iterate_succ_apply' T s 0]
            exact ih i' j' hi' hj' hs') i j hi hj hij
  let u_N := T^[2 * N] 0
  have hu_sol : IsDdpSchemeSolution Ah f N u_N := by
    rw [isDdpSchemeSolution_iff]
    refine ⟨fun x hx ↦ hT_zero (2 * N) x hx, fun x hx ↦ ?_⟩
    have hx_g := gridInterior_subset_grid01 N hx
    rw [mem_grid01_iff] at hx_g
    rcases hx_g with ⟨i, j, hi, hj, rfl⟩
    have heq := hstab_iter (2 * N) i j hi hj (by omega)
    rw [Function.iterate_succ_apply'] at heq
    dsimp only [u_N, T] at heq ⊢
    rw [← heq, ddpSweepOp_of_mem hx]
  refine ⟨⟨u_N, hu_sol⟩, fun u₁ u₂ h₁ h₂ y hy ↦ ?_⟩
  rw [isDdpSchemeSolution_iff] at h₁ h₂
  have hzero : ∀ z : EuclideanSpace ℝ (Fin 2), (z 0 ≤ 0 ∨ z 1 ≤ 0) → u₁ z = u₂ z := fun z hz ↦ by
    rw [h₁.1 z hz, h₂.1 z hz]
  have hind : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      u₁ (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) =
        u₂ (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s
    induction s with
    | zero =>
        intro i j _ _ hij
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        exact hzero _ (Or.inl (by simp))
    | succ s ih =>
        intro i j hi hj hij
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by
          rw [← grid01_eq_union N]; exact mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        rcases hx_u with hbd_x | hint_x
        · exact hzero x ((mem_inflowBoundary_iff.mp (mem_gridBoundary_iff.mp hbd_x).2).2.imp
            le_of_eq le_of_eq)
        · rw [h₁.2 x hint_x, h₂.2 x hint_x]
          have hsw := hstep_congr s u₁ u₂ hzero ih i j hi hj hij
          rwa [show vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N) = x from rfl,
            ddpSweepOp_of_mem hint_x, ddpSweepOp_of_mem hint_x] at hsw
  rcases hy with hy_g | hy_bd
  · rw [mem_grid01_iff] at hy_g
    rcases hy_g with ⟨i, j, hi, hj, rfl⟩
    exact hind (2 * N) i j hi hj (by omega)
  · exact hzero y hy_bd

/-! ### Section 2: Sharp Stability Bounds and Inflow Overshoot Erratum -/

/-- Weighted AM–GM linear barrier bound for `(DDP)` solutions on `[0, 1]_{1/N}^2`, accounting for
the discrete boundary overshoot `M_f * η`. -/
theorem ddpScheme_le_amgm_barrier {Ah : ℝ → Finset (ℕ × ℕ)}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f η ε : ℝ} (hM_f : 0 ≤ M_f) (hη : 0 ≤ η) (hε : 0 < ε)
    {N : ℕ} (hf : ∀ x ∈ gridInterior N, 0 ≤ f x ∧ f x ≤ M_f)
    (hN : 1 ≤ N) (hNe : (Ah (gridStep N)).Nonempty) (h0 : (0, 0) ∉ Ah (gridStep N))
    (hstep_bd : ∀ p ∈ Ah (gridStep N), gridStep N * ‖natVec2 p‖ ≤ η)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDdpSchemeSolution Ah f N u) :
    ∀ y ∈ grid01 N, 0 ≤ u y ∧
      u y ≤ (M_f ^ 2 / (2 * ε)) * y 0 + (ε / 2) * y 1 + M_f * η ∧
      u y ≤ (ε / 2) * y 0 + (M_f ^ 2 / (2 * ε)) * y 1 + M_f * η := by
  rw [isDdpSchemeSolution_iff] at hu
  have hh := gridStep_pos hN
  have hK : 0 ≤ M_f ^ 2 / (2 * ε) := by positivity
  have hind : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∀ p : ℕ × ℕ, M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        a * (p.1 : ℝ) + b * (p.2 : ℝ)) →
      ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
        let y := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        0 ≤ u y ∧ u y ≤ a * y 0 + b * y 1 + M_f * η := by
    intro a b ha hb hamgm s
    induction s with
    | zero =>
        intro i j _ _ hij
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        have hu0 : u (vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N)) = 0 :=
          hu.1 _ (Or.inl (by simp))
        dsimp only; rw [hu0]
        exact ⟨le_rfl, by simp [mul_nonneg hM_f hη]⟩
    | succ s ih =>
        intro i j hi hj hij
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_g : x ∈ grid01 N := mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
        have hx_box := mem_box01_iff.mp (grid01_subset_box01 N hx_g)
        rcases hx_u with hbd_x | hint_x
        · have hu0 : u x = 0 :=
            hu.1 x ((mem_inflowBoundary_iff.mp (mem_gridBoundary_iff.mp hbd_x).2).2.imp
              le_of_eq le_of_eq)
          dsimp only; rw [hu0]
          exact ⟨le_rfl, by nlinarith [hx_box.1.1, hx_box.2.1, mul_nonneg hM_f hη]⟩
        · dsimp only; rw [hu.2 x hint_x, ddpSchemeRhs_def]
          have hfx := hf x hint_x
          obtain ⟨p₀, hp₀⟩ := hNe
          have hp₀_0 : p₀ ≠ (0, 0) := fun heq ↦ h0 (heq ▸ hp₀)
          have hp₀_nn : 0 ≤ u (x - gridStep N • natVec2 p₀) := by
            rcases ddp_step_coord_cases hN hi hj hp₀_0 with hbd_y | ⟨i', j', hi', hj', hlt, hy_eq⟩
            · rw [hu.1 _ hbd_y]
            · rw [hy_eq]; exact (ih i' j' hi' hj' (by omega)).1
          have h0_le : 0 ≤ u (x - gridStep N • natVec2 p₀) +
              gridStep N * f x * Real.sqrt (natVec2 p₀ 0 * natVec2 p₀ 1) :=
            add_nonneg hp₀_nn
              (mul_nonneg (mul_nonneg hh.le hfx.1) (Real.sqrt_nonneg _))
          refine ⟨h0_le.trans (le_csSup (ddpSchemeRhs_bddAbove Ah f N x u)
            ⟨p₀, hp₀, rfl⟩), csSup_le ⟨_, ⟨p₀, hp₀, rfl⟩⟩ ?_⟩
          rintro _ ⟨p, hp, rfl⟩
          dsimp only
          have hp_0 : p ≠ (0, 0) := fun heq ↦ h0 (heq ▸ hp)
          have hfx_term : gridStep N * f x * Real.sqrt (natVec2 p 0 * natVec2 p 1) ≤
              gridStep N * M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) := by
            rw [natVec2_zero_apply, natVec2_one_apply]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfx.2 hh.le) (Real.sqrt_nonneg _)
          have hsqrt_le_η : gridStep N * M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) ≤ M_f * η := by
            have hsn : Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) ≤ ‖natVec2 p‖ := by
              have h := sqrt_mul_le_norm_fin2 (natVec2 p)
              rwa [natVec2_zero_apply, natVec2_one_apply] at h
            have h1 := mul_le_mul_of_nonneg_left hsn (mul_nonneg hh.le hM_f)
            have h2 := mul_le_mul_of_nonneg_left (hstep_bd p hp) hM_f
            linarith
          rcases ddp_step_coord_cases hN hi hj hp_0 with hbd_y | ⟨i', j', hi', hj', hlt, hy_eq⟩
          · rw [hu.1 _ hbd_y, zero_add]
            exact (hfx_term.trans hsqrt_le_η).trans (by nlinarith [hx_box.1.1, hx_box.2.1])
          · rw [hy_eq]
            have hih := (ih i' j' hi' hj' (by omega)).2
            have hy_sum : a * vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N) 0 +
                b * vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N) 1 =
                a * x 0 + b * x 1 -
                  gridStep N * (a * (p.1 : ℝ) + b * (p.2 : ℝ)) := by
              have h0_eq : (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) 0 =
                  x 0 - gridStep N * (p.1 : ℝ) := by
                have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hy_eq
                simpa [x, natVec2_zero_apply] using this.symm
              have h1_eq : (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) 1 =
                  x 1 - gridStep N * (p.2 : ℝ) := by
                have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hy_eq
                simpa [x, natVec2_one_apply] using this.symm
              rw [h0_eq, h1_eq]; ring
            have ham := mul_le_mul_of_nonneg_left (hamgm p) hh.le
            linarith
  have h_amgm₁ : ∀ p : ℕ × ℕ, M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) ≤
      (M_f ^ 2 / (2 * ε)) * (p.1 : ℝ) + (ε / 2) * (p.2 : ℝ) := fun p ↦ by
    have hsq : 0 ≤ (M_f * Real.sqrt (p.1 : ℝ) - ε * Real.sqrt (p.2 : ℝ)) ^ 2 := sq_nonneg _
    have h1 := Real.sq_sqrt (Nat.cast_nonneg p.1)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg p.2)
    have hprod : Real.sqrt (p.1 : ℝ) * Real.sqrt (p.2 : ℝ) = Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) :=
      (Real.sqrt_mul (Nat.cast_nonneg p.1) (p.2 : ℝ)).symm
    have hexp : 2 * ε * (M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) ≤
        M_f ^ 2 * (p.1 : ℝ) + ε ^ 2 * (p.2 : ℝ) := by
      have hh0 : (M_f * Real.sqrt (p.1 : ℝ) - ε * Real.sqrt (p.2 : ℝ)) ^ 2 =
          M_f ^ 2 * (Real.sqrt (p.1 : ℝ)) ^ 2 + ε ^ 2 * (Real.sqrt (p.2 : ℝ)) ^ 2 -
            2 * ε * (M_f * (Real.sqrt (p.1 : ℝ) * Real.sqrt (p.2 : ℝ))) := by ring
      rw [h1, h2, hprod] at hh0
      linarith
    have hdiv := div_le_div_of_nonneg_right hexp (by positivity : 0 ≤ 2 * ε)
    have hl : 2 * ε * (M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) / (2 * ε) =
        M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) := by field_simp [hε.ne']
    have hr : (M_f ^ 2 * (p.1 : ℝ) + ε ^ 2 * (p.2 : ℝ)) / (2 * ε) =
        (M_f ^ 2 / (2 * ε)) * (p.1 : ℝ) + (ε / 2) * (p.2 : ℝ) := by field_simp [hε.ne']
    rwa [hl, hr] at hdiv
  have h_amgm₂ : ∀ p : ℕ × ℕ, M_f * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) ≤
      (ε / 2) * (p.1 : ℝ) + (M_f ^ 2 / (2 * ε)) * (p.2 : ℝ) := fun p ↦ by
    have h := h_amgm₁ (p.2, p.1)
    dsimp only at h
    rw [mul_comm (p.2 : ℝ) (p.1 : ℝ)] at h
    linarith
  intro y hy
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i, j, hi, hj, rfl⟩
  have r1 :=
    hind (M_f ^ 2 / (2 * ε)) (ε / 2) hK (by positivity) h_amgm₁ (2 * N) i j hi hj (by omega)
  have r2 :=
    hind (ε / 2) (M_f ^ 2 / (2 * ε)) (by positivity) hK h_amgm₂ (2 * N) i j hi hj (by omega)
  exact ⟨r1.1, r1.2, r2.2⟩

/-- Sharp stability repair for `(DDP)`: if $h \lVert\alpha\rVert \le \eta$ on $A_h$, then every
solution satisfies $0 \le u_h(x) \le M_f ((x_1 + x_2) / 2 + \eta) \le M_f (1 + \eta)$ on
$[0, 1]_{1/N}^2$. -/
theorem ddpScheme_le_sharp_bound {Ah : ℝ → Finset (ℕ × ℕ)}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f η : ℝ} (hM_f : 0 ≤ M_f) (hη : 0 ≤ η)
    {N : ℕ} (hf : ∀ x ∈ gridInterior N, 0 ≤ f x ∧ f x ≤ M_f)
    (hN : 1 ≤ N) (hNe : (Ah (gridStep N)).Nonempty) (h0 : (0, 0) ∉ Ah (gridStep N))
    (hstep_bd : ∀ p ∈ Ah (gridStep N), gridStep N * ‖natVec2 p‖ ≤ η)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDdpSchemeSolution Ah f N u) :
    ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ M_f * ((y 0 + y 1) / 2 + η) ∧ u y ≤ M_f * (1 + η) := by
  intro y hy
  have hy_box := mem_box01_iff.mp (grid01_subset_box01 N hy)
  have hsum_le : (y 0 + y 1) / 2 ≤ 1 := by linarith [hy_box.1.2, hy_box.2.2]
  by_cases hM0 : M_f = 0
  · subst hM0
    have hb := ddpScheme_le_amgm_barrier le_rfl hη zero_lt_one hf hN hNe h0 hstep_bd hu y hy
    have hl : u y ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hδ1 := (ddpScheme_le_amgm_barrier le_rfl hη (by positivity : 0 < 2 * δ) hf hN hNe h0
        hstep_bd hu y hy).2.1
      have hmul : 2 * δ / 2 * y 1 ≤ δ := by
        simpa [div_self (by norm_num : (2 : ℝ) ≠ 0)] using
          mul_le_of_le_one_right hδ.le hy_box.2.2
      have hz1 : ((0 : ℝ) ^ 2 / (2 * (2 * δ))) * y 0 = 0 := by ring
      have hz2 : (0 : ℝ) * η = 0 := by ring
      linarith
    exact ⟨hb.1, by simpa using hl, by simpa using hl⟩
  · have hM_pos : 0 < M_f := lt_of_le_of_ne hM_f (Ne.symm hM0)
    have hb := ddpScheme_le_amgm_barrier hM_f hη hM_pos hf hN hNe h0 hstep_bd hu y hy
    have hcoeff : M_f ^ 2 / (2 * M_f) = M_f / 2 := by field_simp [hM_pos.ne']
    have hu_le : u y ≤ M_f * ((y 0 + y 1) / 2 + η) := by
      have h1 := hb.2.1
      rw [hcoeff] at h1
      linarith
    exact ⟨hb.1, hu_le, hu_le.trans (mul_le_mul_of_nonneg_left (by linarith) hM_f)⟩

/-- Canonical discrete cone-ball family
$A_h = \{\alpha \in \mathbb{N}_0^2 \setminus \{0\} : \lVert\alpha\rVert \le k h^{-r}\}$. -/
def discreteConeBall (k r h : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.floor (k * h ^ (-r)) + 1) ×ˢ
    Finset.range (Nat.floor (k * h ^ (-r)) + 1)).filter
      fun p ↦ p ≠ (0, 0) ∧ ‖natVec2 p‖ ≤ k * h ^ (-r))

/-- Unpunctured discrete cone-ball expression literally printed in `chapters/dphjb.tex:526`. -/
def discreteConeBallPaper (k r h : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.floor (k * h ^ (-r)) + 1) ×ˢ
    Finset.range (Nat.floor (k * h ^ (-r)) + 1)).filter
      fun p ↦ ‖natVec2 p‖ ≤ k * h ^ (-r))

theorem mem_discreteConeBall_iff {k r h : ℝ} {p : ℕ × ℕ} :
    p ∈ discreteConeBall k r h ↔ p ≠ (0, 0) ∧ ‖natVec2 p‖ ≤ k * h ^ (-r) := by
  simp only [discreteConeBall, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hp0, hnorm⟩ ↦ ⟨⟨?_, ?_⟩, hp0, hnorm⟩⟩
  · have h0 : (p.1 : ℝ) ≤ ‖natVec2 p‖ := by
      simpa using (abs_apply_le_norm_fin2 (natVec2 p) 0)
    exact Nat.le_floor (h0.trans hnorm)
  · have h1 : (p.2 : ℝ) ≤ ‖natVec2 p‖ := by
      simpa using (abs_apply_le_norm_fin2 (natVec2 p) 1)
    exact Nat.le_floor (h1.trans hnorm)

/-- Erratum refuting `chapters/dphjb.tex:526`: the literal unpunctured set
`discreteConeBallPaper k r h` always contains $(0, 0)$ for $k, h > 0$, violating
`IsDiscreteDirectionFamily`. -/
theorem zero_mem_discreteConeBallPaper {k r h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    (0, 0) ∈ discreteConeBallPaper k r h ∧
      ¬ IsDiscreteDirectionFamily (discreteConeBallPaper k r) := by
  have hmem : (0, 0) ∈ discreteConeBallPaper k r h := by
    simp only [discreteConeBallPaper, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Nat.lt_succ_iff, Nat.zero_le, true_and]
    rw [(natVec2_eq_zero_iff (0, 0)).mpr rfl, norm_zero]
    exact mul_nonneg hk.le (Real.rpow_nonneg hh.le _)
  exact ⟨hmem, fun hadm ↦ (isDiscreteDirectionFamily_iff.mp hadm).1 h hh hmem⟩

/-- Admissibility of `discreteConeBall k r` for every $k > 0$ and $0 < r < 1$. -/
theorem isDiscreteDirectionFamily_discreteConeBall {k r : ℝ} (hk : 0 < k) (hr0 : 0 < r)
    (hr1 : r < 1) :
    IsDiscreteDirectionFamily (discreteConeBall k r) := by
  rw [isDiscreteDirectionFamily_iff]
  refine ⟨fun h _ hp ↦ (mem_discreteConeBall_iff.mp hp).1 rfl, fun ε hε ↦ ?_,
    fun β hβ ε hε ↦ ?_⟩
  · have hcont : Continuous (fun h : ℝ ↦ k * h ^ (1 - r)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
    have htend : Tendsto (fun h : ℝ ↦ k * h ^ (1 - r)) (𝓝 0) (𝓝 0) := by
      have h0 := hcont.tendsto 0
      rwa [Real.zero_rpow (by linarith), mul_zero] at h0
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    refine ⟨δ₀ / 2, half_pos hδ₀, fun h hh hh0 p hp ↦ ?_⟩
    have hnorm := (mem_discreteConeBall_iff.mp hp).2
    have hpow : h * (k * h ^ (-r)) = k * h ^ (1 - r) := by
      have h1 : h ^ (1 : ℝ) * h ^ (-r) = h ^ (1 - r) := by
        rw [← Real.rpow_add hh, sub_eq_add_neg]
      rw [Real.rpow_one] at h1
      calc h * (k * h ^ (-r)) = k * (h * h ^ (-r)) := by ring
        _ = k * h ^ (1 - r) := by rw [h1]
    have hdist : dist h 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh]; linarith
    have hb := hball hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hk.le (Real.rpow_nonneg hh.le _))] at hb
    exact (mul_le_mul_of_nonneg_left hnorm hh.le).trans_lt (hpow ▸ hb)
  · set M : ℝ := max 4 (Real.sqrt 2 + (2 * Real.sqrt 2) / ε + 1)
    have hM4 : 4 ≤ M := le_max_left _ _
    have hM_eps : Real.sqrt 2 + (2 * Real.sqrt 2) / ε + 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM4
    have hcont : Continuous (fun h : ℝ ↦ h ^ r) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hr0.le
    have htend : Tendsto (fun h : ℝ ↦ h ^ r) (𝓝 0) (𝓝 0) := by
      have h0 := hcont.tendsto 0
      rwa [Real.zero_rpow hr0.ne'] at h0
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhds_nhds.mp htend (k / (2 * M)) (by positivity)
    refine ⟨δ₁ / 2, half_pos hδ₁, fun h hh hh0 ↦ ?_⟩
    have hdist : dist h 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh]; linarith
    have hhr_pos : 0 < h ^ r := Real.rpow_pos_of_pos hh r
    have hhr_lt : h ^ r < k / (2 * M) := by
      have hb := hball hdist
      rwa [Real.dist_eq, sub_zero, abs_of_pos hhr_pos] at hb
    set R : ℝ := (1 / 2) * k * h ^ (-r)
    have hR_eq : R = k / (2 * h ^ r) := by
      dsimp only [R]; rw [Real.rpow_neg hh.le]; ring
    have hM_lt_R : M < R := by
      rw [hR_eq, lt_div_iff₀ (by positivity)]
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hhr_lt
      linarith
    have hR_pos : 0 < R := hM_pos.trans hM_lt_R
    rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff] at hβ
    have hβ_norm : ‖β‖ = 1 := by simpa using hβ.2
    let p : ℕ × ℕ := (Nat.floor (R * β 0), Nat.floor (R * β 1))
    have hp0_le : (p.1 : ℝ) ≤ R * β 0 := Nat.floor_le (mul_nonneg hR_pos.le hβ.1.1)
    have hp1_le : (p.2 : ℝ) ≤ R * β 1 := Nat.floor_le (mul_nonneg hR_pos.le hβ.1.2)
    have hlt_p0 : R * β 0 < (p.1 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt_p1 : R * β 1 < (p.2 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnorm_p_le : ‖natVec2 p‖ ≤ R := by
      have hsq : ‖natVec2 p‖ ^ 2 ≤ R ^ 2 := by
        rw [norm_sq_eq_fin2, natVec2_zero_apply, natVec2_one_apply]
        have hβsq : β 0 ^ 2 + β 1 ^ 2 = 1 := by rw [← norm_sq_eq_fin2, hβ_norm, one_pow]
        have h0s : (p.1 : ℝ) ^ 2 ≤ (R * β 0) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hp0_le 2
        have h1s : (p.2 : ℝ) ^ 2 ≤ (R * β 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hp1_le 2
        calc (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2
            ≤ (R * β 0) ^ 2 + (R * β 1) ^ 2 := add_le_add h0s h1s
          _ = R ^ 2 * (β 0 ^ 2 + β 1 ^ 2) := by ring
          _ = R ^ 2 := by rw [hβsq, mul_one]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hR_pos.le) |>.trans_eq'
        (Real.sqrt_sq (norm_nonneg _))
    have hdiff_le : ‖natVec2 p - R • β‖ ≤ Real.sqrt 2 := by
      have hsq : ‖natVec2 p - R • β‖ ^ 2 ≤ 2 := by
        rw [norm_sq_eq_fin2]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, natVec2_zero_apply,
          natVec2_one_apply]
        have h0 : ((p.1 : ℝ) - R * β 0) ^ 2 ≤ 1 := by nlinarith
        have h1 : ((p.2 : ℝ) - R * β 1) ^ 2 ≤ 1 := by nlinarith
        linarith
      exact ((Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (norm_nonneg _)))
    have hR_norm : ‖R • β‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hβ_norm, mul_one]
    have hrev_tri : R - Real.sqrt 2 ≤ ‖natVec2 p‖ := by
      have h1 : ‖R • β‖ - ‖natVec2 p‖ ≤ ‖R • β - natVec2 p‖ := norm_sub_norm_le _ _
      rw [hR_norm, norm_sub_rev] at h1
      linarith
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hnorm_p_pos : 0 < ‖natVec2 p‖ := by linarith
    have hp_ne : p ≠ (0, 0) := fun heq ↦ by
      rw [heq, (natVec2_eq_zero_iff (0, 0)).mpr rfl, norm_zero] at hnorm_p_pos
      linarith
    refine ⟨p, mem_discreteConeBall_iff.mpr ⟨hp_ne, hnorm_p_le.trans (by
      dsimp [R]; linarith [mul_nonneg hk.le (Real.rpow_nonneg hh.le (-r))])⟩, ?_⟩
    have heq_sub : (‖natVec2 p‖)⁻¹ • natVec2 p - β =
        (‖natVec2 p‖)⁻¹ • (natVec2 p - ‖natVec2 p‖ • β) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hnorm_p_pos.ne', one_smul]
    rw [heq_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_p_pos.le)]
    have htri : ‖natVec2 p - ‖natVec2 p‖ • β‖ ≤ 2 * Real.sqrt 2 := by
      calc ‖natVec2 p - ‖natVec2 p‖ • β‖
          = ‖(natVec2 p - R • β) + (R - ‖natVec2 p‖) • β‖ := by
            congr 1; rw [sub_smul]; abel
        _ ≤ ‖natVec2 p - R • β‖ + ‖(R - ‖natVec2 p‖) • β‖ := norm_add_le _ _
        _ = ‖natVec2 p - R • β‖ + |R - ‖natVec2 p‖| := by
            rw [norm_smul, Real.norm_eq_abs, hβ_norm, mul_one]
        _ ≤ Real.sqrt 2 + Real.sqrt 2 := by
            rw [abs_of_nonneg (by linarith)]; exact add_le_add hdiff_le (by linarith)
        _ = 2 * Real.sqrt 2 := by ring
    have hdiv_lt : (‖natVec2 p‖)⁻¹ * (2 * Real.sqrt 2) < ε := by
      rw [← div_eq_inv_mul, div_lt_iff₀ hnorm_p_pos]
      have hgt : (2 * Real.sqrt 2) / ε < ‖natVec2 p‖ := by linarith
      calc 2 * Real.sqrt 2 = ε * ((2 * Real.sqrt 2) / ε) := by field_simp [hε.ne']
        _ < ε * ‖natVec2 p‖ := mul_lt_mul_of_pos_left hgt hε
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hnorm_p_pos.le)).trans_lt hdiv_lt

/-- Erratum witness refuting `0 ≤ u(x) ≤ ‖f‖_∞` (`chapters/appendix.tex:85`): on
`Ah := discreteConeBall 2 (1 / 2)` (which satisfies `IsDiscreteDirectionFamily`) with $f \equiv 1$
and $N = 3$, the unique `(DDP)` solution satisfies $u(1, 1) \ge 4 / 3 > 1 = \lVert f \rVert_\infty$
because backward steps $(2, 2)$ overshoot into the negative zero-clamped region. -/
theorem ddpScheme_exceeds_sup_norm :
    let Ah := discreteConeBall 2 (1 / 2)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    IsDiscreteDirectionFamily Ah ∧
      (∀ x ∈ box01, |f x| ≤ 1) ∧
      ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsDdpSchemeSolution Ah f 3 u ∧ 4 / 3 ≤ u (vec2 1 1) := by
  intro Ah f
  have hAh := isDiscreteDirectionFamily_discreteConeBall (k := 2) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h0 : (0, 0) ∉ Ah (gridStep 3) := (isDiscreteDirectionFamily_iff.mp hAh).1 _ (gridStep_pos
    (by omega))
  obtain ⟨⟨u, hu⟩, _⟩ := exists_unique_ddpSchemeSolution (Ah := Ah) f (N := 3) (by omega) h0
  have hp22 : (2, 2) ∈ Ah (gridStep 3) := by
    rw [mem_discreteConeBall_iff]
    refine ⟨by simp, ?_⟩
    have hh : gridStep 3 = 1 / 3 := by rw [gridStep_def]; norm_num
    have hrad : (2 * (1 / 3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 12 := by
      have heq : (1 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 := by
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
          Real.sqrt_eq_rpow]
      rw [heq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq : ‖natVec2 (2, 2)‖ ^ 2 ≤ (2 * (gridStep 3) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [hh, hrad, norm_sq_eq_fin2]; norm_num
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)) |>.trans_eq'
      (Real.sqrt_sq (norm_nonneg _))
  have hx1_int : vec2 ((1 : ℕ) * gridStep 3) ((1 : ℕ) * gridStep 3) ∈ gridInterior 3 :=
    mem_gridInterior_iff.mpr ⟨1, 1, by omega, by omega, by omega, by omega, rfl⟩
  have hx3_int : vec2 ((3 : ℕ) * gridStep 3) ((3 : ℕ) * gridStep 3) ∈ gridInterior 3 :=
    mem_gridInterior_iff.mpr ⟨3, 3, by omega, by omega, by omega, by omega, rfl⟩
  have hx3_eq : vec2 ((3 : ℕ) * gridStep 3) ((3 : ℕ) * gridStep 3) = vec2 1 1 := by
    rw [gridStep_def]; norm_num
  have h1_ge : (2 / 3 : ℝ) ≤ u (vec2 ((1 : ℕ) * gridStep 3) ((1 : ℕ) * gridStep 3)) := by
    have hsol1 := (isDdpSchemeSolution_iff.mp hu).2 _ hx1_int
    have hle := le_csSup
      (ddpSchemeRhs_bddAbove Ah f 3 (vec2 ((1 : ℕ) * gridStep 3) ((1 : ℕ) * gridStep 3)) u)
      ⟨(2, 2), hp22, rfl⟩
    rw [← ddpSchemeRhs_def, ← hsol1] at hle
    dsimp only at hle
    have hneg0 : (vec2 ((1 : ℕ) * gridStep 3) ((1 : ℕ) * gridStep 3) -
        gridStep 3 • natVec2 (2, 2)) 0 ≤ 0 := by
      simp [gridStep_def, natVec2_zero_apply]
    rw [(isDdpSchemeSolution_iff.mp hu).1 _ (Or.inl hneg0)] at hle
    have hval : (0 : ℝ) + gridStep 3 * f (vec2 ((1 : ℕ) * gridStep 3) ((1 : ℕ) * gridStep 3)) *
        Real.sqrt (natVec2 (2, 2) 0 * natVec2 (2, 2) 1) = 2 / 3 := by
      rw [gridStep_def, natVec2_zero_apply, natVec2_one_apply]
      dsimp only [f]
      rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hval] at hle
    exact hle
  have h3_ge : (4 / 3 : ℝ) ≤ u (vec2 1 1) := by
    have hsol3 := (isDdpSchemeSolution_iff.mp hu).2 _ hx3_int
    rw [hx3_eq] at hsol3
    have hle := le_csSup (ddpSchemeRhs_bddAbove Ah f 3 (vec2 1 1) u) ⟨(2, 2), hp22, rfl⟩
    rw [← ddpSchemeRhs_def, ← hsol3] at hle
    dsimp only at hle
    have hsub : vec2 1 1 - gridStep 3 • natVec2 (2, 2) =
        vec2 ((1 : ℕ) * gridStep 3) ((1 : ℕ) * gridStep 3) := by
      ext i; fin_cases i <;>
        simp [gridStep_def, natVec2_zero_apply, natVec2_one_apply] <;> norm_num
    rw [hsub] at hle
    have hval : gridStep 3 * f (vec2 1 1) *
        Real.sqrt (natVec2 (2, 2) 0 * natVec2 (2, 2) 1) = 2 / 3 := by
      rw [gridStep_def, natVec2_zero_apply, natVec2_one_apply]
      dsimp only [f]
      rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hval] at hle
    linarith
  exact ⟨hAh, fun _ _ ↦ by simp [f], u, hu, h3_ge⟩

/-! ### Section 3: Barles–Souganidis Convergence of `(DDP)` (Theorem 5) -/

private lemma ddp_step_mem_grid01_ball {N : ℕ} (hN : 1 ≤ N) {x x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx_int : x ∈ gridInterior N) {r ρ : ℝ}
    (hρ_r : ρ ≤ r / 2) (hρ_x₀ : ρ ≤ min (x₀ 0) (x₀ 1) / 2)
    (hdx : dist x x₀ < ρ) {p : ℕ × ℕ} (hp_norm : gridStep N * ‖natVec2 p‖ < ρ) :
    x - gridStep N • natVec2 p ∈ grid01 N ∧ dist (x - gridStep N • natVec2 p) x₀ ≤ r := by
  have hh := gridStep_pos hN
  have hdz_lt : dist (x - gridStep N • natVec2 p) x₀ < r := by
    calc dist (x - gridStep N • natVec2 p) x₀
        ≤ dist (x - gridStep N • natVec2 p) x + dist x x₀ := dist_triangle _ x x₀
      _ = gridStep N * ‖natVec2 p‖ + dist x x₀ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.le]
      _ < ρ + ρ := add_lt_add hp_norm hdx
      _ ≤ r / 2 + r / 2 := add_le_add hρ_r hρ_r
      _ = r := add_halves r
  have hdz : dist (x - gridStep N • natVec2 p) x₀ ≤ r := hdz_lt.le
  rcases mem_gridInterior_iff.mp hx_int with ⟨i, j, hi1, hiN, hj1, hjN, hx_eq⟩
  have hx0_lo : ρ < x 0 := by
    have h0 := (abs_apply_le_norm_fin2 (x - x₀) 0).trans_lt (by simpa [dist_eq_norm] using hdx)
    have h1 := (abs_lt.mp h0).1
    have h2 : x₀ 0 ≥ 2 * ρ := by linarith [min_le_left (x₀ 0) (x₀ 1)]
    have hsub0 : (x - x₀) 0 = x 0 - x₀ 0 := rfl
    linarith
  have hx1_lo : ρ < x 1 := by
    have h0 := (abs_apply_le_norm_fin2 (x - x₀) 1).trans_lt (by simpa [dist_eq_norm] using hdx)
    have h1 := (abs_lt.mp h0).1
    have h2 : x₀ 1 ≥ 2 * ρ := by linarith [min_le_right (x₀ 0) (x₀ 1)]
    have hsub1 : (x - x₀) 1 = x 1 - x₀ 1 := rfl
    linarith
  have hp0_lt : gridStep N * (p.1 : ℝ) < ρ := by
    have h0 : (p.1 : ℝ) ≤ ‖natVec2 p‖ := by simpa using abs_apply_le_norm_fin2 (natVec2 p) 0
    exact (mul_le_mul_of_nonneg_left h0 hh.le).trans_lt hp_norm
  have hp1_lt : gridStep N * (p.2 : ℝ) < ρ := by
    have h1 : (p.2 : ℝ) ≤ ‖natVec2 p‖ := by simpa using abs_apply_le_norm_fin2 (natVec2 p) 1
    exact (mul_le_mul_of_nonneg_left h1 hh.le).trans_lt hp_norm
  have hpi : p.1 < i := by
    have hlt : (p.1 : ℝ) * gridStep N < (i : ℝ) * gridStep N := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hx_eq
      simp only [vec2_zero_apply] at this
      linarith
    exact_mod_cast lt_of_mul_lt_mul_right hlt hh.le
  have hpj : p.2 < j := by
    have hlt : (p.2 : ℝ) * gridStep N < (j : ℝ) * gridStep N := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx_eq
      simp only [vec2_one_apply] at this
      linarith
    exact_mod_cast lt_of_mul_lt_mul_right hlt hh.le
  have hmem : x - gridStep N • natVec2 p ∈ grid01 N := by
    refine mem_grid01_iff.mpr ⟨i - p.1, j - p.2, by omega, by omega, ?_⟩
    rw [hx_eq]
    ext k; fin_cases k <;>
      simp [Nat.cast_sub hpi.le, Nat.cast_sub hpj.le,
        natVec2_zero_apply, natVec2_one_apply] <;> ring
  exact ⟨hmem, hdz⟩

private lemma ddp_smul_and_sqrt_unit {h : ℝ} (hh : 0 < h) {p : ℕ × ℕ} (hp : p ≠ (0, 0)) :
    let s := h * ‖natVec2 p‖
    let β := (‖natVec2 p‖)⁻¹ • natVec2 p
    0 < s ∧ h • natVec2 p = s • β ∧
      h * Real.sqrt (natVec2 p 0 * natVec2 p 1) = s * Real.sqrt (β 0 * β 1) := by
  intro s β
  have hnp : 0 < ‖natVec2 p‖ := norm_natVec2_pos hp
  have hs : 0 < s := mul_pos hh hnp
  have hsmul : h • natVec2 p = s • β := by
    dsimp only [s, β]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnp.ne', mul_one]
  have hsqrt : h * Real.sqrt (natVec2 p 0 * natVec2 p 1) = s * Real.sqrt (β 0 * β 1) := by
    have hb : β 0 * β 1 = ((‖natVec2 p‖)⁻¹) ^ 2 * (natVec2 p 0 * natVec2 p 1) := by
      simp only [β, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hb, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hnp.le)]
    dsimp only [s]
    calc h * Real.sqrt (natVec2 p 0 * natVec2 p 1)
        = h * (‖natVec2 p‖ * (‖natVec2 p‖)⁻¹) * Real.sqrt (natVec2 p 0 * natVec2 p 1) := by
          rw [mul_inv_cancel₀ hnp.ne', mul_one]
      _ = (h * ‖natVec2 p‖) * ((‖natVec2 p‖)⁻¹ * Real.sqrt (natVec2 p 0 * natVec2 p 1)) := by ring
  exact ⟨hs, hsmul, hsqrt⟩

private lemma tendsto_perturbedForcing_subseq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ hjbDomain)
    (hfSeq_loc : ∀ x ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x < δ → |fSeq N y - f y| < ε)
    {NSeq : ℕ → ℕ} {ySeq : ℕ → EuclideanSpace ℝ (Fin 2)} {idx : ℕ → ℕ}
    (hidx_tend : Tendsto (NSeq ∘ idx) atTop atTop)
    (hy_int : ∀ j, ySeq (idx j) ∈ gridInterior (NSeq (idx j)))
    (hy_tend : Tendsto (fun j ↦ ySeq (idx j)) atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ fSeq (NSeq (idx j)) (ySeq (idx j))) atTop (𝓝 (f x₀)) := by
  obtain ⟨δ, hδ, hloc⟩ := hfSeq_loc x₀ hx₀
  have hf_tend : Tendsto (fun j ↦ f (ySeq (idx j))) atTop (𝓝 (f x₀)) :=
    (hf x₀ (hjbDomain_subset_box01 hx₀)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
        (Filter.Eventually.of_forall fun j ↦
          grid01_subset_box01 _ (gridInterior_subset_grid01 _ (hy_int j))))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := ((hf_tend.eventually (Metric.ball_mem_nhds (f x₀) (half_pos hε))).and
    ((hy_tend.eventually (Metric.ball_mem_nhds x₀ hδ)).and
      (hidx_tend.eventually (hloc (ε / 2) (half_pos hε)))))
  refine eventually_atTop.mp (hev.mono fun j ⟨hfj, hdyj, hlocj⟩ ↦ ?_)
  have h2 := hlocj (ySeq (idx j)) (hy_int j) hdyj
  rw [Real.dist_eq] at hfj ⊢
  calc |fSeq (NSeq (idx j)) (ySeq (idx j)) - f x₀|
      ≤ |fSeq (NSeq (idx j)) (ySeq (idx j)) - f (ySeq (idx j))| +
          |f (ySeq (idx j)) - f x₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 hfj
    _ = ε := add_halves ε

private lemma ddp_step_tendsto_zero {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {hSeq : ℕ → ℝ} (hh_pos : ∀ k, 0 < hSeq k) (hh_tend : Tendsto hSeq atTop (𝓝 0))
    {pSeq : ℕ → ℕ × ℕ} (hp_mem : ∀ k, pSeq k ∈ Ah (hSeq k)) :
    Tendsto (fun k ↦ hSeq k * ‖natVec2 (pSeq k)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨h₀, hh₀, hbd⟩ := (isDiscreteDirectionFamily_iff.mp hAh).2.1 ε hε
  refine eventually_atTop.mp ((hh_tend.eventually (Iio_mem_nhds hh₀)).mono fun k hk ↦ ?_)
  have hn := hbd (hSeq k) (hh_pos k) hk.le (pSeq k) (hp_mem k)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hh_pos k).le (norm_nonneg _))]

private lemma ddpScheme_bound_eventually {Ah : ℝ → Finset (ℕ × ℕ)}
    (hAh : IsDiscreteDirectionFamily Ah)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (fSeq N) N (uSeq N)) :
    ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ 2 * M_f := by
  obtain ⟨h₀₁, hh₀₁, hbd₁⟩ := (isDiscreteDirectionFamily_iff.mp hAh).2.1 1 zero_lt_one
  obtain ⟨h₀₂, hh₀₂, hne₂⟩ := hAh.nonempty_eventually
  filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol,
    tendsto_gridStep_atTop.eventually (Iio_mem_nhds (lt_min hh₀₁ hh₀₂))]
    with N hN hfN hsolN hhN y hy
  have hh := gridStep_pos hN
  have hle1 : gridStep N ≤ h₀₁ := (hhN.trans_le (min_le_left _ _)).le
  have hle2 : gridStep N ≤ h₀₂ := (hhN.trans_le (min_le_right _ _)).le
  have hs := ddpScheme_le_sharp_bound hM_f zero_le_one hfN hN (hne₂ _ hh hle2)
    ((isDiscreteDirectionFamily_iff.mp hAh).1 _ hh)
    (fun p hp ↦ (hbd₁ _ hh hle1 p hp).le) hsolN y hy
  exact ⟨hs.1, hs.2.2.trans_eq (by ring)⟩

/-- Inflow boundary attainment for `(DDP)` schemes with locally uniformly bounded perturbed forcing.
-/
theorem ddpScheme_inflowBoundary_zero_of_perturbedForcing
    {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (fSeq N) N (uSeq N))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ inflowBoundary) :
    upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 := by
  have hbd0 := ddpScheme_bound_eventually hAh hM_f hfSeq_bd hsol
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ 2 * M_f :=
    hbd0.mono fun N hN y hy ↦ by
      rw [abs_of_nonneg (hN y hy).1]; exact (hN y hy).2
  rw [mem_inflowBoundary_iff] at hz
  have hlo_ge : 0 ≤ lowerHalfRelaxed uSeq z := by
    rw [lowerHalfRelaxed_apply, Left.nonneg_neg_iff]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd0
    have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ 2 * M_f :=
      hbd_abs.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
    exact upperHalfRelaxed_le_of_eventually_le hz.1 hbd_neg
      ⟨1, zero_lt_one, N₀, fun N hN y hy _ ↦ by linarith [(hN₀ N hN y hy).1]⟩
  have hup_le : upperHalfRelaxed uSeq z ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := δ / 2
    have hε : 0 < ε := half_pos hδ
    set K := M_f ^ 2 / (2 * ε)
    have hK : 0 ≤ K := by positivity
    set η := min (δ / (4 * (M_f + 1))) 1
    have hη : 0 < η := lt_min (by positivity) zero_lt_one
    obtain ⟨h₀₁, hh₀₁, hbd₁⟩ := (isDiscreteDirectionFamily_iff.mp hAh).2.1 η hη
    obtain ⟨h₀₂, hh₀₂, hne₂⟩ := hAh.nonempty_eventually
    have hev : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
        uSeq N y ≤ K * y 0 + (ε / 2) * y 1 + M_f * η ∧
        uSeq N y ≤ (ε / 2) * y 0 + K * y 1 + M_f * η := by
      filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol,
        tendsto_gridStep_atTop.eventually (Iio_mem_nhds (lt_min hh₀₁ hh₀₂))]
        with N hN hfN hsolN hhN y hy
      have hh := gridStep_pos hN
      have hb := ddpScheme_le_amgm_barrier hM_f hη.le hε hfN hN
        (hne₂ _ hh (hhN.trans_le (min_le_right _ _)).le)
        ((isDiscreteDirectionFamily_iff.mp hAh).1 _ hh)
        (fun p hp ↦ (hbd₁ _ hh (hhN.trans_le (min_le_left _ _)).le p hp).le) hsolN y hy
      exact hb.2
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    set r := δ / (4 * (K + 1))
    have hr : 0 < r := by positivity
    refine upperHalfRelaxed_le_of_eventually_le hz.1 hbd_abs ⟨r, hr, N₀, fun N hN y hy hdy ↦ ?_⟩
    have hy_box := mem_box01_iff.mp (grid01_subset_box01 N hy)
    have hM_eta : M_f * η ≤ δ / 4 := by
      have h1 : M_f * η ≤ M_f * (δ / (4 * (M_f + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hM_f
      have h2 : M_f / (M_f + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hm_eq : M_f * (δ / (4 * (M_f + 1))) = δ / 4 * (M_f / (M_f + 1)) := by
        field_simp [show M_f + 1 ≠ 0 by linarith]
      calc M_f * η ≤ M_f * (δ / (4 * (M_f + 1))) := h1
        _ = δ / 4 * (M_f / (M_f + 1)) := hm_eq
        _ ≤ δ / 4 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = δ / 4 := mul_one _
    rcases hz.2 with hz0 | hz1
    · have hy0 : y 0 < r := by
        have := (abs_apply_le_norm_fin2 (y - z) 0).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz0, sub_zero, abs_of_nonneg hy_box.1.1] at this; exact this
      have hKy0 : K * y 0 ≤ δ / 4 := by
        have h1 : K * y 0 ≤ K * r := mul_le_mul_of_nonneg_left hy0.le hK
        have h2 : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hk_eq : K * r = δ / 4 * (K / (K + 1)) := by
          dsimp [r]; field_simp [show K + 1 ≠ 0 by linarith]
        calc K * y 0 ≤ K * r := h1
          _ = δ / 4 * (K / (K + 1)) := hk_eq
          _ ≤ δ / 4 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = δ / 4 := mul_one _
      have hy1_le : (ε / 2) * y 1 ≤ δ / 4 := by
        have hε2 : ε / 2 = δ / 4 := by dsimp [ε]; ring
        linarith [mul_le_of_le_one_right (half_pos hε).le hy_box.2.2, hε2]
      linarith [(hN₀ N hN y hy).1]
    · have hy1 : y 1 < r := by
        have := (abs_apply_le_norm_fin2 (y - z) 1).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz1, sub_zero, abs_of_nonneg hy_box.2.1] at this; exact this
      have hKy1 : K * y 1 ≤ δ / 4 := by
        have h1 : K * y 1 ≤ K * r := mul_le_mul_of_nonneg_left hy1.le hK
        have h2 : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hk_eq : K * r = δ / 4 * (K / (K + 1)) := by
          dsimp [r]; field_simp [show K + 1 ≠ 0 by linarith]
        calc K * y 1 ≤ K * r := h1
          _ = δ / 4 * (K / (K + 1)) := hk_eq
          _ ≤ δ / 4 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = δ / 4 := mul_one _
      have hy0_le : (ε / 2) * y 0 ≤ δ / 4 := by
        have hε2 : ε / 2 = δ / 4 := by dsimp [ε]; ring
        linarith [mul_le_of_le_one_right (half_pos hε).le hy_box.1.2, hε2]
      linarith [(hN₀ N hN y hy).2]
  have hord := lowerHalfRelaxed_le_upperHalfRelaxed hz.1 hbd_abs
  exact ⟨by linarith, by linarith⟩

/-- Barles–Souganidis subsolution consistency for `(DDP)` with perturbed forcing. -/
theorem ddpScheme_upperHalfRelaxed_subsolution_of_perturbedForcing
    {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (fSeq N) N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ →
        TauCeti.PDE.TouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) φ x₀ →
          (0 : EReal) ≤ hamiltonianEReal (lpDirectionSphere 2 1) f x₀ (∇ φ x₀) := by
  intro x₀ hx₀ φ hφ htouch
  have hS2 := isCompactDirectionSet_lpDirectionSphere (r := 2) one_le_two
  obtain ⟨hψ_cd, hψ_strict, hψ_grad⟩ := strictTouchesFromAbove_add_norm_sq hφ htouch
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, _, hmax⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd hψ_cd.continuous hψ_strict
  have hx₀_dom := mem_hjbDomain_iff.mp hx₀
  set ρ := min (r / 2) (min (x₀ 0) (x₀ 1) / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos (lt_min hx₀_dom.1.1 hx₀_dom.2.1))
  obtain ⟨h₀₁, hh₀₁, hbd₁⟩ := (isDiscreteDirectionFamily_iff.mp hAh).2.1 ρ hρ
  obtain ⟨h₀₂, hh₀₂, hne₂⟩ := hAh.nonempty_eventually
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  have hh_pos : ∀ k, 0 < hSeq k := fun k ↦ gridStep_pos (hy_mem k).1
  have hh_tend : Tendsto hSeq atTop (𝓝 0) := tendsto_gridStep_atTop.comp hN_mono.tendsto_atTop
  have hev_k : ∀ᶠ k in atTop, IsDdpSchemeSolution Ah (fSeq (NSeq k)) (NSeq k) (uSeq (NSeq k)) ∧
      dist (ySeq k) x₀ < ρ ∧ hSeq k < min h₀₁ h₀₂ :=
    (hN_mono.tendsto_atTop.eventually hsol).and
      ((hy_tend.eventually (Metric.ball_mem_nhds x₀ hρ)).and
        (hh_tend.eventually (Iio_mem_nhds (lt_min hh₀₁ hh₀₂))))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
  have hex_p : ∀ m : ℕ, ∃ p ∈ Ah (hSeq (m + k₀)),
      0 ≤ (ψ (ySeq (m + k₀) - (hSeq (m + k₀) * ‖natVec2 p‖) •
            ((‖natVec2 p‖)⁻¹ • natVec2 p)) - ψ (ySeq (m + k₀))) /
            (hSeq (m + k₀) * ‖natVec2 p‖) +
          fSeq (NSeq (m + k₀)) (ySeq (m + k₀)) *
            Real.sqrt (((‖natVec2 p‖)⁻¹ • natVec2 p) 0 * ((‖natVec2 p‖)⁻¹ • natVec2 p) 1) := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hsol_k, hdy_k, hh_lt⟩
    have hh_k := hh_pos k
    have hne_k := hne₂ (hSeq k) hh_k (hh_lt.trans_le (min_le_right _ _)).le
    have h0_k : (0, 0) ∉ Ah (hSeq k) := (isDiscreteDirectionFamily_iff.mp hAh).1 _ hh_k
    obtain ⟨p, hp_mem, hp_max⟩ := (Ah (hSeq k)).exists_max_image (fun p ↦
      uSeq (NSeq k) (ySeq k - hSeq k • natVec2 p) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1)) hne_k
    have hsup_eq : ddpSchemeRhs Ah (fSeq (NSeq k)) (NSeq k) (ySeq k) (uSeq (NSeq k)) =
        uSeq (NSeq k) (ySeq k - hSeq k • natVec2 p) +
          hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1) := by
      rw [ddpSchemeRhs_def]
      refine le_antisymm
        (csSup_le (Set.Nonempty.image _ hne_k) (by rintro _ ⟨q, hq, rfl⟩; exact hp_max q hq))
        (le_csSup (ddpSchemeRhs_bddAbove Ah (fSeq (NSeq k)) (NSeq k) (ySeq k) (uSeq (NSeq k)))
          ⟨p, hp_mem, rfl⟩)
    have hu_eq : uSeq (NSeq k) (ySeq k) = uSeq (NSeq k) (ySeq k - hSeq k • natVec2 p) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1) := by
      rw [(isDdpSchemeSolution_iff.mp hsol_k).2 (ySeq k) (hy_mem k).2.1, hsup_eq]
    have hp_bd := hbd₁ (hSeq k) hh_k (hh_lt.trans_le (min_le_left _ _)).le p hp_mem
    have hz := ddp_step_mem_grid01_ball (hy_mem k).1 (hy_mem k).2.1 (min_le_left _ _)
      (min_le_right _ _) hdy_k hp_bd
    have hm := hmax k (ySeq k - hSeq k • natVec2 p) hz.1 hz.2
    have hdiff_nn : 0 ≤ (ψ (ySeq k - hSeq k • natVec2 p) - ψ (ySeq k)) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1) := by linarith
    have hp0 : p ≠ (0, 0) := fun heq ↦ h0_k (heq ▸ hp_mem)
    obtain ⟨hs_pos, hsmul, hsqrt⟩ := ddp_smul_and_sqrt_unit hh_k hp0
    refine ⟨p, hp_mem, ?_⟩
    have hdiv := div_nonneg hdiff_nn hs_pos.le
    have heq_rhs : ((ψ (ySeq k - hSeq k • natVec2 p) - ψ (ySeq k)) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1)) /
          (hSeq k * ‖natVec2 p‖) =
        (ψ (ySeq k - (hSeq k * ‖natVec2 p‖) • ((‖natVec2 p‖)⁻¹ • natVec2 p)) - ψ (ySeq k)) /
            (hSeq k * ‖natVec2 p‖) +
          fSeq (NSeq k) (ySeq k) *
            Real.sqrt (((‖natVec2 p‖)⁻¹ • natVec2 p) 0 *
              ((‖natVec2 p‖)⁻¹ • natVec2 p) 1) := by
      rw [← hsmul, add_div, mul_assoc (hSeq k), mul_comm (fSeq (NSeq k) (ySeq k)),
        ← mul_assoc (hSeq k), hsqrt]
      field_simp [hh_k.ne', (norm_natVec2_pos hp0).ne']
    rw [heq_rhs] at hdiv
    exact hdiv
  choose pSeq hp_mem hp_ineq using hex_p
  let βSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ (‖natVec2 (pSeq m)‖)⁻¹ • natVec2 (pSeq m)
  have hβ_mem : ∀ m, βSeq m ∈ lpDirectionSphere 2 1 := fun m ↦ by
    have hh_k := hh_pos (m + k₀)
    have h0_k : (0, 0) ∉ Ah (hSeq (m + k₀)) := (isDiscreteDirectionFamily_iff.mp hAh).1 _ hh_k
    exact unit_natVec2_mem_lp2 fun heq ↦ h0_k (heq ▸ hp_mem m)
  obtain ⟨α_star, hα_star, φ_sub, hφ_mono, hα_sub⟩ :=
    (isCompactDirectionSet_iff.mp hS2).2.tendsto_subseq hβ_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  let sSeq : ℕ → ℝ := fun m ↦ hSeq (m + k₀) * ‖natVec2 (pSeq m)‖
  have hs_pos : ∀ m, 0 < sSeq m := fun m ↦ by
    have hh_k := hh_pos (m + k₀)
    have h0_k : (0, 0) ∉ Ah (hSeq (m + k₀)) := (isDiscreteDirectionFamily_iff.mp hAh).1 _ hh_k
    exact mul_pos hh_k (norm_natVec2_pos fun heq ↦ h0_k (heq ▸ hp_mem m))
  have hs_tend : Tendsto sSeq atTop (𝓝 0) :=
    ddp_step_tendsto_zero hAh (fun m ↦ hh_pos (m + k₀))
      (hh_tend.comp (tendsto_add_atTop_nat k₀)) hp_mem
  have hquot_tend := tendsto_backward_diff_quotient hψ_cd (hy_tend.comp hidx_tend) hα_sub
    (hs_tend.comp hφ_mono.tendsto_atTop) (fun j ↦ hs_pos (φ_sub j))
  have hf_tend := tendsto_perturbedForcing_subseq hf hx₀ hfSeq_loc
    (hN_mono.tendsto_atTop.comp hidx_tend) (fun j ↦ (hy_mem (idx j)).2.1)
    (hy_tend.comp hidx_tend)
  have hsqrt_tend : Tendsto (fun j ↦ Real.sqrt (βSeq (φ_sub j) 0 * βSeq (φ_sub j) 1)) atTop
      (𝓝 (Real.sqrt (α_star 0 * α_star 1))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((continuous_apply_fin2 0).tendsto _ |>.comp hα_sub).mul
        ((continuous_apply_fin2 1).tendsto _ |>.comp hα_sub))
  have hlim_ineq := ge_of_tendsto (hquot_tend.add (hf_tend.mul hsqrt_tend))
    (Filter.Eventually.of_forall fun j ↦ hp_ineq (φ_sub j))
  rw [hψ_grad, ← hamiltonianTerm_def] at hlim_ineq
  rw [hamiltonianEReal_def]
  exact (EReal.coe_le_coe_iff.mpr hlim_ineq).trans (le_iSup₂_of_le α_star hα_star le_rfl)

/-- Barles–Souganidis supersolution consistency for `(DDP)` with perturbed forcing. -/
theorem ddpScheme_lowerHalfRelaxed_supersolution_of_perturbedForcing
    {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (fSeq N) N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ →
        TauCeti.PDE.TouchesFromBelowOn hjbDomain (lowerHalfRelaxed uSeq) φ x₀ →
          hamiltonianEReal (lpDirectionSphere 2 1) f x₀ (∇ φ x₀) ≤ 0 := by
  intro x₀ hx₀ φ hφ htouch
  have hS2 := isCompactDirectionSet_lpDirectionSphere (r := 2) one_le_two
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have htouch_neg : TauCeti.PDE.TouchesFromAboveOn hjbDomain
      (upperHalfRelaxed (fun N y ↦ -uSeq N y)) (-φ) x₀ := by
    have := TauCeti.PDE.touchesFromBelowOn_iff_neg.mp htouch
    have heq : -(lowerHalfRelaxed uSeq) = upperHalfRelaxed (fun N y ↦ -uSeq N y) := by
      ext z; simp [lowerHalfRelaxed_apply]
    rwa [heq] at this
  obtain ⟨hψ_neg_cd, hψ_strict, hψ_neg_grad⟩ :=
    strictTouchesFromAbove_add_norm_sq hφ.neg htouch_neg
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y - ‖y - x₀‖ ^ 2
  have hψ_cd : ContDiff ℝ ⊤ ψ := by
    have heq : ψ = -(fun y ↦ -φ y + ‖y - x₀‖ ^ 2) := by ext y; simp [ψ]; ring
    rw [heq]; exact hψ_neg_cd.neg
  have hψ_grad : ∇ ψ x₀ = ∇ φ x₀ := by
    have heq : ψ = -(fun y ↦ -φ y + ‖y - x₀‖ ^ 2) := by ext y; simp [ψ]; ring
    have hneg_fn : (fun x ↦ -φ x) = -φ := rfl
    rw [heq, TauCeti.gradient_neg, hψ_neg_grad, hneg_fn, TauCeti.gradient_neg, neg_neg]
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, _, hmax_neg⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd_neg hψ_neg_cd.continuous hψ_strict
  have hx₀_dom := mem_hjbDomain_iff.mp hx₀
  set ρ := min (r / 2) (min (x₀ 0) (x₀ 1) / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos (lt_min hx₀_dom.1.1 hx₀_dom.2.1))
  obtain ⟨h₀₁, hh₀₁, hbd₁⟩ := (isDiscreteDirectionFamily_iff.mp hAh).2.1 ρ hρ
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  have hh_pos : ∀ k, 0 < hSeq k := fun k ↦ gridStep_pos (hy_mem k).1
  have hh_tend : Tendsto hSeq atTop (𝓝 0) := tendsto_gridStep_atTop.comp hN_mono.tendsto_atTop
  rw [hamiltonianEReal_def]
  refine iSup₂_le fun β hβ ↦ EReal.coe_le_coe_iff.mpr ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hcont_H : Continuous (hamiltonianTerm f x₀ (∇ φ x₀)) := by
    have heq : hamiltonianTerm f x₀ (∇ φ x₀) =
        fun α ↦ -⟪∇ φ x₀, α⟫_ℝ + f x₀ * Real.sqrt (α 0 * α 1) :=
      funext (hamiltonianTerm_def f x₀ (∇ φ x₀))
    rw [heq]
    exact ((continuous_const.inner continuous_id).neg).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_apply_fin2 0).mul (continuous_apply_fin2 1))))
  obtain ⟨η, hη, hball_H⟩ := Metric.continuousAt_iff.mp (hcont_H.continuousAt (x := β)) ε hε
  obtain ⟨h₀₃, hh₀₃, hdens⟩ := (isDiscreteDirectionFamily_iff.mp hAh).2.2 β hβ (η / 2) (half_pos hη)
  have hev_k : ∀ᶠ k in atTop, IsDdpSchemeSolution Ah (fSeq (NSeq k)) (NSeq k) (uSeq (NSeq k)) ∧
      dist (ySeq k) x₀ < ρ ∧ hSeq k < min h₀₁ h₀₃ :=
    (hN_mono.tendsto_atTop.eventually hsol).and
      ((hy_tend.eventually (Metric.ball_mem_nhds x₀ hρ)).and
        (hh_tend.eventually (Iio_mem_nhds (lt_min hh₀₁ hh₀₃))))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
  have hex_p : ∀ m : ℕ, ∃ p ∈ Ah (hSeq (m + k₀)),
      ‖(‖natVec2 p‖)⁻¹ • natVec2 p - β‖ < η / 2 ∧
      (ψ (ySeq (m + k₀) - (hSeq (m + k₀) * ‖natVec2 p‖) •
            ((‖natVec2 p‖)⁻¹ • natVec2 p)) - ψ (ySeq (m + k₀))) /
            (hSeq (m + k₀) * ‖natVec2 p‖) +
          fSeq (NSeq (m + k₀)) (ySeq (m + k₀)) *
            Real.sqrt (((‖natVec2 p‖)⁻¹ • natVec2 p) 0 * ((‖natVec2 p‖)⁻¹ • natVec2 p) 1) ≤ 0 := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hsol_k, hdy_k, hh_lt⟩
    have hh_k := hh_pos k
    have h0_k : (0, 0) ∉ Ah (hSeq k) := (isDiscreteDirectionFamily_iff.mp hAh).1 _ hh_k
    obtain ⟨p, hp_mem, hp_close⟩ := hdens (hSeq k) hh_k (hh_lt.trans_le (min_le_right _ _)).le
    have hp_bd := hbd₁ (hSeq k) hh_k (hh_lt.trans_le (min_le_left _ _)).le p hp_mem
    have hz := ddp_step_mem_grid01_ball (hy_mem k).1 (hy_mem k).2.1 (min_le_left _ _)
      (min_le_right _ _) hdy_k hp_bd
    have hm_neg := hmax_neg k (ySeq k - hSeq k • natVec2 p) hz.1 hz.2
    have hmax_step : ψ (ySeq k - hSeq k • natVec2 p) - ψ (ySeq k) ≤
        uSeq (NSeq k) (ySeq k - hSeq k • natVec2 p) - uSeq (NSeq k) (ySeq k) := by
      dsimp only [ψ] at hm_neg ⊢; linarith
    have hrhs_le : uSeq (NSeq k) (ySeq k - hSeq k • natVec2 p) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1) ≤
        uSeq (NSeq k) (ySeq k) := by
      have hle := le_csSup (ddpSchemeRhs_bddAbove Ah (fSeq (NSeq k)) (NSeq k) (ySeq k)
        (uSeq (NSeq k))) ⟨p, hp_mem, rfl⟩
      rwa [← ddpSchemeRhs_def, ← (isDdpSchemeSolution_iff.mp hsol_k).2 (ySeq k) (hy_mem k).2.1]
        at hle
    have hdiff_le : (ψ (ySeq k - hSeq k • natVec2 p) - ψ (ySeq k)) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1) ≤ 0 := by linarith
    have hp0 : p ≠ (0, 0) := fun heq ↦ h0_k (heq ▸ hp_mem)
    obtain ⟨hs_pos, hsmul, hsqrt⟩ := ddp_smul_and_sqrt_unit hh_k hp0
    have hdiv := div_nonpos_of_nonpos_of_nonneg hdiff_le hs_pos.le
    refine ⟨p, hp_mem, hp_close, ?_⟩
    have heq_lhs : ((ψ (ySeq k - hSeq k • natVec2 p) - ψ (ySeq k)) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (natVec2 p 0 * natVec2 p 1)) /
          (hSeq k * ‖natVec2 p‖) =
        (ψ (ySeq k - (hSeq k * ‖natVec2 p‖) • ((‖natVec2 p‖)⁻¹ • natVec2 p)) - ψ (ySeq k)) /
            (hSeq k * ‖natVec2 p‖) +
          fSeq (NSeq k) (ySeq k) *
            Real.sqrt (((‖natVec2 p‖)⁻¹ • natVec2 p) 0 *
              ((‖natVec2 p‖)⁻¹ • natVec2 p) 1) := by
      rw [← hsmul, add_div, mul_assoc (hSeq k), mul_comm (fSeq (NSeq k) (ySeq k)),
        ← mul_assoc (hSeq k), hsqrt]
      field_simp [hh_k.ne', (norm_natVec2_pos hp0).ne']
    rwa [heq_lhs] at hdiv
  choose pSeq hp_mem hp_close hp_ineq using hex_p
  let βSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ (‖natVec2 (pSeq m)‖)⁻¹ • natVec2 (pSeq m)
  have hβ_mem : ∀ m, βSeq m ∈ lpDirectionSphere 2 1 := fun m ↦ by
    have hh_k := hh_pos (m + k₀)
    have h0_k : (0, 0) ∉ Ah (hSeq (m + k₀)) := (isDiscreteDirectionFamily_iff.mp hAh).1 _ hh_k
    exact unit_natVec2_mem_lp2 fun heq ↦ h0_k (heq ▸ hp_mem m)
  obtain ⟨β_star, _, φ_sub, hφ_mono, hβ_sub⟩ :=
    (isCompactDirectionSet_iff.mp hS2).2.tendsto_subseq hβ_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  let sSeq : ℕ → ℝ := fun m ↦ hSeq (m + k₀) * ‖natVec2 (pSeq m)‖
  have hs_pos : ∀ m, 0 < sSeq m := fun m ↦ by
    have hh_k := hh_pos (m + k₀)
    have h0_k : (0, 0) ∉ Ah (hSeq (m + k₀)) := (isDiscreteDirectionFamily_iff.mp hAh).1 _ hh_k
    exact mul_pos hh_k (norm_natVec2_pos fun heq ↦ h0_k (heq ▸ hp_mem m))
  have hs_tend : Tendsto sSeq atTop (𝓝 0) :=
    ddp_step_tendsto_zero hAh (fun m ↦ hh_pos (m + k₀))
      (hh_tend.comp (tendsto_add_atTop_nat k₀)) hp_mem
  have hquot_tend := tendsto_backward_diff_quotient hψ_cd (hy_tend.comp hidx_tend) hβ_sub
    (hs_tend.comp hφ_mono.tendsto_atTop) (fun j ↦ hs_pos (φ_sub j))
  have hf_tend := tendsto_perturbedForcing_subseq hf hx₀ hfSeq_loc
    (hN_mono.tendsto_atTop.comp hidx_tend) (fun j ↦ (hy_mem (idx j)).2.1)
    (hy_tend.comp hidx_tend)
  have hsqrt_tend : Tendsto (fun j ↦ Real.sqrt (βSeq (φ_sub j) 0 * βSeq (φ_sub j) 1)) atTop
      (𝓝 (Real.sqrt (β_star 0 * β_star 1))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((continuous_apply_fin2 0).tendsto _ |>.comp hβ_sub).mul
        ((continuous_apply_fin2 1).tendsto _ |>.comp hβ_sub))
  have hlim := le_of_tendsto (hquot_tend.add (hf_tend.mul hsqrt_tend))
    (Filter.Eventually.of_forall fun j ↦ hp_ineq (φ_sub j))
  rw [hψ_grad, ← hamiltonianTerm_def] at hlim
  have hdist_star : dist β_star β < η := by
    have ht : Tendsto (fun j ↦ dist (βSeq (φ_sub j)) β) atTop (𝓝 (dist β_star β)) :=
      hβ_sub.dist tendsto_const_nhds
    have hle : dist β_star β ≤ η / 2 :=
      le_of_tendsto ht (Filter.Eventually.of_forall fun j ↦
        (by simpa [dist_eq_norm] using (hp_close (φ_sub j)).le))
    linarith
  have hgap := hball_H hdist_star
  rw [Real.dist_eq, abs_lt] at hgap
  linarith

/-- Barles–Souganidis convergence of `(DDP)` schemes with locally uniformly convergent perturbed
forcing `fSeq` on `(0, 1]^2`. -/
theorem ddpScheme_convergesOnGrid_of_perturbedForcing
    {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah (fSeq N) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  have hS2 := isCompactDirectionSet_lpDirectionSphere (r := 2) one_le_two
  have hbd0 := ddpScheme_bound_eventually hAh hM_f hfSeq_bd hsol
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ 2 * M_f :=
    hbd0.mono fun N hN y hy ↦ by rw [abs_of_nonneg (hN y hy).1]; exact (hN y hy).2
  have hvis := valueFunction_isHJBViscositySolution hS2 hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hvis with ⟨hu_cont, _, hu_sub, hu_sup⟩
  rw [isHJBSubsolution_iff] at hu_sub
  rw [isHJBSupersolution_iff] at hu_sup
  have hbd_inflow : ∀ z ∈ inflowBoundary,
      upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 :=
    fun z hz ↦ ddpScheme_inflowBoundary_zero_of_perturbedForcing hAh hM_f hfSeq_bd hsol hz
  have hup_le : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ valueFunction f x :=
    hjb_comparisonPrinciple_smooth hS2 hf (upperSemicontinuousOn_upperHalfRelaxed hbd)
      hu_cont.lowerSemicontinuousOn
      (fun z hz ↦ by
        rw [(hbd_inflow z hz).1]
        exact valueFunction_eq_zero_of_mem_inflowBoundary f hz |>.ge)
      (ddpScheme_upperHalfRelaxed_subsolution_of_perturbedForcing hAh hf hfSeq_loc hbd hsol)
      (fun x hx φ hφ ht ↦ hu_sup x hx φ (hφ.of_le le_top).contDiffAt ht)
  have hle_lo : ∀ x ∈ box01, valueFunction f x ≤ lowerHalfRelaxed uSeq x :=
    hjb_comparisonPrinciple_smooth hS2 hf hu_cont.upperSemicontinuousOn
      (lowerSemicontinuousOn_lowerHalfRelaxed hbd)
      (fun z hz ↦ by
        rw [(hbd_inflow z hz).2]
        exact valueFunction_eq_zero_of_mem_inflowBoundary f hz |>.le)
      (fun x hx φ hφ ht ↦ hu_sub x hx φ (hφ.of_le le_top).contDiffAt ht)
      (ddpScheme_lowerHalfRelaxed_supersolution_of_perturbedForcing hAh hf hfSeq_loc hbd hsol)
  exact convergesOnGrid_of_halfRelaxed_sandwich hbd hu_cont fun x hx ↦ ⟨hup_le x hx, hle_lo x hx⟩

/-- Convergence of the fully discretised dynamic programming `(DDP)` scheme (Theorem 5) under
`IsDiscreteDirectionFamily Ah`. -/
theorem ddpScheme_convergesOnGrid {Ah : ℝ → Finset (ℕ × ℕ)} (hAh : IsDiscreteDirectionFamily Ah)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDdpSchemeSolution Ah f N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_box01.exists_bound_of_continuousOn hf
  refine ddpScheme_convergesOnGrid_of_perturbedForcing hAh hf hf_nonneg
    (M_f := max M₀ 0) (le_max_right M₀ 0)
    (Filter.Eventually.of_forall fun N y hy ↦ ⟨hf_nonneg y (grid01_subset_box01 N
      (gridInterior_subset_grid01 N hy)), ?_⟩)
    (fun _ _ ↦ ⟨1, zero_lt_one, fun ε hε ↦ Filter.Eventually.of_forall fun _ _ _ _ ↦ by
      simpa using hε⟩)
    hsol
  have h1 : f y ≤ |f y| := le_abs_self (f y)
  have h2 : |f y| ≤ M₀ := by
    simpa [Real.norm_eq_abs] using hM₀ y (grid01_subset_box01 N (gridInterior_subset_grid01 N hy))
  exact h1.trans (h2.trans (le_max_left M₀ 0))

end Papers.arxiv_2103_16537
