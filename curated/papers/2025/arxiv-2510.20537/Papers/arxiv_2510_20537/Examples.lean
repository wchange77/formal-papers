module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Real.Irrational
public import PaperLib.Analysis.Analytic.ExponentialSeriesUniqueness
public import Papers.arxiv_2510_20537.Model
public import Papers.arxiv_2510_20537.Necessity

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Necessity in Analytic and Additive Models (Examples 1 and 2)

Formalizes Section 4.2 and Section 5 of `arXiv:2510.20537` under standard Lean axioms, wired to
`Model.lean` and `PaperLib.Analysis.Analytic.ExponentialSeriesUniqueness`:

1. **Example 1 (`\label{ex:Dirichlet}`, Fig. 3)**: 4-node diamond DAG (`diamondDigraph`,
   `isAcyclic_diamondDigraph`, `no_disjoint_paths_diamond`), exponential-series uniqueness recalls
   (`irrational_linear_comb_injective`, `finset_sum_exp_eq_zero_imp`,
   `exp_series_eq_zero_imp_coeff_eq_zero`, `example1_dirichlet_identifiable`), lag-1 exponential
   network dynamics (`diamondDelayConfig`, `diamondExpDynamics`,
   `isAnalyticNodeDynamics_diamondExpDynamics`), and a concrete non-vacuity witness
   (`example1_diamond_witness`).
2. **Example 2 (`\label{ex:counterexample}`, Fig. 4)**: 7-node DAG (`sevenNodeDigraph`,
   `isAcyclic_sevenNodeDigraph`, `no_disjoint_paths_sevenNode`), polynomial non-additive
   unidentifiability (`sevenNode_nonAdditive_polynomial_unidentifiable`), algebraic/polynomial
   identifiability (`example2_additive_identifiable`, `example2_additive_identifiable_quadratic`),
   full additive edge/network identifiability (`sevenNodeDelayConfig`,
   `sevenNodePureNonlinearEdges`, `example2_sevenNode_additive_edge_identifiable`,
   `example2_sevenNode_additive_identifiable_network`), and a concrete non-vacuity witness
   (`example2_sevenNode_witness`).
-/

public section

open Filter Finset Function Real Set Topology

namespace Papers.arxiv_2510_20537

private lemma isAcyclic_of_lt {n : ℕ} {G : Digraph (Fin n)}
    (hlt : ∀ u v : Fin n, G.Adj u v → u.1 < v.1) : G.IsAcyclic := fun _ hv ↦ by
  have htg : ∀ {a b : Fin n}, Relation.TransGen G.Adj a b → a.1 < b.1 := fun hab ↦ by
    induction hab with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact lt_trans ih (hlt _ _ h)
  exact lt_irrefl _ (htg hv)

/-! ### Example 1: The 4-node diamond DAG with exponential dynamics -/

section Example1

/-- The 4-node diamond DAG of Fig. 3: `0 → 1, 0 → 2, 1 → 3, 2 → 3`. -/
@[expose]
def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

instance instDecidableRelDiamondDigraphAdj : DecidableRel diamondDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- `diamondDigraph` is acyclic (strictly increasing in `Fin 4`). -/
theorem isAcyclic_diamondDigraph : diamondDigraph.IsAcyclic :=
  isAcyclic_of_lt fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- In `diamondDigraph` with only node `0` excited, node `3` fails
`HasVertexDisjointPathsToInNeighbors`. -/
theorem no_disjoint_paths_diamond :
    ¬ HasVertexDisjointPathsToInNeighbors diamondDigraph {0} 3 := by
  rw [hasVertexDisjointPathsToInNeighbors_def]
  rintro ⟨a, P, ha, _, hdisj⟩
  let b₁ : inNeighborFinset diamondDigraph 3 := ⟨1, mem_inNeighborFinset.mpr (by decide)⟩
  let b₂ : inNeighborFinset diamondDigraph 3 := ⟨2, mem_inNeighborFinset.mpr (by decide)⟩
  have hm₁ : (0 : Fin 4) ∈ (P b₁).vertices := by
    rw [← Finset.mem_singleton.mp (ha b₁)]
    exact @Quiver.Path.start_mem_vertices (Fin 4) ⟨diamondDigraph.AdjHom⟩ _ _ (P b₁)
  have hm₂ : (0 : Fin 4) ∈ (P b₂).vertices := by
    rw [← Finset.mem_singleton.mp (ha b₂)]
    exact @Quiver.Path.start_mem_vertices (Fin 4) ⟨diamondDigraph.AdjHom⟩ _ _ (P b₂)
  exact hdisj (by decide : b₁ ≠ b₂) hm₁ hm₂

/-- Injectivity of `(m, n) ↦ q * m + n` on `ℕ × ℕ` when `q : ℝ` is irrational. -/
theorem irrational_linear_comb_injective {q : ℝ} (hq : Irrational q) :
    Function.Injective (fun p : ℕ × ℕ ↦ q * (p.1 : ℝ) + (p.2 : ℝ)) :=
  AnalyticOnNhd.irrational_linear_comb_injective hq

/-- Linear independence of finitely many real exponentials with distinct rates. -/
theorem finset_sum_exp_eq_zero_imp {ι : Type*} (s : Finset ι)
    (c lam : ι → ℝ) (hinj : Set.InjOn lam (s : Set ι))
    (hsum : ∀ t : ℝ, ∑ i ∈ s, c i * Real.exp (lam i * t) = 0) :
    ∀ i ∈ s, c i = 0 :=
  AnalyticOnNhd.finset_sum_exp_eq_zero_imp s c lam hinj hsum

/-- Dirichlet-series uniqueness for entire bivariate power series (Example 1 core). -/
theorem exp_series_eq_zero_imp_coeff_eq_zero {q : ℝ} (hq : Irrational q)
    (a : ℕ × ℕ → ℝ)
    (hsum_abs : ∀ r : ℝ, 0 < r → Summable fun p : ℕ × ℕ ↦ |a p| * r ^ (p.1 + p.2))
    (hzero : ∀ t : ℝ, ∑' p : ℕ × ℕ, a p * Real.exp ((q * p.1 + p.2) * t) = 0) :
    ∀ p : ℕ × ℕ, a p = 0 :=
  AnalyticOnNhd.exp_series_eq_zero_imp_coeff_eq_zero hq a hsum_abs hzero

/-- **Example 1 (`\label{ex:Dirichlet}`, power-series form):**
For irrational `q : ℝ`, globally convergent bivariate power series agreeing along
`u ↦ (exp(q * u), exp u)` coincide everywhere on `ℝ × ℝ`. -/
theorem example1_dirichlet_identifiable {q : ℝ} (hq : Irrational q)
    (a b : ℕ × ℕ → ℝ)
    (ha : ∀ r : ℝ, 0 < r → Summable fun p : ℕ × ℕ ↦ |a p| * r ^ (p.1 + p.2))
    (hb : ∀ r : ℝ, 0 < r → Summable fun p : ℕ × ℕ ↦ |b p| * r ^ (p.1 + p.2))
    (hmeas : ∀ u : ℝ,
      (∑' p : ℕ × ℕ, a p * (Real.exp (q * u)) ^ p.1 * (Real.exp u) ^ p.2) =
        (∑' p : ℕ × ℕ, b p * (Real.exp (q * u)) ^ p.1 * (Real.exp u) ^ p.2)) :
    ∀ x y : ℝ,
      (∑' p : ℕ × ℕ, a p * x ^ p.1 * y ^ p.2) = (∑' p : ℕ × ℕ, b p * x ^ p.1 * y ^ p.2) := by
  have hexp : ∀ (u : ℝ) (p : ℕ × ℕ),
      Real.exp ((q * p.1 + p.2) * u) = (Real.exp (q * u)) ^ p.1 * (Real.exp u) ^ p.2 := fun u p ↦ by
    rw [add_mul, Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
  have hsum_at : ∀ (c : ℕ × ℕ → ℝ),
      (∀ r : ℝ, 0 < r → Summable fun p : ℕ × ℕ ↦ |c p| * r ^ (p.1 + p.2)) →
      ∀ u : ℝ, Summable fun p : ℕ × ℕ ↦ c p * Real.exp ((q * p.1 + p.2) * u) := fun c hc u ↦ by
    refine Summable.of_norm_bounded (hc (max (Real.exp (q * u)) (Real.exp u))
      (lt_of_lt_of_le (Real.exp_pos u) (le_max_right _ _))) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hexp u p, pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _)
      (le_max_left _ _) _) (pow_le_pow_left₀ (Real.exp_nonneg _) (le_max_right _ _) _)
      (by positivity) (by positivity)) (abs_nonneg _)
  have hab : ∀ p : ℕ × ℕ, a p = b p := fun p ↦ sub_eq_zero.mp <|
    exp_series_eq_zero_imp_coeff_eq_zero hq _ (fun r hr ↦ Summable.of_nonneg_of_le
      (fun _ ↦ by positivity) (fun p ↦ (mul_le_mul_of_nonneg_right (abs_sub _ _)
        (by positivity)).trans_eq (add_mul _ _ _)) ((ha r hr).add (hb r hr))) (fun u ↦ by
      have hmeas' : (∑' p : ℕ × ℕ, a p * Real.exp ((q * p.1 + p.2) * u)) =
          ∑' p : ℕ × ℕ, b p * Real.exp ((q * p.1 + p.2) * u) := by
        simpa only [hexp u, ← mul_assoc] using hmeas u
      rw [show (fun p : ℕ × ℕ ↦ (a p - b p) * Real.exp ((q * p.1 + p.2) * u)) =
          fun p ↦ a p * Real.exp ((q * p.1 + p.2) * u) - b p * Real.exp ((q * p.1 + p.2) * u) from
        funext fun p ↦ by ring, (hsum_at a ha u).tsum_sub (hsum_at b hb u), hmeas', sub_self]) p
  exact fun _ _ ↦ tsum_congr fun p ↦ by rw [hab p]

/-- Unit-delay configuration on `diamondDigraph` (`m_{i, j} = 1`, lags `0` and `1`). -/
@[expose]
def diamondDelayConfig : DelayConfig diamondDigraph := ⟨fun _ _ ↦ 1⟩

/-- Exponential node dynamics on `diamondDigraph` for Example 1. -/
noncomputable def diamondExpDynamics (q : ℝ)
    (Φ₄ : NodeInputSpace diamondDigraph diamondDelayConfig 3 → ℝ) :
    NodeDynamics diamondDigraph diamondDelayConfig
  | ⟨0, _⟩ => fun _ ↦ 0
  | ⟨1, _⟩ => fun x ↦ Real.exp (q * x ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, Nat.one_lt_two⟩⟩)
  | ⟨2, _⟩ => fun x ↦ Real.exp (x ⟨⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨1, Nat.one_lt_two⟩⟩)
  | ⟨3, _⟩ => Φ₄

/-- `diamondExpDynamics q Φ₄` belongs to $\mathcal{F}^A$ whenever `Φ₄` is real-analytic. -/
theorem isAnalyticNodeDynamics_diamondExpDynamics (q : ℝ)
    {Φ₄ : NodeInputSpace diamondDigraph diamondDelayConfig 3 → ℝ}
    (hΦ₄ : IsAnalyticNodeFn Φ₄) :
    IsAnalyticNodeDynamics (diamondExpDynamics q Φ₄) := by
  rw [isAnalyticNodeDynamics_def]; intro i; rw [isAnalyticNodeFn_def]; fin_cases i
  · exact analyticOnNhd_const
  · exact fun x _ ↦ (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : NodeInputIdx diamondDigraph diamondDelayConfig 1 ↦ ℝ)
      ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, Nat.one_lt_two⟩⟩).analyticAt x)).rexp
  · exact fun x _ ↦ ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : NodeInputIdx diamondDigraph diamondDelayConfig 2 ↦ ℝ)
      ⟨⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨1, Nat.one_lt_two⟩⟩).analyticAt x).rexp
  · rwa [isAnalyticNodeFn_def] at hΦ₄

private lemma diamond_outs (q : ℝ)
    (Φ₄ : NodeInputSpace diamondDigraph diamondDelayConfig 3 → ℝ)
    (u : ExcitationSignal (Fin 4)) :
    let y := nodeOutput isAcyclic_diamondDigraph (diamondExpDynamics q Φ₄)
      (restrictExcitation ({0} : Set (Fin 4)) u)
    (∀ k, y 0 k = u 0 (k - 1)) ∧ (∀ k, y 1 k = Real.exp (q * u 0 (k - 2))) ∧
    (∀ k, y 2 k = Real.exp (u 0 (k - 2))) := by
  intro y
  have h0 : ∀ k, y 0 k = u 0 (k - 1) := fun k ↦ by
    dsimp only [y]; rw [nodeOutput_eq, restrictExcitation_of_mem u (Set.mem_singleton 0)]
    exact add_zero _
  refine ⟨h0, fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [y]; rw [nodeOutput_eq, restrictExcitation_of_notMem u (by decide), zero_add]
    change Real.exp (q * y 0 (k - (1 : ℕ))) = _
    rw [h0, show k - ((1 : ℕ) : ℤ) - 1 = k - 2 by omega]
  · dsimp only [y]; rw [nodeOutput_eq, restrictExcitation_of_notMem u (by decide), zero_add]
    change Real.exp (y 0 (k - (1 : ℕ))) = _
    rw [h0, show k - ((1 : ℕ) : ℤ) - 1 = k - 2 by omega]

private noncomputable def diamondNode3CLM :
    ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] NodeInputSpace diamondDigraph diamondDelayConfig 3 :=
  ContinuousLinearMap.pi fun idx ↦
    (if idx.2.1 = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (if idx.1.1 = 1 then ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
       else ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private lemma diamondNode3CLM_surjective : Function.Surjective diamondNode3CLM := fun x ↦ by
  refine ⟨((x ⟨⟨1, by decide⟩, ⟨0, Nat.zero_lt_two⟩⟩, x ⟨⟨1, by decide⟩, ⟨1, Nat.one_lt_two⟩⟩),
    (x ⟨⟨2, by decide⟩, ⟨0, Nat.zero_lt_two⟩⟩, x ⟨⟨2, by decide⟩, ⟨1, Nat.one_lt_two⟩⟩)), ?_⟩
  funext ⟨⟨j, hj⟩, ⟨ℓ, hℓ⟩⟩; have hℓ2 : ℓ < 2 := hℓ
  rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl,
    _⟩ <;> first | cases h | interval_cases ℓ <;> rfl

/-- Helper for `example1_diamond_witness`: for `q > 0` irrational, node `3` in `diamondDigraph`
with `diamondExpDynamics q Φ₄` and `Ne = {0}` is identifiable in $\mathcal{F}^A$. -/
private theorem example1_diamond_node4_identifiable {q : ℝ} (hq : Irrational q) (hq_pos : 0 < q)
    {Φ₄ : NodeInputSpace diamondDigraph diamondDelayConfig 3 → ℝ}
    (hΦ₄ : IsAnalyticNodeFn Φ₄) :
    IsIdentifiableNodeAt isAcyclic_diamondDigraph {Ψ | IsAnalyticNodeDynamics Ψ}
      ({0} : Set (Fin 4)) 3 (diamondExpDynamics q Φ₄) := by
  rw [isIdentifiableNodeAt_def]; intro Φ' hΦ' hF
  rw [Set.mem_ofPred_eq, isAnalyticNodeDynamics_def] at hΦ'
  have hΦ₄_an : AnalyticOnNhd ℝ Φ₄ Set.univ := by rwa [isAnalyticNodeFn_def] at hΦ₄
  have hΦ'3_an : AnalyticOnNhd ℝ (Φ' 3) Set.univ := by
    have h := hΦ' 3; rwa [isAnalyticNodeFn_def] at h
  have hall := AnalyticOnNhd.eq_zero_of_exp_quad_eq_zero hq hq_pos
    ((hΦ₄_an.comp (fun p _ ↦ diamondNode3CLM.analyticAt p) (Set.mapsTo_univ _ _)).sub
      (hΦ'3_an.comp (fun p _ ↦ diamondNode3CLM.analyticAt p) (Set.mapsTo_univ _ _))) fun s t ↦ by
    let u : ExcitationSignal (Fin 4) := fun _ m ↦ if m = -2 then s else if m = -3 then t else 0
    obtain ⟨_, h1, h2⟩ := diamond_outs q Φ₄ u
    have hin : inNeighborOutputMap isAcyclic_diamondDigraph (diamondExpDynamics q Φ₄)
        ({0} : Set (Fin 4)) 3 u 0 =
        diamondNode3CLM ((Real.exp (q * s), Real.exp (q * t)), (Real.exp s, Real.exp t)) := by
      funext ⟨⟨j, hj⟩, ⟨ℓ, hℓ⟩⟩; have hℓ2 : ℓ < 2 := hℓ; rw [inNeighborOutputMap_apply]
      rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · cases h
      · cases h
      · interval_cases ℓ <;> (rw [h1]; simp [u, diamondNode3CLM])
      · interval_cases ℓ <;> (rw [h2]; simp [u, diamondNode3CLM])
    have heq := eq_on_range_inNeighborOutputMap isAcyclic_diamondDigraph hF 3 u 0
    rw [hin] at heq; exact sub_eq_zero.mpr heq
  funext x; obtain ⟨p, rfl⟩ := diamondNode3CLM_surjective x; exact sub_eq_zero.mp (hall p)

/-- Helper for `example1_diamond_witness`: for `q > 0` irrational, the 4-node diamond network
is identifiable at `diamondExpDynamics q Φ₄` in $\mathcal{F}^A$ when `Ne = {0}`. -/
private theorem example1_diamond_network_identifiable {q : ℝ} (hq : Irrational q) (hq_pos : 0 < q)
    {Φ₄ : NodeInputSpace diamondDigraph diamondDelayConfig 3 → ℝ}
    (hΦ₄ : IsAnalyticNodeFn Φ₄) :
    IsIdentifiableNetworkAt isAcyclic_diamondDigraph {Ψ | IsAnalyticNodeDynamics Ψ}
      ({0} : Set (Fin 4)) (diamondExpDynamics q Φ₄) := by
  have hmid : ∀ (v : Fin 4) (hv : diamondDigraph.Adj 0 v),
      (∀ j, diamondDigraph.Adj j v → j = 0) →
      IsIdentifiableNodeAt isAcyclic_diamondDigraph {Ψ | IsAnalyticNodeDynamics Ψ}
        ({0} : Set (Fin 4)) v (diamondExpDynamics q Φ₄) := fun v hv honly ↦ by
    rw [isIdentifiableNodeAt_def]; intro Φ' _ hF; funext x
    let u : ExcitationSignal (Fin 4) := fun _ m ↦
      if m = -1 then x ⟨⟨0, hv⟩, ⟨0, Nat.zero_lt_two⟩⟩
      else if m = -2 then x ⟨⟨0, hv⟩, ⟨1, Nat.one_lt_two⟩⟩ else 0
    rw [show x = inNeighborOutputMap isAcyclic_diamondDigraph (diamondExpDynamics q Φ₄)
        ({0} : Set (Fin 4)) v u 0 from funext fun ⟨⟨j, hj⟩, ⟨ℓ, hℓ⟩⟩ ↦ by
      have hℓ2 : ℓ < 2 := hℓ; rcases honly j hj with rfl
      rw [inNeighborOutputMap_apply]; interval_cases ℓ <;> (rw [(diamond_outs q Φ₄ u).1]; simp [u])]
    exact eq_on_range_inNeighborOutputMap isAcyclic_diamondDigraph hF v u 0
  rw [isIdentifiableNetworkAt_iff_forall]; intro i; fin_cases i
  · rw [isIdentifiableNodeAt_def]; intro Φ' _ hF; funext x
    rw [show x = inNeighborOutputMap isAcyclic_diamondDigraph (diamondExpDynamics q Φ₄)
        ({0} : Set (Fin 4)) 0 0 0 from funext fun ⟨⟨_, hj⟩, _⟩ ↦ by
      rcases hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h]
    exact eq_on_range_inNeighborOutputMap isAcyclic_diamondDigraph hF 0 0 0
  · exact hmid 1 (by decide) fun _ h ↦ by
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | rfl | cases h
  · exact hmid 2 (by decide) fun _ h ↦ by
      rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | rfl | cases h
  · exact example1_diamond_node4_identifiable hq hq_pos hΦ₄

/-- Concrete non-vacuity witness for Example 1 (`q = √2`, linear lag-1 sum at node 3). -/
theorem example1_diamond_witness :
    ∃ Φ : NodeDynamics diamondDigraph diamondDelayConfig,
      IsAnalyticNodeDynamics Φ ∧ IsValidEdgeDependence Φ ∧
      IsIdentifiableNetworkAt isAcyclic_diamondDigraph {Ψ | IsAnalyticNodeDynamics Ψ}
        ({0} : Set (Fin 4)) Φ ∧
      ¬ HasVertexDisjointPathsToInNeighbors diamondDigraph {0} 3 := by
  let i₁ : NodeInputIdx diamondDigraph diamondDelayConfig 3 := ⟨⟨1, by decide⟩, ⟨1, Nat.one_lt_two⟩⟩
  let i₂ : NodeInputIdx diamondDigraph diamondDelayConfig 3 := ⟨⟨2, by decide⟩, ⟨1, Nat.one_lt_two⟩⟩
  let L₃ : NodeInputSpace diamondDigraph diamondDelayConfig 3 →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : NodeInputIdx diamondDigraph diamondDelayConfig 3 ↦ ℝ) i₁ +
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : NodeInputIdx diamondDigraph diamondDelayConfig 3 ↦ ℝ) i₂
  have hL₃_an : IsAnalyticNodeFn (fun x ↦ L₃ x) := by
    rw [isAnalyticNodeFn_def]; exact fun x _ ↦ L₃.analyticAt x
  have hq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨diamondExpDynamics (Real.sqrt 2) (fun x ↦ L₃ x),
    isAnalyticNodeDynamics_diamondExpDynamics (Real.sqrt 2) hL₃_an, ?_,
    example1_diamond_network_identifiable irrational_sqrt_two hq_pos hL₃_an,
    no_disjoint_paths_diamond⟩
  rw [isValidEdgeDependence_def]; intro i j hji
  rcases hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨⟨1, Nat.one_lt_two⟩, 0, ?_⟩
    let L₁ : NodeInputSpace diamondDigraph diamondDelayConfig 1 →L[ℝ] ℝ :=
      (Real.sqrt 2) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : NodeInputIdx diamondDigraph diamondDelayConfig 1 ↦ ℝ)
        ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, Nat.one_lt_two⟩⟩
    have hfd : HasFDerivAt (diamondExpDynamics (Real.sqrt 2) (fun x ↦ L₃ x) 1)
        (Real.exp (L₁ 0) • L₁) 0 := (Real.hasDerivAt_exp (L₁ 0)).comp_hasFDerivAt 0 L₁.hasFDerivAt
    rw [hfd.fderiv]; simp [L₁, hq_pos.ne']
  · refine ⟨⟨1, Nat.one_lt_two⟩, 0, ?_⟩
    let L₂ : NodeInputSpace diamondDigraph diamondDelayConfig 2 →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : NodeInputIdx diamondDigraph diamondDelayConfig 2 ↦ ℝ)
        ⟨⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨1, Nat.one_lt_two⟩⟩
    have hfd : HasFDerivAt (diamondExpDynamics (Real.sqrt 2) (fun x ↦ L₃ x) 2)
        (Real.exp (L₂ 0) • L₂) 0 := (Real.hasDerivAt_exp (L₂ 0)).comp_hasFDerivAt 0 L₂.hasFDerivAt
    rw [hfd.fderiv]; simp [L₂]
  · refine ⟨⟨1, Nat.one_lt_two⟩, 0, ?_⟩
    change fderiv ℝ (fun x ↦ L₃ x) 0 (Pi.single i₁ 1) ≠ 0
    rw [L₃.hasFDerivAt.fderiv]; simp [L₃, Pi.single_eq_of_ne (by decide : i₂ ≠ i₁)]
  · refine ⟨⟨1, Nat.one_lt_two⟩, 0, ?_⟩
    change fderiv ℝ (fun x ↦ L₃ x) 0 (Pi.single i₂ 1) ≠ 0
    rw [L₃.hasFDerivAt.fderiv]; simp [L₃, Pi.single_eq_of_ne (by decide : i₁ ≠ i₂)]

end Example1

/-! ### Example 2: The 7-node DAG separating additive and non-additive identifiability -/

section Example2

/-- The 7-node DAG of Fig. 4:
`0 → 2, 0 → 3, 1 → 3, 1 → 4, 3 → 5, 2 → 6, 4 → 6, 5 → 6`. -/
@[expose]
def sevenNodeDigraph : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨
    (u = 3 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6)

instance instDecidableRelSevenNodeDigraphAdj : DecidableRel sevenNodeDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

/-- `sevenNodeDigraph` is acyclic (strictly increasing in `Fin 7`). -/
theorem isAcyclic_sevenNodeDigraph : sevenNodeDigraph.IsAcyclic :=
  isAcyclic_of_lt fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- In `sevenNodeDigraph`, node `6` has 3 in-neighbors `{2, 4, 5}` while only `{0, 1}` are
excited, so `HasVertexDisjointPathsToInNeighbors` fails at node `6`. -/
theorem no_disjoint_paths_sevenNode :
    ¬ HasVertexDisjointPathsToInNeighbors sevenNodeDigraph {0, 1} 6 := by
  rw [hasVertexDisjointPathsToInNeighbors_def]; rintro ⟨a, P, ha, _, hdisj⟩
  let g : Fin 3 → inNeighborFinset sevenNodeDigraph 6 := fun i ↦
    if i = 0 then ⟨2, mem_inNeighborFinset.mpr (by decide)⟩
    else if i = 1 then ⟨4, mem_inNeighborFinset.mpr (by decide)⟩
    else ⟨5, mem_inNeighborFinset.mpr (by decide)⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hval (by decide)
  have ha_inj : Function.Injective a := fun x y hxy ↦ by
    by_contra hne
    exact hdisj hne (@Quiver.Path.start_mem_vertices (Fin 7) ⟨sevenNodeDigraph.AdjHom⟩ _ _ (P x))
      (by rw [hxy]; exact @Quiver.Path.start_mem_vertices (Fin 7) ⟨sevenNodeDigraph.AdjHom⟩ _ _ _)
  have hle : Fintype.card (Fin 3) ≤ ({0, 1} : Finset (Fin 7)).card := calc
    Fintype.card (Fin 3) = (Finset.univ.image (a ∘ g)).card :=
      (Finset.card_image_of_injective Finset.univ (ha_inj.comp hg_inj)).symm
    _ ≤ ({0, 1} : Finset (Fin 7)).card := Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact ha (g i)
  norm_num at hle

/-- By Theorem 2, every polynomial non-additive dynamics on `sevenNodeDigraph` with sources
`{0, 1}` excited is unidentifiable in $\mathcal{F}^{\mathrm{Pol}}$. -/
theorem sevenNode_nonAdditive_polynomial_unidentifiable
    (d : DelayConfig sevenNodeDigraph) (Φ : NodeDynamics sevenNodeDigraph d)
    (hΦ : IsPolynomialNodeDynamics Φ) :
    ∃ δ : ℕ,
      ¬ IsIdentifiableNetworkAt isAcyclic_sevenNodeDigraph
          {Ψ : NodeDynamics sevenNodeDigraph (extendNodeDelay d 6 δ) |
            IsPolynomialNodeDynamics Ψ}
          (({0, 1} : Finset (Fin 7)) : Set (Fin 7))
          (liftDynamics 6 δ Φ) :=
  not_identifiable_polynomial_of_not_vertexDisjointPaths isAcyclic_sevenNodeDigraph d {0, 1} 6
    no_disjoint_paths_sevenNode Φ hΦ

/-- **Example 2 (`\label{ex:counterexample}`, multiplicative interaction):**
If `f₇₃(u₁) + f₇₆(u₁ * u₂) + f₇₅(u₂) = f₇₃'(u₁) + f₇₆'(u₁ * u₂) + f₇₅'(u₂)` for all `u₁, u₂ : ℝ`
and all functions vanish at `0`, then `f₇₃ = f₇₃'`, `f₇₆ = f₇₆'`, and `f₇₅ = f₇₅'`. -/
theorem example2_additive_identifiable
    (f₇₃ f₇₆ f₇₅ f₇₃' f₇₆' f₇₅' : ℝ → ℝ)
    (hf₇₃_0 : f₇₃ 0 = 0) (hf₇₆_0 : f₇₆ 0 = 0) (hf₇₅_0 : f₇₅ 0 = 0)
    (hf₇₃'_0 : f₇₃' 0 = 0) (hf₇₆'_0 : f₇₆' 0 = 0) (hf₇₅'_0 : f₇₅' 0 = 0)
    (hmeas : ∀ u₁ u₂ : ℝ,
      f₇₃ u₁ + f₇₆ (u₁ * u₂) + f₇₅ u₂ = f₇₃' u₁ + f₇₆' (u₁ * u₂) + f₇₅' u₂) :
    f₇₃ = f₇₃' ∧ f₇₆ = f₇₆' ∧ f₇₅ = f₇₅' := by
  have h1 : f₇₃ = f₇₃' := funext fun u₁ ↦ by
    have h := hmeas u₁ 0; simp only [mul_zero, hf₇₆_0, hf₇₅_0, hf₇₆'_0, hf₇₅'_0, add_zero] at h
    exact h
  have h2 : f₇₅ = f₇₅' := funext fun u₂ ↦ by
    have h := hmeas 0 u₂; simp only [zero_mul, hf₇₃_0, hf₇₆_0, hf₇₃'_0, hf₇₆'_0, zero_add] at h
    exact h
  exact ⟨h1, funext fun z ↦ by have h := hmeas 1 z; rw [one_mul, h1, h2] at h; linarith, h2⟩

private lemma analyticOnNhd_polynomial_eval (p : Polynomial ℝ) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ p.eval x) Set.univ := fun x _ ↦ by
  rw [show (fun y : ℝ ↦ p.eval y) = fun y ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * y ^ i from funext fun y ↦ p.eval_eq_sum_range y]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.pow i)

/-- **Example 2 (`\label{ex:counterexample}`, quadratic polynomial form):**
Any univariate polynomials `Δf₇₃, Δf₇₆, Δf₇₅ ∈ ℝ[X]` with `Δf₇₃(0) = Δf₇₅(0) = 0` satisfying
`Δf₇₃(u₁) + Δf₇₆((u₁ + u₂)²) + Δf₇₅(u₂) = 0` for all `u₁, u₂ ∈ ℝ` vanish identically. -/
theorem example2_additive_identifiable_quadratic
    (Δf₇₃ Δf₇₆ Δf₇₅ : Polynomial ℝ)
    (h0_73 : Δf₇₃.eval 0 = 0) (h0_75 : Δf₇₅.eval 0 = 0)
    (hzero : ∀ u₁ u₂ : ℝ,
      Δf₇₃.eval u₁ + Δf₇₆.eval ((u₁ + u₂) ^ 2) + Δf₇₅.eval u₂ = 0) :
    Δf₇₃ = 0 ∧ Δf₇₆ = 0 ∧ Δf₇₅ = 0 := by
  obtain ⟨h1, h2, h3⟩ := AnalyticOnNhd.eq_zero_of_quadratic_sum_eq_zero
    (analyticOnNhd_polynomial_eval Δf₇₃) (analyticOnNhd_polynomial_eval Δf₇₆)
    (analyticOnNhd_polynomial_eval Δf₇₅) h0_73 h0_75 fun u₁ u₂ ↦ hzero (u₁ ^ 2) (u₂ ^ 2)
  exact ⟨Polynomial.funext fun x ↦ by simpa using congrFun h1 x,
    Polynomial.funext fun x ↦ by simpa using congrFun h2 x,
    Polynomial.funext fun x ↦ by simpa using congrFun h3 x⟩

/-- Zero-delay configuration on `sevenNodeDigraph` (`m_{i, j} = 0`). -/
@[expose]
def sevenNodeDelayConfig : DelayConfig sevenNodeDigraph := ⟨fun _ _ ↦ 0⟩

/-- Pure-nonlinear additive edge-function family on `sevenNodeDigraph` for Example 2. -/
def sevenNodePureNonlinearEdges (f₆₂ f₆₄ f₆₅ : (Fin 1 → ℝ) → ℝ) :
    AdditiveEdgeDynamics sevenNodeDigraph sevenNodeDelayConfig :=
  fun i j ↦
    if i = 6 then if j.1 = 2 then f₆₂ else if j.1 = 4 then f₆₄ else f₆₅
    else fun x ↦ (x 0) ^ 2

private lemma sevenNodePureNonlinearEdges_prop {P : ((Fin 1 → ℝ) → ℝ) → Prop}
    {f₆₂ f₆₄ f₆₅ : (Fin 1 → ℝ) → ℝ} (h₆₂ : P f₆₂) (h₆₄ : P f₆₄) (h₆₅ : P f₆₅)
    (hsq : P fun x ↦ (x 0) ^ 2) (i : Fin 7) (j : {j : Fin 7 // sevenNodeDigraph.Adj j i}) :
    P (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ i j) := by
  dsimp only [sevenNodePureNonlinearEdges]
  by_cases hi : i = 6
  · simp only [hi, ↓reduceIte]
    by_cases h2 : j.1 = 2
    · simp only [h2, ↓reduceIte]; exact h₆₂
    · simp only [h2, ↓reduceIte]
      by_cases h4 : j.1 = 4 <;> simp only [h4, ↓reduceIte] <;> assumption
  · simp only [hi, ↓reduceIte]; exact hsq

/-- `sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅` is purely nonlinear whenever `f₆₂, f₆₄, f₆₅` are. -/
theorem isPureNonlinearAdditiveDynamics_sevenNodePureNonlinearEdges
    {f₆₂ f₆₄ f₆₅ : (Fin 1 → ℝ) → ℝ}
    (hf₆₂ : IsPureNonlinearFn f₆₂) (hf₆₄ : IsPureNonlinearFn f₆₄) (hf₆₅ : IsPureNonlinearFn f₆₅) :
    IsPureNonlinearAdditiveDynamics (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅) := by
  rw [isPureNonlinearAdditiveDynamics_def]
  refine sevenNodePureNonlinearEdges_prop (P := IsPureNonlinearFn) hf₆₂ hf₆₄ hf₆₅ ?_
  rw [isPureNonlinearFn_def]; refine ⟨by norm_num, ?_⟩
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hfd := (p0.hasFDerivAt (x := (0 : Fin 1 → ℝ))).pow 2
  change fderiv ℝ (fun x : Fin 1 → ℝ ↦ (p0 x) ^ 2) 0 = 0
  rw [hfd.fderiv]; simp [p0]

/-- Every edge function of `sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅` is real-analytic on `ℝ`
whenever `f₆₂, f₆₄, f₆₅` are. -/
theorem analytic_sevenNodePureNonlinearEdges
    {f₆₂ f₆₄ f₆₅ : (Fin 1 → ℝ) → ℝ}
    (hf₆₂ : AnalyticOnNhd ℝ f₆₂ Set.univ) (hf₆₄ : AnalyticOnNhd ℝ f₆₄ Set.univ)
    (hf₆₅ : AnalyticOnNhd ℝ f₆₅ Set.univ) :
    ∀ i j, AnalyticOnNhd ℝ (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ i j) Set.univ :=
  sevenNodePureNonlinearEdges_prop (P := fun g ↦ AnalyticOnNhd ℝ g Set.univ) hf₆₂ hf₆₄ hf₆₅
    fun x _ ↦ ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).analyticAt x).pow 2

private def sevenExc (a b : ℝ) : ExcitationSignal (Fin 7) :=
  fun i _ ↦ if i = 0 then a else if i = 1 then b else 0

private def e₂₀ : {j : Fin 7 // sevenNodeDigraph.Adj j 2} := ⟨0, by decide⟩
private def e₃₀ : {j : Fin 7 // sevenNodeDigraph.Adj j 3} := ⟨0, by decide⟩
private def e₃₁ : {j : Fin 7 // sevenNodeDigraph.Adj j 3} := ⟨1, by decide⟩
private def e₄₁ : {j : Fin 7 // sevenNodeDigraph.Adj j 4} := ⟨1, by decide⟩
private def e₅₃ : {j : Fin 7 // sevenNodeDigraph.Adj j 5} := ⟨3, by decide⟩
private def e₆₂ : {j : Fin 7 // sevenNodeDigraph.Adj j 6} := ⟨2, by decide⟩
private def e₆₄ : {j : Fin 7 // sevenNodeDigraph.Adj j 6} := ⟨4, by decide⟩
private def e₆₅ : {j : Fin 7 // sevenNodeDigraph.Adj j 6} := ⟨5, by decide⟩

private lemma seven_sum2 (g : {j : Fin 7 // sevenNodeDigraph.Adj j 2} → ℝ) : ∑ j, g j = g e₂₀ := by
  rw [show Finset.univ = {e₂₀} by decide, Finset.sum_singleton]
private lemma seven_sum3 (g : {j : Fin 7 // sevenNodeDigraph.Adj j 3} → ℝ) :
    ∑ j, g j = g e₃₀ + g e₃₁ := by
  rw [show Finset.univ = {e₃₀, e₃₁} by decide, Finset.sum_pair (by decide)]
private lemma seven_sum4 (g : {j : Fin 7 // sevenNodeDigraph.Adj j 4} → ℝ) : ∑ j, g j = g e₄₁ := by
  rw [show Finset.univ = {e₄₁} by decide, Finset.sum_singleton]
private lemma seven_sum5 (g : {j : Fin 7 // sevenNodeDigraph.Adj j 5} → ℝ) : ∑ j, g j = g e₅₃ := by
  rw [show Finset.univ = {e₅₃} by decide, Finset.sum_singleton]
private lemma seven_sum6 (g : {j : Fin 7 // sevenNodeDigraph.Adj j 6} → ℝ) :
    ∑ j, g j = g e₆₂ + g e₆₄ + g e₆₅ := by
  rw [show Finset.univ = {e₆₂, e₆₄, e₆₅} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), add_assoc]

private lemma seven_outs (f₆₂ f₆₄ f₆₅ : (Fin 1 → ℝ) → ℝ) (a b : ℝ) :
    let y := nodeOutput isAcyclic_sevenNodeDigraph
      (additiveNodeDynamics (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅))
      (restrictExcitation ({0, 1} : Set (Fin 7)) (sevenExc a b))
    (∀ k, y 0 k = a) ∧ (∀ k, y 1 k = b) ∧ (∀ k, y 2 k = a ^ 2) ∧
    (∀ k, y 3 k = a ^ 2 + b ^ 2) ∧ (∀ k, y 4 k = b ^ 2) ∧
    (∀ k, y 5 k = (a ^ 2 + b ^ 2) ^ 2) := by
  intro y
  have h0 : ∀ k, y 0 k = a := fun k ↦ by
    dsimp only [y]; rw [nodeOutput_eq, additiveNodeDynamics_apply,
      restrictExcitation_of_mem _ (by simp : (0 : Fin 7) ∈ ({0, 1} : Set (Fin 7))),
      show (Finset.univ : Finset {j : Fin 7 // sevenNodeDigraph.Adj j 0}) = ∅ by decide,
      Finset.sum_empty, add_zero]; rfl
  have h1 : ∀ k, y 1 k = b := fun k ↦ by
    dsimp only [y]; rw [nodeOutput_eq, additiveNodeDynamics_apply,
      restrictExcitation_of_mem _ (by simp : (1 : Fin 7) ∈ ({0, 1} : Set (Fin 7))),
      show (Finset.univ : Finset {j : Fin 7 // sevenNodeDigraph.Adj j 1}) = ∅ by decide,
      Finset.sum_empty, add_zero]; rfl
  have h2 : ∀ k, y 2 k = a ^ 2 := fun k ↦ by
    dsimp only [y]; rw [nodeOutput_eq, additiveNodeDynamics_apply,
      restrictExcitation_of_notMem _ (by decide), zero_add, seven_sum2]
    simp only [sevenNodePureNonlinearEdges, e₂₀, show (2 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact congrArg (· ^ 2) (h0 _)
  have h3 : ∀ k, y 3 k = a ^ 2 + b ^ 2 := fun k ↦ by
    dsimp only [y]; rw [nodeOutput_eq, additiveNodeDynamics_apply,
      restrictExcitation_of_notMem _ (by decide), zero_add, seven_sum3]
    simp only [sevenNodePureNonlinearEdges, e₃₀, e₃₁, show (3 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact congrArg₂ (· ^ 2 + · ^ 2) (h0 _) (h1 _)
  have h4 : ∀ k, y 4 k = b ^ 2 := fun k ↦ by
    dsimp only [y]; rw [nodeOutput_eq, additiveNodeDynamics_apply,
      restrictExcitation_of_notMem _ (by decide), zero_add, seven_sum4]
    simp only [sevenNodePureNonlinearEdges, e₄₁, show (4 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact congrArg (· ^ 2) (h1 _)
  have h5 : ∀ k, y 5 k = (a ^ 2 + b ^ 2) ^ 2 := fun k ↦ by
    dsimp only [y]; rw [nodeOutput_eq, additiveNodeDynamics_apply,
      restrictExcitation_of_notMem _ (by decide), zero_add, seven_sum5]
    simp only [sevenNodePureNonlinearEdges, e₅₃, show (5 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact congrArg (· ^ 2) (h3 _)
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private noncomputable def constFin1CLM : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ

private lemma fin1_fn_eq_of_const {f g : (Fin 1 → ℝ) → ℝ}
    (h : ∀ x : ℝ, f (fun _ ↦ x) = g (fun _ ↦ x)) : f = g := funext fun v ↦ by
  rw [show v = fun _ ↦ v 0 from funext fun k ↦ by fin_cases k; rfl]; exact h (v 0)

private lemma analyticOnNhd_diff_fin1 {f g : (Fin 1 → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ f (constFin1CLM t) - g (constFin1CLM t)) Set.univ :=
  (hf.comp (fun t _ ↦ constFin1CLM.analyticAt t) (Set.mapsTo_univ _ _)).sub
    (hg.comp (fun t _ ↦ constFin1CLM.analyticAt t) (Set.mapsTo_univ _ _))

/-- **Example 2 (`\label{ex:counterexample}`, full additive edge identifiability):**
Every edge function of `sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅` is uniquely identified among
pure-nonlinear real-analytic additive edge dynamics on `sevenNodeDigraph` excited at `{0, 1}`. -/
theorem example2_sevenNode_additive_edge_identifiable
    (f₆₂ f₆₄ f₆₅ : (Fin 1 → ℝ) → ℝ)
    (hf₆₂_pure : IsPureNonlinearFn f₆₂) (hf₆₄_pure : IsPureNonlinearFn f₆₄)
    (hf₆₅_pure : IsPureNonlinearFn f₆₅)
    (hf₆₂_an : AnalyticOnNhd ℝ f₆₂ Set.univ) (hf₆₄_an : AnalyticOnNhd ℝ f₆₄ Set.univ)
    (hf₆₅_an : AnalyticOnNhd ℝ f₆₅ Set.univ)
    (F' : AdditiveEdgeDynamics sevenNodeDigraph sevenNodeDelayConfig)
    (hF'_pure : IsPureNonlinearAdditiveDynamics F')
    (hF'_an : ∀ i j, AnalyticOnNhd ℝ (F' i j) Set.univ)
    (hmeas : measuredFunctionSet isAcyclic_sevenNodeDigraph
        (additiveNodeDynamics (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅))
        ({0, 1} : Set (Fin 7)) =
      measuredFunctionSet isAcyclic_sevenNodeDigraph
        (additiveNodeDynamics F') ({0, 1} : Set (Fin 7))) :
    sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ = F' := by
  let F := sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅
  have hF_an := analytic_sevenNodePureNonlinearEdges hf₆₂_an hf₆₄_an hf₆₅_an
  have hzero : ∀ {G' : AdditiveEdgeDynamics sevenNodeDigraph sevenNodeDelayConfig},
      IsPureNonlinearAdditiveDynamics G' → ∀ i j, G' i j (fun _ ↦ 0) = 0 := fun hG i j ↦ by
    rw [isPureNonlinearAdditiveDynamics_def] at hG
    have h := hG i j; rw [isPureNonlinearFn_def] at h; exact h.1
  have hF_pure := isPureNonlinearAdditiveDynamics_sevenNodePureNonlinearEdges
    hf₆₂_pure hf₆₄_pure hf₆₅_pure
  have h20 : F 2 e₂₀ = F' 2 e₂₀ := fin1_fn_eq_of_const fun a ↦ by
    have h := eq_on_range_inNeighborOutputMap isAcyclic_sevenNodeDigraph hmeas 2 (sevenExc a 0) 0
    simp only [additiveNodeDynamics_apply, seven_sum2, inNeighborOutputMap_apply, e₂₀,
      (seven_outs f₆₂ f₆₄ f₆₅ a 0).1] at h; exact h
  have h41 : F 4 e₄₁ = F' 4 e₄₁ := fin1_fn_eq_of_const fun b ↦ by
    have h := eq_on_range_inNeighborOutputMap isAcyclic_sevenNodeDigraph hmeas 4 (sevenExc 0 b) 0
    simp only [additiveNodeDynamics_apply, seven_sum4, inNeighborOutputMap_apply, e₄₁,
      (seven_outs f₆₂ f₆₄ f₆₅ 0 b).2.1] at h; exact h
  have h3_ab : ∀ a b : ℝ,
      F 3 e₃₀ (fun _ ↦ a) + F 3 e₃₁ (fun _ ↦ b) =
        F' 3 e₃₀ (fun _ ↦ a) + F' 3 e₃₁ (fun _ ↦ b) := fun a b ↦ by
    have h := eq_on_range_inNeighborOutputMap isAcyclic_sevenNodeDigraph hmeas 3 (sevenExc a b) 0
    obtain ⟨h0, h1, _⟩ := seven_outs f₆₂ f₆₄ f₆₅ a b
    simp only [additiveNodeDynamics_apply, seven_sum3, inNeighborOutputMap_apply, e₃₀, e₃₁,
      h0, h1] at h; exact h
  have h30 : F 3 e₃₀ = F' 3 e₃₀ := fin1_fn_eq_of_const fun a ↦ by
    have h := h3_ab a 0; dsimp only [F] at h ⊢
    rw [hzero hF_pure 3 e₃₁, hzero hF'_pure 3 e₃₁, add_zero, add_zero] at h; exact h
  have h31 : F 3 e₃₁ = F' 3 e₃₁ := fin1_fn_eq_of_const fun b ↦ by
    have h := h3_ab 0 b; dsimp only [F] at h ⊢
    rw [hzero hF_pure 3 e₃₀, hzero hF'_pure 3 e₃₀, zero_add, zero_add] at h; exact h
  have h53 : F 5 e₅₃ = F' 5 e₅₃ := fin1_fn_eq_of_const fun x ↦ by
    have hev : (fun t : ℝ ↦ F 5 e₅₃ (constFin1CLM t) - F' 5 e₅₃ (constFin1CLM t)) =ᶠ[𝓝 (1 : ℝ)]
        0 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      have h := eq_on_range_inNeighborOutputMap isAcyclic_sevenNodeDigraph hmeas
        5 (sevenExc (Real.sqrt t) 0) 0
      simp only [additiveNodeDynamics_apply, seven_sum5, inNeighborOutputMap_apply, e₅₃,
        (seven_outs f₆₂ f₆₄ f₆₅ (Real.sqrt t) 0).2.2.2.1, Real.sq_sqrt ht.le,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((analyticOnNhd_diff_fin1 (hF_an 5 e₅₃)
      (hF'_an 5 e₅₃)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (1 : ℝ)) hev (Set.mem_univ x))
  have h6_all : F 6 e₆₂ = F' 6 e₆₂ ∧ F 6 e₆₅ = F' 6 e₆₅ ∧ F 6 e₆₄ = F' 6 e₆₄ := by
    obtain ⟨h1, h2, h3⟩ := AnalyticOnNhd.eq_zero_of_quadratic_sum_eq_zero
      (analyticOnNhd_diff_fin1 (hF_an 6 e₆₂) (hF'_an 6 e₆₂))
      (analyticOnNhd_diff_fin1 (hF_an 6 e₆₅) (hF'_an 6 e₆₅))
      (analyticOnNhd_diff_fin1 (hF_an 6 e₆₄) (hF'_an 6 e₆₄))
      (by change sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ 6 e₆₂ (fun _ ↦ 0) -
            F' 6 e₆₂ (fun _ ↦ 0) = 0
          rw [hzero hF_pure 6 e₆₂, hzero hF'_pure 6 e₆₂, sub_self])
      (by change sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ 6 e₆₄ (fun _ ↦ 0) -
            F' 6 e₆₄ (fun _ ↦ 0) = 0
          rw [hzero hF_pure 6 e₆₄, hzero hF'_pure 6 e₆₄, sub_self])
      (fun u₁ u₂ ↦ by
        have h := eq_on_range_inNeighborOutputMap isAcyclic_sevenNodeDigraph hmeas
          6 (sevenExc u₁ u₂) 0
        obtain ⟨_, _, ho2, _, ho4, ho5⟩ := seven_outs f₆₂ f₆₄ f₆₅ u₁ u₂
        simp only [additiveNodeDynamics_apply, seven_sum6, inNeighborOutputMap_apply,
          e₆₂, e₆₄, e₆₅, ho2, ho4, ho5] at h
        change (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ 6 ⟨2, _⟩ (fun _ ↦ u₁ ^ 2) -
            F' 6 ⟨2, _⟩ (fun _ ↦ u₁ ^ 2)) +
          (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ 6 ⟨5, _⟩ (fun _ ↦ (u₁ ^ 2 + u₂ ^ 2) ^ 2) -
            F' 6 ⟨5, _⟩ (fun _ ↦ (u₁ ^ 2 + u₂ ^ 2) ^ 2)) +
          (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅ 6 ⟨4, _⟩ (fun _ ↦ u₂ ^ 2) -
            F' 6 ⟨4, _⟩ (fun _ ↦ u₂ ^ 2)) = 0
        linarith)
    exact ⟨fin1_fn_eq_of_const fun x ↦ sub_eq_zero.mp (congrFun h1 x),
      fin1_fn_eq_of_const fun x ↦ sub_eq_zero.mp (congrFun h2 x),
      fin1_fn_eq_of_const fun x ↦ sub_eq_zero.mp (congrFun h3 x)⟩
  funext i ⟨j, hj⟩
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact h20 | exact h30 | exact h31 | exact h41 | exact h53 |
      exact h6_all.1 | exact h6_all.2.2 | exact h6_all.2.1

/-- **Example 2 (`\label{ex:counterexample}`, network identifiability in the pure-nonlinear
analytic additive class):**
The 7-node DAG with only `{0, 1}` excited is network-identifiable at
`additiveNodeDynamics (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅)` within pure-nonlinear
real-analytic additive dynamics. -/
theorem example2_sevenNode_additive_identifiable_network
    (f₆₂ f₆₄ f₆₅ : (Fin 1 → ℝ) → ℝ)
    (hf₆₂_pure : IsPureNonlinearFn f₆₂) (hf₆₄_pure : IsPureNonlinearFn f₆₄)
    (hf₆₅_pure : IsPureNonlinearFn f₆₅)
    (hf₆₂_an : AnalyticOnNhd ℝ f₆₂ Set.univ) (hf₆₄_an : AnalyticOnNhd ℝ f₆₄ Set.univ)
    (hf₆₅_an : AnalyticOnNhd ℝ f₆₅ Set.univ) :
    IsIdentifiableNetworkAt isAcyclic_sevenNodeDigraph
      {Ψ | ∃ F', IsPureNonlinearAdditiveDynamics F' ∧
        (∀ i j, AnalyticOnNhd ℝ (F' i j) Set.univ) ∧ Ψ = additiveNodeDynamics F'}
      ({0, 1} : Set (Fin 7))
      (additiveNodeDynamics (sevenNodePureNonlinearEdges f₆₂ f₆₄ f₆₅)) := by
  rw [isIdentifiableNetworkAt_def]
  rintro Ψ ⟨F', hF'_pure, hF'_an, rfl⟩ hmeas
  rw [example2_sevenNode_additive_edge_identifiable f₆₂ f₆₄ f₆₅ hf₆₂_pure hf₆₄_pure hf₆₅_pure
    hf₆₂_an hf₆₄_an hf₆₅_an F' hF'_pure hF'_an hmeas]

/-- Concrete non-vacuity witness for Example 2 (`f_{i, j}(x) = x₀²` on all edges of
`sevenNodeDigraph`). -/
theorem example2_sevenNode_witness :
    ∃ F : AdditiveEdgeDynamics sevenNodeDigraph sevenNodeDelayConfig,
      IsPureNonlinearAdditiveDynamics F ∧
      (∀ i j, AnalyticOnNhd ℝ (F i j) Set.univ) ∧
      IsValidEdgeDependence (additiveNodeDynamics F) ∧
      IsIdentifiableNetworkAt isAcyclic_sevenNodeDigraph
        {Ψ | ∃ F', IsPureNonlinearAdditiveDynamics F' ∧
          (∀ i j, AnalyticOnNhd ℝ (F' i j) Set.univ) ∧ Ψ = additiveNodeDynamics F'}
        ({0, 1} : Set (Fin 7)) (additiveNodeDynamics F) ∧
      ¬ HasVertexDisjointPathsToInNeighbors sevenNodeDigraph {0, 1} 6 := by
  let sq0 : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
  have hsq_pure : IsPureNonlinearFn sq0 := by
    rw [isPureNonlinearFn_def]
    refine ⟨by norm_num [sq0], ?_⟩
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
    have hfd := (p0.hasFDerivAt (x := (0 : Fin 1 → ℝ))).pow 2
    change fderiv ℝ (fun x : Fin 1 → ℝ ↦ (p0 x) ^ 2) 0 = 0
    rw [hfd.fderiv]
    simp [p0]
  have hsq_an : AnalyticOnNhd ℝ sq0 Set.univ := fun x _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).analyticAt x).pow 2
  let F := sevenNodePureNonlinearEdges sq0 sq0 sq0
  refine ⟨F,
    isPureNonlinearAdditiveDynamics_sevenNodePureNonlinearEdges hsq_pure hsq_pure hsq_pure,
    analytic_sevenNodePureNonlinearEdges hsq_an hsq_an hsq_an,
    ?_,
    example2_sevenNode_additive_identifiable_network sq0 sq0 sq0
      hsq_pure hsq_pure hsq_pure hsq_an hsq_an hsq_an,
    no_disjoint_paths_sevenNode⟩
  rw [isValidEdgeDependence_def]
  intro i j hji
  let p0 : Fin (sevenNodeDelayConfig.maxDelay i j + 1) := ⟨0, Nat.zero_lt_one⟩
  let x₀ : NodeInputSpace sevenNodeDigraph sevenNodeDelayConfig i := fun _ ↦ 1
  refine ⟨p0, x₀, ?_⟩
  have hF_apply : ∀ (j' : {j' : Fin 7 // sevenNodeDigraph.Adj j' i})
      (x : NodeInputSpace sevenNodeDigraph sevenNodeDelayConfig i),
      F i j' (fun ℓ ↦ x ⟨j', ℓ⟩) = (x ⟨j', ⟨0, Nat.zero_lt_one⟩⟩) ^ 2 := by
    intro j' x
    dsimp only [F, sevenNodePureNonlinearEdges, sq0]
    by_cases hi : i = 6
    · simp only [hi, ↓reduceIte]
      by_cases h2 : j'.1 = 2
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, ↓reduceIte]
        by_cases h4 : j'.1 = 4 <;> simp only [h4, ↓reduceIte] <;> rfl
    · simp only [hi, ↓reduceIte]; rfl
  let proj : {j' : Fin 7 // sevenNodeDigraph.Adj j' i} →
      (NodeInputSpace sevenNodeDigraph sevenNodeDelayConfig i →L[ℝ] ℝ) := fun j' ↦
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : NodeInputIdx sevenNodeDigraph sevenNodeDelayConfig i ↦ ℝ)
      ⟨j', ⟨0, Nat.zero_lt_one⟩⟩
  have hadd_eq : (fun x : NodeInputSpace sevenNodeDigraph sevenNodeDelayConfig i ↦
        ∑ j' : {j' : Fin 7 // sevenNodeDigraph.Adj j' i}, (proj j' x) ^ 2) =
      additiveNodeDynamics F i := by
    funext x
    rw [additiveNodeDynamics_apply]
    exact Finset.sum_congr rfl fun j' _ ↦ (hF_apply j' x).symm
  have hfd := HasFDerivAt.fun_sum (u := Finset.univ)
    fun j' (_ : j' ∈ Finset.univ) ↦ (proj j').hasFDerivAt (x := x₀) |>.pow 2
  rw [hadd_eq] at hfd
  rw [hfd.fderiv, sum_apply]
  let j₀ : {j' : Fin 7 // sevenNodeDigraph.Adj j' i} := ⟨j, hji⟩
  rw [Finset.sum_eq_single j₀]
  · dsimp only [proj, x₀, p0, j₀]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul]
    norm_num
  · intro j' _ hj'
    have hne : (⟨j', ⟨0, Nat.zero_lt_one⟩⟩ :
        NodeInputIdx sevenNodeDigraph sevenNodeDelayConfig i) ≠ ⟨⟨j, hji⟩, p0⟩ := by
      intro heq
      exact hj' (Sigma.ext_iff.mp heq).1
    dsimp only [proj, p0]
    dsimp only [p0] at hne
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hne,
      smul_eq_mul, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

end Example2

end Papers.arxiv_2510_20537
