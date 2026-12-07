module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2106_11505.Defs
public import Papers.arxiv_2106_11505.PopulationProtocols
public import Papers.arxiv_2106_11505.SemilinearExtraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Computational Power of Memory Systems (Theorem 2, Part 2)

This module formalizes Part 2 of Theorem 2 (`main.tex:583–603`), which concerns the exact
relationship between predicates stably computable by anonymous (uniform) memory systems and
predicates stably computable by population protocols (equivalently, semilinear sets).

## Main results

- `uniformMemorySystem_computesPredicate_imp_isSemilinearSet` and
  `uniformMemorySystem_computesPredicate_imp_computableByPopulationProtocol`: every predicate stably
  computable by a `UniformMemorySystem` (`main.tex:529–577`) is semilinear and therefore computable
  by a population protocol (proved via `isSemilinearSet_of_massConserving`).
- `uniformMemorySystem_signalStable_add` and `uniformMemorySystem_computesPredicate_add_closed`:
  **Additivity Obstruction Theorem** — because signal-indexed update rules `σ : Γ → Q × Q`
  (`main.tex:246–253`) specify at most one state transition `(q, q')` per signal `γ` and
  acceptance requires monochromatic signal stability, both the accepting and rejecting sets of a
  `UniformMemorySystem` above `max 3 U.maxRuleSize` are closed under vector addition!
- `not_exists_uniformMemorySystem_geTwo`, `not_exists_uniformMemorySystem_even`, and
  `theorem2_part2_literal_converse_false`: **Refutation** of the literal converse claimed
  in `main.tex:585–588` (no `UniformMemorySystem` over `Fin 2` can compute `{x | 2 ≤ x 0}` or
  `{x | Even (x 0)}`, even though both are stably computable by population protocols).
- `exists_uniformMemorySystem_computes_nonempty`: unconditional non-vacuity witness showing that
  `UniformMemorySystem.ComputesPredicate` is inhabited on a non-degenerate 2-state system
  computing `{x : Fin 2 → ℕ | 1 ≤ x 1}`.
- `StateBasedMemorySystem` and `computableByStateBasedMemorySystem_iff_isSemilinearSet`:
  **Sharp repair** addressing the paper's own parenthetical remark (`main.tex:600–602`) by allowing
  finite-neighbourhood state-based rules and an external output function `Q → Bool`, which yields
  exact equivalence with `ComputableByPopulationProtocol` and `IsSemilinearSet`.
-/

public section

namespace Papers.arxiv_2106_11505

/-! ### Forward inclusion: `UniformMemorySystem` computes only semilinear predicates -/

section ForwardInclusion

variable {Γ Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]

/-- **Theorem 2, Part 2 (`⊆`, `main.tex:585–597`)**: Every predicate `P ⊆ (Γ → ℕ)` stably computed
by a uniform memory system `U` with distinct output signals `γ₀ ≠ γ₁` is semilinear. -/
theorem uniformMemorySystem_computesPredicate_imp_isSemilinearSet
    (U : UniformMemorySystem Γ Q) {γ₀ γ₁ : Γ} {P : Set (Γ → ℕ)}
    (h : U.ComputesPredicate γ₀ γ₁ P) : IsSemilinearSet P := by
  let S : MassConservingSystem Q :=
    { step := U.Step
      step_sum_eq := fun hs ↦ U.step_sum_eq hs
      step_add_right := fun hs d ↦ U.step_add_right hs d }
  let init : (Γ → ℕ) →+ (Q → ℕ) :=
    { toFun := U.initConfig
      map_zero' := U.initConfig_zero
      map_add' := U.initConfig_add }
  refine isSemilinearSet_of_massConserving S init U.sum_initConfig
    (P_true := U.IsSignalMonochromatic γ₁)
    (P_false := U.IsSignalMonochromatic γ₀)
    (fun c c' hle hc q hq ↦ hc q (lt_of_lt_of_le hq (hle q)))
    (fun c c' hle hc q hq ↦ hc q (lt_of_lt_of_le hq (hle q)))
    (T := max 3 U.maxRuleSize) ?_ h.2
  intro c hcT ⟨h1, h0⟩
  have hpos : 0 < ∑ q : Q, c q := lt_of_lt_of_le (by decide) (le_trans (le_max_left _ _) hcT)
  have hex : ∃ q : Q, 0 < c q := by
    by_contra hn; push Not at hn
    have : ∑ q : Q, c q = 0 := Finset.sum_eq_zero fun q _ ↦ Nat.le_zero.mp (hn q)
    omega
  obtain ⟨q, hq⟩ := hex
  exact h.1 ((h0 q hq).symm.trans (h1 q hq))

/-- **Theorem 2, Part 2 (`⊆`, `main.tex:585–598`)**: Every predicate stably computed by a uniform
memory system is stably computable by a population protocol. -/
theorem uniformMemorySystem_computesPredicate_imp_computableByPopulationProtocol
    (U : UniformMemorySystem Γ Q) {γ₀ γ₁ : Γ} {P : Set (Γ → ℕ)}
    (h : U.ComputesPredicate γ₀ γ₁ P) : ComputableByPopulationProtocol P :=
  isSemilinearSet_imp_computableByPopulationProtocol
    (uniformMemorySystem_computesPredicate_imp_isSemilinearSet U h)

end ForwardInclusion

/-! ### Additivity Obstruction Theorem and Refutation of the Literal Converse -/

section AdditivityObstruction

variable {Γ Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]

/-- Single-agent transition `q → q'` induced by a pure-`γ` rule in `U.rules`. -/
private def PureEdge (U : UniformMemorySystem Γ Q) (γ : Γ) (q q' : Q) : Prop :=
  ∃ r ∈ U.rules, (∀ γ' : Γ, γ' ≠ γ → r.1 γ' = 0) ∧ 0 < r.1 γ ∧ r.2 γ = (q, q')

/-- A state `q` is `γ`-safe if every state reachable from `q` via pure-`γ` single-agent transitions
still emits signal `γ`. -/
private def Safe (U : UniformMemorySystem Γ Q) (γ : Γ) (q : Q) : Prop :=
  ∀ q' : Q, Relation.ReflTransGen (PureEdge U γ) q q' → U.signal q' = γ

omit [DecidableEq Q] in
/-- Any total count `k ≤ ∑ q, d q` can be realized by a sub-multiset `b ≤ d`. -/
private theorem exists_submultiset_of_sum_le (d : Q → ℕ) :
    ∀ k : ℕ, k ≤ ∑ q : Q, d q → ∃ b : Q → ℕ, b ≤ d ∧ ∑ q : Q, b q = k := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, fun _ ↦ Nat.zero_le _, by simp⟩
  | succ k ih =>
    intro hle
    obtain ⟨b, hbd, hsum⟩ := ih (Nat.le_of_succ_le hle)
    have hex : ∃ q : Q, b q < d q := by
      by_contra hn; push Not at hn
      have : ∑ q : Q, d q ≤ ∑ q : Q, b q := Finset.sum_le_sum fun q _ ↦ hn q
      omega
    obtain ⟨q₀, hq₀⟩ := hex
    refine ⟨b + Pi.single q₀ 1, fun q ↦ ?_, ?_⟩
    · by_cases hq : q = q₀
      · subst hq; simp; omega
      · simp [Pi.single_eq_of_ne hq, hbd q]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte]
      omega

omit [DecidableEq Q] in
/-- Given `0 < d q₁` and `1 ≤ m ≤ ∑ q, d q`, there is a sub-multiset `a ≤ d` of total size `m`
containing at least one agent in state `q₁`. -/
private theorem exists_submultiset_with_mem (d : Q → ℕ) (q₁ : Q) (hq₁ : 0 < d q₁)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ ∑ q : Q, d q) :
    ∃ a : Q → ℕ, a ≤ d ∧ 0 < a q₁ ∧ ∑ q : Q, a q = m := by
  classical
  let d' : Q → ℕ := fun q ↦ if q = q₁ then d q - 1 else d q
  have hd'_add : d' + Pi.single q₁ 1 = d := by
    funext q
    by_cases hq : q = q₁
    · subst hq; simp only [d', Pi.add_apply, ↓reduceIte, Pi.single_eq_same]; omega
    · simp only [d', Pi.add_apply, hq, ↓reduceIte, Pi.single_eq_of_ne hq, add_zero]
  have hd'_sum : ∑ q : Q, d' q = (∑ q : Q, d q) - 1 := by
    have h := congrArg (fun f : Q → ℕ ↦ ∑ q : Q, f q) hd'_add
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte] at h
    omega
  obtain ⟨b, hbd', hbsum⟩ := exists_submultiset_of_sum_le d' (m - 1) (by omega)
  refine ⟨b + Pi.single q₁ 1, fun q ↦ ?_, ?_, ?_⟩
  · have h1 : b q ≤ d' q := hbd' q
    have h2 : d' q + Pi.single (M := fun _ : Q ↦ ℕ) q₁ 1 q = d q := by
      simpa only [Pi.add_apply] using congrFun hd'_add q
    simp only [Pi.add_apply]
    omega
  · simp
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    omega

/-- **Necessity (`Safe` characterization)**: in any `γ`-stable configuration `c` of total size
`≥ U.maxRuleSize`, every occupied state `q` is `γ`-safe. -/
private theorem safe_of_isSignalStable (U : UniformMemorySystem Γ Q) {γ : Γ} {c : Q → ℕ}
    (hc : U.IsSignalStable γ c) (hsz : U.maxRuleSize ≤ ∑ q : Q, c q) :
    ∀ q : Q, 0 < c q → Safe U γ q := by
  intro q hq q' hpath
  suffices hreach : ∃ d : Q → ℕ, U.Reach c d ∧ 0 < d q' by
    obtain ⟨d, hrd, hq'⟩ := hreach
    exact hc d hrd q' hq'
  induction hpath with
  | refl => exact ⟨c, Relation.ReflTransGen.refl, hq⟩
  | @tail q₁ q₂ _ hedge ih =>
    obtain ⟨d, hrcd, hq1⟩ := ih
    rcases hedge with ⟨r, hr, hr_pure, hr_pos, hr_pair⟩
    have hd_mono : U.IsSignalMonochromatic γ d := hc d hrcd
    have hsum_d : ∑ q : Q, d q = ∑ q : Q, c q := U.reach_sum_eq hrcd
    have hr_sum : ∑ γ' : Γ, r.1 γ' = r.1 γ := by
      rw [Finset.sum_eq_single γ]
      · intro γ' _ hne; exact hr_pure γ' hne
      · intro h; exact absurd (Finset.mem_univ γ) h
    have hr_le : r.1 γ ≤ ∑ q : Q, d q := by
      rw [← hr_sum, hsum_d]
      exact le_trans (U.rule_size_le_maxRuleSize hr) hsz
    obtain ⟨a, had, haq1, hasum⟩ := exists_submultiset_with_mem d q₁ hq1 hr_pos hr_le
    have ha_mono : U.IsSignalMonochromatic γ a :=
      fun x hx ↦ hd_mono x (lt_of_lt_of_le hx (had x))
    have hdist : U.multisetSignalDist a = r.1 :=
      U.multisetSignalDist_of_monochromatic ha_mono hr_pure hasum
    let d' : Q → ℕ := fun x ↦ d x - a x + U.updateMultiset r.2 a x
    have hd'_eq : d' + a = d + U.updateMultiset r.2 a := by
      funext x
      have hx : a x ≤ d x := had x
      simp only [d', Pi.add_apply]
      omega
    have hst : U.Step d d' := ⟨r, hr, a, had, hdist, hd'_eq⟩
    have hq1_sig : U.signal q₁ = γ := hd_mono q₁ hq1
    have hupd_pos : 0 < U.updateMultiset r.2 a q₂ :=
      lt_of_lt_of_le haq1 (U.updateMultiset_single_le r.2 a (by simp [hq1_sig, hr_pair]))
    refine ⟨d', Relation.ReflTransGen.tail hrcd hst, ?_⟩
    simp only [d']
    omega

/-- **Sufficiency (`Safe` invariance)**: if every occupied state of `d` is `γ`-safe, then every
one-step successor `d'` also has all occupied states `γ`-safe. -/
private theorem safe_preserved_by_step (U : UniformMemorySystem Γ Q) {γ : Γ} {d d' : Q → ℕ}
    (hsafe : ∀ q : Q, 0 < d q → Safe U γ q) (hst : U.Step d d') :
    ∀ q' : Q, 0 < d' q' → Safe U γ q' := by
  have hd_mono : U.IsSignalMonochromatic γ d :=
    fun q hq ↦ hsafe q hq q Relation.ReflTransGen.refl
  rcases hst with ⟨r, hr, a, had, hdist, heq⟩
  have hr_pure : ∀ γ' : Γ, γ' ≠ γ → r.1 γ' = 0 := by
    intro γ' hne
    rw [← hdist]
    exact U.multisetSignalDist_eq_zero_of_monochromatic
      (fun q hq ↦ hd_mono q (lt_of_lt_of_le hq (had q))) hne
  have hr_pos : 0 < r.1 γ := by
    have hsum := U.rules_pos r hr
    have hEq : ∑ γ' : Γ, r.1 γ' = r.1 γ := by
      rw [Finset.sum_eq_single γ]
      · intro γ' _ hne; exact hr_pure γ' hne
      · intro h; exact absurd (Finset.mem_univ γ) h
    omega
  intro q' hq'
  by_cases hdq' : 0 < d q'
  · exact hsafe q' hdq'
  · have hupd_pos : 0 < U.updateMultiset r.2 a q' := by
      have h := congrFun heq q'
      simp only [Pi.add_apply] at h
      omega
    obtain ⟨q, haq, hcond⟩ := U.exists_preimage_of_updateMultiset_pos r.2 a hupd_pos
    have hdq : 0 < d q := lt_of_lt_of_le haq (had q)
    have hq_safe : Safe U γ q := hsafe q hdq
    have hq_sig : U.signal q = γ := hd_mono q hdq
    rw [hq_sig] at hcond
    by_cases hmatch : (r.2 γ).1 = q
    · simp only [hmatch, ↓reduceIte] at hcond
      have hr_pair : r.2 γ = (q, q') := Prod.ext hmatch hcond
      have hedge : PureEdge U γ q q' := ⟨r, hr, hr_pure, hr_pos, hr_pair⟩
      intro q'' hpath
      exact hq_safe q'' (Relation.ReflTransGen.head hedge hpath)
    · simp only [hmatch, ↓reduceIte] at hcond
      subst hcond
      exact hq_safe

/-- If every occupied state in `c` is `γ`-safe, then `c` is `γ`-stable. -/
private theorem isSignalStable_of_safe (U : UniformMemorySystem Γ Q) {γ : Γ} {c : Q → ℕ}
    (hsafe : ∀ q : Q, 0 < c q → Safe U γ q) : U.IsSignalStable γ c := by
  intro d hrd
  suffices h : ∀ q : Q, 0 < d q → Safe U γ q from
    fun q hq ↦ h q hq q Relation.ReflTransGen.refl
  induction hrd with
  | refl => exact hsafe
  | tail _ hst ih => exact safe_preserved_by_step U ih hst

/-- **Stability Additivity**: In any `UniformMemorySystem`, the sum of two `γ`-stable
configurations of size `≥ U.maxRuleSize` is again `γ`-stable. -/
theorem uniformMemorySystem_signalStable_add (U : UniformMemorySystem Γ Q) {γ : Γ}
    {c₁ c₂ : Q → ℕ} (h₁ : U.IsSignalStable γ c₁) (h₂ : U.IsSignalStable γ c₂)
    (hsz₁ : U.maxRuleSize ≤ ∑ q : Q, c₁ q) (hsz₂ : U.maxRuleSize ≤ ∑ q : Q, c₂ q) :
    U.IsSignalStable γ (c₁ + c₂) := by
  have hs₁ := safe_of_isSignalStable U h₁ hsz₁
  have hs₂ := safe_of_isSignalStable U h₂ hsz₂
  refine isSignalStable_of_safe U fun q hq ↦ ?_
  simp only [Pi.add_apply] at hq
  by_cases hq₁ : 0 < c₁ q
  · exact hs₁ q hq₁
  · exact hs₂ q (by omega)

/-- **Additivity Obstruction Theorem**: If a `UniformMemorySystem` stably computes a predicate
`P ⊆ (Γ → ℕ)`, then both `P` and `Pᶜ` are closed under vector addition on inputs of size
`≥ max 3 U.maxRuleSize`. -/
theorem uniformMemorySystem_computesPredicate_add_closed (U : UniformMemorySystem Γ Q)
    {γ₀ γ₁ : Γ} {P : Set (Γ → ℕ)} (h : U.ComputesPredicate γ₀ γ₁ P)
    {x y : Γ → ℕ} (hx : max 3 U.maxRuleSize ≤ ∑ γ : Γ, x γ)
    (hy : max 3 U.maxRuleSize ≤ ∑ γ : Γ, y γ) :
    (x ∈ P → y ∈ P → x + y ∈ P) ∧ (x ∉ P → y ∉ P → x + y ∉ P) := by
  have hxy : max 3 U.maxRuleSize ≤ ∑ γ : Γ, (x + y) γ := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega
  have hcontra : ∀ (γ_a γ_b : Γ), γ_a ≠ γ_b →
      U.StablyOutputsFrom (U.initConfig x) γ_a →
      U.StablyOutputsFrom (U.initConfig y) γ_a →
      ¬ U.StablyOutputsFrom (U.initConfig (x + y)) γ_b := by
    intro γ_a γ_b hne hox hoy hoxy
    obtain ⟨cx, hrcx, hstx⟩ := hox (U.initConfig x) Relation.ReflTransGen.refl
    obtain ⟨cy, hrcy, hsty⟩ := hoy (U.initConfig y) Relation.ReflTransGen.refl
    have hszx : U.maxRuleSize ≤ ∑ q : Q, cx q := by
      rw [U.reach_sum_eq hrcx, U.sum_initConfig]
      exact le_trans (le_max_right _ _) hx
    have hszy : U.maxRuleSize ≤ ∑ q : Q, cy q := by
      rw [U.reach_sum_eq hrcy, U.sum_initConfig]
      exact le_trans (le_max_right _ _) hy
    have hst_sum : U.IsSignalStable γ_a (cx + cy) :=
      uniformMemorySystem_signalStable_add U hstx hsty hszx hszy
    have hreach_sum : U.Reach (U.initConfig (x + y)) (cx + cy) := by
      rw [U.initConfig_add]
      exact U.reach_add hrcx hrcy
    obtain ⟨d, hrd, hstd⟩ := hoxy (cx + cy) hreach_sum
    have hd_a : U.IsSignalMonochromatic γ_a d := hst_sum d hrd
    have hd_b : U.IsSignalMonochromatic γ_b d := hstd d Relation.ReflTransGen.refl
    have hsum_d : 0 < ∑ q : Q, d q := by
      rw [U.reach_sum_eq (Relation.ReflTransGen.trans hreach_sum hrd), U.sum_initConfig]
      exact lt_of_lt_of_le (by decide) (le_trans (le_max_left _ _) hxy)
    have hex : ∃ q : Q, 0 < d q := by
      by_contra hn; push Not at hn
      have : ∑ q : Q, d q = 0 := Finset.sum_eq_zero fun q _ ↦ Nat.le_zero.mp (hn q)
      omega
    obtain ⟨q, hq⟩ := hex
    exact hne ((hd_a q hq).symm.trans (hd_b q hq))
  constructor
  · intro hxP hyP
    by_contra hxyNP
    exact hcontra γ₁ γ₀ h.1.symm ((h.2 x hx).1 hxP) ((h.2 y hy).1 hyP) ((h.2 (x + y) hxy).2 hxyNP)
  · intro hxNP hyNP hxyP
    exact hcontra γ₀ γ₁ h.1 ((h.2 x hx).2 hxNP) ((h.2 y hy).2 hyNP) ((h.2 (x + y) hxy).1 hxyP)

end AdditivityObstruction

section Theorem2Refutation

/-- No `UniformMemorySystem` over `Fin 2` can stably compute `{ x | 2 ≤ x 0 }`. -/
theorem not_exists_uniformMemorySystem_geTwo {Q : Type*} [Fintype Q] [DecidableEq Q]
    (U : UniformMemorySystem (Fin 2) Q) (γ₀ γ₁ : Fin 2) :
    ¬ U.ComputesPredicate γ₀ γ₁ { x : Fin 2 → ℕ | 2 ≤ x 0 } := by
  intro h
  let M := max 3 U.maxRuleSize
  let x : Fin 2 → ℕ := ![1, M]
  have hx_sz : max 3 U.maxRuleSize ≤ ∑ γ : Fin 2, x γ := by
    simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, M]
    omega
  have hx_not : x ∉ { y : Fin 2 → ℕ | 2 ≤ y 0 } := by
    simp [x]
  have hxx_in : x + x ∈ { y : Fin 2 → ℕ | 2 ≤ y 0 } := by
    simp [x]
  exact (uniformMemorySystem_computesPredicate_add_closed U h hx_sz hx_sz).2 hx_not hx_not hxx_in

/-- No `UniformMemorySystem` over `Fin 2` can stably compute `{ x | Even (x 0) }`. -/
theorem not_exists_uniformMemorySystem_even {Q : Type*} [Fintype Q] [DecidableEq Q]
    (U : UniformMemorySystem (Fin 2) Q) (γ₀ γ₁ : Fin 2) :
    ¬ U.ComputesPredicate γ₀ γ₁ { x : Fin 2 → ℕ | Even (x 0) } := by
  intro h
  let M := max 3 U.maxRuleSize
  let x : Fin 2 → ℕ := ![1, M]
  have hx_sz : max 3 U.maxRuleSize ≤ ∑ γ : Fin 2, x γ := by
    simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, M]
    omega
  have hx_not : x ∉ { y : Fin 2 → ℕ | Even (y 0) } := by
    simp [x]
  have hxx_in : x + x ∈ { y : Fin 2 → ℕ | Even (y 0) } := by
    simp [x]
  exact (uniformMemorySystem_computesPredicate_add_closed U h hx_sz hx_sz).2 hx_not hx_not hxx_in

/-- **Refutation of Theorem 2, Part 2 Literal Converse (`main.tex:585–588`)**: There exists a
semilinear predicate `P ⊆ (Fin 2 → ℕ)` (namely `{ x | 2 ≤ x 0 }`) that is stably computable by a
population protocol yet is NOT stably computable by any `UniformMemorySystem (Fin 2) Q`. -/
theorem theorem2_part2_literal_converse_false.{u} :
    ∃ P : Set (Fin 2 → ℕ), ComputableByPopulationProtocol P ∧
      ∀ (Q : Type u) [Fintype Q] [DecidableEq Q]
        (U : UniformMemorySystem (Fin 2) Q) (γ₀ γ₁ : Fin 2),
        ¬ U.ComputesPredicate γ₀ γ₁ P :=
  ⟨{ x : Fin 2 → ℕ | 2 ≤ x 0 }, computableByPopulationProtocol_geTwo,
   fun _ _ _ U γ₀ γ₁ ↦ not_exists_uniformMemorySystem_geTwo U γ₀ γ₁⟩

/-- **Non-vacuity witness for `UniformMemorySystem.ComputesPredicate`**: The concrete 2-state
epidemic-spread `UniformMemorySystem (Fin 2) (Fin 2)` (single pairwise rule turning `0` into `1`
whenever a `0`-agent and `1`-agent meet) stably computes `{ x : Fin 2 → ℕ | 1 ≤ x 1 }` with
output signals `γ₀ = 0, γ₁ = 1`. -/
theorem exists_uniformMemorySystem_computes_nonempty :
    ∃ (U : UniformMemorySystem (Fin 2) (Fin 2)) (γ₀ γ₁ : Fin 2),
      U.ComputesPredicate γ₀ γ₁ { x : Fin 2 → ℕ | 1 ≤ x 1 } := by
  let r0 : (Fin 2 → ℕ) × StateChange (Fin 2) (Fin 2) :=
    (![1, 1], fun γ ↦ if γ = 0 then (0, 1) else (1, 1))
  let U : UniformMemorySystem (Fin 2) (Fin 2) :=
    { signal := id
      initState := id
      signal_initState := fun _ ↦ rfl
      rules := {r0}
      rules_pos := fun r hr ↦ by
        rw [Finset.mem_singleton.mp hr]
        simp [r0, Fin.sum_univ_two] }
  have hsig : U.signal = id := rfl
  have hinit : U.initState = id := rfl
  have hinit_eq : ∀ x : Fin 2 → ℕ, U.initConfig x = x :=
    U.initConfig_eq_self_of_initState_eq_id hinit
  have hdist_eq : ∀ a : Fin 2 → ℕ, U.multisetSignalDist a = a :=
    U.multisetSignalDist_eq_self_of_signal_eq_id hsig
  have hupd_r0 : ∀ a : Fin 2 → ℕ, U.updateMultiset r0.2 a = ![0, a 0 + a 1] := by
    intro a; funext q
    fin_cases q
    · exact U.updateMultiset_eq_zero_of_forall_ne r0.2 a 0 fun x ↦ by
        fin_cases x <;> simp [hsig, r0]
    · change U.updateMultiset r0.2 a 1 = a 0 + a 1
      rw [U.updateMultiset_eq_sum_of_forall_eq r0.2 a 1
        (fun x ↦ by fin_cases x <;> simp [hsig, r0]), Fin.sum_univ_two]
  have hstep_char : ∀ c c' : Fin 2 → ℕ, U.Step c c' ↔
      1 ≤ c 0 ∧ 1 ≤ c 1 ∧ c' 0 = c 0 - 1 ∧ c' 1 = c 1 + 1 := by
    intro c c'
    constructor
    · rintro ⟨r, hr, a, hac, hdist, heq⟩
      rw [Finset.mem_singleton.mp hr] at hdist heq
      rw [hdist_eq] at hdist
      subst hdist
      rw [hupd_r0] at heq
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have hc0 := hac 0
      have hc1 := hac 1
      simp only [r0, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        at h0 h1 hc0 hc1
      omega
    · rintro ⟨hc0, hc1, h0, h1⟩
      refine ⟨r0, Finset.mem_singleton_self _, ![1, 1], fun q ↦ ?_, hdist_eq _, ?_⟩
      · fin_cases q <;> simp [hc0, hc1]
      · funext q
        rw [hupd_r0]
        fin_cases q <;> simp <;> omega
  have hno_step_0 : ∀ c : Fin 2 → ℕ, c 1 = 0 → U.IsSignalStable 0 c := by
    intro c hc1 d hrd
    have hd1 : d 1 = 0 := by
      induction hrd with
      | refl => exact hc1
      | tail _ hst ih =>
        have := (hstep_char _ _).mp hst
        omega
    intro q hq
    fin_cases q
    · rfl
    · simp only [Fin.mk_one] at hq
      omega
  have hno_step_1 : ∀ c : Fin 2 → ℕ, c 0 = 0 → U.IsSignalStable 1 c := by
    intro c hc0 d hrd
    have hd0 : d 0 = 0 := by
      induction hrd with
      | refl => exact hc0
      | tail _ hst ih =>
        have := (hstep_char _ _).mp hst
        omega
    intro q hq
    fin_cases q
    · simp only [Fin.zero_eta] at hq
      omega
    · rfl
  have hreach_c1_pos : ∀ c d : Fin 2 → ℕ, 1 ≤ c 1 → U.Reach c d → 1 ≤ d 1 := by
    intro c d hc1 hrd
    induction hrd with
    | refl => exact hc1
    | tail _ hst ih =>
      have := (hstep_char _ _).mp hst
      omega
  have hdrive_to_1 : ∀ (k : ℕ) (c : Fin 2 → ℕ), c 0 = k → 1 ≤ c 1 →
      ∃ c' : Fin 2 → ℕ, U.Reach c c' ∧ c' 0 = 0 := by
    intro k
    induction k with
    | zero => intro c hc0 _; exact ⟨c, Relation.ReflTransGen.refl, hc0⟩
    | succ k ih =>
      intro c hc0 hc1
      let c1 : Fin 2 → ℕ := ![k, c 1 + 1]
      have hst : U.Step c c1 :=
        (hstep_char c c1).mpr ⟨by omega, hc1, by simp [c1, hc0], by simp [c1]⟩
      obtain ⟨cf, hrcf, hcf0⟩ := ih c1 rfl (by simp [c1])
      exact ⟨cf, Relation.ReflTransGen.head hst hrcf, hcf0⟩
  refine ⟨U, 0, 1, by decide, fun x _ ↦ ⟨fun hxP c hrc ↦ ?_, fun hxNP c hrc ↦ ?_⟩⟩
  · rw [hinit_eq] at hrc
    have hc1 : 1 ≤ c 1 := hreach_c1_pos x c hxP hrc
    obtain ⟨cf, hrcf, hcf0⟩ := hdrive_to_1 (c 0) c rfl hc1
    exact ⟨cf, hrcf, hno_step_1 cf hcf0⟩
  · rw [hinit_eq] at hrc
    have hx1 : x 1 = 0 := by
      simp only [Set.mem_ofPred_eq] at hxNP
      omega
    have hst0 : U.IsSignalStable 0 x := hno_step_0 x hx1
    have hc1 : c 1 = 0 := by
      by_contra hnz
      have hsig := hst0 c hrc 1 (Nat.pos_of_ne_zero hnz)
      exact absurd hsig (by decide)
    exact ⟨c, Relation.ReflTransGen.refl, hno_step_0 c hc1⟩

end Theorem2Refutation

/-! ### Sharp Repair: State-Based Anonymous Memory Systems ↔ Population Protocols ↔ Semilinear -/

section StateBasedRepair

/-- **Sharp Repair (`main.tex:585–603`)**: An anonymous state-based memory system generalizing both
`UniformMemorySystem` and `PopulationProtocol`: finite state space `Q`, input map `Γ → Q`, external
output map `Q → Bool`, and finite-neighbourhood mass-conserving state-multiset rules
`(a_in, a_out)` of size `≥ 1`. -/
@[ext]
structure StateBasedMemorySystem (Γ Q : Type*)
    [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q] where
  /-- Initial state assigned to each input signal `γ ∈ Γ`. -/
  initState : Γ → Q
  /-- External Boolean output map `Q → Bool` (`main.tex:600–602`). -/
  output : Q → Bool
  /-- Finite-neighbourhood state-based transition rules `(a_in, a_out)`. -/
  rules : (Q → ℕ) → (Q → ℕ) → Prop
  /-- Every transition rule preserves neighbourhood population size. -/
  rules_sum_eq : ∀ {a b : Q → ℕ}, rules a b → ∑ q : Q, b q = ∑ q : Q, a q

namespace StateBasedMemorySystem

variable {Γ Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
  (M : StateBasedMemorySystem Γ Q)

/-- Initial multiset configuration corresponding to an input distribution `x : Γ → ℕ`. -/
@[expose] def initConfig (x : Γ → ℕ) : Q → ℕ :=
  fun q ↦ ∑ γ ∈ Finset.univ.filter fun γ ↦ M.initState γ = q, x γ

/-- `initConfig` as an additive monoid homomorphism `(Γ → ℕ) →+ (Q → ℕ)`. -/
@[expose] def initConfigHom : (Γ → ℕ) →+ (Q → ℕ) where
  toFun := M.initConfig
  map_zero' := by funext q; simp [initConfig]
  map_add' x y := by funext q; simp [initConfig, Finset.sum_add_distrib]

/-- `initConfig` preserves total population size. -/
theorem sum_initConfig (x : Γ → ℕ) : ∑ q : Q, M.initConfig x q = ∑ γ : Γ, x γ := by
  simp only [initConfig]
  exact Finset.sum_fiberwise_of_maps_to (f := x) (g := M.initState) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)

/-- One anonymous state-based interaction step `c → c'`. -/
@[expose] def Step (c c' : Q → ℕ) : Prop :=
  ∃ a b : Q → ℕ, M.rules a b ∧ a ≤ c ∧ c' + a = c + b

/-- Steps preserve total population size. -/
theorem step_sum_eq {c c' : Q → ℕ} (h : M.Step c c') :
    ∑ q : Q, c' q = ∑ q : Q, c q := by
  rcases h with ⟨a, b, hr, _, heq⟩
  have hsum := congrArg (fun f : Q → ℕ ↦ ∑ q : Q, f q) heq
  simp only [Pi.add_apply, Finset.sum_add_distrib, M.rules_sum_eq hr] at hsum
  omega

/-- Steps are monotone under adding spectator agents `d`. -/
theorem step_add_right {c c' : Q → ℕ} (h : M.Step c c') (d : Q → ℕ) :
    M.Step (c + d) (c' + d) := by
  rcases h with ⟨a, b, hr, ha, heq⟩
  refine ⟨a, b, hr, fun q ↦ le_trans (ha q) (Nat.le_add_right _ _), ?_⟩
  funext q
  have hq := congrFun heq q
  simp only [Pi.add_apply] at hq ⊢
  omega

/-- Multi-step reachability in a state-based memory system. -/
@[expose] def Reach (c c' : Q → ℕ) : Prop :=
  Relation.ReflTransGen M.Step c c'

/-- A configuration `c` is output-stable for Boolean value `b`. -/
@[expose] def IsOutputStable (b : Bool) (c : Q → ℕ) : Prop :=
  ∀ c' : Q → ℕ, M.Reach c c' → ∀ q : Q, 0 < c' q → M.output q = b

/-- From `c₀`, every reachable configuration can reach a `b`-output-stable configuration. -/
@[expose] def StablyComputesFrom (c₀ : Q → ℕ) (b : Bool) : Prop :=
  ∀ c : Q → ℕ, M.Reach c₀ c → ∃ c' : Q → ℕ, M.Reach c c' ∧ M.IsOutputStable b c'

end StateBasedMemorySystem

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- A predicate `S ⊆ (Γ → ℕ)` is stably computable by a state-based anonymous memory system. -/
@[expose] def ComputableByStateBasedMemorySystem (S : Set (Γ → ℕ)) : Prop :=
  ∃ (n : ℕ) (M : StateBasedMemorySystem Γ (Fin n)),
    ∀ x : Γ → ℕ, x ≠ 0 →
      (x ∈ S → M.StablyComputesFrom (M.initConfig x) true) ∧
      (x ∉ S → M.StablyComputesFrom (M.initConfig x) false)

/-- **Sharp Repair of Theorem 2, Part 2 (`main.tex:585–603`)**: The class of predicates stably
computable by state-based anonymous memory systems coincides exactly with population-protocol
computable predicates. -/
theorem computableByStateBasedMemorySystem_iff_computableByPopulationProtocol
    {S : Set (Γ → ℕ)} :
    ComputableByStateBasedMemorySystem S ↔ ComputableByPopulationProtocol S := by
  constructor
  · rintro ⟨n, M, hM⟩
    apply isSemilinearSet_imp_computableByPopulationProtocol
    let MS : MassConservingSystem (Fin n) :=
      { step := M.Step
        step_sum_eq := fun hs ↦ M.step_sum_eq hs
        step_add_right := fun hs d ↦ M.step_add_right hs d }
    refine isSemilinearSet_of_massConserving MS M.initConfigHom M.sum_initConfig
      (P_true := fun c ↦ ∀ q : Fin n, 0 < c q → M.output q = true)
      (P_false := fun c ↦ ∀ q : Fin n, 0 < c q → M.output q = false)
      (fun c c' hle hc q hq ↦ hc q (lt_of_lt_of_le hq (hle q)))
      (fun c c' hle hc q hq ↦ hc q (lt_of_lt_of_le hq (hle q)))
      (T := 1) ?_ ?_
    · intro c hc1 ⟨ht, hf⟩
      have hex : ∃ q : Fin n, 0 < c q := by
        by_contra h0; push Not at h0
        have : ∑ q : Fin n, c q = 0 := Finset.sum_eq_zero fun q _ ↦ Nat.le_zero.mp (h0 q)
        omega
      obtain ⟨q, hq⟩ := hex
      have h1 := ht q hq
      have h2 := hf q hq
      rw [h1] at h2; cases h2
    · intro x hx1
      have hxne : x ≠ 0 := by intro h0; subst h0; simp at hx1
      exact hM x hxne
  · rintro ⟨n, P, hP⟩
    let M : StateBasedMemorySystem Γ (Fin n) :=
      { initState := P.input
        output := P.output
        rules := fun a b ↦ ∃ p q p' q' : Fin n,
          P.delta p q p' q' ∧ a = Pi.single p 1 + Pi.single q 1 ∧
          b = Pi.single p' 1 + Pi.single q' 1
        rules_sum_eq := by
          rintro a b ⟨p, q, p', q', _, rfl, rfl⟩
          simp [Finset.sum_add_distrib] }
    have hstep_iff : ∀ c c' : Fin n → ℕ, M.Step c c' ↔ P.Step c c' := by
      intro c c'
      constructor
      · rintro ⟨a, b, ⟨p, q, p', q', hd, rfl, rfl⟩, hle, heq⟩
        exact ⟨p, q, p', q', hd, hle, heq⟩
      · rintro ⟨p, q, p', q', hd, hle, heq⟩
        exact ⟨Pi.single p 1 + Pi.single q 1, Pi.single p' 1 + Pi.single q' 1,
          ⟨p, q, p', q', hd, rfl, rfl⟩, hle, heq⟩
    have hreach_iff : ∀ c c' : Fin n → ℕ, M.Reach c c' ↔ P.Reach c c' := by
      intro c c'
      constructor
      · intro h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih => exact Relation.ReflTransGen.tail ih ((hstep_iff _ _).mp hst)
      · intro h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih => exact Relation.ReflTransGen.tail ih ((hstep_iff _ _).mpr hst)
    refine ⟨n, M, fun x hx ↦ ?_⟩
    have hPx := hP x hx
    constructor
    · intro hxS c hrc
      obtain ⟨c', hrc', hst⟩ := hPx.1 hxS c ((hreach_iff _ _).mp hrc)
      exact ⟨c', (hreach_iff _ _).mpr hrc', fun d hrd ↦ hst d ((hreach_iff _ _).mp hrd)⟩
    · intro hxS c hrc
      obtain ⟨c', hrc', hst⟩ := hPx.2 hxS c ((hreach_iff _ _).mp hrc)
      exact ⟨c', (hreach_iff _ _).mpr hrc', fun d hrd ↦ hst d ((hreach_iff _ _).mp hrd)⟩

/-- **Sharp Repair (Semilinear Equivalence)**: State-based anonymous memory systems compute
precisely the semilinear predicates. -/
theorem computableByStateBasedMemorySystem_iff_isSemilinearSet {S : Set (Γ → ℕ)} :
    ComputableByStateBasedMemorySystem S ↔ IsSemilinearSet S :=
  computableByStateBasedMemorySystem_iff_computableByPopulationProtocol.trans
    computableByPopulationProtocol_iff_isSemilinearSet

end StateBasedRepair

end Papers.arxiv_2106_11505
