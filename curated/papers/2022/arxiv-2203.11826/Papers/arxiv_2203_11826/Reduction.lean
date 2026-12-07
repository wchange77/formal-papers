module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2203_11826.Bisimulation
public import Papers.arxiv_2203_11826.LTL
public import Papers.arxiv_2203_11826.PDS
public import Papers.arxiv_2203_11826.RPDS
public import Papers.arxiv_2203_11826.RegEquiv

import Cslib.Foundations.Data.HasFresh
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# Construction of a Bisimulation-Equivalent PDS and Complexity Bounds

Formalization of Sections 6.3 (*Construction of PDS simulating RPDS*, Proposition 4 /
`prop:bisimP`) and 6.4 (*Time complexity*) of Takata, Senda, and Seki (`arXiv:2203.11826v1`,
`main.tex:1302-1615`).

## Main definitions

* `Papers.arxiv_2203_11826.RPDS.toPDS`: construction of the simulating PDS `P' = (P × Φ_k, Δ')`
  over stack alphabet `Φ_k` (`main.tex:1305-1395`).
* `Papers.arxiv_2203_11826.RA.toNFA`: construction of the simulating NFA `A'` from a `k`-RA `A`
  (`main.tex:1415-1422`).
* `Papers.arxiv_2203_11826.simRel`, `simRelImage`: the functional simulation relation `R`
  (`main.tex:1441-1472`).

## Main results

* `Papers.arxiv_2203_11826.simRel_functional`, `simRel_existsUnique`: `R` is functional and
  total on proper IDs with bottom `(d₀, θ₀)` or empty stack (`main.tex:1458-1466`).
* `Papers.arxiv_2203_11826.simRPDS_isBisimulation`, `simRA_isBisimulation`,
  `simRA_isBisimulationInit`, `simRPDS_bisimEquiv`, `simRA_bisimEquiv`: Proposition 4
  (`prop:bisimP`, `main.tex:1480-1486`).
* `Papers.arxiv_2203_11826.simNFA_isRegularValuation`: the simulating NFA family defines a
  regular valuation (`PDS.IsRegularValuation`) for the simulating PDS.
* `Papers.arxiv_2203_11826.freshRPDS_ltlModelChecking_reduction`: complete correctness of the
  LTL model checking reduction from a fresh `k`-RPDS with regular valuation to the constructed
  PDS and NFAs, including regularity of the target valuation (`main.tex:798-823, 1480-1490`).
* `Papers.arxiv_2203_11826.card_simPDS_states`, `card_simNFA_states`,
  `card_simPDS_rules_le`, `prod_card_simNFA_states_le`: size and complexity bounds of
  Section 6.4 (`main.tex:1591-1604`).
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

/-! ### Simulating PDS and NFA constructions (`main.tex:1305-1429`) -/

/-- Inference rules defining the transition relation `Δ'` of the simulating PDS `P'`
(`main.tex:1360-1395`). -/
inductive RPDS.SimRule {k : ℕ} {P : Type*} (M : RPDS k P) :
    PDSRule (P × RegEquivRel k) (RegEquivRel k) → Prop where
  /-- Simulation of a `skip` rule. -/
  | skip {q q' : P} {φ₁ φ₂ φ₃ : RegEquivRel k}
      (hrule : ⟨q, φ₃, q', .skip⟩ ∈ M.rules)
      (h₁₂ : φ₁.Composable φ₂) (h₂₃ : φ₂.ComposableT φ₃) :
      RPDS.SimRule M ⟨(q, φ₂), φ₁, (q', φ₂.compT φ₃ h₂₃), .skip⟩
  /-- Simulation of a `pop` rule. -/
  | pop {q q' : P} {φ₁ φ₂ φ₃ : RegEquivRel k}
      (hrule : ⟨q, φ₃, q', .pop⟩ ∈ M.rules)
      (h₁₂ : φ₁.Composable φ₂) (h₂₃ : φ₂.ComposableT φ₃) :
      RPDS.SimRule M ⟨(q, φ₂), φ₁,
        (q', φ₁.comp (φ₂.compT φ₃ h₂₃) (RegEquivRel.composable_compT_right h₁₂ h₂₃)), .pop⟩
  /-- Simulation of a `push j` rule. -/
  | push {q q' : P} {φ₁ φ₂ φ₃ : RegEquivRel k} {j : Fin k}
      (hrule : ⟨q, φ₃, q', .push j⟩ ∈ M.rules)
      (h₁₂ : φ₁.Composable φ₂) (h₂₃ : φ₂.ComposableT φ₃) :
      RPDS.SimRule M ⟨(q, φ₂), φ₁, (q', φ₃.eqAt j), .push (φ₂.compT φ₃ h₂₃)⟩

/-- The PDS `P' = (P × Φ_k, Δ')` over stack alphabet `Φ_k` simulating a `k`-RPDS `M`
(`main.tex:1305-1395`). -/
def RPDS.toPDS {k : ℕ} {P : Type*} (M : RPDS k P) :
    PDS (P × RegEquivRel k) (RegEquivRel k) where
  rules := { r | M.SimRule r }

/-- Membership in the rule set of the simulating PDS `M.toPDS`. -/
theorem RPDS.mem_toPDS_rules_iff {k : ℕ} {P : Type*} (M : RPDS k P)
    (r : PDSRule (P × RegEquivRel k) (RegEquivRel k)) :
    r ∈ M.toPDS.rules ↔ M.SimRule r :=
  by rfl

/-- The NFA `A'` over alphabet `Φ_k` simulating a `k`-RA `A` (`main.tex:1415-1422`). -/
def RA.toNFA {k : ℕ} {Q : Type*} (A : RA k Q) :
    NFA (Q × RegEquivRel k) (RegEquivRel k) where
  init := { s | s.1 ∈ A.init }
  accept := { s | (s.1, s.2.lat) ∈ A.accept }
  rules :=
    { r | ∃ (φ₃ : RegEquivRel k) (h₁₂ : r.top.Composable r.src.2) (h₂₃ : r.src.2.ComposableT φ₃),
        ⟨r.src.1, φ₃, r.dst.1⟩ ∈ A.rules ∧
        r.dst.2 = r.top.comp (r.src.2.compT φ₃ h₂₃) (RegEquivRel.composable_compT_right h₁₂ h₂₃) }

/-- The base PDS of `A.toNFA` coincides identically with `A.baseRPDS.toPDS`
(`main.tex:1415-1417`). -/
theorem RA.toNFA_basePDS_eq {k : ℕ} {Q : Type*} (A : RA k Q) :
    A.toNFA.basePDS = A.baseRPDS.toPDS := by
  ext ⟨⟨q, φ₂⟩, φ₁, ⟨q', φ'⟩, com⟩
  rw [A.toNFA.mem_basePDS_rules_iff]
  change (com = .pop ∧ _) ↔ A.baseRPDS.SimRule ⟨(q, φ₂), φ₁, (q', φ'), com⟩
  constructor
  · rintro ⟨rfl, φ₃, h₁₂, h₂₃, hmem, hφ'⟩
    dsimp only at h₁₂ h₂₃ hmem hφ'
    rw [hφ']
    exact RPDS.SimRule.pop (M := A.baseRPDS) ((A.mem_baseRPDS_rules_iff _).mpr ⟨rfl, hmem⟩) h₁₂ h₂₃
  · intro h
    cases h with
    | skip hrule =>
      have hpop := ((A.mem_baseRPDS_rules_iff _).mp hrule).1
      cases hpop
    | push hrule =>
      have hpop := ((A.mem_baseRPDS_rules_iff _).mp hrule).1
      cases hpop
    | pop hrule h₁₂ h₂₃ =>
      exact ⟨rfl, _, h₁₂, h₂₃, ((A.mem_baseRPDS_rules_iff _).mp hrule).2, rfl⟩

/-! ### The simulation relation `R` (`main.tex:1441-1472`) -/

/-- Recursive formulation of the relation condition `∀ i ∈ [n], (θ_{i-1}, d_{i-1}, θ_i) ⊨ φ_i`
between an RPDS assignment/stack pair `(θ, u)` and a PDS state-relation/stack pair `(φ, v)`
anchored at the starting stack bottom `(d₀, θ₀)` (`main.tex:1443-1456`). -/
inductive StackRel {k : ℕ} {D : Type*} (d₀ : D) (θ₀ : Assignment k D) :
    Assignment k D → List (D × Assignment k D) → RegEquivRel k → List (RegEquivRel k) → Prop where
  /-- Empty stack (`n = 1`): `(θ₀, d₀, θ₁) ⊨ φ₁`. -/
  | nil {θ : Assignment k D} {φ : RegEquivRel k} :
      φ.Satisfies θ₀ d₀ θ →
      StackRel d₀ θ₀ θ [] φ []
  /-- Nonempty stack: `(θ_{n-1}, d_{n-1}, θ_n) ⊨ φ_n` and the tail matches recursively. -/
  | cons {θ θ_prev : Assignment k D} {d : D} {u : List (D × Assignment k D)}
      {φ φ_prev : RegEquivRel k} {v : List (RegEquivRel k)} :
      φ.Satisfies θ_prev d θ →
      StackRel d₀ θ₀ θ_prev u φ_prev v →
      StackRel d₀ θ₀ θ ((d, θ_prev) :: u) φ (φ_prev :: v)

/-- Compute the unique `(φ, v)` associated to `(θ, u)` anchored at `(d₀, θ₀)`. -/
noncomputable def stackImage {k : ℕ} {D : Type*} (d₀ : D) (θ₀ : Assignment k D) :
    Assignment k D → List (D × Assignment k D) → RegEquivRel k × List (RegEquivRel k)
  | θ, [] => (RegEquivRel.ofTriple θ₀ d₀ θ, [])
  | θ, (d, θ_prev) :: u =>
    let res := stackImage d₀ θ₀ θ_prev u
    (RegEquivRel.ofTriple θ_prev d θ, res.1 :: res.2)

/-- `stackImage` satisfies `StackRel` for every assignment and stack. -/
theorem stackRel_stackImage {k : ℕ} {D : Type*} (d₀ : D) (θ₀ : Assignment k D)
    (θ : Assignment k D) (u : List (D × Assignment k D)) :
    StackRel d₀ θ₀ θ u (stackImage d₀ θ₀ θ u).1 (stackImage d₀ θ₀ θ u).2 := by
  induction u generalizing θ with
  | nil => exact StackRel.nil (RegEquivRel.satisfies_ofTriple θ₀ d₀ θ)
  | cons cell u ih =>
    rcases cell with ⟨d, θ_prev⟩
    exact StackRel.cons (RegEquivRel.satisfies_ofTriple θ_prev d θ) (ih θ_prev)

/-- Uniqueness of `(φ, v)` in `StackRel d₀ θ₀ θ u φ v`. -/
theorem stackRel_unique {k : ℕ} {D : Type*} {d₀ : D} {θ₀ θ : Assignment k D}
    {u : List (D × Assignment k D)} {φ₁ φ₂ : RegEquivRel k} {v₁ v₂ : List (RegEquivRel k)}
    (h₁ : StackRel d₀ θ₀ θ u φ₁ v₁) (h₂ : StackRel d₀ θ₀ θ u φ₂ v₂) :
    φ₁ = φ₂ ∧ v₁ = v₂ := by
  induction h₁ generalizing φ₂ v₂ with
  | nil hs₁ =>
    cases h₂ with
    | nil hs₂ => exact ⟨RegEquivRel.satisfies_unique hs₁ hs₂, rfl⟩
  | cons hs₁ _ ih =>
    cases h₂ with
    | cons hs₂ hr₂ =>
      obtain ⟨hφ, hv⟩ := ih hr₂
      exact ⟨RegEquivRel.satisfies_unique hs₁ hs₂, by rw [hφ, hv]⟩

/-- The simulation relation `R ⊆ ID_P × ID_{P'}` anchored at stack bottom `(d₀, θ₀)`
(`main.tex:1441-1472`). -/
def simRel {k : ℕ} {P D : Type*} (d₀ : D) (θ₀ : Assignment k D)
    (c : FreshRPDSConfig k P D) (c' : PDSConfig (P × RegEquivRel k) (RegEquivRel k)) : Prop :=
  c.state = c'.state.1 ∧ c.IsProper ∧ c.HasBottomOrEmpty (d₀, θ₀) ∧
    StackRel d₀ θ₀ c.assign c.stack c'.state.2 c'.stack

/-- Characterization of `simRel`. -/
theorem simRel_iff {k : ℕ} {P D : Type*} (d₀ : D) (θ₀ : Assignment k D)
    (c : FreshRPDSConfig k P D) (c' : PDSConfig (P × RegEquivRel k) (RegEquivRel k)) :
    simRel d₀ θ₀ c c' ↔
      c.state = c'.state.1 ∧ c.IsProper ∧ c.HasBottomOrEmpty (d₀, θ₀) ∧
        StackRel d₀ θ₀ c.assign c.stack c'.state.2 c'.stack :=
  by rfl

/-- The functional image `R(c)` of a fresh RPDS ID `c` (`main.tex:1464-1466`). -/
noncomputable def simRelImage {k : ℕ} {P D : Type*} (d₀ : D) (θ₀ : Assignment k D)
    (c : FreshRPDSConfig k P D) : PDSConfig (P × RegEquivRel k) (RegEquivRel k) :=
  let res := stackImage d₀ θ₀ c.assign c.stack
  ⟨(c.state, res.1), res.2⟩

/-- Evaluate `simRelImage d₀ θ₀ c` directly from any `StackRel` witness. -/
theorem simRelImage_eq_of_stackRel {k : ℕ} {P D : Type*} {d₀ : D} {θ₀ : Assignment k D}
    {c : FreshRPDSConfig k P D} {φ : RegEquivRel k} {v : List (RegEquivRel k)}
    (h : StackRel d₀ θ₀ c.assign c.stack φ v) :
    simRelImage d₀ θ₀ c = ⟨(c.state, φ), v⟩ := by
  obtain ⟨hφ, hv⟩ := stackRel_unique (stackRel_stackImage d₀ θ₀ c.assign c.stack) h
  change PDSConfig.mk (c.state, (stackImage d₀ θ₀ c.assign c.stack).1)
      (stackImage d₀ θ₀ c.assign c.stack).2 = ⟨(c.state, φ), v⟩
  rw [hφ, hv]

/-- Functionality of `R` (`main.tex:1458-1463`): each ID `c` is related to at most one `c'`. -/
theorem simRel_functional {k : ℕ} {P D : Type*} {d₀ : D} {θ₀ : Assignment k D}
    {c : FreshRPDSConfig k P D} {c₁' c₂' : PDSConfig (P × RegEquivRel k) (RegEquivRel k)}
    (h₁ : simRel d₀ θ₀ c c₁') (h₂ : simRel d₀ θ₀ c c₂') : c₁' = c₂' := by
  rcases h₁ with ⟨hs₁, _, _, hst₁⟩
  rcases h₂ with ⟨hs₂, _, _, hst₂⟩
  obtain ⟨hφ, hv⟩ := stackRel_unique hst₁ hst₂
  rcases c₁' with ⟨⟨p₁, φ₁⟩, v₁⟩
  rcases c₂' with ⟨⟨p₂, φ₂⟩, v₂⟩
  simp only at hs₁ hs₂ hφ hv
  rw [← hs₁, hs₂, hφ, hv]

/-- `simRelImage` is related to `c` whenever `c` is proper and has bottom `(d₀, θ₀)` or empty
stack. -/
theorem simRel_image {k : ℕ} {P D : Type*} {d₀ : D} {θ₀ : Assignment k D}
    {c : FreshRPDSConfig k P D} (hprop : c.IsProper) (hbot : c.HasBottomOrEmpty (d₀, θ₀)) :
    simRel d₀ θ₀ c (simRelImage d₀ θ₀ c) :=
  ⟨rfl, hprop, hbot, stackRel_stackImage d₀ θ₀ c.assign c.stack⟩

/-- Exact existence and uniqueness of `R(c)` on proper IDs with bottom `(d₀, θ₀)` or empty stack
(`main.tex:1458-1466`). -/
theorem simRel_existsUnique {k : ℕ} {P D : Type*} {d₀ : D} {θ₀ : Assignment k D}
    {c : FreshRPDSConfig k P D} (hprop : c.IsProper) (hbot : c.HasBottomOrEmpty (d₀, θ₀)) :
    ∃! c', simRel d₀ θ₀ c c' :=
  ⟨simRelImage d₀ θ₀ c, simRel_image hprop hbot,
    fun _ h => simRel_functional h (simRel_image hprop hbot)⟩

/-- Related stacks in `StackRel` have equal lengths. -/
theorem StackRel.length_eq {k : ℕ} {D : Type*} {d₀ : D} {θ₀ θ : Assignment k D}
    {u : List (D × Assignment k D)} {φ : RegEquivRel k} {v : List (RegEquivRel k)}
    (h : StackRel d₀ θ₀ θ u φ v) : u.length = v.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]

/-- Verification that `StackRel` matches the paper's indexed characterization
`∀ i ∈ [n], (θ_{i-1}, d_{i-1}, θ_i) ⊨ φ_i` (`main.tex:1453`). -/
theorem stackRel_indexed {k : ℕ} {D : Type*} {d₀ : D} {θ₀ θ : Assignment k D}
    {u : List (D × Assignment k D)} {φ : RegEquivRel k} {v : List (RegEquivRel k)}
    (h : StackRel d₀ θ₀ θ u φ v) :
    let cells := (d₀, θ₀) :: u.reverse
    let assigns := θ₀ :: u.reverse.map Prod.snd ++ [θ]
    let rels := v.reverse ++ [φ]
    ∀ i (hi : i < u.length + 1),
      (rels[i]'(by simp [rels, ← h.length_eq]; omega)).Satisfies
        (assigns[i]'(by simp [assigns]; omega))
        (cells[i]'(by simp [cells]; omega)).1
        (assigns[i + 1]'(by simp [assigns]; omega)) := by
  induction h with
  | nil hsat =>
    dsimp only
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using hsat
  | @cons θ θ_prev d u φ φ_prev v hsat htail ih =>
    have hlen : u.length = v.length := htail.length_eq
    dsimp only
    intro i hi
    simp only [List.length_cons] at hi
    have hr_eq : ((φ_prev :: v).reverse ++ [φ]) = (v.reverse ++ [φ_prev]) ++ [φ] := by
      simp [List.reverse_cons]
    have ha_eq : (θ₀ :: (((d, θ_prev) :: u).reverse.map Prod.snd) ++ [θ]) =
        (θ₀ :: u.reverse.map Prod.snd ++ [θ_prev]) ++ [θ] := by
      simp [List.reverse_cons]
    have hc_eq : ((d₀, θ₀) :: ((d, θ_prev) :: u).reverse) =
        ((d₀, θ₀) :: u.reverse) ++ [(d, θ_prev)] := by
      simp [List.reverse_cons]
    simp only [hr_eq, ha_eq, hc_eq]
    by_cases hlt : i < u.length + 1
    · have h1 := ih i hlt
      have er : ((v.reverse ++ [φ_prev]) ++ [φ])[i]'(by simp [← hlen]; omega) =
          (v.reverse ++ [φ_prev])[i]'(by simp [← hlen]; omega) :=
        List.getElem_append_left (by simp [← hlen]; omega)
      have ea0 : ((θ₀ :: u.reverse.map Prod.snd ++ [θ_prev]) ++ [θ])[i]'(by simp; omega) =
          (θ₀ :: u.reverse.map Prod.snd ++ [θ_prev])[i]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      have ea1 : ((θ₀ :: u.reverse.map Prod.snd ++ [θ_prev]) ++ [θ])[i + 1]'(by simp; omega) =
          (θ₀ :: u.reverse.map Prod.snd ++ [θ_prev])[i + 1]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      have ec : (((d₀, θ₀) :: u.reverse) ++ [(d, θ_prev)])[i]'(by simp; omega) =
          ((d₀, θ₀) :: u.reverse)[i]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      rw [er, ea0, ea1, ec]
      exact h1
    · have hieq : i = u.length + 1 := by omega
      subst hieq
      have hr_last : ((v.reverse ++ [φ_prev]) ++ [φ])[u.length + 1]'(by simp [← hlen]) = φ := by
        simp [List.getElem_append_right, hlen]
      have ha_mid :
          ((θ₀ :: u.reverse.map Prod.snd ++ [θ_prev]) ++ [θ])[u.length + 1]'(by simp) = θ_prev := by
        rw [List.getElem_append_left (by simp)]
        simp [List.getElem_append_right]
      have ha_last :
          ((θ₀ :: u.reverse.map Prod.snd ++ [θ_prev]) ++ [θ])[u.length + 1 + 1]'(by simp) = θ := by
        simp [List.getElem_append_right]
      have hc_last :
          (((d₀, θ₀) :: u.reverse) ++ [(d, θ_prev)])[u.length + 1]'(by simp) = (d, θ_prev) := by
        simp [List.getElem_append_right]
      rw [hr_last, ha_mid, ha_last, hc_last]
      exact hsat

/-! ### Fresh assignment witness for Direction (2) of Proposition 4 -/

/-- Construct `n` pairwise distinct elements of an infinite type `D` avoiding a finite set `used`
via `Cslib.HasFresh`. -/
private lemma exists_fresh_inj {D : Type*} [Infinite D] (n : ℕ) (used : Finset D) :
    ∃ f : Fin n → D, Function.Injective f ∧ ∀ i : Fin n, f i ∉ used := by
  classical
  let _ : HasFresh D := inferInstance
  induction n generalizing used with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    let x := HasFresh.fresh used
    have hx : x ∉ used := HasFresh.fresh_notMem used
    obtain ⟨g, hginj, hgnot⟩ := ih (insert x used)
    refine ⟨Fin.cons x g, ?_, ?_⟩
    · intro a b
      refine Fin.cases ?_ (fun a' => ?_) a
      · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
        have h0 : x = g b' := by simpa using hab
        exact False.elim (hgnot b' (h0 ▸ Finset.mem_insert_self x used))
      · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
        · have h0 : g a' = x := by simpa using hab
          exact False.elim (hgnot a' (h0.symm ▸ Finset.mem_insert_self x used))
        · have hs : g a' = g b' := by simpa using hab
          exact congrArg Fin.succ (hginj hs)
    · intro i
      refine Fin.cases hx (fun i' => ?_) i
      exact fun hmem => hgnot i' (Finset.mem_insert_of_mem hmem)

/-- Given `(θ_prev, d, θ) ⊨ φ_prev` and `φ_prev ⊙_T φ_rule` in an infinite data domain `D`,
there exists a next assignment `θ'` satisfying `(θ, d, θ') ⊨ φ_rule` and `frsp θ' d θ hist`. -/
private lemma exists_fresh_next_assign {k : ℕ} {D : Type*} [Infinite D]
    {θ_prev θ : Assignment k D} {d : D} {hist : List (Assignment k D)}
    {φ_prev φ_rule : RegEquivRel k}
    (hprev : φ_prev.Satisfies θ_prev d θ)
    (hcompT : φ_prev.ComposableT φ_rule) :
    ∃ θ' : Assignment k D, φ_rule.Satisfies θ d θ' ∧ frsp θ' d θ hist := by
  classical
  have hll : ∀ i j : Fin k, φ_rule.rel (.left i) (.left j) = true ↔ θ i = θ j := by
    intro i j
    rw [← hcompT.1 i j]
    exact (RegEquivRel.satisfies_iff _ _ _ _).mp hprev (.right i) (.right j)
  have hlt : ∀ i : Fin k, φ_rule.rel (.left i) .top = true ↔ θ i = d := by
    intro i
    rw [← hcompT.2 i]
    exact (RegEquivRel.satisfies_iff _ _ _ _).mp hprev (.right i) .top
  let used : Finset D :=
    insert d ((Finset.univ.image θ) ∪
      hist.toFinset.biUnion (fun θh => Finset.univ.image θh))
  have hd_used : d ∈ used := Finset.mem_insert_self d _
  have hθ_used : ∀ i : Fin k, θ i ∈ used := fun i =>
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem θ (Finset.mem_univ i)))
  have hhist_used : ∀ θh ∈ hist, ∀ i : Fin k, θh i ∈ used := fun θh hθh i =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨θh, List.mem_toFinset.mpr hθh,
        Finset.mem_image_of_mem θh (Finset.mem_univ i)⟩))
  obtain ⟨freshVal, hfresh_inj, hfresh_not⟩ := exists_fresh_inj k used
  -- Canonical representative in `Fin k` for the equivalence class of `x'_j` under `φ_rule`.
  let rep : Fin k → Fin k := fun j =>
    let S : Finset (Fin k) := Finset.univ.filter (fun m => φ_rule.rel (.right m) (.right j) = true)
    S.min' ⟨j, by simp [S, φ_rule.refl]⟩
  have hrep_rel : ∀ j, φ_rule.rel (.right (rep j)) (.right j) = true := by
    intro j
    have hm := Finset.min'_mem (Finset.univ.filter fun m => φ_rule.rel (.right m) (.right j) = true)
      ⟨j, by simp [φ_rule.refl]⟩
    simpa using hm
  have hrep_eq_iff : ∀ a b : Fin k, rep a = rep b ↔ φ_rule.rel (.right a) (.right b) = true := by
    intro a b
    constructor
    · intro h
      have ha := hrep_rel a
      have hb := hrep_rel b
      rw [h] at ha
      exact φ_rule.trans _ _ _ (φ_rule.symm _ _ ha) hb
    · intro hab
      have hS : Finset.univ.filter (fun m => φ_rule.rel (.right m) (.right a) = true) =
          Finset.univ.filter (fun m => φ_rule.rel (.right m) (.right b) = true) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => φ_rule.trans _ _ _ h hab,
          fun h => φ_rule.trans _ _ _ h (φ_rule.symm _ _ hab)⟩
      change (Finset.univ.filter (fun m => φ_rule.rel (.right m) (.right a) = true)).min' _ =
        (Finset.univ.filter (fun m => φ_rule.rel (.right m) (.right b) = true)).min' _
      simp [hS]
  let θ' : Assignment k D := fun j =>
    if h1 : ∃ i : Fin k, φ_rule.rel (.left i) (.right j) = true then
      θ (Classical.choose h1)
    else if _h2 : φ_rule.rel .top (.right j) = true then
      d
    else
      freshVal (rep j)
  have hθ'_of_left : ∀ {i j : Fin k}, φ_rule.rel (.left i) (.right j) = true → θ' j = θ i := by
    intro i j hij
    have h1 : ∃ l : Fin k, φ_rule.rel (.left l) (.right j) = true := ⟨i, hij⟩
    simp only [θ', h1, ↓reduceDIte]
    have hch := Classical.choose_spec h1
    exact (hll _ _).mp (φ_rule.trans _ _ _ hch (φ_rule.symm _ _ hij))
  have hθ'_of_top : ∀ {j : Fin k}, φ_rule.rel .top (.right j) = true → θ' j = d := by
    intro j htj
    by_cases h1 : ∃ i : Fin k, φ_rule.rel (.left i) (.right j) = true
    · obtain ⟨i, hij⟩ := h1
      rw [hθ'_of_left hij]
      exact (hlt i).mp (φ_rule.trans _ _ _ hij (φ_rule.symm _ _ htj))
    · simp [θ', h1, htj]
  have hθ'_fresh : ∀ {j : Fin k},
      (¬ ∃ i : Fin k, φ_rule.rel (.left i) (.right j) = true) →
      φ_rule.rel .top (.right j) ≠ true →
      θ' j = freshVal (rep j) := by
    intro j h1 h2
    simp [θ', h1, h2]
  refine ⟨θ', ?_, ?_⟩
  · rw [RegEquivRel.satisfies_iff_clauses]
    refine ⟨hll, hlt, ?_, ?_, ?_⟩
    · intro i j
      constructor
      · intro hij; exact (hθ'_of_left hij).symm
      · intro heq
        by_cases h1 : ∃ l : Fin k, φ_rule.rel (.left l) (.right j) = true
        · obtain ⟨l, hlj⟩ := h1
          rw [hθ'_of_left hlj] at heq
          exact φ_rule.trans _ _ _ ((hll i l).mpr heq) hlj
        · by_cases h2 : φ_rule.rel .top (.right j) = true
          · rw [hθ'_of_top h2] at heq
            exact φ_rule.trans _ _ _ ((hlt i).mpr heq) h2
          · rw [hθ'_fresh h1 h2] at heq
            exact False.elim (hfresh_not (rep j) (heq ▸ hθ_used i))
    · intro j
      rw [φ_rule.rel_comm]
      constructor
      · intro htj; exact hθ'_of_top htj
      · intro heq
        by_cases h1 : ∃ l : Fin k, φ_rule.rel (.left l) (.right j) = true
        · obtain ⟨l, hlj⟩ := h1
          rw [hθ'_of_left hlj] at heq
          exact φ_rule.trans _ _ _ (φ_rule.symm _ _ ((hlt l).mpr heq)) hlj
        · by_cases h2 : φ_rule.rel .top (.right j) = true
          · exact h2
          · rw [hθ'_fresh h1 h2] at heq
            exact False.elim (hfresh_not (rep j) (heq ▸ hd_used))
    · intro a b
      constructor
      · intro hab
        by_cases h1a : ∃ i : Fin k, φ_rule.rel (.left i) (.right a) = true
        · obtain ⟨i, hia⟩ := h1a
          rw [hθ'_of_left hia, hθ'_of_left (φ_rule.trans _ _ _ hia hab)]
        · by_cases h2a : φ_rule.rel .top (.right a) = true
          · rw [hθ'_of_top h2a, hθ'_of_top (φ_rule.trans _ _ _ h2a hab)]
          · have h1b : ¬ ∃ i : Fin k, φ_rule.rel (.left i) (.right b) = true := by
              rintro ⟨i, hib⟩
              exact h1a ⟨i, φ_rule.trans _ _ _ hib (φ_rule.symm _ _ hab)⟩
            have h2b : φ_rule.rel .top (.right b) ≠ true := fun htb =>
              h2a (φ_rule.trans _ _ _ htb (φ_rule.symm _ _ hab))
            rw [hθ'_fresh h1a h2a, hθ'_fresh h1b h2b, (hrep_eq_iff a b).mpr hab]
      · intro heq
        by_cases h1a : ∃ i : Fin k, φ_rule.rel (.left i) (.right a) = true
        · obtain ⟨i, hia⟩ := h1a
          rw [hθ'_of_left hia] at heq
          by_cases h1b : ∃ l : Fin k, φ_rule.rel (.left l) (.right b) = true
          · obtain ⟨l, hlb⟩ := h1b
            rw [hθ'_of_left hlb] at heq
            exact φ_rule.trans _ _ _ (φ_rule.symm _ _ hia)
              (φ_rule.trans _ _ _ ((hll i l).mpr heq) hlb)
          · by_cases h2b : φ_rule.rel .top (.right b) = true
            · rw [hθ'_of_top h2b] at heq
              exact φ_rule.trans _ _ _ (φ_rule.symm _ _ hia)
                (φ_rule.trans _ _ _ ((hlt i).mpr heq) h2b)
            · rw [hθ'_fresh h1b h2b] at heq
              exact False.elim (hfresh_not (rep b) (heq ▸ hθ_used i))
        · by_cases h2a : φ_rule.rel .top (.right a) = true
          · rw [hθ'_of_top h2a] at heq
            by_cases h1b : ∃ l : Fin k, φ_rule.rel (.left l) (.right b) = true
            · obtain ⟨l, hlb⟩ := h1b
              rw [hθ'_of_left hlb] at heq
              exact φ_rule.trans _ _ _ (φ_rule.symm _ _ h2a)
                (φ_rule.trans _ _ _ (φ_rule.symm _ _ ((hlt l).mpr heq.symm)) hlb)
            · by_cases h2b : φ_rule.rel .top (.right b) = true
              · exact φ_rule.trans _ _ _ (φ_rule.symm _ _ h2a) h2b
              · rw [hθ'_fresh h1b h2b] at heq
                exact False.elim (hfresh_not (rep b) (heq ▸ hd_used))
          · rw [hθ'_fresh h1a h2a] at heq
            by_cases h1b : ∃ l : Fin k, φ_rule.rel (.left l) (.right b) = true
            · obtain ⟨l, hlb⟩ := h1b
              rw [hθ'_of_left hlb] at heq
              exact False.elim (hfresh_not (rep a) (heq.symm ▸ hθ_used l))
            · by_cases h2b : φ_rule.rel .top (.right b) = true
              · rw [hθ'_of_top h2b] at heq
                exact False.elim (hfresh_not (rep a) (heq.symm ▸ hd_used))
              · rw [hθ'_fresh h1b h2b] at heq
                exact (hrep_eq_iff a b).mp (hfresh_inj heq)
  · rw [frsp_iff]
    intro j
    by_cases h1 : ∃ i : Fin k, φ_rule.rel (.left i) (.right j) = true
    · obtain ⟨i, hij⟩ := h1
      exact Or.inl ((memAssignment_iff _ _).mpr ⟨i, (hθ'_of_left hij).symm⟩)
    · by_cases h2 : φ_rule.rel .top (.right j) = true
      · exact Or.inr (Or.inl (hθ'_of_top h2))
      · refine Or.inr (Or.inr fun θh hθh hmem => ?_)
        obtain ⟨i, hi⟩ := (memAssignment_iff _ _).mp hmem
        rw [hθ'_fresh h1 h2] at hi
        exact hfresh_not (rep j) (hi ▸ hhist_used θh hθh i)

/-! ### Proposition 4 (`prop:bisimP`, `main.tex:1480-1486`) -/

/-- Helper for the `pop` case of `simRPDS_isBisimulation`: deduces `StackRel` after popping
`(d, θ'')` from a proper fresh ID with bottom `(d₀, θ₀)`. -/
private lemma stackRel_after_pop {k : ℕ} {P D : Type*} {d₀ d : D}
    {θ₀ θ θ' θ'' : Assignment k D} {p : P} {u : List (D × Assignment k D)}
    {φ₁ φ₂ φ₃ : RegEquivRel k} {v : List (RegEquivRel k)}
    (hprop : (⟨p, θ, (d, θ'') :: u⟩ : FreshRPDSConfig k P D).IsProper)
    (hbot : (⟨p, θ, (d, θ'') :: u⟩ : FreshRPDSConfig k P D).HasBottomOrEmpty (d₀, θ₀))
    (hsat₂ : φ₂.Satisfies θ'' d θ)
    (htail : StackRel d₀ θ₀ θ'' u φ₁ v)
    (hsat₃ : φ₃.Satisfies θ d θ')
    (hfr : frsp θ' d θ (θ'' :: u.map Prod.snd))
    (h₁₂ : φ₁.Composable φ₂) (h₂₃ : φ₂.ComposableT φ₃) :
    StackRel d₀ θ₀ θ' u
      (φ₁.comp (φ₂.compT φ₃ h₂₃) (RegEquivRel.composable_compT_right h₁₂ h₂₃)) v := by
  have hcompT_sat : (φ₂.compT φ₃ h₂₃).Satisfies θ'' d θ' := by
    have hfr_top : ∀ j : Fin k, memAssignment (θ' j) θ ∨ θ' j = d ∨
        ¬ memAssignment (θ' j) θ'' := by
      intro j
      rcases (frsp_iff _ _ _ _).mp hfr j with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (h3 θ'' List.mem_cons_self))
    have h := RegEquivRel.satisfies_compT_of_fresh hsat₂ hsat₃ hfr_top
    have heq : φ₂.compT φ₃ h₂₃ = φ₂.compT φ₃ (RegEquivRel.composableT_of_satisfies hsat₂ hsat₃) :=
      rfl
    rwa [heq]
  cases htail with
  | nil hsat₁ =>
    have hbot_eq : (d, θ'') = (d₀, θ₀) := by
      rcases (FreshRPDSConfig.hasBottomOrEmpty_iff _ _).mp hbot with hlast | hnil
      · simpa using hlast
      · simp at hnil
    have hd_eq : d = d₀ := congrArg Prod.fst hbot_eq
    have hθ_eq : θ'' = θ₀ := congrArg Prod.snd hbot_eq
    have hd₀_mem : memAssignment d₀ θ₀ := by
      have hm := hprop.data_mem_assign (List.mem_cons_self)
      simpa [hd_eq, hθ_eq] using hm
    apply StackRel.nil
    have hsat_c := RegEquivRel.satisfies_comp hsat₁ hcompT_sat
      (fun i _ _ => (memAssignment_iff _ _).mpr ⟨i, by rw [hθ_eq]⟩)
      (fun _ _ => by rw [hθ_eq]; exact hd₀_mem)
    simpa [hθ_eq] using hsat_c
  | @cons _ θ_prev d_prev u' _ φ_prev v' hsat₁ htail' =>
    set c : FreshRPDSConfig k P D := ⟨p, θ, (d, θ'') :: (d_prev, θ_prev) :: u'⟩
    have hmem_prev : ∀ x : D, memAssignment x θ_prev → memAssignment x θ' →
        memAssignment x θ'' := by
      intro x hx_prev hx'
      obtain ⟨j, hj⟩ := (memAssignment_iff _ _).mp hx'
      rcases (frsp_iff _ _ _ _).mp hfr j with hθ | hd | hfresh
      · rw [hj] at hθ
        have hst_rev : c.stack.reverse = (u'.reverse ++ [(d_prev, θ_prev)]) ++ [(d, θ'')] := by
          simp [c, List.reverse_cons]
        have hi_eq : c.assignList[u'.length]'(by simp [c]; omega) = θ_prev := by
          rw [FreshRPDSConfig.getElem_assignList_lt c (by simp [c])]
          simp only [hst_rev]
          rw [List.getElem_append_left (by simp)]
          simp [List.getElem_append_right]
        have hj_eq : c.assignList[u'.length + 1]'(by simp [c]) = θ'' := by
          rw [FreshRPDSConfig.getElem_assignList_lt c (by simp [c])]
          simp only [hst_rev]
          simp [List.getElem_append_right]
        have hl_eq : c.assignList[u'.length + 2]'(by simp [c]) = θ := by
          exact FreshRPDSConfig.getElem_assignList_last c
        have hm := hprop.mem_of_lt_le (i := u'.length) (j := u'.length + 1) (l := u'.length + 2)
          (by omega) (by omega) (by simp [c])
          (by rwa [hi_eq]) (by rwa [hl_eq])
        rwa [hj_eq] at hm
      · rw [hj] at hd
        have hd_mem : memAssignment d θ'' := hprop.data_mem_assign List.mem_cons_self
        rwa [hd]
      · have hθ_prev_mem : θ_prev ∈ θ'' :: ((d_prev, θ_prev) :: u').map Prod.snd :=
          List.mem_cons_of_mem _ List.mem_cons_self
        exact False.elim (hfresh θ_prev hθ_prev_mem (hj ▸ hx_prev))
    have hd_prev_mem : memAssignment d_prev θ_prev :=
      hprop.data_mem_assign (List.mem_cons_of_mem _ List.mem_cons_self)
    refine StackRel.cons ?_ htail'
    have hsat_c := RegEquivRel.satisfies_comp hsat₁ hcompT_sat
      (fun i j heq => hmem_prev (θ_prev i) ((memAssignment_iff _ _).mpr ⟨i, rfl⟩)
        ((memAssignment_iff _ _).mpr ⟨j, heq.symm⟩))
      (fun j heq => hmem_prev d_prev hd_prev_mem ((memAssignment_iff _ _).mpr ⟨j, heq.symm⟩))
    exact hsat_c

/-- Forward simulation step: every fresh step of `M` from `c₁` is matched by a step of `M.toPDS`
from `c₁'` preserving `simRel d₀ θ₀`. -/
private lemma simRel_forward_step {k : ℕ} {P D : Type*} {M : RPDS k P}
    {d₀ : D} {θ₀ : Assignment k D}
    {c₁ c₂ : FreshRPDSConfig k P D} {c₁' : PDSConfig (P × RegEquivRel k) (RegEquivRel k)}
    (hstep : M.FreshStep c₁ c₂) (hR : simRel d₀ θ₀ c₁ c₁') :
    ∃ c₂', M.toPDS.Step c₁' c₂' ∧ simRel d₀ θ₀ c₂ c₂' := by
  have hc₂_prop : c₂.IsProper := hR.2.1.step hstep
  have hc₂_bot : c₂.HasBottomOrEmpty (d₀, θ₀) := hR.2.2.1.step hstep
  cases hstep with
  | @mk p q φ₃ com θ θ' θ'' d u hrule hsat₃ hfr =>
    rcases c₁' with ⟨⟨p', φ₂⟩, v'⟩
    rcases hR with ⟨hp_eq, hprop, hbot, hst⟩
    simp only at hp_eq
    subst hp_eq
    cases hst with
    | @cons _ _ _ _ _ φ₁ v hsat₂ htail =>
      have h₁₂ : φ₁.Composable φ₂ := by
        cases htail with
        | nil hsat₁ => exact RegEquivRel.composable_of_satisfies hsat₁ hsat₂
        | cons hsat₁ _ => exact RegEquivRel.composable_of_satisfies hsat₁ hsat₂
      have h₂₃ : φ₂.ComposableT φ₃ := RegEquivRel.composableT_of_satisfies hsat₂ hsat₃
      have hcompT_sat : (φ₂.compT φ₃ h₂₃).Satisfies θ'' d θ' := by
        have hfr_top : ∀ j : Fin k, memAssignment (θ' j) θ ∨ θ' j = d ∨
            ¬ memAssignment (θ' j) θ'' := by
          intro j
          rcases (frsp_iff _ _ _ _).mp hfr j with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h3 θ'' List.mem_cons_self))
        exact RegEquivRel.satisfies_compT_of_fresh hsat₂ hsat₃ hfr_top
      cases com with
      | skip =>
        refine ⟨⟨(q, φ₂.compT φ₃ h₂₃), φ₁ :: v⟩,
          PDS.Step.mk (com := .skip) (RPDS.SimRule.skip hrule h₁₂ h₂₃),
          rfl, hc₂_prop, hc₂_bot, StackRel.cons hcompT_sat htail⟩
      | pop =>
        refine ⟨⟨(q, φ₁.comp (φ₂.compT φ₃ h₂₃) (RegEquivRel.composable_compT_right h₁₂ h₂₃)), v⟩,
          PDS.Step.mk (com := .pop) (RPDS.SimRule.pop hrule h₁₂ h₂₃),
          rfl, hc₂_prop, hc₂_bot,
          stackRel_after_pop hprop hbot hsat₂ htail hsat₃ hfr h₁₂ h₂₃⟩
      | push j =>
        refine ⟨⟨(q, φ₃.eqAt j), (φ₂.compT φ₃ h₂₃) :: φ₁ :: v⟩,
          PDS.Step.mk (com := .push (φ₂.compT φ₃ h₂₃)) (RPDS.SimRule.push hrule h₁₂ h₂₃),
          rfl, hc₂_prop, hc₂_bot,
          StackRel.cons (RegEquivRel.satisfies_eqAt_of_satisfies j hsat₃)
            (StackRel.cons hcompT_sat htail)⟩

/-- Proposition 4 (Part 1, `prop:bisimP`, `main.tex:1480-1482`): `R_P` is a bisimulation relation
between a fresh `k`-RPDS `M` and its constructed PDS `M.toPDS` over any infinite data domain `D`. -/
theorem simRPDS_isBisimulation {k : ℕ} {P D : Type*} [Infinite D]
    (M : RPDS k P) (d₀ : D) (θ₀ : Assignment k D) :
    IsRPDSBisimulation M M.toPDS (simRel d₀ θ₀) := by
  rw [isRPDSBisimulation_iff]
  refine ⟨fun c₁ c₂ c₁' hstep hR => simRel_forward_step hstep hR, ?_⟩
  intro c₁ c₁' c₂' hstep' hR
  cases hstep' with
  | @mk s₁ s₂ φ₁ v com' hsim =>
    rcases c₁ with ⟨p, θ, u⟩
    rcases s₁ with ⟨p', φ₂⟩
    rcases hR with ⟨hp_eq, hprop, hbot, hst⟩
    simp only at hp_eq
    subst hp_eq
    cases hst with
    | @cons _ θ'' d u' _ _ _ hsat₂ htail =>
      cases hsim with
      | @skip _ q' _ _ φ₃ hrule h₁₂ h₂₃ =>
        obtain ⟨θ', hsat₃, hfr⟩ :=
          exists_fresh_next_assign (hist := θ'' :: u'.map Prod.snd) hsat₂ h₂₃
        have hstep : M.FreshStep ⟨p, θ, (d, θ'') :: u'⟩ ⟨q', θ', (d, θ'') :: u'⟩ :=
          RPDS.FreshStep.mk (com := .skip) hrule hsat₃ hfr
        have hcompT_sat : (φ₂.compT φ₃ h₂₃).Satisfies θ'' d θ' := by
          have hfr_top : ∀ j : Fin k, memAssignment (θ' j) θ ∨ θ' j = d ∨
              ¬ memAssignment (θ' j) θ'' := by
            intro j
            rcases (frsp_iff _ _ _ _).mp hfr j with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (h3 θ'' List.mem_cons_self))
          exact RegEquivRel.satisfies_compT_of_fresh hsat₂ hsat₃ hfr_top
        exact ⟨⟨q', θ', (d, θ'') :: u'⟩, hstep, rfl, hprop.step hstep, hbot.step hstep,
          StackRel.cons hcompT_sat htail⟩
      | @pop _ q' _ _ φ₃ hrule h₁₂ h₂₃ =>
        obtain ⟨θ', hsat₃, hfr⟩ :=
          exists_fresh_next_assign (hist := θ'' :: u'.map Prod.snd) hsat₂ h₂₃
        have hstep : M.FreshStep ⟨p, θ, (d, θ'') :: u'⟩ ⟨q', θ', u'⟩ :=
          RPDS.FreshStep.mk (com := .pop) hrule hsat₃ hfr
        exact ⟨⟨q', θ', u'⟩, hstep, rfl, hprop.step hstep, hbot.step hstep,
          stackRel_after_pop hprop hbot hsat₂ htail hsat₃ hfr h₁₂ h₂₃⟩
      | @push _ q' _ _ φ₃ j hrule h₁₂ h₂₃ =>
        obtain ⟨θ', hsat₃, hfr⟩ :=
          exists_fresh_next_assign (hist := θ'' :: u'.map Prod.snd) hsat₂ h₂₃
        have hstep : M.FreshStep ⟨p, θ, (d, θ'') :: u'⟩ ⟨q', θ', (θ' j, θ') :: (d, θ'') :: u'⟩ :=
          RPDS.FreshStep.mk (com := .push j) hrule hsat₃ hfr
        have hcompT_sat : (φ₂.compT φ₃ h₂₃).Satisfies θ'' d θ' := by
          have hfr_top : ∀ r : Fin k, memAssignment (θ' r) θ ∨ θ' r = d ∨
              ¬ memAssignment (θ' r) θ'' := by
            intro r
            rcases (frsp_iff _ _ _ _).mp hfr r with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (h3 θ'' List.mem_cons_self))
          exact RegEquivRel.satisfies_compT_of_fresh hsat₂ hsat₃ hfr_top
        exact ⟨⟨q', θ', (θ' j, θ') :: (d, θ'') :: u'⟩, hstep, rfl, hprop.step hstep,
          hbot.step hstep, StackRel.cons (RegEquivRel.satisfies_eqAt_of_satisfies j hsat₃)
            (StackRel.cons hcompT_sat htail)⟩

/-- Proposition 4 (Part 2, `prop:bisimP`, `main.tex:1483-1485`): `R_{A}` is a bisimulation relation
between a fresh `k`-RA `A` and its constructed NFA `A.toNFA`. -/
theorem simRA_isBisimulation {k : ℕ} {Q D : Type*} [Infinite D]
    (A : RA k Q) (d₀ : D) (θ₀ : Assignment k D) :
    IsRABisimulation A A.toNFA (simRel d₀ θ₀) := by
  rw [isRABisimulation_iff]
  refine ⟨?_, ?_⟩
  · rw [A.toNFA_basePDS_eq]
    exact simRPDS_isBisimulation A.baseRPDS d₀ θ₀
  · rintro ⟨p, θ, u⟩ ⟨⟨p', φ⟩, v⟩ ⟨hp_eq, _, _, hst⟩
    simp only at hp_eq
    subst hp_eq
    rw [A.freshAccepting_iff, A.toNFA.accepting_iff]
    cases hst with
    | nil hsat =>
      simp only [true_and]
      have hlat : φ.lat.Satisfies θ := RegEquivRel.satisfies_lat_of_satisfies hsat
      constructor
      · rintro ⟨ψ, hψ_mem, hψ_sat⟩
        have hψ_eq : ψ = φ.lat := RegAssignRel.satisfies_unique hψ_sat hlat
        change (p, φ.lat) ∈ A.accept
        rw [← hψ_eq]
        exact hψ_mem
      · intro hmem
        exact ⟨φ.lat, hmem, hlat⟩
    | cons _ _ =>
      simp

/-- Initial-state-preserving strengthening of Proposition 4 (Part 2): `R_A` preserves initial
states between `A` and `A.toNFA`, enabling the repaired Proposition 2. -/
theorem simRA_isBisimulationInit {k : ℕ} {Q D : Type*} [Infinite D]
    (A : RA k Q) (d₀ : D) (θ₀ : Assignment k D) :
    IsRABisimulationInit A A.toNFA (simRel d₀ θ₀) :=
  (isRABisimulationInit_iff A A.toNFA (simRel d₀ θ₀)).mpr
    ⟨simRA_isBisimulation A d₀ θ₀, fun _ _ hR => by
      rcases hR with ⟨hstate, _⟩
      change _ ∈ A.init ↔ _ ∈ A.init
      rw [hstate]⟩

/-- Pointed bisimulation equivalence between a fresh `k`-RPDS `M` at `c₀` and `M.toPDS` at
`simRelImage d₀ θ₀ c₀` for any proper ID `c₀` with bottom `(d₀, θ₀)` or empty stack. -/
theorem simRPDS_bisimEquiv {k : ℕ} {P D : Type*} [Infinite D]
    (M : RPDS k P) (d₀ : D) (θ₀ : Assignment k D)
    {c₀ : FreshRPDSConfig k P D} (hprop : c₀.IsProper)
    (hbot : c₀.HasBottomOrEmpty (d₀, θ₀)) :
    RPDSBisimEquiv M M.toPDS c₀ (simRelImage d₀ θ₀ c₀) :=
  (rpdsBisimEquiv_iff _ _ _ _).mpr
    ⟨simRel d₀ θ₀, simRPDS_isBisimulation M d₀ θ₀, simRel_image hprop hbot⟩

/-- Pointed bisimulation equivalence between a fresh `k`-RA `A` at `c₀` and `A.toNFA` at
`simRelImage d₀ θ₀ c₀` for any proper ID `c₀` with bottom `(d₀, θ₀)` or empty stack. -/
theorem simRA_bisimEquiv {k : ℕ} {Q D : Type*} [Infinite D]
    (A : RA k Q) (d₀ : D) (θ₀ : Assignment k D)
    {c₀ : FreshRPDSConfig k Q D} (hprop : c₀.IsProper)
    (hbot : c₀.HasBottomOrEmpty (d₀, θ₀)) :
    RABisimEquiv A A.toNFA c₀ (simRelImage d₀ θ₀ c₀) :=
  (raBisimEquiv_iff _ _ _ _).mpr
    ⟨simRel d₀ θ₀, simRA_isBisimulationInit A d₀ θ₀, simRel_image hprop hbot⟩

/-! ### Main LTL Model Checking Reduction Theorem (`main.tex:798-823, 1480-1490`) -/

/-- Lift a `k`-RPDS ID over `P` into a `k`-RA ID over `P ⊕ QExt`. -/
@[expose] def liftFreshConfig {k : ℕ} {P QExt D : Type*} (c : FreshRPDSConfig k P D) :
    FreshRPDSConfig k (P ⊕ QExt) D :=
  ⟨Sum.inl c.state, c.assign, c.stack⟩

/-- Lift a simulating PDS ID over `P × Φ_k` into a simulating NFA ID over `(P ⊕ QExt) × Φ_k`. -/
@[expose] def liftSimPDSConfig {k : ℕ} {P QExt : Type*}
    (c' : PDSConfig (P × RegEquivRel k) (RegEquivRel k)) :
    PDSConfig ((P ⊕ QExt) × RegEquivRel k) (RegEquivRel k) :=
  ⟨(Sum.inl c'.state.1, c'.state.2), c'.stack⟩

/-- Canonical distributivity equivalence `(P × Φ) ⊕ (QExt × Φ) ≃ (P ⊕ QExt) × Φ`. -/
private def simStateEquiv (P QExt Φ : Type*) :
    (P × Φ) ⊕ (QExt × Φ) ≃ (P ⊕ QExt) × Φ where
  toFun
    | .inl (p, φ) => (.inl p, φ)
    | .inr (q, φ) => (.inr q, φ)
  invFun
    | (.inl p, φ) => .inl (p, φ)
    | (.inr q, φ) => .inr (q, φ)
  left_inv x := by rcases x with ⟨p, φ⟩ | ⟨q, φ⟩ <;> rfl
  right_inv x := by rcases x with ⟨p | q, φ⟩ <;> rfl

/-- Pull back an NFA along a state equivalence `e : S₁ ≃ S₂`. -/
private def relabelNFA {S₁ S₂ Γ : Type*} (e : S₁ ≃ S₂) (A : NFA S₂ Γ) :
    NFA S₁ Γ where
  init := e ⁻¹' A.init
  accept := e ⁻¹' A.accept
  rules := { r | ⟨e r.src, r.top, e r.dst⟩ ∈ A.rules }

private lemma relabelNFA_step_iff {S₁ S₂ Γ : Type*} (e : S₁ ≃ S₂) (A : NFA S₂ Γ)
    (s₁ s₂ : S₁) (w₁ w₂ : List Γ) :
    (relabelNFA e A).Step ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ ↔
      A.Step ⟨e s₁, w₁⟩ ⟨e s₂, w₂⟩ := by
  rw [NFA.step_iff, NFA.step_iff]
  constructor
  · rintro ⟨p, q, γ, v, h1, h2, hmem⟩
    obtain ⟨hp1, hw1⟩ := PDSConfig.mk.inj h1
    obtain ⟨hq1, hw2⟩ := PDSConfig.mk.inj h2
    refine ⟨e s₁, e s₂, γ, v, by rw [hw1], by rw [hw2], ?_⟩
    change ⟨e p, γ, e q⟩ ∈ A.rules at hmem
    rwa [← hp1, ← hq1] at hmem
  · rintro ⟨p, q, γ, v, h1, h2, hmem⟩
    obtain ⟨hp1, hw1⟩ := PDSConfig.mk.inj h1
    obtain ⟨hq1, hw2⟩ := PDSConfig.mk.inj h2
    refine ⟨s₁, s₂, γ, v, by rw [hw1], by rw [hw2], ?_⟩
    change ⟨e s₁, γ, e s₂⟩ ∈ A.rules
    rwa [hp1, hq1]

private lemma mem_relabelNFA_language_iff {S₁ S₂ Γ : Type*} (e : S₁ ≃ S₂)
    (A : NFA S₂ Γ) (s : S₁) (w : List Γ) :
    (⟨s, w⟩ : PDSConfig S₁ Γ) ∈ (relabelNFA e A).language ↔
      (⟨e s, w⟩ : PDSConfig S₂ Γ) ∈ A.language := by
  rw [NFA.mem_language_iff, NFA.mem_language_iff]
  constructor
  · rintro ⟨hinit, ⟨q, u⟩, hsteps, hacc⟩
    rw [(relabelNFA e A).accepting_iff] at hacc
    refine ⟨hinit, ⟨e q, u⟩, ?_, (A.accepting_iff _).mpr hacc⟩
    have hgen : ∀ c₁ c₂ : PDSConfig S₁ Γ, (relabelNFA e A).Steps c₁ c₂ →
        A.Steps ⟨e c₁.state, c₁.stack⟩ ⟨e c₂.state, c₂.stack⟩ := by
      intro c₁ c₂ hs
      induction hs with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ((relabelNFA_step_iff e A _ _ _ _).mp hstep)
    exact hgen ⟨s, w⟩ ⟨q, u⟩ hsteps
  · rintro ⟨hinit, ⟨q, u⟩, hsteps, hacc⟩
    rw [A.accepting_iff] at hacc
    refine ⟨hinit, ⟨e.symm q, u⟩, ?_, (relabelNFA e A).accepting_iff _ |>.mpr ?_⟩
    · have hgen : ∀ c₁ c₂ : PDSConfig S₂ Γ, A.Steps c₁ c₂ →
          (relabelNFA e A).Steps ⟨e.symm c₁.state, c₁.stack⟩
            ⟨e.symm c₂.state, c₂.stack⟩ := by
        intro c₁ c₂ hs
        induction hs with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          refine ih.tail ((relabelNFA_step_iff e A _ _ _ _).mpr ?_)
          simpa [e.apply_symm_apply] using hstep
      simpa [e.symm_apply_apply] using hgen ⟨e s, w⟩ ⟨q, u⟩ hsteps
    · rcases hacc with ⟨hu, hq⟩
      exact ⟨hu, by simpa [relabelNFA, e.apply_symm_apply] using hq⟩

/-- Regularity of the simulating NFA valuation (`main.tex:792-793, 1415-1422`): when each `A a`
is a finite-extension `k`-RA with initial states `Set.range Sum.inl`, the induced valuation on
`P × Φ_k` given by `(A a).toNFA.language` is regular (`PDS.IsRegularValuation`). -/
theorem simNFA_isRegularValuation {k : ℕ} {P At : Type*}
    (QExt : At → Type) [∀ a, Finite (QExt a)]
    (A : ∀ a : At, RA k (P ⊕ QExt a))
    (hInit : ∀ a : At, (A a).init = Set.range Sum.inl) :
    PDS.IsRegularValuation
      (fun c' => { a : At | liftSimPDSConfig (QExt := QExt a) c' ∈ (A a).toNFA.language }) := by
  rw [PDS.isRegularValuation_iff]
  intro a
  rw [PDS.isRegular_iff]
  let e := simStateEquiv P (QExt a) (RegEquivRel k)
  refine ⟨QExt a × RegEquivRel k, inferInstance, relabelNFA e (A a).toNFA, ?_, ?_⟩
  · ext x
    rcases x with ⟨p, φ⟩ | ⟨q, φ⟩
    · simp [relabelNFA, e, simStateEquiv, RA.toNFA, hInit a]
    · simp [relabelNFA, e, simStateEquiv, RA.toNFA, hInit a]
  · intro ⟨p, φ⟩ w
    simpa [liftSimPDSConfig, e, simStateEquiv] using
      (mem_relabelNFA_language_iff e (A a).toNFA (Sum.inl (p, φ)) w).symm

/-- Main Reduction Theorem (`main.tex:798-823, 1480-1490`):
For a fresh `k`-RPDS `M = (P, Δ)` over an infinite data domain `D`, a regular valuation `Λ`
represented by finite-extension `k`-RAs `A_a` (`a ∈ At`) with initial states `P`, and a proper
starting ID `c₀` with non-empty stack whose bottom element is `(d₀, θ₀)`, the target
valuation `Λ'(c') = {a ∈ At | liftSimPDSConfig c' ∈ (A_a).toNFA.language}` is a regular PDS
valuation and the LTL model checking problem on `(M, Λ, φ, c₀)` is equivalent to the LTL
model checking problem on `(M.toPDS, Λ', φ, simRelImage d₀ θ₀ c₀)` for every `φ`. -/
theorem freshRPDS_ltlModelChecking_reduction {k : ℕ} {P D At : Type*} [Infinite D]
    (M : RPDS k P)
    (QExt : At → Type) [∀ a, Finite (QExt a)]
    (A : ∀ a : At, RA k (P ⊕ QExt a))
    (hInit : ∀ a : At, (A a).init = Set.range Sum.inl)
    (Λ : FreshRPDSConfig k P D → Set At)
    (hΛ : ∀ c a, a ∈ Λ c ↔ liftFreshConfig (QExt := QExt a) c ∈ (A a).freshLanguage)
    (c₀ : FreshRPDSConfig k P D) (hprop : c₀.IsProper)
    (d₀ : D) (θ₀ : Assignment k D) (hbot : c₀.stack.getLast? = some (d₀, θ₀))
    (φ : LTLFormula At) :
    PDS.IsRegularValuation
      (fun c' => { a : At | liftSimPDSConfig (QExt := QExt a) c' ∈ (A a).toNFA.language }) ∧
    (M.SatisfiesFreshLTL Λ φ c₀ ↔
      M.toPDS.SatisfiesLTL
        (fun c' => { a : At | liftSimPDSConfig (QExt := QExt a) c' ∈ (A a).toNFA.language })
        φ (simRelImage d₀ θ₀ c₀)) := by
  refine ⟨simNFA_isRegularValuation QExt A hInit, ?_⟩
  have hR_P : IsRPDSBisimulation M M.toPDS (simRel d₀ θ₀) :=
    simRPDS_isBisimulation M d₀ θ₀
  have h₀ : simRel d₀ θ₀ c₀ (simRelImage d₀ θ₀ c₀) :=
    simRel_image hprop ((FreshRPDSConfig.hasBottomOrEmpty_iff _ _).mpr (Or.inl hbot))
  refine bisimulation_satisfiesLTL_iff hR_P h₀ (fun c c' hR => ?_) φ
  ext a
  rw [hΛ c a]
  have hR_lift : simRel d₀ θ₀ (liftFreshConfig (QExt := QExt a) c)
      (liftSimPDSConfig (QExt := QExt a) c') := by
    refine ⟨congrArg Sum.inl hR.1, (FreshRPDSConfig.isProper_mapState Sum.inl c).mpr hR.2.1,
      (FreshRPDSConfig.hasBottomOrEmpty_iff (d₀, θ₀) (liftFreshConfig (QExt := QExt a) c)).mpr
        ((FreshRPDSConfig.hasBottomOrEmpty_iff (d₀, θ₀) c).mp hR.2.2.1), hR.2.2.2⟩
  exact ra_nfa_bisimulation_language_iff (simRA_isBisimulationInit (A a) d₀ θ₀) hR_lift

/-! ### Section 6.4: Size and Complexity Bounds (`main.tex:1591-1604`) -/

/-- State count of the simulating PDS: `|P'| = |P| · |Φ_k| = |P| · B_{2k+1}`
(`main.tex:1592, 1600`). -/
theorem card_simPDS_states {P : Type*} [Fintype P] (k : ℕ) :
    Fintype.card (P × RegEquivRel k) = Fintype.card P * Nat.bell (2 * k + 1) := by
  rw [Fintype.card_prod, card_regEquivRel_eq_bell]

/-- State count of the simulating NFA: `|Q'_A| = |Q_A| · |Φ_k| = |Q_A| · B_{2k+1}`
(`main.tex:1593, 1600`). -/
theorem card_simNFA_states {Q : Type*} [Fintype Q] (k : ℕ) :
    Fintype.card (Q × RegEquivRel k) = Fintype.card Q * Nat.bell (2 * k + 1) := by
  rw [Fintype.card_prod, card_regEquivRel_eq_bell]

/-- Transition rule bound `|Δ'| ≤ |Δ| · |Φ_k|²` (`main.tex:1595-1599`). -/
theorem card_simPDS_rules_le {k : ℕ} {P : Type*} [Finite P] (M : RPDS k P) :
    M.toPDS.rules.ncard ≤ M.rules.ncard * Fintype.card (RegEquivRel k) ^ 2 := by
  classical
  -- Map `(r, φ₁, φ₂)` in the valid subset of `M.rules × Φ_k × Φ_k` onto `M.toPDS.rules`.
  let dom : Set (RPDSRule k P × RegEquivRel k × RegEquivRel k) :=
    { x | x.1 ∈ M.rules ∧ x.2.1.Composable x.2.2 ∧ x.2.2.ComposableT x.1.guard }
  let build : RPDSRule k P × RegEquivRel k × RegEquivRel k →
      PDSRule (P × RegEquivRel k) (RegEquivRel k) := fun ⟨r, φ₁, φ₂⟩ =>
    if h : φ₁.Composable φ₂ ∧ φ₂.ComposableT r.guard then
      match r.cmd with
      | .skip => ⟨(r.src, φ₂), φ₁, (r.dst, φ₂.compT r.guard h.2), .skip⟩
      | .pop => ⟨(r.src, φ₂), φ₁,
          (r.dst, φ₁.comp (φ₂.compT r.guard h.2) (RegEquivRel.composable_compT_right h.1 h.2)),
          .pop⟩
      | .push j => ⟨(r.src, φ₂), φ₁, (r.dst, r.guard.eqAt j), .push (φ₂.compT r.guard h.2)⟩
    else
      ⟨(r.src, φ₂), φ₁, (r.dst, φ₂), .skip⟩
  have hsub : M.toPDS.rules ⊆ build '' dom := by
    intro r' hr'
    cases hr' with
    | @skip q q' φ₁ φ₂ φ₃ hrule h₁₂ h₂₃ =>
      refine ⟨(⟨q, φ₃, q', .skip⟩, φ₁, φ₂), ⟨hrule, h₁₂, h₂₃⟩, ?_⟩
      simp [build, h₁₂, h₂₃]
    | @pop q q' φ₁ φ₂ φ₃ hrule h₁₂ h₂₃ =>
      refine ⟨(⟨q, φ₃, q', .pop⟩, φ₁, φ₂), ⟨hrule, h₁₂, h₂₃⟩, ?_⟩
      simp [build, h₁₂, h₂₃]
    | @push q q' φ₁ φ₂ φ₃ j hrule h₁₂ h₂₃ =>
      refine ⟨(⟨q, φ₃, q', .push j⟩, φ₁, φ₂), ⟨hrule, h₁₂, h₂₃⟩, ?_⟩
      simp [build, h₁₂, h₂₃]
  have hdom_sub : dom ⊆ M.rules ×ˢ (Set.univ : Set (RegEquivRel k × RegEquivRel k)) :=
    fun _ hx => ⟨hx.1, trivial⟩
  have hfin_prod : (M.rules ×ˢ (Set.univ : Set (RegEquivRel k × RegEquivRel k))).Finite := by
    have : Finite (RPDSRule k P) := by
      let e : RPDSRule k P ≃ P × RegEquivRel k × P × (Option (Fin k) ⊕ Unit) :=
        { toFun := fun r =>
            (r.src, r.guard, r.dst,
              match r.cmd with
              | .pop => Sum.inl none
              | .skip => Sum.inr ()
              | .push j => Sum.inl (some j))
          invFun := fun ⟨s, g, d, c⟩ =>
            ⟨s, g, d,
              match c with
              | Sum.inl none => .pop
              | Sum.inr () => .skip
              | Sum.inl (some j) => .push j⟩
          left_inv := fun ⟨_, _, _, c⟩ => by cases c <;> rfl
          right_inv := fun ⟨_, _, _, c⟩ => by
            cases c with
            | inl o => cases o <;> rfl
            | inr u => cases u; rfl }
      exact Finite.of_equiv _ e.symm
    exact (Set.toFinite M.rules).prod (Set.toFinite _)
  calc
    M.toPDS.rules.ncard ≤ (build '' dom).ncard :=
      Set.ncard_le_ncard hsub ((hfin_prod.subset hdom_sub).image build)
    _ ≤ dom.ncard := Set.ncard_image_le (hfin_prod.subset hdom_sub)
    _ ≤ (M.rules ×ˢ (Set.univ : Set (RegEquivRel k × RegEquivRel k))).ncard :=
      Set.ncard_le_ncard hdom_sub hfin_prod
    _ = M.rules.ncard * (Set.univ : Set (RegEquivRel k × RegEquivRel k)).ncard :=
      Set.ncard_prod
    _ = M.rules.ncard * Fintype.card (RegEquivRel k) ^ 2 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, sq]

/-- Product-of-NFA-sizes bound `∏_{A ∈ At} |Q'_A| ≤ (∏_{A ∈ At} |Q_A|) · |Φ_k|^{|φ|}` when
`|At| ≤ |φ|` (`main.tex:1602-1603`). -/
theorem prod_card_simNFA_states_le {At : Type*} [Fintype At]
    {Q : At → Type*} [∀ a, Fintype (Q a)]
    (φ : LTLFormula At) (hAt : Fintype.card At ≤ φ.size) (k : ℕ) :
    (∏ a : At, Fintype.card (Q a × RegEquivRel k)) ≤
      (∏ a : At, Fintype.card (Q a)) * Fintype.card (RegEquivRel k) ^ φ.size := by
  have hpos : 1 ≤ Fintype.card (RegEquivRel k) := by
    have : Nonempty (RegEquivRel k) := ⟨RegEquivRel.ofClassFn (fun _ => (0 : ℕ))⟩
    exact Fintype.card_pos
  calc
    (∏ a : At, Fintype.card (Q a × RegEquivRel k))
      = ∏ a : At, (Fintype.card (Q a) * Fintype.card (RegEquivRel k)) := by
          simp only [Fintype.card_prod]
    _ = (∏ a : At, Fintype.card (Q a)) * ∏ _a : At, Fintype.card (RegEquivRel k) :=
          Finset.prod_mul_distrib
    _ = (∏ a : At, Fintype.card (Q a)) * Fintype.card (RegEquivRel k) ^ Fintype.card At := by
          rw [Finset.prod_const, Finset.card_univ]
    _ ≤ (∏ a : At, Fintype.card (Q a)) * Fintype.card (RegEquivRel k) ^ φ.size :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos hAt)

end Papers.arxiv_2203_11826
