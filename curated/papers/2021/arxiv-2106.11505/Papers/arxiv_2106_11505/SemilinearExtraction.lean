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

public import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2106_11505.Defs
public import Papers.arxiv_2106_11505.PopulationProtocols

import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import Papers.arxiv_2106_11505.ConeChambers
import Papers.arxiv_2106_11505.ConeExtraction

/-!
# Semilinear Extraction and Theorem 1 (Angluin–Aspnes–Eisenstat Equivalence)

This module proves the forward direction (`⇒`) of Theorem 1 (`main.tex:574–577`, citing
Angluin–Aspnes–Eisenstat 2006/2007) and assembles the full three-way equivalence:

- `MassConservingSystem`: an abstract mass-conserving monotone transition system on `Q → ℕ`
  subsuming both population protocols (`PopulationProtocol`) and uniform memory systems
  (`UniformMemorySystem`).
- `isSemilinearSet_of_massConserving`: any predicate stably decided by a `MassConservingSystem`
  above a finite population threshold `T ≥ 1` satisfies `HasAffineSubmonoidPumping` on the
  above-threshold slice (via Dickson's lemma cube decomposition of downward-closed stable sets and
  monotone-chain submonoid pumping), and is therefore semilinear by
  `isSemilinearSet_of_hasAffineSubmonoidPumping`.
- `computableByPopulationProtocol_imp_isSemilinearSet`: every population-protocol-computable
  predicate is semilinear.
- `computableByPopulationProtocol_iff_isSemilinearSet` and
  `computableByPopulationProtocol_iff_presburgerDefinable`: **Theorem 1** (`main.tex:574–577`).
-/

public section

namespace Papers.arxiv_2106_11505

open scoped Pointwise

section MassConserving

/-- An abstract mass-conserving, spectator-monotone transition system on finite-state multiset
configurations `Q → ℕ`. Both `PopulationProtocol` and `UniformMemorySystem` instantiate this
interface. -/
structure MassConservingSystem (Q : Type*) [Fintype Q] [DecidableEq Q] where
  /-- Single transition step `c → c'`. -/
  step : (Q → ℕ) → (Q → ℕ) → Prop
  /-- Every step preserves total population size. -/
  step_sum_eq : ∀ {c c' : Q → ℕ}, step c c' → ∑ q : Q, c' q = ∑ q : Q, c q
  /-- Every step remains valid when adding spectator agents `d`. -/
  step_add_right : ∀ {c c' : Q → ℕ}, step c c' → ∀ d : Q → ℕ, step (c + d) (c' + d)

namespace MassConservingSystem

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (S : MassConservingSystem Q)

/-- Multi-step reachability in `S`. -/
@[expose] def Reach (c c' : Q → ℕ) : Prop :=
  Relation.ReflTransGen S.step c c'

/-- Reachability preserves total population size. -/
theorem reach_sum_eq {c c' : Q → ℕ} (h : S.Reach c c') :
    ∑ q : Q, c' q = ∑ q : Q, c q := by
  induction h with
  | refl => rfl
  | tail _ hst ih => exact (S.step_sum_eq hst).trans ih

/-- Reachability is monotone under adding spectator agents `d`. -/
theorem reach_add_right {c c' : Q → ℕ} (h : S.Reach c c') (d : Q → ℕ) :
    S.Reach (c + d) (c' + d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (S.step_add_right hst d)

/-- The set of configurations reachable from a fixed configuration `c` is finite. -/
theorem finite_reach (c : Q → ℕ) : { d : Q → ℕ | S.Reach c d }.Finite := by
  have hsub : { d : Q → ℕ | S.Reach c d } ⊆
      Set.pi Set.univ fun _ ↦ Set.Iic (∑ q : Q, c q) := by
    intro d hd q _
    have hle : d q ≤ ∑ r : Q, d r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
    exact (S.reach_sum_eq hd) ▸ hle
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic _).subset hsub

/-- A configuration `c` is `P`-stable if every configuration reachable from `c` satisfies `P`. -/
@[expose] def IsStable (P : (Q → ℕ) → Prop) (c : Q → ℕ) : Prop :=
  ∀ c' : Q → ℕ, S.Reach c c' → P c'

/-- Stability for a downward-closed property `P` is itself downward closed. -/
theorem isStable_of_le {P : (Q → ℕ) → Prop} (hdown : ∀ c c' : Q → ℕ, c' ≤ c → P c → P c')
    {c c' : Q → ℕ} (hc : S.IsStable P c) (hle : c' ≤ c) : S.IsStable P c' := by
  intro e hr
  let d : Q → ℕ := c - c'
  have hd : c' + d = c := by
    funext q; exact Nat.add_sub_of_le (hle q)
  have hr' : S.Reach c (e + d) := hd ▸ S.reach_add_right hr d
  exact hdown (e + d) e (fun q ↦ Nat.le_add_right _ _) (hc (e + d) hr')

/-- From `c₀`, every reachable configuration can reach a `P`-stable configuration. -/
@[expose] def StablyDecides (P : (Q → ℕ) → Prop) (c₀ : Q → ℕ) : Prop :=
  ∀ c : Q → ℕ, S.Reach c₀ c → ∃ c' : Q → ℕ, S.Reach c c' ∧ S.IsStable P c'

end MassConservingSystem

/-- **Cube Decomposition of Downward-Closed Sets (Dickson's Lemma)**:
Every downward-closed subset `D ⊆ (Q → ℕ)` is a finite union of coordinate-aligned cubes
`Cube(v, F) = { c | ∀ q ∉ F, c q = v q }`. -/
private theorem exists_finite_cube_cover {Q : Type*} [Finite Q]
    {D : Set (Q → ℕ)} (hdown : ∀ c c' : Q → ℕ, c' ≤ c → c ∈ D → c' ∈ D) :
    ∃ (m : ℕ) (v : Fin m → Q → ℕ) (F : Fin m → Finset Q),
      D = ⋃ r : Fin m, { c : Q → ℕ | ∀ q : Q, q ∉ F r → c q = v r q } := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  -- Step 1: By Dickson's lemma (`WellQuasiOrderedLE (Q → ℕ)`), `Dᶜ` has a finite basis `B`
  -- of lower bounds: `c ∈ Dᶜ ↔ ∃ b ∈ B, b ≤ c`.
  have hex_B : ∃ B : Finset (Q → ℕ),
      (∀ b ∈ B, b ∉ D) ∧ (∀ c : Q → ℕ, c ∉ D → ∃ b ∈ B, b ≤ c) := by
    by_contra hno
    push Not at hno
    -- Build a greedy sequence `f : ℕ → Q → ℕ` in `Dᶜ` with `¬ f i ≤ f j` for all `i < j`.
    have hstep : ∀ (n : ℕ) (prev : Fin n → Q → ℕ), (∀ i, prev i ∉ D) →
        ∃ c : Q → ℕ, c ∉ D ∧ ∀ i : Fin n, ¬ prev i ≤ c := by
      intro n prev hprev
      let B : Finset (Q → ℕ) := Finset.univ.image prev
      have hB : ∀ b ∈ B, b ∉ D := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
        exact hprev i
      obtain ⟨c, hcD, hc_no⟩ := hno B hB
      exact ⟨c, hcD, fun i ↦ hc_no (prev i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    let build : (n : ℕ) → { g : Fin n → Q → ℕ // (∀ i, g i ∉ D) ∧
        ∀ i j : Fin n, i < j → ¬ g i ≤ g j } :=
      Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩ fun n prev ↦
        let next := hstep n prev.1 prev.2.1
        ⟨Fin.snoc prev.1 next.choose,
          fun i ↦ by
            cases i using Fin.lastCases with
            | last => simpa using next.choose_spec.1
            | cast j => simpa using prev.2.1 j,
          fun i j hij ↦ by
            cases j using Fin.lastCases with
            | last =>
              cases i using Fin.lastCases with
              | last => exact absurd hij (lt_irrefl _)
              | cast i' => simpa using next.choose_spec.2 i'
            | cast j' =>
              cases i using Fin.lastCases with
              | last => exact absurd hij (not_lt.mpr (Nat.le_of_lt j'.isLt))
              | cast i' => simpa using prev.2.2 i' j' hij⟩
    let f : ℕ → Q → ℕ := fun n ↦ (build (n + 1)).1 (Fin.last n)
    have hf_compat : ∀ m n : ℕ, (hmn : m < n) → (build n).1 ⟨m, hmn⟩ = f m := by
      intro m n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hmn
        by_cases hmeq : m = n
        · subst hmeq
          change (build (m + 1)).1 (Fin.last m) = (build (m + 1)).1 (Fin.last m)
          rfl
        · have hlt : m < n := by omega
          have hcast : (⟨m, hmn⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
          rw [hcast]
          have hsnoc : (build (n + 1)).1 (Fin.castSucc ⟨m, hlt⟩) = (build n).1 ⟨m, hlt⟩ := by
            dsimp only [build]; exact Fin.snoc_castSucc _ _ ⟨m, hlt⟩
          rw [hsnoc]
          exact ih hlt
    have hanti : ∀ i j : ℕ, i < j → ¬ f i ≤ f j := by
      intro i j hij
      have h1 := (build (j + 1)).2.2 ⟨i, by omega⟩ (Fin.last j) hij
      rw [hf_compat i (j + 1) (by omega)] at h1
      exact h1
    have hpwo : (Set.univ : Set (Q → ℕ)).IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
    obtain ⟨g, hg_mono⟩ := hpwo.exists_monotone_subseq (f := f) (fun _ ↦ Set.mem_univ _)
    exact hanti (g 0) (g 1) (g.strictMono (by decide : 0 < 1)) (hg_mono (by decide : 0 ≤ 1))
  obtain ⟨B, hB_out, hB_cov⟩ := hex_B
  -- Step 2: `c ∈ D ↔ ∀ b ∈ B, ∃ q, c q < b q ↔ ∃ φ : B → Q, ∀ b : B, c (φ b) < b.1 (φ b)`.
  -- Each `φ : B → Q` fixes upper bounds on `Used φ := Finset.univ.image φ`, so there are finitely
  -- many tuples on `Used φ` and `F := (Used φ)ᶜ` is free!
  let M : ℕ := B.sup (fun b ↦ Finset.univ.sup b)
  let candidates : Finset ((Q → ℕ) × Finset Q) :=
    (Finset.univ : Finset (Finset Q)).biUnion fun F ↦
      (Fintype.piFinset fun q : Q ↦ if q ∈ F then ({0} : Finset ℕ) else Finset.range (M + 1)).image
        fun v ↦ (v, F)
  let good : Finset ((Q → ℕ) × Finset Q) :=
    candidates.filter fun p ↦ ∀ c : Q → ℕ, (∀ q : Q, q ∉ p.2 → c q = p.1 q) → c ∈ D
  let e : Fin good.card ≃ { p // p ∈ good } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe good)).symm
  refine ⟨good.card, fun r ↦ (e r).1.1, fun r ↦ (e r).1.2, ?_⟩
  ext c
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hcD
    -- For every `b ∈ B`, `¬ b ≤ c`, so pick `φ b : Q` with `c (φ b) < b (φ b)`.
    have hex_q : ∀ b : { b // b ∈ B }, ∃ q : Q, c q < b.1 q := by
      intro ⟨b, hb⟩
      have hnotle : ¬ b ≤ c := fun hle ↦ hB_out b hb (hdown c b hle hcD)
      rw [Pi.le_def] at hnotle
      push Not at hnotle
      exact hnotle
    choose φ hφ using hex_q
    let Used : Finset Q := Finset.univ.image φ
    let F : Finset Q := Usedᶜ
    let v : Q → ℕ := fun q ↦ if q ∈ F then 0 else c q
    have hv_cand : (v, F) ∈ candidates := by
      refine Finset.mem_biUnion.mpr ⟨F, Finset.mem_univ F, Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro q
      by_cases hqF : q ∈ F
      · simp [v, hqF]
      · simp only [v, hqF, ↓reduceIte, Finset.mem_range]
        have hqU : q ∈ Used := by simpa [F] using hqF
        rcases Finset.mem_image.mp hqU with ⟨b, _, rfl⟩
        have hlt := hφ b
        have h1 : b.1 (φ b) ≤ Finset.univ.sup b.1 := Finset.le_sup (Finset.mem_univ (φ b))
        have h2 : Finset.univ.sup b.1 ≤ M := Finset.le_sup (f := fun b ↦ Finset.univ.sup b) b.2
        omega
    have hv_good : (v, F) ∈ good := by
      refine Finset.mem_filter.mpr ⟨hv_cand, fun c' hc' ↦ ?_⟩
      by_contra hc'notD
      obtain ⟨b, hbB, hble⟩ := hB_cov c' hc'notD
      let q := φ ⟨b, hbB⟩
      have hqnotF : q ∉ F := by
        simp only [F, Finset.mem_compl, not_not, Used]
        exact Finset.mem_image_of_mem φ (Finset.mem_univ (⟨b, hbB⟩ : { x // x ∈ B }))
      have hc'q : c' q = c q := by
        rw [hc' q hqnotF]
        simp [v, hqnotF]
      have hlt : c q < b q := hφ ⟨b, hbB⟩
      have hge : b q ≤ c' q := hble q
      omega
    refine ⟨e.symm ⟨(v, F), hv_good⟩, fun q hqF ↦ ?_⟩
    simp only [Equiv.apply_symm_apply] at hqF ⊢
    simp [v, hqF]
  · rintro ⟨r, hr⟩
    exact (Finset.mem_filter.mp (e r).2).2 c hr

/-- **Core Pumping + Finite Coset Cover Theorem for `MassConservingSystem`**:
Suppose `S` is a mass-conserving monotone transition system on `Q → ℕ`, `init : (Α → ℕ) →+ (Q → ℕ)`
is an additive initialization map, `P_true` and `P_false` are downward-closed configuration
properties that are mutually exclusive on every configuration of size `≥ T`, and
`S` stably decides `Y` vs `Yᶜ` via `P_true` vs `P_false` on all inputs `x` with `T ≤ ∑ a, x a`.
Then `Y ∩ { x | T ≤ ∑ a, x a }` satisfies `HasAffineSubmonoidPumping` (via `Α ≃ Fin d`),
and `Y` is semilinear! -/
theorem isSemilinearSet_of_massConserving {Α Q : Type*} [Fintype Α]
    [Fintype Q] [DecidableEq Q] (S : MassConservingSystem Q)
    (init : (Α → ℕ) →+ (Q → ℕ))
    (hinit_sum : ∀ x : Α → ℕ, ∑ q : Q, init x q = ∑ a : Α, x a)
    {P_true P_false : (Q → ℕ) → Prop}
    (hdown_true : ∀ c c' : Q → ℕ, c' ≤ c → P_true c → P_true c')
    (hdown_false : ∀ c c' : Q → ℕ, c' ≤ c → P_false c → P_false c')
    {T : ℕ}
    (hdisj_P : ∀ c : Q → ℕ, T ≤ ∑ q : Q, c q → ¬ (P_true c ∧ P_false c))
    {Y : Set (Α → ℕ)}
    (hdec : ∀ x : Α → ℕ, T ≤ ∑ a : Α, x a →
      (x ∈ Y → S.StablyDecides P_true (init x)) ∧
      (x ∉ Y → S.StablyDecides P_false (init x))) :
    IsSemilinearSet Y := by
  classical
  -- Reindex `Α` to `Fin (Fintype.card Α)` via `e : Α ≃ Fin d`.
  let d := Fintype.card Α
  let e : Α ≃ Fin d := Fintype.equivFin Α
  let pull : (Fin d → ℕ) →+ (Α → ℕ) :=
    { toFun := fun x a ↦ x (e a)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let push : (Α → ℕ) →+ (Fin d → ℕ) :=
    { toFun := fun x i ↦ x (e.symm i)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hpush_pull : ∀ x : Fin d → ℕ, push (pull x) = x := fun x ↦ by funext i; simp [push, pull]
  have hpull_push : ∀ x : Α → ℕ, pull (push x) = x := fun x ↦ by funext a; simp [push, pull]
  let initF : (Fin d → ℕ) →+ (Q → ℕ) := init.comp pull
  have hinitF_sum : ∀ x : Fin d → ℕ, ∑ q : Q, initF x q = ∑ i : Fin d, x i := by
    intro x
    change ∑ q : Q, init (pull x) q = ∑ i : Fin d, x i
    rw [hinit_sum]
    exact Fintype.sum_equiv e (fun a ↦ x (e a)) x fun _ ↦ rfl
  let YF : Set (Fin d → ℕ) := { x : Fin d → ℕ | pull x ∈ Y ∧ T ≤ ∑ i : Fin d, x i }
  -- Cube decompositions of the downward-closed sets `IsStable P_true` and `IsStable P_false`.
  obtain ⟨mT, vT, FT, hcovT⟩ := exists_finite_cube_cover (D := { c | S.IsStable P_true c })
    (fun c c' hle hc ↦ S.isStable_of_le hdown_true hc hle)
  obtain ⟨mF, vF, FF, hcovF⟩ := exists_finite_cube_cover (D := { c | S.IsStable P_false c })
    (fun c c' hle hc ↦ S.isStable_of_le hdown_false hc hle)
  -- Helper: from `StablyDecides P_true (initF x)` and `StablyDecides P_false (initF x)` with
  -- `T ≤ ∑ i, x i`, we get a contradiction (mutual exclusion of reachably-stable sets).
  have hnot_both : ∀ x : Fin d → ℕ, T ≤ ∑ i : Fin d, x i →
      ∀ c : Q → ℕ, S.Reach (initF x) c →
        (S.IsStable P_true c → ¬ S.StablyDecides P_false (initF x)) ∧
        (S.IsStable P_false c → ¬ S.StablyDecides P_true (initF x)) := by
    intro x hxT c hrc
    constructor
    · intro hstT hdecF
      obtain ⟨c', hcc', hstF⟩ := hdecF c hrc
      have htot : T ≤ ∑ q : Q, c' q := by
        rw [S.reach_sum_eq (Relation.ReflTransGen.trans hrc hcc'), hinitF_sum]; exact hxT
      exact hdisj_P c' htot ⟨hstT c' hcc', hstF c' Relation.ReflTransGen.refl⟩
    · intro hstF hdecT
      obtain ⟨c', hcc', hstT⟩ := hdecT c hrc
      have htot : T ≤ ∑ q : Q, c' q := by
        rw [S.reach_sum_eq (Relation.ReflTransGen.trans hrc hcc'), hinitF_sum]; exact hxT
      exact hdisj_P c' htot ⟨hstT c' Relation.ReflTransGen.refl, hstF c' hcc'⟩
  -- Core generic pumping + finite coset cover lemma for an above-threshold slice
  -- `W ⊆ { m : Fin k → ℕ | T ≤ ∑ i, (a + L m) i }` stably decided by `P_good` vs `P_bad`!
  have hcore_slice : ∀ {k : ℕ} (a : Fin d → ℕ) (L : (Fin k → ℕ) →+ (Fin d → ℕ))
      {P_good P_bad : (Q → ℕ) → Prop}
      {mc : ℕ} {vc : Fin mc → Q → ℕ} {Fc : Fin mc → Finset Q}
      (hcov : { c | S.IsStable P_good c } = ⋃ r : Fin mc, { c | ∀ q ∉ Fc r, c q = vc r q })
      (hexcl : ∀ x : Fin d → ℕ, T ≤ ∑ i : Fin d, x i →
        ∀ c : Q → ℕ, S.Reach (initF x) c → S.IsStable P_good c →
          ¬ S.StablyDecides P_bad (initF x))
      {W : Set (Fin k → ℕ)}
      (hW_large : ∀ m ∈ W, T ≤ ∑ i : Fin d, (a + L m) i)
      (hW_good : ∀ m ∈ W, S.StablyDecides P_good (initF (a + L m)))
      (hW_bad : ∀ m : Fin k → ℕ, T ≤ ∑ i : Fin d, (a + L m) i → m ∉ W →
        S.StablyDecides P_bad (initF (a + L m))),
      HasSubmonoidPumping W := by
    intro k a L P_good P_bad mc vc Fc hcov hexcl W hW_large hW_good hW_bad
    let LF : (Fin k → ℕ) →+ (Q → ℕ) := initF.comp L
    let aF : Q → ℕ := initF a
    have hinit_eq : ∀ m : Fin k → ℕ, initF (a + L m) = aF + LF m := fun m ↦ by
      simp [aF, LF, map_add]
    -- Define the pumping submonoid
    -- `M(c, r) := { m | ∃ δ, (∀ q ∉ Fc r, δ q = 0) ∧ S.Reach (c + LF m) (c + δ) }`.
    let pumpM (c : Q → ℕ) (r : Fin mc) : AddSubmonoid (Fin k → ℕ) :=
      { carrier := { m | ∃ δ : Q → ℕ, (∀ q ∉ Fc r, δ q = 0) ∧ S.Reach (c + LF m) (c + δ) }
        zero_mem' := ⟨0, fun _ _ ↦ rfl, by
          simp only [map_zero, add_zero]; exact Relation.ReflTransGen.refl⟩
        add_mem' := by
          rintro m₁ m₂ ⟨δ₁, hδ₁, hr₁⟩ ⟨δ₂, hδ₂, hr₂⟩
          refine ⟨δ₁ + δ₂, fun q hq ↦ by simp [hδ₁ q hq, hδ₂ q hq], ?_⟩
          rw [map_add, ← add_assoc]
          have h1 : S.Reach (c + LF m₁ + LF m₂) (c + δ₁ + LF m₂) := S.reach_add_right hr₁ (LF m₂)
          have h2 : S.Reach (c + LF m₂ + δ₁) (c + δ₂ + δ₁) := S.reach_add_right hr₂ δ₁
          have heq1 : c + δ₁ + LF m₂ = c + LF m₂ + δ₁ := by abel
          have heq2 : c + δ₂ + δ₁ = c + (δ₁ + δ₂) := by abel
          rw [heq1] at h1
          rw [heq2] at h2
          exact Relation.ReflTransGen.trans h1 h2 }
    -- Soundness: if `m₀ ∈ W`, `S.Reach (initF (a + L m₀)) c`, and `c` lies in cube `r`, then
    -- `m₀ +ᵥ pumpM c r ⊆ W`!
    have hcoset_sub : ∀ (m₀ : Fin k → ℕ) (c : Q → ℕ) (r : Fin mc),
        m₀ ∈ W → S.Reach (initF (a + L m₀)) c → (∀ q ∉ Fc r, c q = vc r q) →
        m₀ +ᵥ (pumpM c r : Set (Fin k → ℕ)) ⊆ W := by
      intro m₀ c r hm₀ hrc hcr z hz
      rcases hz with ⟨m, ⟨δ, hδ, hrδ⟩, rfl⟩
      have hlarge : T ≤ ∑ i : Fin d, (a + L (m₀ + m)) i := by
        have hle : ∀ i : Fin d, (a + L m₀) i ≤ (a + L (m₀ + m)) i := by
          intro i; simp [map_add]
        exact le_trans (hW_large m₀ hm₀) (Finset.sum_le_sum fun i _ ↦ hle i)
      have hreach_tot : S.Reach (initF (a + L (m₀ + m))) (c + δ) := by
        have heq : initF (a + L (m₀ + m)) = initF (a + L m₀) + LF m := by
          simp [LF, map_add, add_assoc]
        rw [heq]
        exact Relation.ReflTransGen.trans (S.reach_add_right hrc (LF m)) hrδ
      have hstab_cd : S.IsStable P_good (c + δ) := by
        have hmem : c + δ ∈ ⋃ r' : Fin mc, { d | ∀ q ∉ Fc r', d q = vc r' q } := by
          refine Set.mem_iUnion.mpr ⟨r, fun q hq ↦ ?_⟩
          simp [hcr q hq, hδ q hq]
        rw [← hcov] at hmem
        exact hmem
      by_contra hzW
      exact hexcl (a + L (m₀ + m)) hlarge (c + δ) hreach_tot hstab_cd (hW_bad _ hlarge hzW)
    -- Monotone-chain pumping lemma: for ANY sequence `f : ℕ → Fin k → ℕ` in `W`, there exist
    -- `i < j` with `f i ≤ f j`, a reachable configuration `c` from `initF (a + L (f i))`, and a
    -- cube index `r` with `c ∈ Cube(r)` and `f j - f i ∈ pumpM c r`!
    have hchain_pump : ∀ f : ℕ → Fin k → ℕ, (∀ n, f n ∈ W) →
        ∃ (i j : ℕ), i < j ∧ f i ≤ f j ∧
          ∃ (c : Q → ℕ) (r : Fin mc),
            S.Reach (initF (a + L (f i))) c ∧ (∀ q ∉ Fc r, c q = vc r q) ∧
            (f j - f i) ∈ pumpM c r := by
      intro f hfW
      have hpwo_k : (Set.univ : Set (Fin k → ℕ)).IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
      obtain ⟨g, hg_mono⟩ := hpwo_k.exists_monotone_subseq (f := f) (fun _ ↦ Set.mem_univ _)
      -- Build a chain of `P_good`-stable configurations `c_n` with
      -- `S.Reach (initF (a + L (f (g 0)))) (c 0)` and
      -- `S.Reach (c n + LF (f (g (n + 1)) - f (g n))) (c (n + 1))`.
      have h0 := hW_good (f (g 0)) (hfW (g 0)) (initF (a + L (f (g 0))))
        Relation.ReflTransGen.refl
      let chain : (n : ℕ) → { c : Q → ℕ // S.IsStable P_good c ∧
          S.Reach (initF (a + L (f (g n)))) c } :=
        Nat.rec ⟨h0.choose, h0.choose_spec.2, h0.choose_spec.1⟩ fun n prev ↦
          let Δ : Fin k → ℕ := f (g (n + 1)) - f (g n)
          let hadd : f (g n) + Δ = f (g (n + 1)) := by
            funext t; exact Nat.add_sub_of_le (hg_mono (Nat.le_succ n) t)
          let hreach_mid : S.Reach (initF (a + L (f (g (n + 1))))) (prev.1 + LF Δ) := by
            have heq : initF (a + L (f (g (n + 1)))) = initF (a + L (f (g n))) + LF Δ := by
              rw [← hadd]; simp [LF, map_add, add_assoc]
            rw [heq]
            exact S.reach_add_right prev.2.2 (LF Δ)
          let hnext := hW_good (f (g (n + 1))) (hfW (g (n + 1))) (prev.1 + LF Δ) hreach_mid
          ⟨hnext.choose, hnext.choose_spec.2,
            Relation.ReflTransGen.trans hreach_mid hnext.choose_spec.1⟩
      -- Note the one-step transition along the chain!
      have hchain_step : ∀ n : ℕ,
          S.Reach ((chain n).1 + LF (f (g (n + 1)) - f (g n))) (chain (n + 1)).1 := by
        intro n
        have hadd : f (g n) + (f (g (n + 1)) - f (g n)) = f (g (n + 1)) := by
          funext t; exact Nat.add_sub_of_le (hg_mono (Nat.le_succ n) t)
        have hreach_mid : S.Reach (initF (a + L (f (g (n + 1)))))
            ((chain n).1 + LF (f (g (n + 1)) - f (g n))) := by
          have heq : initF (a + L (f (g (n + 1)))) =
              initF (a + L (f (g n))) + LF (f (g (n + 1)) - f (g n)) := by
            conv_lhs => rw [← hadd]
            simp [LF, map_add, add_assoc]
          rw [heq]
          exact S.reach_add_right (chain n).2.2 (LF (f (g (n + 1)) - f (g n)))
        exact (hW_good (f (g (n + 1))) (hfW (g (n + 1)))
          ((chain n).1 + LF (f (g (n + 1)) - f (g n))) hreach_mid).choose_spec.1
      -- Multi-step reachability along the chain: for `a ≤ b`,
      -- `S.Reach ((chain a).1 + LF (f (g b) - f (g a))) (chain b).1`.
      have hchain_reach : ∀ a' b' : ℕ, a' ≤ b' →
          S.Reach ((chain a').1 + LF (f (g b') - f (g a'))) (chain b').1 := by
        intro a' b' hab
        induction hab with
        | refl =>
          have hzero : f (g a') - f (g a') = 0 := by funext t; exact Nat.sub_self _
          rw [hzero, map_zero, add_zero]
          exact Relation.ReflTransGen.refl
        | @step b' hab ih =>
          have hsplit : f (g (b' + 1)) - f (g a') =
              (f (g b') - f (g a')) + (f (g (b' + 1)) - f (g b')) := by
            funext t
            have h1 : f (g a') t ≤ f (g b') t := hg_mono hab t
            have h2 : f (g b') t ≤ f (g (b' + 1)) t := hg_mono (Nat.le_succ b') t
            simp only [Pi.add_apply, Pi.sub_apply]
            omega
          have hLF : LF (f (g (b' + 1)) - f (g a')) =
              LF (f (g b') - f (g a')) + LF (f (g (b' + 1)) - f (g b')) := by
            rw [hsplit, map_add]
          have heq : (chain a').1 + LF (f (g (b' + 1)) - f (g a')) =
              ((chain a').1 + LF (f (g b') - f (g a'))) + LF (f (g (b' + 1)) - f (g b')) := by
            rw [hLF]; abel
          rw [heq]
          exact Relation.ReflTransGen.trans
            (S.reach_add_right ih (LF (f (g (b' + 1)) - f (g b'))))
            (hchain_step b')
      -- Assign each `n` a cube index `r n : Fin mc` covering `(chain n).1`.
      have hr_ex : ∀ n : ℕ, ∃ r : Fin mc, ∀ q ∉ Fc r, (chain n).1 q = vc r q := by
        intro n
        have hmem : (chain n).1 ∈ { c | S.IsStable P_good c } := (chain n).2.1
        rw [hcov] at hmem
        exact Set.mem_iUnion.mp hmem
      choose rSeq hrSeq using hr_ex
      -- Pigeonhole on `Fin mc` + Dickson on `Q → ℕ`!
      have hpwo_Q : (Set.univ : Set (Q → ℕ)).IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
      obtain ⟨h, hh_mono⟩ := hpwo_Q.exists_monotone_subseq (f := fun n ↦ (chain n).1)
        (fun _ ↦ Set.mem_univ _)
      -- By finite pigeonhole on `rSeq ∘ h : ℕ → Fin mc`, two indices `u < v` share the same cube.
      have hpig : ∃ u v : ℕ, u < v ∧ rSeq (h u) = rSeq (h v) := by
        have hnotinj : ¬ Function.Injective (fun n : Fin (mc + 1) ↦ rSeq (h n.val)) := by
          intro hinj
          have hle := Fintype.card_le_of_injective _ hinj
          simp at hle
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨u, v, heq, hne⟩ := hnotinj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨u.val, v.val, hlt, heq⟩
        · exact ⟨v.val, u.val, hgt, heq.symm⟩
      obtain ⟨u, v, huv, hr_eq⟩ := hpig
      let a' := h u
      let b' := h v
      have hab : a' < b' := h.strictMono huv
      have hca_le_cb : (chain a').1 ≤ (chain b').1 := hh_mono (le_of_lt huv)
      let δ : Q → ℕ := (chain b').1 - (chain a').1
      have hδ_eq : (chain a').1 + δ = (chain b').1 := by
        funext q; exact Nat.add_sub_of_le (hca_le_cb q)
      have hδ_supp : ∀ q ∉ Fc (rSeq a'), δ q = 0 := by
        intro q hq
        have h1 := hrSeq a' q hq
        have h2 := hrSeq b' q (hr_eq ▸ hq)
        rw [hr_eq] at h1
        have : (chain a').1 q = (chain b').1 q := h1.trans h2.symm
        simp [δ, this]
      refine ⟨g a', g b', g.strictMono hab, hg_mono (le_of_lt hab), (chain a').1, rSeq a',
        (chain a').2.2, hrSeq a', δ, hδ_supp, ?_⟩
      rw [hδ_eq]
      exact hchain_reach a' b' (le_of_lt hab)
    -- Assemble both parts of `HasSubmonoidPumping W`!
    refine ⟨?_, ?_⟩
    · -- Part 1: Finite coset cover of `W` (by contradiction via greedy avoidance!).
      by_contra hno_cov
      -- For any finite list `xs : List (Fin k → ℕ)` of points in `W`, the union of all cosets
      -- `x +ᵥ pumpM c r` over `x ∈ xs`, `S.Reach (initF (a + L x)) c`, and `c ∈ Cube(r)` is a
      -- finite union of cosets `⊆ W`, hence cannot cover `W`!
      have hstep_greedy : ∀ (n : ℕ) (prev : Fin n → Fin k → ℕ), (∀ i, prev i ∈ W) →
          ∃ z ∈ W, ∀ (i : Fin n) (c : Q → ℕ) (r : Fin mc),
            S.Reach (initF (a + L (prev i))) c → (∀ q ∉ Fc r, c q = vc r q) →
            z ∉ prev i +ᵥ (pumpM c r : Set (Fin k → ℕ)) := by
        intro n prev hprev
        by_contra hall
        push Not at hall
        -- Assemble the finite index set of all triples `(i, c, r)`!
        let reachFin (i : Fin n) : Finset (Q → ℕ) :=
          (S.finite_reach (initF (a + L (prev i)))).toFinset
        let triples : Finset (Fin n × (Q → ℕ) × Fin mc) :=
          (Finset.univ : Finset (Fin n)).biUnion fun i ↦
            (reachFin i).biUnion fun c ↦
              ((Finset.univ : Finset (Fin mc)).filter fun r ↦ ∀ q ∉ Fc r, c q = vc r q).image
                fun r ↦ (i, c, r)
        let eT : Fin triples.card ≃ { t // t ∈ triples } :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe triples)).symm
        apply hno_cov
        refine ⟨triples.card, fun t ↦ prev (eT t).1.1,
          fun t ↦ pumpM (eT t).1.2.1 (eT t).1.2.2, ?_⟩
        ext z
        simp only [Set.mem_iUnion]
        constructor
        · intro hzW
          obtain ⟨i, c, r, hrc, hcr, hz_cos⟩ := hall z hzW
          have ht_mem : (i, c, r) ∈ triples := by
            refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_biUnion.mpr ⟨c, (S.finite_reach _).mem_toFinset.mpr hrc,
                Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hcr⟩, rfl⟩⟩⟩
          exact ⟨eT.symm ⟨(i, c, r), ht_mem⟩, by simpa using hz_cos⟩
        · rintro ⟨t, hzt⟩
          have ht := (eT t).2
          rcases Finset.mem_biUnion.mp ht with ⟨i, _, hi⟩
          rcases Finset.mem_biUnion.mp hi with ⟨c, hc, hcr'⟩
          rcases Finset.mem_image.mp hcr' with ⟨r, hr, hpair⟩
          have hrc : S.Reach (initF (a + L (prev (eT t).1.1))) (eT t).1.2.1 := by
            rw [← hpair]; exact (S.finite_reach _).mem_toFinset.mp hc
          have hcr : ∀ q ∉ Fc (eT t).1.2.2, (eT t).1.2.1 q = vc (eT t).1.2.2 q := by
            rw [← hpair]; exact (Finset.mem_filter.mp hr).2
          exact hcoset_sub _ _ _ (hprev _) hrc hcr hzt
      -- Build the greedy infinite sequence `f : ℕ → Fin k → ℕ` in `W`!
      let greedy : (n : ℕ) → { g : Fin n → Fin k → ℕ // (∀ i, g i ∈ W) ∧
          ∀ (i j : Fin n), i < j → ∀ (c : Q → ℕ) (r : Fin mc),
            S.Reach (initF (a + L (g i))) c → (∀ q ∉ Fc r, c q = vc r q) →
            g j ∉ g i +ᵥ (pumpM c r : Set (Fin k → ℕ)) } :=
        Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩ fun n prev ↦
          let next := hstep_greedy n prev.1 prev.2.1
          ⟨Fin.snoc prev.1 next.choose,
            fun i ↦ by
              cases i using Fin.lastCases with
              | last => simpa using next.choose_spec.1
              | cast j => simpa using prev.2.1 j,
            fun i j hij c r hrc hcr ↦ by
              cases j using Fin.lastCases with
              | last =>
                cases i using Fin.lastCases with
                | last => exact absurd hij (lt_irrefl _)
                | cast i' =>
                  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hrc ⊢
                  exact next.choose_spec.2 i' c r hrc hcr
              | cast j' =>
                cases i using Fin.lastCases with
                | last => exact absurd hij (not_lt.mpr (Nat.le_of_lt j'.isLt))
                | cast i' =>
                  simp only [Fin.snoc_castSucc] at hrc ⊢
                  exact prev.2.2 i' j' hij c r hrc hcr⟩
      let f : ℕ → Fin k → ℕ := fun n ↦ (greedy (n + 1)).1 (Fin.last n)
      have hf_compat : ∀ m n : ℕ, (hmn : m < n) → (greedy n).1 ⟨m, hmn⟩ = f m := by
        intro m n
        induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro hmn
          by_cases hmeq : m = n
          · subst hmeq; rfl
          · have hlt : m < n := by omega
            have hcast : (⟨m, hmn⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
            rw [hcast]
            have hsnoc : (greedy (n + 1)).1 (Fin.castSucc ⟨m, hlt⟩) = (greedy n).1 ⟨m, hlt⟩ := by
              dsimp only [greedy]; exact Fin.snoc_castSucc _ _ ⟨m, hlt⟩
            rw [hsnoc]
            exact ih hlt
      have hfW : ∀ n, f n ∈ W := fun n ↦ (greedy (n + 1)).2.1 (Fin.last n)
      obtain ⟨i, j, hij, hle_ij, c, r, hrc, hcr, hdiff_M⟩ := hchain_pump f hfW
      have hnot_mem := (greedy (j + 1)).2.2 ⟨i, by omega⟩ (Fin.last j) hij c r
        (by rw [hf_compat i (j + 1) (by omega)]; exact hrc) hcr
      rw [hf_compat i (j + 1) (by omega)] at hnot_mem
      apply hnot_mem
      refine ⟨f j - f i, hdiff_M, ?_⟩
      funext t
      exact Nat.add_sub_of_le (hle_ij t)
    · -- Part 2: Monotone-sequence submonoid pumping for `W`.
      intro f hfW
      obtain ⟨i, j, hij, hle_ij, c, r, hrc, hcr, hdiff_M⟩ := hchain_pump f hfW
      exact ⟨i, j, hij, hle_ij, pumpM c r, hdiff_M,
        fun m hm ↦ hcoset_sub (f i) c r (hfW i) hrc hcr ⟨m, hm, rfl⟩⟩
  -- Prove `HasAffineSubmonoidPumping YF`!
  have hYF_pump : HasAffineSubmonoidPumping YF := by
    intro k a L
    constructor
    · -- Positive side `{ m | a + L m ∈ YF }`: every element is automatically `≥ T`!
      refine hcore_slice a L hcovT (fun x hxT c hrc hstT ↦ (hnot_both x hxT c hrc).1 hstT)
        (W := { m : Fin k → ℕ | a + L m ∈ YF })
        (fun m hm ↦ hm.2)
        (fun m hm ↦ (hdec (pull (a + L m)) (by
          rw [← hinit_sum, show init (pull (a + L m)) = initF (a + L m) from rfl, hinitF_sum]
          exact hm.2)).1 hm.1)
        (fun m hmT hmNYF ↦ (hdec (pull (a + L m)) (by
          rw [← hinit_sum, show init (pull (a + L m)) = initF (a + L m) from rfl, hinitF_sum]
          exact hmT)).2 (fun hY ↦ hmNYF ⟨hY, hmT⟩))
    · -- Complement side `Zᶜ = Small ∪ LargeBad`, where `Small = { m | ∑ i, (a + L m) i < T }`
      -- and `LargeBad = { m | T ≤ ∑ i, (a + L m) i ∧ pull (a + L m) ∉ Y }`.
      let Zc : Set (Fin k → ℕ) := { m : Fin k → ℕ | a + L m ∉ YF }
      let Small : Set (Fin k → ℕ) := { m : Fin k → ℕ | ∑ i : Fin d, (a + L m) i < T }
      let LargeBad : Set (Fin k → ℕ) :=
        { m : Fin k → ℕ | T ≤ ∑ i : Fin d, (a + L m) i ∧ pull (a + L m) ∉ Y }
      have hZc_eq : Zc = Small ∪ LargeBad := by
        ext m
        simp only [Zc, Small, LargeBad, YF, Set.mem_union, Set.mem_ofPred_eq, not_and]
        by_cases hT : T ≤ ∑ i : Fin d, (a + L m) i
        · constructor
          · intro h; right; exact ⟨hT, fun hY ↦ h hY hT⟩
          · rintro (hlt | ⟨_, hNY⟩)
            · omega
            · intro hY; exact absurd hY hNY
        · constructor
          · intro _; left; omega
          · intro _ _ h; exact absurd h hT
      -- `LargeBad` satisfies `HasSubmonoidPumping` directly by `hcore_slice`!
      have hLB_pump : HasSubmonoidPumping LargeBad :=
        hcore_slice a L hcovF (fun x hxT c hrc hstF ↦ (hnot_both x hxT c hrc).2 hstF)
          (W := LargeBad)
          (fun _ hm ↦ hm.1)
          (fun m hm ↦ (hdec (pull (a + L m)) (by
            rw [← hinit_sum, show init (pull (a + L m)) = initF (a + L m) from rfl, hinitF_sum]
            exact hm.1)).2 hm.2)
          (fun m hmT hmNLB ↦ (hdec (pull (a + L m)) (by
            rw [← hinit_sum, show init (pull (a + L m)) = initF (a + L m) from rfl, hinitF_sum]
            exact hmT)).1 (by
              by_contra hNY
              exact hmNLB ⟨hmT, hNY⟩))
      -- `Small` is a finite union of cosets of `Ker_L := { w | L w = 0 }`!
      let KerL : AddSubmonoid (Fin k → ℕ) :=
        { carrier := { w | L w = 0 }
          zero_mem' := L.map_zero
          add_mem' := fun {u v} hu hv ↦ by
            change L (u + v) = 0; rw [map_add, hu, hv, add_zero] }
      have hSmall_coset : ∀ m ∈ Small, m +ᵥ (KerL : Set (Fin k → ℕ)) ⊆ Small := by
        intro m hm z ⟨w, hw, hzw⟩
        rw [← hzw]
        change ∑ i : Fin d, (a + L (m + w)) i < T
        rw [map_add, hw, add_zero]
        exact hm
      have hSmall_cov : ∃ (nS : ℕ) (xS : Fin nS → Fin k → ℕ),
          Small = ⋃ i : Fin nS, xS i +ᵥ (KerL : Set (Fin k → ℕ)) := by
        let active : Finset (Fin k) := Finset.univ.filter fun t ↦ L (Pi.single t 1) ≠ 0
        let box : Finset (Fin k → ℕ) :=
          (Fintype.piFinset fun t : Fin k ↦
            if t ∈ active then Finset.range T else ({0} : Finset ℕ)).filter fun m ↦ m ∈ Small
        let eB : Fin box.card ≃ { m // m ∈ box } :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe box)).symm
        refine ⟨box.card, fun i ↦ (eB i).1, ?_⟩
        ext m
        simp only [Set.mem_iUnion]
        constructor
        · intro hmS
          let u : Fin k → ℕ := fun t ↦ if t ∈ active then m t else 0
          let w : Fin k → ℕ := fun t ↦ if t ∈ active then 0 else m t
          have hmw : u + w = m := by funext t; simp [u, w]; split_ifs <;> omega
          have hwK : w ∈ KerL := by
            have hw_sum : w = ∑ t : Fin k, w t • Pi.single t 1 := by
              funext s; simp [Finset.sum_apply, Pi.single_apply]
            change L w = 0
            rw [hw_sum, map_sum]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            by_cases ht : t ∈ active
            · simp [w, ht]
            · have hLt : L (Pi.single t 1) = 0 := by simpa [active] using ht
              rw [map_nsmul, hLt, smul_zero]
          have huS : u ∈ Small := by
            have : L m = L u := by rw [← hmw, map_add, hwK, add_zero]
            change ∑ i : Fin d, (a + L u) i < T
            rw [← this]; exact hmS
          have hu_box : u ∈ box := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦ ?_, huS⟩
            by_cases ht : t ∈ active
            · simp only [u, ht, ↓reduceIte, Finset.mem_range]
              have hne : L (Pi.single t 1) ≠ 0 := (Finset.mem_filter.mp ht).2
              have hex_i : ∃ i : Fin d, 0 < L (Pi.single t 1) i := by
                by_contra h0; push Not at h0
                apply hne; funext i; exact Nat.le_zero.mp (h0 i)
              obtain ⟨i₀, hi₀⟩ := hex_i
              have hle_m : m t • L (Pi.single t 1) ≤ L m := by
                have h1 : m t • Pi.single t 1 ≤ m := by
                  intro s; by_cases hs : s = t <;> simp [hs]
                have h2 : L (m t • Pi.single t 1) ≤ L m := by
                  have hsub : m t • Pi.single t 1 + (m - m t • Pi.single t 1) = m := by
                    funext s; exact Nat.add_sub_of_le (h1 s)
                  conv_rhs => rw [← hsub]
                  rw [map_add]
                  intro r; exact Nat.le_add_right _ _
                rwa [map_nsmul] at h2
              have hle1 : m t ≤ (a + L m) i₀ := by
                have := hle_m i₀
                simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
                have hmul : m t ≤ m t * L (Pi.single t 1) i₀ := Nat.le_mul_of_pos_right _ hi₀
                omega
              have hle2 : (a + L m) i₀ ≤ ∑ i : Fin d, (a + L m) i :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
              have hltT : ∑ i : Fin d, (a + L m) i < T := hmS
              omega
            · simp [u, ht]
          refine ⟨eB.symm ⟨u, hu_box⟩, w, hwK, ?_⟩
          simpa using hmw
        · rintro ⟨i, hw⟩
          exact hSmall_coset _ (Finset.mem_filter.mp (eB i).2).2 hw
      obtain ⟨nS, xS, hSmall_eq⟩ := hSmall_cov
      obtain ⟨nL, xL, ML, hLB_eq⟩ := hLB_pump.1
      refine ⟨?_, ?_⟩
      · -- Finite coset cover of `Zc = Small ∪ LargeBad`.
        refine ⟨nS + nL,
          fun idx ↦ if h : idx.val < nS then xS ⟨idx.val, h⟩ else xL ⟨idx.val - nS, by omega⟩,
          fun idx ↦ if h : idx.val < nS then KerL else ML ⟨idx.val - nS, by omega⟩, ?_⟩
        change Zc = _
        rw [hZc_eq, hSmall_eq, hLB_eq]
        ext z
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
          · refine ⟨⟨i.val, by omega⟩, ?_⟩
            simpa [i.isLt] using hi
          · refine ⟨⟨nS + j.val, by omega⟩, ?_⟩
            have hnot : ¬ nS + j.val < nS := by omega
            simpa [hnot, Nat.add_sub_cancel_left] using hj
        · rintro ⟨idx, hidx⟩
          by_cases hlt : idx.val < nS
          · left; exact ⟨⟨idx.val, hlt⟩, by simpa [hlt] using hidx⟩
          · right; exact ⟨⟨idx.val - nS, by omega⟩, by simpa [hlt] using hidx⟩
      · -- Monotone-sequence submonoid pumping for `Zc`.
        intro f hfZc
        by_cases hinf_S : ∀ N : ℕ, ∃ n ≥ N, f n ∈ Small
        · -- Infinitely many indices land in `Small`: extract subsequence in `Small`.
          let pick : ℕ → ℕ :=
            Nat.rec (hinf_S 0).choose fun _ prev ↦ (hinf_S (prev + 1)).choose
          have hpick_strict : StrictMono pick :=
            strictMono_nat_of_lt_succ fun n ↦
              Nat.lt_of_succ_le (hinf_S (pick n + 1)).choose_spec.1
          have hpick_S : ∀ n, f (pick n) ∈ Small := fun n ↦ by
            cases n with
            | zero => exact (hinf_S 0).choose_spec.2
            | succ n => exact (hinf_S (pick n + 1)).choose_spec.2
          have hpwo : (Set.univ : Set (Fin k → ℕ)).IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
          obtain ⟨g, hg_mono⟩ := hpwo.exists_monotone_subseq (f := fun n ↦ f (pick n))
            (fun _ ↦ Set.mem_univ _)
          -- Values `L (f (pick (g n)))` lie in the finite box `{ y | ∑ i, y i < T }`!
          have hfin_box : { y : Fin d → ℕ | ∑ i : Fin d, y i < T }.Finite := by
            refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iio T).subset fun y hy i _ ↦ ?_
            have h1 : y i ≤ ∑ j : Fin d, y j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            exact lt_of_le_of_lt h1 hy
          have hval_in : ∀ n, L (f (pick (g n))) ∈ hfin_box.toFinset := by
            intro n
            rw [hfin_box.mem_toFinset]
            have hS := hpick_S (g n)
            have hle : ∑ i : Fin d, L (f (pick (g n))) i ≤
                ∑ i : Fin d, (a + L (f (pick (g n)))) i :=
              Finset.sum_le_sum fun i _ ↦ Nat.le_add_left _ _
            exact lt_of_le_of_lt hle hS
          have hpig : ∃ u v : ℕ, u < v ∧ L (f (pick (g u))) = L (f (pick (g v))) := by
            let B := hfin_box.toFinset
            have hnotinj : ¬ Function.Injective (fun n : Fin (B.card + 1) ↦
                (⟨L (f (pick (g n.val))), hval_in n.val⟩ : { y // y ∈ B })) := by
              intro hinj
              have hle := Fintype.card_le_of_injective _ hinj
              simp at hle
            rw [Function.Injective] at hnotinj
            push Not at hnotinj
            obtain ⟨u, v, heq, hne⟩ := hnotinj
            have heq' : L (f (pick (g u.val))) = L (f (pick (g v.val))) := congrArg Subtype.val heq
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact ⟨u.val, v.val, hlt, heq'⟩
            · exact ⟨v.val, u.val, hgt, heq'.symm⟩
          obtain ⟨u, v, huv, hL_eq⟩ := hpig
          have hle_uv : f (pick (g u)) ≤ f (pick (g v)) := hg_mono (le_of_lt huv)
          have hdiff_K : f (pick (g v)) - f (pick (g u)) ∈ KerL := by
            have hadd : f (pick (g u)) + (f (pick (g v)) - f (pick (g u))) = f (pick (g v)) := by
              funext t; exact Nat.add_sub_of_le (hle_uv t)
            have hLadd : L (f (pick (g u))) + L (f (pick (g v)) - f (pick (g u))) =
                L (f (pick (g u))) := by
              rw [← map_add, hadd, hL_eq]
            change L (f (pick (g v)) - f (pick (g u))) = 0
            exact add_left_cancel (hLadd.trans (add_zero _).symm)
          refine ⟨pick (g u), pick (g v), hpick_strict (g.strictMono huv),
            hle_uv, KerL, hdiff_K, ?_⟩
          exact fun m hm ↦ (hZc_eq ▸ Set.subset_union_left)
            (hSmall_coset _ (hpick_S (g u)) ⟨m, hm, rfl⟩)
        · -- Only finitely many indices land in `Small`, so tail lands in `LargeBad`!
          push Not at hinf_S
          obtain ⟨N0, hN0⟩ := hinf_S
          have htail_LB : ∀ n : ℕ, f (N0 + n) ∈ LargeBad := by
            intro n
            have hz : f (N0 + n) ∈ Zc := hfZc (N0 + n)
            rw [hZc_eq] at hz
            exact hz.resolve_left (hN0 (N0 + n) (Nat.le_add_right N0 n))
          obtain ⟨i, j, hij, hle_ij, M', hdiff, hsub⟩ := hLB_pump.2 (fun n ↦ f (N0 + n)) htail_LB
          exact ⟨N0 + i, N0 + j, by omega, hle_ij, M', hdiff,
            fun m hm ↦ (hZc_eq ▸ Set.subset_union_right) (hsub m hm)⟩
  -- Apply the Leroux cone-chamber extraction theorem to `YF`!
  have hYF_semi : IsSemilinearSet YF := isSemilinearSet_of_hasAffineSubmonoidPumping hYF_pump
  -- Pull back `YF` to `Y ∩ { x | T ≤ ∑ a, x a }`, and add the finite below-threshold slice!
  have hY_large_eq : { x : Α → ℕ | x ∈ Y ∧ T ≤ ∑ a : Α, x a } = pull '' YF := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, YF]
    constructor
    · rintro ⟨hxY, hxT⟩
      refine ⟨push x, ⟨?_, ?_⟩, hpull_push x⟩
      · rwa [hpull_push]
      · have hsum : ∑ i : Fin d, push x i = ∑ a : Α, x a :=
          (Fintype.sum_equiv e.symm (fun i ↦ x (e.symm i)) x fun _ ↦ rfl)
        rwa [hsum]
    · rintro ⟨y, ⟨hyY, hyT⟩, rfl⟩
      refine ⟨hyY, ?_⟩
      have hsum : ∑ a : Α, pull y a = ∑ i : Fin d, y i :=
        Fintype.sum_equiv e (fun a ↦ y (e a)) y fun _ ↦ rfl
      rwa [hsum]
  have hY_large_semi : IsSemilinearSet { x : Α → ℕ | x ∈ Y ∧ T ≤ ∑ a : Α, x a } := by
    rw [hY_large_eq]
    exact hYF_semi.image pull
  have hY_small_fin : { x : Α → ℕ | x ∈ Y ∧ ∑ a : Α, x a < T }.Finite := by
    refine (Set.Finite.pi fun _ : Α ↦ Set.finite_Iio T).subset fun x hx a _ ↦ ?_
    have h1 : x a ≤ ∑ b : Α, x b :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    exact lt_of_le_of_lt h1 hx.2
  have hY_split : Y = { x : Α → ℕ | x ∈ Y ∧ T ≤ ∑ a : Α, x a } ∪
      { x : Α → ℕ | x ∈ Y ∧ ∑ a : Α, x a < T } := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hT : T ≤ ∑ a : Α, x a
    · simp [hT]
    · have hlt : ∑ a : Α, x a < T := by omega
      simp [hT, hlt]
  rw [hY_split]
  exact hY_large_semi.union (IsSemilinearSet.of_finite hY_small_fin)

end MassConserving

/-! ### Theorem 1: Population Protocols ↔ Semilinear ↔ Presburger Definable (`main.tex:574–577`) -/

section Theorem1

variable {Α : Type*} [Fintype Α] [DecidableEq Α]

/-- **Theorem 1 (`⇒`, `main.tex:574–577`)**: Every predicate `S : Set (Α → ℕ)` stably computable by
a population protocol is semilinear. -/
theorem computableByPopulationProtocol_imp_isSemilinearSet {S : Set (Α → ℕ)}
    (h : ComputableByPopulationProtocol S) : IsSemilinearSet S := by
  rcases h with ⟨n, P, hP⟩
  let M : MassConservingSystem (Fin n) :=
    { step := P.Step
      step_sum_eq := fun hs ↦ P.step_sum_eq hs
      step_add_right := fun hs d ↦ P.step_add_right hs d }
  refine isSemilinearSet_of_massConserving M P.initConfigHom P.sum_initConfig
    (P_true := fun c ↦ ∀ q : Fin n, 0 < c q → P.output q = true)
    (P_false := fun c ↦ ∀ q : Fin n, 0 < c q → P.output q = false)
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
    have hxne : x ≠ 0 := by
      intro h0; subst h0; simp at hx1
    exact hP x hxne

/-- **Theorem 1 (`main.tex:574–577`, Angluin–Aspnes–Eisenstat)**: A predicate `S : Set (Α → ℕ)` is
stably computable by a population protocol if and only if `S` is semilinear. -/
theorem computableByPopulationProtocol_iff_isSemilinearSet {S : Set (Α → ℕ)} :
    ComputableByPopulationProtocol S ↔ IsSemilinearSet S :=
  ⟨computableByPopulationProtocol_imp_isSemilinearSet,
   isSemilinearSet_imp_computableByPopulationProtocol⟩

/-- **Theorem 1 (Presburger Formulation, `main.tex:574–577`)**: A predicate `S : Set (Α → ℕ)` is
stably computable by a population protocol if and only if `S` is definable in first-order
Presburger arithmetic (`FirstOrder.Language.presburger`). -/
theorem computableByPopulationProtocol_iff_presburgerDefinable {S : Set (Α → ℕ)} :
    ComputableByPopulationProtocol S ↔
      (∅ : Set ℕ).Definable FirstOrder.Language.presburger S := by
  rw [computableByPopulationProtocol_iff_isSemilinearSet,
    FirstOrder.Language.presburger.definable_iff_isSemilinearSet]

end Theorem1

end Papers.arxiv_2106_11505
