module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.ZoneGraph
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Region Equivalence, Entailment, and Soundness of Pruning (`sec:entailment`, `sec:append-ent`)

This module formalizes Section 5 (Definition 5.1, Example 5.2) and the first part of Appendix C
(Definition C.1, Lemmas C.2–C.4) of Patricia Bouyer, B Srivathsan, and Vaishnavi Vishwanath,
*"Model-checking real-time systems: revisiting the alternating automaton route"*
(`arXiv:2501.17576`):

## Main definitions

* `OneATA.ConstBoundedBy`: upper bound `M ∈ ℕ` on all guard constants appearing in `A`.
* `RegionEquiv` (`def:regeq`, `main.tex:1470-1485`): bijection-based region equivalence `γ₁ ≃_M γ₂`.
* `ConfigEntails` and `NodeEntails` (`def:entailment-relation`, `main.tex:765-780`): configuration
  entailment `γ ⊑_M γ'` and zone-node entailment `(Z, IA) ⊑_M (Z', IA')`.
* `RegionSim`: function-based region simulation `γ₁ ⪯_M^{sim} γ₂`, strictly implied by `⊑_M` and
  closed under both timed and discrete 1-ATA transitions.

## Main results

* **Lemma C.2 (`lem:configb`, `main.tex:1504-1512`)**:
  - `regionEquiv_timed_step`: literal preservation of `≃_M` under timed transitions.
  - `configb_literal_counterexample`: concrete 3-location 1-ATA showing that literal bijection-based
    `≃_M` is not preserved by discrete steps when distinct states with clocks `> M` merge.
  - `regionSim_step`: sharp repaired step preservation for `RegionSim`.
* **Lemma C.3 (`lem:coninvsim`, `main.tex:1559-1567`)**:
  - `coninvsim_literal_counterexample`: concrete counterexample to literal `γ₄ ⊑_M γ₂`.
  - `regionSim_acceptsFrom`: sharp repaired preservation of accepting runs under `RegionSim`.
* **Lemma C.4 (`lem:zoneent`, `main.tex:1582-1587`)**: `zoneent_reaches_accepting`, proving
  unconditionally for literal `NodeEntails` that if `(Z, IA) ⊑_M (Z', IA')` and `(Z', IA')` reaches
  an accepting zone node, then `(Z, IA)` also reaches an accepting zone node.
* **Example 5.2 (`eg:z2z3`, `main.tex:840-873`)**: `example_z2z3_entails`, proving
  `(Z₁, ∅) ⊑₃ (Z₂, ∅)` for the two zones of Fig. 4.
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### Clock-Level Region Equivalence -/

/-- Predicate asserting that a clock value is active and bounded above by `M`. -/
def ClockVal.isBounded (M : ℕ) : ClockVal → Prop
  | .active v => (v : ℝ) ≤ (M : ℝ)
  | .inactive => False

@[simp]
theorem ClockVal.isBounded_active (M : ℕ) (v : NNReal) :
    (ClockVal.active v).isBounded M ↔ (v : ℝ) ≤ (M : ℝ) := by rfl

@[simp]
theorem ClockVal.isBounded_inactive (M : ℕ) : ¬ (ClockVal.inactive).isBounded M := by
  simp [isBounded]

/-- Single-clock `M`-region equivalence between two clock values (`main.tex:1479-1481`). -/
@[expose] def ClockRegionEquiv (M : ℕ) (v₁ v₂ : ClockVal) : Prop :=
  (v₁ = .inactive ↔ v₂ = .inactive) ∧
  (v₁.isBounded M ↔ v₂.isBounded M) ∧
  ∀ (x₁ x₂ : NNReal), v₁ = .active x₁ → v₂ = .active x₂ → (x₁ : ℝ) ≤ (M : ℝ) →
    ⌊(x₁ : ℝ)⌋ = ⌊(x₂ : ℝ)⌋ ∧ (Int.fract (x₁ : ℝ) = 0 ↔ Int.fract (x₂ : ℝ) = 0)

/-- Pairwise fractional-part ordering agreement on `M`-bounded active clocks
(`main.tex:1482-1483`). -/
@[expose] def ClockFractOrderEq (M : ℕ) (v₁ v₂ w₁ w₂ : ClockVal) : Prop :=
  ∀ (x₁ x₂ y₁ y₂ : NNReal),
    v₁ = .active x₁ → v₂ = .active x₂ → w₁ = .active y₁ → w₂ = .active y₂ →
    (x₁ : ℝ) ≤ (M : ℝ) → (x₂ : ℝ) ≤ (M : ℝ) →
    (Int.fract (x₁ : ℝ) ≤ Int.fract (x₂ : ℝ) ↔ Int.fract (y₁ : ℝ) ≤ Int.fract (y₂ : ℝ))

theorem ClockRegionEquiv.refl (M : ℕ) (v : ClockVal) : ClockRegionEquiv M v v := by
  refine ⟨Iff.rfl, Iff.rfl, ?_⟩
  intro x₁ x₂ h₁ h₂ _
  injection h₁.symm.trans h₂ with hx
  subst hx
  exact ⟨rfl, Iff.rfl⟩

theorem ClockRegionEquiv.symm {M : ℕ} {v₁ v₂ : ClockVal} (h : ClockRegionEquiv M v₁ v₂) :
    ClockRegionEquiv M v₂ v₁ := by
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  intro x₂ x₁ h₂ h₁ hx₂
  have hx₁ : (x₁ : ℝ) ≤ (M : ℝ) := by
    have hb : v₂.isBounded M := by rw [h₂]; exact hx₂
    have hb₁ := h.2.1.2 hb
    rwa [h₁] at hb₁
  have hEq := h.2.2 x₁ x₂ h₁ h₂ hx₁
  exact ⟨hEq.1.symm, hEq.2.symm⟩

theorem ClockRegionEquiv.trans {M : ℕ} {v₁ v₂ v₃ : ClockVal}
    (h₁₂ : ClockRegionEquiv M v₁ v₂) (h₂₃ : ClockRegionEquiv M v₂ v₃) :
    ClockRegionEquiv M v₁ v₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, ?_⟩
  intro x₁ x₃ h₁ h₃ hx₁
  have hv₂_ne : v₂ ≠ .inactive := by
    intro h2
    have h1 := h₁₂.1.2 h2
    rw [h₁] at h1
    cases h1
  cases h₂ : v₂ with
  | inactive => exact (hv₂_ne h₂).elim
  | active x₂ =>
    have hx₂ : (x₂ : ℝ) ≤ (M : ℝ) := by
      have hb₁ : v₁.isBounded M := by rw [h₁]; exact hx₁
      have hb₂ := h₁₂.2.1.1 hb₁
      rwa [h₂] at hb₂
    have h12 := h₁₂.2.2 x₁ x₂ h₁ h₂ hx₁
    have h23 := h₂₃.2.2 x₂ x₃ h₂ h₃ hx₂
    exact ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

private theorem real_le_iff_floor {r : ℝ} {n : ℕ} :
    (n : ℝ) ≤ r ↔ (n : ℤ) ≤ ⌊r⌋ := by
  have h : ((n : ℤ) : ℝ) ≤ r ↔ (n : ℤ) ≤ ⌊r⌋ := Int.le_floor.symm
  simpa using h

private theorem real_lt_nat_iff_floor {r : ℝ} {n : ℕ} :
    r < (n : ℝ) ↔ ⌊r⌋ < (n : ℤ) := by
  have h : ⌊r⌋ < (n : ℤ) ↔ r < ((n : ℤ) : ℝ) := Int.floor_lt
  simpa using h.symm

private theorem nat_lt_real_iff_floor_fract {r : ℝ} {n : ℕ} :
    (n : ℝ) < r ↔ (n : ℤ) < ⌊r⌋ ∨ ((n : ℤ) = ⌊r⌋ ∧ Int.fract r ≠ 0) := by
  have hdec : r = (⌊r⌋ : ℝ) + Int.fract r := (Int.floor_add_fract r).symm
  have hf0 : 0 ≤ Int.fract r := Int.fract_nonneg r
  have hf1 : Int.fract r < 1 := Int.fract_lt_one r
  constructor
  · intro h
    have hle : (n : ℤ) ≤ ⌊r⌋ := real_le_iff_floor.1 (le_of_lt h)
    rcases lt_or_eq_of_le hle with hlt | hEq
    · exact Or.inl hlt
    · right
      refine ⟨hEq, fun hf ↦ ?_⟩
      rw [hdec, hf, add_zero, ← hEq] at h
      exact (lt_irrefl (n : ℝ)) (by exact_mod_cast h)
  · rintro (hlt | ⟨hEq, hfne⟩)
    · have h1 : ((n : ℤ) + 1 : ℤ) ≤ ⌊r⌋ := Int.add_one_le_iff.2 hlt
      have h1r : (n : ℝ) + 1 ≤ (⌊r⌋ : ℝ) := by exact_mod_cast h1
      linarith
    · have hfpos : 0 < Int.fract r := lt_of_le_of_ne hf0 (Ne.symm hfne)
      have hEqr : (n : ℝ) = (⌊r⌋ : ℝ) := by exact_mod_cast hEq
      linarith

private theorem real_le_nat_iff_floor_fract {r : ℝ} {n : ℕ} :
    r ≤ (n : ℝ) ↔ ⌊r⌋ < (n : ℤ) ∨ (⌊r⌋ = (n : ℤ) ∧ Int.fract r = 0) := by
  have hdec : r = (⌊r⌋ : ℝ) + Int.fract r := (Int.floor_add_fract r).symm
  have hf0 : 0 ≤ Int.fract r := Int.fract_nonneg r
  have hf1 : Int.fract r < 1 := Int.fract_lt_one r
  constructor
  · intro h
    have hle : ⌊r⌋ ≤ (n : ℤ) := by
      have hfl : (⌊r⌋ : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast hfl
    rcases lt_or_eq_of_le hle with hlt | hEq
    · exact Or.inl hlt
    · right
      refine ⟨hEq, ?_⟩
      have hEqr : (⌊r⌋ : ℝ) = (n : ℝ) := by exact_mod_cast hEq
      linarith
  · rintro (hlt | ⟨hEq, hf0'⟩)
    · exact le_of_lt (real_lt_nat_iff_floor.2 hlt)
    · have hEqr : (⌊r⌋ : ℝ) = (n : ℝ) := by exact_mod_cast hEq
      linarith

/-- Two `M`-region-equivalent clock values satisfy exactly the same guards with constants `≤ M`. -/
theorem ClockRegionEquiv.satInterval_iff {M : ℕ} {v₁ v₂ : ClockVal}
    (h : ClockRegionEquiv M v₁ v₂) {I : Interval} (hI : I.maxConst ≤ M) :
    v₁.satInterval I ↔ v₂.satInterval I := by
  cases v₁ with
  | inactive =>
    have hv₂ : v₂ = .inactive := h.1.1 rfl
    subst hv₂
    rfl
  | active x₁ =>
    have hv₂_ne : v₂ ≠ .inactive := fun h2 ↦ by cases h.1.2 h2
    cases v₂ with
    | inactive => exact (hv₂_ne rfl).elim
    | active x₂ =>
      simp only [ClockVal.satInterval_active, Interval.mem_iff]
      have hloM : (I.lower : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_trans I.lower_le_maxConst hI
      by_cases hx₁ : (x₁ : ℝ) ≤ (M : ℝ)
      · have hx₂ : (x₂ : ℝ) ≤ (M : ℝ) := h.2.1.1 hx₁
        rcases h.2.2 x₁ x₂ rfl rfl hx₁ with ⟨hfl, hfr⟩
        constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor
        · cases hc : I.lowerClosed with
          | true =>
            simp only [hc, ↓reduceIte] at hlo ⊢
            rwa [real_le_iff_floor, ← hfl, ← real_le_iff_floor]
          | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at hlo ⊢
            rw [nat_lt_real_iff_floor_fract] at hlo ⊢
            simpa only [hfl, ne_eq, hfr] using hlo
        · cases hu : I.upper with
          | none => trivial
          | some p =>
            rcases p with ⟨b, bc⟩
            rw [hu] at hhi
            cases bc with
            | true =>
              dsimp only at hhi ⊢
              rw [real_le_nat_iff_floor_fract] at hhi ⊢
              simpa only [hfl, hfr] using hhi
            | false =>
              dsimp only at hhi ⊢
              rw [real_lt_nat_iff_floor] at hhi ⊢
              simpa only [hfl] using hhi
        · cases hc : I.lowerClosed with
          | true =>
            simp only [hc, ↓reduceIte] at hlo ⊢
            rwa [real_le_iff_floor, hfl, ← real_le_iff_floor]
          | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at hlo ⊢
            rw [nat_lt_real_iff_floor_fract] at hlo ⊢
            simpa only [hfl, ne_eq, hfr] using hlo
        · cases hu : I.upper with
          | none => trivial
          | some p =>
            rcases p with ⟨b, bc⟩
            rw [hu] at hhi
            cases bc with
            | true =>
              dsimp only at hhi ⊢
              rw [real_le_nat_iff_floor_fract] at hhi ⊢
              simpa only [hfl, hfr] using hhi
            | false =>
              dsimp only at hhi ⊢
              rw [real_lt_nat_iff_floor] at hhi ⊢
              simpa only [hfl] using hhi
      · have hx₂ : ¬ (x₂ : ℝ) ≤ (M : ℝ) := fun hx₂' ↦ hx₁ (h.2.1.2 hx₂')
        push Not at hx₁ hx₂
        have hlo1 :
            if I.lowerClosed then (I.lower : ℝ) ≤ (x₁ : ℝ) else (I.lower : ℝ) < (x₁ : ℝ) := by
          cases I.lowerClosed <;> simp <;> linarith
        have hlo2 :
            if I.lowerClosed then (I.lower : ℝ) ≤ (x₂ : ℝ) else (I.lower : ℝ) < (x₂ : ℝ) := by
          cases I.lowerClosed <;> simp <;> linarith
        cases hu : I.upper with
        | none =>
          simp [hlo1, hlo2]
        | some p =>
          rcases p with ⟨b, bc⟩
          have hbM : (b : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast le_trans (Interval.upper_le_maxConst hu) hI
          cases bc with
          | true =>
            have h1 : ¬ ((x₁ : ℝ) ≤ (b : ℝ)) := by linarith
            have h2 : ¬ ((x₂ : ℝ) ≤ (b : ℝ)) := by linarith
            simp [h1, h2]
          | false =>
            have h1 : ¬ ((x₁ : ℝ) < (b : ℝ)) := by linarith
            have h2 : ¬ ((x₂ : ℝ) < (b : ℝ)) := by linarith
            simp [h1, h2]

/-! ### Definition C.1 (`def:regeq`), Definition 5.1 (`def:entailment-relation`), and `RegionSim` -/

/-- **Definition C.1 (`def:regeq`, `main.tex:1470-1485`)**: Region equivalence `γ₁ ≃_M γ₂` via a
location-, inactivity-, integral-part-, and fractional-order-preserving bijection `h : γ₁ ≃ γ₂`. -/
@[expose] def RegionEquiv {Q : Type*} (M : ℕ) (γ₁ γ₂ : Config Q) : Prop :=
  ∃ h : {s // s ∈ γ₁} ≃ {s // s ∈ γ₂},
    (∀ s, (h s).1.1 = s.1.1) ∧
    (∀ s, ClockRegionEquiv M s.1.2 (h s).1.2) ∧
    (∀ s₁ s₂, ClockFractOrderEq M s₁.1.2 s₂.1.2 (h s₁).1.2 (h s₂).1.2)

theorem RegionEquiv.refl {Q : Type*} (M : ℕ) (γ : Config Q) : RegionEquiv M γ γ :=
  ⟨Equiv.refl _, fun _ ↦ rfl, fun s ↦ ClockRegionEquiv.refl M s.1.2,
    fun _ _ _ _ _ _ h1 h2 h3 h4 _ _ ↦ by
      injection h1.symm.trans h3 with hx1
      injection h2.symm.trans h4 with hx2
      subst hx1; subst hx2; rfl⟩

theorem RegionEquiv.symm {Q : Type*} {M : ℕ} {γ₁ γ₂ : Config Q} (h : RegionEquiv M γ₁ γ₂) :
    RegionEquiv M γ₂ γ₁ := by
  rcases h with ⟨e, hloc, hreg, hord⟩
  refine ⟨e.symm, fun s ↦ ?_, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
  · simpa using (hloc (e.symm s)).symm
  · have hr := hreg (e.symm s)
    rw [e.apply_symm_apply] at hr
    exact hr.symm
  · intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ hb₂
    have hr₁ := hreg (e.symm s₁)
    have hr₂ := hreg (e.symm s₂)
    rw [e.apply_symm_apply] at hr₁ hr₂
    have hyb₁ : (y₁ : ℝ) ≤ (M : ℝ) := by
      have := hr₁.2.1.2 (by rw [hx₁]; exact hb₁)
      rwa [hy₁] at this
    have hyb₂ : (y₂ : ℝ) ≤ (M : ℝ) := by
      have := hr₂.2.1.2 (by rw [hx₂]; exact hb₂)
      rwa [hy₂] at this
    have ho := hord (e.symm s₁) (e.symm s₂) y₁ y₂ x₁ x₂ hy₁ hy₂
      (by rwa [e.apply_symm_apply]) (by rwa [e.apply_symm_apply]) hyb₁ hyb₂
    exact ho.symm

/-- **Definition 5.1 (`def:entailment-relation`, `main.tex:765-770`)**: Configuration entailment
`γ ⊑_M γ'`: there exists a subset `γ'' ⊆ γ'` such that `γ ≃_M γ''`. -/
@[expose] def ConfigEntails {Q : Type*} (M : ℕ) (γ γ' : Config Q) : Prop :=
  ∃ γ'' : Config Q, γ'' ⊆ γ' ∧ RegionEquiv M γ γ''

theorem ConfigEntails.of_subset {Q : Type*} (M : ℕ) {γ γ' : Config Q} (hsub : γ ⊆ γ') :
    ConfigEntails M γ γ' :=
  ⟨γ, hsub, RegionEquiv.refl M γ⟩

/-- **Definition 5.1 (`def:entailment-relation`, `main.tex:771-776`)**: Zone-node entailment
`(Z, IA) ⊑_M (Z', IA')`: for every `γ' ∈ ⟦(Z', IA')⟧`, there exists `γ ∈ ⟦(Z, IA)⟧` with
`γ ⊑_M γ'`. -/
@[expose] def NodeEntails {Q : Type*} (M : ℕ) (N N' : ZoneNode Q) : Prop :=
  ∀ γ' ∈ N'.semantics, ∃ γ ∈ N.semantics, ConfigEntails M γ γ'

/-- Function-based region simulation `γ₁ ⪯_M^{sim} γ₂`: a map `f : γ₁ → γ₂` preserving locations,
inactivity, `≤ M` boundedness, floors, zero-fractionality, and pairwise fractional order on `≤ M`.
Unlike bijection-based `≃_M`, `RegionSim` is preserved by BOTH timed and discrete 1-ATA steps. -/
@[expose] def RegionSim {Q : Type*} (M : ℕ) (γ₁ γ₂ : Config Q) : Prop :=
  ∃ f : {s // s ∈ γ₁} → {s // s ∈ γ₂},
    (∀ s, (f s).1.1 = s.1.1) ∧
    (∀ s, ClockRegionEquiv M s.1.2 (f s).1.2) ∧
    (∀ s₁ s₂, ClockFractOrderEq M s₁.1.2 s₂.1.2 (f s₁).1.2 (f s₂).1.2)

theorem ConfigEntails.toRegionSim {Q : Type*} {M : ℕ} {γ₁ γ₂ : Config Q}
    (h : ConfigEntails M γ₁ γ₂) : RegionSim M γ₁ γ₂ := by
  rcases h with ⟨γ'', hsub, e, hloc, hreg, hord⟩
  exact ⟨fun s ↦ ⟨(e s).1, hsub (e s).2⟩, hloc, hreg, hord⟩

theorem RegionSim.isAccepting {Q : Type*} {M : ℕ} {F : Set Q} {γ₁ γ₂ : Config Q}
    (hsim : RegionSim M γ₁ γ₂) (hacc : Config.IsAccepting F γ₂) :
    Config.IsAccepting F γ₁ := by
  rcases hsim with ⟨f, hloc, _, _⟩
  rw [Config.isAccepting_iff] at hacc ⊢
  intro s hs
  rw [← hloc ⟨s, hs⟩]
  exact hacc (f ⟨s, hs⟩).1 (f ⟨s, hs⟩).2

/-! ### Core Delay-Matching Lemma and Lemma C.2 (`lem:configb`) -/

/-- Given two finite families `v, w : ι → ℝ` of `M`-bounded non-negative clocks with matching
floors, zero-fractionalities, and fractional order, any delay `t : NNReal` applied to `w` can be
matched by a delay `t' : NNReal` applied to `v` preserving `≤ M`, floors, zero-fractionalities,
and pairwise fractional order. -/
private theorem exists_matching_delay {ι : Type*} [Finite ι] (M : ℕ) (v w : ι → NNReal)
    (hfl : ∀ i, ⌊(v i : ℝ)⌋ = ⌊(w i : ℝ)⌋)
    (hfr0 : ∀ i, Int.fract (v i : ℝ) = 0 ↔ Int.fract (w i : ℝ) = 0)
    (hord : ∀ i j, Int.fract (v i : ℝ) ≤ Int.fract (v j : ℝ) ↔
      Int.fract (w i : ℝ) ≤ Int.fract (w j : ℝ))
    (t : NNReal) :
    ∃ t' : NNReal,
      (∀ i, ((v i + t' : NNReal) : ℝ) ≤ (M : ℝ) ↔ ((w i + t : NNReal) : ℝ) ≤ (M : ℝ)) ∧
      (∀ i, ⌊((v i + t' : NNReal) : ℝ)⌋ = ⌊((w i + t : NNReal) : ℝ)⌋) ∧
      (∀ i, Int.fract ((v i + t' : NNReal) : ℝ) = 0 ↔
        Int.fract ((w i + t : NNReal) : ℝ) = 0) ∧
      (∀ i j, Int.fract ((v i + t' : NNReal) : ℝ) ≤ Int.fract ((v j + t' : NNReal) : ℝ) ↔
        Int.fract ((w i + t : NNReal) : ℝ) ≤ Int.fract ((w j + t : NNReal) : ℝ)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let k : ℤ := ⌊(t : ℝ)⌋
  let δ : ℝ := Int.fract (t : ℝ)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by
    have : (0 : ℤ) ≤ k := Int.floor_nonneg.2 t.coe_nonneg
    exact_mod_cast this
  have hδ0 : 0 ≤ δ := Int.fract_nonneg (t : ℝ)
  have hδ1 : δ < 1 := Int.fract_lt_one (t : ℝ)
  have ht_eq : (t : ℝ) = (k : ℝ) + δ := (Int.floor_add_fract (t : ℝ)).symm
  -- First construct `δ' ∈ [0, 1)` matching wrap-around (`+ δ < 1`, `+ δ = 1`) and `δ = 0`.
  have hδ'_exists : ∃ δ' : ℝ, 0 ≤ δ' ∧ δ' < 1 ∧ (δ' = 0 ↔ δ = 0) ∧
      (∀ i, Int.fract (v i : ℝ) + δ' < 1 ↔ Int.fract (w i : ℝ) + δ < 1) ∧
      (∀ i, Int.fract (v i : ℝ) + δ' = 1 ↔ Int.fract (w i : ℝ) + δ = 1) := by
    by_cases hδz : δ = 0
    · refine ⟨0, le_rfl, by norm_num, by simp [hδz], fun i ↦ ?_, fun i ↦ ?_⟩
      · simp [hδz, Int.fract_lt_one]
      · have hv1 : Int.fract (v i : ℝ) < 1 := Int.fract_lt_one _
        have hw1 : Int.fract (w i : ℝ) < 1 := Int.fract_lt_one _
        simp [hδz, ne_of_lt hv1, ne_of_lt hw1]
    · by_cases hex : ∃ i₀ : ι, Int.fract (w i₀ : ℝ) + δ = 1
      · rcases hex with ⟨i₀, hi₀⟩
        have hwi₀_ne : Int.fract (w i₀ : ℝ) ≠ 0 := by intro hz; linarith
        have hvi₀_ne : Int.fract (v i₀ : ℝ) ≠ 0 := mt (hfr0 i₀).1 hwi₀_ne
        have hvi₀_pos : 0 < Int.fract (v i₀ : ℝ) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hvi₀_ne)
        have hvi₀_lt1 : Int.fract (v i₀ : ℝ) < 1 := Int.fract_lt_one _
        refine ⟨1 - Int.fract (v i₀ : ℝ), by linarith, by linarith, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · constructor
          · intro h; linarith
          · intro h; exact (hδz h).elim
        · have hlt : Int.fract (v i : ℝ) < Int.fract (v i₀ : ℝ) ↔
              Int.fract (w i : ℝ) < Int.fract (w i₀ : ℝ) := by
            rw [← not_le, ← not_le, hord i₀ i]
          constructor <;> intro h
          · have h1 : Int.fract (v i : ℝ) < Int.fract (v i₀ : ℝ) := by linarith
            have h2 := hlt.1 h1
            linarith
          · have h1 : Int.fract (w i : ℝ) < Int.fract (w i₀ : ℝ) := by linarith
            have h2 := hlt.2 h1
            linarith
        · have hEq : Int.fract (v i : ℝ) = Int.fract (v i₀ : ℝ) ↔
              Int.fract (w i : ℝ) = Int.fract (w i₀ : ℝ) := by
            rw [le_antisymm_iff, le_antisymm_iff, hord i i₀, hord i₀ i]
          constructor <;> intro h
          · have h1 : Int.fract (v i : ℝ) = Int.fract (v i₀ : ℝ) := by linarith
            have h2 := hEq.1 h1
            linarith
          · have h1 : Int.fract (w i : ℝ) = Int.fract (w i₀ : ℝ) := by linarith
            have h2 := hEq.2 h1
            linarith
      · push Not at hex
        let S_hi : Finset ℝ := insert 0
          ((Finset.univ.filter fun i : ι ↦ 1 < Int.fract (w i : ℝ) + δ).image
            fun i ↦ 1 - Int.fract (v i : ℝ))
        let S_lo : Finset ℝ := insert 1
          ((Finset.univ.filter fun i : ι ↦ Int.fract (w i : ℝ) + δ < 1).image
            fun i ↦ 1 - Int.fract (v i : ℝ))
        have hShi_ne : S_hi.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
        have hSlo_ne : S_lo.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        let L : ℝ := S_hi.max' hShi_ne
        let U : ℝ := S_lo.min' hSlo_ne
        have hLU : L < U := by
          have hLmem : L ∈ S_hi := Finset.max'_mem S_hi hShi_ne
          have hUmem : U ∈ S_lo := Finset.min'_mem S_lo hSlo_ne
          simp only [S_hi, S_lo, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hLmem hUmem
          rcases hLmem with hL0 | ⟨i₂, hi₂, hLeq⟩
          · rw [hL0]
            rcases hUmem with hU1 | ⟨i₁, _, hUeq⟩
            · linarith
            · have : Int.fract (v i₁ : ℝ) < 1 := Int.fract_lt_one _
              linarith
          · rcases hUmem with hU1 | ⟨i₁, hi₁, hUeq⟩
            · rw [hU1]
              have hwi₂_ne : Int.fract (w i₂ : ℝ) ≠ 0 := by intro hz; linarith
              have hvi₂_ne : Int.fract (v i₂ : ℝ) ≠ 0 := mt (hfr0 i₂).1 hwi₂_ne
              have hvi₂_pos : 0 < Int.fract (v i₂ : ℝ) :=
                lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hvi₂_ne)
              linarith
            · have hltw : Int.fract (w i₁ : ℝ) < Int.fract (w i₂ : ℝ) := by linarith
              have hltv : Int.fract (v i₁ : ℝ) < Int.fract (v i₂ : ℝ) := by
                rw [← not_le] at hltw ⊢
                rwa [hord i₂ i₁]
              linarith
        have h0L : 0 ≤ L := Finset.le_max' S_hi 0 (Finset.mem_insert_self _ _)
        have hU1 : U ≤ 1 := Finset.min'_le S_lo 1 (Finset.mem_insert_self _ _)
        let δ' : ℝ := (L + U) / 2
        have hδ'Eq : δ' = (L + U) / 2 := rfl
        refine ⟨δ', by linarith, by linarith, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · constructor <;> intro h
          · linarith
          · exact (hδz h).elim
        · constructor
          · intro hltv
            by_contra hnot
            push Not at hnot
            have hgtw : 1 < Int.fract (w i : ℝ) + δ := lt_of_le_of_ne hnot (hex i).symm
            have hmem : 1 - Int.fract (v i : ℝ) ∈ S_hi := by
              simp only [S_hi, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr ⟨i, hgtw, rfl⟩
            have hleL : 1 - Int.fract (v i : ℝ) ≤ L := Finset.le_max' S_hi _ hmem
            linarith
          · intro hltw
            have hmem : 1 - Int.fract (v i : ℝ) ∈ S_lo := by
              simp only [S_lo, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr ⟨i, hltw, rfl⟩
            have hUle : U ≤ 1 - Int.fract (v i : ℝ) := Finset.min'_le S_lo _ hmem
            linarith
        · constructor
          · intro hEqv
            exfalso
            rcases lt_or_gt_of_ne (hex i) with hltw | hgtw
            · have hmem : 1 - Int.fract (v i : ℝ) ∈ S_lo := by
                simp only [S_lo, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                exact Or.inr ⟨i, hltw, rfl⟩
              have hUle : U ≤ 1 - Int.fract (v i : ℝ) := Finset.min'_le S_lo _ hmem
              linarith
            · have hmem : 1 - Int.fract (v i : ℝ) ∈ S_hi := by
                simp only [S_hi, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                exact Or.inr ⟨i, hgtw, rfl⟩
              have hleL : 1 - Int.fract (v i : ℝ) ≤ L := Finset.le_max' S_hi _ hmem
              linarith
          · intro hEqw
            exact (hex i hEqw).elim
  rcases hδ'_exists with ⟨δ', hδ'0, hδ'1, hδ'z, hwrap, hhit⟩
  let t' : NNReal := ⟨(k : ℝ) + δ', by linarith⟩
  have floor_add : ∀ (x : NNReal) (d : ℝ), 0 ≤ d → d < 1 →
      (Int.fract (x : ℝ) + d < 1 →
        ⌊(x : ℝ) + ((k : ℝ) + d)⌋ = ⌊(x : ℝ)⌋ + k ∧
        Int.fract ((x : ℝ) + ((k : ℝ) + d)) = Int.fract (x : ℝ) + d) ∧
      (1 ≤ Int.fract (x : ℝ) + d →
        ⌊(x : ℝ) + ((k : ℝ) + d)⌋ = ⌊(x : ℝ)⌋ + k + 1 ∧
        Int.fract ((x : ℝ) + ((k : ℝ) + d)) = Int.fract (x : ℝ) + d - 1) := by
    intro x d hd0 hd1
    have hx_dec : (x : ℝ) = (⌊(x : ℝ)⌋ : ℝ) + Int.fract (x : ℝ) := (Int.floor_add_fract _).symm
    have hfx0 : 0 ≤ Int.fract (x : ℝ) := Int.fract_nonneg _
    have hfx1 : Int.fract (x : ℝ) < 1 := Int.fract_lt_one _
    constructor
    · intro hlt
      have hflEq : ⌊(x : ℝ) + ((k : ℝ) + d)⌋ = ⌊(x : ℝ)⌋ + k := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      refine ⟨hflEq, ?_⟩
      rw [Int.fract, hflEq]
      push_cast; linarith
    · intro hge
      have hflEq : ⌊(x : ℝ) + ((k : ℝ) + d)⌋ = ⌊(x : ℝ)⌋ + k + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      refine ⟨hflEq, ?_⟩
      rw [Int.fract, hflEq]
      push_cast; linarith
  have ht'_eq : (t' : ℝ) = (k : ℝ) + δ' := rfl
  have hfl_shift : ∀ i, ⌊((v i + t' : NNReal) : ℝ)⌋ = ⌊((w i + t : NNReal) : ℝ)⌋ := by
    intro i
    rw [NNReal.coe_add, NNReal.coe_add, ht'_eq, ht_eq]
    by_cases hlt : Int.fract (v i : ℝ) + δ' < 1
    · have hltw := (hwrap i).1 hlt
      rw [(floor_add (v i) δ' hδ'0 hδ'1).1 hlt |>.1,
        (floor_add (w i) δ hδ0 hδ1).1 hltw |>.1, hfl i]
    · have hge : 1 ≤ Int.fract (v i : ℝ) + δ' := not_lt.1 hlt
      have hgew : 1 ≤ Int.fract (w i : ℝ) + δ := not_lt.1 (mt (hwrap i).2 hlt)
      rw [(floor_add (v i) δ' hδ'0 hδ'1).2 hge |>.1,
        (floor_add (w i) δ hδ0 hδ1).2 hgew |>.1, hfl i]
  have hfr0_shift : ∀ i, Int.fract ((v i + t' : NNReal) : ℝ) = 0 ↔
      Int.fract ((w i + t : NNReal) : ℝ) = 0 := by
    intro i
    rw [NNReal.coe_add, NNReal.coe_add, ht'_eq, ht_eq]
    by_cases hlt : Int.fract (v i : ℝ) + δ' < 1
    · have hltw := (hwrap i).1 hlt
      rw [(floor_add (v i) δ' hδ'0 hδ'1).1 hlt |>.2,
        (floor_add (w i) δ hδ0 hδ1).1 hltw |>.2]
      have hfv0 : 0 ≤ Int.fract (v i : ℝ) := Int.fract_nonneg _
      have hfw0 : 0 ≤ Int.fract (w i : ℝ) := Int.fract_nonneg _
      constructor <;> intro h
      · have h1 : Int.fract (v i : ℝ) = 0 := by linarith
        have h2 : δ' = 0 := by linarith
        rw [(hfr0 i).1 h1, hδ'z.1 h2, add_zero]
      · have h1 : Int.fract (w i : ℝ) = 0 := by linarith
        have h2 : δ = 0 := by linarith
        rw [(hfr0 i).2 h1, hδ'z.2 h2, add_zero]
    · have hge : 1 ≤ Int.fract (v i : ℝ) + δ' := not_lt.1 hlt
      have hgew : 1 ≤ Int.fract (w i : ℝ) + δ := not_lt.1 (mt (hwrap i).2 hlt)
      rw [(floor_add (v i) δ' hδ'0 hδ'1).2 hge |>.2,
        (floor_add (w i) δ hδ0 hδ1).2 hgew |>.2]
      constructor <;> intro h
      · have h1 : Int.fract (v i : ℝ) + δ' = 1 := by linarith
        have h2 := (hhit i).1 h1
        linarith
      · have h1 : Int.fract (w i : ℝ) + δ = 1 := by linarith
        have h2 := (hhit i).2 h1
        linarith
  have hleM_shift : ∀ i, ((v i + t' : NNReal) : ℝ) ≤ (M : ℝ) ↔
      ((w i + t : NNReal) : ℝ) ≤ (M : ℝ) := by
    intro i
    rw [real_le_nat_iff_floor_fract, real_le_nat_iff_floor_fract, hfl_shift i, hfr0_shift i]
  have hord_shift : ∀ i j,
      Int.fract ((v i + t' : NNReal) : ℝ) ≤ Int.fract ((v j + t' : NNReal) : ℝ) ↔
      Int.fract ((w i + t : NNReal) : ℝ) ≤ Int.fract ((w j + t : NNReal) : ℝ) := by
    intro i j
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, ht'_eq, ht_eq]
    by_cases hi : Int.fract (v i : ℝ) + δ' < 1 <;>
    by_cases hj : Int.fract (v j : ℝ) + δ' < 1
    · have hiw := (hwrap i).1 hi
      have hjw := (hwrap j).1 hj
      rw [(floor_add (v i) δ' hδ'0 hδ'1).1 hi |>.2, (floor_add (v j) δ' hδ'0 hδ'1).1 hj |>.2,
        (floor_add (w i) δ hδ0 hδ1).1 hiw |>.2, (floor_add (w j) δ hδ0 hδ1).1 hjw |>.2]
      simpa using hord i j
    · have hiw := (hwrap i).1 hi
      have hjge : 1 ≤ Int.fract (v j : ℝ) + δ' := not_lt.1 hj
      have hjgew : 1 ≤ Int.fract (w j : ℝ) + δ := not_lt.1 (mt (hwrap j).2 hj)
      rw [(floor_add (v i) δ' hδ'0 hδ'1).1 hi |>.2, (floor_add (v j) δ' hδ'0 hδ'1).2 hjge |>.2,
        (floor_add (w i) δ hδ0 hδ1).1 hiw |>.2, (floor_add (w j) δ hδ0 hδ1).2 hjgew |>.2]
      have hv1 : Int.fract (v j : ℝ) < 1 := Int.fract_lt_one _
      have hw1 : Int.fract (w j : ℝ) < 1 := Int.fract_lt_one _
      have hvi0 : 0 ≤ Int.fract (v i : ℝ) := Int.fract_nonneg _
      have hwi0 : 0 ≤ Int.fract (w i : ℝ) := Int.fract_nonneg _
      constructor <;> intro h <;> linarith
    · have hige : 1 ≤ Int.fract (v i : ℝ) + δ' := not_lt.1 hi
      have higew : 1 ≤ Int.fract (w i : ℝ) + δ := not_lt.1 (mt (hwrap i).2 hi)
      have hjw := (hwrap j).1 hj
      rw [(floor_add (v i) δ' hδ'0 hδ'1).2 hige |>.2, (floor_add (v j) δ' hδ'0 hδ'1).1 hj |>.2,
        (floor_add (w i) δ hδ0 hδ1).2 higew |>.2, (floor_add (w j) δ hδ0 hδ1).1 hjw |>.2]
      have hv1 : Int.fract (v i : ℝ) < 1 := Int.fract_lt_one _
      have hw1 : Int.fract (w i : ℝ) < 1 := Int.fract_lt_one _
      have hvj0 : 0 ≤ Int.fract (v j : ℝ) := Int.fract_nonneg _
      have hwj0 : 0 ≤ Int.fract (w j : ℝ) := Int.fract_nonneg _
      constructor <;> intro _ <;> linarith
    · have hige : 1 ≤ Int.fract (v i : ℝ) + δ' := not_lt.1 hi
      have hjge : 1 ≤ Int.fract (v j : ℝ) + δ' := not_lt.1 hj
      have higew : 1 ≤ Int.fract (w i : ℝ) + δ := not_lt.1 (mt (hwrap i).2 hi)
      have hjgew : 1 ≤ Int.fract (w j : ℝ) + δ := not_lt.1 (mt (hwrap j).2 hj)
      rw [(floor_add (v i) δ' hδ'0 hδ'1).2 hige |>.2, (floor_add (v j) δ' hδ'0 hδ'1).2 hjge |>.2,
        (floor_add (w i) δ hδ0 hδ1).2 higew |>.2, (floor_add (w j) δ hδ0 hδ1).2 hjgew |>.2]
      simpa using hord i j
  exact ⟨t', hleM_shift, hfl_shift, hfr0_shift, hord_shift⟩

private theorem clockVal_addDelay_inj (d : NNReal) :
    Function.Injective (ClockVal.addDelay d) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂
  · rw [ClockVal.addDelay_active, ClockVal.addDelay_active] at h
    injection h with hadd
    exact congrArg ClockVal.active (add_right_cancel hadd)
  · rw [ClockVal.addDelay_active, ClockVal.addDelay_inactive] at h; cases h
  · rw [ClockVal.addDelay_active, ClockVal.addDelay_inactive] at h; cases h
  · rfl

/-- Helper lifting `exists_matching_delay` to any map `f : γ₁ → γ₂` preserving `ClockRegionEquiv`
and `ClockFractOrderEq`. -/
private theorem exists_matching_delay_on_map {Q : Type*} (M : ℕ) {γ₁ γ₂ : Config Q}
    (f : {s // s ∈ γ₁} → {s // s ∈ γ₂})
    (hreg : ∀ s, ClockRegionEquiv M s.1.2 (f s).1.2)
    (hord : ∀ s₁ s₂, ClockFractOrderEq M s₁.1.2 s₂.1.2 (f s₁).1.2 (f s₂).1.2)
    (t : NNReal) :
    ∃ t' : NNReal,
      (∀ s, ClockRegionEquiv M (s.1.2.addDelay t') ((f s).1.2.addDelay t)) ∧
      (∀ s₁ s₂, ClockFractOrderEq M (s₁.1.2.addDelay t') (s₂.1.2.addDelay t')
        ((f s₁).1.2.addDelay t) ((f s₂).1.2.addDelay t)) := by
  classical
  let B := {s : {s // s ∈ γ₁} // s.1.2.isBounded M}
  have hact₁ : ∀ i : B, ∃ x : NNReal, i.1.1.2 = .active x ∧ (x : ℝ) ≤ (M : ℝ) := by
    intro i
    cases hv : i.1.1.2 with
    | inactive =>
      have hb := i.2; rw [hv] at hb; exact (ClockVal.isBounded_inactive M hb).elim
    | active x =>
      have hb := i.2; rw [hv] at hb; exact ⟨x, rfl, hb⟩
  have hact₂ : ∀ i : B, ∃ y : NNReal, (f i.1).1.2 = .active y ∧ (y : ℝ) ≤ (M : ℝ) := by
    intro i
    have hb₂ : (f i.1).1.2.isBounded M := (hreg i.1).2.1.1 i.2
    cases hv : (f i.1).1.2 with
    | inactive =>
      rw [hv] at hb₂; exact (ClockVal.isBounded_inactive M hb₂).elim
    | active y =>
      rw [hv] at hb₂; exact ⟨y, rfl, hb₂⟩
  let v : B → NNReal := fun i ↦ (hact₁ i).choose
  let w : B → NNReal := fun i ↦ (hact₂ i).choose
  have hv_eq : ∀ i : B, i.1.1.2 = .active (v i) := fun i ↦ (hact₁ i).choose_spec.1
  have hvM : ∀ i : B, (v i : ℝ) ≤ (M : ℝ) := fun i ↦ (hact₁ i).choose_spec.2
  have hw_eq : ∀ i : B, (f i.1).1.2 = .active (w i) := fun i ↦ (hact₂ i).choose_spec.1
  have hwM : ∀ i : B, (w i : ℝ) ≤ (M : ℝ) := fun i ↦ (hact₂ i).choose_spec.2
  have hfl : ∀ i, ⌊(v i : ℝ)⌋ = ⌊(w i : ℝ)⌋ :=
    fun i ↦ ((hreg i.1).2.2 (v i) (w i) (hv_eq i) (hw_eq i) (hvM i)).1
  have hfr0 : ∀ i, Int.fract (v i : ℝ) = 0 ↔ Int.fract (w i : ℝ) = 0 :=
    fun i ↦ ((hreg i.1).2.2 (v i) (w i) (hv_eq i) (hw_eq i) (hvM i)).2
  have hordB : ∀ i j, Int.fract (v i : ℝ) ≤ Int.fract (v j : ℝ) ↔
      Int.fract (w i : ℝ) ≤ Int.fract (w j : ℝ) :=
    fun i j ↦ hord i.1 j.1 (v i) (v j) (w i) (w j)
      (hv_eq i) (hv_eq j) (hw_eq i) (hw_eq j) (hvM i) (hvM j)
  obtain ⟨t', hleM_s, hfl_s, hfr0_s, hord_s⟩ :=
    exists_matching_delay M v w hfl hfr0 hordB t
  refine ⟨t', fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · cases hs : s.1.2 with
      | inactive =>
        have hf : (f s).1.2 = .inactive := (hreg s).1.1 hs
        simp [hf]
      | active x =>
        have hf : (f s).1.2 ≠ .inactive := fun h2 ↦ by
          have := (hreg s).1.2 h2; rw [hs] at this; cases this
        cases hfv : (f s).1.2 with
        | inactive => exact (hf hfv).elim
        | active y => simp
    · by_cases hb : s.1.2.isBounded M
      · let i : B := ⟨s, hb⟩
        have h1 : s.1.2.addDelay t' = .active (v i + t') := by
          rw [hv_eq i, ClockVal.addDelay_active]
        have h2 : (f s).1.2.addDelay t = .active (w i + t) := by
          rw [hw_eq i, ClockVal.addDelay_active]
        rw [h1, h2, ClockVal.isBounded_active, ClockVal.isBounded_active]
        exact hleM_s i
      · have hb₂ : ¬ (f s).1.2.isBounded M := mt (hreg s).2.1.2 hb
        cases hs : s.1.2 with
        | inactive =>
          have hf : (f s).1.2 = .inactive := (hreg s).1.1 hs
          simp [hf]
        | active x =>
          have hgt₁ : (M : ℝ) < (x : ℝ) := not_le.1 (by rwa [hs] at hb)
          have hfne : (f s).1.2 ≠ .inactive := fun h2 ↦ by
            have := (hreg s).1.2 h2; rw [hs] at this; cases this
          cases hfv : (f s).1.2 with
          | inactive => exact (hfne hfv).elim
          | active y =>
            have hgt₂ : (M : ℝ) < (y : ℝ) := not_le.1 (by rwa [hfv] at hb₂)
            simp only [ClockVal.addDelay_active, ClockVal.isBounded_active, NNReal.coe_add]
            have h1 : ¬ ((x : ℝ) + (t' : ℝ) ≤ (M : ℝ)) := by linarith [t'.coe_nonneg]
            have h2 : ¬ ((y : ℝ) + (t : ℝ) ≤ (M : ℝ)) := by linarith [t.coe_nonneg]
            simp [h1, h2]
    · intro x₁ x₂ h1 h2 hx₁M
      have hb : s.1.2.isBounded M := by
        cases hs : s.1.2 with
        | inactive => rw [hs, ClockVal.addDelay_inactive] at h1; cases h1
        | active x =>
          rw [hs, ClockVal.addDelay_active] at h1
          injection h1 with hx
          rw [ClockVal.isBounded_active]
          have : (x : ℝ) + (t' : ℝ) = (x₁ : ℝ) := by exact_mod_cast hx
          linarith [t'.coe_nonneg]
      let i : B := ⟨s, hb⟩
      have hx1Eq : x₁ = v i + t' := by
        have hv1 : s.1.2.addDelay t' = .active (v i + t') := by
          rw [hv_eq i, ClockVal.addDelay_active]
        injection h1.symm.trans hv1
      have hx2Eq : x₂ = w i + t := by
        have hw1 : (f s).1.2.addDelay t = .active (w i + t) := by
          rw [hw_eq i, ClockVal.addDelay_active]
        injection h2.symm.trans hw1
      rw [hx1Eq, hx2Eq]
      exact ⟨hfl_s i, hfr0_s i⟩
  · intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ hb₂
    have hsb : ∀ (s : {s // s ∈ γ₁}) (x : NNReal),
        s.1.2.addDelay t' = .active x → (x : ℝ) ≤ (M : ℝ) → s.1.2.isBounded M := by
      intro s x hx hle
      cases hs : s.1.2 with
      | inactive => rw [hs, ClockVal.addDelay_inactive] at hx; cases hx
      | active u =>
        rw [hs, ClockVal.addDelay_active] at hx
        injection hx with hu
        rw [ClockVal.isBounded_active]
        have : (u : ℝ) + (t' : ℝ) = (x : ℝ) := by exact_mod_cast hu
        linarith [t'.coe_nonneg]
    let i₁ : B := ⟨s₁, hsb s₁ x₁ hx₁ hb₁⟩
    let i₂ : B := ⟨s₂, hsb s₂ x₂ hx₂ hb₂⟩
    have hx1Eq : x₁ = v i₁ + t' := by
      have h : s₁.1.2.addDelay t' = .active (v i₁ + t') := by
        rw [hv_eq i₁, ClockVal.addDelay_active]
      injection hx₁.symm.trans h
    have hx2Eq : x₂ = v i₂ + t' := by
      have h : s₂.1.2.addDelay t' = .active (v i₂ + t') := by
        rw [hv_eq i₂, ClockVal.addDelay_active]
      injection hx₂.symm.trans h
    have hy1Eq : y₁ = w i₁ + t := by
      have h : (f s₁).1.2.addDelay t = .active (w i₁ + t) := by
        rw [hw_eq i₁, ClockVal.addDelay_active]
      injection hy₁.symm.trans h
    have hy2Eq : y₂ = w i₂ + t := by
      have h : (f s₂).1.2.addDelay t = .active (w i₂ + t) := by
        rw [hw_eq i₂, ClockVal.addDelay_active]
      injection hy₂.symm.trans h
    rw [hx1Eq, hx2Eq, hy1Eq, hy2Eq]
    exact hord_s i₁ i₂

/-- **Lemma C.2 (`lem:configb`, timed transition part)**: Bijection-based `RegionEquiv M` is
preserved verbatim under timed transitions. -/
theorem regionEquiv_timed_step {Q : Type*} {M : ℕ} {γ₁ γ₂ : Config Q}
    (h : RegionEquiv M γ₁ γ₂) (t : NNReal) :
    ∃ t' : NNReal, RegionEquiv M (Config.shift t' γ₁) (Config.shift t γ₂) := by
  classical
  rcases h with ⟨e, hloc, hreg, hord⟩
  obtain ⟨t', hreg', hord'⟩ := exists_matching_delay_on_map M e hreg hord t
  let toShift₁ : {s // s ∈ γ₁} ≃ {r // r ∈ Config.shift t' γ₁} :=
    { toFun := fun s ↦ ⟨(s.1.1, s.1.2.addDelay t'),
        (Config.mem_shift_iff t' γ₁ _).2 ⟨s.1.2, s.2, rfl⟩⟩
      invFun := fun r ↦
        let hex := (Config.mem_shift_iff t' γ₁ r.1).1 r.2
        ⟨(r.1.1, hex.choose), hex.choose_spec.1⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        have hex := (Config.mem_shift_iff t' γ₁ (s.1.1, s.1.2.addDelay t')).1
          ((Config.mem_shift_iff t' γ₁ _).2 ⟨s.1.2, s.2, rfl⟩)
        exact Prod.ext rfl (clockVal_addDelay_inj t' hex.choose_spec.2.symm)
      right_inv := fun r ↦ by
        apply Subtype.ext
        have hex := (Config.mem_shift_iff t' γ₁ r.1).1 r.2
        exact Prod.ext rfl hex.choose_spec.2.symm }
  let toShift₂ : {s // s ∈ γ₂} ≃ {r // r ∈ Config.shift t γ₂} :=
    { toFun := fun s ↦ ⟨(s.1.1, s.1.2.addDelay t),
        (Config.mem_shift_iff t γ₂ _).2 ⟨s.1.2, s.2, rfl⟩⟩
      invFun := fun r ↦
        let hex := (Config.mem_shift_iff t γ₂ r.1).1 r.2
        ⟨(r.1.1, hex.choose), hex.choose_spec.1⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        have hex := (Config.mem_shift_iff t γ₂ (s.1.1, s.1.2.addDelay t)).1
          ((Config.mem_shift_iff t γ₂ _).2 ⟨s.1.2, s.2, rfl⟩)
        exact Prod.ext rfl (clockVal_addDelay_inj t hex.choose_spec.2.symm)
      right_inv := fun r ↦ by
        apply Subtype.ext
        have hex := (Config.mem_shift_iff t γ₂ r.1).1 r.2
        exact Prod.ext rfl hex.choose_spec.2.symm }
  let e' : {r // r ∈ Config.shift t' γ₁} ≃ {r // r ∈ Config.shift t γ₂} :=
    toShift₁.symm.trans (e.trans toShift₂)
  refine ⟨t', e', fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ ↦ ?_⟩
  · change (e (toShift₁.symm r)).1.1 = r.1.1
    rw [hloc]
    rfl
  · have hr : r.1.2 = (toShift₁.symm r).1.2.addDelay t' :=
      ((Config.mem_shift_iff t' γ₁ r.1).1 r.2).choose_spec.2
    rw [hr]
    exact hreg' (toShift₁.symm r)
  · have hr₁ : r₁.1.2 = (toShift₁.symm r₁).1.2.addDelay t' :=
      ((Config.mem_shift_iff t' γ₁ r₁.1).1 r₁.2).choose_spec.2
    have hr₂ : r₂.1.2 = (toShift₁.symm r₂).1.2.addDelay t' :=
      ((Config.mem_shift_iff t' γ₁ r₂.1).1 r₂.2).choose_spec.2
    rw [hr₁, hr₂]
    exact hord' (toShift₁.symm r₁) (toShift₁.symm r₂)

/-- **Sharp repair of Lemma C.2 & Lemma C.3 (`lem:configb`, `lem:coninvsim`)**: Function-based
region simulation `RegionSim M` is preserved under combined timed-and-discrete transitions of any
1-ATA whose constants are bounded by `M`. -/
theorem regionSim_step {Q α : Type*} {M : ℕ} {A : OneATA Q α} (hM : A.ConstBoundedBy M)
    {γ₁ γ₂ γ₂' : Config Q} {t : NNReal} {a : α}
    (hsim : RegionSim M γ₁ γ₂) (hstep : A.Step t a γ₂ γ₂') :
    ∃ (t' : NNReal) (γ₁' : Config Q), A.Step t' a γ₁ γ₁' ∧ RegionSim M γ₁' γ₂' := by
  classical
  rcases hsim with ⟨f, hloc, hreg, hord⟩
  obtain ⟨t', hreg', hord'⟩ := exists_matching_delay_on_map M f hreg hord t
  -- Build shifted simulation map `fS : Config.shift t' γ₁ → Config.shift t γ₂`.
  let pre₁ : {r // r ∈ Config.shift t' γ₁} → {s // s ∈ γ₁} := fun r ↦
    let hex := (Config.mem_shift_iff t' γ₁ r.1).1 r.2
    ⟨(r.1.1, hex.choose), hex.choose_spec.1⟩
  have hpre₁_loc : ∀ r, (pre₁ r).1.1 = r.1.1 := fun _ ↦ rfl
  have hpre₁_val : ∀ r, r.1.2 = (pre₁ r).1.2.addDelay t' := fun r ↦
    ((Config.mem_shift_iff t' γ₁ r.1).1 r.2).choose_spec.2
  let fS : {r // r ∈ Config.shift t' γ₁} → {r // r ∈ Config.shift t γ₂} := fun r ↦
    ⟨((f (pre₁ r)).1.1, (f (pre₁ r)).1.2.addDelay t),
      (Config.mem_shift_iff t γ₂ _).2 ⟨(f (pre₁ r)).1.2, (f (pre₁ r)).2, rfl⟩⟩
  have hfS_loc : ∀ r, (fS r).1.1 = r.1.1 := fun r ↦ (hloc (pre₁ r)).trans (hpre₁_loc r)
  have hfS_reg : ∀ r, ClockRegionEquiv M r.1.2 (fS r).1.2 := fun r ↦ by
    rw [hpre₁_val r]; exact hreg' (pre₁ r)
  have hfS_ord : ∀ r₁ r₂, ClockFractOrderEq M r₁.1.2 r₂.1.2 (fS r₁).1.2 (fS r₂).1.2 :=
    fun r₁ r₂ ↦ by
      rw [hpre₁_val r₁, hpre₁_val r₂]; exact hord' (pre₁ r₁) (pre₁ r₂)
  -- Transfer the discrete transition from `Config.shift t γ₂` to `Config.shift t' γ₁`.
  rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
  rcases hstep with ⟨ch₂, hch₂Mem, hch₂Sat, hγ₂'⟩
  let ch₁ : State Q → Conjunct Q := fun s ↦
    if hs : s ∈ Config.shift t' γ₁ then ch₂ (fS ⟨s, hs⟩).1 else []
  let γ₁' : Config Q := (Config.shift t' γ₁).biUnion fun s ↦ Conjunct.minModel (ch₁ s) s.2
  have hstep₁ : A.Step t' a γ₁ γ₁' := by
    rw [OneATA.step_iff, OneATA.discreteStep_iff]
    refine ⟨ch₁, ?_, ?_, fun r ↦ by simp only [γ₁', Finset.mem_biUnion]⟩
    · intro s hs
      simp only [ch₁, hs, ↓reduceDIte]
      rw [← hfS_loc ⟨s, hs⟩]
      exact hch₂Mem (fS ⟨s, hs⟩).1 (fS ⟨s, hs⟩).2
    · intro s hs
      simp only [ch₁, hs, ↓reduceDIte]
      rw [Conjunct.satisfiableAt_iff]
      intro at0 hat0
      have hsat2 := (Conjunct.satisfiableAt_iff _ _).1 (hch₂Sat (fS ⟨s, hs⟩).1 (fS ⟨s, hs⟩).2)
        at0 hat0
      cases at0 with
      | ff => exact hsat2
      | guard I =>
        dsimp only at hsat2 ⊢
        have hCMem := hch₂Mem (fS ⟨s, hs⟩).1 (fS ⟨s, hs⟩).2
        have hIM : I.maxConst ≤ M :=
          le_trans (Atom.maxConst_guard I ▸ Conjunct.maxConst_of_mem hat0)
            (le_trans (DNF.maxConst_of_mem hCMem) ((OneATA.constBoundedBy_iff A M).1 hM _ a))
        exact ((hfS_reg ⟨s, hs⟩).satInterval_iff hIM).2 hsat2
      | _ => trivial
  -- Construct simulation map `f' : γ₁' → γ₂'` by tracing each state back to its spawning parent.
  have hparent : ∀ r : {r // r ∈ γ₁'}, ∃ s : {s // s ∈ Config.shift t' γ₁},
      r.1 ∈ Conjunct.minModel (ch₂ (fS s).1) s.1.2 := by
    intro r
    have hr := r.2
    simp only [γ₁', Finset.mem_biUnion] at hr
    rcases hr with ⟨s, hs, hmin⟩
    simp only [ch₁, hs, ↓reduceDIte] at hmin
    exact ⟨⟨s, hs⟩, hmin⟩
  have himg : ∀ r : {r // r ∈ γ₁'},
      ∃ (s₂ : State Q), s₂ ∈ γ₂' ∧ s₂.1 = r.1.1 ∧
        ((r.1.2 = .inactive ∧ s₂.2 = .inactive) ∨
         (r.1.2 = .active 0 ∧ s₂.2 = .active 0) ∨
         (r.1.2 = (hparent r).choose.1.2 ∧ s₂.2 = (fS (hparent r).choose).1.2)) := by
    intro r
    let s := (hparent r).choose
    have hmin := (hparent r).choose_spec
    rw [Conjunct.mem_minModel_iff] at hmin
    rcases hmin with ⟨hloc_a, hr2⟩ | ⟨hres_a, hr2⟩ | ⟨hdeact_a, hr2⟩
    · refine ⟨(r.1.1, (fS s).1.2), ?_, rfl, Or.inr (Or.inr ⟨hr2, rfl⟩)⟩
      exact (hγ₂' _).2 ⟨(fS s).1, (fS s).2,
        (Conjunct.mem_minModel_iff _ _ _).2 (Or.inl ⟨hloc_a, rfl⟩)⟩
    · refine ⟨(r.1.1, .active 0), ?_, rfl, Or.inr (Or.inl ⟨hr2, rfl⟩)⟩
      exact (hγ₂' _).2 ⟨(fS s).1, (fS s).2,
        (Conjunct.mem_minModel_iff _ _ _).2 (Or.inr (Or.inl ⟨hres_a, rfl⟩))⟩
    · refine ⟨(r.1.1, .inactive), ?_, rfl, Or.inl ⟨hr2, rfl⟩⟩
      exact (hγ₂' _).2 ⟨(fS s).1, (fS s).2,
        (Conjunct.mem_minModel_iff _ _ _).2 (Or.inr (Or.inr ⟨hdeact_a, rfl⟩))⟩
  let f' : {r // r ∈ γ₁'} → {r // r ∈ γ₂'} := fun r ↦
    ⟨(himg r).choose, (himg r).choose_spec.1⟩
  refine ⟨t', γ₁', hstep₁, f', fun r ↦ (himg r).choose_spec.2.1, fun r ↦ ?_, fun r₁ r₂ ↦ ?_⟩
  · change ClockRegionEquiv M r.1.2 (himg r).choose.2
    rcases (himg r).choose_spec.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact h1 ▸ ClockRegionEquiv.refl M .inactive
    · rw [h2]; exact h1 ▸ ClockRegionEquiv.refl M (.active 0)
    · rw [h2]; exact h1 ▸ hfS_reg (hparent r).choose
  · intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ hb₂
    rcases (himg r₁).choose_spec.2.2 with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hx₁; cases hx₁
    · have hx1z : x₁ = 0 := by injection hx₁.symm.trans h1
      have hy1z : y₁ = 0 := by injection hy₁.symm.trans h2
      subst hx1z; subst hy1z
      simp [Int.fract_nonneg]
    · rcases (himg r₂).choose_spec.2.2 with ⟨k1, _⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [k1] at hx₂; cases hx₂
      · have hx2z : x₂ = 0 := by injection hx₂.symm.trans k1
        have hy2z : y₂ = 0 := by injection hy₂.symm.trans k2
        subst hx2z; subst hy2z
        have hreg1 := hfS_reg (hparent r₁).choose
        have hfr1 := (hreg1.2.2 x₁ y₁ (h1.symm.trans hx₁) (h2.symm.trans hy₁) hb₁).2
        have hx1nn : 0 ≤ Int.fract (x₁ : ℝ) := Int.fract_nonneg _
        have hy1nn : 0 ≤ Int.fract (y₁ : ℝ) := Int.fract_nonneg _
        simp only [NNReal.coe_zero, Int.fract_zero]
        constructor <;> intro hle
        · exact le_of_eq (hfr1.1 (le_antisymm hle hx1nn))
        · exact le_of_eq (hfr1.2 (le_antisymm hle hy1nn))
      · exact hfS_ord (hparent r₁).choose (hparent r₂).choose x₁ x₂ y₁ y₂
          (h1.symm.trans hx₁) (k1.symm.trans hx₂)
          (h2.symm.trans hy₁) (k2.symm.trans hy₂) hb₁ hb₂

/-- Multi-step preservation of accepting runs under `RegionSim M`. -/
theorem regionSim_acceptsFrom {Q α : Type*} {M : ℕ} {A : OneATA Q α} (hM : A.ConstBoundedBy M)
    {γ₁ γ₂ : Config Q} {w : TimedWord α}
    (hsim : RegionSim M γ₁ γ₂) (hacc : A.AcceptsFrom γ₂ w) :
    ∃ w' : TimedWord α, A.AcceptsFrom γ₁ w' := by
  rw [OneATA.acceptsFrom_iff] at hacc
  rcases hacc with ⟨γ₂f, hrun, hfin⟩
  induction w generalizing γ₁ γ₂ with
  | nil =>
    rw [OneATA.run_nil_iff] at hrun
    subst hrun
    exact ⟨[], (OneATA.acceptsFrom_iff _ _ _).2
      ⟨γ₁, (OneATA.run_nil_iff _ _ _).2 rfl, hsim.isAccepting hfin⟩⟩
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    rw [OneATA.run_cons_iff] at hrun
    rcases hrun with ⟨γ₂m, hstep, hrest⟩
    obtain ⟨d', γ₁m, hstep₁, hsim₁⟩ := regionSim_step hM hsim hstep
    obtain ⟨w', hacc₁⟩ := ih hsim₁ hrest
    rw [OneATA.acceptsFrom_iff] at hacc₁
    rcases hacc₁ with ⟨γ₁f, hrun₁, hfin₁⟩
    exact ⟨(d', a) :: w', (OneATA.acceptsFrom_iff _ _ _).2
      ⟨γ₁f, (OneATA.run_cons_iff _ _ _ _ _ _).2 ⟨γ₁m, hstep₁, hrun₁⟩, hfin₁⟩⟩

/-! ### Lemma C.4 (`lem:zoneent`, `main.tex:1582-1587`) -/

/-- **Lemma C.4 (`lem:zoneent`, `main.tex:1582-1587`)**: For any 1-ATA `A` whose constants are
bounded by `M` and any zone nodes `N, N'` with `N'.zone.IsNonempty` and `NodeEntails M N N'`,
if `N'` can reach an accepting zone node in the zone graph, then so can `N`. -/
theorem zoneent_reaches_accepting {Q α : Type*} {M : ℕ} {A : OneATA Q α}
    (hM : A.ConstBoundedBy M) {N N' : ZoneNode Q}
    (hne' : N'.zone.IsNonempty) (hent : NodeEntails M N N')
    (hreach' : ∃ Nacc', ZoneGraph.Reachable A N' Nacc' ∧ Nacc'.IsAccepting A) :
    ∃ Nacc, ZoneGraph.Reachable A N Nacc ∧ Nacc.IsAccepting A := by
  rcases hreach' with ⟨Nacc', hreach, haccN'⟩
  have hneAcc' : Nacc'.zone.IsNonempty := ZoneGraph.reachable_nonempty hne' hreach
  obtain ⟨γacc', hγacc'⟩ := (ZoneNode.semantics_nonempty_iff Nacc').2 hneAcc'
  obtain ⟨w, γ', γacc₀', hγ', hsub, hrun'⟩ := ZoneGraph.sound_aux hreach hγacc'
  have hfin' : Config.IsAccepting A.accepting γacc₀' :=
    Config.isAccepting_mono hsub ((ZoneNode.isAccepting_iff_of_mem hγacc').1 haccN')
  obtain ⟨γ, hγ, hcent⟩ := hent γ' hγ'
  obtain ⟨w₁, hacc₁⟩ := regionSim_acceptsFrom hM hcent.toRegionSim
    ((OneATA.acceptsFrom_iff _ _ _).2 ⟨γacc₀', hrun', hfin'⟩)
  rw [OneATA.acceptsFrom_iff] at hacc₁
  rcases hacc₁ with ⟨γacc, hrun₁, hfin₁⟩
  obtain ⟨Nacc, hreach₁, hγacc⟩ := ZoneGraph.complete_aux hγ hrun₁
  exact ⟨Nacc, hreach₁, (ZoneNode.isAccepting_iff_of_mem hγacc).2 hfin₁⟩

/-! ### Counterexamples to Literal Lemmas C.2 & C.3 (`lem:configb`, `lem:coninvsim`) -/

/-- Three-location 1-ATA showing that distinct clocks strictly above `M` can merge on a discrete
step, breaking bijection-based `≃_M` (Lemma C.2) and `⊑_M` (Lemma C.3) while leaving `RegionSim`
and Lemma C.4 intact. -/
def regEquivCexATA : OneATA (Fin 3) Unit where
  init := 0
  accepting := {2}
  trans q _ :=
    match q with
    | ⟨0, _⟩ => [[.loc 2]]
    | ⟨1, _⟩ => [[.loc 2]]
    | ⟨2, _⟩ => []

theorem regEquivCexATA_constBoundedBy : regEquivCexATA.ConstBoundedBy 1 := by
  rw [OneATA.constBoundedBy_iff]
  intro q _
  fin_cases q <;> simp [regEquivCexATA]

/-- **Counterexample to literal Lemma C.2 (`lem:configb`, `main.tex:1504-1512`)**:
With `M = 1`, `γ₁ = {(0, 1.2), (1, 1.5)} ≃₁ {(0, 1.3), (1, 1.3)} = γ₃` and `γ₁ →_{0,()} γ₂ =
{(2, 1.2), (2, 1.5)}` (size 2), whereas EVERY `()-`successor `γ₄` of `γ₃` has cardinality `1` and
therefore cannot be in bijection with `γ₂`. -/
theorem configb_literal_counterexample :
    ∃ (γ₁ γ₂ γ₃ : Config (Fin 3)),
      RegionEquiv 1 γ₁ γ₃ ∧
      regEquivCexATA.Step 0 () γ₁ γ₂ ∧
      ∀ (t' : NNReal) (γ₄ : Config (Fin 3)),
        regEquivCexATA.Step t' () γ₃ γ₄ → ¬ RegionEquiv 1 γ₂ γ₄ := by
  classical
  let v12 : NNReal := ⟨6 / 5, by norm_num⟩
  let v15 : NNReal := ⟨3 / 2, by norm_num⟩
  let v13 : NNReal := ⟨13 / 10, by norm_num⟩
  let γ₁ : Config (Fin 3) := {((0 : Fin 3), .active v12), ((1 : Fin 3), .active v15)}
  let γ₂ : Config (Fin 3) := {((2 : Fin 3), .active v12), ((2 : Fin 3), .active v15)}
  let γ₃ : Config (Fin 3) := {((0 : Fin 3), .active v13), ((1 : Fin 3), .active v13)}
  have hne12_15 : v12 ≠ v15 := by
    intro h
    have h1 : (6 / 5 : ℝ) = (3 / 2 : ℝ) := congrArg NNReal.toReal h
    norm_num at h1
  have hgt : ∀ v ∈ ({v12, v15, v13} : Set NNReal), ¬ ((v : ℝ) ≤ ((1 : ℕ) : ℝ)) := by
    rintro v (rfl | rfl | rfl)
    · change ¬ ((6 / 5 : ℝ) ≤ (1 : ℕ)); norm_num
    · change ¬ ((3 / 2 : ℝ) ≤ (1 : ℕ)); norm_num
    · change ¬ ((13 / 10 : ℝ) ≤ (1 : ℕ)); norm_num
  have hre : RegionEquiv 1 γ₁ γ₃ := by
    let toF : {s // s ∈ γ₁} → {s // s ∈ γ₃} := fun s ↦
      if s.1.1 = 0 then ⟨(0, .active v13), by simp [γ₃]⟩
      else ⟨(1, .active v13), by simp [γ₃]⟩
    let invF : {s // s ∈ γ₃} → {s // s ∈ γ₁} := fun s ↦
      if s.1.1 = 0 then ⟨(0, .active v12), by simp [γ₁]⟩
      else ⟨(1, .active v15), by simp [γ₁]⟩
    let e : {s // s ∈ γ₁} ≃ {s // s ∈ γ₃} :=
      { toFun := toF
        invFun := invF
        left_inv := fun s ↦ by
          apply Subtype.ext
          rcases Finset.mem_insert.1 s.2 with hs | hs
          · simp [toF, invF, hs]
          · have hs1 := Finset.mem_singleton.1 hs
            simp [toF, invF, hs1]
        right_inv := fun s ↦ by
          apply Subtype.ext
          rcases Finset.mem_insert.1 s.2 with hs | hs
          · simp [toF, invF, hs]
          · have hs1 := Finset.mem_singleton.1 hs
            simp [toF, invF, hs1] }
    refine ⟨e, fun s ↦ ?_, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
    · rcases Finset.mem_insert.1 s.2 with hs | hs
      · simp [e, toF, hs]
      · have hs1 := Finset.mem_singleton.1 hs; simp [e, toF, hs1]
    · rcases Finset.mem_insert.1 s.2 with hs | hs
      · refine ⟨by simp [e, toF, hs], ?_, fun x₁ _ h1 _ hx₁ ↦ ?_⟩
        · simp only [e, toF, hs, Equiv.coe_fn_mk, ↓reduceIte, ClockVal.isBounded_active]
          exact iff_of_false (hgt v12 (Or.inl rfl)) (hgt v13 (Or.inr (Or.inr rfl)))
        · rw [hs] at h1; injection h1 with hx; subst hx
          exact (hgt v12 (Or.inl rfl) hx₁).elim
      · have hs1 := Finset.mem_singleton.1 hs
        refine ⟨by simp [e, toF, hs1], ?_, fun x₁ _ h1 _ hx₁ ↦ ?_⟩
        · simp only [e, toF, hs1, Equiv.coe_fn_mk, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
            ClockVal.isBounded_active]
          exact iff_of_false (hgt v15 (Or.inr (Or.inl rfl))) (hgt v13 (Or.inr (Or.inr rfl)))
        · rw [hs1] at h1; injection h1 with hx; subst hx
          exact (hgt v15 (Or.inr (Or.inl rfl)) hx₁).elim
    · intro x₁ _ _ _ hx₁ _ _ _ hb₁ _
      rcases Finset.mem_insert.1 s₁.2 with hs | hs
      · rw [hs] at hx₁; injection hx₁ with hx; subst hx
        exact (hgt v12 (Or.inl rfl) hb₁).elim
      · have hs1 := Finset.mem_singleton.1 hs
        rw [hs1] at hx₁; injection hx₁ with hx; subst hx
        exact (hgt v15 (Or.inr (Or.inl rfl)) hb₁).elim
  have hstep : regEquivCexATA.Step 0 () γ₁ γ₂ := by
    rw [OneATA.step_iff, Config.shift_zero, OneATA.discreteStep_iff]
    refine ⟨fun _ ↦ [.loc 2], ?_, ?_, fun r ↦ ?_⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · simp [regEquivCexATA]
      · rcases Finset.mem_singleton.1 hs with rfl; simp [regEquivCexATA]
    · intro s _; rw [Conjunct.satisfiableAt_iff]; intro a ha
      simp only [List.mem_singleton] at ha; subst ha; trivial
    · simp only [γ₁, γ₂, Finset.mem_insert, Finset.mem_singleton, Conjunct.mem_minModel_iff,
        List.mem_singleton, Atom.loc.injEq, reduceCtorEq, false_and, or_false, exists_eq_or_imp,
        exists_eq_left]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
  refine ⟨γ₁, γ₂, γ₃, hre, hstep, fun t' γ₄ hstep4 hre24 ↦ ?_⟩
  -- Every state in `γ₄` must equal `(2, .active (v13 + t'))`, so `γ₄.card ≤ 1 < 2 = γ₂.card`.
  rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep4
  rcases hstep4 with ⟨ch, hchMem, _, hγ₄⟩
  have hsub4 : γ₄ ⊆ {((2 : Fin 3), .active (v13 + t'))} := by
    intro r hr
    rcases (hγ₄ r).1 hr with ⟨s, hs, hmin⟩
    rw [Config.mem_shift_iff] at hs
    rcases hs with ⟨v₀, hv₀, hs2⟩
    have hv₀_eq : (s.1 = 0 ∨ s.1 = 1) ∧ v₀ = .active v13 := by
      rcases Finset.mem_insert.1 hv₀ with h0 | h1
      · rcases Prod.mk.inj h0 with ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      · rcases Prod.mk.inj (Finset.mem_singleton.1 h1) with ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    have hch_eq : ch s = [.loc 2] := by
      have hm := hchMem s ((Config.mem_shift_iff t' γ₃ s).2 ⟨v₀, hv₀, hs2⟩)
      rcases hv₀_eq.1 with hs0 | hs1
      · rw [hs0] at hm; simpa [regEquivCexATA] using hm
      · rw [hs1] at hm; simpa [regEquivCexATA] using hm
    rw [hch_eq, Conjunct.mem_minModel_iff] at hmin
    simp only [List.mem_singleton, Atom.loc.injEq, reduceCtorEq, false_and, or_false] at hmin
    rw [Finset.mem_singleton]
    refine Prod.ext hmin.1 ?_
    rw [hmin.2, hs2, hv₀_eq.2, ClockVal.addDelay_active]
  have hcard4 : γ₄.card ≤ 1 := le_trans (Finset.card_le_card hsub4) (by simp)
  have hcard2 : γ₂.card = 2 := by
    rw [Finset.card_pair]
    intro hEq
    exact hne12_15 (by injection (congrArg Prod.snd hEq))
  rcases hre24 with ⟨e24, _, _, _⟩
  have hcardEq : γ₂.card = γ₄.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr e24
  omega

/-- **Counterexample to literal Lemma C.3 (`lem:coninvsim`, `main.tex:1559-1567`)**:
With `M = 1`, `γ₃ = {(0, 1.2), (1, 1.5)} ⊑₁ {(0, 1.3), (1, 1.3)} = γ₁` and `γ₁ →_{0,()} γ₂ =
{(2, 1.3)}` (size 1), whereas EVERY `()-`successor `γ₄` of `γ₃` has cardinality `2` and therefore
cannot satisfy `γ₄ ⊑₁ γ₂`. -/
theorem coninvsim_literal_counterexample :
    ∃ (γ₁ γ₂ γ₃ : Config (Fin 3)),
      ConfigEntails 1 γ₃ γ₁ ∧
      regEquivCexATA.Step 0 () γ₁ γ₂ ∧
      ∀ (t' : NNReal) (γ₄ : Config (Fin 3)),
        regEquivCexATA.Step t' () γ₃ γ₄ → ¬ ConfigEntails 1 γ₄ γ₂ := by
  classical
  let v12 : NNReal := ⟨6 / 5, by norm_num⟩
  let v15 : NNReal := ⟨3 / 2, by norm_num⟩
  let v13 : NNReal := ⟨13 / 10, by norm_num⟩
  let γ₃' : Config (Fin 3) := {((0 : Fin 3), .active v12), ((1 : Fin 3), .active v15)}
  let γ₁' : Config (Fin 3) := {((0 : Fin 3), .active v13), ((1 : Fin 3), .active v13)}
  let γ₂' : Config (Fin 3) := {((2 : Fin 3), .active v13)}
  have hne12_15 : v12 ≠ v15 := by
    intro h
    have h1 : (6 / 5 : ℝ) = (3 / 2 : ℝ) := congrArg NNReal.toReal h
    norm_num at h1
  have hgt : ∀ v ∈ ({v12, v15, v13} : Set NNReal), ¬ ((v : ℝ) ≤ ((1 : ℕ) : ℝ)) := by
    rintro v (rfl | rfl | rfl)
    · change ¬ ((6 / 5 : ℝ) ≤ (1 : ℕ)); norm_num
    · change ¬ ((3 / 2 : ℝ) ≤ (1 : ℕ)); norm_num
    · change ¬ ((13 / 10 : ℝ) ≤ (1 : ℕ)); norm_num
  have hre : RegionEquiv 1 γ₃' γ₁' := by
    let toF : {s // s ∈ γ₃'} → {s // s ∈ γ₁'} := fun s ↦
      if s.1.1 = 0 then ⟨(0, .active v13), by simp [γ₁']⟩
      else ⟨(1, .active v13), by simp [γ₁']⟩
    let invF : {s // s ∈ γ₁'} → {s // s ∈ γ₃'} := fun s ↦
      if s.1.1 = 0 then ⟨(0, .active v12), by simp [γ₃']⟩
      else ⟨(1, .active v15), by simp [γ₃']⟩
    let e : {s // s ∈ γ₃'} ≃ {s // s ∈ γ₁'} :=
      { toFun := toF
        invFun := invF
        left_inv := fun s ↦ by
          apply Subtype.ext
          rcases Finset.mem_insert.1 s.2 with hs | hs
          · simp [toF, invF, hs]
          · simp [toF, invF, Finset.mem_singleton.1 hs]
        right_inv := fun s ↦ by
          apply Subtype.ext
          rcases Finset.mem_insert.1 s.2 with hs | hs
          · simp [toF, invF, hs]
          · simp [toF, invF, Finset.mem_singleton.1 hs] }
    refine ⟨e, fun s ↦ ?_, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
    · rcases Finset.mem_insert.1 s.2 with hs | hs
      · simp [e, toF, hs]
      · simp [e, toF, Finset.mem_singleton.1 hs]
    · rcases Finset.mem_insert.1 s.2 with hs | hs
      · refine ⟨by simp [e, toF, hs], ?_, fun x₁ _ h1 _ hx₁ ↦ ?_⟩
        · simp only [e, toF, hs, Equiv.coe_fn_mk, ↓reduceIte, ClockVal.isBounded_active]
          exact iff_of_false (hgt v12 (Or.inl rfl)) (hgt v13 (Or.inr (Or.inr rfl)))
        · rw [hs] at h1; injection h1 with hx; subst hx
          exact (hgt v12 (Or.inl rfl) hx₁).elim
      · have hs1 := Finset.mem_singleton.1 hs
        refine ⟨by simp [e, toF, hs1], ?_, fun x₁ _ h1 _ hx₁ ↦ ?_⟩
        · simp only [e, toF, hs1, Equiv.coe_fn_mk, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
            ClockVal.isBounded_active]
          exact iff_of_false (hgt v15 (Or.inr (Or.inl rfl))) (hgt v13 (Or.inr (Or.inr rfl)))
        · rw [hs1] at h1; injection h1 with hx; subst hx
          exact (hgt v15 (Or.inr (Or.inl rfl)) hx₁).elim
    · intro x₁ _ _ _ hx₁ _ _ _ hb₁ _
      rcases Finset.mem_insert.1 s₁.2 with hs | hs
      · rw [hs] at hx₁; injection hx₁ with hx; subst hx
        exact (hgt v12 (Or.inl rfl) hb₁).elim
      · have hs1 := Finset.mem_singleton.1 hs
        rw [hs1] at hx₁; injection hx₁ with hx; subst hx
        exact (hgt v15 (Or.inr (Or.inl rfl)) hb₁).elim
  have hstep1 : regEquivCexATA.Step 0 () γ₁' γ₂' := by
    rw [OneATA.step_iff, Config.shift_zero, OneATA.discreteStep_iff]
    refine ⟨fun _ ↦ [.loc 2], ?_, ?_, fun r ↦ ?_⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · simp [regEquivCexATA]
      · rcases Finset.mem_singleton.1 hs with rfl; simp [regEquivCexATA]
    · intro s _; rw [Conjunct.satisfiableAt_iff]; intro a ha
      simp only [List.mem_singleton] at ha; subst ha; trivial
    · simp only [γ₁', γ₂', Finset.mem_insert, Finset.mem_singleton, Conjunct.mem_minModel_iff,
        List.mem_singleton, Atom.loc.injEq, reduceCtorEq, false_and, or_false, exists_eq_or_imp,
        exists_eq_left]
      constructor
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact Prod.ext h1 h2
  refine ⟨γ₁', γ₂', γ₃', ⟨γ₁', Finset.Subset.rfl, hre⟩, hstep1, fun t' γ₄ hstep4 hent42 ↦ ?_⟩
  rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep4
  rcases hstep4 with ⟨ch, hchMem, _, hγ₄⟩
  have hmem0 : ((0 : Fin 3), ClockVal.active (v12 + t')) ∈ Config.shift t' γ₃' :=
    (Config.mem_shift_iff t' γ₃' _).2
      ⟨.active v12, by simp [γ₃'], (ClockVal.addDelay_active t' v12).symm⟩
  have hmem1 : ((1 : Fin 3), ClockVal.active (v15 + t')) ∈ Config.shift t' γ₃' :=
    (Config.mem_shift_iff t' γ₃' _).2
      ⟨.active v15, by simp [γ₃'], (ClockVal.addDelay_active t' v15).symm⟩
  have hch0 : ch (0, .active (v12 + t')) = [.loc 2] := by
    simpa [regEquivCexATA] using hchMem _ hmem0
  have hch1 : ch (1, .active (v15 + t')) = [.loc 2] := by
    simpa [regEquivCexATA] using hchMem _ hmem1
  have hr0 : ((2 : Fin 3), ClockVal.active (v12 + t')) ∈ γ₄ :=
    (hγ₄ _).2 ⟨_, hmem0, by rw [hch0, Conjunct.mem_minModel_iff]; simp⟩
  have hr1 : ((2 : Fin 3), ClockVal.active (v15 + t')) ∈ γ₄ :=
    (hγ₄ _).2 ⟨_, hmem1, by rw [hch1, Conjunct.mem_minModel_iff]; simp⟩
  have hpair_sub : {((2 : Fin 3), ClockVal.active (v12 + t')),
      ((2 : Fin 3), ClockVal.active (v15 + t'))} ⊆ γ₄ := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hr0
    · rw [Finset.mem_singleton.1 hs]; exact hr1
  have hne_pair : ((2 : Fin 3), ClockVal.active (v12 + t')) ≠
      ((2 : Fin 3), ClockVal.active (v15 + t')) := by
    intro hEq
    have hadd : v12 + t' = v15 + t' := by injection (congrArg Prod.snd hEq)
    exact hne12_15 (add_right_cancel hadd)
  have hcard4 : 2 ≤ γ₄.card := by
    have h1 := Finset.card_le_card hpair_sub
    rwa [Finset.card_pair hne_pair] at h1
  rcases hent42 with ⟨γ₂'', hsub2, e42, _, _, _⟩
  have hcardEq : γ₄.card = γ₂''.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr e42
  have hcard2'' : γ₂''.card ≤ 1 := le_trans (Finset.card_le_card hsub2) (by simp [γ₂'])
  omega

/-! ### Example 5.2 (`eg:z2z3`, `main.tex:840-873`) -/

/-- Zone `Z₁` from Fig. 4 / Example 5.2 (`main.tex:813-819`): active variables `x_{q,1}, x_{q,2}`
with constraints `x_{q,2} - x_{q,1} ≤ 0` and `x_{q,1} - x_{q,2} ≤ 2`. -/
def exampleZ1 : ZoneNode Unit where
  zone :=
    { vars := {((), 1), ((), 2)}
      graph := ⟨fun u w ↦ match u, w with
        | some x, some y =>
          if x.1.2 = 1 ∧ y.1.2 = 2 then .finite .le 0
          else if x.1.2 = 2 ∧ y.1.2 = 1 then .finite .le 2
          else .infty
        | _, _ => .infty⟩ }
  inactive := ∅

/-- Zone `Z₂` from Fig. 4 / Example 5.2 (`main.tex:821-831`): active variables
`x_{q,1}, x_{q,2}, x_{q,3}` with `x_{q,j} - x_{q,i} ≤ 0` and `x_{q,i} - x_{q,j} ≤ 3` for `i < j`. -/
def exampleZ2 : ZoneNode Unit where
  zone :=
    { vars := {((), 1), ((), 2), ((), 3)}
      graph := ⟨fun u w ↦ match u, w with
        | some x, some y =>
          if x.1.2 < y.1.2 then .finite .le 0
          else if y.1.2 < x.1.2 then .finite .le 3
          else .infty
        | _, _ => .infty⟩ }
  inactive := ∅

/-- **Example 5.2 (`eg:z2z3`, `main.tex:840-873`)**: `(Z₁, ∅) ⊑₃ (Z₂, ∅)`. -/
theorem example_z2z3_entails : NodeEntails 3 exampleZ1 exampleZ2 := by
  classical
  intro γ₂ hγ₂
  rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ₂
  rcases hγ₂ with ⟨hAct₂, hsat₂, hmem₂⟩
  have hG₂ := ((Zone.satVal_iff _ _).1 hsat₂).2
  rw [DistGraph.sat_iff] at hG₂
  let x1 : {x // x ∈ exampleZ2.zone.vars} := ⟨((), 1), by simp [exampleZ2]⟩
  let x2 : {x // x ∈ exampleZ2.zone.vars} := ⟨((), 2), by simp [exampleZ2]⟩
  let x3 : {x // x ∈ exampleZ2.zone.vars} := ⟨((), 3), by simp [exampleZ2]⟩
  have hv21 : (hAct₂ x2 : ℝ) ≤ (hAct₂ x1 : ℝ) := by
    have h := hG₂ (some x1) (some x2)
    rw [DistGraph.evalVal_some, DistGraph.evalVal_some] at h
    have hw : exampleZ2.zone.graph.weight (some x1) (some x2) = .finite .le 0 := by
      simp [exampleZ2, x1, x2]
    rw [hw, Bound.sat_finite_le, Int.cast_zero] at h
    linarith
  have hv32 : (hAct₂ x3 : ℝ) ≤ (hAct₂ x2 : ℝ) := by
    have h := hG₂ (some x2) (some x3)
    rw [DistGraph.evalVal_some, DistGraph.evalVal_some] at h
    have hw : exampleZ2.zone.graph.weight (some x2) (some x3) = .finite .le 0 := by
      simp [exampleZ2, x2, x3]
    rw [hw, Bound.sat_finite_le, Int.cast_zero] at h
    linarith
  have hv13 : (hAct₂ x1 : ℝ) - (hAct₂ x3 : ℝ) ≤ 3 := by
    have h := hG₂ (some x3) (some x1)
    rw [DistGraph.evalVal_some, DistGraph.evalVal_some] at h
    have hw : exampleZ2.zone.graph.weight (some x3) (some x1) = .finite .le 3 := by
      simp [exampleZ2, x1, x3]
    rw [hw, Bound.sat_finite_le, Int.cast_ofNat] at h
    linarith
  -- Helper: any pair `a, b ∈ {hAct₂ x1, hAct₂ x2, hAct₂ x3}` with `0 ≤ a - b ≤ 2` yields a witness.
  have mkWitness : ∀ (i₁ i₂ : {x // x ∈ exampleZ2.zone.vars}),
      (hAct₂ i₂ : ℝ) ≤ (hAct₂ i₁ : ℝ) → (hAct₂ i₁ : ℝ) - (hAct₂ i₂ : ℝ) ≤ 2 →
      ∃ γ₁ ∈ exampleZ1.semantics, ConfigEntails 3 γ₁ γ₂ := by
    intro i₁ i₂ hle hdiff
    let hAct₁ : {x // x ∈ exampleZ1.zone.vars} → NNReal := fun x ↦
      if x.1.2 = 1 then hAct₂ i₁ else hAct₂ i₂
    have hsat₁ : exampleZ1.zone.SatVal (fun x ↦ (hAct₁ x : ℝ)) := by
      rw [Zone.satVal_iff]
      refine ⟨fun x ↦ (hAct₁ x).coe_nonneg, (DistGraph.sat_iff _ _).2 fun u w ↦ ?_⟩
      cases u with
      | none => exact Bound.sat_infty _
      | some a =>
        cases w with
        | none => exact Bound.sat_infty _
        | some b =>
          rw [DistGraph.evalVal_some, DistGraph.evalVal_some]
          simp only [exampleZ1]
          split_ifs with h12 h21
          · simp only [Bound.sat_finite_le, Int.cast_zero, hAct₁, h12.1,
              show b.1.2 ≠ 1 by omega, ↓reduceIte]
            linarith
          · simp only [Bound.sat_finite_le, Int.cast_ofNat, hAct₁, h21.2,
              show a.1.2 ≠ 1 by omega, ↓reduceIte]
            linarith
          · exact Bound.sat_infty _
    refine ⟨exampleZ1.configOf hAct₁, ZoneNode.configOf_mem_semantics hsat₁,
      ConfigEntails.of_subset 3 ?_⟩
    intro s hs
    rcases (ZoneNode.mem_configOf_iff exampleZ1 hAct₁ s).1 hs with ⟨x, rfl⟩ | ⟨q, hq, _⟩
    · rw [hmem₂]
      left
      dsimp only [hAct₁]
      split_ifs
      · exact ⟨i₁, rfl⟩
      · exact ⟨i₂, rfl⟩
    · exact (Finset.notMem_empty q hq).elim
  by_cases h12 : (hAct₂ x1 : ℝ) - (hAct₂ x2 : ℝ) ≤ 2
  · exact mkWitness x1 x2 hv21 h12
  · exact mkWitness x2 x3 hv32 (by linarith)

end Papers.arxiv_2501_17576
