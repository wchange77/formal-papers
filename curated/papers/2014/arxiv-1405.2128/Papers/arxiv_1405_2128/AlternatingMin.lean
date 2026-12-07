module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Cai, "Variational Image
   Segmentation Model Coupled with Image Restoration Achievements", arXiv:1405.2128 (v1),
   https://arxiv.org/abs/1405.2128. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_1405_2128.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Three-Block Alternating Minimization: Monotonicity and Subsequence Convergence

This module formalizes Section 4 (Theorems 2 and 3) of Xiaohao Cai, *Variational Image
Segmentation Model Coupled with Image Restoration Achievements* (`arXiv:1405.2128v1`), using
standard Lean axioms:

- **Theorem 2** (`am_monotone_ineq_one`, `am_monotone_ineq_two`, `am_monotone_ineq_three`,
  `am_energy_antitone`, `am_monotone_tendsto_iInf`, `am_monotone_tendsto`):
  monotonic descent and convergence of the energy along a three-block alternating minimization
  sequence.
- **Theorem 3 (unconditional parts)** (`am_subseq_partial_min_x`, `am_subseq_partial_min_z`,
  `am_tendsto_isPartialMinimizer`): partial minimality in the `x`- and `z`-blocks for every
  convergent subsequence, and full partial minimality whenever the entire sequence converges.
- **Counterexample to the literal Theorem 3** (`counterexample_am_cong_literal`,
  `not_am_cong_literal`): a continuous, nonnegative energy on compact closed intervals in
  `EuclideanSpace ℝ (Fin 1)` with a period-2 three-block alternating minimization sequence whose
  even subsequence converges to a limit that fails partial minimality in the `y`-block.
- **Sharp repair of Theorem 3** (`am_subseq_isPartialMinimizer_of_unique_z`,
  `am_subseq_isPartialMinimizer_of_bounded_unique_z`): under a cluster point for the shifted
  `z`-subsequence (supplied automatically by boundedness in any proper space) and uniqueness of
  the `z`-minimizer at the limit, every convergent subsequence limit is a partial minimizer.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1405_2128

/-! ### Theorem 2: Monotonicity of Three-Block Alternating Minimization -/

section Monotonicity

variable {α β γ : Type*} {E : α → β → γ → ℝ}
  {X : Set α} {Y : Set β} {Z : Set γ}
  {x : ℕ → α} {y : ℕ → β} {z : ℕ → γ}

/-- Single `x`-update descent along a three-block alternating minimization sequence. -/
theorem am_step_x_le (h : IsThreeBlockAMSeq E X Y Z x y z) (k : ℕ) :
    E (x (k + 1)) (y (k + 1)) (z (k + 1)) ≤ E (x k) (y (k + 1)) (z (k + 1)) :=
  h.min_x (k + 1) (h.mem_x k)

/-- Single `y`-update descent along a three-block alternating minimization sequence. -/
theorem am_step_y_le (h : IsThreeBlockAMSeq E X Y Z x y z) (k : ℕ) :
    E (x k) (y (k + 1)) (z (k + 1)) ≤ E (x k) (y k) (z (k + 1)) :=
  h.min_y k (h.mem_y k)

/-- Single `z`-update descent along a three-block alternating minimization sequence. -/
theorem am_step_z_le (h : IsThreeBlockAMSeq E X Y Z x y z) (k : ℕ) :
    E (x k) (y k) (z (k + 1)) ≤ E (x k) (y k) (z k) :=
  h.min_z k (h.mem_z k)

/-- Third inequality of Theorem 2: full-cycle descent of the energy sequence. -/
theorem am_monotone_ineq_three (h : IsThreeBlockAMSeq E X Y Z x y z) (k : ℕ) :
    E (x (k + 1)) (y (k + 1)) (z (k + 1)) ≤ E (x k) (y k) (z k) :=
  (am_step_x_le h k).trans <| (am_step_y_le h k).trans (am_step_z_le h k)

/-- First inequality of Theorem 2: descent between shifted `(x, y, z)` triples for `k ≥ 1`. -/
theorem am_monotone_ineq_one (h : IsThreeBlockAMSeq E X Y Z x y z) {k : ℕ} (hk : 1 ≤ k) :
    E (x k) (y (k + 1)) (z (k + 1)) ≤ E (x (k - 1)) (y k) (z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  exact (am_step_y_le h (m + 1)).trans <|
    (am_step_z_le h (m + 1)).trans (am_step_x_le h m)

/-- Second inequality of Theorem 2: descent between `z`-updated triples for `k ≥ 1`. -/
theorem am_monotone_ineq_two (h : IsThreeBlockAMSeq E X Y Z x y z) {k : ℕ} (hk : 1 ≤ k) :
    E (x k) (y k) (z (k + 1)) ≤ E (x (k - 1)) (y (k - 1)) (z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  exact (am_step_z_le h (m + 1)).trans <|
    (am_step_x_le h m).trans (am_step_y_le h m)

/-- The energy sequence along a three-block alternating minimization iteration is antitone. -/
theorem am_energy_antitone (h : IsThreeBlockAMSeq E X Y Z x y z) :
    Antitone (fun k ↦ E (x k) (y k) (z k)) :=
  antitone_nat_of_succ_le (am_monotone_ineq_three h)

/-- Lower-boundedness of `E` on `X × Y × Z` characterized via an explicit lower bound. -/
theorem bddBelow_energy_image_iff :
    BddBelow {r : ℝ | ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, E a b c = r} ↔
      ∃ B : ℝ, ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, B ≤ E a b c := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, fun a ha b hb c hc ↦ hB ⟨a, ha, b, hb, c, hc, rfl⟩⟩
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro r ⟨a, ha, b, hb, c, hc, rfl⟩
    exact hB a ha b hb c hc

/-- A lower bound on `E` over `X × Y × Z` implies lower-boundedness of the energy iterates. -/
theorem am_energy_bddBelow (h : IsThreeBlockAMSeq E X Y Z x y z)
    (hBdd : BddBelow {r : ℝ | ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, E a b c = r}) :
    BddBelow (Set.range (fun k ↦ E (x k) (y k) (z k))) := by
  rcases hBdd with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro r ⟨k, rfl⟩
  exact hB ⟨x k, h.mem_x k, y k, h.mem_y k, z k, h.mem_z k, rfl⟩

/-- Monotone convergence of the energy sequence in Theorem 2 to its infimum. -/
theorem am_monotone_tendsto_iInf (h : IsThreeBlockAMSeq E X Y Z x y z)
    (hBdd : BddBelow {r : ℝ | ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, E a b c = r}) :
    Tendsto (fun k ↦ E (x k) (y k) (z k)) atTop (𝓝 (⨅ k, E (x k) (y k) (z k))) :=
  tendsto_atTop_ciInf (am_energy_antitone h) (am_energy_bddBelow h hBdd)

/-- Theorem 2: if `E` is bounded below on `X × Y × Z`, then the energy sequence converges. -/
theorem am_monotone_tendsto (h : IsThreeBlockAMSeq E X Y Z x y z)
    (hBdd : BddBelow {r : ℝ | ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, E a b c = r}) :
    ∃ L : ℝ, Tendsto (fun k ↦ E (x k) (y k) (z k)) atTop (𝓝 L) :=
  ⟨⨅ k, E (x k) (y k) (z k), am_monotone_tendsto_iInf h hBdd⟩

end Monotonicity

/-! ### Theorem 3: Unconditional Subsequence and Full-Sequence Partial Minimality -/

section SubsequenceConvergence

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
  {E : α → β → γ → ℝ} {X : Set α} {Y : Set β} {Z : Set γ}
  {x : ℕ → α} {y : ℕ → β} {z : ℕ → γ}

/-- Unconditional `x`-block part of Theorem 3: any convergent subsequence limit lies in
`X × Y × Z` and minimizes `E(·, y*, z*)` over `X`. -/
theorem am_subseq_partial_min_x (hX : IsClosed X) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hE : Continuous (fun p : α × β × γ ↦ E p.1 p.2.1 p.2.2))
    (h : IsThreeBlockAMSeq E X Y Z x y z)
    {φ : ℕ → ℕ} {xStar : α} {yStar : β} {zStar : γ}
    (hlim : Tendsto (fun i ↦ (x (φ i), y (φ i), z (φ i))) atTop (𝓝 (xStar, yStar, zStar))) :
    xStar ∈ X ∧ yStar ∈ Y ∧ zStar ∈ Z ∧ IsMinOn (fun x' ↦ E x' yStar zStar) X xStar := by
  have hxLim : Tendsto (fun i ↦ x (φ i)) atTop (𝓝 xStar) :=
    (continuous_fst.tendsto _).comp hlim
  have hyLim : Tendsto (fun i ↦ y (φ i)) atTop (𝓝 yStar) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp hlim
  have hzLim : Tendsto (fun i ↦ z (φ i)) atTop (𝓝 zStar) :=
    (continuous_snd.comp continuous_snd |>.tendsto _).comp hlim
  refine ⟨hX.mem_of_tendsto hxLim (Eventually.of_forall fun i ↦ h.mem_x (φ i)),
    hY.mem_of_tendsto hyLim (Eventually.of_forall fun i ↦ h.mem_y (φ i)),
    hZ.mem_of_tendsto hzLim (Eventually.of_forall fun i ↦ h.mem_z (φ i)), ?_⟩
  intro x' hx'
  have hLHS : Tendsto (fun i ↦ E (x (φ i)) (y (φ i)) (z (φ i))) atTop
      (𝓝 (E xStar yStar zStar)) :=
    (hE.tendsto (xStar, yStar, zStar)).comp hlim
  have hRHS : Tendsto (fun i ↦ E x' (y (φ i)) (z (φ i))) atTop (𝓝 (E x' yStar zStar)) := by
    have hTriple : Tendsto (fun i ↦ (x', y (φ i), z (φ i))) atTop (𝓝 (x', yStar, zStar)) :=
      tendsto_const_nhds.prodMk_nhds (hyLim.prodMk_nhds hzLim)
    exact (hE.tendsto (x', yStar, zStar)).comp hTriple
  exact le_of_tendsto_of_tendsto' hLHS hRHS fun i ↦ h.min_x (φ i) hx'

/-- Unconditional `z`-block part of Theorem 3: any convergent subsequence limit minimizes
`E(x*, y*, ·)` over `Z`. -/
theorem am_subseq_partial_min_z
    (hE : Continuous (fun p : α × β × γ ↦ E p.1 p.2.1 p.2.2))
    (h : IsThreeBlockAMSeq E X Y Z x y z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : α} {yStar : β} {zStar : γ}
    (hlim : Tendsto (fun i ↦ (x (φ i), y (φ i), z (φ i))) atTop (𝓝 (xStar, yStar, zStar))) :
    IsMinOn (fun z' ↦ E xStar yStar z') Z zStar := by
  have hxLim : Tendsto (fun i ↦ x (φ i)) atTop (𝓝 xStar) :=
    (continuous_fst.tendsto _).comp hlim
  have hyLim : Tendsto (fun i ↦ y (φ i)) atTop (𝓝 yStar) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp hlim
  intro z' hz'
  have hlimShift :
      Tendsto (fun i ↦ (x (φ (i + 1)), y (φ (i + 1)), z (φ (i + 1)))) atTop
        (𝓝 (xStar, yStar, zStar)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hLHS : Tendsto (fun i ↦ E (x (φ (i + 1))) (y (φ (i + 1))) (z (φ (i + 1)))) atTop
      (𝓝 (E xStar yStar zStar)) :=
    (hE.tendsto (xStar, yStar, zStar)).comp hlimShift
  have hRHS : Tendsto (fun i ↦ E (x (φ i)) (y (φ i)) z') atTop (𝓝 (E xStar yStar z')) := by
    have hTriple : Tendsto (fun i ↦ (x (φ i), y (φ i), z')) atTop (𝓝 (xStar, yStar, z')) :=
      hxLim.prodMk_nhds (hyLim.prodMk_nhds tendsto_const_nhds)
    exact (hE.tendsto (xStar, yStar, z')).comp hTriple
  refine le_of_tendsto_of_tendsto' hLHS hRHS fun i ↦ ?_
  have hle : φ i + 1 ≤ φ (i + 1) := hφ (Nat.lt_succ_self i)
  calc
    E (x (φ (i + 1))) (y (φ (i + 1))) (z (φ (i + 1)))
        ≤ E (x (φ i + 1)) (y (φ i + 1)) (z (φ i + 1)) := am_energy_antitone h hle
    _ ≤ E (x (φ i)) (y (φ i + 1)) (z (φ i + 1)) := am_step_x_le h (φ i)
    _ ≤ E (x (φ i)) (y (φ i)) (z (φ i + 1)) := am_step_y_le h (φ i)
    _ ≤ E (x (φ i)) (y (φ i)) z' := h.min_z (φ i) hz'

/-- Unconditional full-sequence convergence: if the entire alternating minimization sequence
converges to `(x*, y*, z*)`, then `(x*, y*, z*)` is a partial minimizer. -/
theorem am_tendsto_isPartialMinimizer (hX : IsClosed X) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hE : Continuous (fun p : α × β × γ ↦ E p.1 p.2.1 p.2.2))
    (h : IsThreeBlockAMSeq E X Y Z x y z)
    {xStar : α} {yStar : β} {zStar : γ}
    (hlim : Tendsto (fun k ↦ (x k, y k, z k)) atTop (𝓝 (xStar, yStar, zStar))) :
    IsPartialMinimizer E X Y Z xStar yStar zStar := by
  have hPartX := am_subseq_partial_min_x hX hY hZ hE h (φ := id) hlim
  have hPartZ := am_subseq_partial_min_z hE h strictMono_id hlim
  refine isPartialMinimizer_iff.mpr
    ⟨hPartX.1, hPartX.2.1, hPartX.2.2.1, isMinOn_iff.mp hPartX.2.2.2, ?_, isMinOn_iff.mp hPartZ⟩
  have hxLim : Tendsto x atTop (𝓝 xStar) :=
    (continuous_fst.tendsto _).comp hlim
  have hzLim : Tendsto z atTop (𝓝 zStar) :=
    (continuous_snd.comp continuous_snd |>.tendsto _).comp hlim
  intro y' hy'
  have hlimShift :
      Tendsto (fun k ↦ (x (k + 1), y (k + 1), z (k + 1))) atTop (𝓝 (xStar, yStar, zStar)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hLHS : Tendsto (fun k ↦ E (x (k + 1)) (y (k + 1)) (z (k + 1))) atTop
      (𝓝 (E xStar yStar zStar)) :=
    (hE.tendsto (xStar, yStar, zStar)).comp hlimShift
  have hzShift : Tendsto (fun k ↦ z (k + 1)) atTop (𝓝 zStar) :=
    hzLim.comp (tendsto_add_atTop_nat 1)
  have hRHS : Tendsto (fun k ↦ E (x k) y' (z (k + 1))) atTop (𝓝 (E xStar y' zStar)) := by
    have hTriple : Tendsto (fun k ↦ (x k, y', z (k + 1))) atTop (𝓝 (xStar, y', zStar)) :=
      hxLim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hzShift)
    exact (hE.tendsto (xStar, y', zStar)).comp hTriple
  refine le_of_tendsto_of_tendsto' hLHS hRHS fun k ↦ ?_
  exact (am_step_x_le h k).trans (h.min_y k hy')

end SubsequenceConvergence

/-! ### Counterexample Disproving the Literal Statement of Theorem 3 -/

section Counterexample

private abbrev R1 : Type := EuclideanSpace ℝ (Fin 1)

private noncomputable def ceUnitVec : R1 := WithLp.toLp 2 ![1]

private lemma ceUnitVec_zero : ceUnitVec 0 = 1 := rfl

private lemma ceZero_zero : (0 : R1) 0 = 0 := rfl

private def ceBox : Set R1 := {v : R1 | v 0 ∈ Set.Icc (0 : ℝ) 1}

private noncomputable def ceEnergy (x y z : R1) : ℝ :=
  min 1 ((x 0) ^ 2 + (y 0 - 1) ^ 2 + (z 0) ^ 2)

private noncomputable def ceX (k : ℕ) : R1 :=
  if Even k then 0 else ceUnitVec

private def ceY (_ : ℕ) : R1 := 0

private noncomputable def ceZ (k : ℕ) : R1 :=
  if Even k then 0 else ceUnitVec

private lemma ceBox_isClosed : IsClosed ceBox := by
  have hcont : Continuous (fun v : R1 ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  exact isClosed_Icc.preimage hcont

private lemma ceBox_isCompact : IsCompact ceBox := by
  have hpi : Continuous (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    exact continuous_id
  have hcont : Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : R1)) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp hpi
  have himg : (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : R1)) '' Set.Icc (0 : ℝ) 1 = ceBox := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hv
      refine ⟨v 0, hv, ?_⟩
      ext i
      fin_cases i
      rfl
  rw [← himg]
  exact isCompact_Icc.image hcont

private lemma ceEnergy_continuous :
    Continuous (fun p : R1 × R1 × R1 ↦ ceEnergy p.1 p.2.1 p.2.2) := by
  have hcoord : Continuous (fun v : R1 ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hx : Continuous (fun p : R1 × R1 × R1 ↦ p.1 0) := hcoord.comp continuous_fst
  have hy : Continuous (fun p : R1 × R1 × R1 ↦ p.2.1 0) :=
    hcoord.comp (continuous_fst.comp continuous_snd)
  have hz : Continuous (fun p : R1 × R1 × R1 ↦ p.2.2 0) :=
    hcoord.comp (continuous_snd.comp continuous_snd)
  exact continuous_const.min (((hx.pow 2).add ((hy.sub continuous_const).pow 2)).add (hz.pow 2))

private lemma ceEnergy_nonneg (a b c : R1) : 0 ≤ ceEnergy a b c := by
  refine le_min zero_le_one ?_
  positivity

private lemma ceEnergy_eq_one_of_y_zero (a c : R1) : ceEnergy a 0 c = 1 := by
  unfold ceEnergy
  refine min_eq_left ?_
  rw [ceZero_zero]
  nlinarith [sq_nonneg (a 0), sq_nonneg (c 0)]

private lemma ceEnergy_eq_one_of_x_or_z_one {a b c : R1}
    (h : a 0 = 1 ∨ c 0 = 1) : ceEnergy a b c = 1 := by
  unfold ceEnergy
  refine min_eq_left ?_
  rcases h with ha | hc
  · rw [ha]
    nlinarith [sq_nonneg (b 0 - 1), sq_nonneg (c 0)]
  · rw [hc]
    nlinarith [sq_nonneg (a 0), sq_nonneg (b 0 - 1)]

private lemma ceSeq_isAM : IsThreeBlockAMSeq ceEnergy ceBox ceBox ceBox ceX ceY ceZ where
  mem_x k := by
    unfold ceX ceBox
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  mem_y _ := ⟨le_rfl, zero_le_one⟩
  mem_z k := by
    unfold ceZ ceBox
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  min_x k x' _ := by
    change ceEnergy (ceX k) 0 (ceZ k) ≤ ceEnergy x' 0 (ceZ k)
    rw [ceEnergy_eq_one_of_y_zero, ceEnergy_eq_one_of_y_zero]
  min_z k z' _ := by
    change ceEnergy (ceX k) 0 (ceZ (k + 1)) ≤ ceEnergy (ceX k) 0 z'
    rw [ceEnergy_eq_one_of_y_zero, ceEnergy_eq_one_of_y_zero]
  min_y k y' _ := by
    change ceEnergy (ceX k) 0 (ceZ (k + 1)) ≤ ceEnergy (ceX k) y' (ceZ (k + 1))
    have h1 : ceX k 0 = 1 ∨ ceZ (k + 1) 0 = 1 := by
      by_cases hk : Even k
      · right
        have hnot : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr hk
        simp [ceZ, hnot, ceUnitVec_zero]
      · left
        simp [ceX, hk, ceUnitVec_zero]
    rw [ceEnergy_eq_one_of_x_or_z_one h1, ceEnergy_eq_one_of_x_or_z_one h1]

/-- Explicit counterexample disproving the literal statement of Theorem 3 on closed, compact
boxes in `EuclideanSpace ℝ (Fin 1)` with a continuous nonnegative energy. -/
theorem counterexample_am_cong_literal :
    ∃ (X Y Z : Set (EuclideanSpace ℝ (Fin 1)))
      (E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (x y z : ℕ → EuclideanSpace ℝ (Fin 1))
      (φ : ℕ → ℕ)
      (xStar yStar zStar : EuclideanSpace ℝ (Fin 1)),
      IsClosed X ∧ IsClosed Y ∧ IsClosed Z ∧
      IsCompact X ∧ IsCompact Y ∧ IsCompact Z ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 1) ↦ E p.1 p.2.1 p.2.2) ∧
      (∀ a b c, 0 ≤ E a b c) ∧
      IsThreeBlockAMSeq E X Y Z x y z ∧
      StrictMono φ ∧
      Tendsto (fun i ↦ (x (φ i), y (φ i), z (φ i))) atTop (𝓝 (xStar, yStar, zStar)) ∧
      ¬ IsPartialMinimizer E X Y Z xStar yStar zStar := by
  refine ⟨ceBox, ceBox, ceBox, ceEnergy, ceX, ceY, ceZ, fun i ↦ 2 * i, 0, 0, 0,
    ceBox_isClosed, ceBox_isClosed, ceBox_isClosed,
    ceBox_isCompact, ceBox_isCompact, ceBox_isCompact,
    ceEnergy_continuous, ceEnergy_nonneg, ceSeq_isAM, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    omega
  · have heq : (fun i ↦ (ceX (2 * i), ceY (2 * i), ceZ (2 * i))) =
        fun _ ↦ ((0 : R1), (0 : R1), (0 : R1)) := by
      ext i
      · simp [ceX]
      · rfl
      · simp [ceZ]
    rw [heq]
    exact tendsto_const_nhds
  · intro hpm
    have hymin : ceEnergy 0 0 0 ≤ ceEnergy 0 ceUnitVec 0 :=
      (isPartialMinimizer_iff.mp hpm).2.2.2.2.1 ceUnitVec ⟨zero_le_one, le_rfl⟩
    have h0 : ceEnergy 0 0 0 = 1 := ceEnergy_eq_one_of_y_zero 0 0
    have h1 : ceEnergy 0 ceUnitVec 0 = 0 := by
      unfold ceEnergy
      rw [ceZero_zero, ceUnitVec_zero]
      norm_num
    linarith

/-- Direct refutation of the universal literal statement of Theorem 3. -/
theorem not_am_cong_literal :
    ¬ ∀ (X Y Z : Set (EuclideanSpace ℝ (Fin 1)))
        (E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
          EuclideanSpace ℝ (Fin 1) → ℝ)
        (x y z : ℕ → EuclideanSpace ℝ (Fin 1))
        (φ : ℕ → ℕ)
        (xStar yStar zStar : EuclideanSpace ℝ (Fin 1)),
        IsClosed X → IsClosed Y → IsClosed Z →
        Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
            EuclideanSpace ℝ (Fin 1) ↦ E p.1 p.2.1 p.2.2) →
        (∀ a b c, 0 ≤ E a b c) →
        IsThreeBlockAMSeq E X Y Z x y z →
        StrictMono φ →
        Tendsto (fun i ↦ (x (φ i), y (φ i), z (φ i))) atTop (𝓝 (xStar, yStar, zStar)) →
        IsPartialMinimizer E X Y Z xStar yStar zStar := by
  intro hall
  rcases counterexample_am_cong_literal with
    ⟨X, Y, Z, E, x, y, z, φ, xStar, yStar, zStar,
      hX, hY, hZ, _, _, _, hE, hNonneg, hAM, hφ, hlim, hnot⟩
  exact hnot (hall X Y Z E x y z φ xStar yStar zStar hX hY hZ hE hNonneg hAM hφ hlim)

end Counterexample

/-! ### Sharp Repair of Theorem 3 -/

section SharpRepair

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
  {E : α → β → γ → ℝ} {X : Set α} {Y : Set β} {Z : Set γ}
  {x : ℕ → α} {y : ℕ → β} {z : ℕ → γ}

/-- Sharp repair of Theorem 3: if the shifted `z`-subsequence `z (φ i + 1)` has a cluster point
in `Z` and the `z`-subproblem at `(x*, y*)` has a unique minimizer `z*`, then `(x*, y*, z*)`
is a partial minimizer. -/
theorem am_subseq_isPartialMinimizer_of_unique_z [TopologicalSpace γ]
    (hX : IsClosed X) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hE : Continuous (fun p : α × β × γ ↦ E p.1 p.2.1 p.2.2))
    (h : IsThreeBlockAMSeq E X Y Z x y z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : α} {yStar : β} {zStar : γ}
    (hlim : Tendsto (fun i ↦ (x (φ i), y (φ i), z (φ i))) atTop (𝓝 (xStar, yStar, zStar)))
    (hZ_cluster : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ zTilde ∈ Z, Tendsto (fun j ↦ z (φ (ψ j) + 1)) atTop (𝓝 zTilde))
    (hz_unique : ∀ z' ∈ Z, IsMinOn (fun w ↦ E xStar yStar w) Z z' → z' = zStar) :
    IsPartialMinimizer E X Y Z xStar yStar zStar := by
  have hPartX := am_subseq_partial_min_x hX hY hZ hE h hlim
  have hPartZ := am_subseq_partial_min_z hE h hφ hlim
  refine isPartialMinimizer_iff.mpr
    ⟨hPartX.1, hPartX.2.1, hPartX.2.2.1, isMinOn_iff.mp hPartX.2.2.2, ?_, isMinOn_iff.mp hPartZ⟩
  rcases hZ_cluster with ⟨ψ, hψ, zTilde, hzTildeZ, hzTildeLim⟩
  have hlimSub :
      Tendsto (fun j ↦ (x (φ (ψ j)), y (φ (ψ j)), z (φ (ψ j)))) atTop
        (𝓝 (xStar, yStar, zStar)) :=
    hlim.comp hψ.tendsto_atTop
  have hxSub : Tendsto (fun j ↦ x (φ (ψ j))) atTop (𝓝 xStar) :=
    (continuous_fst.tendsto _).comp hlimSub
  have hySub : Tendsto (fun j ↦ y (φ (ψ j))) atTop (𝓝 yStar) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp hlimSub
  have hzTildeMin : IsMinOn (fun w ↦ E xStar yStar w) Z zTilde := by
    intro w hw
    have hLHS :
        Tendsto (fun j ↦ E (x (φ (ψ j))) (y (φ (ψ j))) (z (φ (ψ j) + 1))) atTop
          (𝓝 (E xStar yStar zTilde)) := by
      have hTriple :
          Tendsto (fun j ↦ (x (φ (ψ j)), y (φ (ψ j)), z (φ (ψ j) + 1))) atTop
            (𝓝 (xStar, yStar, zTilde)) :=
        hxSub.prodMk_nhds (hySub.prodMk_nhds hzTildeLim)
      exact (hE.tendsto (xStar, yStar, zTilde)).comp hTriple
    have hRHS :
        Tendsto (fun j ↦ E (x (φ (ψ j))) (y (φ (ψ j))) w) atTop (𝓝 (E xStar yStar w)) := by
      have hTriple :
          Tendsto (fun j ↦ (x (φ (ψ j)), y (φ (ψ j)), w)) atTop (𝓝 (xStar, yStar, w)) :=
        hxSub.prodMk_nhds (hySub.prodMk_nhds tendsto_const_nhds)
      exact (hE.tendsto (xStar, yStar, w)).comp hTriple
    exact le_of_tendsto_of_tendsto' hLHS hRHS fun j ↦ h.min_z (φ (ψ j)) hw
  have hzTildeEq : zTilde = zStar := hz_unique zTilde hzTildeZ hzTildeMin
  rw [hzTildeEq] at hzTildeLim
  intro y' hy'
  have hlimShift :
      Tendsto (fun j ↦ (x (φ (ψ (j + 1))), y (φ (ψ (j + 1))), z (φ (ψ (j + 1))))) atTop
        (𝓝 (xStar, yStar, zStar)) :=
    hlimSub.comp (tendsto_add_atTop_nat 1)
  have hLHS :
      Tendsto (fun j ↦ E (x (φ (ψ (j + 1)))) (y (φ (ψ (j + 1)))) (z (φ (ψ (j + 1))))) atTop
        (𝓝 (E xStar yStar zStar)) :=
    (hE.tendsto (xStar, yStar, zStar)).comp hlimShift
  have hRHS :
      Tendsto (fun j ↦ E (x (φ (ψ j))) y' (z (φ (ψ j) + 1))) atTop (𝓝 (E xStar y' zStar)) := by
    have hTriple :
        Tendsto (fun j ↦ (x (φ (ψ j)), y', z (φ (ψ j) + 1))) atTop
          (𝓝 (xStar, y', zStar)) :=
      hxSub.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hzTildeLim)
    exact (hE.tendsto (xStar, y', zStar)).comp hTriple
  refine le_of_tendsto_of_tendsto' hLHS hRHS fun j ↦ ?_
  have hle : φ (ψ j) + 1 ≤ φ (ψ (j + 1)) := (hφ.comp hψ) (Nat.lt_succ_self j)
  calc
    E (x (φ (ψ (j + 1)))) (y (φ (ψ (j + 1)))) (z (φ (ψ (j + 1))))
        ≤ E (x (φ (ψ j) + 1)) (y (φ (ψ j) + 1)) (z (φ (ψ j) + 1)) := am_energy_antitone h hle
    _ ≤ E (x (φ (ψ j))) (y (φ (ψ j) + 1)) (z (φ (ψ j) + 1)) := am_step_x_le h (φ (ψ j))
    _ ≤ E (x (φ (ψ j))) y' (z (φ (ψ j) + 1)) := h.min_y (φ (ψ j)) hy'

/-- Corollary of the sharp repair in any proper metric space (in particular `ℝ^m` and
`EuclideanSpace ℝ (Fin m)`): boundedness of the `z`-iterates automatically supplies a cluster
point of `z (φ i + 1)` in `Z` via Bolzano–Weierstrass. -/
theorem am_subseq_isPartialMinimizer_of_bounded_unique_z [PseudoMetricSpace γ] [ProperSpace γ]
    (hX : IsClosed X) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hE : Continuous (fun p : α × β × γ ↦ E p.1 p.2.1 p.2.2))
    (h : IsThreeBlockAMSeq E X Y Z x y z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : α} {yStar : β} {zStar : γ}
    (hlim : Tendsto (fun i ↦ (x (φ i), y (φ i), z (φ i))) atTop (𝓝 (xStar, yStar, zStar)))
    (hZ_bdd : Bornology.IsBounded (Set.range z))
    (hz_unique : ∀ z' ∈ Z, IsMinOn (fun w ↦ E xStar yStar w) Z z' → z' = zStar) :
    IsPartialMinimizer E X Y Z xStar yStar zStar := by
  have hK : IsCompact (closure (Set.range z)) := hZ_bdd.isCompact_closure
  have hSub : closure (Set.range z) ⊆ Z :=
    closure_minimal (Set.range_subset_iff.mpr h.mem_z) hZ
  have hmem : ∀ i, z (φ i + 1) ∈ closure (Set.range z) := fun i ↦
    subset_closure ⟨φ i + 1, rfl⟩
  obtain ⟨zTilde, hzTildeK, ψ, hψ, hzTildeLim⟩ := hK.tendsto_subseq hmem
  exact am_subseq_isPartialMinimizer_of_unique_z hX hY hZ hE h hφ hlim
    ⟨ψ, hψ, zTilde, hSub hzTildeK, hzTildeLim⟩ hz_unique

end SharpRepair

end Papers.arxiv_1405_2128

end
