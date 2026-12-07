module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Freeman, Daniel Haider, "Optimal
   lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval", arXiv:2502.09898
   (v1), https://arxiv.org/abs/2502.09898. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09898.Basic

/-!
# Phase-Retrieval Quotient Metric Space and Intensity Measurement Operator

Formalizes the real phase-retrieval domain $\mathbb{R}^n / {\sim}$ (`PhaseRay E`), its canonical
quotient metric $d([x]_\sim, [y]_\sim) = \min\{\|x - y\|, \|x + y\|\}$, and the intensity
measurement operator $\mathcal{M}([x]_\sim) = (|\langle x, \phi_i \rangle|)_{i \in I}$ from
Sections 1.C, 2.4, and 3.3 of `arXiv:2502.09898v1`.

## Main declarations

* Quotient space and metric: `phaseSetoid`, `phaseSetoid_iff_exists_abs_one_smul`, `PhaseRay`,
  `toPhaseRay`, `toPhaseRay_eq_iff`, `phaseDist`, `phaseDist_toPhaseRay`,
  `instMetricSpacePhaseRay`, `dist_toPhaseRay_eq`.
* Intensity measurement operator: `intensityMeasure`, `intensityMeasure_toPhaseRay_apply`,
  `lipschitzWith_intensityMeasure`.

## Source correspondence

From `main.tex` (`arXiv:2502.09898v1`):
* Section 1.C (line 170): `phaseSetoid`, `phaseSetoid_iff_exists_abs_one_smul`, `PhaseRay`.
* Section 2.4 (`\mathcal{M}`, lines 325–331): `intensityMeasure`,
  `intensityMeasure_toPhaseRay_apply`.
* Section 3.3 (line 738): `instMetricSpacePhaseRay`, `dist_toPhaseRay_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_09898

/-! ### Phase Equivalence Relation and Quotient Space -/

section QuotientSpace

/-- Equivalence relation `x ~ y ↔ x = y ∨ x = -y` identifying antipodal vectors. -/
def phaseSetoid (E : Type*) [AddCommGroup E] : Setoid E where
  r x y := x = y ∨ x = -y
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (by rw [h2, neg_neg]))
      trans := fun h1 h2 ↦ by
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _) }

/-- Definitional characterization of `(phaseSetoid E).r`. -/
@[simp]
theorem phaseSetoid_rel_iff {E : Type*} [AddCommGroup E] {x y : E} :
    (phaseSetoid E).r x y ↔ x = y ∨ x = -y := Iff.rfl

/-- Over `ℝ`, `x ~ y` holds if and only if `x = c • y` for some scalar `c : ℝ` with `|c| = 1`. -/
theorem phaseSetoid_iff_exists_abs_one_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {x y : E} :
    (phaseSetoid E).r x y ↔ ∃ c : ℝ, |c| = 1 ∧ x = c • y := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hxy⟩ ↦ ?_⟩
  · rcases h with rfl | rfl
    · exact ⟨1, by simp, (one_smul ℝ _).symm⟩
    · exact ⟨-1, by simp, (neg_one_smul ℝ _).symm⟩
  · rcases abs_eq (zero_le_one (α := ℝ)) |>.mp hc with rfl | rfl
    · exact Or.inl (by simpa using hxy)
    · exact Or.inr (by simpa using hxy)

/-- The quotient space `E / ~` identifying `x` with `-x` for real phase retrieval. -/
def PhaseRay (E : Type*) [AddCommGroup E] : Type _ :=
  Quotient (phaseSetoid E)

/-- Canonical projection `x ↦ [x]_~` onto `PhaseRay E`. -/
def toPhaseRay {E : Type*} [AddCommGroup E] (x : E) : PhaseRay E :=
  Quotient.mk (phaseSetoid E) x

/-- Definitional equation for `toPhaseRay`. -/
theorem toPhaseRay_def {E : Type*} [AddCommGroup E] (x : E) :
    toPhaseRay x = Quotient.mk (phaseSetoid E) x := rfl

/-- Equality of equivalence classes in `PhaseRay E`. -/
@[simp]
theorem toPhaseRay_eq_iff {E : Type*} [AddCommGroup E] {x y : E} :
    toPhaseRay x = toPhaseRay y ↔ x = y ∨ x = -y :=
  @Quotient.eq _ (phaseSetoid E) x y

@[simp]
theorem toPhaseRay_neg {E : Type*} [AddCommGroup E] (x : E) :
    toPhaseRay (-x) = toPhaseRay x :=
  toPhaseRay_eq_iff.mpr (Or.inr rfl)

/-- If `E` is a nontrivial additive commutative group, then `PhaseRay E` is nontrivial. -/
instance instNontrivialPhaseRay {E : Type*} [AddCommGroup E] [Nontrivial E] :
    Nontrivial (PhaseRay E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨⟨toPhaseRay x, toPhaseRay 0, fun h ↦ ?_⟩⟩
  rw [toPhaseRay_eq_iff, neg_zero, or_self] at h
  exact hx h

end QuotientSpace

/-! ### Quotient Metric on `PhaseRay E` -/

section QuotientMetric

variable {E : Type*} [NormedAddCommGroup E]

/-- Quotient distance `d([x], [y]) = min ‖x - y‖ ‖x + y‖` on `PhaseRay E`. -/
def phaseDist : PhaseRay E → PhaseRay E → ℝ :=
  Quotient.lift₂ (fun x y ↦ min ‖x - y‖ ‖x + y‖) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    have h1 : min ‖x₁ - y₁‖ ‖x₁ + y₁‖ = min ‖x₂ - y₁‖ ‖x₂ + y₁‖ := by
      rcases hx with rfl | rfl
      · rfl
      · have ha : ‖-x₂ - y₁‖ = ‖x₂ + y₁‖ := by
          rw [← norm_neg (-x₂ - y₁)]
          congr 1
          abel
        have hb : ‖-x₂ + y₁‖ = ‖x₂ - y₁‖ := by
          rw [← norm_neg (-x₂ + y₁)]
          congr 1
          abel
        rw [ha, hb, min_comm]
    have h2 : min ‖x₂ - y₁‖ ‖x₂ + y₁‖ = min ‖x₂ - y₂‖ ‖x₂ + y₂‖ := by
      rcases hy with rfl | rfl
      · rfl
      · have ha : ‖x₂ - -y₂‖ = ‖x₂ + y₂‖ := by
          congr 1
          abel
        have hb : ‖x₂ + -y₂‖ = ‖x₂ - y₂‖ := by
          congr 1
          abel
        rw [ha, hb, min_comm]
    exact h1.trans h2

@[simp]
theorem phaseDist_toPhaseRay (x y : E) :
    phaseDist (toPhaseRay x) (toPhaseRay y) = min ‖x - y‖ ‖x + y‖ := rfl

theorem phaseDist_nonneg (p q : PhaseRay E) : 0 ≤ phaseDist p q :=
  Quotient.inductionOn₂ p q fun _ _ ↦ le_min (norm_nonneg _) (norm_nonneg _)

theorem phaseDist_self (p : PhaseRay E) : phaseDist p p = 0 :=
  Quotient.inductionOn p fun x ↦ by
    change phaseDist (toPhaseRay x) (toPhaseRay x) = 0
    simp

theorem phaseDist_comm (p q : PhaseRay E) : phaseDist p q = phaseDist q p :=
  Quotient.inductionOn₂ p q fun x y ↦ by
    change phaseDist (toPhaseRay x) (toPhaseRay y) = phaseDist (toPhaseRay y) (toPhaseRay x)
    simp [norm_sub_rev, add_comm]

theorem phaseDist_eq_zero_iff {p q : PhaseRay E} : phaseDist p q = 0 ↔ p = q :=
  Quotient.inductionOn₂ p q fun x y ↦ by
    change phaseDist (toPhaseRay x) (toPhaseRay y) = 0 ↔ toPhaseRay x = toPhaseRay y
    simp only [phaseDist_toPhaseRay, toPhaseRay_eq_iff, min_eq_iff, norm_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1), fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨rfl, by simp⟩

theorem phaseDist_triangle (p q r : PhaseRay E) :
    phaseDist p r ≤ phaseDist p q + phaseDist q r :=
  Quotient.inductionOn₃ p q r fun x y z ↦ by
    change phaseDist (toPhaseRay x) (toPhaseRay z) ≤
      phaseDist (toPhaseRay x) (toPhaseRay y) + phaseDist (toPhaseRay y) (toPhaseRay z)
    simp only [phaseDist_toPhaseRay]
    rcases le_total ‖x - y‖ ‖x + y‖ with hxy | hxy <;>
      rcases le_total ‖y - z‖ ‖y + z‖ with hyz | hyz
    · rw [min_eq_left hxy, min_eq_left hyz]
      exact (min_le_left _ _).trans (norm_sub_le_norm_sub_add_norm_sub x y z)
    · rw [min_eq_left hxy, min_eq_right hyz]
      have htri : ‖x + z‖ ≤ ‖x - y‖ + ‖y + z‖ := by
        have heq : x + z = (x - y) + (y + z) := by abel
        rw [heq]
        exact norm_add_le (x - y) (y + z)
      exact (min_le_right _ _).trans htri
    · rw [min_eq_right hxy, min_eq_left hyz]
      have htri : ‖x + z‖ ≤ ‖x + y‖ + ‖y - z‖ := by
        have heq : (x + y) - (y - z) = x + z := by abel
        simpa [heq] using norm_sub_le (x + y) (y - z)
      exact (min_le_right _ _).trans htri
    · rw [min_eq_right hxy, min_eq_right hyz]
      have htri : ‖x - z‖ ≤ ‖x + y‖ + ‖y + z‖ := by
        have heq : (x + y) - (y + z) = x - z := by abel
        simpa [heq] using norm_sub_le (x + y) (y + z)
      exact (min_le_left _ _).trans htri

/-- `MetricSpace` structure on `PhaseRay E` induced by `d([x], [y]) = min ‖x - y‖ ‖x + y‖`. -/
instance instMetricSpacePhaseRay : MetricSpace (PhaseRay E) where
  dist := phaseDist
  dist_self := phaseDist_self
  dist_comm := phaseDist_comm
  dist_triangle := phaseDist_triangle
  eq_of_dist_eq_zero := phaseDist_eq_zero_iff.mp

@[simp]
theorem dist_toPhaseRay_eq (x y : E) :
    dist (toPhaseRay x) (toPhaseRay y) = min ‖x - y‖ ‖x + y‖ := rfl

end QuotientMetric

/-! ### Intensity Measurement Operator -/

section IntensityOperator

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The intensity measurement operator `ℳ([x]_~) = (|⟪x, Φ i⟫_ℝ|)_{i ∈ I}` for phase retrieval. -/
noncomputable def intensityMeasure (Φ : I → E) : PhaseRay E → EuclideanSpace ℝ I :=
  Quotient.lift (fun x ↦ WithLp.toLp 2 fun i ↦ |⟪x, Φ i⟫_ℝ|) fun x y h ↦ by
    ext i
    rcases h with rfl | rfl
    · rfl
    · simp [inner_neg_left, abs_neg]

@[simp]
theorem intensityMeasure_toPhaseRay_apply (Φ : I → E) (x : E) (i : I) :
    intensityMeasure Φ (toPhaseRay x) i = |⟪x, Φ i⟫_ℝ| := rfl

/-- Upper Lipschitz bound `√B` for `intensityMeasure Φ` with respect to the quotient metric on
`PhaseRay E`. -/
theorem lipschitzWith_intensityMeasure [Fintype I] {Φ : I → E} {A B : ℝ}
    (hAB : FiniteFrame.HasBounds ℝ A B Φ) :
    LipschitzWith (Real.toNNReal (Real.sqrt B)) (intensityMeasure Φ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg B)]
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change dist (intensityMeasure Φ (toPhaseRay x)) (intensityMeasure Φ (toPhaseRay y)) ≤
    Real.sqrt B * dist (toPhaseRay x) (toPhaseRay y)
  have hsq : dist (intensityMeasure Φ (toPhaseRay x)) (intensityMeasure Φ (toPhaseRay y)) ^ 2 ≤
      (Real.sqrt B * dist (toPhaseRay x) (toPhaseRay y)) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hAB.pos_upper.le,
      dist_toPhaseRay_eq]
    have hcoord (i : I) :
        ‖(intensityMeasure Φ (toPhaseRay x) - intensityMeasure Φ (toPhaseRay y)) i‖ ^ 2 ≤
          min (‖⟪Φ i, x - y⟫_ℝ‖ ^ 2) (‖⟪Φ i, x + y⟫_ℝ‖ ^ 2) := by
      simp only [PiLp.sub_apply, intensityMeasure_toPhaseRay_apply, Real.norm_eq_abs, sq_abs]
      refine le_min ?_ ?_
      · have h1 : |(|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|)| ≤ |⟪x - y, Φ i⟫_ℝ| := by
          rw [inner_sub_left]
          exact abs_abs_sub_abs_le ⟪x, Φ i⟫_ℝ ⟪y, Φ i⟫_ℝ
        simpa only [sq_abs, real_inner_comm] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      · have h1 : |(|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|)| ≤ |⟪x + y, Φ i⟫_ℝ| := by
          have habs : |⟪y, Φ i⟫_ℝ| = |-⟪y, Φ i⟫_ℝ| := (abs_neg _).symm
          rw [habs, ← sub_neg_eq_add, inner_sub_left, inner_neg_left, sub_neg_eq_add]
          simpa only [sub_neg_eq_add] using abs_abs_sub_abs_le ⟪x, Φ i⟫_ℝ (-⟪y, Φ i⟫_ℝ)
        simpa only [sq_abs, real_inner_comm] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsum_le : ∑ i : I,
        ‖(intensityMeasure Φ (toPhaseRay x) - intensityMeasure Φ (toPhaseRay y)) i‖ ^ 2 ≤
        min (B * ‖x - y‖ ^ 2) (B * ‖x + y‖ ^ 2) := by
      refine le_min ?_ ?_
      · exact (Finset.sum_le_sum fun i _ ↦ (hcoord i).trans (min_le_left _ _)).trans
          (hAB.upper_bound (x - y))
      · exact (Finset.sum_le_sum fun i _ ↦ (hcoord i).trans (min_le_right _ _)).trans
          (hAB.upper_bound (x + y))
    rcases le_total ‖x - y‖ ‖x + y‖ with (hle : ‖x - y‖ ≤ ‖x + y‖) | (hge : ‖x + y‖ ≤ ‖x - y‖)
    · rw [min_eq_left hle]
      exact hsum_le.trans (min_le_left _ _)
    · rw [min_eq_right hge]
      exact hsum_le.trans (min_le_right _ _)
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg B) dist_nonneg)).mp hsq

end IntensityOperator

end Papers.arxiv_2502_09898
