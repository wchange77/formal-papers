module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Papers.arxiv_2603_08807.HellingerDiffeo

/-!
# Hellinger-Penalized Distance on Function Spaces

Formalization of Section 3 (`\label{distance}`, lines 150–196) of Yuly Billig,
*Time warping with Hellinger elasticity* (`arXiv:2603.08807v1`), under standard Lean axioms,
using `BoundedFun01`, `RightInvariantDiffeoMetric`, and Mathlib's `C(unitInterval, X)`.
Main declarations: `contMapToBoundedFun01`, `compDiffeoC`, `ofContinuousOnC`, `supDist01`,
`supDist01_contMapToBoundedFun01`, `frechetDist`, `skorohodDistMax`, `skorohodDistAdd`,
`skorokhodJ1Dist_ofContinuous_le_skorokhodDistMax`, `hellingerAngleDiffeoMetric`,
`hellingerSinDiffeoMetric`, `hellingerDistDiffeoMetric`, `hellingerFunDist`,
`hellinger*FunDist`, `hellingerFunPseudoMetricSpace`,
`hellingerFunDist_eq_zero_iff_of_continuous`, and `hellinger*ContMetricSpace`.
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology intervalIntegral

variable {X : Type*} [MetricSpace X]

/-! ### Canonical `C(unitInterval, X)` bridge -/

/-- Canonical embedding of `C(unitInterval, X)` into `BoundedFun01 X`. -/
noncomputable def contMapToBoundedFun01 (f : C(unitInterval, X)) : BoundedFun01 X :=
  BoundedFun01.ofBoundedUnitInterval f (isCompact_range f.continuous).isBounded
/-- Unfolding lemma for `contMapToBoundedFun01`. -/
theorem contMapToBoundedFun01_def (f : C(unitInterval, X)) :
    contMapToBoundedFun01 f =
      BoundedFun01.ofBoundedUnitInterval f (isCompact_range f.continuous).isBounded := by rfl
/-- Evaluation of `contMapToBoundedFun01 f` at a point $t \in [0, 1]$. -/
@[simp] theorem contMapToBoundedFun01_apply_of_mem (f : C(unitInterval, X))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : contMapToBoundedFun01 f t = f ⟨t, ht⟩ :=
  BoundedFun01.ofBoundedUnitInterval_apply_of_mem f _ ht
/-- Evaluation of `contMapToBoundedFun01 f` at any $t \in \mathbb{R}$ clamps to `[0, 1]`. -/
theorem contMapToBoundedFun01_apply (f : C(unitInterval, X)) (t : ℝ) :
    contMapToBoundedFun01 f t = f (Set.projIcc (0 : ℝ) 1 zero_le_one t) := by
  by_cases ht0 : t < 0
  · rw [contMapToBoundedFun01_def, BoundedFun01.eq_zero_of_lt _ ht0,
      Set.projIcc_of_le_left zero_le_one ht0.le]; simp
  · by_cases ht1 : t ≤ 1
    · rw [contMapToBoundedFun01_apply_of_mem f ⟨not_lt.mp ht0, ht1⟩,
        Set.projIcc_of_mem zero_le_one ⟨not_lt.mp ht0, ht1⟩]
    · rw [contMapToBoundedFun01_def, BoundedFun01.eq_one_of_gt _ (not_le.mp ht1),
        Set.projIcc_of_right_le zero_le_one (not_le.mp ht1).le]; simp
/-- The embedding `contMapToBoundedFun01` is injective. -/
theorem contMapToBoundedFun01_injective :
    Function.Injective (contMapToBoundedFun01 : C(unitInterval, X) → BoundedFun01 X) := by
  intro f g h; ext t
  simpa [contMapToBoundedFun01_apply_of_mem _ t.2] using
    congrArg (fun u : BoundedFun01 X => u t.1) h

/-- Right-composition $f \circ \gamma$ of `f : C(unitInterval, X)` with
$\gamma \in \mathrm{Diff}([0, 1])$. -/
noncomputable def compDiffeoC (f : C(unitInterval, X)) (γ : Diff01) : C(unitInterval, X) :=
  ⟨fun t => f (γ.toHomeomorphI t), f.continuous.comp γ.toHomeomorphI.continuous⟩
/-- Evaluation of `compDiffeoC f γ` on `unitInterval`. -/
@[simp] theorem compDiffeoC_apply (f : C(unitInterval, X)) (γ : Diff01) (t : unitInterval) :
    compDiffeoC f γ t = f (γ.toHomeomorphI t) := by rfl
/-- Coercion of `γ.toHomeomorphI t` to $\mathbb{R}$ equals `γ t.1`. -/
theorem coe_toHomeomorphI (γ : Diff01) (t : unitInterval) :
    ((γ.toHomeomorphI t : unitInterval) : ℝ) = γ (t : ℝ) := by rfl
/-- Compatibility of `compDiffeoC` with `contMapToBoundedFun01`. -/
@[simp] theorem contMapToBoundedFun01_compDiffeoC (f : C(unitInterval, X)) (γ : Diff01) :
    contMapToBoundedFun01 (compDiffeoC f γ) = (contMapToBoundedFun01 f).compDiffeo γ := by
  ext t ht
  rw [contMapToBoundedFun01_apply_of_mem _ ht, compDiffeoC_apply,
    BoundedFun01.compDiffeo_apply, contMapToBoundedFun01_apply_of_mem _ (γ.mapsTo_Icc ht)]; rfl

/-- Construct `C(unitInterval, X)` from a function continuous on $[0, 1]$. -/
def ofContinuousOnC (f : ℝ → X) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : C(unitInterval, X) :=
  ⟨(Icc (0 : ℝ) 1).domRestrict f, hf.domRestrict⟩
/-- Evaluation of `ofContinuousOnC f hf` on `unitInterval`. -/
@[simp] theorem ofContinuousOnC_apply (f : ℝ → X) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (t : unitInterval) : ofContinuousOnC f hf t = f t.1 := by rfl

/-! ### Uniform, Fréchet, and Skorohod distances -/

/-- The uniform supremum distance $\sup_{\tau \in [0, 1]} \rho(f(\tau), g(\tau))$ over $[0, 1]$. -/
noncomputable def supDist01 (f g : ℝ → X) : ℝ :=
  sSup ((fun τ => dist (f τ) (g τ)) '' Icc (0 : ℝ) 1)
/-- Unfolding lemma for `supDist01`. -/
theorem supDist01_def (f g : ℝ → X) :
    supDist01 f g = sSup ((fun τ => dist (f τ) (g τ)) '' Icc (0 : ℝ) 1) := by rfl

private theorem nonempty_image_dist_Icc (f g : ℝ → X) :
    ((fun τ => dist (f τ) (g τ)) '' Icc (0 : ℝ) 1).Nonempty :=
  (nonempty_Icc.mpr zero_le_one).image _

/-- Boundedness of pointwise distances on $[0, 1]$ for functions bounded on $[0, 1]$. -/
theorem bddAbove_image_dist_Icc {f g : ℝ → X}
    (hf : Bornology.IsBounded (f '' Icc (0 : ℝ) 1))
    (hg : Bornology.IsBounded (g '' Icc (0 : ℝ) 1)) :
    BddAbove ((fun τ => dist (f τ) (g τ)) '' Icc (0 : ℝ) 1) := by
  obtain ⟨R, hR⟩ := (hf.union hg).subset_ball (f 0)
  refine ⟨R + R, ?_⟩; rintro _ ⟨τ, hτ, rfl⟩
  have hfτ := Metric.mem_ball.mp (hR (Or.inl (mem_image_of_mem f hτ)))
  have hgτ := Metric.mem_ball.mp (hR (Or.inr (mem_image_of_mem g hτ)))
  have htri := dist_triangle (f τ) (f 0) (g τ); rw [dist_comm (f 0) (g τ)] at htri; linarith

/-- The uniform supremum distance `supDist01 f g` is non-negative. -/
theorem supDist01_nonneg (f g : ℝ → X) : 0 ≤ supDist01 f g :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg)
/-- Pointwise bound $\rho(f(\tau), g(\tau)) \le \mathrm{supDist01}(f, g)$ for $\tau \in [0, 1]$. -/
theorem dist_le_supDist01 {f g : ℝ → X} (hf : Bornology.IsBounded (f '' Icc (0 : ℝ) 1))
    (hg : Bornology.IsBounded (g '' Icc (0 : ℝ) 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    dist (f τ) (g τ) ≤ supDist01 f g :=
  le_csSup (bddAbove_image_dist_Icc hf hg) (mem_image_of_mem _ hτ)
/-- Upper-bound characterization of `supDist01` on $[0, 1]$. -/
theorem supDist01_le_iff {f g : ℝ → X} (hf : Bornology.IsBounded (f '' Icc (0 : ℝ) 1))
    (hg : Bornology.IsBounded (g '' Icc (0 : ℝ) 1)) {c : ℝ} :
    supDist01 f g ≤ c ↔ ∀ τ ∈ Icc (0 : ℝ) 1, dist (f τ) (g τ) ≤ c := by
  rw [supDist01_def, csSup_le_iff (bddAbove_image_dist_Icc hf hg) (nonempty_image_dist_Icc f g),
    forall_mem_image]
/-- Symmetry of `supDist01`. -/
theorem supDist01_comm (f g : ℝ → X) : supDist01 f g = supDist01 g f := by
  simp only [supDist01_def, dist_comm]
/-- The uniform supremum distance of a function with itself is $0$. -/
@[simp] theorem supDist01_self (f : ℝ → X) : supDist01 f f = 0 := by
  rw [supDist01_def, show ((fun τ => dist (f τ) (f τ)) '' Icc (0 : ℝ) 1) = {0} from by
    ext x; simp only [mem_image, dist_self, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, ⟨le_refl 0, zero_le_one⟩, h.symm⟩⟩,
    csSup_singleton]
/-- Triangle inequality for `supDist01` on functions with bounded images on $[0, 1]$. -/
theorem supDist01_triangle {f g h : ℝ → X} (hf : Bornology.IsBounded (f '' Icc (0 : ℝ) 1))
    (hg : Bornology.IsBounded (g '' Icc (0 : ℝ) 1))
    (hh : Bornology.IsBounded (h '' Icc (0 : ℝ) 1)) :
    supDist01 f h ≤ supDist01 f g + supDist01 g h := by
  rw [supDist01_le_iff hf hh]; intro τ hτ
  exact le_trans (dist_triangle (f τ) (g τ) (h τ))
    (add_le_add (dist_le_supDist01 hf hg hτ) (dist_le_supDist01 hg hh hτ))
/-- Right-reparametrization invariance of `supDist01`. -/
theorem supDist01_comp_diffeo_right (f g : ℝ → X) (γ : Diff01) :
    supDist01 (f ∘ γ) (g ∘ γ) = supDist01 f g := by
  have hcomp : (fun τ => dist ((f ∘ γ) τ) ((g ∘ γ) τ)) = (fun s => dist (f s) (g s)) ∘ γ := rfl
  rw [supDist01_def, supDist01_def, hcomp, image_comp, γ.image_Icc]
/-- Right-reparametrization invariance of `supDist01` for a pair of diffeomorphisms. -/
theorem supDist01_comp_right (f g : ℝ → X) (α β γ : Diff01) :
    supDist01 (f ∘ ⇑(α * γ)) (g ∘ ⇑(β * γ)) = supDist01 (f ∘ α) (g ∘ β) :=
  supDist01_comp_diffeo_right (f ∘ α) (g ∘ β) γ

/-- On continuous maps `C(unitInterval, X)`, `supDist01` equals Mathlib's uniform `dist`. -/
theorem supDist01_contMapToBoundedFun01 (f g : C(unitInterval, X)) :
    supDist01 (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) = dist f g := by
  refine le_antisymm ?_ ?_
  · rw [supDist01_le_iff (contMapToBoundedFun01 f).isBounded_image_Icc
      (contMapToBoundedFun01 g).isBounded_image_Icc]
    intro τ hτ
    rw [contMapToBoundedFun01_apply_of_mem _ hτ, contMapToBoundedFun01_apply_of_mem _ hτ]
    exact ContinuousMap.dist_apply_le_dist (⟨τ, hτ⟩ : unitInterval)
  · refine (ContinuousMap.dist_le (supDist01_nonneg _ _)).mpr fun t => ?_
    simpa [contMapToBoundedFun01_apply_of_mem _ t.2] using
      dist_le_supDist01 (contMapToBoundedFun01 f).isBounded_image_Icc
        (contMapToBoundedFun01 g).isBounded_image_Icc t.2

/-- The Fréchet distance on $B([0, 1], X)$. -/
noncomputable def frechetDist (f g : BoundedFun01 X) : ℝ :=
  sInf (range (fun p : Diff01 × Diff01 => supDist01 (f ∘ p.1) (g ∘ p.2)))
/-- Unfolding lemma for `frechetDist`. -/
theorem frechetDist_def (f g : BoundedFun01 X) :
    frechetDist f g = sInf (range (fun p : Diff01 × Diff01 => supDist01 (f ∘ p.1) (g ∘ p.2))) :=
  by rfl
/-- One-sided infimum representation of the Fréchet distance. -/
theorem frechetDist_eq_inf_one (f g : BoundedFun01 X) :
    frechetDist f g = sInf (range (fun α : Diff01 => supDist01 (f ∘ α) g)) := by
  rw [frechetDist_def]; congr 1; ext x; simp only [mem_range, Prod.exists]
  refine ⟨?_, fun ⟨α, hα⟩ => ⟨α, 1, hα⟩⟩; rintro ⟨α, β, rfl⟩; refine ⟨α * β⁻¹, ?_⟩
  simpa using (supDist01_comp_right f g (α * β⁻¹) 1 β).symm
/-- Reparametrization invariance of the Fréchet distance. -/
theorem frechetDist_compDiffeo (f g : BoundedFun01 X) (γ : Diff01) :
    frechetDist (f.compDiffeo γ) (g.compDiffeo γ) = frechetDist f g := by
  rw [frechetDist_def, frechetDist_def]; congr 1; ext x
  simp only [mem_range, Prod.exists, BoundedFun01.coe_compDiffeo]
  exact ⟨fun ⟨α, β, h⟩ => ⟨γ * α, γ * β, h⟩,
    fun ⟨α, β, h⟩ => ⟨γ⁻¹ * α, γ⁻¹ * β, by simpa [Function.comp_def] using h⟩⟩

/-- The first Skorohod distance on $B([0, 1], X)$. -/
noncomputable def skorohodDistMax (f g : BoundedFun01 X) : ℝ :=
  sInf (range (fun α : Diff01 => max (supDist01 α id) (supDist01 (f ∘ α) g)))
/-- Unfolding lemma for `skorohodDistMax`. -/
theorem skorohodDistMax_def (f g : BoundedFun01 X) :
    skorohodDistMax f g =
      sInf (range (fun α : Diff01 => max (supDist01 α id) (supDist01 (f ∘ α) g))) := by rfl
/-- The additive variant of the Skorohod distance on $B([0, 1], X)$. -/
noncomputable def skorohodDistAdd (f g : BoundedFun01 X) : ℝ :=
  sInf (range (fun α : Diff01 => supDist01 α id + supDist01 (f ∘ α) g))
/-- Unfolding lemma for `skorohodDistAdd`. -/
theorem skorohodDistAdd_def (f g : BoundedFun01 X) :
    skorohodDistAdd f g =
      sInf (range (fun α : Diff01 => supDist01 α id + supDist01 (f ∘ α) g)) := by rfl

/-- `supDist01 α id` coincides with `ProbabilityTheory.timeChangeDist α.toTimeChange01`. -/
theorem supDist01_diffeo_id_eq_timeChangeDist (α : Diff01) :
    supDist01 α id = ProbabilityTheory.timeChangeDist α.toTimeChange01 := by
  rw [supDist01_def, ProbabilityTheory.timeChangeDist_def]
  change sSup _ = sSup (Set.range fun t : unitInterval => |(α.toTimeChange01 t : ℝ) - (t : ℝ)|)
  congr 1; ext x; simp only [mem_image, mem_range, Real.dist_eq, Diff01.coe_toTimeChange01_apply]
  exact ⟨fun ⟨τ, hτ, h⟩ => ⟨⟨τ, hτ⟩, h⟩, fun ⟨t, h⟩ => ⟨t.1, t.2, h⟩⟩

/-- On continuous paths, `ProbabilityTheory.skorokhodJ1Cost` at `α.toTimeChange01` matches the
objective inside `skorohodDistMax`. -/
theorem skorokhodJ1Cost_ofContinuous_toTimeChange01 (f g : C(unitInterval, ℝ)) (α : Diff01) :
    ProbabilityTheory.skorokhodJ1Cost (ProbabilityTheory.SkorokhodD01.ofContinuous f)
        (ProbabilityTheory.SkorokhodD01.ofContinuous g) α.toTimeChange01 =
      max (supDist01 α id)
        (supDist01 (contMapToBoundedFun01 f ∘ α) (contMapToBoundedFun01 g)) := by
  rw [ProbabilityTheory.skorokhodJ1Cost_def, supDist01_diffeo_id_eq_timeChangeDist, supDist01_def]
  congr 1; change sSup (Set.range fun t : unitInterval =>
    |ProbabilityTheory.SkorokhodD01.ofContinuous f (α.toTimeChange01 t) -
      ProbabilityTheory.SkorokhodD01.ofContinuous g t|) = sSup _
  congr 1; ext x
  simp only [mem_range, mem_image, ProbabilityTheory.SkorokhodD01.ofContinuous_apply, Real.dist_eq,
    Function.comp_apply]
  refine ⟨fun ⟨t, h⟩ => ⟨t.1, t.2, ?_⟩, fun ⟨τ, hτ, h⟩ => ⟨⟨τ, hτ⟩, ?_⟩⟩
  · rw [contMapToBoundedFun01_apply_of_mem _ (α.mapsTo_Icc t.2),
      contMapToBoundedFun01_apply_of_mem _ t.2]; exact h
  · rw [contMapToBoundedFun01_apply_of_mem _ (α.mapsTo_Icc hτ),
      contMapToBoundedFun01_apply_of_mem _ hτ] at h; exact h

/-- Billingsley's `skorokhodJ1Dist` on continuous paths is bounded by `skorohodDistMax`. -/
theorem skorokhodJ1Dist_ofContinuous_le_skorokhodDistMax (f g : C(unitInterval, ℝ)) :
    ProbabilityTheory.skorokhodJ1Dist (ProbabilityTheory.SkorokhodD01.ofContinuous f)
        (ProbabilityTheory.SkorokhodD01.ofContinuous g) ≤
      skorohodDistMax (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by
  rw [skorohodDistMax_def]; apply le_csInf (range_nonempty _); rintro _ ⟨α, rfl⟩; dsimp
  rw [← skorokhodJ1Cost_ofContinuous_toTimeChange01 f g α]
  exact ProbabilityTheory.skorokhodJ1Dist_le_cost _ _ α.toTimeChange01

/-! ### Hellinger diffeomorphism metrics and Hellinger-penalized distance -/

/-- The first Hellinger distance $\theta(\alpha, \beta)$ as a `RightInvariantDiffeoMetric`. -/
noncomputable def hellingerAngleDiffeoMetric : RightInvariantDiffeoMetric :=
  ⟨hellingerAngle, hellingerAngle_nonneg, hellingerAngle_self,
    fun α β => (hellingerAngle_eq_zero_iff α β).mp,
    hellingerAngle_comm, hellingerAngle_triangle, hellingerAngle_comp_right⟩
/-- Evaluation of `hellingerAngleDiffeoMetric`. -/
@[simp] theorem hellingerAngleDiffeoMetric_apply (α β : Diff01) :
    hellingerAngleDiffeoMetric α β = hellingerAngle α β := by rfl
/-- The second Hellinger distance $S(\alpha, \beta)$ as a `RightInvariantDiffeoMetric`. -/
noncomputable def hellingerSinDiffeoMetric : RightInvariantDiffeoMetric :=
  ⟨hellingerSin, hellingerSin_nonneg, hellingerSin_self,
    fun α β => (hellingerSin_eq_zero_iff α β).mp,
    hellingerSin_comm, hellingerSin_triangle, hellingerSin_comp_right⟩
/-- Evaluation of `hellingerSinDiffeoMetric`. -/
@[simp] theorem hellingerSinDiffeoMetric_apply (α β : Diff01) :
    hellingerSinDiffeoMetric α β = hellingerSin α β := by rfl
/-- The third Hellinger distance $H(\alpha, \beta)$ as a `RightInvariantDiffeoMetric`. -/
noncomputable def hellingerDistDiffeoMetric : RightInvariantDiffeoMetric :=
  ⟨hellingerDist, hellingerDist_nonneg, hellingerDist_self,
    fun α β => (hellingerDist_eq_zero_iff α β).mp,
    hellingerDist_comm, hellingerDist_triangle, hellingerDist_comp_right⟩
/-- Evaluation of `hellingerDistDiffeoMetric`. -/
@[simp] theorem hellingerDistDiffeoMetric_apply (α β : Diff01) :
    hellingerDistDiffeoMetric α β = hellingerDist α β := by rfl

/-- Pointwise dominance $H(\alpha, \beta) \le S(\alpha, \beta)$. -/
theorem hellingerDist_le_hellingerSin (α β : Diff01) : hellingerDist α β ≤ hellingerSin α β := by
  rw [hellingerDist_def, hellingerSin_def]
  exact Real.sqrt_le_sqrt (by nlinarith [hellingerSim_nonneg α β, hellingerSim_le_one α β])
private theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases le_or_gt 1 x with h1 | h1
  · exact (Real.sin_le_one x).trans h1
  · have hbd := le_of_abs_le (Real.sin_bound (by rw [abs_of_nonneg hx]; exact h1.le))
    rw [abs_of_nonneg hx, sub_le_iff_le_add'] at hbd
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hrem : x ^ 5 / 100 ≤ x ^ 3 / 6 := by nlinarith [pow_nonneg hx 3]
    linarith
/-- Pointwise dominance $S(\alpha, \beta) \le \theta(\alpha, \beta)$. -/
theorem hellingerSin_le_hellingerAngle (α β : Diff01) :
    hellingerSin α β ≤ hellingerAngle α β := by
  rw [hellingerSin_eq_sin_hellingerAngle]; exact sin_le_self_of_nonneg (hellingerAngle_nonneg α β)
/-- Pointwise dominance $H(\alpha, \beta) \le \theta(\alpha, \beta)$. -/
theorem hellingerDist_le_hellingerAngle (α β : Diff01) :
    hellingerDist α β ≤ hellingerAngle α β :=
  le_trans (hellingerDist_le_hellingerSin α β) (hellingerSin_le_hellingerAngle α β)

/-- Time-warping objective $D(\alpha, \beta) + \sup_{\tau \in [0, 1]} \rho(f(\alpha(\tau)),
g(\beta(\tau)))$. -/
noncomputable def hellingerFunObjective (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X)
    (α β : Diff01) : ℝ := D α β + supDist01 (f ∘ α) (g ∘ β)
/-- Unfolding lemma for `hellingerFunObjective`. -/
theorem hellingerFunObjective_def (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X)
    (α β : Diff01) : hellingerFunObjective D f g α β = D α β + supDist01 (f ∘ α) (g ∘ β) := by
  rfl
/-- The Hellinger-penalized distance $d_D(f, g)$ on $B([0, 1], X)$. -/
noncomputable def hellingerFunDist (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X) : ℝ :=
  sInf (range (fun p : Diff01 × Diff01 => hellingerFunObjective D f g p.1 p.2))
/-- Unfolding lemma for `hellingerFunDist`. -/
theorem hellingerFunDist_def (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X) :
    hellingerFunDist D f g =
      sInf (range (fun p : Diff01 × Diff01 => hellingerFunObjective D f g p.1 p.2)) := by rfl
/-- The Hellinger-penalized distance on $B([0, 1], X)$ with penalty $D = \theta$. -/
noncomputable def hellingerAngleFunDist (f g : BoundedFun01 X) : ℝ :=
  hellingerFunDist hellingerAngleDiffeoMetric f g
/-- Unfolding lemma for `hellingerAngleFunDist`. -/
theorem hellingerAngleFunDist_def (f g : BoundedFun01 X) :
    hellingerAngleFunDist f g = hellingerFunDist hellingerAngleDiffeoMetric f g := by rfl
/-- The Hellinger-penalized distance on $B([0, 1], X)$ with penalty $D = S$. -/
noncomputable def hellingerSinFunDist (f g : BoundedFun01 X) : ℝ :=
  hellingerFunDist hellingerSinDiffeoMetric f g
/-- Unfolding lemma for `hellingerSinFunDist`. -/
theorem hellingerSinFunDist_def (f g : BoundedFun01 X) :
    hellingerSinFunDist f g = hellingerFunDist hellingerSinDiffeoMetric f g := by rfl
/-- The Hellinger-penalized distance on $B([0, 1], X)$ with penalty $D = H$. -/
noncomputable def hellingerDistFunDist (f g : BoundedFun01 X) : ℝ :=
  hellingerFunDist hellingerDistDiffeoMetric f g
/-- Unfolding lemma for `hellingerDistFunDist`. -/
theorem hellingerDistFunDist_def (f g : BoundedFun01 X) :
    hellingerDistFunDist f g = hellingerFunDist hellingerDistDiffeoMetric f g := by rfl

/-- Simultaneous right-reparametrization invariance of `hellingerFunObjective`. -/
theorem hellingerFunObjective_comp_right (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X)
    (α β γ : Diff01) :
    hellingerFunObjective D f g (α * γ) (β * γ) = hellingerFunObjective D f g α β := by
  rw [hellingerFunObjective_def, hellingerFunObjective_def, D.comp_right, supDist01_comp_right]

/-- One-sided infimum formula for $d_D(f, g)$. -/
theorem hellingerFunDist_eq_inf_one (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X) :
    hellingerFunDist D f g = sInf (range (fun α : Diff01 => D α 1 + supDist01 (f ∘ α) g)) := by
  rw [hellingerFunDist_def]; congr 1; ext x; simp only [mem_range, Prod.exists]
  refine ⟨?_, fun ⟨α, hα⟩ => ⟨α, 1, hα⟩⟩; rintro ⟨α, β, rfl⟩; refine ⟨α * β⁻¹, ?_⟩
  have h := hellingerFunObjective_comp_right D f g (α * β⁻¹) 1 β
  rw [inv_mul_cancel_right, one_mul] at h; simpa [hellingerFunObjective_def] using h.symm

/-- Lower boundedness of the range of `hellingerFunObjective D f g`. -/
theorem bddBelow_range_hellingerFunObjective (D : RightInvariantDiffeoMetric)
    (f g : BoundedFun01 X) :
    BddBelow (range (fun p : Diff01 × Diff01 => hellingerFunObjective D f g p.1 p.2)) :=
  ⟨0, by rintro _ ⟨⟨α, β⟩, rfl⟩; exact add_nonneg (D.nonneg α β) (supDist01_nonneg _ _)⟩
/-- Lower boundedness of the range in the one-sided infimum formula for `hellingerFunDist`. -/
theorem bddBelow_range_hellingerFunOne (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X) :
    BddBelow (range (fun α : Diff01 => D α 1 + supDist01 (f ∘ α) g)) :=
  ⟨0, by rintro _ ⟨α, rfl⟩; exact add_nonneg (D.nonneg α 1) (supDist01_nonneg _ _)⟩
/-- Upper bound on $d_D(f, g)$ from any pair $(\alpha, \beta)$. -/
theorem hellingerFunDist_le_objective (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X)
    (α β : Diff01) : hellingerFunDist D f g ≤ D α β + supDist01 (f ∘ α) (g ∘ β) :=
  csInf_le (bddBelow_range_hellingerFunObjective D f g) ⟨(α, β), rfl⟩
/-- Upper bound on $d_D(f, g)$ from a single diffeomorphism $\alpha$. -/
theorem hellingerFunDist_le_add_supDist01 (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X)
    (α : Diff01) : hellingerFunDist D f g ≤ D α 1 + supDist01 (f ∘ α) g := by
  simpa using hellingerFunDist_le_objective D f g α 1

/-- Monotonicity of `hellingerFunDist` in the diffeomorphism penalty $D$. -/
theorem hellingerFunDist_mono {D₁ D₂ : RightInvariantDiffeoMetric} (hD : ∀ α β, D₁ α β ≤ D₂ α β)
    (f g : BoundedFun01 X) : hellingerFunDist D₁ f g ≤ hellingerFunDist D₂ f g := by
  rw [hellingerFunDist_eq_inf_one D₂ f g]; apply le_csInf (range_nonempty _)
  rintro _ ⟨α, rfl⟩
  exact le_trans (hellingerFunDist_le_add_supDist01 D₁ f g α) (add_le_add (hD α 1) (le_refl _))

/-- Left-invariance of $D$ under $\gamma$ yields
$d_D(f \circ \gamma, g \circ \gamma) = d_D(f, g)$. -/
theorem hellingerFunDist_compDiffeo_of_comp_left (D : RightInvariantDiffeoMetric)
    (f g : BoundedFun01 X) (γ : Diff01) (hleft : ∀ α β, D (γ * α) (γ * β) = D α β) :
    hellingerFunDist D (f.compDiffeo γ) (g.compDiffeo γ) = hellingerFunDist D f g := by
  rw [hellingerFunDist_def, hellingerFunDist_def]; congr 1; ext x
  simp only [mem_range, Prod.exists]; constructor
  · rintro ⟨α, β, rfl⟩; refine ⟨γ * α, γ * β, ?_⟩
    simp only [hellingerFunObjective_def, BoundedFun01.coe_compDiffeo, hleft]; rfl
  · rintro ⟨α, β, rfl⟩; refine ⟨γ⁻¹ * α, γ⁻¹ * β, ?_⟩
    have hD : D (γ⁻¹ * α) (γ⁻¹ * β) = D α β := by
      rw [← hleft (γ⁻¹ * α) (γ⁻¹ * β), mul_inv_cancel_left, mul_inv_cancel_left]
    simp only [hellingerFunObjective_def, BoundedFun01.coe_compDiffeo, hD]
    have hα : (⇑f ∘ ⇑γ) ∘ ⇑(γ⁻¹ * α) = ⇑f ∘ ⇑α := by ext t; simp
    have hβ : (⇑g ∘ ⇑γ) ∘ ⇑(γ⁻¹ * β) = ⇑g ∘ ⇑β := by ext t; simp
    rw [hα, hβ]

private theorem integral_sqrt_deriv01_le (α : Diff01) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, Real.sqrt (α.deriv01 t) ≤ Real.sqrt ((v - u) * (α v - α u)) := by
  rcases eq_or_lt_of_le huv with rfl | huv_lt; · simp
  have hvu_pos : 0 < v - u := sub_pos.mpr huv_lt
  have hα_pos : 0 < α v - α u := sub_pos.mpr (α.strictMono huv_lt)
  set a := Real.sqrt (v - u); set b := Real.sqrt (α v - α u); set c := b / a
  have ha_pos := Real.sqrt_pos.mpr hvu_pos
  have hc_pos := div_pos (Real.sqrt_pos.mpr hα_pos) ha_pos
  have hsub : uIcc u v ⊆ Icc (0 : ℝ) 1 :=
    uIcc_of_le huv ▸ fun t ht => ⟨le_trans hu ht.1, le_trans ht.2 hv⟩
  have hint_α : IntervalIntegrable α.deriv01 MeasureTheory.volume u v :=
    (α.continuousOn_deriv01.mono hsub).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ => c) MeasureTheory.volume u v := intervalIntegrable_const
  have hmono := integral_mono_on huv
    ((Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01).mono hsub).intervalIntegrable
    ((hint_c.add (hint_α.div_const c)).div_const 2) fun t ht => by
      have hsq := sq_nonneg (Real.sqrt (α.deriv01 t) - c)
      rw [sub_sq, Real.sq_sqrt (α.deriv01_nonneg ⟨le_trans hu ht.1, le_trans ht.2 hv⟩)] at hsq
      dsimp only [Function.comp_apply]
      rw [le_div_iff₀ zero_lt_two, ← mul_le_mul_iff_right₀ hc_pos, mul_add, ← sq,
        mul_div_cancel₀ _ hc_pos.ne']
      linarith
  have hint_α_val : (∫ t in u..v, α.deriv01 t) = α v - α u := by
    have h0u : IntervalIntegrable α.deriv01 MeasureTheory.volume 0 u :=
      (α.continuousOn_deriv01.mono
        (uIcc_of_le hu ▸ Icc_subset_Icc_right (le_trans huv hv))).intervalIntegrable
    linarith [integral_add_adjacent_intervals h0u hint_α,
      integral_deriv01_eq_apply α ⟨hu, le_trans huv hv⟩,
      integral_deriv01_eq_apply α ⟨le_trans hu huv, hv⟩]
  dsimp only [Function.comp_apply] at hmono
  rw [integral_div, integral_add hint_c (hint_α.div_const c),
    integral_const, smul_eq_mul, integral_div, hint_α_val] at hmono
  refine hmono.trans_eq ?_; rw [Real.sqrt_mul hvu_pos.le]
  change ((v - u) * (b / a) + (α v - α u) / (b / a)) / 2 = a * b
  rw [← Real.sq_sqrt hvu_pos.le, ← Real.sq_sqrt hα_pos.le]
  change (a ^ 2 * (b / a) + b ^ 2 / (b / a)) / 2 = a * b
  have ha0 := ha_pos.ne'; field_simp; ring

/-- Cauchy–Schwarz upper bound on $C(\alpha, \mathrm{id})$ split at $\tau \in [0, 1]$. -/
theorem hellingerSim_one_le_sqrt_add_sqrt (α : Diff01) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    hellingerSim α 1 ≤ Real.sqrt (τ * α τ) + Real.sqrt ((1 - τ) * (1 - α τ)) := by
  have h1 : EqOn (fun t => Real.sqrt (α.deriv01 t) * Real.sqrt ((1 : Diff01).deriv01 t))
      (fun t => Real.sqrt (α.deriv01 t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; intro t ht; dsimp
    rw [Diff01.deriv01_one ht, Real.sqrt_one, mul_one]
  have hcont := Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01
  have hint1 : IntervalIntegrable (fun t => Real.sqrt (α.deriv01 t)) MeasureTheory.volume 0 τ :=
    (hcont.mono (uIcc_of_le hτ.1 ▸ Icc_subset_Icc_right hτ.2)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => Real.sqrt (α.deriv01 t)) MeasureTheory.volume τ 1 :=
    (hcont.mono (uIcc_of_le hτ.2 ▸ Icc_subset_Icc_left hτ.1)).intervalIntegrable
  rw [hellingerSim_def, integral_congr h1, ← integral_add_adjacent_intervals hint1 hint2]
  have hcs1 := integral_sqrt_deriv01_le α (le_refl 0) hτ.1 hτ.2
  have hcs2 := integral_sqrt_deriv01_le α hτ.1 hτ.2 (le_refl 1)
  rw [sub_zero, α.map_zero, sub_zero] at hcs1; rw [α.map_one] at hcs2; linarith

/-! ### Metric properties of $d_D(f, g)$ -/

/-- The Hellinger-penalized distance $d_D(f, g)$ is non-negative. -/
theorem hellingerFunDist_nonneg (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X) :
    0 ≤ hellingerFunDist D f g := by
  rw [hellingerFunDist_def]; apply Real.sInf_nonneg
  rintro _ ⟨⟨α, β⟩, rfl⟩; exact add_nonneg (D.nonneg α β) (supDist01_nonneg _ _)
/-- For any $f \in B([0, 1], X)$, $d_D(f, f) = 0$. -/
@[simp] theorem hellingerFunDist_self (D : RightInvariantDiffeoMetric) (f : BoundedFun01 X) :
    hellingerFunDist D f f = 0 :=
  le_antisymm (by simpa using hellingerFunDist_le_add_supDist01 D f f 1)
    (hellingerFunDist_nonneg D f f)
/-- Symmetry of $d_D(f, g)$. -/
theorem hellingerFunDist_comm (D : RightInvariantDiffeoMetric) (f g : BoundedFun01 X) :
    hellingerFunDist D f g = hellingerFunDist D g f := by
  rw [hellingerFunDist_def, hellingerFunDist_def]; congr 1; ext x
  simp only [mem_range, Prod.exists, hellingerFunObjective_def]
  exact ⟨fun ⟨α, β, h⟩ => ⟨β, α, by rw [D.comm, supDist01_comm]; exact h⟩,
    fun ⟨α, β, h⟩ => ⟨β, α, by rw [D.comm, supDist01_comm]; exact h⟩⟩
/-- Triangle inequality for $d_D$ on $B([0, 1], X)$. -/
theorem hellingerFunDist_triangle (D : RightInvariantDiffeoMetric) (f g h : BoundedFun01 X) :
    hellingerFunDist D f h ≤ hellingerFunDist D f g + hellingerFunDist D g h := by
  have hpoint : ∀ α₀ β₀ : Diff01,
      hellingerFunDist D f h ≤
        (D α₀ 1 + supDist01 (f ∘ α₀) g) + (D β₀ 1 + supDist01 (h ∘ β₀) g) := fun α₀ β₀ => by
    have hsup := supDist01_triangle (f.isBounded_image_comp_diffeo α₀)
      g.isBounded_image_Icc (h.isBounded_image_comp_diffeo β₀)
    rw [supDist01_comm g (h ∘ β₀)] at hsup
    linarith [hellingerFunDist_le_objective D f h α₀ β₀,
      D.comm β₀ 1 ▸ D.triangle α₀ 1 β₀]
  have h1 : ∀ β₀ : Diff01,
      hellingerFunDist D f h - (D β₀ 1 + supDist01 (h ∘ β₀) g) ≤ hellingerFunDist D f g :=
    fun β₀ => hellingerFunDist_eq_inf_one D f g ▸
      le_csInf (range_nonempty _) (by rintro _ ⟨α₀, rfl⟩; linarith [hpoint α₀ β₀])
  have h2 : hellingerFunDist D f h - hellingerFunDist D f g ≤ hellingerFunDist D h g :=
    hellingerFunDist_eq_inf_one D h g ▸
      le_csInf (range_nonempty _) (by rintro _ ⟨β₀, rfl⟩; linarith [h1 β₀])
  rw [hellingerFunDist_comm D g h]; linarith

/-- The pseudometric space structure on $B([0, 1], X)$ induced by $d_D$. -/
@[instance_reducible]
noncomputable def hellingerFunPseudoMetricSpace (D : RightInvariantDiffeoMetric) :
    PseudoMetricSpace (BoundedFun01 X) where
  dist := hellingerFunDist D; dist_self := hellingerFunDist_self D
  dist_comm := hellingerFunDist_comm D; dist_triangle := hellingerFunDist_triangle D
  edist f g := ENNReal.ofReal (hellingerFunDist D f g); edist_dist _ _ := rfl
/-- The distance induced by `hellingerFunPseudoMetricSpace D` is `hellingerFunDist D`. -/
theorem hellingerFunPseudoMetricSpace_dist (D : RightInvariantDiffeoMetric)
    (f g : BoundedFun01 X) :
    @dist (BoundedFun01 X) (hellingerFunPseudoMetricSpace D).toDist f g =
      hellingerFunDist D f g := by rfl

private theorem sq_sub_le_four_mul_sq_sqrt_sub {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (v - u) ^ 2 ≤ 4 * (Real.sqrt u - Real.sqrt v) ^ 2 := by
  have hsum : Real.sqrt u + Real.sqrt v ≤ 2 := by
    linarith [Real.sqrt_le_one.mpr hu.2, Real.sqrt_le_one.mpr hv.2]
  have h4 : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ 4 := by
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  have hdiff : v - u = -(Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
    linear_combination Real.sq_sqrt hu.1 - Real.sq_sqrt hv.1
  rw [hdiff, mul_pow, neg_sq]; nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v)]

/-- Uniform displacement bound $|\alpha(\tau) - \tau| \le 2 H(\alpha, \mathrm{id})$ on $[0, 1]$. -/
theorem abs_apply_sub_le_two_mul_hellingerDist (α : Diff01) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    |α τ - τ| ≤ 2 * hellingerDist α 1 := by
  set x := τ; set y := α τ; have hy := α.mapsTo_Icc hτ
  have hcs := hellingerSim_one_le_sqrt_add_sqrt α hτ
  have hid : (Real.sqrt x - Real.sqrt y) ^ 2 + (Real.sqrt (1 - x) - Real.sqrt (1 - y)) ^ 2 =
      2 * (1 - (Real.sqrt (x * y) + Real.sqrt ((1 - x) * (1 - y)))) := by
    rw [Real.sqrt_mul hτ.1, Real.sqrt_mul (sub_nonneg.mpr hτ.2)]
    linarith [Real.sq_sqrt hτ.1, Real.sq_sqrt hy.1,
      Real.sq_sqrt (sub_nonneg.mpr hτ.2), Real.sq_sqrt (sub_nonneg.mpr hy.2)]
  have hsq1 := sq_sub_le_four_mul_sq_sqrt_sub hτ hy
  have hsq2 := sq_sub_le_four_mul_sq_sqrt_sub (u := 1 - x) (v := 1 - y)
    ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1]⟩ ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
  have hsq : (y - x) ^ 2 ≤ (2 * hellingerDist α 1) ^ 2 := by
    rw [hellingerDist_def, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hellingerSim_le_one α 1))]
    linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg zero_le_two (hellingerDist_nonneg α 1))]
  exact Real.sqrt_le_sqrt hsq

/-- Point separation for $d_D$ on `C(unitInterval, X)` whenever $D$ dominates $H$. -/
theorem hellingerFunDist_eq_zero_iff_of_continuous (D : RightInvariantDiffeoMetric)
    (hH : ∀ α β, hellingerDist α β ≤ D α β) (f g : C(unitInterval, X)) :
    hellingerFunDist D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) = 0 ↔ f = g := by
  refine ⟨fun h0 => ?_, fun h => h ▸ hellingerFunDist_self D (contMapToBoundedFun01 f)⟩
  ext t; apply dist_eq_zero.mp; apply le_antisymm _ dist_nonneg
  by_contra! hpos; set ε := dist (f t) (g t)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := t)) (ε / 2) (half_pos hpos)
  rw [hellingerFunDist_eq_inf_one] at h0
  have hlt : sInf (range (fun α : Diff01 =>
      D α 1 + supDist01 (contMapToBoundedFun01 f ∘ α) (contMapToBoundedFun01 g))) <
        min (ε / 2) (δ / 2) := h0 ▸ lt_min (half_pos hpos) (half_pos hδ_pos)
  rw [csInf_lt_iff (bddBelow_range_hellingerFunOne D _ _) (range_nonempty _)] at hlt
  obtain ⟨_, ⟨α, rfl⟩, hα⟩ := hlt
  have hD_lt : D α 1 < δ / 2 := lt_of_le_of_lt (le_add_of_nonneg_right (supDist01_nonneg _ _))
    (hα.trans_le (min_le_right _ _))
  have hsup_lt : supDist01 (contMapToBoundedFun01 f ∘ α) (contMapToBoundedFun01 g) < ε / 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (D.nonneg α 1)) (hα.trans_le (min_le_left _ _))
  set s : unitInterval := ⟨α t.1, α.mapsTo_Icc t.2⟩
  have hf_close : dist (f s) (f t) < ε / 2 := hδ (by
    change dist (α t.1) t.1 < δ; rw [Real.dist_eq]
    linarith [abs_apply_sub_le_two_mul_hellingerDist α t.2, hH α 1])
  have hfg_close : dist (f s) (g t) < ε / 2 := by
    have hle := dist_le_supDist01 ((contMapToBoundedFun01 f).isBounded_image_comp_diffeo α)
      (contMapToBoundedFun01 g).isBounded_image_Icc t.2
    rw [Function.comp_apply, contMapToBoundedFun01_apply_of_mem _ (α.mapsTo_Icc t.2),
      contMapToBoundedFun01_apply_of_mem _ t.2] at hle
    exact hle.trans_lt hsup_lt
  have htri := dist_triangle (f t) (f s) (g t); rw [dist_comm (f t) (f s)] at htri; linarith

/-- Metric space structure on `C(unitInterval, X)` induced by $d_D$ when $D$ dominates $H$. -/
@[instance_reducible]
noncomputable def hellingerContMetricSpace (D : RightInvariantDiffeoMetric)
    (hH : ∀ α β, hellingerDist α β ≤ D α β) : MetricSpace C(unitInterval, X) where
  dist f g := hellingerFunDist D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g)
  dist_self f := hellingerFunDist_self D (contMapToBoundedFun01 f)
  dist_comm f g := hellingerFunDist_comm D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g)
  dist_triangle f g h := hellingerFunDist_triangle D
    (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) (contMapToBoundedFun01 h)
  edist f g := ENNReal.ofReal
    (hellingerFunDist D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g))
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := (hellingerFunDist_eq_zero_iff_of_continuous D hH _ _).mp
/-- Distance formula for `hellingerContMetricSpace`. -/
theorem hellingerContMetricSpace_dist (D : RightInvariantDiffeoMetric)
    (hH : ∀ α β, hellingerDist α β ≤ D α β) (f g : C(unitInterval, X)) :
    @dist C(unitInterval, X) (hellingerContMetricSpace D hH).toDist f g =
      hellingerFunDist D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by rfl
/-- Metric space structure on `C(unitInterval, X)` induced by $d_\theta$. -/
@[instance_reducible]
noncomputable def hellingerAngleContMetricSpace : MetricSpace C(unitInterval, X) :=
  hellingerContMetricSpace hellingerAngleDiffeoMetric hellingerDist_le_hellingerAngle
/-- Distance formula for `hellingerAngleContMetricSpace`. -/
theorem hellingerAngleContMetricSpace_dist (f g : C(unitInterval, X)) :
    @dist C(unitInterval, X) hellingerAngleContMetricSpace.toDist f g =
      hellingerAngleFunDist (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by rfl
/-- Metric space structure on `C(unitInterval, X)` induced by $d_S$. -/
@[instance_reducible]
noncomputable def hellingerSinContMetricSpace : MetricSpace C(unitInterval, X) :=
  hellingerContMetricSpace hellingerSinDiffeoMetric hellingerDist_le_hellingerSin
/-- Distance formula for `hellingerSinContMetricSpace`. -/
theorem hellingerSinContMetricSpace_dist (f g : C(unitInterval, X)) :
    @dist C(unitInterval, X) hellingerSinContMetricSpace.toDist f g =
      hellingerSinFunDist (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by rfl
/-- Metric space structure on `C(unitInterval, X)` induced by $d_H$. -/
@[instance_reducible]
noncomputable def hellingerDistContMetricSpace : MetricSpace C(unitInterval, X) :=
  hellingerContMetricSpace hellingerDistDiffeoMetric (fun _ _ => le_refl _)
/-- Distance formula for `hellingerDistContMetricSpace`. -/
theorem hellingerDistContMetricSpace_dist (f g : C(unitInterval, X)) :
    @dist C(unitInterval, X) hellingerDistContMetricSpace.toDist f g =
      hellingerDistFunDist (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by rfl

/-- Direct expression for `hellingerFunDist` on `C(unitInterval, X)` in terms of `compDiffeoC`
and the uniform metric on `C(unitInterval, X)`. -/
theorem hellingerFunDist_contMap (D : RightInvariantDiffeoMetric) (f g : C(unitInterval, X)) :
    hellingerFunDist D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) =
      sInf (range (fun p : Diff01 × Diff01 =>
        D p.1 p.2 + dist (compDiffeoC f p.1) (compDiffeoC g p.2))) := by
  rw [hellingerFunDist_def]; congr 1; ext x; simp only [mem_range, Prod.exists]
  refine ⟨fun ⟨α, β, h⟩ => ⟨α, β, ?_⟩, fun ⟨α, β, h⟩ => ⟨α, β, ?_⟩⟩
  · simpa only [hellingerFunObjective_def, ← BoundedFun01.coe_compDiffeo,
      ← contMapToBoundedFun01_compDiffeoC, supDist01_contMapToBoundedFun01] using h
  · simpa only [hellingerFunObjective_def, ← BoundedFun01.coe_compDiffeo,
      ← contMapToBoundedFun01_compDiffeoC, supDist01_contMapToBoundedFun01] using h

end Papers.arxiv_2603_08807
