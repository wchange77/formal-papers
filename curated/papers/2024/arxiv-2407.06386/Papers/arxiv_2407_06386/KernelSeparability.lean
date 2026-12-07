module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.SignalKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2407_06386.SignalKernelPDE
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Separable Kernels and Mixed-Partial Product Calculus

This module formalizes the separable-kernel simplification from Section 3 (`main.tex:318-323`) and
the mixed-partial product rules (`\eqref{5.16}` and `\eqref{5.15}`) from Section 6
(`main.tex:538-547`) of `arXiv:2407.06386`:

1. **Separable kernels (`section SeparableKernel`)**: `iteratedKernel_mul_sep` factoring
   `J_n F((s, a); (t, x))` into 1D iterated integrals when `F(t, x) = f(t) g(x)`.
2. **Mixed-partial product rule (`section MixedPartial`)**: `hasDerivAt_deriv_mul`,
   `mixedPartial_mul` (`\eqref{5.16}`), `mixedPartial_mul_on_open`,
   `hasDerivWithinAt_derivWithin_mul_Ici`, and the squared-solution identity
   `hasDerivAt_deriv_riemannKernel_sq` / `deriv_deriv_riemannKernel_sq` (`\eqref{5.15}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2407_06386

/-! ### 1. Separable kernels (`main.tex:318-323`) -/

section SeparableKernel

private def rect (ζ z : ℝ≥0 × ℝ≥0) : Set (ℝ × ℝ) :=
  Icc (ζ.1 : ℝ) (z.1 : ℝ) ×ˢ Icc (ζ.2 : ℝ) (z.2 : ℝ)

private def toNN (p : ℝ × ℝ) : ℝ≥0 × ℝ≥0 :=
  (p.1.toNNReal, p.2.toNNReal)

private lemma toNN_mem_Icc {ζ z : ℝ≥0 × ℝ≥0} {p : ℝ × ℝ} (hp : p ∈ rect ζ z) :
    ζ ≤ toNN p ∧ toNN p ≤ z := by
  rcases hp with ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [toNN] using Real.toNNReal_mono hp1l
  · simpa [toNN] using Real.toNNReal_mono hp2l
  · simpa [toNN] using Real.toNNReal_mono hp1u
  · simpa [toNN] using Real.toNNReal_mono hp2u

private def iterated1D (φ : ℝ≥0 → ℝ) (s : ℝ≥0) : ℕ → ℝ≥0 → ℝ
  | 0, _ => 1
  | n + 1, t => ∫ u in Icc (s : ℝ) (t : ℝ), φ u.toNNReal * iterated1D φ s n u.toNNReal ∂volume

private lemma iteratedKernel_mul_eq_iterated1D (f g : ℝ≥0 → ℝ) (s a : ℝ≥0) :
    ∀ (n : ℕ) (t x : ℝ≥0), s ≤ t → a ≤ x →
      iteratedKernel (fun z ↦ f z.1 * g z.2) (s, a) n (t, x) =
        iterated1D f s n t * iterated1D g a n x := by
  intro n
  induction n with
  | zero =>
      intro t x ht hx
      rw [iteratedKernel_zero_of_le _ ⟨ht, hx⟩]
      simp [iterated1D]
  | succ n ih =>
      intro t x ht hx
      rw [iteratedKernel_succ_of_le _ ⟨ht, hx⟩ n]
      have heq : EqOn
          (fun p : ℝ × ℝ ↦ (f p.1.toNNReal * g p.2.toNNReal) *
            iteratedKernel (fun z ↦ f z.1 * g z.2) (s, a) n (toNN p))
          (fun p : ℝ × ℝ ↦ (f p.1.toNNReal * iterated1D f s n p.1.toNNReal) *
            (g p.2.toNNReal * iterated1D g a n p.2.toNNReal))
          (rect (s, a) (t, x)) := by
        intro p hp
        rcases toNN_mem_Icc hp with ⟨hsp, _⟩
        dsimp only [toNN] at hsp ⊢
        rw [ih _ _ hsp.1 hsp.2]
        ring
      simp only [rect, toNN] at heq
      rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) heq,
        Measure.volume_eq_prod,
        setIntegral_prod_mul (fun u : ℝ ↦ f u.toNNReal * iterated1D f s n u.toNNReal)
          (fun v : ℝ ↦ g v.toNNReal * iterated1D g a n v.toNNReal)]
      simp [iterated1D]

private lemma continuousOn_setIntegral_Icc {φ : ℝ≥0 → ℝ} {s T : ℝ≥0} {M : ℝ}
    (hφm : Measurable φ) (hφb : ∀ u ≤ T, |φ u| ≤ M) :
    ContinuousOn (fun v : ℝ ↦ ∫ u in Icc (s : ℝ) v, φ u.toNNReal ∂volume)
      (Icc (s : ℝ) (T : ℝ)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (φ T)) (hφb T le_rfl)
  have hLip : ∀ v ∈ Icc (s : ℝ) T, ∀ w ∈ Icc (s : ℝ) T,
      |∫ u in Icc (s : ℝ) v, φ u.toNNReal ∂volume -
        ∫ u in Icc (s : ℝ) w, φ u.toNNReal ∂volume| ≤ M * |v - w| := by
    have hle : ∀ {a b : ℝ}, (s : ℝ) ≤ a → a ≤ b → b ≤ T →
        |∫ u in Icc (s : ℝ) b, φ u.toNNReal ∂volume -
          ∫ u in Icc (s : ℝ) a, φ u.toNNReal ∂volume| ≤ M * (b - a) := by
      intro a b hsa hab hbT
      have hunion : Icc (s : ℝ) a ∪ Ioc a b = Icc (s : ℝ) b :=
        Icc_union_Ioc_eq_Icc hsa hab
      have hdisj : Disjoint (Icc (s : ℝ) a) (Ioc a b) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.1 h1.2
      have hint_b : IntegrableOn (fun u : ℝ ↦ φ u.toNNReal) (Icc (s : ℝ) b) volume := by
        have hfin : HasFiniteIntegral (fun _ : ℝ ↦ M) (volume.restrict (Icc (s : ℝ) b)) :=
          (integrableOn_const (C := M)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).hasFiniteIntegral
        refine ⟨(hφm.comp measurable_real_toNNReal).aestronglyMeasurable.restrict, hfin.mono' ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs]
        exact hφb _ (le_trans (Real.toNNReal_mono (le_trans hu.2 hbT))
          (by rw [Real.toNNReal_coe]))
      have hint_a := hint_b.mono_set (Icc_subset_Icc_right hab)
      have hint_oc := hint_b.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hsa))
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint_a hint_oc, add_sub_cancel_left]
      have hbd : ∀ᵐ u ∂(volume.restrict (Ioc a b)), ‖φ u.toNNReal‖ ≤ M := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        exact hφb _ (le_trans (Real.toNNReal_mono (le_trans hu.2 hbT))
          (by rw [Real.toNNReal_coe]))
      have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hres := norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hres
      exact hres
    intro v hv w hw
    rcases le_total v w with hvw | hwv
    · rw [abs_sub_comm v w, abs_of_nonneg (sub_nonneg.mpr hvw), abs_sub_comm]
      exact hle hv.1 hvw hw.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hwv)]
      exact hle hw.1 hwv hv.2
  intro v hv
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := fun w ↦ M * |w - v|
  refine squeeze_zero' (g := g) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun w hw ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hLip w hw v hv
  · have hlim : Tendsto g (𝓝 v) (𝓝 (g v)) :=
      (by fun_prop : Continuous g).continuousAt
    simp only [g, sub_self, abs_zero, mul_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

private lemma iterated1D_eq {φ : ℝ≥0 → ℝ} {s T : ℝ≥0} {M : ℝ}
    (hφm : Measurable φ) (hφb : ∀ u ≤ T, |φ u| ≤ M) :
    ∀ (n : ℕ) (t : ℝ≥0), s ≤ t → t ≤ T →
      iterated1D φ s n t =
        (∫ u in Icc (s : ℝ) (t : ℝ), φ u.toNNReal ∂volume) ^ n / (Nat.factorial n : ℝ) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (φ T)) (hφb T le_rfl)
  let A : ℝ → ℝ := fun v ↦ ∫ u in Icc (s : ℝ) v, φ u.toNNReal ∂volume
  have hA_cont : ContinuousOn A (Icc (s : ℝ) (T : ℝ)) :=
    continuousOn_setIntegral_Icc hφm hφb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 =>
          intro t _ _
          simp [iterated1D]
      | 1 =>
          intro t _ _
          simp [iterated1D]
      | k + 2 =>
          intro t hst htT
          have hIk : ∀ v ∈ Icc (s : ℝ) (t : ℝ),
              iterated1D φ s k v.toNNReal = A v ^ k / (Nat.factorial k : ℝ) := by
            intro v hv
            have hsv : s ≤ v.toNNReal := by simpa using Real.toNNReal_mono hv.1
            have hvT : v.toNNReal ≤ T := by
              simpa using Real.toNNReal_mono (le_trans hv.2 (NNReal.coe_le_coe.mpr htT))
            have hvv : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ (le_trans s.2 hv.1)
            simpa [A, hvv] using ih k (by omega) v.toNNReal hsv hvT
          have hIk1 : ∀ v ∈ Icc (s : ℝ) (t : ℝ),
              iterated1D φ s (k + 1) v.toNNReal =
                A v ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            intro v hv
            have hsv : s ≤ v.toNNReal := by simpa using Real.toNNReal_mono hv.1
            have hvT : v.toNNReal ≤ T := by
              simpa using Real.toNNReal_mono (le_trans hv.2 (NNReal.coe_le_coe.mpr htT))
            have hvv : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ (le_trans s.2 hv.1)
            simpa [A, hvv] using ih (k + 1) (by omega) v.toNNReal hsv hvT
          have hI_cont : ContinuousOn (fun v : ℝ ↦ iterated1D φ s k v.toNNReal)
              (Icc (s : ℝ) (t : ℝ)) :=
            ((hA_cont.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT))).pow k
              |>.div_const _).congr hIk
          let H : ℝ × ℝ → ℝ := fun p ↦
            φ p.1.toNNReal * (φ p.2.toNNReal * iterated1D φ s k p.2.toNNReal)
          let R : Set (ℝ × ℝ) := Icc (s : ℝ) t ×ˢ Icc (s : ℝ) t
          have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
          have hH_meas : AEStronglyMeasurable H (volume.restrict R) := by
            have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.1.toNNReal)
                (volume.restrict R) :=
              ((hφm.comp measurable_real_toNNReal).comp
                measurable_fst).aestronglyMeasurable.restrict
            have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2.toNNReal)
                (volume.restrict R) :=
              ((hφm.comp measurable_real_toNNReal).comp
                measurable_snd).aestronglyMeasurable.restrict
            have h3 : AEStronglyMeasurable
                (fun p : ℝ × ℝ ↦ iterated1D φ s k p.2.toNNReal) (volume.restrict R) :=
              (hI_cont.comp continuous_snd.continuousOn
                fun p (hp : p ∈ R) ↦ hp.2).aestronglyMeasurable hR_meas
            exact h1.mul (h2.mul h3)
          obtain ⟨B, hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
          have hB : ∀ v ∈ Icc (s : ℝ) (t : ℝ), |iterated1D φ s k v.toNNReal| ≤ B :=
            fun v hv ↦ by simpa [Real.norm_eq_abs] using hB' v hv
          have hH_int : IntegrableOn H R volume := by
            have hfin : HasFiniteIntegral (fun _ : ℝ × ℝ ↦ M * (M * B))
                (volume.restrict R) := by
              refine (integrableOn_const (C := M * (M * B)) ?_).hasFiniteIntegral
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
              exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
            refine ⟨hH_meas, hfin.mono' ?_⟩
            filter_upwards [ae_restrict_mem hR_meas] with p hp
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hp1 : |φ p.1.toNNReal| ≤ M :=
              hφb _ (by simpa using Real.toNNReal_mono (le_trans hp.1.2 htT))
            have hp2 : |φ p.2.toNNReal| ≤ M :=
              hφb _ (by simpa using Real.toNNReal_mono (le_trans hp.2.2 htT))
            have hp3 : |iterated1D φ s k p.2.toNNReal| ≤ B := hB p.2 hp.2
            exact mul_le_mul hp1 (mul_le_mul hp2 hp3 (abs_nonneg _) hM)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM
          let R₁ : Set (ℝ × ℝ) := {p ∈ R | p.1 ≤ p.2}
          let R₂ : Set (ℝ × ℝ) := {p ∈ R | p.2 < p.1}
          have hR₁_meas : MeasurableSet R₁ :=
            hR_meas.inter (measurableSet_le measurable_fst measurable_snd)
          have hR₂_meas : MeasurableSet R₂ :=
            hR_meas.inter (measurableSet_lt measurable_snd measurable_fst)
          have hdisj : Disjoint R₁ R₂ :=
            Set.disjoint_left.mpr fun p hp1 hp2 ↦ not_lt.mpr hp1.2 hp2.2
          have hunion : R₁ ∪ R₂ = R := by
            ext p
            simp only [R₁, R₂, mem_union, mem_sep_iff]
            constructor
            · rintro (h | h) <;> exact h.1
            · intro hp
              rcases le_or_gt p.1 p.2 with h | h
              · exact Or.inl ⟨hp, h⟩
              · exact Or.inr ⟨hp, h⟩
          have hsplit : ∫ p in R, H p ∂volume =
              (∫ p in R₁, H p ∂volume) + ∫ p in R₂, H p ∂volume := by
            rw [← hunion, setIntegral_union hdisj hR₂_meas
              (hH_int.mono_set fun _ h ↦ h.1) (hH_int.mono_set fun _ h ↦ h.1)]
          have hprod : A t * iterated1D φ s (k + 1) t = ∫ p in R, H p ∂volume := by
            simp only [A, iterated1D, R, H]
            rw [Measure.volume_eq_prod,
              setIntegral_prod_mul (fun u : ℝ ↦ φ u.toNNReal)
                (fun v : ℝ ↦ φ v.toNNReal * iterated1D φ s k v.toNNReal)]
          have hR₁_eval : ∫ p in R₁, H p ∂volume =
              ((k : ℝ) + 1) * iterated1D φ s (k + 2) t := by
            have h1 : ∫ p in R₁, H p ∂volume = ∫ p in R, R₁.indicator H p ∂volume := by
              rw [setIntegral_indicator hR₁_meas,
                inter_eq_right.mpr fun _ (h : _ ∈ R₁) ↦ h.1]
            have hR₁_int : IntegrableOn (R₁.indicator H) R volume :=
              hH_int.indicator hR₁_meas
            have hswap_eq :
                (fun q : ℝ × ℝ ↦ R₁.indicator H q.swap) = (R₁.indicator H) ∘ Prod.swap :=
              rfl
            have hswap_int : IntegrableOn (fun q : ℝ × ℝ ↦ R₁.indicator H q.swap)
                (Icc (s : ℝ) t ×ˢ Icc (s : ℝ) t) (volume.prod volume) := by
              rw [IntegrableOn, ← Measure.prod_restrict, hswap_eq, integrable_swap_iff,
                Measure.prod_restrict, ← Measure.volume_eq_prod]
              exact hR₁_int
            rw [h1, Measure.volume_eq_prod, ← setIntegral_prod_swap,
              setIntegral_prod (fun q : ℝ × ℝ ↦ R₁.indicator H q.swap) hswap_int]
            simp only [Prod.swap_prod_mk]
            have hinner : ∀ v ∈ Icc (s : ℝ) (t : ℝ),
                ∫ u in Icc (s : ℝ) (t : ℝ), R₁.indicator H (u, v) ∂volume =
                  ((k : ℝ) + 1) * (φ v.toNNReal * iterated1D φ s (k + 1) v.toNNReal) := by
              intro v hv
              have hind : (fun u : ℝ ↦ R₁.indicator H (u, v)) =
                  (Icc (s : ℝ) v).indicator (fun u ↦ H (u, v)) := by
                ext u
                by_cases huv : u ∈ Icc (s : ℝ) v
                · have hmem : (u, v) ∈ R₁ :=
                    ⟨⟨⟨huv.1, le_trans huv.2 hv.2⟩, hv⟩, huv.2⟩
                  simp [huv, hmem]
                · have hnmem : (u, v) ∉ R₁ := fun h ↦ huv ⟨h.1.1.1, h.2⟩
                  simp [huv, hnmem]
              rw [hind, setIntegral_indicator measurableSet_Icc,
                inter_eq_right.mpr (Icc_subset_Icc_right hv.2)]
              have hfac_u :
                  ∫ u in Icc (s : ℝ) v, H (u, v) ∂volume =
                    A v * (φ v.toNNReal * iterated1D φ s k v.toNNReal) := by
                dsimp only [H, A]
                exact integral_mul_const _ _
              rw [hfac_u, hIk v hv, hIk1 v hv]
              have hfac : (Nat.factorial (k + 1) : ℝ) =
                  ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
                rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              rw [hfac, pow_succ']
              field_simp
            rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_const_mul]
            simp [iterated1D]
          have hR₂_eval : ∫ p in R₂, H p ∂volume = iterated1D φ s (k + 2) t := by
            have h2 : ∫ p in R₂, H p ∂volume = ∫ p in R, R₂.indicator H p ∂volume := by
              rw [setIntegral_indicator hR₂_meas,
                inter_eq_right.mpr fun _ (h : _ ∈ R₂) ↦ h.1]
            have hR₂_int : IntegrableOn (R₂.indicator H) R (volume.prod volume) := by
              rw [← Measure.volume_eq_prod]
              exact hH_int.indicator hR₂_meas
            rw [h2, Measure.volume_eq_prod, setIntegral_prod (R₂.indicator H) hR₂_int]
            have hinner : ∀ u ∈ Icc (s : ℝ) (t : ℝ),
                ∫ v in Icc (s : ℝ) (t : ℝ), R₂.indicator H (u, v) ∂volume =
                  φ u.toNNReal * iterated1D φ s (k + 1) u.toNNReal := by
              intro u hu
              have hind : (fun v : ℝ ↦ R₂.indicator H (u, v)) =
                  (Ico (s : ℝ) u).indicator (fun v ↦ H (u, v)) := by
                ext v
                by_cases huv : v ∈ Ico (s : ℝ) u
                · have hmem : (u, v) ∈ R₂ :=
                    ⟨⟨hu, ⟨huv.1, le_trans huv.2.le hu.2⟩⟩, huv.2⟩
                  simp [huv, hmem]
                · have hnmem : (u, v) ∉ R₂ := fun h ↦ huv ⟨h.1.2.1, h.2⟩
                  simp [huv, hnmem]
              rw [hind, setIntegral_indicator measurableSet_Ico,
                inter_eq_right.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hu.2))]
              have hmul :
                  ∫ v in Ico (s : ℝ) u, H (u, v) ∂volume =
                    φ u.toNNReal *
                      ∫ v in Ico (s : ℝ) u, φ v.toNNReal * iterated1D φ s k v.toNNReal ∂volume := by
                dsimp only [H]
                exact integral_const_mul _ _
              have huu : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ (le_trans s.2 hu.1)
              rw [hmul, ← integral_Icc_eq_integral_Ico]
              simp [iterated1D, huu]
            rw [setIntegral_congr_fun measurableSet_Icc hinner]
            simp [iterated1D]
          have hsum : A t * iterated1D φ s (k + 1) t =
              ((k : ℝ) + 2) * iterated1D φ s (k + 2) t := by
            calc
              A t * iterated1D φ s (k + 1) t
                  = ∫ p in R, H p ∂volume := hprod
              _ = (∫ p in R₁, H p ∂volume) + ∫ p in R₂, H p ∂volume := hsplit
              _ = ((k : ℝ) + 1) * iterated1D φ s (k + 2) t + iterated1D φ s (k + 2) t := by
                    rw [hR₁_eval, hR₂_eval]
              _ = ((k : ℝ) + 2) * iterated1D φ s (k + 2) t := by ring
          have hih1 := ih (k + 1) (by omega) t hst htT
          have hRHS : A t * iterated1D φ s (k + 1) t =
              ((k : ℝ) + 2) * (A t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) := by
            rw [hih1]
            have hfac : (Nat.factorial (k + 2) : ℝ) =
                ((k : ℝ) + 2) * (Nat.factorial (k + 1) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
              push_cast
              ring
            rw [hfac, pow_succ']
            dsimp only [A]
            field_simp
            ring
          have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
          exact mul_left_cancel₀ hne (hsum.symm.trans hRHS)

/-- Separable kernel simplification (`main.tex:318-323`): if `F(t, x) = f(t) g(x)` with `f, g`
bounded measurable, then `J_n F((s, a); (t, x))` factors into 1D iterated integrals. -/
theorem iteratedKernel_mul_sep {f g : ℝ≥0 → ℝ} {s a t x : ℝ≥0} {M₁ M₂ : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ u ≤ t, |f u| ≤ M₁)
    (hgb : ∀ v ≤ x, |g v| ≤ M₂) (hst : s ≤ t) (hax : a ≤ x) (n : ℕ) :
    iteratedKernel (fun z ↦ f z.1 * g z.2) (s, a) n (t, x) =
      (∫ u in Icc (s : ℝ) t, f u.toNNReal ∂volume) ^ n / (Nat.factorial n : ℝ) *
        (∫ v in Icc (a : ℝ) x, g v.toNNReal ∂volume) ^ n / (Nat.factorial n : ℝ) := by
  rw [iteratedKernel_mul_eq_iterated1D f g s a n t x hst hax,
    iterated1D_eq hf hfb n t hst le_rfl, iterated1D_eq hg hgb n x hax le_rfl]
  ring

end SeparableKernel

/-! ### 2. Mixed-partial product rule (`\eqref{5.16}` and `\eqref{5.15}`) -/

section MixedPartial

/-- `HasDerivAt` mixed-partial product rule at a point `(t₀, x₀)`. -/
theorem hasDerivAt_deriv_mul {H K : ℝ → ℝ → ℝ} {Hx Kx : ℝ → ℝ}
    {Ht Kt Htx Ktx t₀ x₀ : ℝ}
    (hHx : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun x ↦ H t x) (Hx t) x₀)
    (hKx : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun x ↦ K t x) (Kx t) x₀)
    (hHt : HasDerivAt (fun t ↦ H t x₀) Ht t₀)
    (hKt : HasDerivAt (fun t ↦ K t x₀) Kt t₀)
    (hHtx : HasDerivAt Hx Htx t₀)
    (hKtx : HasDerivAt Kx Ktx t₀) :
    HasDerivAt (fun t ↦ deriv (fun x ↦ H t x * K t x) x₀)
      (H t₀ x₀ * Ktx + K t₀ x₀ * Htx + Hx t₀ * Kt + Kx t₀ * Ht) t₀ := by
  have heq : (fun t ↦ deriv (fun x ↦ H t x * K t x) x₀) =ᶠ[𝓝 t₀]
      (fun t ↦ Hx t * K t x₀ + H t x₀ * Kx t) := by
    filter_upwards [hHx, hKx] with t hH hK
    exact (hH.mul hK).deriv
  have hprod : HasDerivAt (fun t ↦ Hx t * K t x₀ + H t x₀ * Kx t)
      ((Htx * K t₀ x₀ + Hx t₀ * Kt) + (Ht * Kx t₀ + H t₀ x₀ * Ktx)) t₀ :=
    (hHtx.mul hKt).add (hHt.mul hKtx)
  have hval : (Htx * K t₀ x₀ + Hx t₀ * Kt) + (Ht * Kx t₀ + H t₀ x₀ * Ktx) =
      H t₀ x₀ * Ktx + K t₀ x₀ * Htx + Hx t₀ * Kt + Kx t₀ * Ht := by ring
  rw [← hval]
  exact hprod.congr_of_eventuallyEq heq

/-- Mixed-partial product rule `\eqref{5.16}` (`main.tex:538-542`) in `deriv` form. -/
theorem mixedPartial_mul {H K : ℝ → ℝ → ℝ} {t₀ x₀ : ℝ}
    (hHx : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ (fun x ↦ H t x) x₀)
    (hKx : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ (fun x ↦ K t x) x₀)
    (hHt : DifferentiableAt ℝ (fun t ↦ H t x₀) t₀)
    (hKt : DifferentiableAt ℝ (fun t ↦ K t x₀) t₀)
    (hHtx : DifferentiableAt ℝ (fun t ↦ deriv (fun x ↦ H t x) x₀) t₀)
    (hKtx : DifferentiableAt ℝ (fun t ↦ deriv (fun x ↦ K t x) x₀) t₀) :
    deriv (fun t ↦ deriv (fun x ↦ H t x * K t x) x₀) t₀ =
      H t₀ x₀ * deriv (fun t ↦ deriv (fun x ↦ K t x) x₀) t₀ +
        K t₀ x₀ * deriv (fun t ↦ deriv (fun x ↦ H t x) x₀) t₀ +
        deriv (fun x ↦ H t₀ x) x₀ * deriv (fun t ↦ K t x₀) t₀ +
        deriv (fun x ↦ K t₀ x) x₀ * deriv (fun t ↦ H t x₀) t₀ := by
  refine (hasDerivAt_deriv_mul ?_ ?_ hHt.hasDerivAt hKt.hasDerivAt
    hHtx.hasDerivAt hKtx.hasDerivAt).deriv
  · filter_upwards [hHx] with t ht using ht.hasDerivAt
  · filter_upwards [hKx] with t ht using ht.hasDerivAt

/-- Mixed-partial product rule on an open set `U ⊆ ℝ × ℝ`. -/
theorem mixedPartial_mul_on_open {H K : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {t₀ x₀ : ℝ} (hz : (t₀, x₀) ∈ U)
    (hHx : ∀ p ∈ U, DifferentiableAt ℝ (fun x ↦ H p.1 x) p.2)
    (hKx : ∀ p ∈ U, DifferentiableAt ℝ (fun x ↦ K p.1 x) p.2)
    (hHt : DifferentiableAt ℝ (fun t ↦ H t x₀) t₀)
    (hKt : DifferentiableAt ℝ (fun t ↦ K t x₀) t₀)
    (hHtx : DifferentiableAt ℝ (fun t ↦ deriv (fun x ↦ H t x) x₀) t₀)
    (hKtx : DifferentiableAt ℝ (fun t ↦ deriv (fun x ↦ K t x) x₀) t₀) :
    deriv (fun t ↦ deriv (fun x ↦ H t x * K t x) x₀) t₀ =
      H t₀ x₀ * deriv (fun t ↦ deriv (fun x ↦ K t x) x₀) t₀ +
        K t₀ x₀ * deriv (fun t ↦ deriv (fun x ↦ H t x) x₀) t₀ +
        deriv (fun x ↦ H t₀ x) x₀ * deriv (fun t ↦ K t x₀) t₀ +
        deriv (fun x ↦ K t₀ x) x₀ * deriv (fun t ↦ H t x₀) t₀ := by
  have hnhds : ∀ᶠ t in 𝓝 t₀, (t, x₀) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  refine mixedPartial_mul ?_ ?_ hHt hKt hHtx hKtx
  · filter_upwards [hnhds] with t ht using hHx (t, x₀) ht
  · filter_upwards [hnhds] with t ht using hKx (t, x₀) ht

/-- Mixed-partial product rule within `[0, ∞)²` (`Ici 0`). -/
theorem hasDerivWithinAt_derivWithin_mul_Ici {H K : ℝ → ℝ → ℝ} {Hx Kx : ℝ → ℝ}
    {Ht Kt Htx Ktx : ℝ} {t₀ x₀ : ℝ} (ht₀ : 0 ≤ t₀) (hx₀ : 0 ≤ x₀)
    (hHx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun x ↦ H t x) (Hx t) (Ici (0 : ℝ)) x₀)
    (hKx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun x ↦ K t x) (Kx t) (Ici (0 : ℝ)) x₀)
    (hHt : HasDerivWithinAt (fun t ↦ H t x₀) Ht (Ici (0 : ℝ)) t₀)
    (hKt : HasDerivWithinAt (fun t ↦ K t x₀) Kt (Ici (0 : ℝ)) t₀)
    (hHtx : HasDerivWithinAt Hx Htx (Ici (0 : ℝ)) t₀)
    (hKtx : HasDerivWithinAt Kx Ktx (Ici (0 : ℝ)) t₀) :
    HasDerivWithinAt
      (fun t ↦ derivWithin (fun x ↦ H t x * K t x) (Ici (0 : ℝ)) x₀)
      (H t₀ x₀ * Ktx + K t₀ x₀ * Htx + Hx t₀ * Kt + Kx t₀ * Ht)
      (Ici (0 : ℝ)) t₀ := by
  have hprod : HasDerivWithinAt (fun t ↦ Hx t * K t x₀ + H t x₀ * Kx t)
      ((Htx * K t₀ x₀ + Hx t₀ * Kt) + (Ht * Kx t₀ + H t₀ x₀ * Ktx)) (Ici (0 : ℝ)) t₀ :=
    (hHtx.mul hKt).add (hHt.mul hKtx)
  have hval : (Htx * K t₀ x₀ + Hx t₀ * Kt) + (Ht * Kx t₀ + H t₀ x₀ * Ktx) =
      H t₀ x₀ * Ktx + K t₀ x₀ * Htx + Hx t₀ * Kt + Kx t₀ * Ht := by ring
  rw [← hval]
  refine hprod.congr (fun t ht ↦ ?_) ?_
  · exact ((hHx t ht).mul (hKx t ht)).derivWithin (uniqueDiffOn_Ici 0 x₀ hx₀)
  · exact ((hHx t₀ ht₀).mul (hKx t₀ ht₀)).derivWithin (uniqueDiffOn_Ici 0 x₀ hx₀)

/-- Deterministic mixed-partial identity `\eqref{5.15}` (`main.tex:543-547`) for
`y(t, x) = y₀ * riemannKernel F (0, 0) (t, x)` when `F` is continuous. -/
theorem hasDerivAt_deriv_riemannKernel_sq {F : ℝ≥0 × ℝ≥0 → ℝ} (hF : Continuous F)
    (y₀ : ℝ) {t₀ x₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : 0 < x₀) :
    HasDerivAt
      (fun t ↦ deriv (fun x ↦ (y₀ * riemannKernel F (0, 0) (t.toNNReal, x.toNNReal)) ^ 2) x₀)
      (2 * F (t₀.toNNReal, x₀.toNNReal) *
          (y₀ * riemannKernel F (0, 0) (t₀.toNNReal, x₀.toNNReal)) ^ 2 +
        2 * (∫ a in (0 : ℝ)..x₀,
            F (t₀.toNNReal, a.toNNReal) *
              (y₀ * riemannKernel F (0, 0) (t₀.toNNReal, a.toNNReal))) *
          (∫ s in (0 : ℝ)..t₀,
            F (s.toNNReal, x₀.toNNReal) *
              (y₀ * riemannKernel F (0, 0) (s.toNNReal, x₀.toNNReal)))) t₀ := by
  let Y : ℝ → ℝ → ℝ := fun t x ↦ y₀ * riemannKernel F (0, 0) (t.toNNReal, x.toNNReal)
  let Yx : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..t, F (s.toNNReal, x₀.toNNReal) * Y s x₀
  let Yt : ℝ := ∫ a in (0 : ℝ)..x₀, F (t₀.toNNReal, a.toNNReal) * Y t₀ a
  have ht_pos : 0 < t₀.toNNReal := Real.toNNReal_pos.mpr ht₀
  have hx_pos : 0 < x₀.toNNReal := Real.toNNReal_pos.mpr hx₀
  have hYx : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun x ↦ Y t x) (Yx t) x₀ := by
    filter_upwards [Ici_mem_nhds ht₀] with t ht
    have h1 := hasDerivAt_riemannKernel_snd hF y₀ t.toNNReal hx_pos
    simpa [Y, Yx, Real.coe_toNNReal t ht, Real.coe_toNNReal x₀ hx₀.le] using h1
  have hYt : HasDerivAt (fun t ↦ Y t x₀) Yt t₀ := by
    have h1 := hasDerivAt_riemannKernel_fst hF y₀ ht_pos x₀.toNNReal
    simpa [Y, Yt, Real.coe_toNNReal t₀ ht₀.le, Real.coe_toNNReal x₀ hx₀.le] using h1
  have hYtx : HasDerivAt Yx (F (t₀.toNNReal, x₀.toNNReal) * Y t₀ x₀) t₀ := by
    have hcont : Continuous fun s : ℝ ↦ F (s.toNNReal, x₀.toNNReal) * Y s x₀ := by
      have hcont_R := continuous_riemannKernel_zero hF
      exact (hF.comp (continuous_real_toNNReal.prodMk continuous_const)).mul
        (continuous_const.mul (hcont_R.comp (continuous_real_toNNReal.prodMk continuous_const)))
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t₀) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hmul := hasDerivAt_deriv_mul hYx hYx hYt hYt hYtx hYtx
  have hsq_fn : (fun t ↦ deriv (fun x ↦ Y t x ^ 2) x₀) =
      (fun t ↦ deriv (fun x ↦ Y t x * Y t x) x₀) := by
    ext t; simp only [sq]
  have hval :
      Y t₀ x₀ * (F (t₀.toNNReal, x₀.toNNReal) * Y t₀ x₀) +
        Y t₀ x₀ * (F (t₀.toNNReal, x₀.toNNReal) * Y t₀ x₀) +
        Yx t₀ * Yt + Yx t₀ * Yt =
      2 * F (t₀.toNNReal, x₀.toNNReal) * Y t₀ x₀ ^ 2 + 2 * Yt * Yx t₀ := by ring
  rw [hsq_fn]
  exact hval ▸ hmul

/-- Derivative identity `\eqref{5.15}` (`main.tex:543-547`) for `y(t, x)^2` on `(0, ∞)²`. -/
theorem deriv_deriv_riemannKernel_sq {F : ℝ≥0 × ℝ≥0 → ℝ} (hF : Continuous F)
    (y₀ : ℝ) {t₀ x₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : 0 < x₀) :
    deriv (fun t ↦
      deriv (fun x ↦ (y₀ * riemannKernel F (0, 0) (t.toNNReal, x.toNNReal)) ^ 2) x₀) t₀ =
      2 * F (t₀.toNNReal, x₀.toNNReal) *
          (y₀ * riemannKernel F (0, 0) (t₀.toNNReal, x₀.toNNReal)) ^ 2 +
        2 * (∫ a in (0 : ℝ)..x₀,
            F (t₀.toNNReal, a.toNNReal) *
              (y₀ * riemannKernel F (0, 0) (t₀.toNNReal, a.toNNReal))) *
          (∫ s in (0 : ℝ)..t₀,
            F (s.toNNReal, x₀.toNNReal) *
              (y₀ * riemannKernel F (0, 0) (s.toNNReal, x₀.toNNReal))) :=
  (hasDerivAt_deriv_riemannKernel_sq hF y₀ ht₀ hx₀).deriv

end MixedPartial

end Papers.arxiv_2407_06386
