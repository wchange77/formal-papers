module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.HybridTVModel
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Section 3.1: Existence, Uniqueness, and Planar Unit-Disc Witness for Hybrid TV

Formalization under standard Lean axioms of Theorem 3.1 (Eqs. `(3.9)`, `(3.11)`, lines 216–242)
from Baoli Shi, Zhi-Feng Pang, and Jing Xu, *Image segmentation based on the hybrid total
variation model and the K-means clustering strategy* (`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.exists_minimizer_hybridTVEnergy_of_bdd_weight`,
  `Papers.arxiv_1605_09116.exists_minimizer_hybridTVEnergy`,
  `Papers.arxiv_1605_09116.exists_minimizer_hybridTVEnergy_of_memLp_top`: existence of a global
  minimizer $g^* \in BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$ for Eq. `(3.9)` and
  Eq. `(3.11)` under $L^2(\Omega)$ or $L^\infty(\Omega)$ data `f` and uniformly bounded interior
  weights $\omega$.
- `Papers.arxiv_1605_09116.minimizer_hybridTVEnergy_ae_eq_of_injective`: a.e. uniqueness of
  box-admissible minimizers when $\mathcal{A}$ is injective on $L^2(\Omega)$.
- `Papers.arxiv_1605_09116.isLipschitzDomain_unitDisc2D`,
  `Papers.arxiv_1605_09116.unitDiscAffineData`,
  `Papers.arxiv_1605_09116.exists_unitDisc2D_hybridTV_minimizer`: concrete joint non-vacuity of
  Theorem 3.1 on the planar open Lipschitz unit disc with nonconstant affine data.

## Source correspondence

Anchored to `arXiv:1605.09116v1`, Section 3.1 (Theorem 3.1, Eqs. `(3.9)`–`(3.11)`, lines 216–242).

## Formalization notes

Theorem 3.1 requires uniform interior weight bounds (`ContinuousOn ω (closure Ω)` and
`ω (closure Ω) ⊆ (0, 1)`) for $BV \cap BV^2$ coercivity and `Function.Injective A` for a.e.
uniqueness. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1605_09116

open Set TopologicalSpace Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace RealInnerProductSpace

local notation "Euc" => EuclideanSpace ℝ

/-! ### Theorem 3.1: Existence, Uniqueness under Injective `A`, and Planar Unit-Disc Witness -/

section ExistenceAndUniqueness

variable {d : ℕ} {Ω : Opens (Euc (Fin d))}

private lemma add_iSup_le_of_forall {α : Sort*} {x z : ℝ≥0∞} {F : α → ℝ≥0∞}
    (hx : x ≤ z) (hF : ∀ a, x + F a ≤ z) : x + (⨆ a, F a) ≤ z := by
  rcases isEmpty_or_nonempty α with h | h; · simp [hx]
  rw [ENNReal.add_iSup]; exact iSup_le hF

/-- **General $d$-dimensional existence for Eqs. `(3.9)` / `(3.11)`**: under uniform weight bounds
$0 < c_1 \le \omega(x) \le c_2 < 1$ on bounded open $\Omega \subseteq \mathbb{R}^d$ with
$f \in L^2(\Omega)$, $\iota \ge 0$, $\lambda > 0$, and $\gamma > 0$, there exists a global
minimizer $g^* \in BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$ valued in $[0, \iota]$. -/
theorem exists_minimizer_hybridTVEnergy_of_bdd_weight
    (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin d)))) (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    {f ω : Euc (Fin d) → ℝ} {lam γ ι c₁ c₂ : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d))))) (hι : 0 ≤ ι)
    (hlam : 0 < lam) (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hω : ∀ x ∈ (Ω : Set (Euc (Fin d))), c₁ ≤ ω x ∧ ω x ≤ c₂) :
    ∃ gStar : Euc (Fin d) → ℝ,
      (∀ x, gStar x ∈ Set.Icc 0 ι) ∧ IsBoxAdmissible Ω ι gStar ∧
      TauCeti.MemBV volume Ω gStar ∧ MemBV2 volume Ω gStar ∧
      MemLp gStar ⊤ (volume.restrict (Ω : Set (Euc (Fin d)))) ∧
      IsMinOn (hybridTVEnergy Ω A f ω lam γ) {g | IsBoxAdmissible Ω ι g} gStar ∧
      ∀ g, hybridTVPenalizedEnergy Ω A f ω lam γ ι gStar ≤
        hybridTVPenalizedEnergy Ω A f ω lam γ ι g := by
  let S : Set (Euc (Fin d) → ℝ) := {g | IsBoxAdmissible Ω ι g}
  let E := hybridTVEnergy Ω A f ω lam γ
  let I : ℝ≥0∞ := ⨅ g ∈ S, E g
  have hI_lt : I < ⊤ := (biInf_le E (IsBoxAdmissible.zero hι)).trans_lt (by
    dsimp only [E]
    simp [hybridTVEnergy_def, hybridTVDataFidelity_eq_of_memLp A hf MemLp.zero])
  have hex : ∀ n : ℕ, ∃ g, g ∈ S ∧ E g < I + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    obtain ⟨g, hg⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hI_lt.ne
      (ENNReal.ofReal_pos.mpr (show 0 < 1 / ((n : ℝ) + 1) by positivity)).ne')
    obtain ⟨hgS, hgE⟩ := iInf_lt_iff.mp hg; exact ⟨g, hgS, hgE⟩
  choose g₀ hg₀ using hex
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min ι t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t, clamp t ∈ Set.Icc 0 ι := fun _ ↦
    ⟨le_max_left _ _, max_le hι (min_le_left _ _)⟩
  have hclamp_id : ∀ {t}, t ∈ Set.Icc 0 ι → clamp t = t := fun ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_lip : ∀ a b : ℝ, |clamp a - clamp b| ≤ |a - b| := fun a b ↦ by
    simp only [clamp, max_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  let g : ℕ → Euc (Fin d) → ℝ := fun n x ↦ clamp (g₀ n x)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ω : Set _)) := fun n ↦
    hclamp_cont.comp_aestronglyMeasurable (hg₀ n).1.aestronglyMeasurable
  have hg_adm : ∀ n, IsBoxAdmissible Ω ι (g n) := fun n ↦
    isBoxAdmissible_iff.mpr ⟨hg_meas n, Eventually.of_forall fun _ ↦ hclamp_mem _⟩
  have hg_lp2 : ∀ n, MemLp (g n) 2 (volume.restrict (Ω : Set _)) := fun n ↦
    memLp_two_of_memLp_top hbdd (hg_adm n).memLp_top
  have hg_int : ∀ n, IntegrableOn (g n) Ω volume := fun n ↦
    integrableOn_of_memLp_top hbdd (hg_adm n).memLp_top
  have hgE : ∀ n, E (g n) ≤ I + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    rw [show E (g n) = E (g₀ n) from
      hybridTVEnergy_congr_ae A ((hg₀ n).1.ae_mem.mono fun _ hx ↦ hclamp_id hx)]
    exact (hg₀ n).2.le
  have hgE_bdd : ∀ n, E (g n) ≤ I + 1 := fun n ↦ (hgE n).trans (add_le_add le_rfl (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))))
  have hl1_bdd :
      ∀ n, ∫⁻ x in Ω, ‖g n x‖ₑ ≤ ENNReal.ofReal ι * volume (Ω : Set (Euc (Fin d))) :=
    fun n ↦ (lintegral_mono fun x ↦ show ‖g n x‖ₑ ≤ ENNReal.ofReal ι by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hclamp_mem (g₀ n x)).1]
      exact ENNReal.ofReal_le_ofReal (hclamp_mem (g₀ n x)).2).trans_eq (by simp)
  have hγc₁ : ENNReal.ofReal (γ * c₁) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hγ hc₁)).ne'
  have htv_bdd : ∀ n,
      TauCeti.totalVariationOn volume Ω (g n) ≤ (I + 1) / ENNReal.ofReal (γ * c₁) := fun n ↦ by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hγc₁) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ENNReal.ofReal_mul hγ.le, mul_assoc]
    have hgEn := hgE_bdd n
    dsimp only [E] at hgEn
    rw [hybridTVEnergy_def] at hgEn
    exact (mul_le_mul_of_nonneg_left
      (ofReal_mul_totalVariationOn_le_weighted (hg_int n).locallyIntegrableOn hc₁.le
        fun x hx ↦ (hω x hx).1) zero_le).trans (le_add_self.trans hgEn)
  let B_top :=
    (ENNReal.ofReal ι * volume (Ω : Set (Euc (Fin d)))) ⊔ ((I + 1) / ENNReal.ofReal (γ * c₁))
  have hB_lt : B_top < ⊤ := sup_lt_iff.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbdd.measure_lt_top (μ := volume)),
      ENNReal.div_lt_top (ENNReal.add_ne_top.mpr ⟨hI_lt.ne, ENNReal.one_ne_top⟩) hγc₁⟩
  obtain ⟨v, hv_loc, φ, hφ, hv_lim⟩ :=
    TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le (μ := volume)
      (Ω := Ω) hg_meas fun K _ hKΩ ↦ ⟨Ω, hKΩ, le_rfl, B_top.toNNReal, fun n ↦ by
        rw [ENNReal.coe_toNNReal hB_lt.ne]
        exact ⟨(hl1_bdd n).trans le_sup_left, (htv_bdd n).trans le_sup_right⟩⟩
  let gStar : Euc (Fin d) → ℝ := fun x ↦ clamp (v x)
  have hgStar_mem : ∀ x, gStar x ∈ Set.Icc 0 ι := fun x ↦ hclamp_mem (v x)
  have hgStar_adm : IsBoxAdmissible Ω ι gStar :=
    isBoxAdmissible_iff.mpr
      ⟨hclamp_cont.comp_aestronglyMeasurable hv_loc.aestronglyMeasurable,
        Eventually.of_forall hgStar_mem⟩
  have hgStar_top := hgStar_adm.memLp_top
  have hgStar_lp2 := memLp_two_of_memLp_top hbdd hgStar_top
  have hgStar_int := integrableOn_of_memLp_top hbdd hgStar_top
  have hgStar_loc_lim : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖g (φ j) x - gStar x‖ₑ) atTop (𝓝 0) := fun K hK hKΩ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv_lim K hK hKΩ)
      (fun _ ↦ zero_le) fun j ↦ lintegral_mono fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |g (φ j) x - gStar x|
            = |clamp (g (φ j) x) - clamp (v x)| := by
              rw [hclamp_id (hclamp_mem (g₀ (φ j) x))]
          _ ≤ |g (φ j) x - v x| := hclamp_lip _ _
  have hsq_lim :
      Tendsto (fun j ↦ ∫⁻ x in Ω, ‖g (φ j) x - gStar x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    rcases eq_or_lt_of_le hι with rfl | hι_pos
    · refine Eventually.of_forall fun j ↦ ?_
      have h0 : ∀ x, g (φ j) x - gStar x = 0 := fun x ↦ by
        linarith [(hclamp_mem (g₀ (φ j) x)).1, (hclamp_mem (g₀ (φ j) x)).2,
          (hgStar_mem x).1, (hgStar_mem x).2]
      simp [h0]
    · have hι2_pos : 0 < ENNReal.ofReal (ι ^ 2) := ENNReal.ofReal_pos.mpr (pow_pos hι_pos 2)
      have hε' : ε / 2 / ENNReal.ofReal (ι ^ 2) ≠ 0 :=
        (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' ENNReal.ofReal_ne_top).ne'
      obtain ⟨K, hKΩ, hK, hKdiff⟩ := Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt
        (hbdd.measure_lt_top (μ := volume)).ne hε'
      have hK_lim : Tendsto (fun j ↦ ENNReal.ofReal ι * ∫⁻ x in K, ‖g (φ j) x - gStar x‖ₑ)
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (hgStar_loc_lim K hK hKΩ)
          (Or.inr ENNReal.ofReal_ne_top)
      filter_upwards [hK_lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))] with j hjK
      have hpt_bdd : ∀ x, ‖g (φ j) x - gStar x‖ₑ ≤ ENNReal.ofReal ι := fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (abs_le.mpr
          ⟨by linarith [(hclamp_mem (g₀ (φ j) x)).1, (hgStar_mem x).2],
            by linarith [(hclamp_mem (g₀ (φ j) x)).2, (hgStar_mem x).1]⟩)
      have hpartK : ∫⁻ x in K, ‖g (φ j) x - gStar x‖ₑ ^ (2 : ℝ) ≤ ε / 2 := by
        refine ((lintegral_mono fun x ↦ ?_).trans_eq
          (lintegral_const_mul' (ENNReal.ofReal ι)
            (fun x ↦ ‖g (φ j) x - gStar x‖ₑ) ENNReal.ofReal_ne_top)).trans hjK.le
        rw [ENNReal.rpow_two, pow_two]
        exact mul_le_mul_of_nonneg_right (hpt_bdd x) zero_le
      have hpartDiff :
          ∫⁻ x in (Ω : Set (Euc (Fin d))) \ K, ‖g (φ j) x - gStar x‖ₑ ^ (2 : ℝ) ≤ ε / 2 := by
        refine ((lintegral_mono fun x ↦ show _ ≤ ENNReal.ofReal (ι ^ 2) by
          rw [ENNReal.rpow_two, pow_two, pow_two, ENNReal.ofReal_mul hι_pos.le]
          exact mul_le_mul' (hpt_bdd x) (hpt_bdd x)).trans_eq
          (show ∫⁻ _ in (Ω : Set (Euc (Fin d))) \ K, ENNReal.ofReal (ι ^ 2) =
            ENNReal.ofReal (ι ^ 2) * volume ((Ω : Set (Euc (Fin d))) \ K) by simp)).trans ?_
        rw [mul_comm]; exact (ENNReal.le_div_iff_mul_le (Or.inl hι2_pos.ne')
          (Or.inl ENNReal.ofReal_ne_top)).mp hKdiff.le
      calc ∫⁻ x in Ω, ‖g (φ j) x - gStar x‖ₑ ^ (2 : ℝ)
          ≤ (∫⁻ x in K, ‖g (φ j) x - gStar x‖ₑ ^ (2 : ℝ)) +
              ∫⁻ x in (Ω : Set (Euc (Fin d))) \ K, ‖g (φ j) x - gStar x‖ₑ ^ (2 : ℝ) := by
            conv_lhs => rw [(Set.union_sdiff_cancel hKΩ).symm]
            exact lintegral_union_le _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hpartK hpartDiff
        _ = ε := ENNReal.add_halves ε
  have hlp2_tend : Tendsto (fun j ↦ (hg_lp2 (φ j)).toLp (g (φ j))) atTop
      (𝓝 (hgStar_lp2.toLp gStar)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hrpow := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq_lim
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hrpow
    refine hrpow.congr fun j ↦ ?_
    rw [eDist_eq_eNorm_sub, Lp.eNorm_def, eLpNorm_congr_ae
      ((Lp.coeFn_sub _ _).trans (((hg_lp2 (φ j)).coeFn_toLp).sub hgStar_lp2.coeFn_toLp)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hg_meas (φ j)).sub hgStar_adm.aestronglyMeasurable)]
    simp
  have hfid_tend : Tendsto (fun j ↦ hybridTVDataFidelity Ω A f (g (φ j))) atTop
      (𝓝 (hybridTVDataFidelity Ω A f gStar)) := by
    simp_rw [hybridTVDataFidelity_eq_of_memLp A hf (hg_lp2 _),
      hybridTVDataFidelity_eq_of_memLp A hf hgStar_lp2]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_const_nhds.sub ((A.continuous.tendsto _).comp hlp2_tend)).norm).pow 2)
  have h1div : Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hRHS_tend : Tendsto (fun j ↦ I + ENNReal.ofReal (1 / ((φ j : ℝ) + 1))) atTop (𝓝 I) := by
    simpa using
      (tendsto_const_nhds (x := I)).add ((ENNReal.continuous_ofReal.tendsto 0).comp h1div)
  have hpair_le : ∀ p₂ p₁, IsCc2TestField Ω p₂ → (∀ x ∈ (Ω : Set _), ‖p₂ x‖ ≤ 1 - ω x) →
      IsCc1TestField Ω p₁ → (∀ x ∈ (Ω : Set _), ‖p₁ x‖ ≤ ω x) →
      hybridTVDataFidelity Ω A f gStar +
        ENNReal.ofReal lam * ENNReal.ofReal (∫ x in Ω, gStar x * matDiv2 p₂ x) +
        ENNReal.ofReal γ * ENNReal.ofReal (∫ x in Ω, gStar x * vecDivergence p₁ x) ≤ I := by
    intro p₂ p₁ hp₂ hp₂w hp₁ hp₁w
    have ht₂ := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_setIntegral_mul_of_locallyIntegrableOn
        (Eventually.of_forall fun j ↦ (hg_int (φ j)).locallyIntegrableOn)
        hgStar_int.locallyIntegrableOn hp₂.continuous_matDiv2
        hp₂.hasCompactSupport_matDiv2.1 hp₂.hasCompactSupport_matDiv2.2 hgStar_loc_lim)
    have ht₁ := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_setIntegral_mul_of_locallyIntegrableOn
        (Eventually.of_forall fun j ↦ (hg_int (φ j)).locallyIntegrableOn)
        hgStar_int.locallyIntegrableOn hp₁.continuous_vecDivergence
        hp₁.hasCompactSupport_vecDivergence.1 hp₁.hasCompactSupport_vecDivergence.2
        hgStar_loc_lim)
    refine le_of_tendsto_of_tendsto ((hfid_tend.add (ENNReal.Tendsto.const_mul ht₂
      (Or.inr ENNReal.ofReal_ne_top))).add (ENNReal.Tendsto.const_mul ht₁
      (Or.inr ENNReal.ofReal_ne_top))) hRHS_tend (Eventually.of_forall fun j ↦ ?_)
    have hgEn := hgE (φ j)
    dsimp only [E] at hgEn
    rw [hybridTVEnergy_def] at hgEn
    exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ofReal_setIntegral_le_weightedHessianVariationOn hp₂ hp₂w) zero_le))
      (mul_le_mul_of_nonneg_left (ofReal_setIntegral_le_weightedTotalVariationOn hp₁ hp₁w)
        zero_le)).trans hgEn
  have hp₁0 :
      IsCc1TestField Ω 0 ∧ ∀ x ∈ (Ω : Set _), ‖(0 : Euc (Fin d) → Euc (Fin d)) x‖ ≤ ω x :=
    ⟨isCc1TestField_iff.mpr ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      fun x hx ↦ by rw [Pi.zero_apply, norm_zero]; exact hc₁.le.trans (hω x hx).1⟩
  have hp₂0 : IsCc2TestField Ω 0 ∧
      ∀ x ∈ (Ω : Set _), ‖(0 : Euc (Fin d) → Euc (Fin d × Fin d)) x‖ ≤ 1 - ω x :=
    ⟨isCc2TestField_iff.mpr ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      fun x hx ↦ by
        rw [Pi.zero_apply, norm_zero]
        exact sub_nonneg.mpr ((hω x hx).2.trans hc₂.le)⟩
  have hstep1 : ∀ p₂, IsCc2TestField Ω p₂ → (∀ x ∈ (Ω : Set _), ‖p₂ x‖ ≤ 1 - ω x) →
      hybridTVDataFidelity Ω A f gStar +
        ENNReal.ofReal lam * ENNReal.ofReal (∫ x in Ω, gStar x * matDiv2 p₂ x) +
        ENNReal.ofReal γ * weightedTotalVariationOn volume Ω ω gStar ≤ I := fun p₂ hp₂ hp₂w ↦ by
    have hbase := by simpa [vecDivergence_def] using hpair_le p₂ 0 hp₂ hp₂w hp₁0.1 hp₁0.2
    rw [weightedTotalVariationOn_def, ENNReal.mul_iSup]
    refine add_iSup_le_of_forall hbase fun p₁ ↦ ?_
    rw [ENNReal.mul_iSup]; refine add_iSup_le_of_forall hbase fun hp₁ ↦ ?_
    rw [ENNReal.mul_iSup]
    exact add_iSup_le_of_forall hbase fun hp₁w ↦ hpair_le p₂ p₁ hp₂ hp₂w hp₁ hp₁w
  have hE_le : E gStar ≤ I := by
    have hbase := by simpa [matDiv2_def] using hstep1 0 hp₂0.1 hp₂0.2
    have hcomm : E gStar = (hybridTVDataFidelity Ω A f gStar +
        ENNReal.ofReal γ * weightedTotalVariationOn volume Ω ω gStar) +
        ENNReal.ofReal lam * weightedHessianVariationOn volume Ω (fun x ↦ 1 - ω x) gStar := by
      dsimp only [E]; rw [hybridTVEnergy_def]; ac_rfl
    rw [hcomm, weightedHessianVariationOn_def, ENNReal.mul_iSup]
    refine add_iSup_le_of_forall hbase fun p₂ ↦ ?_
    rw [ENNReal.mul_iSup]; refine add_iSup_le_of_forall hbase fun hp₂ ↦ ?_
    rw [ENNReal.mul_iSup]; refine add_iSup_le_of_forall hbase fun hp₂w ↦ ?_
    simpa only [add_right_comm] using hstep1 p₂ hp₂ hp₂w
  have hmin : IsMinOn E S gStar := fun _ hg ↦ hE_le.trans (biInf_le E hg)
  have hEgStar_lt :
      hybridTVDataFidelity Ω A f gStar +
        ENNReal.ofReal lam * weightedHessianVariationOn volume Ω (fun x ↦ 1 - ω x) gStar +
        ENNReal.ofReal γ * weightedTotalVariationOn volume Ω ω gStar < ⊤ := by
    simpa only [E, hybridTVEnergy_def] using hE_le.trans_lt hI_lt
  have hgStar_bv : TauCeti.MemBV volume Ω gStar := by
    refine TauCeti.memBV_iff.mpr ⟨hgStar_int, ?_⟩
    have hmul_lt : ENNReal.ofReal (γ * c₁) * TauCeti.totalVariationOn volume Ω gStar < ⊤ := by
      rw [ENNReal.ofReal_mul hγ.le, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (ofReal_mul_totalVariationOn_le_weighted hgStar_int.locallyIntegrableOn hc₁.le
          fun x hx ↦ (hω x hx).1) zero_le).trans_lt (le_add_self.trans_lt hEgStar_lt)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hγc₁] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hgStar_bv2 : MemBV2 volume Ω gStar := by
    refine memBV2_iff.mpr ⟨hgStar_int, ?_⟩
    have hlam_c₂ : ENNReal.ofReal (lam * (1 - c₂)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hlam (sub_pos.mpr hc₂))).ne'
    have hmul_lt : ENNReal.ofReal (lam * (1 - c₂)) * hessianVariationOn volume Ω gStar < ⊤ := by
      rw [ENNReal.ofReal_mul hlam.le, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (ofReal_mul_hessianVariationOn_le_weighted (sub_nonneg.mpr hc₂.le) fun x hx ↦
          sub_le_sub_left (hω x hx).2 1) zero_le).trans_lt
        ((le_add_of_nonneg_left zero_le).trans_lt ((ENNReal.add_lt_top.mp hEgStar_lt).1))
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hlam_c₂] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  exact ⟨gStar, hgStar_mem, hgStar_adm, hgStar_bv, hgStar_bv2, hgStar_top, hmin,
    (isMinOn_hybridTVEnergy_iff_forall_penalized_le A hf hι).mp ⟨hgStar_adm, hmin⟩⟩

/-- **Theorem 3.1 (Eq. `(3.9)`, lines 216–223 of `arXiv:1605.09116v1`)**: on any bounded open
domain $\Omega \subseteq \mathbb{R}^d$ (in particular any bounded connected planar
Lipschitz domain $\Omega \subseteq \mathbb{R}^2$), for any $f \in L^2(\Omega)$ (in particular
any $f \in BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$ via `memLp_two_of_memLp_top`),
continuous weight $\omega$ on $\overline{\Omega}$ taking values in $(0, 1)$, and $\iota \ge 0$,
$\lambda > 0$, $\gamma > 0$, Eqs. `(3.9)` and `(3.11)` admit a minimizer
$g^* \in BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$. -/
theorem exists_minimizer_hybridTVEnergy (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin d))))
    (A : DomainL2 Ω →L[ℝ] DomainL2 Ω) {f ω : Euc (Fin d) → ℝ} {lam γ ι : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d)))))
    (hι : 0 ≤ ι) (hlam : 0 < lam) (hγ : 0 < γ)
    (hω_cont : ContinuousOn ω (closure (Ω : Set (Euc (Fin d)))))
    (hω : ∀ x ∈ closure (Ω : Set (Euc (Fin d))), ω x ∈ Set.Ioo 0 1) :
    ∃ gStar : Euc (Fin d) → ℝ,
      (∀ x, gStar x ∈ Set.Icc 0 ι) ∧ IsBoxAdmissible Ω ι gStar ∧
      TauCeti.MemBV volume Ω gStar ∧ MemBV2 volume Ω gStar ∧
      MemLp gStar ⊤ (volume.restrict (Ω : Set (Euc (Fin d)))) ∧
      IsMinOn (hybridTVEnergy Ω A f ω lam γ) {g | IsBoxAdmissible Ω ι g} gStar ∧
      ∀ g, hybridTVPenalizedEnergy Ω A f ω lam γ ι gStar ≤
        hybridTVPenalizedEnergy Ω A f ω lam γ ι g := by
  by_cases hne : (Ω : Set (Euc (Fin d))).Nonempty
  · obtain ⟨x₁, hx₁, hmin_ω⟩ := hbdd.isCompact_closure.exists_isMinOn hne.closure hω_cont
    obtain ⟨x₂, hx₂, hmax_ω⟩ := hbdd.isCompact_closure.exists_isMaxOn hne.closure hω_cont
    exact exists_minimizer_hybridTVEnergy_of_bdd_weight hbdd A hf hι hlam hγ
      (hω x₁ hx₁).1 (hω x₂ hx₂).2 fun _ hx ↦
        ⟨hmin_ω (subset_closure hx), hmax_ω (subset_closure hx)⟩
  · push Not at hne
    exact exists_minimizer_hybridTVEnergy_of_bdd_weight hbdd A hf hι hlam hγ
      (c₁ := 1 / 3) (c₂ := 2 / 3) (by norm_num) (by norm_num) fun _ hx ↦ by simp [hne] at hx

/-- **Theorem 3.1 (Eq. `(3.9)`, lines 216–223 of `arXiv:1605.09116v1`) under $L^\infty(\Omega)$
data**: specialization of `exists_minimizer_hybridTVEnergy` to `f ∈ L^∞(Ω)`. -/
theorem exists_minimizer_hybridTVEnergy_of_memLp_top
    (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin d))))
    (A : DomainL2 Ω →L[ℝ] DomainL2 Ω) {f ω : Euc (Fin d) → ℝ} {lam γ ι : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ω : Set (Euc (Fin d)))))
    (hι : 0 ≤ ι) (hlam : 0 < lam) (hγ : 0 < γ)
    (hω_cont : ContinuousOn ω (closure (Ω : Set (Euc (Fin d)))))
    (hω : ∀ x ∈ closure (Ω : Set (Euc (Fin d))), ω x ∈ Set.Ioo 0 1) :
    ∃ gStar : Euc (Fin d) → ℝ,
      (∀ x, gStar x ∈ Set.Icc 0 ι) ∧ IsBoxAdmissible Ω ι gStar ∧
      TauCeti.MemBV volume Ω gStar ∧ MemBV2 volume Ω gStar ∧
      MemLp gStar ⊤ (volume.restrict (Ω : Set (Euc (Fin d)))) ∧
      IsMinOn (hybridTVEnergy Ω A f ω lam γ) {g | IsBoxAdmissible Ω ι g} gStar ∧
      ∀ g, hybridTVPenalizedEnergy Ω A f ω lam γ ι gStar ≤
        hybridTVPenalizedEnergy Ω A f ω lam γ ι g :=
  exists_minimizer_hybridTVEnergy hbdd A (memLp_two_of_memLp_top hbdd hf)
    hι hlam hγ hω_cont hω

/-- **Uniqueness up to a.e. equality under injective $\mathcal{A}$** (line 240 & Remark 3.1). -/
theorem minimizer_hybridTVEnergy_ae_eq_of_injective
    (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin d)))) {A : DomainL2 Ω →L[ℝ] DomainL2 Ω}
    (hA : Function.Injective A) {f ω g₁ g₂ : Euc (Fin d) → ℝ} {lam γ ι : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d))))) (hι : 0 ≤ ι)
    (hg₁ : IsBoxAdmissible Ω ι g₁) (hg₂ : IsBoxAdmissible Ω ι g₂)
    (hmin₁ : IsMinOn (hybridTVEnergy Ω A f ω lam γ) {g | IsBoxAdmissible Ω ι g} g₁)
    (hmin₂ : IsMinOn (hybridTVEnergy Ω A f ω lam γ) {g | IsBoxAdmissible Ω ι g} g₂) :
    g₁ =ᵐ[volume.restrict (Ω : Set (Euc (Fin d)))] g₂ := by
  have hE1_lt : hybridTVEnergy Ω A f ω lam γ g₁ < ⊤ :=
    (hmin₁ (IsBoxAdmissible.zero hι)).trans_lt (by
      simp [hybridTVEnergy_def, hybridTVDataFidelity_eq_of_memLp A hf MemLp.zero])
  have hE_eq : hybridTVEnergy Ω A f ω lam γ g₁ = hybridTVEnergy Ω A f ω lam γ g₂ :=
    le_antisymm (hmin₁ hg₂) (hmin₂ hg₁)
  have hE2_lt : hybridTVEnergy Ω A f ω lam γ g₂ < ⊤ := hE_eq ▸ hE1_lt
  have hg₁_lp2 := memLp_two_of_memLp_top hbdd hg₁.memLp_top
  have hg₂_lp2 := memLp_two_of_memLp_top hbdd hg₂.memLp_top
  have hg₁_int := integrableOn_of_memLp_top hbdd hg₁.memLp_top
  let gm : Euc (Fin d) → ℝ := (1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂
  have hgm_adm : IsBoxAdmissible Ω ι gm :=
    hg₁.convexCombo hg₂ (by norm_num) (by norm_num) (by norm_num)
  have hgm_lp2 := memLp_two_of_memLp_top hbdd hgm_adm.memLp_top
  let y := hf.toLp f; let x₁ := A (hg₁_lp2.toLp g₁); let x₂ := A (hg₂_lp2.toLp g₂)
  have htoLp_gm :
      hgm_lp2.toLp gm = (1 / 2 : ℝ) • hg₁_lp2.toLp g₁ + (1 / 2 : ℝ) • hg₂_lp2.toLp g₂ := by
    rw [Lp.ext_iff]
    exact hgm_lp2.coeFn_toLp.trans (Filter.EventuallyEq.symm ((Lp.coeFn_add _ _).trans
      (((Lp.coeFn_smul _ _).trans (hg₁_lp2.coeFn_toLp.const_smul (1 / 2 : ℝ))).add
        ((Lp.coeFn_smul _ _).trans (hg₂_lp2.coeFn_toLp.const_smul (1 / 2 : ℝ))))))
  have hpar : ‖y - A (hgm_lp2.toLp gm)‖ ^ 2 =
      (1 / 2) * ‖y - x₁‖ ^ 2 + (1 / 2) * ‖y - x₂‖ ^ 2 - (1 / 4) * ‖x₁ - x₂‖ ^ 2 := by
    have hmid : y - A (hgm_lp2.toLp gm) = (1 / 2 : ℝ) • ((y - x₁) + (y - x₂)) := by
      rw [htoLp_gm, map_add, map_smul, map_smul]
      change y - ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = _
      conv_lhs => rw [show y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y by rw [← add_smul]; norm_num]
      module
    have hp := parallelogram_law_with_norm ℝ (y - x₁) (y - x₂)
    rw [show (y - x₁) - (y - x₂) = -(x₁ - x₂) by abel, norm_neg] at hp
    rw [hmid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]; linarith
  let R := fun u ↦ ENNReal.ofReal lam * weightedHessianVariationOn volume Ω (fun x ↦ 1 - ω x) u +
    ENNReal.ofReal γ * weightedTotalVariationOn volume Ω ω u
  have hR_gm : R gm ≤ ENNReal.ofReal (1 / 2) * R g₁ + ENNReal.ofReal (1 / 2) * R g₂ := by
    have hh_le :=
      (weightedHessianVariationOn_add_le (w := fun x ↦ 1 - ω x) (v := (1 / 2 : ℝ) • g₂)
      (hg₁_int.locallyIntegrableOn.smul (1 / 2 : ℝ))).trans_eq (by
        rw [weightedHessianVariationOn_smul_of_nonneg _ _ (by norm_num),
          weightedHessianVariationOn_smul_of_nonneg _ _ (by norm_num)])
    have ht_le := (weightedTotalVariationOn_add_le (w := ω) (v := (1 / 2 : ℝ) • g₂)
      (hg₁_int.locallyIntegrableOn.smul (1 / 2 : ℝ))).trans_eq (by
        rw [weightedTotalVariationOn_smul_of_nonneg _ _ (by norm_num),
          weightedTotalVariationOn_smul_of_nonneg _ _ (by norm_num)])
    refine (add_le_add (mul_le_mul_of_nonneg_left hh_le zero_le)
      (mul_le_mul_of_nonneg_left ht_le zero_le)).trans_eq ?_
    dsimp only [R]; ring
  have hR1_ne : R g₁ ≠ ⊤ := ((show R g₁ ≤ hybridTVEnergy Ω A f ω lam γ g₁ by
    rw [hybridTVEnergy_def, add_assoc]; exact le_add_self).trans_lt hE1_lt).ne
  have hR2_ne : R g₂ ≠ ⊤ := ((show R g₂ ≤ hybridTVEnergy Ω A f ω lam γ g₂ by
    rw [hybridTVEnergy_def, add_assoc]; exact le_add_self).trans_lt hE2_lt).ne
  have hR_rhs_ne : ENNReal.ofReal (1 / 2) * R g₁ + ENNReal.ofReal (1 / 2) * R g₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR1_ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR2_ne⟩
  have hRgm_ne : R gm ≠ ⊤ := (hR_gm.trans_lt hR_rhs_ne.lt_top).ne
  have hR_toReal : (R gm).toReal ≤ (1 / 2) * (R g₁).toReal + (1 / 2) * (R g₂).toReal := by
    have hm := ENNReal.toReal_mono hR_rhs_ne hR_gm
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR1_ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR2_ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
  have htoReal_E : ∀ {g} (hg : MemLp g 2 (volume.restrict (Ω : Set _))),
      R g ≠ ⊤ →
      (hybridTVEnergy Ω A f ω lam γ g).toReal = ‖y - A (hg.toLp g)‖ ^ 2 + (R g).toReal :=
    fun hg hRg ↦ by
      rw [hybridTVEnergy_def, hybridTVDataFidelity_eq_of_memLp A hf hg, add_assoc,
        ENNReal.toReal_add ENNReal.ofReal_ne_top hRg, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hmin_toReal : (hybridTVEnergy Ω A f ω lam γ g₁).toReal ≤
      (hybridTVEnergy Ω A f ω lam γ gm).toReal :=
    ENNReal.toReal_mono (by
      rw [hybridTVEnergy_def, hybridTVDataFidelity_eq_of_memLp A hf hgm_lp2, add_assoc]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hRgm_ne⟩) (hmin₁ hgm_adm)
  have hE12_toReal := congrArg ENNReal.toReal hE_eq
  rw [htoReal_E hg₁_lp2 hR1_ne] at hmin_toReal hE12_toReal
  rw [htoReal_E hg₂_lp2 hR2_ne] at hE12_toReal
  rw [htoReal_E hgm_lp2 hRgm_ne, hpar] at hmin_toReal
  have hx_eq : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  exact hg₁_lp2.coeFn_toLp.symm.trans ((hA hx_eq) ▸ hg₂_lp2.coeFn_toLp)

end ExistenceAndUniqueness

/-! ### Concrete Joint Non-Vacuity on the Planar Lipschitz Unit Disc -/

section UnitDiscWitness

private noncomputable def prodRealEquivFin2 : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] Euc (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.fst, p.snd]
  invFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]

/-- The open planar unit disc `unitDisc2D` has Lipschitz boundary (`Set.IsLipschitzDomain ℝ`). -/
theorem isLipschitzDomain_unitDisc2D : (unitDisc2D : Set (Euc (Fin 2))).IsLipschitzDomain ℝ := by
  have himg := (TauCeti.isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × ℝ)) zero_lt_one
    (L := 1) zero_lt_one).isLipschitzDomain.image prodRealEquivFin2.toAffineIsometryEquiv
  have heq : prodRealEquivFin2.toAffineIsometryEquiv '' Metric.ball (0 : WithLp 2 (ℝ × ℝ)) 1 =
      (unitDisc2D : Set (Euc (Fin 2))) := by
    ext x; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, coe_unitDisc2D]
    exact ⟨fun ⟨_, hp, hpx⟩ ↦ by rw [← hpx]; simpa using hp,
      fun hx ↦ ⟨prodRealEquivFin2.symm x, by simpa using hx,
        prodRealEquivFin2.apply_symm_apply x⟩⟩
  rwa [heq] at himg

/-- Concrete non-constant affine test image $f(x) = \frac{1}{2} + \frac{1}{4} x_0$ on `ℝ²`. -/
noncomputable def unitDiscAffineData (x : Euc (Fin 2)) : ℝ := (1 / 2 : ℝ) + (1 / 4) * x 0

/-- **Joint non-vacuity of Theorem 3.1 on the planar unit disc**: `unitDisc2D` is a bounded,
connected, open planar Lipschitz domain, `unitDiscAffineData` is nonconstant and lies in
$BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$, and Eq. `(3.9)` admits an a.e.-unique
minimizer $g^* \in BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$ for $\mathcal{A} = I$,
$\omega \equiv \frac{1}{2}$, and $\iota = \lambda = \gamma = 1$. -/
theorem exists_unitDisc2D_hybridTV_minimizer :
    Bornology.IsBounded (unitDisc2D : Set (Euc (Fin 2))) ∧
    IsConnected (unitDisc2D : Set (Euc (Fin 2))) ∧
    (unitDisc2D : Set (Euc (Fin 2))).IsLipschitzDomain ℝ ∧
    (∃ x ∈ (unitDisc2D : Set _), ∃ y ∈ (unitDisc2D : Set _),
      unitDiscAffineData x ≠ unitDiscAffineData y) ∧
    TauCeti.MemBV volume unitDisc2D unitDiscAffineData ∧
    MemBV2 volume unitDisc2D unitDiscAffineData ∧
    MemLp unitDiscAffineData ⊤ (volume.restrict (unitDisc2D : Set _)) ∧
    ∃ gStar : Euc (Fin 2) → ℝ,
      IsBoxAdmissible unitDisc2D 1 gStar ∧
      TauCeti.MemBV volume unitDisc2D gStar ∧ MemBV2 volume unitDisc2D gStar ∧
      MemLp gStar ⊤ (volume.restrict (unitDisc2D : Set _)) ∧
      IsMinOn (hybridTVEnergy unitDisc2D (ContinuousLinearMap.id ℝ _)
        unitDiscAffineData (fun _ ↦ 1 / 2) 1 1) {g | IsBoxAdmissible unitDisc2D 1 g} gStar ∧
      (∀ g, IsBoxAdmissible unitDisc2D 1 g →
        IsMinOn (hybridTVEnergy unitDisc2D (ContinuousLinearMap.id ℝ _)
          unitDiscAffineData (fun _ ↦ 1 / 2) 1 1) {h | IsBoxAdmissible unitDisc2D 1 h} g →
        g =ᵐ[volume.restrict (unitDisc2D : Set _)] gStar) := by
  have hbdd : Bornology.IsBounded (unitDisc2D : Set (Euc (Fin 2))) := by
    rw [coe_unitDisc2D]; exact Metric.isBounded_ball
  have hconn : IsConnected (unitDisc2D : Set (Euc (Fin 2))) := by
    rw [coe_unitDisc2D]; exact ⟨⟨0, by simp⟩, (convex_ball 0 1).isPreconnected⟩
  have hnonconst : ∃ x ∈ (unitDisc2D : Set _), ∃ y ∈ (unitDisc2D : Set _),
      unitDiscAffineData x ≠ unitDiscAffineData y :=
    ⟨0, by simp [coe_unitDisc2D], EuclideanSpace.single 0 (1 / 2),
      by simp [coe_unitDisc2D, EuclideanSpace.single]; norm_num,
      by simp [unitDiscAffineData, EuclideanSpace.single]⟩
  have hlip : LipschitzWith ⟨1 / 4, by norm_num⟩ unitDiscAffineData :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hd :
          dist (unitDiscAffineData x) (unitDiscAffineData y) = (1 / 4 : ℝ) * |x 0 - y 0| := by
        simp only [unitDiscAffineData, Real.dist_eq]
        rw [show (1 / 2 + 1 / 4 * x 0) - (1 / 2 + 1 / 4 * y 0) = (1 / 4) * (x 0 - y 0) by ring,
          abs_mul, abs_of_pos (by norm_num)]
      exact hd ▸ mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0) (by norm_num)
  have hf_top : MemLp unitDiscAffineData ⊤ (volume.restrict (unitDisc2D : Set _)) := by
    refine memLp_top_of_bound hlip.continuous.aestronglyMeasurable 1
      ((ae_restrict_mem unitDisc2D.isOpen.measurableSet).mono fun x hx ↦ ?_)
    have hnorm : ‖x‖ < 1 := by simpa [coe_unitDisc2D] using hx
    obtain ⟨_, _⟩ := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hnorm.le)
    rw [Real.norm_eq_abs, unitDiscAffineData, abs_le]; constructor <;> linarith
  have hf_int := integrableOn_of_memLp_top hbdd hf_top
  have hf_bv : TauCeti.MemBV volume unitDisc2D unitDiscAffineData := by
    refine TauCeti.memBV_iff.mpr ⟨hf_int, ?_⟩
    rw [hlip.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    refine ((lintegral_mono fun x ↦ show _ ≤ ENNReal.ofReal (1 / 4) by
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hlip)).trans_eq
      (show ∫⁻ _ in (unitDisc2D : Set (Euc (Fin 2))), ENNReal.ofReal (1 / 4) =
        ENNReal.ofReal (1 / 4) * volume (unitDisc2D : Set (Euc (Fin 2))) by simp)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbdd.measure_lt_top (μ := volume)))
  have hf_bv2 : MemBV2 volume unitDisc2D unitDiscAffineData := by
    refine memBV2_iff.mpr ⟨hf_int, ?_⟩
    have haff : unitDiscAffineData =
        fun x ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ), x⟫_ℝ + 1 / 2 := by
      ext x
      simp [unitDiscAffineData, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.single]
      ring
    rw [haff, hessianVariationOn_affine]; exact ENNReal.zero_lt_top
  have hf_lp2 := memLp_two_of_memLp_top hbdd hf_top
  obtain ⟨gStar, _, hgStar_adm, hgStar_bv, hgStar_bv2, hgStar_top, hmin, _⟩ :=
    exists_minimizer_hybridTVEnergy_of_memLp_top (ω := fun _ ↦ (1 / 2 : ℝ)) hbdd
      (ContinuousLinearMap.id ℝ _) hf_top zero_le_one zero_lt_one zero_lt_one continuousOn_const
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
  exact ⟨hbdd, hconn, isLipschitzDomain_unitDisc2D, hnonconst, hf_bv, hf_bv2, hf_top,
    gStar, hgStar_adm, hgStar_bv, hgStar_bv2, hgStar_top, hmin, fun _ hg hg_min ↦
      minimizer_hybridTVEnergy_ae_eq_of_injective hbdd Function.injective_id hf_lp2
        zero_le_one hg hgStar_adm hg_min hmin⟩

end UnitDiscWitness

end Papers.arxiv_1605_09116
