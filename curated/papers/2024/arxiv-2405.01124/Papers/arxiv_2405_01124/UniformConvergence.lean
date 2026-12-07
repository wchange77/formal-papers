module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Waida, Kimihiro Yamazaki, Atsushi
   Tokuhisa, Mutsuyo Wada, Yuichiro Wada, "Investigating Self-Supervised Image Denoising with
   Denaturation", arXiv:2405.01124 (v1), https://arxiv.org/abs/2405.01124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01124.Defs
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Rademacher Loss Decomposition and U-Statistic Uniform Convergence

Formalizes the squared-loss envelope, Rademacher loss decomposition, PAC generalization, and
two-stage U-statistic concentration from Waida et al. (`arXiv:2405.01124v1`, CC BY 4.0) under
standard Lean axioms.

## Main declarations
- `rademacher_loss_decomposition`, `conditionalLossRademacher_le`: loss Rademacher decompositions.
- `measureReal_empiricalSupExcess_le_two_mul_rad_add_ge`: PAC Rademacher bound on `[0, B]`.
- `uniform_convergence_u_statistics_of_radius`, `uniform_convergence_u_statistics`: U-statistic
  concentration bounds.

## Source correspondence
- Appendix A.3 (`lem:uniform convergence for u-statistics`, `eq:stat bound eq 1`--`4`):
  `conditionalLossRademacher`, `uniform_convergence_u_statistics_of_radius`,
  `uniform_convergence_u_statistics`.
- Appendix A.2 (`eq:proof theorem 1 eq 7`--`7.2`): `rademacher_loss_decomposition`,
  `conditionalLossRademacher_le`.

## Formalization notes
- Equation (18) (`eq:proof theorem 1 eq 7.2`) and the uniform loss envelope $B$ require the
  ambient $\sqrt{d}$ factor ($L\sqrt{d(B_1^2+1)}$, `sharpUniformLossRadius`, witnessed by
  `counterexample_lem1_missing_cross_term` in `CoveringAndRademacher.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_01124

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

private lemma abs_coord_le_of_mem_lipschitzModelClass {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} (hf : f ∈ lipschitzModelClass d L)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ EuclideanSpace.unitCube d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin d) : |f u t k| ≤ L * √(‖u‖ ^ 2 + t ^ 2) := by
  rw [lipschitzModelClass_def] at hf
  simpa [hf.1] using
    hf.2 k u hu 0 (EuclideanSpace.zero_mem_unitCube d) t ht 0 ⟨le_rfl, zero_le_one⟩

/-- Every $f \in \mathcal{F}$ satisfies $\|f(\bm{u}, t)\|_2 \le L \sqrt{d (B_1^2 + 1)}$. -/
theorem norm_apply_le_of_mem_lipschitzModelClass {d : ℕ} {L B₁ : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} (hf : f ∈ lipschitzModelClass d L)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ EuclideanSpace.unitCube d) (hu_norm : ‖u‖ ≤ B₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖f u t‖ ≤ L * √((d : ℝ) * (B₁ ^ 2 + 1)) := by
  have hu_sq : ‖u‖ ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_norm 2
  have hcoord : ∀ k : Fin d, ‖f u t k‖ ^ 2 ≤ L ^ 2 * (B₁ ^ 2 + 1) := fun k ↦ by
    have hk := (abs_coord_le_of_mem_lipschitzModelClass hf hu ht k).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add hu_sq (by nlinarith [ht.1, ht.2] : t ^ 2 ≤ 1))) hL)
    rw [Real.norm_eq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hk 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)])
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin d, ‖f u t k‖ ^ 2 ≤ L ^ 2 * ((d : ℝ) * (B₁ ^ 2 + 1)) :=
    (Finset.sum_le_sum fun k _ ↦ hcoord k).trans_eq (by simp; ring)
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL])

/-- Uniform squared-loss envelope $\|f(\bm{u}, t) - \bm{v}\|_2^2 \le (L\sqrt{d(B_1^2+1)}+B_2)^2$. -/
theorem norm_sub_sq_le_of_mem_lipschitzModelClass {d : ℕ} {L B₁ B₂ : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} (hf : f ∈ lipschitzModelClass d L)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ EuclideanSpace.unitCube d) (hu_norm : ‖u‖ ≤ B₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ B₂) :
    ‖f u t - v‖ ^ 2 ≤ (L * √((d : ℝ) * (B₁ ^ 2 + 1)) + B₂) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (norm_apply_le_of_mem_lipschitzModelClass hL hf hu hu_norm ht) hv)) 2

private lemma empRad_fin_eq {α : Type*} {N : ℕ} (ℱ : Set (α → ℝ)) (x : Fin N → α) :
    empiricalRademacherComplexity ℱ x = 𝔼 ε : Fin N → ℤˣ, sSup ((fun g : α → ℝ ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * g (x i)) '' ℱ) := by
  have hu : @Finset.univ (Fin N → ℤˣ) (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ)
      (Classical.decEq (Fin N)) _ _) = Finset.univ := by ext; simp
  simp only [empiricalRademacherComplexity_def, Fintype.card_fin]; rw [hu]
private lemma abs_clamp_sq_sub_le {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    |(max 0 (min R a)) ^ 2 - (max 0 (min R b)) ^ 2| ≤ 2 * R * |a - b| := by
  have hmin : ∀ x y : ℝ, min R x - min R y ≤ |x - y| := fun x y ↦ sub_le_comm.mp
    (le_min ((sub_le_self _ (abs_nonneg _)).trans (min_le_left R x))
      (by linarith [min_le_right R x, le_abs_self (x - y)]))
  have hmax : ∀ x y : ℝ, max 0 x - max 0 y ≤ |x - y| := fun x y ↦ sub_le_iff_le_add.mpr
    (max_le ((le_max_left 0 y).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (by linarith [le_max_right 0 y, le_abs_self (x - y)]))
  have hcl : |max 0 (min R a) - max 0 (min R b)| ≤ |a - b| :=
    (abs_sub_le_iff.mpr ⟨hmax _ _, (abs_sub_comm (min R a) (min R b)) ▸ hmax _ _⟩).trans
      (abs_sub_le_iff.mpr ⟨hmin a b, (abs_sub_comm a b) ▸ hmin b a⟩)
  set ua := max 0 (min R a); set ub := max 0 (min R b)
  calc |ua ^ 2 - ub ^ 2| = |ua + ub| * |ua - ub| := by rw [← abs_mul]; ring_nf
    _ ≤ (2 * R) * |a - b| := mul_le_mul (by
          rw [abs_of_nonneg (add_nonneg (le_max_left 0 _) (le_max_left 0 _))]
          linarith [max_le hR (min_le_left R a), max_le hR (min_le_left R b)])
        hcl (abs_nonneg _) (by positivity)
private lemma expect_rademacher_const_zero {N : ℕ} (w : Fin N → ℝ) :
    (𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * w i) = 0 := by
  have h : (𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * w i) =
      -𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * w i := by
    rw [← Finset.expect_neg_distrib]; exact Fintype.expect_equiv (Equiv.neg (Fin N → ℤˣ)) _ _
      fun _ ↦ by simp [Finset.sum_neg_distrib, mul_neg]
  linarith
private lemma bddAbove_rad_of_coord_bdd {N : ℕ} {α : Type*} {S : Set α} (B : Fin N → ℝ)
    (q : α → Fin N → ℝ) (hq : ∀ f ∈ S, ∀ i, |q f i| ≤ B i) (ε : Fin N → ℤˣ) :
    BddAbove ((fun f ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * q f i) '' S) := by
  refine ⟨(N : ℝ)⁻¹ * ∑ i, B i, ?_⟩; rintro _ ⟨f, hf, rfl⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hq f hf i]
private lemma empRad_loss_decomp_of_map {ι α : Type*} {d N : ℕ} {S : Set ι} (hS : S.Nonempty)
    (F : ι → α → EuclideanSpace ℝ (Fin d)) (w : α → EuclideanSpace ℝ (Fin d)) (x : Fin N → α)
    {R : ℝ} (hR : 0 ≤ R) (hF : ∀ f ∈ S, ∀ i, ‖F f (x i)‖ ≤ R) :
    empiricalRademacherComplexity {g : α → ℝ | ∃ f ∈ S, g = fun a ↦ ‖F f a - w a‖ ^ 2} x ≤
      2 * R * empiricalRademacherComplexity {g : α → ℝ | ∃ f ∈ S, g = fun a ↦ ‖F f a‖} x +
      2 * empiricalRademacherComplexity
        {g : α → ℝ | ∃ f ∈ S, g = fun a ↦ inner ℝ (F f a) (w a)} x := by
  let q_sq (ε : Fin N → ℤˣ) (f : ι) := (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * ‖F f (x i) - w (x i)‖ ^ 2
  let q_nsq (ε : Fin N → ℤˣ) (f : ι) := (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * ‖F f (x i)‖ ^ 2
  let q_in (ε : Fin N → ℤˣ) (f : ι) :=
    (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * inner ℝ (F f (x i)) (w (x i))
  let q_w (ε : Fin N → ℤˣ) : ℝ := (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * ‖w (x i)‖ ^ 2
  have himg : ∀ (Φ : ι → α → ℝ) (ε : Fin N → ℤˣ),
      ((fun g : α → ℝ ↦ (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)) '' {g | ∃ f ∈ S, g = Φ f}) =
      (fun f ↦ (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * Φ f (x i)) '' S := fun Φ ε ↦ by
    ext r; simp only [mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hr⟩ ↦ ⟨f, hf, hr⟩, fun ⟨f, hf, hr⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, hr⟩⟩
  have hbdd_nsq := bddAbove_rad_of_coord_bdd (S := S) (fun _ ↦ R ^ 2) (fun f i ↦ ‖F f (x i)‖ ^ 2)
    fun f hf i ↦ (abs_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hF f hf i) 2)
  have hbdd_in := bddAbove_rad_of_coord_bdd (S := S) (fun i ↦ R * ‖w (x i)‖)
    (fun f i ↦ inner ℝ (F f (x i)) (w (x i))) fun f hf i ↦
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF f hf i) (norm_nonneg _))
  have hpt : ∀ ε, sSup (q_sq ε '' S) ≤
      sSup (q_nsq ε '' S) + 2 * sSup (q_in (-ε) '' S) + q_w ε := fun ε ↦ by
    refine csSup_le (hS.image _) ?_; rintro _ ⟨f, hf, rfl⟩
    have hterm : ∀ i : Fin N, ((ε i : ℤ) : ℝ) * ‖F f (x i) - w (x i)‖ ^ 2 =
        ((ε i : ℤ) : ℝ) * ‖F f (x i)‖ ^ 2 + 2 * ((((-ε) i : ℤ) : ℝ) * inner ℝ (F f (x i)) (w (x i)))
          + ((ε i : ℤ) : ℝ) * ‖w (x i)‖ ^ 2 := fun i ↦ by
      rw [norm_sub_sq_real, Pi.neg_apply, Units.val_neg, Int.cast_neg]; ring
    have hexp : q_sq ε f = q_nsq ε f + 2 * q_in (-ε) f + q_w ε := by
      dsimp only [q_sq, q_nsq, q_in, q_w]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hexp]; linarith [le_csSup (hbdd_nsq ε) (mem_image_of_mem _ hf),
      le_csSup (hbdd_in (-ε)) (mem_image_of_mem _ hf)]
  let φ : ℝ → ℝ := fun r ↦ (max 0 (min R r)) ^ 2
  set 𝒢_norm : Set (α → ℝ) := {g | ∃ f ∈ S, g = fun a ↦ ‖F f a‖}
  have hphi : ∀ ε : Fin N → ℤˣ, q_nsq ε '' S = (fun g : α → ℝ ↦
      (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)) '' ((fun g a ↦ φ (g a)) '' 𝒢_norm) := fun ε ↦ by
    ext r; simp only [mem_image, Set.mem_ofPred_eq, 𝒢_norm, φ, q_nsq]
    have hsum : ∀ {f}, f ∈ S → (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (max 0 (min R ‖F f (x i)‖)) ^ 2 =
        (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * ‖F f (x i)‖ ^ 2 := fun hf ↦ congrArg ((N : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [min_eq_right (hF _ hf i), max_eq_right (norm_nonneg _)])
    exact ⟨fun ⟨f, hf, hr⟩ ↦ ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, (hsum hf).trans hr⟩,
      fun ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hr⟩ ↦ ⟨f, hf, (hsum hf).symm.trans hr⟩⟩
  have hstep1 : empiricalRademacherComplexity {g : α → ℝ | ∃ f ∈ S, g = fun a ↦ ‖F f a - w a‖ ^ 2} x
      ≤ empiricalRademacherComplexity ((fun g a ↦ φ (g a)) '' 𝒢_norm) x +
        2 * empiricalRademacherComplexity
          {g : α → ℝ | ∃ f ∈ S, g = fun a ↦ inner ℝ (F f a) (w a)} x := by
    rw [empRad_fin_eq, empRad_fin_eq, empRad_fin_eq]
    have hexp : (𝔼 ε : Fin N → ℤˣ, sSup ((fun g : α → ℝ ↦ (N : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) *
          g (x i)) '' {g | ∃ f ∈ S, g = fun a ↦ ‖F f a - w a‖ ^ 2})) ≤
        𝔼 ε : Fin N → ℤˣ, (sSup (q_nsq ε '' S) + 2 * sSup (q_in (-ε) '' S) + q_w ε) :=
      Finset.expect_le_expect fun ε _ ↦ by rw [himg _ ε]; exact hpt ε
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
      expect_rademacher_const_zero, add_zero, show (𝔼 ε : Fin N → ℤˣ, sSup (q_in (-ε) '' S)) =
        𝔼 ε : Fin N → ℤˣ, sSup (q_in ε '' S) from Fintype.expect_equiv
        (Equiv.neg (Fin N → ℤˣ)) _ _ fun _ ↦ rfl] at hexp
    exact le_of_le_of_eq hexp (congrArg₂ (· + ·)
      (Finset.univ.expect_congr rfl fun ε _ ↦ congrArg sSup (hphi ε))
      (congrArg (2 * ·) (Finset.univ.expect_congr rfl fun ε _ ↦
        congrArg sSup (himg (fun f a ↦ inner ℝ (F f a) (w a)) ε).symm)))
  have hcontr : empiricalRademacherComplexity ((fun g a ↦ φ (g a)) '' 𝒢_norm) x ≤
      (2 * R) * empiricalRademacherComplexity 𝒢_norm x :=
    empiricalRademacherComplexity_comp_lipschitz_le ⟨R, by
      rintro _ ⟨f, hf, rfl⟩ i; rw [abs_of_nonneg (norm_nonneg _)]; exact hF f hf i⟩
      (by positivity) φ (abs_clamp_sq_sub_le hR)
  exact hstep1.trans (add_le_add hcontr le_rfl)

/-- Empirical Rademacher complexity decomposition of the squared denoising loss into model-norm
and inner-product classes. -/
theorem rademacher_loss_decomposition {d N : ℕ} {L B₁ : ℝ} (hL : 0 ≤ L)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ EuclideanSpace.unitCube d) (hu₀_norm : ‖u₀‖ ≤ B₁)
    {τ : Fin N → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalRademacherComplexity {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ f ∈ lipschitzModelClass d L, g = fun p ↦ ‖f u₀ p.1 - p.2‖ ^ 2} (fun i ↦ (τ i, v i)) ≤
      2 * (L * √((d : ℝ) * (B₁ ^ 2 + 1))) * empiricalRademacherComplexity
        {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ |
          ∃ f ∈ lipschitzModelClass d L, g = fun p ↦ ‖f u₀ p.1‖} (fun i ↦ (τ i, v i)) +
      2 * empiricalRademacherComplexity {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ |
          ∃ f ∈ lipschitzModelClass d L, g = fun p ↦ inner ℝ (f u₀ p.1) p.2} (fun i ↦ (τ i, v i)) :=
  empRad_loss_decomp_of_map ⟨0, zero_mem_lipschitzModelClass hL⟩
    (fun f (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ f u₀ p.1) Prod.snd (fun i ↦ (τ i, v i))
    (mul_nonneg hL (Real.sqrt_nonneg _)) fun _ hf i ↦
      norm_apply_le_of_mem_lipschitzModelClass hL hf hu₀ hu₀_norm (hτ i)

private instance instCompactSpaceUnitCube (d : ℕ) :
    CompactSpace ↥(EuclideanSpace.unitCube d) :=
  isCompact_iff_compactSpace.mp (EuclideanSpace.isCompact_unitCube d)
private def restrictLipschitzModel {d : ℕ} {L : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (hf : f ∈ lipschitzModelClass d L)
    : C(↥(EuclideanSpace.unitCube d) × ↥(Icc (0 : ℝ) 1), EuclideanSpace ℝ (Fin d)) where
  toFun p := f p.1.1 p.2.1
  continuous_toFun := by
    rw [lipschitzModelClass_def] at hf; obtain ⟨_, hlip⟩ := hf
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun k ↦ Metric.continuous_iff.mpr fun p ε hε ↦ ?_)
    let M : ℝ := max L 0 + 1; have hM_pos : 0 < M := by positivity
    refine ⟨ε / (2 * M), div_pos hε (by positivity), fun q hqp ↦ ?_⟩
    have hdu : ‖q.1.1 - p.1.1‖ ≤ dist q p :=
      (Subtype.dist_eq q.1 p.1).symm.trans_le (le_max_left _ _)
    have hdt : |q.2.1 - p.2.1| ≤ dist q p := (Real.dist_eq q.2.1 p.2.1).symm.trans_le
      ((Subtype.dist_eq q.2 p.2).symm.trans_le (le_max_right _ _))
    have hrad : √(‖q.1.1 - p.1.1‖ ^ 2 + |q.2.1 - p.2.1| ^ 2) ≤ 2 * dist q p :=
      (Real.sqrt_le_sqrt (by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdu 2,
          pow_le_pow_left₀ (abs_nonneg _) hdt 2, sq_nonneg (dist q p)])).trans_eq
        (Real.sqrt_sq (mul_nonneg zero_le_two dist_nonneg))
    rw [Real.dist_eq]
    calc |f q.1.1 q.2.1 k - f p.1.1 p.2.1 k|
        ≤ L * √(‖q.1.1 - p.1.1‖ ^ 2 + |q.2.1 - p.2.1| ^ 2) :=
          hlip k q.1.1 q.1.2 p.1.1 p.1.2 q.2.1 q.2.2 p.2.1 p.2.2
      _ ≤ M * (2 * dist q p) := (mul_le_mul_of_nonneg_right (le_max_left L 0)
            (Real.sqrt_nonneg _)).trans ((mul_le_mul_of_nonneg_left hrad (le_max_right L 0)).trans
            (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity)))
      _ < M * (2 * (ε / (2 * M))) := by gcongr
      _ = ε := by have := hM_pos.ne'; field_simp
private lemma measurable_eval_of_mem_lipschitzModelClass {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ lipschitzModelClass d L) {u : Ω → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu : ∀ ω, u ω ∈ EuclideanSpace.unitCube d) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ : ∀ ω, τ ω ∈ Icc (0 : ℝ) 1) : Measurable (fun ω ↦ f (u ω) (τ ω)) := by
  have hu' : Measurable (fun ω ↦ (⟨u ω, hu ω⟩ : ↥(EuclideanSpace.unitCube d))) :=
    hu_meas.subtype_mk
  have hτ' : Measurable (fun ω ↦ (⟨τ ω, hτ ω⟩ : ↥(Icc (0 : ℝ) 1))) := hτ_meas.subtype_mk
  exact (restrictLipschitzModel f hf).continuous.measurable.comp (hu'.prodMk hτ')
private lemma exists_countable_dense_lipschitzModelClass (d : ℕ) (L : ℝ) :
    ∃ ℱ₀ ⊆ lipschitzModelClass d L, ℱ₀.Countable ∧ ∀ f ∈ lipschitzModelClass d L,
      ∃ u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d), (∀ k, u k ∈ ℱ₀) ∧
        ∀ u₀ ∈ EuclideanSpace.unitCube d, ∀ t ∈ Icc (0 : ℝ) 1,
          Tendsto (fun k ↦ u k u₀ t) atTop (𝓝 (f u₀ t)) := by
  let res : ↥(lipschitzModelClass d L) →
    C(↥(EuclideanSpace.unitCube d) × ↥(Icc (0 : ℝ) 1), EuclideanSpace ℝ (Fin d)) :=
    fun f ↦ restrictLipschitzModel f.1 f.2
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (range res)
  choose lift hlift using fun s : D ↦ s.1.2; have : Countable D := hD_cnt.to_subtype
  refine ⟨range fun s : D ↦ (lift s).1, fun _ ⟨s, hs⟩ ↦ hs ▸ (lift s).2, countable_range _,
    fun f hf ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_tend⟩ :=
    mem_closure_iff_seq_limit.mp (hD_dense ⟨res ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩⟩)
  let w : ℕ → D := fun k ↦ ⟨v k, hv_mem k⟩
  refine ⟨fun k ↦ (lift (w k)).1, fun k ↦ ⟨w k, rfl⟩, fun u₀ hu₀ t ht ↦
    ((continuous_eval_const (⟨u₀, hu₀⟩, ⟨t, ht⟩)).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hv_tend)).congr fun k ↦ ?_⟩
  dsimp only [Function.comp_apply]; rw [(hlift (w k)).symm]; rfl
private lemma hasCountablePointwiseDense_of_lipschitz_postcomp {Ω_τ : Type*} {d : ℕ} (L : ℝ)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ EuclideanSpace.unitCube d) {τ : Ω_τ → ℝ}
    (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) (Ψ : Ω_τ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hΨ : ∀ ω₂, Continuous (Ψ ω₂)) : HasCountablePointwiseDense
      {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ Ψ ω₂ (f u₀ (τ ω₂))} := by
  let S := range fun f : ↥(lipschitzModelClass d L) ↦ restrictLipschitzModel f.1 f.2
  let Φ : C(↥(EuclideanSpace.unitCube d) × ↥(Icc (0 : ℝ) 1), EuclideanSpace ℝ (Fin d)) →
      Ω_τ → ℝ :=
    fun θ ω₂ ↦ Ψ ω₂ (θ (⟨u₀, hu₀⟩, ⟨τ ω₂, hτ ω₂⟩))
  have heq : Φ '' S = {g | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ Ψ ω₂ (f u₀ (τ ω₂))} := by
    ext g; simp only [mem_image, S, mem_range, Subtype.exists, Set.mem_ofPred_eq, Φ]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hg⟩ ↦ ⟨f, hf, hg.symm⟩,
      fun ⟨f, hf, hg⟩ ↦ ⟨restrictLipschitzModel f hf, ⟨f, hf, rfl⟩, hg.symm⟩⟩
  rw [← heq]; exact hasCountablePointwiseDense_image_of_continuous S Φ fun ω₂ ↦
    (hΨ ω₂).comp (continuous_eval_const _)

/-- Pointwise separability (`HasCountablePointwiseDense`) of the squared denoising loss class. -/
theorem hasCountablePointwiseDense_lipschitz_sq_loss {Ω_τ : Type*} {d : ℕ} (L : ℝ)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ EuclideanSpace.unitCube d) {τ : Ω_τ → ℝ}
    (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) (w : Ω_τ → EuclideanSpace ℝ (Fin d)) :
    HasCountablePointwiseDense
      {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f u₀ (τ ω₂) - w ω₂‖ ^ 2} :=
  hasCountablePointwiseDense_of_lipschitz_postcomp L hu₀ hτ (fun ω₂ z ↦ ‖z - w ω₂‖ ^ 2)
    fun _ ↦ ((continuous_id.sub continuous_const).norm).pow 2

/-- One-sided PAC Rademacher generalization bound for `[0, B]`-valued function classes. -/
theorem measureReal_empiricalSupExcess_le_two_mul_rad_add_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {𝒢 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ g ∈ 𝒢, ∀ z, g z ∈ Icc 0 B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real {τ_vec : Fin N → α | empiricalSupExcess P 𝒢 τ_vec ≤
      2 * populationRademacherComplexity (Fin N) P 𝒢 +
        √(B ^ 2 * Real.log (1 / δ) / (2 * (N : ℝ)))} := by
  have h_abs : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ B := fun g hg z ↦
    (abs_of_nonneg (hbdd g hg z).1).trans_le (hbdd g hg z).2
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have huniv : {τ_vec : Fin N → α | empiricalSupExcess P 𝒢 τ_vec ≤
        2 * populationRademacherComplexity (Fin N) P 𝒢 +
          √((0 : ℝ) ^ 2 * Real.log (1 / δ) / (2 * (N : ℝ)))} = univ := by
      ext τ_vec; rcases 𝒢.eq_empty_or_nonempty with rfl | hne; · simp
      have h𝒢0 : 𝒢 = {0} := eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hne, fun g hg ↦ funext fun z ↦ le_antisymm (hbdd g hg z).2 (hbdd g hg z).1⟩
      simp [h𝒢0, empiricalSupExcess_singleton, populationRademacherComplexity_singleton,
        empiricalExpectation_def]
    rw [huniv, probReal_univ]; linarith
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN; obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
    have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
    have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ B := fun g hg ↦ h_abs g (hsub hg)
    have hint₀ : ∀ g ∈ 𝒢₀, Integrable g P := fun g hg ↦ Integrable.of_bound
      (hm₀ g hg).aestronglyMeasurable B
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbd₀ g hg z))
    have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin N) P hcnt hm₀ hB hbd₀
    let t : ℝ := √(B ^ 2 * Real.log (1 / δ) / (2 * (N : ℝ)))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin N) P hcnt hm₀ hint₀
      hB_pos (fun g hg a b ↦ abs_sub_le_iff.mpr
        ⟨by linarith [(hbdd g (hsub hg) a).2, (hbdd g (hsub hg) b).1],
         by linarith [(hbdd g (hsub hg) b).2, (hbdd g (hsub hg) a).1]⟩) (t := t)
      (Real.sqrt_nonneg _)
    have hexp : Real.exp (-2 * (Fintype.card (Fin N) : ℝ) * t ^ 2 / B ^ 2) = δ := by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; have hB_ne : B ≠ 0 := hB_pos.ne'
      have harg : -2 * (Fintype.card (Fin N) : ℝ) * t ^ 2 / B ^ 2 = -Real.log (1 / δ) := by
        rw [Fintype.card_fin]; dsimp [t]
        rw [Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg B) hlog_nn) (by positivity))]
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]; field_simp
    have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin N) P hsub hmeas h_abs hlim
    have heq_rad := populationRademacherComplexity_eq_of_pointwiseDense P (Fin N) hsub h_abs hlim
    have huniv : univ ⊆ {τ_vec | empiricalSupExcess P 𝒢 τ_vec ≤
        2 * populationRademacherComplexity (Fin N) P 𝒢 + t} ∪ {τ_vec | t ≤
        empiricalSupExcess P 𝒢₀ τ_vec - ∫ y, empiricalSupExcess P 𝒢₀ y ∂Measure.pi (fun _ ↦ P)} :=
      fun τ_vec _ ↦ (le_total (empiricalSupExcess P 𝒢 τ_vec)
        (2 * populationRademacherComplexity (Fin N) P 𝒢 + t)).imp_right fun h ↦ by
          simp only [Set.mem_ofPred_eq]; rw [heq_exc τ_vec, heq_rad] at h; linarith
    have hsum := (probReal_univ (μ := Measure.pi fun _ : Fin N ↦ P)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
    linarith [hmc.trans_eq hexp]

/-- One-sided Hoeffding inequality for `[0, B]`-valued measurable functions. -/
theorem measureReal_empiricalExpectation_le_integral_add_ge_hoeffding {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {g : α → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ z, g z ∈ Icc 0 B) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real {x : Fin N → α |
      empiricalExpectation x g ≤ (∫ z, g z ∂P) + √(B ^ 2 * Real.log (1 / δ) / (2 * (N : ℝ)))} := by
  refine (measureReal_empiricalSupExcess_le_two_mul_rad_add_ge P hN
    (hasCountablePointwiseDense_singleton g) (forall_eq.mpr hg) hB (forall_eq.mpr hbdd) hδ
    hδ1).trans (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq, empiricalSupExcess_singleton,
    populationRademacherComplexity_singleton, mul_zero, zero_add] at hx ⊢; linarith

/-- Conditional Rademacher complexity $\mathcal{R}_j(\mathcal{F})$ of the squared denoising loss. -/
def conditionalLossRademacher {Ω_τ : Type*} [MeasurableSpace Ω_τ] (P_τ : Measure Ω_τ)
    (d N : ℕ) (L : ℝ) (y₁ : ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω_τ → ℝ) : ℝ :=
  populationRademacherComplexity (Fin N) P_τ {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L,
    g = fun ω₂ ↦ ‖f (y₁ 0) (τ ω₂) - y₁ (τ ω₂)‖ ^ 2}

theorem conditionalLossRademacher_def {Ω_τ : Type*} [MeasurableSpace Ω_τ] (P_τ : Measure Ω_τ)
    (d N : ℕ) (L : ℝ) (y₁ : ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω_τ → ℝ) :
    conditionalLossRademacher P_τ d N L y₁ τ = populationRademacherComplexity (Fin N) P_τ
      {g | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f (y₁ 0) (τ ω₂) - y₁ (τ ω₂)‖ ^ 2} := by rfl

private lemma integrable_empRad_of_lipschitz_postcomp {Ω_τ : Type*} [MeasurableSpace Ω_τ]
    (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ] {d N : ℕ} {L : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ EuclideanSpace.unitCube d) {τ : Ω_τ → ℝ}
    (hτ_meas : Measurable τ)
    (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) (Ψ : Ω_τ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hΨ_cont : ∀ ω₂, Continuous (Ψ ω₂)) (hΨ_meas : Measurable (Function.uncurry Ψ)) {C : ℝ}
    (hC : 0 ≤ C) (hbdd : ∀ f ∈ lipschitzModelClass d L, ∀ ω₂, |Ψ ω₂ (f u₀ (τ ω₂))| ≤ C) :
    Integrable (empiricalRademacherComplexity {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L,
      g = fun ω₂ ↦ Ψ ω₂ (f u₀ (τ ω₂))}) (Measure.pi fun _ : Fin N ↦ P_τ) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ :=
    hasCountablePointwiseDense_of_lipschitz_postcomp L hu₀ hτ Ψ hΨ_cont
  have hbd : ∀ g ∈ {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L,
      g = fun ω₂ ↦ Ψ ω₂ (f u₀ (τ ω₂))}, ∀ ω₂, |g ω₂| ≤ C := by
    rintro _ ⟨f, hf, rfl⟩ ω₂; exact hbdd f hf ω₂
  have hm : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := hsub hg; exact hΨ_meas.comp (measurable_id.prodMk
      (measurable_eval_of_mem_lipschitzModelClass hf measurable_const (fun _ ↦ hu₀) hτ_meas hτ))
  exact (integrable_empiricalRademacherComplexity_of_bdd P_τ hcnt hm hC
    fun g hg ↦ hbd g (hsub hg)).congr (ae_of_all _ fun ω₂_vec ↦
      (empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbd hlim ω₂_vec).symm)

private lemma empRad_congr_eval {ι α : Type*} {N : ℕ} {S : Set ι}
    (Φ₁ Φ₂ : ι → α → ℝ) (x : Fin N → α) (hx : ∀ s ∈ S, ∀ i, Φ₁ s (x i) = Φ₂ s (x i)) :
    empiricalRademacherComplexity {g : α → ℝ | ∃ s ∈ S, g = Φ₁ s} x =
      empiricalRademacherComplexity {g : α → ℝ | ∃ s ∈ S, g = Φ₂ s} x := by
  rw [empRad_fin_eq, empRad_fin_eq]
  refine Finset.univ.expect_congr rfl fun ε _ ↦ congrArg sSup ?_
  ext r; simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨Φ₂ s, ⟨s, hs, rfl⟩, congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
    rw [hx s hs i]
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨Φ₁ s, ⟨s, hs, rfl⟩, congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
    rw [hx s hs i]

private lemma popRad_congr_ae_eval {ι α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {N : ℕ} {S : Set ι} (Φ₁ Φ₂ : ι → α → ℝ)
    (hae : ∀ᵐ a ∂P, ∀ s ∈ S, Φ₁ s a = Φ₂ s a) :
    populationRademacherComplexity (Fin N) P {g : α → ℝ | ∃ s ∈ S, g = Φ₁ s} =
      populationRademacherComplexity (Fin N) P {g : α → ℝ | ∃ s ∈ S, g = Φ₂ s} := by
  rw [populationRademacherComplexity_def, populationRademacherComplexity_def]
  refine integral_congr_ae ?_
  have hpi : ∀ᵐ x : Fin N → α ∂(Measure.pi fun _ ↦ P),
      ∀ i : Fin N, ∀ s ∈ S, Φ₁ s (x i) = Φ₂ s (x i) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ ↦ P) i).quasiMeasurePreserving.ae hae
  exact hpi.mono fun x hx ↦ empRad_congr_eval Φ₁ Φ₂ x fun s hs i ↦ hx i s hs

private def trimVec {d : ℕ} (B₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical exact if ‖v‖ ≤ B₂ then v else 0

private lemma trimVec_eq_self {d : ℕ} {B₂ : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ B₂) : trimVec B₂ v = v := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

private lemma norm_trimVec_le {d : ℕ} {B₂ : ℝ} (hB₂ : 0 ≤ B₂) (v : EuclideanSpace ℝ (Fin d)) :
    ‖trimVec B₂ v‖ ≤ B₂ := by
  classical dsimp [trimVec]; split_ifs with h
  · exact h
  · simp [hB₂]

private lemma measurable_trimVec {α : Type*} [MeasurableSpace α] {d : ℕ} (B₂ : ℝ)
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    Measurable (fun a ↦ trimVec B₂ (g a)) := by
  classical
  simpa only [trimVec] using
    Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const

/-- Population Rademacher complexity decomposition of `conditionalLossRademacher` into model-norm
and inner-product classes. -/
theorem conditionalLossRademacher_le {Ω_τ : Type*} [MeasurableSpace Ω_τ] (P_τ : Measure Ω_τ)
    [IsProbabilityMeasure P_τ] {d N : ℕ} {L B₁ B₂ : ℝ} (hL : 0 ≤ L)
    {y₁ : ℝ → EuclideanSpace ℝ (Fin d)} (hy₀ : y₁ 0 ∈ EuclideanSpace.unitCube d)
    (hy₀_norm : ‖y₁ 0‖ ≤ B₁)
    {τ : Ω_τ → ℝ} (hτ_meas : Measurable τ) (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1)
    (hyτ_meas : Measurable (fun ω₂ ↦ y₁ (τ ω₂))) (hy_bdd : ∀ᵐ ω₂ ∂P_τ, ‖y₁ (τ ω₂)‖ ≤ B₂) :
    conditionalLossRademacher P_τ d N L y₁ τ ≤
      2 * (L * √((d : ℝ) * (B₁ ^ 2 + 1))) * populationRademacherComplexity (Fin N) P_τ
        {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f (y₁ 0) (τ ω₂)‖} +
      2 * populationRademacherComplexity (Fin N) P_τ {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L,
        g = fun ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (y₁ (τ ω₂))} := by
  set R : ℝ := L * √((d : ℝ) * (B₁ ^ 2 + 1)); have hR : 0 ≤ R := mul_nonneg hL (Real.sqrt_nonneg _)
  obtain ⟨_, hω₂₀⟩ := hy_bdd.exists
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans hω₂₀
  let v : Ω_τ → EuclideanSpace ℝ (Fin d) := fun ω₂ ↦ trimVec B₂ (y₁ (τ ω₂))
  have hv_meas : Measurable v := measurable_trimVec B₂ hyτ_meas
  have hv_bdd : ∀ ω₂, ‖v ω₂‖ ≤ B₂ := fun ω₂ ↦ norm_trimVec_le hB₂ _
  have hv_ae : ∀ᵐ ω₂ ∂P_τ, v ω₂ = y₁ (τ ω₂) := hy_bdd.mono fun _ h ↦ trimVec_eq_self h
  have hlhs_eq : conditionalLossRademacher P_τ d N L y₁ τ =
      populationRademacherComplexity (Fin N) P_τ {g : Ω_τ → ℝ |
        ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f (y₁ 0) (τ ω₂) - v ω₂‖ ^ 2} := by
    rw [conditionalLossRademacher_def]
    exact popRad_congr_ae_eval P_τ (N := N) (S := lipschitzModelClass d L)
      (fun f ω₂ ↦ ‖f (y₁ 0) (τ ω₂) - y₁ (τ ω₂)‖ ^ 2)
      (fun f ω₂ ↦ ‖f (y₁ 0) (τ ω₂) - v ω₂‖ ^ 2)
      (hv_ae.mono fun ω₂ h _ _ ↦ by rw [h])
  have hinner_eq : populationRademacherComplexity (Fin N) P_τ {g : Ω_τ → ℝ |
        ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (y₁ (τ ω₂))} =
      populationRademacherComplexity (Fin N) P_τ {g : Ω_τ → ℝ |
        ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (v ω₂)} :=
    popRad_congr_ae_eval P_τ (N := N) (S := lipschitzModelClass d L)
      (fun f ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (y₁ (τ ω₂)))
      (fun f ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (v ω₂))
      (hv_ae.mono fun ω₂ h _ _ ↦ by rw [h])
  have hint_n := integrable_empRad_of_lipschitz_postcomp (N := N) P_τ hy₀ hτ_meas hτ
    (fun _ z ↦ ‖z‖) (fun _ ↦ continuous_norm) (continuous_norm.measurable.comp measurable_snd) hR
    fun f hf ω₂ ↦ (abs_of_nonneg (norm_nonneg _)).trans_le
      (norm_apply_le_of_mem_lipschitzModelClass hL hf hy₀ hy₀_norm (hτ ω₂))
  have hint_i := integrable_empRad_of_lipschitz_postcomp (N := N) P_τ hy₀ hτ_meas hτ
    (fun ω₂ z ↦ inner ℝ z (v ω₂)) (fun _ ↦ continuous_id.inner continuous_const)
    (continuous_inner.measurable.comp (measurable_snd.prodMk (hv_meas.comp measurable_fst)))
    (mul_nonneg hR hB₂) fun f hf ω₂ ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_apply_le_of_mem_lipschitzModelClass hL hf hy₀ hy₀_norm (hτ ω₂))
        (hv_bdd ω₂) (norm_nonneg _) hR)
  rw [hlhs_eq, hinner_eq, populationRademacherComplexity_def,
    populationRademacherComplexity_def, populationRademacherComplexity_def, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hint_n.const_mul _) (hint_i.const_mul _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω₂_vec ↦ ?_)
    ((hint_n.const_mul _).add (hint_i.const_mul _)) (ae_of_all _ fun ω₂_vec ↦
      empRad_loss_decomp_of_map ⟨0, zero_mem_lipschitzModelClass hL⟩
        (fun f ω₂ ↦ f (y₁ 0) (τ ω₂)) v ω₂_vec hR fun _ hf i ↦
          norm_apply_le_of_mem_lipschitzModelClass hL hf hy₀ hy₀_norm (hτ (ω₂_vec i)))
  refine empiricalRademacherComplexity_nonneg ⟨(R + B₂) ^ 2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ i; rw [abs_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_of_mem_lipschitzModelClass hL hf hy₀ hy₀_norm (hτ (ω₂_vec i))
    (hv_bdd (ω₂_vec i))

private lemma measurable_double_sum_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M N : ℕ} {g : α × β → ℝ} (hg : Measurable g) : Measurable (fun p : (Fin M → α) × (Fin N → β) ↦
      ((M : ℝ) * (N : ℝ))⁻¹ * ∑ j : Fin M, ∑ i : Fin N, g (p.1 j, p.2 i)) :=
  measurable_const.mul <| Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
    hg.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

private def condRadOfTarget {Ω_τ : Type*} [MeasurableSpace Ω_τ] (P_τ : Measure Ω_τ)
    (d N : ℕ) (L : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (τ : Ω_τ → ℝ)
    (w : Ω_τ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  populationRademacherComplexity (Fin N) P_τ {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L,
    g = fun ω₂ ↦ ‖f u₀ (τ ω₂) - w ω₂‖ ^ 2}

private lemma condRadOfTarget_def {Ω_τ : Type*} [MeasurableSpace Ω_τ] (P_τ : Measure Ω_τ)
    (d N : ℕ) (L : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (τ : Ω_τ → ℝ)
    (w : Ω_τ → EuclideanSpace ℝ (Fin d)) :
    condRadOfTarget P_τ d N L u₀ τ w = populationRademacherComplexity (Fin N) P_τ
      {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f u₀ (τ ω₂) - w ω₂‖ ^ 2} :=
  rfl

private lemma measurable_condRadOfTarget {Ω_y Ω_τ : Type*}
    [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ] (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ]
    {d N : ℕ} {L B₁ B₂ : ℝ} (hL : 0 ≤ L) {u₀ : Ω_y → EuclideanSpace ℝ (Fin d)}
    (hu0_meas : Measurable u₀) (hu0 : ∀ ω₁, u₀ ω₁ ∈ EuclideanSpace.unitCube d)
    (hu0_norm : ∀ ω₁, ‖u₀ ω₁‖ ≤ B₁)
    {w : Ω_y → Ω_τ → EuclideanSpace ℝ (Fin d)} (hw : Measurable (Function.uncurry w))
    (hw_bdd : ∀ ω₁ ω₂, ‖w ω₁ ω₂‖ ≤ B₂) {τ : Ω_τ → ℝ} (hτ_meas : Measurable τ)
    (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) :
    Measurable (fun ω₁ : Ω_y ↦ condRadOfTarget P_τ d N L (u₀ ω₁) τ (w ω₁)) := by
  obtain ⟨ℱ₀, hsub₀, hcnt₀, hlim₀⟩ := exists_countable_dense_lipschitzModelClass d L
  set B : ℝ := (L * √((d : ℝ) * (B₁ ^ 2 + 1)) + B₂) ^ 2
  let 𝒢₀ (ω₁ : Ω_y) : Set (Ω_τ → ℝ) :=
    {g | ∃ f ∈ ℱ₀, g = fun ω₂ ↦ ‖f (u₀ ω₁) (τ ω₂) - w ω₁ ω₂‖ ^ 2}
  have heq : ∀ ω₁, condRadOfTarget P_τ d N L (u₀ ω₁) τ (w ω₁) =
      populationRademacherComplexity (Fin N) P_τ (𝒢₀ ω₁) := fun ω₁ ↦ by
    rw [condRadOfTarget_def]; refine populationRademacherComplexity_eq_of_pointwiseDense
      P_τ (Fin N) (fun _ ⟨f, hf, hg⟩ ↦ ⟨f, hsub₀ hf, hg⟩) (C := B) ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩ ω₂; rw [abs_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_of_mem_lipschitzModelClass hL hf (hu0 ω₁) (hu0_norm ω₁) (hτ ω₂)
        (hw_bdd ω₁ ω₂)
    · rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu_mem, hu_tend⟩ := hlim₀ f hf
      exact ⟨fun k ω₂ ↦ ‖u k (u₀ ω₁) (τ ω₂) - w ω₁ ω₂‖ ^ 2, fun k ↦ ⟨u k, hu_mem k, rfl⟩,
        fun ω₂ ↦ (((hu_tend (u₀ ω₁) (hu0 ω₁) (τ ω₂) (hτ ω₂)).sub tendsto_const_nhds).norm).pow 2⟩
  have : Countable ℱ₀ := hcnt₀.to_subtype
  let F : Ω_y × (Fin N → Ω_τ) → ℝ := fun q ↦ empiricalRademacherComplexity (𝒢₀ q.1) q.2
  have hF_meas : Measurable F := by
    rcases ℱ₀.eq_empty_or_nonempty with hℱ₀_emp | _
    · rw [show F = fun _ ↦ 0 by ext q; simp [F, 𝒢₀, hℱ₀_emp]]; exact measurable_const
    · have hF_eq : F = fun q ↦ 𝔼 ε : Fin N → ℤˣ, ⨆ f : ℱ₀, (N : ℝ)⁻¹ * ∑ i : Fin N,
          ((ε i : ℤ) : ℝ) * ‖f.1 (u₀ q.1) (τ (q.2 i)) - w q.1 (q.2 i)‖ ^ 2 := by
        ext q; rw [show F q = empiricalRademacherComplexity (𝒢₀ q.1) q.2 from rfl, empRad_fin_eq]
        refine Finset.univ.expect_congr rfl fun ε _ ↦ ?_; rw [← sSup_range]; congr 1; ext r
        simp only [mem_image, 𝒢₀, Set.mem_ofPred_eq, mem_range, Subtype.exists]
        exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hr⟩ ↦ ⟨f, hf, hr⟩, fun ⟨f, hf, hr⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, hr⟩⟩
      rw [hF_eq]; simp_rw [Finset.expect_eq_sum_div_card]
      refine (Finset.measurable_sum _ fun ε _ ↦ Measurable.iSup fun f : ℱ₀ ↦ ?_).div_const _
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ?_)
      have hτi : Measurable (fun q : Ω_y × (Fin N → Ω_τ) ↦ τ (q.2 i)) :=
        hτ_meas.comp ((measurable_pi_apply i).comp measurable_snd)
      have hwi : Measurable (fun q : Ω_y × (Fin N → Ω_τ) ↦ w q.1 (q.2 i)) :=
        hw.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
      exact (((measurable_eval_of_mem_lipschitzModelClass (hsub₀ f.2) (hu0_meas.comp measurable_fst)
        (fun q ↦ hu0 q.1) hτi (fun q ↦ hτ (q.2 i))).sub hwi).norm).pow_const 2
  simp_rw [heq, populationRademacherComplexity_def]
  exact hF_meas.stronglyMeasurable.integral_prod_right'.measurable

/-- Sharp two-stage U-statistic concentration inequality on `(Ω_y^M) × (Ω_τ^N)` for initial
radius `B₁` and sharp squared-loss envelope `sharpUniformLossRadius d L B₁ B₂`. -/
theorem uniform_convergence_u_statistics_of_radius {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y]
    [MeasurableSpace Ω_τ] (P_y : Measure Ω_y) [IsProbabilityMeasure P_y] (P_τ : Measure Ω_τ)
    [IsProbabilityMeasure P_τ] {d M N : ℕ} (hM : 0 < M) (hN : 0 < N) {L B₁ B₂ : ℝ} (hL : 0 ≤ L)
    {fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hfStar : fStar ∈ lipschitzModelClass d L) {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : Measurable (Function.uncurry y)) (hy0 : ∀ ω₁, y ω₁ 0 ∈ EuclideanSpace.unitCube d)
    (hy0_norm : ∀ ω₁, ‖y ω₁ 0‖ ≤ B₁) {τ : Ω_τ → ℝ} (hτ_meas : Measurable τ)
    (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) (hy_bdd : ∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ B₂)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 1 - 2 * δ ≤
      ((Measure.pi fun _ : Fin M ↦ P_y).prod (Measure.pi fun _ : Fin N ↦ P_τ)).real
        {p : (Fin M → Ω_y) × (Fin N → Ω_τ) | empiricalTimeAwareLoss (fun j ↦ y (p.1 j) 0)
            (fun i ↦ τ (p.2 i)) (fun j i ↦ y (p.1 j) (τ (p.2 i))) fStar ≤
          populationTimeAwareLoss (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) fStar +
            2 * ((M : ℝ)⁻¹ * ∑ j : Fin M, conditionalLossRademacher P_τ d N L (y (p.1 j)) τ) +
            √((sharpUniformLossRadius d L B₁ B₂) ^ 2 * Real.log ((M : ℝ) / δ) / (2 * (N : ℝ))) +
            √((sharpUniformLossRadius d L B₁ B₂) ^ 2 * Real.log (1 / δ) / (2 * (M : ℝ)))} := by
  let B : ℝ := sharpUniformLossRadius d L B₁ B₂
  have hB : (L * √((d : ℝ) * (B₁ ^ 2 + 1)) + B₂) ^ 2 ≤ B :=
    (sharpUniformLossRadius_def d L B₁ B₂).ge
  let μ_y : Measure (Fin M → Ω_y) := Measure.pi fun _ ↦ P_y
  let μ_τ : Measure (Fin N → Ω_τ) := Measure.pi fun _ ↦ P_τ; let μ := μ_y.prod μ_τ
  have hB_nn : 0 ≤ B := sharpUniformLossRadius_nonneg d L B₁ B₂
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  obtain ⟨_, hq₀⟩ := hy_bdd.exists
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans hq₀
  let w : Ω_y → Ω_τ → EuclideanSpace ℝ (Fin d) := fun ω₁ ω₂ ↦ trimVec B₂ (y ω₁ (τ ω₂))
  have hyτ_meas : Measurable fun q : Ω_y × Ω_τ ↦ y q.1 (τ q.2) :=
    hy.comp (measurable_fst.prodMk (hτ_meas.comp measurable_snd))
  have hw_meas : Measurable (Function.uncurry w) := measurable_trimVec B₂ hyτ_meas
  have hw_bdd : ∀ ω₁ ω₂, ‖w ω₁ ω₂‖ ≤ B₂ := fun ω₁ ω₂ ↦ norm_trimVec_le hB₂ _
  have hw_ae : ∀ᵐ q ∂(P_y.prod P_τ), w q.1 q.2 = y q.1 (τ q.2) :=
    hy_bdd.mono fun _ h ↦ trimVec_eq_self h
  let t₁ := √(B ^ 2 * Real.log ((M : ℝ) / δ) / (2 * (N : ℝ)))
  let t₂ := √(B ^ 2 * Real.log (1 / δ) / (2 * (M : ℝ)))
  let lossPair : Ω_y × Ω_τ → ℝ := fun q ↦ ‖fStar (y q.1 0) (τ q.2) - w q.1 q.2‖ ^ 2
  have hy0_meas : Measurable (fun ω₁ ↦ y ω₁ 0) := hy.comp (measurable_id.prodMk measurable_const)
  have hlossPair_meas : Measurable lossPair :=
    (((measurable_eval_of_mem_lipschitzModelClass hfStar (hy0_meas.comp measurable_fst)
      (fun q ↦ hy0 q.1) (hτ_meas.comp measurable_snd) (fun q ↦ hτ q.2)).sub
      hw_meas).norm).pow_const 2
  have hlossPair_bdd : ∀ q : Ω_y × Ω_τ, lossPair q ∈ Icc 0 B := fun q ↦
    ⟨sq_nonneg _, (norm_sub_sq_le_of_mem_lipschitzModelClass hL hfStar (hy0 q.1) (hy0_norm q.1)
      (hτ q.2) (hw_bdd q.1 q.2)).trans hB⟩
  let Z : Ω_y → ℝ := fun ω₁ ↦ ∫ ω₂, lossPair (ω₁, ω₂) ∂P_τ
  have hZ_meas : Measurable Z := hlossPair_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hZ_bdd : ∀ ω₁, Z ω₁ ∈ Icc 0 B := fun ω₁ ↦ ⟨integral_nonneg fun _ ↦ sq_nonneg _,
    (integral_mono (Integrable.of_bound
      (hlossPair_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all P_τ fun ω₂ ↦ (Real.norm_of_nonneg (hlossPair_bdd (ω₁, ω₂)).1).trans_le
        (hlossPair_bdd (ω₁, ω₂)).2))
      (integrable_const B) fun ω₂ ↦ (hlossPair_bdd (ω₁, ω₂)).2).trans_eq (by simp)⟩
  have hZ_int_eq : ∫ ω₁, Z ω₁ ∂P_y =
      populationTimeAwareLoss (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) fStar := by
    rw [populationTimeAwareLoss_def]
    refine (integral_prod lossPair (Integrable.of_bound
      hlossPair_meas.aestronglyMeasurable B (ae_of_all _ fun q ↦
        (Real.norm_of_nonneg (hlossPair_bdd q).1).trans_le (hlossPair_bdd q).2))).symm.trans ?_
    exact integral_congr_ae (hw_ae.mono fun q hq ↦ by dsimp [lossPair]; rw [hq])
  let Bad_τ (ω₁ : Ω_y) : Set (Fin N → Ω_τ) := {ω₂_vec |
    Z ω₁ + 2 * condRadOfTarget P_τ d N L (y ω₁ 0) τ (w ω₁) + t₁ <
      empiricalExpectation ω₂_vec (fun ω₂ ↦ lossPair (ω₁, ω₂))}
  have hbad_tau : ∀ ω₁ : Ω_y, μ_τ.real (Bad_τ ω₁) ≤ δ / (M : ℝ) := fun ω₁ ↦ by
    let 𝒢 := {g | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f (y ω₁ 0) (τ ω₂) - w ω₁ ω₂‖ ^ 2}
    have hw1_meas : Measurable (w ω₁) :=
      measurable_trimVec B₂ (hy.comp (measurable_const.prodMk hτ_meas))
    have hm : ∀ g ∈ 𝒢, Measurable g := by
      rintro _ ⟨f, hf, rfl⟩; exact (((measurable_eval_of_mem_lipschitzModelClass hf
        measurable_const (fun _ ↦ hy0 ω₁) hτ_meas hτ).sub hw1_meas).norm).pow_const 2
    have hbdd_𝒢 : ∀ g ∈ 𝒢, ∀ ω₂, g ω₂ ∈ Icc 0 B := by
      rintro _ ⟨f, hf, rfl⟩ ω₂; exact ⟨sq_nonneg _, (norm_sub_sq_le_of_mem_lipschitzModelClass hL
        hf (hy0 ω₁) (hy0_norm ω₁) (hτ ω₂) (hw_bdd ω₁ ω₂)).trans hB⟩
    have hpac := measureReal_empiricalSupExcess_le_two_mul_rad_add_ge P_τ hN
      (hasCountablePointwiseDense_lipschitz_sq_loss L (hy0 ω₁) hτ (w ω₁)) hm
      hB_nn hbdd_𝒢 (div_pos hδ hM_pos) ((div_le_one hM_pos).mpr (hδ1.trans (by exact_mod_cast hM)))
    rw [one_div_div] at hpac; have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hbdd_sup := bddAbove_empiricalSupExcess_of_osc (κ := Fin N) P_τ
      (fun g hg ↦ Integrable.of_bound (hm g hg).aestronglyMeasurable B (ae_of_all P_τ fun ω₂ ↦
        (Real.norm_of_nonneg (hbdd_𝒢 g hg ω₂).1).trans_le (hbdd_𝒢 g hg ω₂).2))
      (B := B) fun g hg a b ↦ abs_sub_le_iff.mpr
        ⟨by linarith [(hbdd_𝒢 g hg a).2, (hbdd_𝒢 g hg b).1],
         by linarith [(hbdd_𝒢 g hg b).2, (hbdd_𝒢 g hg a).1]⟩
    have hsub : {ω₂_vec | empiricalSupExcess P_τ 𝒢 ω₂_vec ≤
        2 * populationRademacherComplexity (Fin N) P_τ 𝒢 + t₁} ⊆ (Bad_τ ω₁)ᶜ := fun ω₂_vec hx ↦ by
      simp only [Bad_τ, mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx ⊢
      have hle := le_empiricalSupExcess (hbdd_sup ω₂_vec) (⟨fStar, hfStar, rfl⟩ : _ ∈ 𝒢)
      rw [← condRadOfTarget_def] at hx; linarith
    have hmeas_bt : MeasurableSet (Bad_τ ω₁) := measurableSet_lt measurable_const
      (measurable_empiricalExpectation (hm _ ⟨fStar, hfStar, rfl⟩))
    have hsum1 : μ_τ.real (Bad_τ ω₁)ᶜ + μ_τ.real (Bad_τ ω₁) = 1 := by
      rw [← measureReal_union disjoint_compl_left hmeas_bt, compl_union_self, probReal_univ]
    linarith [hpac.trans (measureReal_mono hsub)]
  let Bad₁ : Set ((Fin M → Ω_y) × (Fin N → Ω_τ)) := {p | empiricalExpectation p.1 Z +
    2 * ((M : ℝ)⁻¹ * ∑ j : Fin M, condRadOfTarget P_τ d N L (y (p.1 j) 0) τ (w (p.1 j))) + t₁ <
    empiricalTimeAwareLoss (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
      (fun j i ↦ w (p.1 j) (p.2 i)) fStar}
  have hBad₁_meas : MeasurableSet Bad₁ := measurableSet_lt
    ((((measurable_empiricalExpectation hZ_meas).comp measurable_fst).add
      (measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_condRadOfTarget (N := N) P_τ hL hy0_meas hy0 hy0_norm hw_meas hw_bdd
          hτ_meas hτ).comp ((measurable_pi_apply j).comp measurable_fst))))).add measurable_const)
    (by simpa only [empiricalTimeAwareLoss_def] using measurable_double_sum_prod hlossPair_meas)
  have hBad₁_le : μ.real Bad₁ ≤ δ := by
    have hslice : ∀ ω₁_vec : Fin M → Ω_y, μ_τ (Prod.mk ω₁_vec ⁻¹' Bad₁) ≤ ENNReal.ofReal δ :=
      fun ω₁_vec ↦ by
        have hsub : Prod.mk ω₁_vec ⁻¹' Bad₁ ⊆ ⋃ j : Fin M, Bad_τ (ω₁_vec j) := fun ω₂_vec hp ↦ by
          by_contra hnot
          simp only [mem_iUnion, Bad_τ, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
          have hemp_eq : empiricalTimeAwareLoss (fun j ↦ y (ω₁_vec j) 0) (fun i ↦ τ (ω₂_vec i))
              (fun j i ↦ w (ω₁_vec j) (ω₂_vec i)) fStar = (M : ℝ)⁻¹ * ∑ j : Fin M,
                empiricalExpectation ω₂_vec (fun ω₂ ↦ lossPair (ω₁_vec j, ω₂)) := by
            rw [empiricalTimeAwareLoss_def]
            simp_rw [empiricalExpectation_def, Fintype.card_fin, ← Finset.mul_sum]; ring
          have hsum_le := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hnot j) (inv_nonneg.mpr hM_pos.le)
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_add] at hsum_le
          rw [← hemp_eq, inv_mul_cancel_left₀ hM_ne, mul_left_comm (M : ℝ)⁻¹ 2] at hsum_le
          simp only [mem_preimage, Bad₁, Set.mem_ofPred_eq, empiricalExpectation_def,
            Fintype.card_fin] at hp; linarith
        have hreal : μ_τ.real (⋃ j : Fin M, Bad_τ (ω₁_vec j)) ≤ δ :=
          (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ ↦
            hbad_tau (ω₁_vec j)).trans_eq (by simp [mul_div_cancel₀ _ hM_ne]))
        exact (measure_mono hsub).trans ((ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hreal))
    rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((Measure.prod_apply hBad₁_meas).trans_le ((lintegral_mono hslice).trans_eq
        (by simp)))).trans_eq (ENNReal.toReal_ofReal hδ.le)
  let Bad₂_y : Set (Fin M → Ω_y) :=
    {ω₁_vec | (∫ ω₁, Z ω₁ ∂P_y) + t₂ < empiricalExpectation ω₁_vec Z}
  have hBad₂_le : μ.real (Bad₂_y ×ˢ (univ : Set (Fin N → Ω_τ))) ≤ δ := by
    have hhoef := measureReal_empiricalExpectation_le_integral_add_ge_hoeffding P_y hM hZ_meas
      hB_nn hZ_bdd hδ hδ1
    rw [show {ω₁_vec : Fin M → Ω_y | empiricalExpectation ω₁_vec Z ≤ (∫ ω₁, Z ω₁ ∂P_y) + t₂} =
      Bad₂_yᶜ by ext ω₁_vec; simp [Bad₂_y]] at hhoef
    have hsum1 : μ_y.real Bad₂_yᶜ + μ_y.real Bad₂_y = 1 := by
      rw [← measureReal_union disjoint_compl_left (measurableSet_lt measurable_const
        (measurable_empiricalExpectation hZ_meas)), compl_union_self, probReal_univ]
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]; linarith
  let Good_ae : Set ((Fin M → Ω_y) × (Fin N → Ω_τ)) :=
    {p | (∀ j : Fin M, ∀ᵐ ω₂ ∂P_τ, ‖y (p.1 j) (τ ω₂)‖ ≤ B₂) ∧
      (∀ (j : Fin M) (i : Fin N), ‖y (p.1 j) (τ (p.2 i))‖ ≤ B₂)}
  have hGood_ae : ∀ᵐ p ∂μ, p ∈ Good_ae := by
    have h1 : ∀ᵐ p ∂μ, ∀ j : Fin M, ∀ᵐ ω₂ ∂P_τ, ‖y (p.1 j) (τ ω₂)‖ ≤ B₂ :=
      ae_all_iff.mpr fun j ↦ ((measurePreserving_eval (fun _ ↦ P_y) j).comp
        measurePreserving_fst).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hy_bdd)
    have h2 : ∀ᵐ p ∂μ, ∀ (j : Fin M) (i : Fin N), ‖y (p.1 j) (τ (p.2 i))‖ ≤ B₂ :=
      ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦
        ((measurePreserving_eval (fun _ ↦ P_y) j).prod
          (measurePreserving_eval (fun _ ↦ P_τ) i)).quasiMeasurePreserving.ae hy_bdd
    exact h1.and h2
  have hBad_null : μ.real Good_aeᶜ = 0 := by
    rw [measureReal_def, show Good_aeᶜ = {p | p ∉ Good_ae} from rfl, ae_iff.mp hGood_ae,
      ENNReal.toReal_zero]
  have huniv : univ ⊆ {p | empiricalTimeAwareLoss (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
        (fun j i ↦ y (p.1 j) (τ (p.2 i))) fStar ≤
      populationTimeAwareLoss (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) fStar +
        2 * ((M : ℝ)⁻¹ * ∑ j : Fin M, conditionalLossRademacher P_τ d N L (y (p.1 j)) τ) +
        t₁ + t₂} ∪ (Bad₁ ∪ (Bad₂_y ×ˢ univ ∪ Good_aeᶜ)) := fun p _ ↦ by
    by_cases h1 : p ∈ Bad₁; · exact Or.inr (Or.inl h1)
    by_cases h2 : p.1 ∈ Bad₂_y; · exact Or.inr (Or.inr (Or.inl ⟨h2, mem_univ _⟩))
    by_cases h3 : p ∉ Good_ae; · exact Or.inr (Or.inr (Or.inr h3))
    rw [not_not] at h3
    simp only [Bad₁, Bad₂_y, Set.mem_ofPred_eq, not_lt] at h1 h2
    have hemp_eq : empiricalTimeAwareLoss (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
        (fun j i ↦ w (p.1 j) (p.2 i)) fStar =
        empiricalTimeAwareLoss (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
          (fun j i ↦ y (p.1 j) (τ (p.2 i))) fStar := by
      rw [empiricalTimeAwareLoss_def, empiricalTimeAwareLoss_def]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show w (p.1 j) (p.2 i) = y (p.1 j) (τ (p.2 i)) from trimVec_eq_self (h3.2 j i)]
    have hrad_eq : (∑ j : Fin M, condRadOfTarget P_τ d N L (y (p.1 j) 0) τ (w (p.1 j))) =
        ∑ j : Fin M, conditionalLossRademacher P_τ d N L (y (p.1 j)) τ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [condRadOfTarget_def, conditionalLossRademacher_def]
        exact popRad_congr_ae_eval P_τ (N := N) (S := lipschitzModelClass d L)
          (fun f ω₂ ↦ ‖f (y (p.1 j) 0) (τ ω₂) - w (p.1 j) ω₂‖ ^ 2)
          (fun f ω₂ ↦ ‖f (y (p.1 j) 0) (τ ω₂) - y (p.1 j) (τ ω₂)‖ ^ 2)
          ((h3.1 j).mono fun ω₂ h _ _ ↦ by
            rw [show w (p.1 j) ω₂ = y (p.1 j) (τ ω₂) from trimVec_eq_self h])
    rw [hemp_eq, hrad_eq] at h1
    exact Or.inl (by simp only [Set.mem_ofPred_eq]; rw [hZ_int_eq] at h2; linarith)
  have htot := (probReal_univ (μ := μ)).symm.le.trans ((measureReal_mono huniv).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _))))))
  linarith

/-- Two-stage U-statistic uniform convergence bound on `EuclideanSpace.unitCube d` with `2 * B ^ 2`
concentration terms for `B = sharpUniformLossRadius d L (√d) B₂`. -/
theorem uniform_convergence_u_statistics {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y]
    [MeasurableSpace Ω_τ] (P_y : Measure Ω_y) [IsProbabilityMeasure P_y] (P_τ : Measure Ω_τ)
    [IsProbabilityMeasure P_τ] {d M N : ℕ} (hM : 0 < M) (hN : 0 < N) {L B₂ : ℝ} (hL : 0 ≤ L)
    {fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hfStar : fStar ∈ lipschitzModelClass d L) {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : Measurable (Function.uncurry y)) (hy0 : ∀ ω₁, y ω₁ 0 ∈ EuclideanSpace.unitCube d)
    {τ : Ω_τ → ℝ} (hτ_meas : Measurable τ) (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1)
    (hy_bdd : ∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ B₂)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 1 - 2 * δ ≤
      ((Measure.pi fun _ : Fin M ↦ P_y).prod (Measure.pi fun _ : Fin N ↦ P_τ)).real
        {p : (Fin M → Ω_y) × (Fin N → Ω_τ) | empiricalTimeAwareLoss (fun j ↦ y (p.1 j) 0)
            (fun i ↦ τ (p.2 i)) (fun j i ↦ y (p.1 j) (τ (p.2 i))) fStar ≤
          populationTimeAwareLoss (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) fStar +
            2 * ((M : ℝ)⁻¹ * ∑ j : Fin M, conditionalLossRademacher P_τ d N L (y (p.1 j)) τ) +
            √(2 * (sharpUniformLossRadius d L (√(d : ℝ)) B₂) ^ 2 * Real.log ((M : ℝ) / δ) /
              (N : ℝ)) +
            √(2 * (sharpUniformLossRadius d L (√(d : ℝ)) B₂) ^ 2 * Real.log (1 / δ) /
              (M : ℝ))} := by
  let B : ℝ := sharpUniformLossRadius d L (√(d : ℝ)) B₂
  have hsharp := uniform_convergence_u_statistics_of_radius P_y P_τ hM hN hL (B₁ := √(d : ℝ))
    hfStar hy hy0 (fun ω₁ ↦ norm_le_sqrt_of_mem_unitCube (hy0 ω₁)) hτ_meas hτ hy_bdd hδ hδ1
  have hrad_mono : ∀ {A K : ℝ}, 0 ≤ A → 0 < K → √(B ^ 2 * A / (2 * K)) ≤ √(2 * B ^ 2 * A / K) :=
    fun {A K} hA hK ↦ Real.sqrt_le_sqrt <| by
      have hAK : 0 ≤ B ^ 2 * A / K := div_nonneg (mul_nonneg (sq_nonneg B) hA) hK.le
      rw [show B ^ 2 * A / (2 * K) = (1 / 2 : ℝ) * (B ^ 2 * A / K) by ring,
        show 2 * B ^ 2 * A / K = 2 * (B ^ 2 * A / K) by ring]; linarith
  have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 := hrad_mono (Real.log_nonneg ((one_le_div hδ).mpr (hδ1.trans h1M)))
    (Nat.cast_pos.mpr hN)
  have hs2 := hrad_mono (Real.log_nonneg ((one_le_div hδ).mpr hδ1)) (Nat.cast_pos.mpr hM)
  refine hsharp.trans (measureReal_mono fun p hp ↦ ?_); simp only [Set.mem_ofPred_eq] at hp ⊢
  linarith

end Papers.arxiv_2405_01124
