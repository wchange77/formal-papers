module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.ModuloOutput
public import PaperLib.Analysis.Fourier.LocalAverageSampling
import Mathlib.Topology.Order.IntermediateValue

/-!
# ASDM Trigger Sequence and Standalone Reconstruction (`arXiv:2208.10234v1`)

This module formalizes existence and uniqueness of the asynchronous sigma-delta modulator (ASDM)
trigger sequence `asdmTriggerSeq`, inter-spike spacing bounds (`eq:ISIbounds`), separated sampling
grid certification, MEDS sample decompositions (`eq:expanded_Z`), and standalone local-average
ASDM reconstruction (`eq:IFdynrange`, `eq:rec_local_av`) from Dorian Florescu and Ayush Bhandari,
*Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation*
(`arXiv:2208.10234v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **ASDM trigger sequence existence, uniqueness, and spacing**:
  `Papers.arxiv_2208_10234.asdmTriggerPos`, `Papers.arxiv_2208_10234.asdmTriggerNeg`,
  `Papers.arxiv_2208_10234.asdmTriggerSeq`,
  `Papers.arxiv_2208_10234.isASDMTriggerSeq_asdmTriggerSeq`,
  `Papers.arxiv_2208_10234.IsASDMTriggerSeq.eq_asdmTriggerSeq`,
  `Papers.arxiv_2208_10234.IsASDMTriggerSeq.step_bounds`,
  `Papers.arxiv_2208_10234.IsASDMTriggerSeq.isSeparatedSamplingGrid`.
- **MEDS samples and standalone ASDM reconstruction**:
  `Papers.arxiv_2208_10234.intervalIntegrable_moduloHysteresisOut`,
  `Papers.arxiv_2208_10234.asdmSampleX_moduloHysteresisOut_eq`,
  `Papers.arxiv_2208_10234.fwdDiff_one_asdmSampleX_moduloHysteresisOut_eq`,
  `Papers.arxiv_2208_10234.tendsto_asdm_localAverageIter`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section II-A–B (`subsect:ASDMdesc`, `subsect:ASDMrec`, `eq:ttransform`, `eq:IFdynrange`,
  `eq:rec_local_av`): ASDM trigger equations, dynamic range condition, and iterative local-average
  sinc reconstruction.
- Section III-C (`subsect:new_encoder`, `eq:mod-IF`, `eq:nonunif_sampling`, `eq:expanded_Z`):
  integrated MEDS sample equations.
- Section IV-C (`eq:ISIbounds`): inter-spike spacing bounds `2δ/(b+λ) ≤ t_{k+1} - t_k ≤ 2δ/(b-λ)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: ASDM Trigger Sequence Existence, Uniqueness, and Spacing Bounds -/

private lemma integral_signed_add_bias_continuous {x : ℝ → ℝ}
    (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u) (sgn b a : ℝ) :
    Continuous (fun u : ℝ ↦ ∫ s in a..u, (sgn * x s + b)) :=
  intervalIntegral.continuous_primitive
    (fun u v ↦ ((hint u v).const_mul sgn).add intervalIntegrable_const) a

private lemma integral_signed_add_bias_bounds {c b sgn : ℝ} {x : ℝ → ℝ}
    (hsgn : sgn ∈ ({1, -1} : Set ℝ)) (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u)
    (hx : ∀ t : ℝ, |x t| ≤ c) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    (b - c) * (u₂ - u₁) ≤ (∫ s in u₁..u₂, (sgn * x s + b)) ∧
      (∫ s in u₁..u₂, (sgn * x s + b)) ≤ (b + c) * (u₂ - u₁) := by
  have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hbd : ∀ s : ℝ, |sgn * x s| ≤ c := fun s ↦ by
    rw [abs_mul, habs_sgn, one_mul]; exact hx s
  have hint_f : IntervalIntegrable (fun s ↦ sgn * x s + b) volume u₁ u₂ :=
    ((hint u₁ u₂).const_mul sgn).add intervalIntegrable_const
  have h1 := intervalIntegral.integral_mono_on (f := fun _ : ℝ ↦ b - c)
    (g := fun s ↦ sgn * x s + b) hu intervalIntegrable_const hint_f
    fun s _ ↦ by linarith [(abs_le.mp (hbd s)).1]
  have h2 := intervalIntegral.integral_mono_on (f := fun s ↦ sgn * x s + b)
    (g := fun _ : ℝ ↦ b + c) hu hint_f intervalIntegrable_const
    fun s _ ↦ by linarith [(abs_le.mp (hbd s)).2]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma exists_unique_nextTrigger {δ c b sgn : ℝ} {x : ℝ → ℝ}
    (hδ : 0 < δ) (hcb : c < b) (hsgn : sgn ∈ ({1, -1} : Set ℝ))
    (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u)
    (hx : ∀ t : ℝ, |x t| ≤ c) (a : ℝ) :
    ∃! u : ℝ, a < u ∧ (∫ s in a..u, (sgn * x s + b)) = 2 * δ := by
  have hbc_pos : 0 < b - c := sub_pos.mpr hcb
  let F : ℝ → ℝ := fun u ↦ ∫ s in a..u, (sgn * x s + b)
  have hF_cont : Continuous F := integral_signed_add_bias_continuous hint sgn b a
  have hF_mono : ∀ {u₁ u₂ : ℝ}, u₁ < u₂ → F u₁ < F u₂ := fun {u₁ u₂} hu ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s ↦ sgn * x s + b)
      (((hint a u₁).const_mul sgn).add intervalIntegrable_const)
      (((hint u₁ u₂).const_mul sgn).add intervalIntegrable_const)
    have hsub : F u₂ - F u₁ = ∫ s in u₁..u₂, (sgn * x s + b) := by dsimp only [F]; linarith
    have hbd := (integral_signed_add_bias_bounds (b := b) hsgn hint hx hu.le).1
    have hpos : 0 < (b - c) * (u₂ - u₁) := mul_pos hbc_pos (sub_pos.mpr hu)
    linarith
  let hi : ℝ := a + 2 * δ / (b - c)
  have ha_lt_hi : a < hi := by
    have hdiv_pos : 0 < 2 * δ / (b - c) := div_pos (by positivity) hbc_pos
    dsimp only [hi]; linarith
  have hFa : F a = 0 := by dsimp only [F]; simp
  have hFhi : 2 * δ ≤ F hi := by
    have hbd := (integral_signed_add_bias_bounds (b := b) hsgn hint hx ha_lt_hi.le).1
    have heq : (b - c) * (hi - a) = 2 * δ := by
      dsimp only [hi]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hbc_pos.ne']
    exact heq ▸ hbd
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    intermediate_value_Icc ha_lt_hi.le hF_cont.continuousOn ⟨by linarith [hδ], hFhi⟩
  have hu_gt : a < u := lt_of_le_of_ne hu_mem.1 fun heq ↦ by
    have h0 : F a = 2 * δ := heq ▸ hu_eq; linarith [hFa, hδ]
  refine ⟨u, ⟨hu_gt, hu_eq⟩, fun v hv ↦ ?_⟩
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · exact absurd (hv.2.trans hu_eq.symm) (hF_mono hlt).ne
  · rfl
  · exact absurd (hu_eq.trans hv.2.symm) (hF_mono hgt).ne

private lemma exists_unique_prevTrigger {δ c b sgn : ℝ} {x : ℝ → ℝ}
    (hδ : 0 < δ) (hcb : c < b) (hsgn : sgn ∈ ({1, -1} : Set ℝ))
    (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u)
    (hx : ∀ t : ℝ, |x t| ≤ c) (a : ℝ) :
    ∃! u : ℝ, u < a ∧ (∫ s in u..a, (sgn * x s + b)) = 2 * δ := by
  have hbc_pos : 0 < b - c := sub_pos.mpr hcb
  let F : ℝ → ℝ := fun u ↦ ∫ s in u..a, (sgn * x s + b)
  have hF_eq : F = fun u ↦ -∫ s in a..u, (sgn * x s + b) := by
    ext u; exact intervalIntegral.integral_symm a u
  have hF_cont : Continuous F := hF_eq ▸ (integral_signed_add_bias_continuous hint sgn b a).neg
  have hF_antimono : ∀ {u₁ u₂ : ℝ}, u₁ < u₂ → F u₂ < F u₁ := fun {u₁ u₂} hu ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s ↦ sgn * x s + b)
      (((hint u₁ u₂).const_mul sgn).add intervalIntegrable_const)
      (((hint u₂ a).const_mul sgn).add intervalIntegrable_const)
    have hsub : F u₁ - F u₂ = ∫ s in u₁..u₂, (sgn * x s + b) := by dsimp only [F]; linarith
    have hbd := (integral_signed_add_bias_bounds (b := b) hsgn hint hx hu.le).1
    have hpos : 0 < (b - c) * (u₂ - u₁) := mul_pos hbc_pos (sub_pos.mpr hu)
    linarith
  let lo : ℝ := a - 2 * δ / (b - c)
  have hlo_lt_a : lo < a := by
    have hdiv_pos : 0 < 2 * δ / (b - c) := div_pos (by positivity) hbc_pos
    dsimp only [lo]; linarith
  have hFa : F a = 0 := by dsimp only [F]; simp
  have hFlo : 2 * δ ≤ F lo := by
    have hbd := (integral_signed_add_bias_bounds (b := b) hsgn hint hx hlo_lt_a.le).1
    have heq : (b - c) * (a - lo) = 2 * δ := by
      dsimp only [lo]; rw [sub_sub_cancel, mul_div_cancel₀ _ hbc_pos.ne']
    exact heq ▸ hbd
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    intermediate_value_Icc' hlo_lt_a.le hF_cont.continuousOn ⟨by linarith [hδ], hFlo⟩
  have hu_lt : u < a := lt_of_le_of_ne hu_mem.2 fun heq ↦ by
    have h0 : F a = 2 * δ := heq ▸ hu_eq; linarith [hFa, hδ]
  refine ⟨u, ⟨hu_lt, hu_eq⟩, fun v hv ↦ ?_⟩
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · exact absurd (hu_eq.trans hv.2.symm) (hF_antimono hlt).ne
  · rfl
  · exact absurd (hv.2.trans hu_eq.symm) (hF_antimono hgt).ne

private def nextTrigger (δ b sgn : ℝ) (x : ℝ → ℝ) (a : ℝ) : ℝ := by
  classical
  exact if h : ∃ u : ℝ, a < u ∧ (∫ s in a..u, (sgn * x s + b)) = 2 * δ
    then Classical.choose h else a + 1

private def prevTrigger (δ b sgn : ℝ) (x : ℝ → ℝ) (a : ℝ) : ℝ := by
  classical
  exact if h : ∃ u : ℝ, u < a ∧ (∫ s in u..a, (sgn * x s + b)) = 2 * δ
    then Classical.choose h else a - 1

private lemma nextTrigger_spec {δ c b sgn : ℝ} {x : ℝ → ℝ}
    (hδ : 0 < δ) (hcb : c < b) (hsgn : sgn ∈ ({1, -1} : Set ℝ))
    (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u)
    (hx : ∀ t : ℝ, |x t| ≤ c) (a : ℝ) :
    a < nextTrigger δ b sgn x a ∧
      (∫ s in a..nextTrigger δ b sgn x a, (sgn * x s + b)) = 2 * δ := by
  classical
  obtain ⟨u, hu, _⟩ := exists_unique_nextTrigger hδ hcb hsgn hint hx a
  have hex : ∃ u : ℝ, a < u ∧ (∫ s in a..u, (sgn * x s + b)) = 2 * δ := ⟨u, hu⟩
  have heq : nextTrigger δ b sgn x a = Classical.choose hex := by
    rw [nextTrigger]; split_ifs with h
    · rfl
    · exact absurd hex h
  rw [heq]; exact Classical.choose_spec hex

private lemma prevTrigger_spec {δ c b sgn : ℝ} {x : ℝ → ℝ}
    (hδ : 0 < δ) (hcb : c < b) (hsgn : sgn ∈ ({1, -1} : Set ℝ))
    (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u)
    (hx : ∀ t : ℝ, |x t| ≤ c) (a : ℝ) :
    prevTrigger δ b sgn x a < a ∧
      (∫ s in prevTrigger δ b sgn x a..a, (sgn * x s + b)) = 2 * δ := by
  classical
  obtain ⟨u, hu, _⟩ := exists_unique_prevTrigger hδ hcb hsgn hint hx a
  have hex : ∃ u : ℝ, u < a ∧ (∫ s in u..a, (sgn * x s + b)) = 2 * δ := ⟨u, hu⟩
  have heq : prevTrigger δ b sgn x a = Classical.choose hex := by
    rw [prevTrigger]; split_ifs with h
    · rfl
    · exact absurd hex h
  rw [heq]; exact Classical.choose_spec hex

/-- Forward trigger sequence `asdmTriggerPos δ b x n` for nonnegative indices `n : ℕ`. -/
def asdmTriggerPos (δ b : ℝ) (x : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => nextTrigger δ b ((-1 : ℝ) ^ (n : ℤ)) x (asdmTriggerPos δ b x n)

/-- Backward trigger sequence `asdmTriggerNeg δ b x n` for negated negative indices. -/
def asdmTriggerNeg (δ b : ℝ) (x : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => prevTrigger δ b ((-1 : ℝ) ^ (-(n + 1 : ℤ))) x (asdmTriggerNeg δ b x n)

/-- Canonical bi-infinite ASDM trigger sequence `t : ℤ → ℝ` anchored at `t 0 = 0`, defined
recursively forward and backward via the `t`-transform trigger condition. -/
def asdmTriggerSeq (δ b : ℝ) (x : ℝ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then asdmTriggerPos δ b x k.toNat else asdmTriggerNeg δ b x (-k).toNat

/-- Definitional unfolding of `asdmTriggerSeq`. -/
theorem asdmTriggerSeq_def (δ b : ℝ) (x : ℝ → ℝ) (k : ℤ) :
    asdmTriggerSeq δ b x k =
      if 0 ≤ k then asdmTriggerPos δ b x k.toNat else asdmTriggerNeg δ b x (-k).toNat := by rfl

/-- Evaluation formula for `asdmTriggerSeq`. -/
@[grind =]
theorem asdmTriggerSeq_apply (δ b : ℝ) (x : ℝ → ℝ) (k : ℤ) :
    asdmTriggerSeq δ b x k =
      if 0 ≤ k then asdmTriggerPos δ b x k.toNat else asdmTriggerNeg δ b x (-k).toNat := by rfl

/-- At index `0`, `asdmTriggerSeq δ b x 0 = 0`. -/
@[simp, grind =]
theorem asdmTriggerSeq_zero (δ b : ℝ) (x : ℝ → ℝ) : asdmTriggerSeq δ b x 0 = 0 := by
  simp [asdmTriggerSeq_def]; rfl

private lemma neg_one_zpow_mem (k : ℤ) : (-1 : ℝ) ^ k ∈ ({1, -1} : Set ℝ) := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left; rw [zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
  · right
    rw [zpow_add₀ (by norm_num), zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num,
      one_zpow, zpow_one, one_mul]
    exact Set.mem_singleton (-1)

/-- Existence of the ASDM trigger sequence: whenever `0 < δ`, `c < b`, `x` is everywhere
interval-integrable, and `∀ t, |x t| ≤ c`, `asdmTriggerSeq δ b x` satisfies `IsASDMTriggerSeq`. -/
theorem isASDMTriggerSeq_asdmTriggerSeq {δ c b : ℝ} {x : ℝ → ℝ}
    (hδ : 0 < δ) (hcb : c < b) (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u)
    (hx : ∀ t : ℝ, |x t| ≤ c) :
    IsASDMTriggerSeq δ b x (asdmTriggerSeq δ b x) := by
  have hstep : ∀ k : ℤ,
      asdmTriggerSeq δ b x k < asdmTriggerSeq δ b x (k + 1) ∧
        (∫ s in asdmTriggerSeq δ b x k..asdmTriggerSeq δ b x (k + 1),
          ((-1 : ℝ) ^ k * x s + b)) = 2 * δ := by
    intro k
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have h0 : asdmTriggerSeq δ b x (n : ℤ) = asdmTriggerPos δ b x n := by
        simp [asdmTriggerSeq_def]
      have h1 : asdmTriggerSeq δ b x ((n : ℤ) + 1) = asdmTriggerPos δ b x (n + 1) := by
        have hpos : 0 ≤ (n : ℤ) + 1 := by omega
        have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
        rw [asdmTriggerSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hpos h, hto]
      rw [h0, h1, asdmTriggerPos]
      exact nextTrigger_spec hδ hcb (neg_one_zpow_mem (n : ℤ)) hint hx _
    · push Not at hk
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(k + 1))
      have hk_eq : k = -(n + 1 : ℤ) := by omega
      have h0 : asdmTriggerSeq δ b x k = asdmTriggerNeg δ b x (n + 1) := by
        have hnot : ¬ (0 ≤ k) := not_le.mpr hk
        have hto : (-k).toNat = n + 1 := by omega
        rw [asdmTriggerSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hto]
      have h1 : asdmTriggerSeq δ b x (k + 1) = asdmTriggerNeg δ b x n := by
        rcases n with _ | m
        · have hk1 : k + 1 = 0 := by omega
          rw [hk1, asdmTriggerSeq_zero]; rfl
        · have hnot : ¬ (0 ≤ k + 1) := by omega
          have hto : (-(k + 1)).toNat = m + 1 := by omega
          rw [asdmTriggerSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hto]
      rw [h0, h1, asdmTriggerNeg, hk_eq]
      exact prevTrigger_spec hδ hcb (neg_one_zpow_mem (-(n + 1 : ℤ))) hint hx _
  rw [isASDMTriggerSeq_iff_signed_integral]
  refine ⟨asdmTriggerSeq_zero δ b x, strictMono_int_of_lt_succ fun k ↦ (hstep k).1, fun k ↦ ?_⟩
  exact ⟨hint _ _, (hstep k).2⟩

/-- Uniqueness of the ASDM trigger sequence: any `t : ℤ → ℝ` satisfying `IsASDMTriggerSeq δ b x t`
is pointwise equal to `asdmTriggerSeq δ b x`, provided `0 < δ`, `c < b`, and `∀ s, |x s| ≤ c`. -/
theorem IsASDMTriggerSeq.eq_asdmTriggerSeq {δ c b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (hδ : 0 < δ) (hcb : c < b) (hint : ∀ a u : ℝ, IntervalIntegrable x volume a u)
    (hx : ∀ s : ℝ, |x s| ≤ c) (ht : IsASDMTriggerSeq δ b x t) :
    t = asdmTriggerSeq δ b x := by
  have ht0 := isASDMTriggerSeq_asdmTriggerSeq hδ hcb hint hx
  funext k
  induction k using Int.induction_on with
  | zero => rw [ht.zero, ht0.zero]
  | succ n ih =>
    obtain ⟨_, _, huniq⟩ :=
      exists_unique_nextTrigger hδ hcb (neg_one_zpow_mem (n : ℤ)) hint hx (asdmTriggerSeq δ b x n)
    have h_t : asdmTriggerSeq δ b x n < t ((n : ℤ) + 1) ∧
        (∫ s in asdmTriggerSeq δ b x n..t ((n : ℤ) + 1), ((-1 : ℝ) ^ (n : ℤ) * x s + b)) =
          2 * δ := by
      rw [← ih]; exact ⟨ht.strictMono (by omega), ht.integral_signed_add_bias_eq (n : ℤ)⟩
    have h_ref : asdmTriggerSeq δ b x n < asdmTriggerSeq δ b x ((n : ℤ) + 1) ∧
        (∫ s in asdmTriggerSeq δ b x n..asdmTriggerSeq δ b x ((n : ℤ) + 1),
          ((-1 : ℝ) ^ (n : ℤ) * x s + b)) = 2 * δ :=
      ⟨ht0.strictMono (by omega), ht0.integral_signed_add_bias_eq (n : ℤ)⟩
    exact (huniq _ h_t).trans (huniq _ h_ref).symm
  | pred n ih =>
    obtain ⟨_, _, huniq⟩ := exists_unique_prevTrigger hδ hcb (neg_one_zpow_mem (-(n : ℤ) - 1))
      hint hx (asdmTriggerSeq δ b x (-(n : ℤ)))
    have hsub : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by omega
    have h_t : t (-(n : ℤ) - 1) < asdmTriggerSeq δ b x (-(n : ℤ)) ∧
        (∫ s in t (-(n : ℤ) - 1)..asdmTriggerSeq δ b x (-(n : ℤ)),
          ((-1 : ℝ) ^ (-(n : ℤ) - 1) * x s + b)) = 2 * δ := by
      rw [← ih]; refine ⟨ht.strictMono (by omega), ?_⟩
      simpa [hsub] using ht.integral_signed_add_bias_eq (-(n : ℤ) - 1)
    have h_ref : asdmTriggerSeq δ b x (-(n : ℤ) - 1) < asdmTriggerSeq δ b x (-(n : ℤ)) ∧
        (∫ s in asdmTriggerSeq δ b x (-(n : ℤ) - 1)..asdmTriggerSeq δ b x (-(n : ℤ)),
          ((-1 : ℝ) ^ (-(n : ℤ) - 1) * x s + b)) = 2 * δ := by
      refine ⟨ht0.strictMono (by omega), ?_⟩
      simpa [hsub] using ht0.integral_signed_add_bias_eq (-(n : ℤ) - 1)
    exact (huniq _ h_t).trans (huniq _ h_ref).symm

/-- **Inter-spike spacing bounds** (`eq:ISIbounds`): for any ASDM trigger sequence `t` driven by
an input `x` bounded uniformly by `|x s| ≤ c < b` with `0 ≤ c` and `0 < δ`,
`2 * δ / (b + c) ≤ t (k + 1) - t k ≤ 2 * δ / (b - c)` for every `k : ℤ`. -/
theorem IsASDMTriggerSeq.step_bounds {δ c b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (_hδ : 0 < δ) (hcb : c < b) (hx : ∀ s : ℝ, |x s| ≤ c)
    (ht : IsASDMTriggerSeq δ b x t) (k : ℤ) :
    2 * δ / (b + c) ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ 2 * δ / (b - c) := by
  have hc0 : 0 ≤ c := (abs_nonneg (x 0)).trans (hx 0)
  have hbc_pos : 0 < b - c := sub_pos.mpr hcb
  have hbc_add : 0 < b + c := by linarith
  have hlt : t k ≤ t (k + 1) := (ht.strictMono (by omega)).le
  have hint_fn : IntervalIntegrable (fun s ↦ (-1 : ℝ) ^ k * x s + b) volume (t k) (t (k + 1)) :=
    ((ht.intervalIntegrable k).const_mul ((-1 : ℝ) ^ k)).add intervalIntegrable_const
  have habs_sgn : |(-1 : ℝ) ^ k| = 1 := by
    rcases neg_one_zpow_mem k with h1 | h1 <;> rw [h1] <;> simp
  have hbd : ∀ s : ℝ, |(-1 : ℝ) ^ k * x s| ≤ c := fun s ↦ by
    rw [abs_mul, habs_sgn, one_mul]; exact hx s
  have h1 := intervalIntegral.integral_mono_on (f := fun _ : ℝ ↦ b - c)
    (g := fun s ↦ (-1 : ℝ) ^ k * x s + b) hlt intervalIntegrable_const hint_fn
    fun s _ ↦ by linarith [(abs_le.mp (hbd s)).1]
  have h2 := intervalIntegral.integral_mono_on (f := fun s ↦ (-1 : ℝ) ^ k * x s + b)
    (g := fun _ : ℝ ↦ b + c) hlt hint_fn intervalIntegrable_const
    fun s _ ↦ by linarith [(abs_le.mp (hbd s)).2]
  simp only [intervalIntegral.integral_const, smul_eq_mul,
    ht.integral_signed_add_bias_eq k] at h1 h2
  exact ⟨(div_le_iff₀ hbc_add).mpr (by linarith), (le_div_iff₀ hbc_pos).mpr (by linarith)⟩

/-- Every ASDM trigger sequence for a bounded input `|x s| ≤ c < b` forms a separated sampling
grid with parameters `(2 * δ / (b + c), 2 * δ / (b - c))`. -/
theorem IsASDMTriggerSeq.isSeparatedSamplingGrid {δ c b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (hδ : 0 < δ) (hcb : c < b) (hx : ∀ s : ℝ, |x s| ≤ c)
    (ht : IsASDMTriggerSeq δ b x t) :
    MeasureTheory.IsSeparatedSamplingGrid (2 * δ / (b + c)) (2 * δ / (b - c)) t := by
  have hc0 : 0 ≤ c := (abs_nonneg (x 0)).trans (hx 0)
  have hbc_pos : 0 < b - c := sub_pos.mpr hcb
  have hbc_add : 0 < b + c := by linarith
  rw [MeasureTheory.isSeparatedSamplingGrid_iff]
  exact ⟨div_pos (by positivity) hbc_add,
    div_le_div_of_nonneg_left (by positivity) hbc_pos (by linarith),
    fun k ↦ ht.step_bounds hδ hcb hx k⟩

/-! ### Section 2: MEDS Sample Equations and Standalone ASDM Reconstruction -/

/-- For any continuous signal `g`, the modulo-hysteresis output `moduloHysteresisOut lam h g τ₀`
is interval-integrable on every `[a, u]`. -/
theorem intervalIntegrable_moduloHysteresisOut (lam h : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (τ₀ a u : ℝ) :
    IntervalIntegrable (moduloHysteresisOut lam h g τ₀) volume a u := by
  have heq : moduloHysteresisOut lam h g τ₀ =
      fun t ↦ g t - foldResidual lam h (moduloFoldList lam h g τ₀) t := by
    ext t; rw [moduloHysteresisOut_def, moduloResidual_def]
  rw [heq]
  exact (hg.intervalIntegrable a u).sub
    (intervalIntegrable_foldResidual lam h (moduloFoldList lam h g τ₀) a u)

/-- Sample decomposition (`eq:expanded_Z`) when all fold times are nonnegative: for
`t = asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)`,
`asdmSampleX δ b t k = primG g (t k) - primFoldResidual lam h (moduloFoldList lam h g τ₀) (t k)`.
-/
theorem asdmSampleX_moduloHysteresisOut_eq {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hpre : ∀ t ≤ τ₀, |g t| ≤ lam)
    (hfolds_nonneg : ∀ p ∈ moduloFoldList lam h g τ₀, 0 ≤ p.1) (k : ℤ) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    asdmSampleX δ b t k =
      primG g (t k) - primFoldResidual lam h (moduloFoldList lam h g τ₀) (t k) := by
  intro t
  have ht : IsASDMTriggerSeq δ b (moduloHysteresisOut lam h g τ₀) t :=
    isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
      (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀)
      (abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre)
  have heq : moduloHysteresisOut lam h g τ₀ =
      fun s ↦ g s - foldResidual lam h (moduloFoldList lam h g τ₀) s := by
    ext s; rw [moduloHysteresisOut_def, moduloResidual_def]
  rw [heq] at ht
  exact ht.asdmSampleX_eq_primG_sub_primFoldResidual hg_cont hfolds_nonneg k

/-- Unconditional first-difference MEDS sample decomposition for arbitrary `τ₀ : ℝ` (without
requiring `0 ≤ p.1`): `fwdDiff 1 (asdmSampleX δ b t) k = fwdDiff 1 (fun m ↦ primG g (t m)) k -
fwdDiff 1 (fun m ↦ primFoldResidual lam h (moduloFoldList lam h g τ₀) (t m)) k`. -/
theorem fwdDiff_one_asdmSampleX_moduloHysteresisOut_eq {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hpre : ∀ t ≤ τ₀, |g t| ≤ lam) (k : ℤ) :
    let folds := moduloFoldList lam h g τ₀
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    fwdDiff 1 (asdmSampleX δ b t) k =
      fwdDiff 1 (fun m ↦ primG g (t m)) k -
        fwdDiff 1 (fun m ↦ primFoldResidual lam h folds (t m)) k := by
  intro folds t
  have ht : IsASDMTriggerSeq δ b (moduloHysteresisOut lam h g τ₀) t :=
    isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
      (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀)
      (abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre)
  have hsub : (fun s ↦ moduloHysteresisOut lam h g τ₀ s) =
      fun s ↦ g s - foldResidual lam h folds s := by
    ext s; rw [moduloHysteresisOut_def, moduloResidual_def]
  have heq_int : (∫ s in t k..t (k + 1), moduloHysteresisOut lam h g τ₀ s) =
      (∫ s in t k..t (k + 1), g s) -
        (∫ s in t k..t (k + 1), foldResidual lam h folds s) := by
    rw [hsub]
    exact intervalIntegral.integral_sub (hg_cont.intervalIntegrable (t k) (t (k + 1)))
      (intervalIntegrable_foldResidual lam h folds (t k) (t (k + 1)))
  rw [fwdDiff_one, asdmSampleX_add_one_sub, ← ht.integral_eq k, heq_int, fwdDiff_one, fwdDiff_one,
    primG_sub_primG hg_cont, integral_foldResidual_eq_sub]

/-- **Standalone ASDM Reconstruction** (Section II-B, `eq:IFdynrange`, `eq:rec_local_av`): for any
continuous `Ω`-band-limited signal `g` (`0 < Ω`), `0 < δ`, and `supNorm g < b - 2 * δ * Ω / π`,
the trigger sequence `t := asdmTriggerSeq δ b g` satisfies `IsASDMTriggerSeq δ b g t`,
`(2 * δ / (b - supNorm g)) * Ω < π`, `asdmCharge δ b t = MeasureTheory.localAverageSeq t g`,
and `MeasureTheory.localAverageIter Ω t (asdmCharge δ b t) n` converges in `L²(ℝ)` to `g` as
`n → ∞` with explicit geometric rate
`(2 * δ * Ω / (Real.pi * (b - supNorm g))) ^ (n + 1) * ‖hg.memLp_two.toLp g‖`. -/
theorem tendsto_asdm_localAverageIter {Ω δ b : ℝ} {g : ℝ → ℝ}
    (hΩ : 0 < Ω) (hδ : 0 < δ) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hrange : supNorm g < b - 2 * δ * Ω / Real.pi) :
    let t := asdmTriggerSeq δ b g
    IsASDMTriggerSeq δ b g t ∧
      (2 * δ / (b - supNorm g)) * Ω < Real.pi ∧
      asdmCharge δ b t = MeasureTheory.localAverageSeq t g ∧
      (∃ u : ℕ → Lp ℝ 2 volume,
        (∀ n : ℕ,
          (u n : ℝ → ℝ) =ᵐ[volume] MeasureTheory.localAverageIter Ω t (asdmCharge δ b t) n ∧
          ‖hg.memLp_two.toLp g - u n‖ ≤
            (2 * δ * Ω / (Real.pi * (b - supNorm g))) ^ (n + 1) * ‖hg.memLp_two.toLp g‖) ∧
        Tendsto u atTop (𝓝 (hg.memLp_two.toLp g))) := by
  intro t
  have hpos_term : 0 < 2 * δ * Ω / Real.pi := by positivity
  have hcb : supNorm g < b := by linarith
  have hbc_pos : 0 < b - supNorm g := sub_pos.mpr hcb
  have ht : IsASDMTriggerSeq δ b g t :=
    isASDMTriggerSeq_asdmTriggerSeq hδ hcb
      (fun a u ↦ hg_cont.intervalIntegrable a u) (abs_le_supNorm hg_cont hg)
  have hgrid := ht.isSeparatedSamplingGrid hδ hcb (abs_le_supNorm hg_cont hg)
  have hgap : (2 * δ / (b - supNorm g)) * Ω < Real.pi := by
    have h1 : 2 * δ * Ω / Real.pi < b - supNorm g := by linarith
    have h2 : 2 * δ * Ω < (b - supNorm g) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hbc_pos]
    linarith
  have hchg : asdmCharge δ b t = MeasureTheory.localAverageSeq t g := by
    ext k
    rw [← ht.integral_eq k, MeasureTheory.localAverageSeq_def]
  let u : ℕ → Lp ℝ 2 volume := fun n ↦
    (MeasureTheory.isRealBandLimited_localAverageIter hΩ hgrid
      (MeasureTheory.memℓp_localAverageSeq hgrid hg.memLp_two) n).memLp_two.toLp
        (MeasureTheory.localAverageIter Ω t (MeasureTheory.localAverageSeq t g) n)
  have hu_ae : ∀ n : ℕ,
      (u n : ℝ → ℝ) =ᵐ[volume] MeasureTheory.localAverageIter Ω t (asdmCharge δ b t) n := by
    intro n
    rw [hchg]
    exact (MeasureTheory.isRealBandLimited_localAverageIter hΩ hgrid
      (MeasureTheory.memℓp_localAverageSeq hgrid hg.memLp_two) n).memLp_two.coeFn_toLp
  have hrate : ∀ n : ℕ,
      ‖hg.memLp_two.toLp g - u n‖ ≤
        (2 * δ * Ω / (Real.pi * (b - supNorm g))) ^ (n + 1) * ‖hg.memLp_two.toLp g‖ := by
    intro n
    have hbound := MeasureTheory.norm_sub_localAverageIter_le hΩ hgrid hg_cont hg n
    have heq_base : (2 * δ / (b - supNorm g)) * Ω / Real.pi =
        2 * δ * Ω / (Real.pi * (b - supNorm g)) := by
      field_simp [hbc_pos.ne', Real.pi_pos.ne']
    rwa [heq_base] at hbound
  have htend := MeasureTheory.tendsto_localAverageIter_toLp hΩ hgrid hgap hg_cont hg
  exact ⟨ht, hgap, hchg, u, fun n ↦ ⟨hu_ae n, hrate n⟩, htend⟩

end Papers.arxiv_2208_10234
