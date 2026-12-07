module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Moseley, Heather Newman, Kirk
   Pruhs, Rudy Zhou, "Robust Gittins for Stochastic Scheduling", arXiv:2504.10743 (v1),
   https://arxiv.org/abs/2504.10743v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_10743.GittinsClosedForm

/-!
# Hitting Times and Nonanticipatory Two-Job Trajectory Coupling

This module formalizes hitting times `hitTime` along continuous nondecreasing attained-work
trajectories and the pathwise nonanticipativity prefix-coincidence coupling used in the proof of
Theorem `prop: gittins_opt` (`arxiv-main.tex:229-231`).

## Main declarations

- `hitTime`: hitting time `sInf {t : ℝ | 0 ≤ t ∧ q ≤ f t}` along a continuous nondecreasing curve.
- `completionTime_lt_top_of_mem_atoms` and `work_completionTime_toReal_eq`: finiteness and work
  saturation at completion for positive-probability realizations when expected cost is finite.
- `nonanticipatory_eq_until` and `nonanticipatory_two_job_path`: any `NonanticipatoryPolicy`
  agrees up to `min T_j T_k` with the maximal-support trajectory on `{j, k}`, reducing
  pairwise delay `y_k(C_j) + y_j(C_k)` to `min(P_k, y(T_j(P_j))) + min(P_j, x(T_k(P_k)))`.

## Source correspondence

Supports the proof of `\label{prop: gittins_opt}` in `arxiv-main.tex`
(`arXiv:2504.10743v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ENNReal

namespace Papers.arxiv_2504_10743

/-! ### Hitting times along continuous nondecreasing trajectories -/

/-- Earliest nonnegative time `t` at which attained-work curve `f` reaches level `q`. -/
@[expose]
def hitTime (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ q ≤ f t}

lemma hitTime_def (f : ℝ → ℝ) (q : ℝ) :
    hitTime f q = sInf {t : ℝ | 0 ≤ t ∧ q ≤ f t} := rfl

lemma hitTime_nonneg (f : ℝ → ℝ) (q : ℝ) (hreach : ∃ T ≥ 0, q ≤ f T) :
    0 ≤ hitTime f q := by
  refine le_csInf ?_ fun t ht ↦ ht.1
  rcases hreach with ⟨T, hT0, hTq⟩
  exact ⟨T, hT0, hTq⟩

lemma hitTime_le_of_le (f : ℝ → ℝ) {q t : ℝ} (ht : 0 ≤ t) (hft : q ≤ f t) :
    hitTime f q ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, hft⟩

lemma hitTime_eq_zero_of_nonpos {f : ℝ → ℝ} (hf0 : f 0 = 0) {q : ℝ} (hq : q ≤ 0) :
    hitTime f q = 0 := by
  have hle : hitTime f q ≤ 0 := hitTime_le_of_le f le_rfl (by simpa [hf0] using hq)
  exact le_antisymm hle (hitTime_nonneg f q ⟨0, le_rfl, by simpa [hf0] using hq⟩)

lemma le_apply_hitTime {f : ℝ → ℝ} (hf_cont : Continuous f) {q : ℝ}
    (hreach : ∃ T ≥ 0, q ≤ f T) :
    q ≤ f (hitTime f q) := by
  have hclosed : IsClosed {t : ℝ | 0 ≤ t ∧ q ≤ f t} :=
    isClosed_Ici.inter (isClosed_Ici.preimage hf_cont)
  have hne : ({t : ℝ | 0 ≤ t ∧ q ≤ f t} : Set ℝ).Nonempty := by
    rcases hreach with ⟨T, hT0, hTq⟩
    exact ⟨T, hT0, hTq⟩
  exact (hclosed.csInf_mem hne ⟨0, fun _ hs ↦ hs.1⟩).2

lemma apply_hitTime_eq {f : ℝ → ℝ} (hf0 : ∀ t ≤ 0, f t = 0) (hf_cont : Continuous f) {q : ℝ}
    (hq : 0 ≤ q) (hreach : ∃ T ≥ 0, q ≤ f T) :
    f (hitTime f q) = q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [hitTime_eq_zero_of_nonpos (hf0 0 le_rfl) le_rfl, hf0 0 le_rfl]
  · have hge : q ≤ f (hitTime f q) := le_apply_hitTime hf_cont hreach
    have hpos_ht : 0 < hitTime f q := by
      have h0 : 0 ≤ hitTime f q := hitTime_nonneg f q hreach
      rcases eq_or_lt_of_le h0 with heq | hlt
      · rw [← heq, hf0 0 le_rfl] at hge
        linarith
      · exact hlt
    have hle : f (hitTime f q) ≤ q := by
      have hlim : ∀ n : ℕ,
          f (hitTime f q - (hitTime f q / 2) / ((n : ℝ) + 1)) ≤ q := by
        intro n
        set t := hitTime f q - (hitTime f q / 2) / ((n : ℝ) + 1)
        have hpos_div : 0 < (hitTime f q / 2) / ((n : ℝ) + 1) := by positivity
        have ht_lt : t < hitTime f q := by linarith
        have ht_nonneg : 0 ≤ t := by
          have h1 : (hitTime f q / 2) / ((n : ℝ) + 1) ≤ hitTime f q / 2 :=
            div_le_self (by positivity) (by linarith)
          linarith
        by_contra hgt
        push Not at hgt
        have hle' := hitTime_le_of_le f ht_nonneg hgt.le
        linarith
      have htend :
          Filter.Tendsto (fun n : ℕ ↦ hitTime f q - (hitTime f q / 2) / ((n : ℝ) + 1))
            Filter.atTop (nhds (hitTime f q)) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (hitTime f q / 2) * (1 / ((n : ℝ) + 1)))
            Filter.atTop (nhds ((hitTime f q / 2) * 0)) :=
          tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simp only [mul_zero, ← mul_div_assoc, mul_one] at h0
        simpa using tendsto_const_nhds.sub h0
      exact isClosed_Iic.mem_of_tendsto (hf_cont.continuousAt.tendsto.comp htend)
        (Filter.Eventually.of_forall hlim)
    exact le_antisymm hle hge

lemma lt_of_lt_hitTime {f : ℝ → ℝ} (hf0 : ∀ t ≤ 0, f t = 0) {q t : ℝ} (hq : 0 < q)
    (ht : t < hitTime f q) :
    f t < q := by
  by_cases ht0 : t ≤ 0
  · rwa [hf0 t ht0]
  · push Not at ht0
    by_contra hge
    push Not at hge
    have hle := hitTime_le_of_le f ht0.le hge
    linarith

lemma apply_mono_of_hitTime_lt {f₁ f₂ : ℝ → ℝ}
    (hf₁_0 : ∀ t ≤ 0, f₁ t = 0) (hf₁_mono : Monotone f₁) (hf₁_cont : Continuous f₁)
    (hf₂_0 : ∀ t ≤ 0, f₂ t = 0) (hf₂_mono : Monotone f₂) (hf₂_cont : Continuous f₂)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hr₁ : ∃ T ≥ 0, q₁ ≤ f₁ T) (hr₂ : ∃ T ≥ 0, q₂ ≤ f₂ T)
    (hlt : f₁ (hitTime f₂ q₂) < q₁) :
    q₂ ≤ f₂ (hitTime f₁ q₁) := by
  have hlt_time : hitTime f₂ q₂ < hitTime f₁ q₁ := by
    by_contra hle
    push Not at hle
    have h1 : q₁ ≤ f₁ (hitTime f₂ q₂) :=
      (apply_hitTime_eq hf₁_0 hf₁_cont hq₁ hr₁).symm ▸ hf₁_mono hle
    linarith
  have h2 : q₂ = f₂ (hitTime f₂ q₂) := (apply_hitTime_eq hf₂_0 hf₂_cont hq₂ hr₂).symm
  exact h2 ▸ hf₂_mono hlt_time.le

/-! ### Nonanticipativity trajectory coupling on two jobs -/

lemma completionTime_lt_top_of_mem_atoms {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m))
    {π : NonanticipatoryPolicy J} (hfin : expectedCost μ π ≠ ⊤)
    {P : J → ℝ} (hP : ∀ m, P m ∈ atoms (μ m)) (j : J) :
    completionTime π.y P j ≠ ⊤ := by
  classical
  have hprob : ∀ m, IsProbabilityMeasure (μ m) := fun m ↦ (hμ m).isProbabilityMeasure
  have hpos_m : ∀ m, 0 < (μ m) {P m} := fun m ↦ (mem_atoms_iff (hμ m)).mp (hP m)
  have hpos_sing : 0 < jobMeasure μ {P} := by
    rw [jobMeasure_def, Measure.pi_singleton, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun m _ ↦ (hpos_m m).ne'
  have hlt_int : (∫⁻ Q, completionTime π.y Q j ∂jobMeasure μ) < ⊤ := by
    rw [expectedCost_def] at hfin
    have hsum_lt : (∑ m : J, ∫⁻ Q, completionTime π.y Q m ∂jobMeasure μ) < ⊤ :=
      lt_top_iff_ne_top.mpr hfin
    exact lt_of_le_of_lt
      (Finset.single_le_sum (f := fun m ↦ ∫⁻ Q, completionTime π.y Q m ∂jobMeasure μ)
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)) hsum_lt
  have hmul_le : jobMeasure μ {P} * completionTime π.y P j ≤
      ∫⁻ Q, completionTime π.y Q j ∂jobMeasure μ := by
    have h1 : jobMeasure μ {P} * completionTime π.y P j =
        ∫⁻ Q in ({P} : Finset (J → ℝ)), completionTime π.y Q j ∂jobMeasure μ := by
      rw [lintegral_finset]
      simp [mul_comm]
    rw [h1]
    exact setLIntegral_le_lintegral _ _
  have hmul_lt : jobMeasure μ {P} * completionTime π.y P j < ⊤ :=
    lt_of_le_of_lt hmul_le hlt_int
  intro htop
  rw [htop, ENNReal.mul_top hpos_sing.ne'] at hmul_lt
  exact lt_irrefl ⊤ hmul_lt

lemma work_completionTime_toReal_eq {J : Type*} [Fintype J]
    {π : NonanticipatoryPolicy J} {P : J → ℝ} {j : J}
    (hP0 : 0 ≤ P j) (hfin : completionTime π.y P j ≠ ⊤) :
    π.y (completionTime π.y P j).toReal P j = P j := by
  have hle_work : P j ≤ π.y (completionTime π.y P j).toReal P j := by
    let t : NNReal := ⟨(completionTime π.y P j).toReal, ENNReal.toReal_nonneg⟩
    have ht_eq : (t : ℝ≥0∞) = completionTime π.y P j :=
      (ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg).symm.trans (ENNReal.ofReal_toReal hfin)
    exact (completionTime_le_iff π P j t).mp ht_eq.ge
  exact le_antisymm (π.cap_size _ P j hP0) hle_work

lemma nonanticipatory_eq_until {J : Type*} [Fintype J]
    (π : NonanticipatoryPolicy J) {P P' : J → ℝ} {j k : J}
    (hother : ∀ m : J, m ≠ j → m ≠ k → P m = P' m)
    (hPj_le : P j ≤ P' j) (hPk_le : P k ≤ P' k)
    (hreach : ∃ T ≥ 0, P' j ≤ π.y T P' j ∧ P' k ≤ π.y T P' k) :
    let Tj := hitTime (fun t ↦ π.y t P' j) (P j)
    let Tk := hitTime (fun t ↦ π.y t P' k) (P k)
    ∀ s ≤ min Tj Tk, π.y s P = π.y s P' := by
  intro Tj Tk
  have hreach_j : ∃ T ≥ 0, P j ≤ π.y T P' j := by
    rcases hreach with ⟨T, hT0, hTj, _⟩
    exact ⟨T, hT0, hPj_le.trans hTj⟩
  have hreach_k : ∃ T ≥ 0, P k ≤ π.y T P' k := by
    rcases hreach with ⟨T, hT0, _, hTk⟩
    exact ⟨T, hT0, hPk_le.trans hTk⟩
  have hTj0 : 0 ≤ Tj := hitTime_nonneg _ _ hreach_j
  have hTk0 : 0 ≤ Tk := hitTime_nonneg _ _ hreach_k
  by_cases hT0 : min Tj Tk ≤ 0
  · intro s hs
    have hs0 : s ≤ 0 := hs.trans hT0
    ext m
    rw [π.zero_left s hs0, π.zero_left s hs0]
  · push Not at hT0
    let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ ∀ u ≤ s, π.y u P = π.y u P'}
    let A : Set ℝ := S ∩ Iic (min Tj Tk)
    have h0A : 0 ∈ A := ⟨⟨le_rfl, fun u hu ↦ by ext m; rw [π.zero_left u hu, π.zero_left u hu]⟩,
      hT0.le⟩
    have hbdd : BddAbove A := ⟨min Tj Tk, fun _ hx ↦ hx.2⟩
    let s₀ : ℝ := sSup A
    have hs₀_nonneg : 0 ≤ s₀ := le_csSup hbdd h0A
    have hs₀_le : s₀ ≤ min Tj Tk := csSup_le ⟨0, h0A⟩ fun _ hx ↦ hx.2
    have hs₀_mem : s₀ ∈ S := by
      refine ⟨hs₀_nonneg, fun u hu ↦ ?_⟩
      rcases eq_or_lt_of_le hu with rfl | hu_lt
      · rcases eq_or_lt_of_le hs₀_nonneg with heq | hs₀_pos
        · rw [← heq]
          ext m
          rw [π.zero_left 0 le_rfl, π.zero_left 0 le_rfl]
        · ext m
          have hseq : ∀ n : ℕ, π.y (s₀ - s₀ / ((n : ℝ) + 1)) P m =
              π.y (s₀ - s₀ / ((n : ℝ) + 1)) P' m := by
            intro n
            have hlt_s₀ : s₀ - s₀ / ((n : ℝ) + 1) < s₀ := by
              have hdiv_pos : 0 < s₀ / ((n : ℝ) + 1) := by positivity
              linarith
            rcases (lt_csSup_iff hbdd ⟨0, h0A⟩).mp hlt_s₀ with ⟨s, hsA, hlt_s⟩
            exact congrFun (hsA.1.2 _ hlt_s.le) m
          have htend : Filter.Tendsto (fun n : ℕ ↦ s₀ - s₀ / ((n : ℝ) + 1))
              Filter.atTop (nhds s₀) := by
            have h1 : Filter.Tendsto (fun n : ℕ ↦ s₀ * (1 / ((n : ℝ) + 1)))
                Filter.atTop (nhds (s₀ * 0)) :=
              tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            simp only [mul_zero, ← mul_div_assoc, mul_one] at h1
            simpa using tendsto_const_nhds.sub h1
          have hP_lim : Filter.Tendsto (fun n : ℕ ↦ π.y (s₀ - s₀ / ((n : ℝ) + 1)) P m)
              Filter.atTop (nhds (π.y s₀ P m)) :=
            (π.continuous_time P m).continuousAt.tendsto.comp htend
          have hP'_lim : Filter.Tendsto (fun n : ℕ ↦ π.y (s₀ - s₀ / ((n : ℝ) + 1)) P' m)
              Filter.atTop (nhds (π.y s₀ P' m)) :=
            (π.continuous_time P' m).continuousAt.tendsto.comp htend
          have hP_lim' : Filter.Tendsto (fun n : ℕ ↦ π.y (s₀ - s₀ / ((n : ℝ) + 1)) P' m)
              Filter.atTop (nhds (π.y s₀ P m)) := hP_lim.congr hseq
          exact tendsto_nhds_unique hP_lim' hP'_lim
      · rcases (lt_csSup_iff hbdd ⟨0, h0A⟩).mp hu_lt with ⟨s, hsA, hus⟩
        exact hsA.1.2 u hus.le
    have hs₀_eq : s₀ = min Tj Tk := by
      rcases eq_or_lt_of_le hs₀_le with heq | hlt
      · exact heq
      · exfalso
        have hs₀_lt_j : s₀ < Tj := lt_of_lt_of_le hlt (min_le_left _ _)
        have hs₀_lt_k : s₀ < Tk := lt_of_lt_of_le hlt (min_le_right _ _)
        have hPj_pos : 0 < P j := by
          by_contra hle
          push Not at hle
          have h0 := hitTime_eq_zero_of_nonpos (f := fun t ↦ π.y t P' j)
            (π.zero_left 0 le_rfl P' j) hle
          change Tj = 0 at h0
          linarith
        have hPk_pos : 0 < P k := by
          by_contra hle
          push Not at hle
          have h0 := hitTime_eq_zero_of_nonpos (f := fun t ↦ π.y t P' k)
            (π.zero_left 0 le_rfl P' k) hle
          change Tk = 0 at h0
          linarith
        have hyj_lt : π.y s₀ P' j < P j :=
          lt_of_lt_hitTime (fun t ht ↦ π.zero_left t ht P' j) hPj_pos hs₀_lt_j
        have hyk_lt : π.y s₀ P' k < P k :=
          lt_of_lt_hitTime (fun t ht ↦ π.zero_left t ht P' k) hPk_pos hs₀_lt_k
        let M : Finset J := Finset.univ.filter (fun m : J ↦ π.y s₀ P' m < P m)
        have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj_lt⟩
        have hM_ne : M.Nonempty := ⟨j, hjM⟩
        set δ_gap := M.inf' hM_ne (fun m ↦ P m - π.y s₀ P' m)
        have hδ_gap : 0 < δ_gap := (Finset.lt_inf'_iff hM_ne).mpr fun m hm ↦ by
          have hm' := (Finset.mem_filter.mp hm).2
          linarith
        set δ := min (min Tj Tk - s₀) (δ_gap / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_le_T : s₀ + δ ≤ min Tj Tk := by linarith [min_le_left (min Tj Tk - s₀) (δ_gap / 2)]
        have hδ_lt_gap : δ < δ_gap := by linarith [min_le_right (min Tj Tk - s₀) (δ_gap / 2)]
        have hy_eq_s₀ : π.y s₀ P = π.y s₀ P' := hs₀_mem.2 s₀ le_rfl
        have hcond : ∀ m : J, (π.y (s₀ + δ) P m < P m ∧ π.y (s₀ + δ) P' m < P' m) ∨
            (P m = P' m ∧ P m ≤ π.y (s₀ + δ) P m) := by
          intro m
          by_cases hm : m ∈ M
          · left
            have hm_lt : π.y s₀ P' m < P m := (Finset.mem_filter.mp hm).2
            have hm_gap : δ < P m - π.y s₀ P' m :=
              lt_of_lt_of_le hδ_lt_gap (Finset.inf'_le (fun a ↦ P a - π.y s₀ P' a) hm)
            have hlipP := π.lip_job (show s₀ ≤ s₀ + δ by linarith) P m
            have hlipP' := π.lip_job (show s₀ ≤ s₀ + δ by linarith) P' m
            have hy_m : π.y s₀ P m = π.y s₀ P' m := congrFun hy_eq_s₀ m
            have hPm_le : P m ≤ P' m := by
              by_cases hmj : m = j
              · exact hmj ▸ hPj_le
              · by_cases hmk : m = k
                · exact hmk ▸ hPk_le
                · exact (hother m hmj hmk).le
            refine ⟨?_, ?_⟩
            · linarith
            · linarith
          · right
            have hkM : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hyk_lt⟩
            have hmj : m ≠ j := fun h ↦ hm (h ▸ hjM)
            have hmk : m ≠ k := fun h ↦ hm (h ▸ hkM)
            have hP_eq : P m = P' m := hother m hmj hmk
            have hge : P m ≤ π.y s₀ P' m := by
              by_contra hlt'
              push Not at hlt'
              exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt'⟩)
            have hy_m : π.y s₀ P m = π.y s₀ P' m := congrFun hy_eq_s₀ m
            refine ⟨hP_eq, ?_⟩
            exact hge.trans (hy_m ▸ π.mono_time s₀ (s₀ + δ) (by linarith) P m)
        have hstep := π.nonanticipatory (s₀ + δ) P P' hcond
        have hmemA : s₀ + δ ∈ A :=
          ⟨⟨by linarith, hstep⟩, hδ_le_T⟩
        have hle_s₀ := le_csSup hbdd hmemA
        linarith
    intro s hs
    exact hs₀_mem.2 s (hs₀_eq ▸ hs)

lemma nonanticipatory_two_job_path {J : Type*} [Fintype J]
    (π : NonanticipatoryPolicy J) {P P' : J → ℝ} {j k : J}
    (hother : ∀ m : J, m ≠ j → m ≠ k → P m = P' m)
    (hPj0 : 0 ≤ P j) (hPk0 : 0 ≤ P k) (hPj_le : P j ≤ P' j) (hPk_le : P k ≤ P' k)
    (hfin_j : completionTime π.y P j ≠ ⊤) (hfin_k : completionTime π.y P k ≠ ⊤)
    (hfin'_j : completionTime π.y P' j ≠ ⊤) (hfin'_k : completionTime π.y P' k ≠ ⊤) :
    let Cj := (completionTime π.y P j).toReal
    let Ck := (completionTime π.y P k).toReal
    let Tj := hitTime (fun t ↦ π.y t P' j) (P j)
    let Tk := hitTime (fun t ↦ π.y t P' k) (P k)
    π.y Cj P k + π.y Ck P j = min (P k) (π.y Tj P' k) + min (P j) (π.y Tk P' j) := by
  intro Cj Ck Tj Tk
  have hP'j0 : 0 ≤ P' j := hPj0.trans hPj_le
  have hP'k0 : 0 ≤ P' k := hPk0.trans hPk_le
  set C'j := (completionTime π.y P' j).toReal
  set C'k := (completionTime π.y P' k).toReal
  have hC'j_work : π.y C'j P' j = P' j := work_completionTime_toReal_eq hP'j0 hfin'_j
  have hC'k_work : π.y C'k P' k = P' k := work_completionTime_toReal_eq hP'k0 hfin'_k
  have hCj_work : π.y Cj P j = P j := work_completionTime_toReal_eq hPj0 hfin_j
  have hCk_work : π.y Ck P k = P k := work_completionTime_toReal_eq hPk0 hfin_k
  have hreach : ∃ T ≥ 0, P' j ≤ π.y T P' j ∧ P' k ≤ π.y T P' k := by
    refine ⟨max C'j C'k, le_max_of_le_left ENNReal.toReal_nonneg, ?_, ?_⟩
    · exact hC'j_work ▸ π.mono_time C'j (max C'j C'k) (le_max_left _ _) P' j
    · exact hC'k_work ▸ π.mono_time C'k (max C'j C'k) (le_max_right _ _) P' k
  have hreach_j : ∃ T ≥ 0, P j ≤ π.y T P' j := by
    rcases hreach with ⟨T, hT0, hTj, _⟩
    exact ⟨T, hT0, hPj_le.trans hTj⟩
  have hreach_k : ∃ T ≥ 0, P k ≤ π.y T P' k := by
    rcases hreach with ⟨T, hT0, _, hTk⟩
    exact ⟨T, hT0, hPk_le.trans hTk⟩
  have hTj0 : 0 ≤ Tj := hitTime_nonneg _ _ hreach_j
  have hTk0 : 0 ≤ Tk := hitTime_nonneg _ _ hreach_k
  have hTj_val : π.y Tj P' j = P j :=
    apply_hitTime_eq (fun t ht ↦ π.zero_left t ht P' j) (π.continuous_time P' j) hPj0 hreach_j
  have hTk_val : π.y Tk P' k = P k :=
    apply_hitTime_eq (fun t ht ↦ π.zero_left t ht P' k) (π.continuous_time P' k) hPk0 hreach_k
  have heq_until := nonanticipatory_eq_until π hother hPj_le hPk_le hreach
  rcases le_total Tj Tk with hle | hle
  · have hTj_eq_min : Tj = min Tj Tk := (min_eq_left hle).symm
    have hCj_le_Tj : Cj ≤ Tj := by
      have hwork : P j ≤ π.y Tj P j := by
        have hy := congrFun (heq_until Tj hTj_eq_min.le) j
        linarith [hTj_val]
      let t_nn : NNReal := ⟨Tj, hTj0⟩
      have hc := (completionTime_le_iff π P j t_nn).mpr hwork
      have hc' : (completionTime π.y P j).toReal ≤ (t_nn : ℝ) :=
        le_trans (ENNReal.toReal_mono ENNReal.coe_ne_top hc) (by simp)
      exact hc'
    have hCj_eq_Tj : Cj = Tj := by
      rcases eq_or_lt_of_le hCj_le_Tj with heq | hlt
      · exact heq
      · exfalso
        have hPj_pos : 0 < P j := by
          by_contra hle0
          push Not at hle0
          have hTj_zero : Tj = 0 := hitTime_eq_zero_of_nonpos (f := fun t ↦ π.y t P' j)
            (π.zero_left 0 le_rfl P' j) hle0
          have hCj0 : 0 ≤ Cj := ENNReal.toReal_nonneg
          linarith
        have hCj_min : Cj ≤ min Tj Tk := hlt.le.trans hTj_eq_min.le
        have hy := congrFun (heq_until Cj hCj_min) j
        have hlt_work : π.y Cj P' j < P j :=
          lt_of_lt_hitTime (fun t ht ↦ π.zero_left t ht P' j) hPj_pos hlt
        linarith
    have hTj_le_Ck : Tj ≤ Ck := by
      by_contra hlt
      push Not at hlt
      have hCk0 : 0 ≤ Ck := ENNReal.toReal_nonneg
      have hPk_pos : 0 < P k := by
        by_contra hle0
        push Not at hle0
        have hTk_zero : Tk = 0 := hitTime_eq_zero_of_nonpos (f := fun t ↦ π.y t P' k)
          (π.zero_left 0 le_rfl P' k) hle0
        linarith
      have hCk_lt_Tk : Ck < Tk := lt_of_lt_of_le hlt hle
      have hCk_min : Ck ≤ min Tj Tk := hlt.le.trans hTj_eq_min.le
      have hy := congrFun (heq_until Ck hCk_min) k
      have hlt_work : π.y Ck P' k < P k :=
        lt_of_lt_hitTime (fun t ht ↦ π.zero_left t ht P' k) hPk_pos hCk_lt_Tk
      linarith
    have hy_Cjk : π.y Cj P k = π.y Tj P' k := by
      rw [hCj_eq_Tj]
      exact congrFun (heq_until Tj hTj_eq_min.le) k
    have hy_Ckj : π.y Ck P j = P j := by
      have h1 : P j ≤ π.y Ck P j := hCj_work ▸ π.mono_time Cj Ck (hCj_eq_Tj ▸ hTj_le_Ck) P j
      exact le_antisymm (π.cap_size Ck P j hPj0) h1
    have hmin_k : min (P k) (π.y Tj P' k) = π.y Tj P' k :=
      min_eq_right (hTk_val ▸ π.mono_time Tj Tk hle P' k)
    have hmin_j : min (P j) (π.y Tk P' j) = P j :=
      min_eq_left (hTj_val ▸ π.mono_time Tj Tk hle P' j)
    rw [hy_Cjk, hy_Ckj, hmin_k, hmin_j, add_comm]
  · have hTk_eq_min : Tk = min Tj Tk := (min_eq_right hle).symm
    have hCk_le_Tk : Ck ≤ Tk := by
      have hwork : P k ≤ π.y Tk P k := by
        have hy := congrFun (heq_until Tk hTk_eq_min.le) k
        linarith [hTk_val]
      let t_nn : NNReal := ⟨Tk, hTk0⟩
      have hc := (completionTime_le_iff π P k t_nn).mpr hwork
      have hc' : (completionTime π.y P k).toReal ≤ (t_nn : ℝ) :=
        le_trans (ENNReal.toReal_mono ENNReal.coe_ne_top hc) (by simp)
      exact hc'
    have hCk_eq_Tk : Ck = Tk := by
      rcases eq_or_lt_of_le hCk_le_Tk with heq | hlt
      · exact heq
      · exfalso
        have hPk_pos : 0 < P k := by
          by_contra hle0
          push Not at hle0
          have hTk_zero : Tk = 0 := hitTime_eq_zero_of_nonpos (f := fun t ↦ π.y t P' k)
            (π.zero_left 0 le_rfl P' k) hle0
          have hCk0 : 0 ≤ Ck := ENNReal.toReal_nonneg
          linarith
        have hCk_min : Ck ≤ min Tj Tk := hlt.le.trans hTk_eq_min.le
        have hy := congrFun (heq_until Ck hCk_min) k
        have hlt_work : π.y Ck P' k < P k :=
          lt_of_lt_hitTime (fun t ht ↦ π.zero_left t ht P' k) hPk_pos hlt
        linarith
    have hTk_le_Cj : Tk ≤ Cj := by
      by_contra hlt
      push Not at hlt
      have hCj0 : 0 ≤ Cj := ENNReal.toReal_nonneg
      have hPj_pos : 0 < P j := by
        by_contra hle0
        push Not at hle0
        have hTj_zero : Tj = 0 := hitTime_eq_zero_of_nonpos (f := fun t ↦ π.y t P' j)
          (π.zero_left 0 le_rfl P' j) hle0
        linarith
      have hCj_lt_Tj : Cj < Tj := lt_of_lt_of_le hlt hle
      have hCj_min : Cj ≤ min Tj Tk := hlt.le.trans hTk_eq_min.le
      have hy := congrFun (heq_until Cj hCj_min) j
      have hlt_work : π.y Cj P' j < P j :=
        lt_of_lt_hitTime (fun t ht ↦ π.zero_left t ht P' j) hPj_pos hCj_lt_Tj
      linarith
    have hy_Ckj : π.y Ck P j = π.y Tk P' j := by
      rw [hCk_eq_Tk]
      exact congrFun (heq_until Tk hTk_eq_min.le) j
    have hy_Cjk : π.y Cj P k = P k := by
      have h1 : P k ≤ π.y Cj P k := hCk_work ▸ π.mono_time Ck Cj (hCk_eq_Tk ▸ hTk_le_Cj) P k
      exact le_antisymm (π.cap_size Cj P k hPk0) h1
    have hmin_j : min (P j) (π.y Tk P' j) = π.y Tk P' j :=
      min_eq_right (hTj_val ▸ π.mono_time Tk Tj hle P' j)
    have hmin_k : min (P k) (π.y Tj P' k) = P k :=
      min_eq_left (hTk_val ▸ π.mono_time Tk Tj hle P' k)
    rw [hy_Cjk, hy_Ckj, hmin_j, hmin_k]


end Papers.arxiv_2504_10743
