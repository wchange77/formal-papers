module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Brucks, Taposh Banerjee, Rahul Mishra,
   "Modeling and Quickest Detection of a Rapidly Approaching Object", arXiv:2303.02324 (v1),
   https://arxiv.org/abs/2303.02324v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02324.Defs

/-!
# Exploding CUSUM and Modified Generalized CUSUM Algorithms

Definitions and basic stopping-time, monotonicity, and dominance properties for the detection
procedures of Sections 3, 4.2, and 5.2 of Brucks, Banerjee, and Mishra (`arXiv:2303.02324v1`):

- Exploding Cumulative Sum (EX-CUSUM) statistic `exCusumStat` and alarm time
  `exCusumStoppingTime` (Section 3, Eqs. 204 and 217), adaptedness, stopping-time measurability,
  and threshold monotonicity (`exCusumStoppingTime_mono`, `arlFalseAlarm_exCusum_mono`).
- Exploding Shiryaev–Roberts process `exShiryaevRobertsProcess` and stopping time
  `exShiryaevRobertsStoppingTime` (Section 5.2, Eq. 436), and pathwise dominance
  `exShiryaevRobertsStoppingTime_le_exCusumStoppingTime`.
- Modified generalized CUSUM statistic `modGenCusumStat` and stopping time
  `modGenCusumStoppingTime` (Section 4.2, Eq. 311), plus exact identification with EX-CUSUM on
  log-likelihood ratios (`exCusumStat_eq_modGenCusumStat`, `exCusumStoppingTime_eq_strict_modGen`).

## Main declarations

- `Papers.arxiv_2303_02324.exCusumStat`, `Papers.arxiv_2303_02324.exCusumStoppingTime`
- `Papers.arxiv_2303_02324.exCusumStoppingTime_mono`
- `Papers.arxiv_2303_02324.arlFalseAlarm_exCusum_mono`
- `Papers.arxiv_2303_02324.measurable_exCusumStat`
- `Papers.arxiv_2303_02324.isStoppingTime_exCusumStoppingTime`
- `Papers.arxiv_2303_02324.exShiryaevRobertsProcess`
- `Papers.arxiv_2303_02324.exShiryaevRobertsStoppingTime`
- `Papers.arxiv_2303_02324.exShiryaevRobertsStoppingTime_le_exCusumStoppingTime`
- `Papers.arxiv_2303_02324.modGenCusumStat`, `Papers.arxiv_2303_02324.modGenCusumStoppingTime`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 3 (lines 201–223): Eqs. 204 and 217 and threshold monotonicity.
- `SQA_exploding_qcd.tex` Section 4.2 (lines 309–316): modified generalized CUSUM `τ_{mc}`.
- `SQA_exploding_qcd.tex` Section 5.2 (lines 431–444): exploding Shiryaev–Roberts time `τ_{esr}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

section Algorithms

variable {Ω : Type*}

/-- **EX-CUSUM detection statistic** (Section 3, Eq. 204):
`W_0 = 0`, `W_n(ω) = max_{1 ≤ k ≤ n} ∑_{i=k}^n log (f_{i-k}(X_i(ω)) / g(X_i(ω)))` for `n ≥ 1`. -/
noncomputable def exCusumStat (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω =>
    (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n))
      (fun k ↦ ∑ i ∈ Finset.Icc k (n + 1), Real.log (f (i - k) (X i ω) / g (X i ω)))

/-- Definitional unfolding of `exCusumStat`. -/
theorem exCusumStat_def (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    exCusumStat g f X n ω = match n with
      | 0 => 0
      | m + 1 => (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
          (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Real.log (f (i - k) (X i ω) / g (X i ω))) := by
  cases n <;> rfl

/-- Evaluation of `exCusumStat` at time `0`. -/
@[simp, grind =]
theorem exCusumStat_zero (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    exCusumStat g f X 0 ω = 0 := by rfl

/-- Evaluation of `exCusumStat` at time `n + 1`. -/
@[simp, grind =]
theorem exCusumStat_succ (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    exCusumStat g f X (n + 1) ω =
      (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n))
        (fun k ↦ ∑ i ∈ Finset.Icc k (n + 1), Real.log (f (i - k) (X i ω) / g (X i ω))) := by rfl

/-- **EX-CUSUM stopping time** (Section 3, Eq. 217):
`τ_{ec} = inf {n ≥ 1 : W_n > A}` in `WithTop ℕ`. -/
noncomputable def exCusumStoppingTime (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (A : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ A < exCusumStat g f X n ω})

/-- Definitional unfolding of `exCusumStoppingTime`. -/
theorem exCusumStoppingTime_def (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (A : ℝ) (ω : Ω) :
    exCusumStoppingTime g f X A ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ A < exCusumStat g f X n ω}) := by rfl

/-- `exCusumStoppingTime` is always at least `1`. -/
theorem one_le_exCusumStoppingTime (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (A : ℝ) (ω : Ω) : (1 : WithTop ℕ) ≤ exCusumStoppingTime g f X A ω := by
  rw [exCusumStoppingTime_def]
  refine le_sInf ?_
  rintro _ ⟨n, hn, rfl⟩
  exact WithTop.coe_le_coe.mpr hn.1

/-- `exCusumStoppingTime g f X A ω = ⊤` iff `exCusumStat g f X n ω ≤ A` for all `n ≥ 1`. -/
theorem exCusumStoppingTime_eq_top_iff {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {X : ℕ → Ω → ℝ}
    {A : ℝ} {ω : Ω} :
    exCusumStoppingTime g f X A ω = ⊤ ↔ ∀ n ≥ 1, exCusumStat g f X n ω ≤ A := by
  rw [exCusumStoppingTime_def, sInf_eq_top]
  constructor
  · intro h n hn
    by_contra hlt
    exact WithTop.coe_ne_top (h n ⟨n, ⟨hn, not_le.mp hlt⟩, rfl⟩)
  · intro h x hx
    rcases hx with ⟨n, ⟨hn1, hgt⟩, rfl⟩
    exact absurd hgt (not_lt.mpr (h n hn1))

/-- `exCusumStoppingTime g f X A ω ≤ n` iff there exists `1 ≤ m ≤ n` with `A < W_m(ω)`. -/
theorem exCusumStoppingTime_le_iff {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {X : ℕ → Ω → ℝ}
    {A : ℝ} {n : ℕ} {ω : Ω} :
    exCusumStoppingTime g f X A ω ≤ (n : WithTop ℕ) ↔
      ∃ m ∈ Finset.Icc 1 n, A < exCusumStat g f X m ω := by
  classical
  constructor
  · intro hle
    by_cases hemp : {m : ℕ | 1 ≤ m ∧ A < exCusumStat g f X m ω}.Nonempty
    · have hmem := Nat.sInf_mem hemp
      have hcast : (((sInf {m : ℕ | 1 ≤ m ∧ A < exCusumStat g f X m ω}) : ℕ) : WithTop ℕ) ≤
          (n : WithTop ℕ) := by
        rw [exCusumStoppingTime_def] at hle
        refine le_trans (le_sInf ?_) hle
        rintro _ ⟨m, hm, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le hm)
      have hm_le : sInf {m : ℕ | 1 ≤ m ∧ A < exCusumStat g f X m ω} ≤ n :=
        WithTop.coe_le_coe.mp hcast
      exact ⟨_, Finset.mem_Icc.mpr ⟨hmem.1, hm_le⟩, hmem.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop : exCusumStoppingTime g f X A ω = ⊤ :=
        exCusumStoppingTime_eq_top_iff.mpr fun m hm ↦ by
          by_contra hlt
          exact Set.eq_empty_iff_forall_notMem.mp hemp m ⟨hm, not_le.mp hlt⟩
      rw [htop] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top n))
  · rintro ⟨m, hm, hgt⟩
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hmem : m ∈ {k : ℕ | 1 ≤ k ∧ A < exCusumStat g f X k ω} := ⟨hm1, hgt⟩
    rw [exCusumStoppingTime_def]
    exact (sInf_le (Set.mem_image_of_mem Nat.cast hmem)).trans (WithTop.coe_le_coe.mpr hmn)

/-- Threshold monotonicity of `exCusumStoppingTime`: raising the threshold `A ≤ B` increases the
EX-CUSUM stopping time pointwise (`τ_{ec}(A) ≤ τ_{ec}(B)`, Section 3). -/
theorem exCusumStoppingTime_mono {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {X : ℕ → Ω → ℝ}
    {A B : ℝ} (hAB : A ≤ B) (ω : Ω) :
    exCusumStoppingTime g f X A ω ≤ exCusumStoppingTime g f X B ω := by
  rw [exCusumStoppingTime_def, exCusumStoppingTime_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨n, ⟨hn1, hgt⟩, rfl⟩
  exact Set.mem_image_of_mem Nat.cast ⟨hn1, hAB.trans_lt hgt⟩

/-- Threshold monotonicity of the EX-CUSUM mean time to false alarm `E_∞[τ_{ec}(A)]`
(Section 3). -/
theorem arlFalseAlarm_exCusum_mono {m0 : MeasurableSpace Ω} (P_inf : Measure Ω)
    {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {X : ℕ → Ω → ℝ} {A B : ℝ} (hAB : A ≤ B) :
    arlFalseAlarm P_inf (exCusumStoppingTime g f X A) ≤
      arlFalseAlarm P_inf (exCusumStoppingTime g f X B) := by
  rw [arlFalseAlarm_def, arlFalseAlarm_def]
  exact lintegral_mono fun ω ↦ ENat.toENNReal_mono (exCusumStoppingTime_mono hAB ω)

/-- `exCusumStat g f X n` is measurable with respect to `obsFiltration X hX n`. -/
theorem measurable_exCusumStat {m0 : MeasurableSpace Ω} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hg : Measurable g) (hf : ∀ k, Measurable (f k))
    {X : ℕ → Ω → ℝ} (hX : ∀ n ≥ 1, Measurable (X n)) (n : ℕ) :
    Measurable[obsFiltration X hX n] (exCusumStat g f X n) := by
  cases n with
  | zero =>
    have hzero : exCusumStat g f X 0 = fun _ ↦ (0 : ℝ) := funext (exCusumStat_zero g f X)
    rw [hzero]
    let _ : MeasurableSpace Ω := obsFiltration X hX 0
    exact measurable_const
  | succ m =>
    have hsucc : exCusumStat g f X (m + 1) = fun ω ↦
        (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
          (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Real.log (f (i - k) (X i ω) / g (X i ω))) :=
      funext (exCusumStat_succ g f X m)
    have hXi_all : ∀ i, 1 ≤ i → i ≤ m + 1 → Measurable[obsFiltration X hX (m + 1)] (X i) :=
      fun i hi1 him ↦ measurable_obsFiltration_of_mem_Icc hX hi1 him
    rw [hsucc]
    let _ : MeasurableSpace Ω := obsFiltration X hX (m + 1)
    have hsup_eq : (fun ω ↦ (Finset.Icc 1 (m + 1)).sup'
        (Finset.nonempty_Icc.mpr (Nat.succ_le_succ (Nat.zero_le m)))
        (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Real.log (f (i - k) (X i ω) / g (X i ω)))) =
        (Finset.Icc 1 (m + 1)).sup'
          (Finset.nonempty_Icc.mpr (Nat.succ_le_succ (Nat.zero_le m)))
          (fun k ω ↦ ∑ i ∈ Finset.Icc k (m + 1), Real.log (f (i - k) (X i ω) / g (X i ω))) := by
      ext ω; simp [Finset.sup'_apply]
    rw [hsup_eq]
    refine Finset.measurable_sup' (α := ℝ) (δ := Ω)
      (Finset.nonempty_Icc.mpr (Nat.succ_le_succ (Nat.zero_le m)))
      fun k hk ↦ Finset.measurable_fun_sum (M := ℝ) (Finset.Icc k (m + 1)) fun i hi ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hki : k ≤ i := (Finset.mem_Icc.mp hi).1
    have him : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
    have hXi : Measurable (X i) := hXi_all i (hk1.trans hki) him
    exact Real.measurable_log.comp (((hf (i - k)).comp hXi).div (hg.comp hXi))

/-- `exCusumStoppingTime g f X A` is a stopping time with respect to `obsFiltration X hX`. -/
theorem isStoppingTime_exCusumStoppingTime {m0 : MeasurableSpace Ω} {g : ℝ → ℝ}
    {f : ℕ → ℝ → ℝ} (hg : Measurable g) (hf : ∀ k, Measurable (f k))
    {X : ℕ → Ω → ℝ} (hX : ∀ n ≥ 1, Measurable (X n)) (A : ℝ) :
    IsStoppingTime (obsFiltration X hX) (exCusumStoppingTime g f X A) := by
  intro n
  have heq : {ω | exCusumStoppingTime g f X A ω ≤ (n : WithTop ℕ)} =
      ⋃ m ∈ Finset.Icc 1 n, {ω | A < exCusumStat g f X m ω} := by
    ext ω; simp [exCusumStoppingTime_le_iff]
  change MeasurableSet[obsFiltration X hX n] {ω | exCusumStoppingTime g f X A ω ≤ (n : WithTop ℕ)}
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
  have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
  refine (obsFiltration X hX).mono hmn _ ?_
  have hm_stat := measurable_exCusumStat hg hf hX m
  let _ : MeasurableSpace Ω := obsFiltration X hX m
  exact measurableSet_lt measurable_const hm_stat

/-- Exploding Shiryaev–Roberts statistic
`R_0 = 0`, `R_n(ω) = ∑_{k=1}^n ∏_{i=k}^n f_{i-k}(X_i(ω)) / g(X_i(ω))`. -/
noncomputable def exShiryaevRobertsProcess (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω =>
    ∑ k ∈ Finset.Icc 1 (n + 1), ∏ i ∈ Finset.Icc k (n + 1), f (i - k) (X i ω) / g (X i ω)

/-- Definitional unfolding of `exShiryaevRobertsProcess`. -/
theorem exShiryaevRobertsProcess_def (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    exShiryaevRobertsProcess g f X n ω = match n with
      | 0 => 0
      | m + 1 => ∑ k ∈ Finset.Icc 1 (m + 1),
          ∏ i ∈ Finset.Icc k (m + 1), f (i - k) (X i ω) / g (X i ω) := by
  cases n <;> rfl

/-- Evaluation of `exShiryaevRobertsProcess` at time `0`. -/
@[simp, grind =]
theorem exShiryaevRobertsProcess_zero (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    exShiryaevRobertsProcess g f X 0 ω = 0 := by rfl

/-- Evaluation of `exShiryaevRobertsProcess` at time `n + 1`. -/
@[simp, grind =]
theorem exShiryaevRobertsProcess_succ (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    exShiryaevRobertsProcess g f X (n + 1) ω =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ∏ i ∈ Finset.Icc k (n + 1), f (i - k) (X i ω) / g (X i ω) := by rfl

/-- Exploding Shiryaev–Roberts stopping time `τ_{esr} = inf {n ≥ 1 : R_n > B}`
(Section 5.2, Eq. 436). -/
noncomputable def exShiryaevRobertsStoppingTime (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (B : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ B < exShiryaevRobertsProcess g f X n ω})

/-- Definitional unfolding of `exShiryaevRobertsStoppingTime`. -/
theorem exShiryaevRobertsStoppingTime_def (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (B : ℝ) (ω : Ω) :
    exShiryaevRobertsStoppingTime g f X B ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ B < exShiryaevRobertsProcess g f X n ω}) := by rfl

/-- `exShiryaevRobertsStoppingTime g f X B ω = ⊤` iff `R_n(ω) ≤ B` for all `n ≥ 1`. -/
theorem exShiryaevRobertsStoppingTime_eq_top_iff {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {X : ℕ → Ω → ℝ}
    {B : ℝ} {ω : Ω} :
    exShiryaevRobertsStoppingTime g f X B ω = ⊤ ↔
      ∀ n ≥ 1, exShiryaevRobertsProcess g f X n ω ≤ B := by
  rw [exShiryaevRobertsStoppingTime_def, sInf_eq_top]
  constructor
  · intro h n hn
    by_contra hlt
    exact WithTop.coe_ne_top (h n ⟨n, ⟨hn, not_le.mp hlt⟩, rfl⟩)
  · intro h x hx
    rcases hx with ⟨n, ⟨hn1, hgt⟩, rfl⟩
    exact absurd hgt (not_lt.mpr (h n hn1))

/-- `exShiryaevRobertsStoppingTime g f X B ω ≤ n` iff there is `1 ≤ m ≤ n` with `B < R_m(ω)`. -/
theorem exShiryaevRobertsStoppingTime_le_iff {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {X : ℕ → Ω → ℝ}
    {B : ℝ} {n : ℕ} {ω : Ω} :
    exShiryaevRobertsStoppingTime g f X B ω ≤ (n : WithTop ℕ) ↔
      ∃ m ∈ Finset.Icc 1 n, B < exShiryaevRobertsProcess g f X m ω := by
  classical
  constructor
  · intro hle
    by_cases hemp : {m : ℕ | 1 ≤ m ∧ B < exShiryaevRobertsProcess g f X m ω}.Nonempty
    · have hmem := Nat.sInf_mem hemp
      have hcast : (((sInf {m : ℕ | 1 ≤ m ∧
          B < exShiryaevRobertsProcess g f X m ω}) : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := by
        rw [exShiryaevRobertsStoppingTime_def] at hle
        refine le_trans (le_sInf ?_) hle
        rintro _ ⟨m, hm, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le hm)
      have hm_le : sInf {m : ℕ | 1 ≤ m ∧ B < exShiryaevRobertsProcess g f X m ω} ≤ n :=
        WithTop.coe_le_coe.mp hcast
      exact ⟨_, Finset.mem_Icc.mpr ⟨hmem.1, hm_le⟩, hmem.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop : exShiryaevRobertsStoppingTime g f X B ω = ⊤ :=
        exShiryaevRobertsStoppingTime_eq_top_iff.mpr fun m hm ↦ by
          by_contra hlt
          exact Set.eq_empty_iff_forall_notMem.mp hemp m ⟨hm, not_le.mp hlt⟩
      rw [htop] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top n))
  · rintro ⟨m, hm, hgt⟩
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hmem : m ∈ {k : ℕ | 1 ≤ k ∧ B < exShiryaevRobertsProcess g f X k ω} := ⟨hm1, hgt⟩
    rw [exShiryaevRobertsStoppingTime_def]
    exact (sInf_le (Set.mem_image_of_mem Nat.cast hmem)).trans (WithTop.coe_le_coe.mpr hmn)

/-- Pathwise dominance `τ_{esr}(exp A) ≤ τ_{ec}(A)` (Section 5.2, Eq. 436). -/
theorem exShiryaevRobertsStoppingTime_le_exCusumStoppingTime
    {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hg : ∀ x, 0 < g x) (hf : ∀ k x, 0 < f k x) (A : ℝ) (ω : Ω) :
    exShiryaevRobertsStoppingTime g f X (Real.exp A) ω ≤ exCusumStoppingTime g f X A ω := by
  rw [exShiryaevRobertsStoppingTime_def, exCusumStoppingTime_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨n, ⟨hn1, hgt⟩, rfl⟩
  refine Set.mem_image_of_mem Nat.cast ⟨hn1, ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    rw [exCusumStat_succ] at hgt
    obtain ⟨k, hk, hsum⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
      (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Real.log (f (i - k) (X i ω) / g (X i ω)))
    rw [hsum] at hgt
    have hexp : Real.exp A <
        ∏ i ∈ Finset.Icc k (m + 1), f (i - k) (X i ω) / g (X i ω) := by
      have hpos : ∀ i ∈ Finset.Icc k (m + 1), 0 < f (i - k) (X i ω) / g (X i ω) :=
        fun i _ ↦ div_pos (hf _ _) (hg _)
      rw [← Real.exp_log (Finset.prod_pos hpos), Real.log_prod (fun i hi ↦ (hpos i hi).ne')]
      exact Real.exp_lt_exp.mpr hgt
    rw [exShiryaevRobertsProcess_succ]
    refine hexp.trans_le (Finset.single_le_sum
      (f := fun j ↦ ∏ i ∈ Finset.Icc j (m + 1), f (i - j) (X i ω) / g (X i ω))
      (fun j _ ↦ Finset.prod_nonneg fun i _ ↦ div_nonneg (hf _ _).le (hg _).le) hk)

/-- **Modified generalized CUSUM statistic** (Section 4.2, Eq. 311):
`max_{1 ≤ k ≤ n} ∑_{i=k}^n Z_{i,k}(ω)` for `n ≥ 1` (`0` for `n = 0`). -/
noncomputable def modGenCusumStat (Z : ℕ → ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω =>
    (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n))
      (fun k ↦ ∑ i ∈ Finset.Icc k (n + 1), Z i k ω)

/-- Definitional unfolding of `modGenCusumStat`. -/
theorem modGenCusumStat_def (Z : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    modGenCusumStat Z n ω = match n with
      | 0 => 0
      | m + 1 => (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
          (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Z i k ω) := by
  cases n <;> rfl

/-- Evaluation of `modGenCusumStat` at time `0`. -/
@[simp, grind =]
theorem modGenCusumStat_zero (Z : ℕ → ℕ → Ω → ℝ) (ω : Ω) : modGenCusumStat Z 0 ω = 0 := by rfl

/-- Evaluation of `modGenCusumStat` at time `n + 1`. -/
@[simp, grind =]
theorem modGenCusumStat_succ (Z : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    modGenCusumStat Z (n + 1) ω =
      (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n))
        (fun k ↦ ∑ i ∈ Finset.Icc k (n + 1), Z i k ω) := by rfl

/-- Identification of `exCusumStat g f X` with `modGenCusumStat` on log-likelihood ratios
`Z i k ω = log (f (i - k) (X i ω) / g (X i ω))`. -/
theorem exCusumStat_eq_modGenCusumStat (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    exCusumStat g f X n ω =
      modGenCusumStat (fun i k ω' ↦ Real.log (f (i - k) (X i ω') / g (X i ω'))) n ω := by
  cases n <;> simp

/-- **Modified generalized CUSUM stopping time** (Section 4.2, Eq. 311):
`τ_{mc} = inf {n ≥ 1 : max_{1 ≤ k ≤ n} ∑_{i=k}^n Z_{i,k} ≥ log γ}` in `WithTop ℕ`. -/
noncomputable def modGenCusumStoppingTime (Z : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ Real.log γ ≤ modGenCusumStat Z n ω})

/-- Definitional unfolding of `modGenCusumStoppingTime`. -/
theorem modGenCusumStoppingTime_def (Z : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (ω : Ω) :
    modGenCusumStoppingTime Z γ ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ Real.log γ ≤ modGenCusumStat Z n ω}) := by rfl

/-- `modGenCusumStoppingTime Z γ ω = ⊤` iff `modGenCusumStat Z n ω < log γ` for all `n ≥ 1`. -/
theorem modGenCusumStoppingTime_eq_top_iff {Z : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {ω : Ω} :
    modGenCusumStoppingTime Z γ ω = ⊤ ↔ ∀ n ≥ 1, modGenCusumStat Z n ω < Real.log γ := by
  rw [modGenCusumStoppingTime_def, sInf_eq_top]
  constructor
  · intro h n hn
    by_contra hle
    exact WithTop.coe_ne_top (h n ⟨n, ⟨hn, not_lt.mp hle⟩, rfl⟩)
  · intro h x hx
    rcases hx with ⟨n, ⟨hn1, hge⟩, rfl⟩
    exact absurd hge (not_le.mpr (h n hn1))

/-- `modGenCusumStoppingTime Z γ ω ≤ n` iff there is `1 ≤ m ≤ n` with
`log γ ≤ modGenCusumStat Z m ω`. -/
theorem modGenCusumStoppingTime_le_iff {Z : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {n : ℕ} {ω : Ω} :
    modGenCusumStoppingTime Z γ ω ≤ (n : WithTop ℕ) ↔
      ∃ m ∈ Finset.Icc 1 n, Real.log γ ≤ modGenCusumStat Z m ω := by
  classical
  constructor
  · intro hle
    by_cases hemp : {m : ℕ | 1 ≤ m ∧ Real.log γ ≤ modGenCusumStat Z m ω}.Nonempty
    · have hmem := Nat.sInf_mem hemp
      have hcast : (((sInf {m : ℕ | 1 ≤ m ∧
          Real.log γ ≤ modGenCusumStat Z m ω}) : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := by
        rw [modGenCusumStoppingTime_def] at hle
        refine le_trans (le_sInf ?_) hle
        rintro _ ⟨m, hm, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le hm)
      have hm_le : sInf {m : ℕ | 1 ≤ m ∧ Real.log γ ≤ modGenCusumStat Z m ω} ≤ n :=
        WithTop.coe_le_coe.mp hcast
      exact ⟨_, Finset.mem_Icc.mpr ⟨hmem.1, hm_le⟩, hmem.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop : modGenCusumStoppingTime Z γ ω = ⊤ :=
        modGenCusumStoppingTime_eq_top_iff.mpr fun m hm ↦ by
          by_contra hle'
          exact Set.eq_empty_iff_forall_notMem.mp hemp m ⟨hm, not_lt.mp hle'⟩
      rw [htop] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top n))
  · rintro ⟨m, hm, hge⟩
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hmem : m ∈ {k : ℕ | 1 ≤ k ∧ Real.log γ ≤ modGenCusumStat Z k ω} := ⟨hm1, hge⟩
    rw [modGenCusumStoppingTime_def]
    exact (sInf_le (Set.mem_image_of_mem Nat.cast hmem)).trans (WithTop.coe_le_coe.mpr hmn)

/-- Identification of `exCusumStoppingTime g f X A` with the strict-threshold `modGenCusumStat`
hitting time. -/
theorem exCusumStoppingTime_eq_strict_modGen (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (A : ℝ) (ω : Ω) :
    exCusumStoppingTime g f X A ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧
        A < modGenCusumStat (fun i k ω' ↦ Real.log (f (i - k) (X i ω') / g (X i ω'))) n ω}) := by
  simp only [exCusumStoppingTime_def, exCusumStat_eq_modGenCusumStat]

end Algorithms

end Papers.arxiv_2303_02324
