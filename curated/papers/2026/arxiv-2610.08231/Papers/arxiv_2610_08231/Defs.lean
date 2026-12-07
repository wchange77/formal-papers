module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neriah Ben David, Ori Meir, Or Ordentlich,
   "OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization",
   arXiv:2610.08231 (v1), https://arxiv.org/abs/2610.08231. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for OSFP4 Quantization (`arXiv:2610.08231v1`)

Core constellations, nearest-neighbor and multiplicatively dithered FP4 quantizers, smoothed
relative error functions, block-16 matrix partitioning, diagonal smoothing operators, and
closed-form RTN and SIC quadratic loss functions from `arXiv:2610.08231v1`.

## Main declarations

- `Papers.arxiv_2610_08231.fp4Constellation`: the 15-point FP4 E2M1 constellation
  `{0, ±1/2, ±1, ±3/2, ±2, ±3, ±4, ±6}`.
- `Papers.arxiv_2610_08231.e4m3PosConstellation` and `cScalePlus`: the positive OCP FP8 E4M3
  scale constellation (maximum `448`) and local search window `[γ / 1.2, γ / 0.3]`.
- `Papers.arxiv_2610_08231.eInftyM1Constellation`: the infinite-exponent 1-bit-mantissa
  constellation `{0} ∪ {±2^k, ±(3/2)·2^k : k ∈ ℤ}`.
- `Papers.arxiv_2610_08231.IsNearestPoint`, `IsTieAwayNearestPoint`, `qFP4`, `qFP4Vec`, `qInfty`:
  nearest-neighbor quantizers into `fp4Constellation` and `eInftyM1Constellation`.
- `Papers.arxiv_2610_08231.qTildeFP4`, `randQFP4`, `phi`, `phiExact`, `gFP4`, `gInfty`,
  `phiMin`, `fp4PlateauInterval`: multiplicatively dithered FP4 quantizer and normalized MSE.
- `Papers.arxiv_2610_08231.blockIdx`, `weightBlock`, `actBlock`, `smoothingMatrix`, `sigmaX`,
  `lossWRTNBlock`, `lossXRTNBlock`, `lossWSICBlock`, `lossWRTN`, `lossWSIC`, `lossXRTN`,
  `lossWRTN_XRTN`, `lossWSIC_XRTN`: block-16 matrix partitioning and OSFP4 loss functions.

## Source correspondence

- `\label{eq:CscaleDef}` (`OSFP4_Arxiv_main.tex:92`): `fp4Constellation`, `qFP4`.
- `\label{eq:QtDef}` (`OSFP4_Arxiv_main.tex:101-108`): `qTildeFP4`, `randQFP4`, `phi`, `phiMin`,
  `fp4PlateauInterval`.
- `\label{prop:phi-log-integral}` (`OSFP4_Arxiv_main.tex:330-366`): `gFP4`,
  `eInftyM1Constellation`, `qInfty`, `gInfty`.
- `\label{eq:scaledMatsIntro}`–`\label{eq:PrdictedLossWSICXRTN}`
  (`OSFP4_Arxiv_main.tex:134-240`, `1100-1281`): `e4m3PosConstellation`, `cScalePlus`, `blockIdx`,
  `weightBlock`, `actBlock`, `smoothingMatrix`, `sigmaX`, `lossWRTNBlock`, `lossXRTNBlock`,
  `lossWSICBlock`, `lossWRTN`, `lossWSIC`, `lossXRTN`, `lossWRTN_XRTN`, `lossWSIC_XRTN`.

## Formalization Notes

See `README.md#formalization-notes` for a note on the Cholesky conditioning direction in the
prose justification of `U_ℓ(r)^2 ≤ σ^2_{X_ℓ}(r)` (`OSFP4_Arxiv_main.tex:231`, `:1272`).
-/

public section

namespace Papers.arxiv_2610_08231

open MeasureTheory
open scoped Matrix

/-! ### Nearest-neighbor predicate and uniqueness under tie-breaking away from zero -/

/-- `IsNearestPoint S x c` states that `c ∈ S` minimizes `|x - c'|` over `c' ∈ S`. -/
def IsNearestPoint (S : Set ℝ) (x c : ℝ) : Prop :=
  c ∈ S ∧ ∀ c' ∈ S, |x - c| ≤ |x - c'|

@[simp, grind =]
theorem isNearestPoint_iff (S : Set ℝ) (x c : ℝ) :
    IsNearestPoint S x c ↔ c ∈ S ∧ ∀ c' ∈ S, |x - c| ≤ |x - c'| := by
  rfl

/-- `IsTieAwayNearestPoint S x c` refines `IsNearestPoint S x c` by selecting, among tied nearest
neighbors in `S`, one of largest magnitude `|c|`. Whenever `0 ∈ S`, this uniquely determines `c`
for every `x : ℝ`. -/
def IsTieAwayNearestPoint (S : Set ℝ) (x c : ℝ) : Prop :=
  IsNearestPoint S x c ∧ ∀ c' ∈ S, |x - c'| ≤ |x - c| → |c'| ≤ |c|

@[simp, grind =]
theorem isTieAwayNearestPoint_iff (S : Set ℝ) (x c : ℝ) :
    IsTieAwayNearestPoint S x c ↔
      IsNearestPoint S x c ∧ ∀ c' ∈ S, |x - c'| ≤ |x - c| → |c'| ≤ |c| := by
  rfl

/-- Uniqueness of nearest-neighbor selection with tie-breaking away from zero on any set `S ⊆ ℝ`
containing `0`. -/
theorem IsTieAwayNearestPoint.unique {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) {x c₁ c₂ : ℝ}
    (h₁ : IsTieAwayNearestPoint S x c₁) (h₂ : IsTieAwayNearestPoint S x c₂) :
    c₁ = c₂ := by
  have hdist₁ : |x - c₁| ≤ |x - c₂| := h₁.1.2 c₂ h₂.1.1
  have hdist₂ : |x - c₂| ≤ |x - c₁| := h₂.1.2 c₁ h₁.1.1
  have hdist : |x - c₁| = |x - c₂| := le_antisymm hdist₁ hdist₂
  have habs : |c₁| = |c₂| := le_antisymm (h₂.2 c₁ h₁.1.1 hdist₁) (h₁.2 c₂ h₂.1.1 hdist₂)
  rcases abs_eq_abs.mp habs with h | h
  · exact h
  · subst h
    have hsq : (x - -c₂) ^ 2 = (x - c₂) ^ 2 := by
      rw [← sq_abs (x - -c₂), ← sq_abs (x - c₂), hdist]
    have hmul : x * c₂ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hx0 | hc0
    · subst hx0
      have hc₂0 : |0 - c₂| ≤ |0 - 0| := h₂.1.2 0 h0
      have hc₂ : c₂ = 0 := by simpa using hc₂0
      simp [hc₂]
    · simp [hc0]

/-- Squared quantization error `(x - c)^2` depends only on `IsNearestPoint S x c` and is
completely independent of how ties are broken. -/
theorem IsNearestPoint.sq_sub_eq {S : Set ℝ} {x c₁ c₂ : ℝ}
    (h₁ : IsNearestPoint S x c₁) (h₂ : IsNearestPoint S x c₂) :
    (x - c₁) ^ 2 = (x - c₂) ^ 2 := by
  have hdist : |x - c₁| = |x - c₂| := le_antisymm (h₁.2 c₂ h₂.1) (h₂.2 c₁ h₁.1)
  rw [← sq_abs (x - c₁), ← sq_abs (x - c₂), hdist]

/-! ### FP4 E2M1 constellation and deterministic quantizer `Q_FP4` -/

/-- The 15-point FP4 E2M1 constellation
`C_FP4 = {0, ±1/2, ±1, ±3/2, ±2, ±3, ±4, ±6}`. -/
noncomputable def fp4Constellation : Finset ℝ :=
  {0, (1 / 2 : ℝ), -(1 / 2 : ℝ), 1, -1, (3 / 2 : ℝ), -(3 / 2 : ℝ), 2, -2, 3, -3, 4, -4, 6, -6}

theorem fp4Constellation_def :
    fp4Constellation =
      {0, (1 / 2 : ℝ), -(1 / 2 : ℝ), 1, -1, (3 / 2 : ℝ), -(3 / 2 : ℝ),
        2, -2, 3, -3, 4, -4, 6, -6} := by
  rfl

@[simp]
theorem zero_mem_fp4Constellation : (0 : ℝ) ∈ fp4Constellation := by
  simp [fp4Constellation]

theorem fp4Constellation_nonempty : fp4Constellation.Nonempty :=
  ⟨0, zero_mem_fp4Constellation⟩

private theorem neg_mem_fp4Constellation {c : ℝ} (hc : c ∈ fp4Constellation) :
    -c ∈ fp4Constellation := by
  simp only [fp4Constellation, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num

@[simp]
theorem neg_mem_fp4Constellation_iff {c : ℝ} :
    -c ∈ fp4Constellation ↔ c ∈ fp4Constellation :=
  ⟨fun h ↦ by simpa using neg_mem_fp4Constellation h, neg_mem_fp4Constellation⟩

theorem card_fp4Constellation : fp4Constellation.card = 15 := by
  rw [fp4Constellation_def]
  repeat (rw [Finset.card_insert_of_notMem]; swap; · simp; norm_num)
  simp

theorem le_six_of_mem_fp4Constellation {c : ℝ} (hc : c ∈ fp4Constellation) : c ≤ 6 := by
  simp only [fp4Constellation, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num

theorem abs_le_six_of_mem_fp4Constellation {c : ℝ} (hc : c ∈ fp4Constellation) : |c| ≤ 6 := by
  rw [abs_le]
  refine ⟨?_, le_six_of_mem_fp4Constellation hc⟩
  have hneg : -c ≤ 6 := le_six_of_mem_fp4Constellation (neg_mem_fp4Constellation_iff.mpr hc)
  linarith

theorem six_mem_fp4Constellation : (6 : ℝ) ∈ fp4Constellation := by
  simp [fp4Constellation]

private theorem exists_tieAwayNearest_finset {S : Finset ℝ} (hne : S.Nonempty) (x : ℝ) :
    ∃ c : ℝ, IsTieAwayNearestPoint (S : Set ℝ) x c := by
  classical
  obtain ⟨c₀, hc₀, hmin⟩ := S.exists_min_image (fun c ↦ |x - c|) hne
  let M : Finset ℝ := S.filter (fun c ↦ |x - c| ≤ |x - c₀|)
  have hMne : M.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, le_rfl⟩⟩
  obtain ⟨c₁, hc₁M, hmax⟩ := M.exists_max_image (fun c ↦ |c|) hMne
  rcases Finset.mem_filter.mp hc₁M with ⟨hc₁S, hc₁le⟩
  refine ⟨c₁, ⟨hc₁S, fun c' hc' ↦ le_trans hc₁le (hmin c' hc')⟩, fun c' hc' hle ↦ ?_⟩
  exact hmax c' (Finset.mem_filter.mpr ⟨hc', le_trans hle hc₁le⟩)

/-- Deterministic nearest-neighbor quantizer `Q_FP4(x) = argmin_{x̂ ∈ C_FP4} |x - x̂|` (with ties
broken away from zero so `Q_FP4(-x) = -Q_FP4(x)` holds pointwise). -/
noncomputable def qFP4 (x : ℝ) : ℝ :=
  Classical.choose (exists_tieAwayNearest_finset fp4Constellation_nonempty x)

/-- `qFP4 x` satisfies `IsTieAwayNearestPoint (fp4Constellation : Set ℝ) x (qFP4 x)`. -/
theorem isTieAwayNearestPoint_qFP4 (x : ℝ) :
    IsTieAwayNearestPoint (fp4Constellation : Set ℝ) x (qFP4 x) :=
  Classical.choose_spec (exists_tieAwayNearest_finset fp4Constellation_nonempty x)

/-- `qFP4 x` is a nearest neighbor of `x` in `fp4Constellation`. -/
theorem isNearestPoint_qFP4 (x : ℝ) :
    IsNearestPoint (fp4Constellation : Set ℝ) x (qFP4 x) :=
  (isTieAwayNearestPoint_qFP4 x).1

@[simp]
theorem qFP4_mem (x : ℝ) : qFP4 x ∈ fp4Constellation :=
  (isNearestPoint_qFP4 x).1

theorem abs_sub_qFP4_le {x c : ℝ} (hc : c ∈ fp4Constellation) :
    |x - qFP4 x| ≤ |x - c| :=
  (isNearestPoint_qFP4 x).2 c hc

theorem qFP4_eq_of_isTieAwayNearestPoint {x c : ℝ}
    (hc : IsTieAwayNearestPoint (fp4Constellation : Set ℝ) x c) :
    qFP4 x = c :=
  IsTieAwayNearestPoint.unique zero_mem_fp4Constellation (isTieAwayNearestPoint_qFP4 x) hc

@[simp]
theorem qFP4_zero : qFP4 0 = 0 := by
  apply qFP4_eq_of_isTieAwayNearestPoint
  refine ⟨⟨zero_mem_fp4Constellation, fun c _ ↦ by simp⟩, fun c _ h ↦ ?_⟩
  have hc0 : c = 0 := by simpa using h
  simp [hc0]

theorem qFP4_eq_self_of_mem {c : ℝ} (hc : c ∈ fp4Constellation) : qFP4 c = c := by
  apply qFP4_eq_of_isTieAwayNearestPoint
  refine ⟨⟨hc, fun c' _ ↦ by simp⟩, fun c' _ h ↦ ?_⟩
  have h0 : |c - c'| ≤ 0 := by simpa using h
  have heq : c' = c := by
    have : c - c' = 0 := abs_nonpos_iff.mp h0
    linarith
  simp [heq]

@[simp]
theorem qFP4_neg (x : ℝ) : qFP4 (-x) = -qFP4 x := by
  apply qFP4_eq_of_isTieAwayNearestPoint
  have h := isTieAwayNearestPoint_qFP4 x
  refine ⟨⟨neg_mem_fp4Constellation_iff.mpr h.1.1, fun c' hc' ↦ ?_⟩, fun c' hc' hle ↦ ?_⟩
  · have hc'neg : -c' ∈ (fp4Constellation : Set ℝ) := neg_mem_fp4Constellation_iff.mpr hc'
    have h1 := h.1.2 (-c') hc'neg
    calc |-x - -qFP4 x| = |x - qFP4 x| := by rw [← abs_neg]; ring_nf
      _ ≤ |x - -c'| := h1
      _ = |-x - c'| := by rw [← abs_neg]; ring_nf
  · have hc'neg : -c' ∈ (fp4Constellation : Set ℝ) := neg_mem_fp4Constellation_iff.mpr hc'
    have hle' : |x - -c'| ≤ |x - qFP4 x| := by
      calc |x - -c'| = |-x - c'| := by rw [← abs_neg]; ring_nf
        _ ≤ |-x - -qFP4 x| := hle
        _ = |x - qFP4 x| := by rw [← abs_neg]; ring_nf
    simpa using h.2 (-c') hc'neg hle'

/-- Coordinatewise deterministic FP4 quantizer on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def qFP4Vec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ qFP4 (x i))

theorem qFP4Vec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    qFP4Vec x = WithLp.toLp 2 (fun i ↦ qFP4 (x i)) := by
  rfl

@[simp]
theorem qFP4Vec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    qFP4Vec x i = qFP4 (x i) := by
  rfl

/-! ### Positive OCP FP8 E4M3 scale constellation `C_scale` -/

/-- Positive OCP FP8 E4M3 scale constellation `C_scale`, consisting of the 7 positive subnormals
`m · 2⁻⁹` (`1 ≤ m ≤ 7`) and the 119 positive normal values `(1 + m / 8) · 2^(e - 7)`
(`1 ≤ e ≤ 15`, `0 ≤ m ≤ 7`, `(e, m) ≠ (15, 7)`), with maximum `448`. -/
noncomputable def e4m3PosConstellation : Finset ℝ :=
  (Finset.Icc (1 : ℕ) 7).image (fun m : ℕ ↦ (m : ℝ) * (2 : ℝ) ^ (-9 : ℤ)) ∪
    (((Finset.Icc (1 : ℕ) 15 ×ˢ Finset.range 8).filter
      (fun em : ℕ × ℕ ↦ ¬(em.1 = 15 ∧ em.2 = 7))).image
      (fun em : ℕ × ℕ ↦ (1 + (em.2 : ℝ) / 8) * (2 : ℝ) ^ ((em.1 : ℤ) - 7)))

theorem e4m3PosConstellation_def :
    e4m3PosConstellation =
      (Finset.Icc (1 : ℕ) 7).image (fun m : ℕ ↦ (m : ℝ) * (2 : ℝ) ^ (-9 : ℤ)) ∪
        (((Finset.Icc (1 : ℕ) 15 ×ˢ Finset.range 8).filter
          (fun em : ℕ × ℕ ↦ ¬(em.1 = 15 ∧ em.2 = 7))).image
          (fun em : ℕ × ℕ ↦ (1 + (em.2 : ℝ) / 8) * (2 : ℝ) ^ ((em.1 : ℤ) - 7))) := by
  rfl

theorem pos_of_mem_e4m3PosConstellation {c : ℝ} (hc : c ∈ e4m3PosConstellation) : 0 < c := by
  rw [e4m3PosConstellation_def, Finset.mem_union] at hc
  rcases hc with hsub | hnorm
  · rcases Finset.mem_image.mp hsub with ⟨m, hm, rfl⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hm1
    exact mul_pos hmpos (by norm_num)
  · rcases Finset.mem_image.mp hnorm with ⟨⟨e, m⟩, _, rfl⟩
    have hmpos : (0 : ℝ) < 1 + (m : ℝ) / 8 := by positivity
    exact mul_pos hmpos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)

theorem one_mem_e4m3PosConstellation : (1 : ℝ) ∈ e4m3PosConstellation := by
  rw [e4m3PosConstellation_def, Finset.mem_union]
  right
  refine Finset.mem_image.mpr ⟨(7, 0), ?_, by norm_num⟩
  simp

theorem max_val_mem_e4m3PosConstellation : (448 : ℝ) ∈ e4m3PosConstellation := by
  rw [e4m3PosConstellation_def, Finset.mem_union]
  right
  refine Finset.mem_image.mpr ⟨(15, 6), ?_, by norm_num⟩
  simp

theorem le_max_of_mem_e4m3PosConstellation {c : ℝ} (hc : c ∈ e4m3PosConstellation) :
    c ≤ 448 := by
  rw [e4m3PosConstellation_def, Finset.mem_union] at hc
  rcases hc with hsub | hnorm
  · rcases Finset.mem_image.mp hsub with ⟨m, hm, rfl⟩
    have hm7 : (m : ℝ) ≤ 7 := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    norm_num
    linarith
  · rcases Finset.mem_image.mp hnorm with ⟨⟨e, m⟩, hem, rfl⟩
    rcases Finset.mem_filter.mp hem with ⟨hem_prod, hnot⟩
    rcases Finset.mem_product.mp hem_prod with ⟨he, hm⟩
    have he15 : e ≤ 15 := (Finset.mem_Icc.mp he).2
    have hm7 : m ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases he_eq : e = 15
    · subst he_eq
      have hm6 : m ≤ 6 := by omega
      have hm_real : (m : ℝ) ≤ 6 := by exact_mod_cast hm6
      norm_num
      linarith
    · have he14 : (e : ℤ) - 7 ≤ 7 := by omega
      have hzpow : (2 : ℝ) ^ ((e : ℤ) - 7) ≤ (2 : ℝ) ^ (7 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) he14
      have hm_real : 1 + (m : ℝ) / 8 ≤ 1 + 7 / 8 := by
        have : (m : ℝ) ≤ 7 := by exact_mod_cast hm7
        linarith
      have hnonneg : 0 ≤ (2 : ℝ) ^ ((e : ℤ) - 7) := zpow_nonneg (by norm_num) _
      nlinarith [(by norm_num : (2 : ℝ) ^ (7 : ℤ) = 128)]

/-- Candidate E4M3 scale window `C_scale^+(γ) = C_scale ∩ [γ / 1.2, γ / 0.3]`. -/
noncomputable def cScalePlus (γ : ℝ) : Finset ℝ :=
  e4m3PosConstellation.filter (fun c ↦ γ / 1.2 ≤ c ∧ c ≤ γ / 0.3)

theorem cScalePlus_def (γ : ℝ) :
    cScalePlus γ = e4m3PosConstellation.filter (fun c ↦ γ / 1.2 ≤ c ∧ c ≤ γ / 0.3) := by
  rfl

@[simp, grind =]
theorem mem_cScalePlus_iff {γ c : ℝ} :
    c ∈ cScalePlus γ ↔ c ∈ e4m3PosConstellation ∧ γ / 1.2 ≤ c ∧ c ≤ γ / 0.3 := by
  exact Finset.mem_filter

/-! ### Infinite-exponent constellation `C_{E∞M1}` and quantizer `Q_∞` -/

/-- Infinite-exponent 1-bit-mantissa constellation
`C_{E∞M1} = {0} ∪ {±2^k, ±(3/2)·2^k : k ∈ ℤ}`. -/
def eInftyM1Constellation : Set ℝ :=
  {c : ℝ | c = 0 ∨ ∃ k : ℤ,
    c = (2 : ℝ) ^ k ∨ c = -(2 : ℝ) ^ k ∨
    c = (3 / 2 : ℝ) * (2 : ℝ) ^ k ∨ c = -((3 / 2 : ℝ) * (2 : ℝ) ^ k)}

theorem mem_eInftyM1Constellation_iff {c : ℝ} :
    c ∈ eInftyM1Constellation ↔
      c = 0 ∨ ∃ k : ℤ,
        c = (2 : ℝ) ^ k ∨ c = -(2 : ℝ) ^ k ∨
        c = (3 / 2 : ℝ) * (2 : ℝ) ^ k ∨ c = -((3 / 2 : ℝ) * (2 : ℝ) ^ k) := by
  rfl

@[simp]
theorem zero_mem_eInftyM1Constellation : (0 : ℝ) ∈ eInftyM1Constellation :=
  Or.inl rfl

@[simp]
theorem neg_mem_eInftyM1Constellation_iff {c : ℝ} :
    -c ∈ eInftyM1Constellation ↔ c ∈ eInftyM1Constellation := by
  constructor <;> intro h
  · rcases h with h0 | ⟨k, hk | hk | hk | hk⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨k, Or.inr (Or.inl (by linarith))⟩
    · exact Or.inr ⟨k, Or.inl (by linarith)⟩
    · exact Or.inr ⟨k, Or.inr (Or.inr (Or.inr (by linarith)))⟩
    · exact Or.inr ⟨k, Or.inr (Or.inr (Or.inl (by linarith)))⟩
  · rcases h with rfl | ⟨k, rfl | rfl | rfl | rfl⟩
    · simp
    · exact Or.inr ⟨k, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨k, Or.inl (neg_neg _)⟩
    · exact Or.inr ⟨k, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact Or.inr ⟨k, Or.inr (Or.inr (Or.inl (neg_neg _)))⟩

theorem zpow_two_mul_mem_eInftyM1Constellation {c : ℝ} (hc : c ∈ eInftyM1Constellation) (z : ℤ) :
    (2 : ℝ) ^ z * c ∈ eInftyM1Constellation := by
  rcases hc with rfl | ⟨k, rfl | rfl | rfl | rfl⟩
  · simp
  · exact Or.inr ⟨z + k, Or.inl (by rw [zpow_add₀ (by norm_num)])⟩
  · exact Or.inr ⟨z + k, Or.inr (Or.inl (by rw [zpow_add₀ (by norm_num)]; ring))⟩
  · refine Or.inr ⟨z + k, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [zpow_add₀ (by norm_num)]; ring
  · refine Or.inr ⟨z + k, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [zpow_add₀ (by norm_num)]; ring

theorem fp4Constellation_subset_eInftyM1Constellation :
    (fp4Constellation : Set ℝ) ⊆ eInftyM1Constellation := by
  intro c hc
  simp only [fp4Constellation, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨-1, Or.inl (by norm_num)⟩
  · exact Or.inr ⟨-1, Or.inr (Or.inl (by norm_num))⟩
  · exact Or.inr ⟨0, Or.inl (by norm_num)⟩
  · exact Or.inr ⟨0, Or.inr (Or.inl (by norm_num))⟩
  · exact Or.inr ⟨0, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact Or.inr ⟨0, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · exact Or.inr ⟨1, Or.inl (by norm_num)⟩
  · exact Or.inr ⟨1, Or.inr (Or.inl (by norm_num))⟩
  · exact Or.inr ⟨1, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact Or.inr ⟨1, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · exact Or.inr ⟨2, Or.inl (by norm_num)⟩
  · exact Or.inr ⟨2, Or.inr (Or.inl (by norm_num))⟩
  · exact Or.inr ⟨2, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact Or.inr ⟨2, Or.inr (Or.inr (Or.inr (by norm_num)))⟩

private theorem exists_tieAwayNearest_eInftyM1_binade {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y < 2) :
    ∃ c : ℝ, IsTieAwayNearestPoint eInftyM1Constellation y c := by
  let F : Finset ℝ := {(3 / 4 : ℝ), 1, (3 / 2 : ℝ), 2}
  have h1F : (1 : ℝ) ∈ F := by simp [F]
  have h32F : (3 / 2 : ℝ) ∈ F := by simp [F]
  have h2F : (2 : ℝ) ∈ F := by simp [F]
  have hF_sub : (F : Set ℝ) ⊆ eInftyM1Constellation := by
    intro c hc
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨-1, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
    · exact Or.inr ⟨0, Or.inl (by norm_num)⟩
    · exact Or.inr ⟨0, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
    · exact Or.inr ⟨1, Or.inl (by norm_num)⟩
  obtain ⟨c, hc⟩ := exists_tieAwayNearest_finset (S := F) ⟨1, h1F⟩ y
  have hc_close : |y - c| ≤ 1 / 4 := by
    by_cases h1 : y ≤ 5 / 4
    · calc |y - c| ≤ |y - 1| := hc.1.2 1 h1F
        _ ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    · by_cases h2 : y ≤ 7 / 4
      · calc |y - c| ≤ |y - 3 / 2| := hc.1.2 (3 / 2) h32F
          _ ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
      · calc |y - c| ≤ |y - 2| := hc.1.2 2 h2F
          _ ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
  have h_mem_F : ∀ c' ∈ eInftyM1Constellation, |y - c'| ≤ 1 / 4 → c' ∈ F := by
    intro c' hc' hdist
    have hc'_pos : 3 / 4 ≤ c' ∧ c' ≤ 9 / 4 := by
      rw [abs_le] at hdist; constructor <;> linarith
    rcases hc' with rfl | ⟨k, rfl | rfl | rfl | rfl⟩
    · linarith
    · by_cases hk0 : k ≤ -1
      · have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk0
        norm_num at this; linarith
      · by_cases hk2 : 2 ≤ k
        · have : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hk2
          norm_num at this; linarith
        · have hk_cases : k = 0 ∨ k = 1 := by omega
          rcases hk_cases with rfl | rfl <;> simp [F]
    · have : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      linarith
    · by_cases hk_lt : k ≤ -2
      · have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk_lt
        norm_num at this; linarith
      · by_cases hk_gt : 1 ≤ k
        · have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hk_gt
          norm_num at this; linarith
        · have hk_cases : k = -1 ∨ k = 0 := by omega
          rcases hk_cases with rfl | rfl <;> (norm_num; simp [F])
    · have : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      nlinarith
  refine ⟨c, ⟨hF_sub hc.1.1, fun c' hc' ↦ ?_⟩, fun c' hc' hle ↦ ?_⟩
  · by_cases hdist : |y - c'| ≤ 1 / 4
    · exact hc.1.2 c' (h_mem_F c' hc' hdist)
    · linarith
  · exact hc.2 c' (h_mem_F c' hc' (le_trans hle hc_close)) hle

private theorem exists_tieAwayNearest_eInftyM1_pos {x : ℝ} (hx : 0 < x) :
    ∃ c : ℝ, IsTieAwayNearestPoint eInftyM1Constellation x c := by
  let k : ℤ := ⌊Real.logb 2 x⌋
  have hk_le : (k : ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have hk_lt : Real.logb 2 x < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h2k_le : (2 : ℝ) ^ k ≤ x := by
    rw [← Real.rpow_intCast]
    calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 x :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx
  have hx_lt : x < 2 * (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ ((k : ℝ) + 1) = 2 * (2 : ℝ) ^ k := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_intCast]; ring
    rw [← h1]
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_lt
  let y := (2 : ℝ) ^ (-k) * x
  have hy1 : 1 ≤ y := by
    dsimp [y]
    rw [zpow_neg]
    exact (le_inv_mul_iff₀ h2k_pos).mpr (by linarith)
  have hy2 : y < 2 := by
    dsimp [y]
    rw [zpow_neg]
    exact (inv_mul_lt_iff₀ h2k_pos).mpr (by linarith)
  obtain ⟨c₀, hc₀⟩ := exists_tieAwayNearest_eInftyM1_binade hy1 hy2
  refine ⟨(2 : ℝ) ^ k * c₀, ⟨zpow_two_mul_mem_eInftyM1Constellation hc₀.1.1 k, fun c' hc' ↦ ?_⟩,
    fun c' hc' hle ↦ ?_⟩
  · have hc'_mem : (2 : ℝ) ^ (-k) * c' ∈ eInftyM1Constellation :=
      zpow_two_mul_mem_eInftyM1Constellation hc' (-k)
    have h1 := hc₀.1.2 ((2 : ℝ) ^ (-k) * c') hc'_mem
    have hpos_abs : |(2 : ℝ) ^ k| = (2 : ℝ) ^ k := abs_of_pos h2k_pos
    have hx_eq : x = (2 : ℝ) ^ k * y := by
      dsimp [y]; rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
    have hmul_c' : (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * c') = c' := by
      rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
    have hdiff_eq : x - c' = (2 : ℝ) ^ k * (y - (2 : ℝ) ^ (-k) * c') := by
      rw [mul_sub, ← hx_eq, hmul_c']
    calc |x - (2 : ℝ) ^ k * c₀| = (2 : ℝ) ^ k * |y - c₀| := by
          rw [hx_eq, ← mul_sub, abs_mul, hpos_abs]
      _ ≤ (2 : ℝ) ^ k * |y - (2 : ℝ) ^ (-k) * c'| :=
          mul_le_mul_of_nonneg_left h1 h2k_pos.le
      _ = |x - c'| := by
          rw [hdiff_eq, abs_mul, hpos_abs]
  · have hc'_mem : (2 : ℝ) ^ (-k) * c' ∈ eInftyM1Constellation :=
      zpow_two_mul_mem_eInftyM1Constellation hc' (-k)
    have hpos_abs : |(2 : ℝ) ^ k| = (2 : ℝ) ^ k := abs_of_pos h2k_pos
    have hx_eq : x = (2 : ℝ) ^ k * y := by
      dsimp [y]; rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
    have hmul_c' : (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * c') = c' := by
      rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
    have hdiff_eq : x - c' = (2 : ℝ) ^ k * (y - (2 : ℝ) ^ (-k) * c') := by
      rw [mul_sub, ← hx_eq, hmul_c']
    have hle' : |y - (2 : ℝ) ^ (-k) * c'| ≤ |y - c₀| := by
      have : (2 : ℝ) ^ k * |y - (2 : ℝ) ^ (-k) * c'| ≤ (2 : ℝ) ^ k * |y - c₀| := by
        calc (2 : ℝ) ^ k * |y - (2 : ℝ) ^ (-k) * c'| = |x - c'| := by
              rw [hdiff_eq, abs_mul, hpos_abs]
          _ ≤ |x - (2 : ℝ) ^ k * c₀| := hle
          _ = (2 : ℝ) ^ k * |y - c₀| := by
              rw [hx_eq, ← mul_sub, abs_mul, hpos_abs]
      exact le_of_mul_le_mul_left this h2k_pos
    have h2 := hc₀.2 ((2 : ℝ) ^ (-k) * c') hc'_mem hle'
    calc |c'| = |(2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * c')| := by rw [hmul_c']
      _ = (2 : ℝ) ^ k * |(2 : ℝ) ^ (-k) * c'| := by rw [abs_mul, hpos_abs]
      _ ≤ (2 : ℝ) ^ k * |c₀| := mul_le_mul_of_nonneg_left h2 h2k_pos.le
      _ = |(2 : ℝ) ^ k * c₀| := by rw [abs_mul, hpos_abs]

private theorem exists_tieAwayNearest_eInftyM1 (x : ℝ) :
    ∃ c : ℝ, IsTieAwayNearestPoint eInftyM1Constellation x c := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨c, hc⟩ := exists_tieAwayNearest_eInftyM1_pos (neg_pos.mpr hx)
    refine ⟨-c, ⟨neg_mem_eInftyM1Constellation_iff.mpr hc.1.1, fun c' hc' ↦ ?_⟩,
      fun c' hc' hle ↦ ?_⟩
    · have h1 := hc.1.2 (-c') (neg_mem_eInftyM1Constellation_iff.mpr hc')
      calc |x - -c| = |-x - c| := by rw [← abs_neg]; ring_nf
        _ ≤ |-x - -c'| := h1
        _ = |x - c'| := by rw [← abs_neg]; ring_nf
    · have hle' : |-x - -c'| ≤ |-x - c| := by
        calc |-x - -c'| = |x - c'| := by rw [← abs_neg]; ring_nf
          _ ≤ |x - -c| := hle
          _ = |-x - c| := by rw [← abs_neg]; ring_nf
      simpa using hc.2 (-c') (neg_mem_eInftyM1Constellation_iff.mpr hc') hle'
  · refine ⟨0, ⟨zero_mem_eInftyM1Constellation, fun c' _ ↦ by simp⟩, fun c' _ h ↦ ?_⟩
    have hc'0 : c' = 0 := by simpa using h
    simp [hc'0]
  · exact exists_tieAwayNearest_eInftyM1_pos hx

/-- Nearest-neighbor quantizer `Q_∞(x) = argmin_{x̂ ∈ C_{E∞M1}} |x - x̂|` on the infinite-exponent
1-bit-mantissa constellation `eInftyM1Constellation` (ties broken away from zero). -/
noncomputable def qInfty (x : ℝ) : ℝ :=
  Classical.choose (exists_tieAwayNearest_eInftyM1 x)

/-- `qInfty x` satisfies `IsTieAwayNearestPoint eInftyM1Constellation x (qInfty x)`. -/
theorem isTieAwayNearestPoint_qInfty (x : ℝ) :
    IsTieAwayNearestPoint eInftyM1Constellation x (qInfty x) :=
  Classical.choose_spec (exists_tieAwayNearest_eInftyM1 x)

/-- `qInfty x` is a nearest neighbor of `x` in `eInftyM1Constellation`. -/
theorem isNearestPoint_qInfty (x : ℝ) :
    IsNearestPoint eInftyM1Constellation x (qInfty x) :=
  (isTieAwayNearestPoint_qInfty x).1

@[simp]
theorem qInfty_mem (x : ℝ) : qInfty x ∈ eInftyM1Constellation :=
  (isNearestPoint_qInfty x).1

theorem abs_sub_qInfty_le {x c : ℝ} (hc : c ∈ eInftyM1Constellation) :
    |x - qInfty x| ≤ |x - c| :=
  (isNearestPoint_qInfty x).2 c hc

theorem qInfty_eq_of_isTieAwayNearestPoint {x c : ℝ}
    (hc : IsTieAwayNearestPoint eInftyM1Constellation x c) :
    qInfty x = c :=
  IsTieAwayNearestPoint.unique zero_mem_eInftyM1Constellation (isTieAwayNearestPoint_qInfty x) hc

/-! ### Multiplicatively dithered FP4 quantizer and smoothed relative MSE `φ` -/

/-- Multiplicatively dithered FP4 quantizer sample `Q̃_FP4(x) = 2^u Q_FP4(2^{-u} x)` at dither
realization `u : ℝ`. -/
noncomputable def qTildeFP4 (u x : ℝ) : ℝ :=
  (2 : ℝ) ^ u * qFP4 ((2 : ℝ) ^ (-u) * x)

theorem qTildeFP4_def (u x : ℝ) :
    qTildeFP4 u x = (2 : ℝ) ^ u * qFP4 ((2 : ℝ) ^ (-u) * x) := by
  rfl

@[simp]
theorem qTildeFP4_zero (u : ℝ) : qTildeFP4 u 0 = 0 := by
  simp [qTildeFP4]

/-- Random-variable form of the multiplicatively dithered FP4 quantizer
`Q̃_FP4(x)(ω) = 2^{U(ω)} Q_FP4(2^{-U(ω)} x)` for a dither variable `U : Ω → ℝ`. -/
noncomputable def randQFP4 {Ω : Type*} (U : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  qTildeFP4 (U ω) x

theorem randQFP4_def {Ω : Type*} (U : Ω → ℝ) (x : ℝ) (ω : Ω) :
    randQFP4 U x ω = (2 : ℝ) ^ (U ω) * qFP4 ((2 : ℝ) ^ (-U ω) * x) := by
  rfl

@[simp]
theorem randQFP4_apply {Ω : Type*} (U : Ω → ℝ) (x : ℝ) (ω : Ω) :
    randQFP4 U x ω = qTildeFP4 (U ω) x := by
  rfl

/-- Smoothed relative MSE function `φ(x) = x⁻² 𝔼[(x - Q̃_FP4(x))²]` for `U ∼ Uniform([0, 1))`,
extended continuously at `0` by `φ(0) = 1`. -/
noncomputable def phi (x : ℝ) : ℝ :=
  if x = 0 then 1 else (∫ u in Set.Ico (0 : ℝ) 1, (x - qTildeFP4 u x) ^ 2) / x ^ 2

theorem phi_def (x : ℝ) :
    phi x = if x = 0 then 1 else (∫ u in Set.Ico (0 : ℝ) 1, (x - qTildeFP4 u x) ^ 2) / x ^ 2 := by
  rfl

@[simp]
theorem phi_zero : phi 0 = 1 := by
  simp [phi]

theorem phi_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    phi x = (∫ u in Set.Ico (0 : ℝ) 1, (x - qTildeFP4 u x) ^ 2) / x ^ 2 := by
  simp [phi, hx]

/-- Deterministic relative squared error `φ_exact(x) = (x - Q_FP4(x))² / x²` (`1` at `0`). -/
noncomputable def phiExact (x : ℝ) : ℝ :=
  if x = 0 then 1 else (x - qFP4 x) ^ 2 / x ^ 2

theorem phiExact_def (x : ℝ) :
    phiExact x = if x = 0 then 1 else (x - qFP4 x) ^ 2 / x ^ 2 := by
  rfl

@[simp]
theorem phiExact_zero : phiExact 0 = 1 := by
  simp [phiExact]

/-- Logarithmic-coordinate integrand `g(v) = (1 - 2^{-v} Q_FP4(2^v))²` for `φ(2^t)`. -/
noncomputable def gFP4 (v : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-v) * qFP4 ((2 : ℝ) ^ v)) ^ 2

theorem gFP4_def (v : ℝ) :
    gFP4 v = (1 - (2 : ℝ) ^ (-v) * qFP4 ((2 : ℝ) ^ v)) ^ 2 := by
  rfl

/-- Infinite-exponent logarithmic-coordinate integrand `g_∞(v) = (1 - 2^{-v} Q_∞(2^v))²`. -/
noncomputable def gInfty (v : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-v) * qInfty ((2 : ℝ) ^ v)) ^ 2

theorem gInfty_def (v : ℝ) :
    gInfty v = (1 - (2 : ℝ) ^ (-v) * qInfty ((2 : ℝ) ^ v)) ^ 2 := by
  rfl

/-- Minimum smoothed relative MSE
`φ_min = 𝔼[(1 - 2^{-(U+1)} round(2^{U+1}))²]` for `U ∼ Uniform([0, 1))`. -/
noncomputable def phiMin : ℝ :=
  ∫ u in Set.Ico (0 : ℝ) 1, (1 - (2 : ℝ) ^ (-(u + 1)) * (round ((2 : ℝ) ^ (u + 1)) : ℝ)) ^ 2

theorem phiMin_def :
    phiMin =
      ∫ u in Set.Ico (0 : ℝ) 1,
        (1 - (2 : ℝ) ^ (-(u + 1)) * (round ((2 : ℝ) ^ (u + 1)) : ℝ)) ^ 2 := by
  rfl

/-- Plateau interval `I_FP4 = [7/4, 7]` on which `φ` attains `φ_min`. -/
noncomputable def fp4PlateauInterval : Set ℝ :=
  Set.Icc (7 / 4 : ℝ) 7

theorem fp4PlateauInterval_def : fp4PlateauInterval = Set.Icc (7 / 4 : ℝ) 7 := by
  rfl

@[simp, grind =]
theorem mem_fp4PlateauInterval_iff {x : ℝ} :
    x ∈ fp4PlateauInterval ↔ (7 / 4 : ℝ) ≤ x ∧ x ≤ 7 := by
  rfl

/-! ### Block-16 matrix partitioning, diagonal smoothing, and RTN/SIC loss functions -/

/-- Canonical order-preserving flat index `16 * ℓ + r` for group `ℓ : Fin L` and intra-group
offset `r : Fin 16` inside `Fin (16 * L)`. -/
def blockIdx {L : ℕ} (ℓ : Fin L) (r : Fin 16) : Fin (16 * L) :=
  ⟨16 * ℓ.val + r.val, by omega⟩

theorem blockIdx_def {L : ℕ} (ℓ : Fin L) (r : Fin 16) :
    blockIdx ℓ r = ⟨16 * ℓ.val + r.val, by omega⟩ := by
  rfl

@[simp]
theorem val_blockIdx {L : ℕ} (ℓ : Fin L) (r : Fin 16) :
    (blockIdx ℓ r).val = 16 * ℓ.val + r.val := by
  rfl

/-- Bijection `(ℓ, r) ↦ blockIdx ℓ r` between `Fin L × Fin 16` and `Fin (16 * L)`. -/
def blockEquiv (L : ℕ) : Fin L × Fin 16 ≃ Fin (16 * L) where
  toFun p := blockIdx p.1 p.2
  invFun t := (⟨t.val / 16, by omega⟩, ⟨t.val % 16, by omega⟩)
  left_inv p := by
    rcases p with ⟨ℓ, r⟩
    ext <;> simp [blockIdx]; omega
  right_inv t := by
    ext; simp [blockIdx]; omega

@[simp]
theorem blockEquiv_apply {L : ℕ} (p : Fin L × Fin 16) :
    blockEquiv L p = blockIdx p.1 p.2 := by
  rfl

@[simp]
theorem blockEquiv_symm_blockIdx {L : ℕ} (ℓ : Fin L) (r : Fin 16) :
    (blockEquiv L).symm (blockIdx ℓ r) = (ℓ, r) :=
  (blockEquiv L).symm_apply_apply (ℓ, r)

@[simp]
theorem blockEquiv_symm_fst_val {L : ℕ} (t : Fin (16 * L)) :
    ((blockEquiv L).symm t).1.val = t.val / 16 := by
  rfl

@[simp]
theorem blockEquiv_symm_snd_val {L : ℕ} (t : Fin (16 * L)) :
    ((blockEquiv L).symm t).2.val = t.val % 16 := by
  rfl

/-- The `ℓ`-th `m × 16` column group `W_ℓ` of a weight matrix `W : Matrix (Fin m) (Fin (16 * L)) ℝ`.
-/
def weightBlock {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (ℓ : Fin L) :
    Matrix (Fin m) (Fin 16) ℝ :=
  fun i r ↦ W i (blockIdx ℓ r)

theorem weightBlock_def {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (ℓ : Fin L) :
    weightBlock W ℓ = fun i r ↦ W i (blockIdx ℓ r) := by
  rfl

@[simp]
theorem weightBlock_apply {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (ℓ : Fin L)
    (i : Fin m) (r : Fin 16) :
    weightBlock W ℓ i r = W i (blockIdx ℓ r) := by
  rfl

/-- Horizontal concatenation `[B_1 | ⋯ | B_L]` of `L` blocks of shape `m × 16`. -/
def concatWeightBlocks {m L : ℕ} (B : Fin L → Matrix (Fin m) (Fin 16) ℝ) :
    Matrix (Fin m) (Fin (16 * L)) ℝ :=
  fun i t ↦ B ((blockEquiv L).symm t).1 i ((blockEquiv L).symm t).2

@[simp]
theorem concatWeightBlocks_blockIdx {m L : ℕ} (B : Fin L → Matrix (Fin m) (Fin 16) ℝ)
    (i : Fin m) (ℓ : Fin L) (r : Fin 16) :
    concatWeightBlocks B i (blockIdx ℓ r) = B ℓ i r := by
  simp [concatWeightBlocks]

@[simp]
theorem weightBlock_concatWeightBlocks {m L : ℕ} (B : Fin L → Matrix (Fin m) (Fin 16) ℝ)
    (ℓ : Fin L) :
    weightBlock (concatWeightBlocks B) ℓ = B ℓ := by
  ext i r; simp

@[simp]
theorem concatWeightBlocks_weightBlock {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ) :
    concatWeightBlocks (weightBlock W) = W := by
  ext i t
  change W i (blockEquiv L ((blockEquiv L).symm t)) = W i t
  simp

/-- The `ℓ`-th `16 × k` row group `X_ℓ` of an activation matrix
`X : Matrix (Fin (16 * L)) (Fin k) ℝ`. -/
def actBlock {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ) (ℓ : Fin L) :
    Matrix (Fin 16) (Fin k) ℝ :=
  fun r j ↦ X (blockIdx ℓ r) j

theorem actBlock_def {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ) (ℓ : Fin L) :
    actBlock X ℓ = fun r j ↦ X (blockIdx ℓ r) j := by
  rfl

@[simp]
theorem actBlock_apply {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ) (ℓ : Fin L)
    (r : Fin 16) (j : Fin k) :
    actBlock X ℓ r j = X (blockIdx ℓ r) j := by
  rfl

/-- Vertical concatenation of `L` activation blocks of shape `16 × k`. -/
def concatActBlocks {L k : ℕ} (B : Fin L → Matrix (Fin 16) (Fin k) ℝ) :
    Matrix (Fin (16 * L)) (Fin k) ℝ :=
  fun t j ↦ B ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2 j

@[simp]
theorem concatActBlocks_blockIdx {L k : ℕ} (B : Fin L → Matrix (Fin 16) (Fin k) ℝ)
    (ℓ : Fin L) (r : Fin 16) (j : Fin k) :
    concatActBlocks B (blockIdx ℓ r) j = B ℓ r j := by
  simp [concatActBlocks]

@[simp]
theorem actBlock_concatActBlocks {L k : ℕ} (B : Fin L → Matrix (Fin 16) (Fin k) ℝ) (ℓ : Fin L) :
    actBlock (concatActBlocks B) ℓ = B ℓ := by
  ext r j; simp

@[simp]
theorem concatActBlocks_actBlock {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ) :
    concatActBlocks (actBlock X) = X := by
  ext t j
  change X (blockEquiv L ((blockEquiv L).symm t)) j = X t j
  simp

/-- Flattened `16 * L` smoothing vector assembled from per-block vectors `α : Fin L → Fin 16 → ℝ`.
-/
def smoothingVec {L : ℕ} (α : Fin L → Fin 16 → ℝ) : Fin (16 * L) → ℝ :=
  fun t ↦ α ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2

@[simp]
theorem smoothingVec_blockIdx {L : ℕ} (α : Fin L → Fin 16 → ℝ) (ℓ : Fin L) (r : Fin 16) :
    smoothingVec α (blockIdx ℓ r) = α ℓ r := by
  simp [smoothingVec]

/-- The `16 × 16` diagonal smoothing block `A_ℓ = diag(α_ℓ^{(1)}, …, α_ℓ^{(16)})`. -/
def smoothingBlock (αℓ : Fin 16 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.diagonal αℓ

theorem smoothingBlock_def (αℓ : Fin 16 → ℝ) :
    smoothingBlock αℓ = Matrix.diagonal αℓ := by
  rfl

/-- Full `(16 * L) × (16 * L)` diagonal smoothing matrix `A = diag(A_1, …, A_L)`. -/
def smoothingMatrix {L : ℕ} (α : Fin L → Fin 16 → ℝ) :
    Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ :=
  Matrix.diagonal (smoothingVec α)

theorem smoothingMatrix_def {L : ℕ} (α : Fin L → Fin 16 → ℝ) :
    smoothingMatrix α = Matrix.diagonal (smoothingVec α) := by
  rfl

/-- Scaled weight block `W'_ℓ = diag(Γ_{W_ℓ})⁻¹ W_ℓ A_ℓ⁻¹` entering the FP4 quantizer. -/
noncomputable def scaledWeightBlock {m : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) : Matrix (Fin m) (Fin 16) ℝ :=
  Matrix.diagonal (fun i ↦ (γW i)⁻¹) * Wℓ * Matrix.diagonal (fun r ↦ (αℓ r)⁻¹)

theorem scaledWeightBlock_def {m : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) :
    scaledWeightBlock Wℓ γW αℓ =
      Matrix.diagonal (fun i ↦ (γW i)⁻¹) * Wℓ * Matrix.diagonal (fun r ↦ (αℓ r)⁻¹) := by
  rfl

@[simp]
theorem scaledWeightBlock_apply {m : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) (i : Fin m) (r : Fin 16) :
    scaledWeightBlock Wℓ γW αℓ i r = Wℓ i r / (γW i * αℓ r) := by
  simp [scaledWeightBlock, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Scaled activation block `X'_ℓ = A_ℓ X_ℓ diag(Γ_{X_ℓ})⁻¹` entering the FP4 quantizer. -/
noncomputable def scaledActBlock {k : ℕ} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) : Matrix (Fin 16) (Fin k) ℝ :=
  Matrix.diagonal αℓ * Xℓ * Matrix.diagonal (fun j ↦ (γX j)⁻¹)

theorem scaledActBlock_def {k : ℕ} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) :
    scaledActBlock Xℓ γX αℓ =
      Matrix.diagonal αℓ * Xℓ * Matrix.diagonal (fun j ↦ (γX j)⁻¹) := by
  rfl

@[simp]
theorem scaledActBlock_apply {k : ℕ} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) (r : Fin 16) (j : Fin k) :
    scaledActBlock Xℓ γX αℓ r j = (αℓ r / γX j) * Xℓ r j := by
  simp [scaledActBlock, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Empirical activation second-moment matrix `Σ_X = (1 / k) X Xᵀ`. -/
noncomputable def sigmaX {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (k : ℝ)⁻¹ • (X * Xᵀ)

theorem sigmaX_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    sigmaX X = (k : ℝ)⁻¹ • (X * Xᵀ) := by
  rfl

@[simp]
theorem sigmaX_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (s t : Fin n) :
    sigmaX X s t = (∑ j : Fin k, X s j * X t j) / (k : ℝ) := by
  simp [sigmaX, Matrix.mul_apply, div_eq_inv_mul]

/-- Per-channel activation second moment `σ²_{X_ℓ}(r) = (1 / k) ∑_{j=1}^k X_ℓ(r, j)²`. -/
noncomputable def sigmaXBlockSq {k : ℕ} (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (r : Fin 16) : ℝ :=
  (∑ j : Fin k, (Xℓ r j) ^ 2) / (k : ℝ)

theorem sigmaXBlockSq_def {k : ℕ} (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (r : Fin 16) :
    sigmaXBlockSq Xℓ r = (∑ j : Fin k, (Xℓ r j) ^ 2) / (k : ℝ) := by
  rfl

@[simp]
theorem sigmaXBlockSq_eq_sigmaX_diag {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ℓ : Fin L) (r : Fin 16) :
    sigmaXBlockSq (actBlock X ℓ) r = sigmaX X (blockIdx ℓ r) (blockIdx ℓ r) := by
  simp [sigmaXBlockSq, sq]

/-- Per-channel weight second moment `σ²_{W_ℓ}(r) = (1 / m) ∑_{i=1}^m W_ℓ(i, r)²`. -/
noncomputable def sigmaWBlockSq {m : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (r : Fin 16) : ℝ :=
  (∑ i : Fin m, (Wℓ i r) ^ 2) / (m : ℝ)

theorem sigmaWBlockSq_def {m : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (r : Fin 16) :
    sigmaWBlockSq Wℓ r = (∑ i : Fin m, (Wℓ i r) ^ 2) / (m : ℝ) := by
  rfl

/-- Block-diagonal slice `U_ℓ(r) = U(16(ℓ - 1) + r, 16(ℓ - 1) + r)` of a Cholesky factor `U`. -/
def choleskyBlockDiag {L : ℕ} (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ℓ : Fin L) (r : Fin 16) : ℝ :=
  U (blockIdx ℓ r) (blockIdx ℓ r)

@[simp]
theorem choleskyBlockDiag_apply {L : ℕ} (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ℓ : Fin L) (r : Fin 16) :
    choleskyBlockDiag U ℓ r = U (blockIdx ℓ r) (blockIdx ℓ r) := by
  rfl

/-- Per-block weight RTN loss
`L^{RTN}_{W_ℓ} = k ∑_r σ²_{X_ℓ}(r) ∑_i W_ℓ(i,r)² φ(W_ℓ(i,r) / (γ^{(i)}_{W_ℓ} α^{(r)}_ℓ))`. -/
noncomputable def lossWRTNBlock {m : ℕ} (k : ℕ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (σXSq : Fin 16 → ℝ) (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) : ℝ :=
  (k : ℝ) * ∑ r : Fin 16, σXSq r * ∑ i : Fin m, (Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))

theorem lossWRTNBlock_def {m : ℕ} (k : ℕ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (σXSq : Fin 16 → ℝ) (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) :
    lossWRTNBlock k Wℓ σXSq γW αℓ =
      (k : ℝ) * ∑ r : Fin 16, σXSq r *
        ∑ i : Fin m, (Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)) := by
  rfl

/-- Per-block activation RTN loss
`L^{RTN}_{X_ℓ} = m ∑_r σ²_{W_ℓ}(r) ∑_j X_ℓ(r,j)² φ((α^{(r)}_ℓ / γ^{(j)}_{X_ℓ}) X_ℓ(r,j))`. -/
noncomputable def lossXRTNBlock {m k : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) : ℝ :=
  (m : ℝ) * ∑ r : Fin 16, sigmaWBlockSq Wℓ r *
    ∑ j : Fin k, (Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)

theorem lossXRTNBlock_def {m k : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) :
    lossXRTNBlock Wℓ Xℓ γX αℓ =
      (m : ℝ) * ∑ r : Fin 16, sigmaWBlockSq Wℓ r *
        ∑ j : Fin k, (Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j) := by
  rfl

/-- Per-block weight SIC loss
`L^{SIC}_{W_ℓ} = k ∑_r U_ℓ(r)² ∑_i W_ℓ(i,r)² φ(W_ℓ(i,r) / (γ^{(i)}_{W_ℓ} α^{(r)}_ℓ))`. -/
noncomputable def lossWSICBlock {m : ℕ} (k : ℕ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (uDiag : Fin 16 → ℝ) (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) : ℝ :=
  (k : ℝ) * ∑ r : Fin 16, (uDiag r) ^ 2 *
    ∑ i : Fin m, (Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))

theorem lossWSICBlock_def {m : ℕ} (k : ℕ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (uDiag : Fin 16 → ℝ) (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) :
    lossWSICBlock k Wℓ uDiag γW αℓ =
      (k : ℝ) * ∑ r : Fin 16, (uDiag r) ^ 2 *
        ∑ i : Fin m, (Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)) := by
  rfl

/-- Total `W-RTN` loss `L^{W-RTN} = ∑_{ℓ=1}^L L^{RTN}_{W_ℓ}(Γ_{W_ℓ}, A_ℓ)`. -/
noncomputable def lossWRTN {m L : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) : ℝ :=
  ∑ ℓ : Fin L,
    lossWRTNBlock k (weightBlock W ℓ)
      (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) (ΓW ℓ) (α ℓ)

theorem lossWRTN_def {m L : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) :
    lossWRTN k W SigmaX ΓW α =
      ∑ ℓ : Fin L, lossWRTNBlock k (weightBlock W ℓ)
        (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) (ΓW ℓ) (α ℓ) := by
  rfl

/-- Total `W-SIC` loss `L^{W-SIC} = ∑_{ℓ=1}^L L^{SIC}_{W_ℓ}(Γ_{W_ℓ}, A_ℓ)`. -/
noncomputable def lossWSIC {m L : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) : ℝ :=
  ∑ ℓ : Fin L,
    lossWSICBlock k (weightBlock W ℓ) (choleskyBlockDiag U ℓ) (ΓW ℓ) (α ℓ)

theorem lossWSIC_def {m L : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) :
    lossWSIC k W U ΓW α =
      ∑ ℓ : Fin L,
        lossWSICBlock k (weightBlock W ℓ) (choleskyBlockDiag U ℓ) (ΓW ℓ) (α ℓ) := by
  rfl

/-- Total activation RTN loss `L^{RTN}_X = ∑_{ℓ=1}^L L^{RTN}_{X_ℓ}(Γ_{X_ℓ}, A_ℓ)`. -/
noncomputable def lossXRTN {m L k : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) : ℝ :=
  ∑ ℓ : Fin L, lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) (ΓX ℓ) (α ℓ)

theorem lossXRTN_def {m L k : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) :
    lossXRTN W X ΓX α =
      ∑ ℓ : Fin L, lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) (ΓX ℓ) (α ℓ) := by
  rfl

/-- Total `W-RTN, X-RTN` quadratic distortion
`L^{W-RTN, X-RTN} = ∑_{ℓ=1}^L [L^{RTN}_{W_ℓ} + L^{RTN}_{X_ℓ}]`. -/
noncomputable def lossWRTN_XRTN {m L k : ℕ} (kCal : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) : ℝ :=
  ∑ ℓ : Fin L,
    (lossWRTNBlock kCal (weightBlock W ℓ)
      (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) (ΓW ℓ) (α ℓ) +
      lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) (ΓX ℓ) (α ℓ))

theorem lossWRTN_XRTN_def {m L k : ℕ} (kCal : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) :
    lossWRTN_XRTN kCal W SigmaX X ΓW ΓX α =
      ∑ ℓ : Fin L,
        (lossWRTNBlock kCal (weightBlock W ℓ)
          (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) (ΓW ℓ) (α ℓ) +
          lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) (ΓX ℓ) (α ℓ)) := by
  rfl

/-- Total `W-SIC, X-RTN` quadratic distortion
`L^{W-SIC, X-RTN} = ∑_{ℓ=1}^L [L^{SIC}_{W_ℓ} + L^{RTN}_{X_ℓ}]`. -/
noncomputable def lossWSIC_XRTN {m L k : ℕ} (kCal : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) : ℝ :=
  ∑ ℓ : Fin L,
    (lossWSICBlock kCal (weightBlock W ℓ) (choleskyBlockDiag U ℓ) (ΓW ℓ) (α ℓ) +
      lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) (ΓX ℓ) (α ℓ))

theorem lossWSIC_XRTN_def {m L k : ℕ} (kCal : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) :
    lossWSIC_XRTN kCal W U X ΓW ΓX α =
      ∑ ℓ : Fin L,
        (lossWSICBlock kCal (weightBlock W ℓ) (choleskyBlockDiag U ℓ) (ΓW ℓ) (α ℓ) +
          lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) (ΓX ℓ) (α ℓ)) := by
  rfl

end Papers.arxiv_2610_08231
