module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Wetterwald, Ofer Shayevitz, Michèle
   Wigger, "Estimation with Quantized Parameter Side-Information", arXiv:2610.11960 (v1),
   https://arxiv.org/abs/2610.11960, DOI: https://doi.org/10.1109/ISIT62367.2026.11653704.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11960.TypeRegion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Type-Region Cardinality Bounds and Binary Sharpness Counterexample

This module proves cardinality lower bounds for empirical `ℓ₁`-type regions `R_I` on canonical
`PMF (Fin m)` distributions, together with the binary (`m = 2`) sharpness counterexample showing
that the unfloored lower bound `(m - 1)^{-(m - 1)} √n^{m - 1} ≤ |R_I|` requires `m ≠ 2` under
Assumption 1 alone and holds for all `m ≥ 1` once Assumption 2 is added. All results are proved
under standard Lean axioms for Mathis Wetterwald, Ofer Shayevitz, and Michèle Wigger,
"Estimation with Quantized Parameter Side-Information" (`arXiv:2610.11960v1`).

## Main declarations

* `Papers.«arxiv-2610.11960».lemma1_part1_floor`: floor lower bound
  `⌊√n / (m - 1)⌋^{m - 1} ≤ |R_I|` for all `m ≥ 2` under Assumption 1.
* `Papers.«arxiv-2610.11960».lemma1_part1_of_ne_two`: unfloored lower bound
  `(m - 1)^{-(m - 1)} √n^{m - 1} ≤ |R_I|` for all `m ≠ 2` under Assumption 1.
* `Papers.«arxiv-2610.11960».lemma1_part1_of_assumption2`: unfloored lower bound
  `(m - 1)^{-(m - 1)} √n^{m - 1} ≤ |R_{[u, v]}|` for all `m ≥ 1` on intervals of length `1 / √n`
  under Assumptions 1 and 2.
* `Papers.«arxiv-2610.11960».constHalfPMF`, `Papers.«arxiv-2610.11960».toReal_constHalfPMF_apply`,
  `Papers.«arxiv-2610.11960».hasAssumption1_constHalfPMF`,
  `Papers.«arxiv-2610.11960».lemma1_part1_counterexample_m_eq_two`,
  `Papers.«arxiv-2610.11960».not_lemma1_part1_constHalfPMF`: constant binary uniform family
  showing `|R_I| = 2 M + 1 < √n` at `n = 4 M² + 4 M + 4` under Assumption 1 alone.

## Source correspondence

* Section IV, Lemma 1, Part 1, Eq. (40) (`final_version.tex:391-408`): cardinality lower bound
  on the type region `R_I`.
* Appendix A, Eq. (48) (`final_version.tex:440-456`): coordinate-box counting argument for
  Lemma 1, Part 1, and its repair for `m = 2` via Assumption 2.
-/

public section

namespace Papers.arxiv_2610_11960

open InformationTheory PaperLib.InformationTheory

/-! ### Coordinate-Box Empirical Type Constructions -/

private def castFin {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le m 1)⟩

private def extendCount {m : ℕ} (n : ℕ) (f : Fin (m - 1) → ℕ) (s : Fin m) : ℕ :=
  if h : s.1 < m - 1 then f ⟨s.1, h⟩ else n - ∑ i : Fin (m - 1), f i

private theorem sum_extendCount_eq {m n : ℕ} (hm : 0 < m) {f : Fin (m - 1) → ℕ}
    (hf : ∑ i : Fin (m - 1), f i ≤ n) : ∑ s : Fin m, extendCount n f s = n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ i : Fin d, extendCount n f (Fin.castSucc i) = ∑ i : Fin d, f i :=
    Finset.sum_congr rfl (fun i _ ↦ by
      dsimp [extendCount]
      change (if h : i.1 < d then f ⟨i.1, h⟩ else n - ∑ j : Fin d, f j) = f i
      simp [i.2])
  have h2 : extendCount n f (Fin.last d) = n - ∑ i : Fin d, f i := by
    dsimp [extendCount]
    change (if h : d < d then f ⟨d, h⟩ else n - ∑ j : Fin d, f j) = n - ∑ j : Fin d, f j
    simp
  rw [h1, h2]
  exact Nat.add_sub_of_le hf

private noncomputable def extendPMF {m n : ℕ} [NeZero n] (hm : 0 < m)
    (f : Fin (m - 1) → ℕ) (hf : ∑ i : Fin (m - 1), f i ≤ n) : PMF (Fin m) :=
  empiricalType
    (exists_seq_empiricalCount_eq (extendCount n f) (sum_extendCount_eq hm hf)).choose

private theorem extendPMF_mem_nTypes {m n : ℕ} [NeZero n] (hm : 0 < m)
    {f : Fin (m - 1) → ℕ} (hf : ∑ i : Fin (m - 1), f i ≤ n) :
    extendPMF (n := n) hm f hf ∈ nTypes m n :=
  empiricalType_mem_nTypes _

private theorem toReal_extendPMF_apply {m n : ℕ} [NeZero n] (hm : 0 < m)
    {f : Fin (m - 1) → ℕ} (hf : ∑ i : Fin (m - 1), f i ≤ n) (s : Fin m) :
    (extendPMF (n := n) hm f hf s).toReal = (extendCount n f s : ℝ) / (n : ℝ) := by
  rw [extendPMF, toReal_empiricalType_apply,
    (exists_seq_empiricalCount_eq (extendCount n f) (sum_extendCount_eq hm hf)).choose_spec]

private noncomputable def extendPMFOr {m n : ℕ} [NeZero n] (hm : 0 < m)
    (f : Fin (m - 1) → ℕ) : PMF (Fin m) :=
  if hf : ∑ i : Fin (m - 1), f i ≤ n then extendPMF (n := n) hm f hf else PMF.pure ⟨0, hm⟩

private theorem extendPMFOr_eq {m n : ℕ} [NeZero n] (hm : 0 < m)
    {f : Fin (m - 1) → ℕ} (hf : ∑ i : Fin (m - 1), f i ≤ n) :
    extendPMFOr (n := n) hm f = extendPMF (n := n) hm f hf := by
  simp only [extendPMFOr, hf, ↓reduceDIte]

private theorem extendPMFOr_injOn {m n : ℕ} [NeZero n] (hm : 0 < m) :
    Set.InjOn (extendPMFOr (m := m) (n := n) hm)
      {f : Fin (m - 1) → ℕ | ∑ i : Fin (m - 1), f i ≤ n} := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  intro f₁ hf₁ f₂ hf₂ h
  ext i
  have hreal : (extendPMF (n := n) hm f₁ hf₁ (castFin i)).toReal =
      (extendPMF (n := n) hm f₂ hf₂ (castFin i)).toReal := by
    rw [← extendPMFOr_eq hm hf₁, ← extendPMFOr_eq hm hf₂, h]
  rw [toReal_extendPMF_apply, toReal_extendPMF_apply] at hreal
  have hcnt : ∀ f : Fin (m - 1) → ℕ, extendCount n f (castFin i) = f i := fun f ↦ by
    dsimp [extendCount, castFin]; simp [i.2]
  rw [hcnt, hcnt] at hreal
  exact_mod_cast (div_left_inj₀ hn_ne).mp hreal

private theorem pmfL1Dist_extendPMF_eq {m n : ℕ} [NeZero n] (hm : 0 < m)
    (p : PMF (Fin m)) {f : Fin (m - 1) → ℕ} (hf : ∑ i : Fin (m - 1), f i ≤ n) :
    pmfL1Dist p (extendPMF (n := n) hm f hf) =
      (∑ i : Fin (m - 1), |(p (castFin i)).toReal - (f i : ℝ) / (n : ℝ)|) +
        |∑ i : Fin (m - 1), ((p (castFin i)).toReal - (f i : ℝ) / (n : ℝ))| := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [pmfL1Dist_def, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin d, (Fin.castSucc i : Fin (d + 1)) = castFin (m := d + 1) i :=
    fun _ ↦ rfl
  have h1 : ∑ i : Fin d, |(p (Fin.castSucc i)).toReal -
        (extendPMF (n := n) hm f hf (Fin.castSucc i)).toReal| =
      ∑ i : Fin d, |(p (castFin i)).toReal - (f i : ℝ) / (n : ℝ)| := by
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hext : (extendPMF (n := n) hm f hf (Fin.castSucc i)).toReal = (f i : ℝ) / (n : ℝ) := by
      rw [toReal_extendPMF_apply]
      dsimp [extendCount]
      change (↑(if h : i.1 < d then f ⟨i.1, h⟩ else n - ∑ j : Fin d, f j) : ℝ) / (n : ℝ) = _
      simp [i.2]
    rw [hext, hcast i]
  have hlast_p : (p (Fin.last d)).toReal = 1 - ∑ i : Fin d, (p (castFin i)).toReal := by
    have hsum := PMF.sum_toReal_eq_one p
    rw [Fin.sum_univ_castSucc] at hsum
    simp_rw [hcast] at hsum
    linarith
  have hlast_f : (extendPMF (n := n) hm f hf (Fin.last d)).toReal =
      1 - ∑ i : Fin d, (f i : ℝ) / (n : ℝ) := by
    have hcnt : extendCount n f (Fin.last d) = n - ∑ i : Fin d, f i := by
      dsimp [extendCount]
      change (if h : d < d then f ⟨d, h⟩ else n - ∑ j : Fin d, f j) = n - ∑ j : Fin d, f j
      simp
    have hf' : ∑ i : Fin d, f i ≤ n := hf
    rw [toReal_extendPMF_apply, hcnt, Nat.cast_sub hf', Nat.cast_sum, sub_div, div_self hn_ne,
      Finset.sum_div]
  have h2 : |(p (Fin.last d)).toReal - (extendPMF (n := n) hm f hf (Fin.last d)).toReal| =
      |∑ i : Fin d, ((p (castFin i)).toReal - (f i : ℝ) / (n : ℝ))| := by
    rw [hlast_p, hlast_f, Finset.sum_sub_distrib]
    have hneg : (1 - ∑ i : Fin d, (p (castFin i)).toReal) -
          (1 - ∑ i : Fin d, (f i : ℝ) / (n : ℝ)) =
        -((∑ i : Fin d, (p (castFin i)).toReal) - ∑ i : Fin d, (f i : ℝ) / (n : ℝ)) := by ring
    rw [hneg, abs_neg]
  rw [h1, h2]
  rfl

private theorem pmfL1Dist_extendPMF_le_two_mul_sum {m n : ℕ} [NeZero n] (hm : 0 < m)
    (p : PMF (Fin m)) {f : Fin (m - 1) → ℕ} (hf : ∑ i : Fin (m - 1), f i ≤ n) :
    pmfL1Dist p (extendPMF (n := n) hm f hf) ≤
      2 * ∑ i : Fin (m - 1), |(p (castFin i)).toReal - (f i : ℝ) / (n : ℝ)| := by
  rw [pmfL1Dist_extendPMF_eq hm p hf, two_mul]
  exact add_le_add (le_refl _)
    (Finset.abs_sum_le_sum_abs
      (fun i : Fin (m - 1) ↦ (p (castFin i)).toReal - (f i : ℝ) / (n : ℝ)) Finset.univ)

private theorem card_le_card_typeBall_of_mapsTo {m n : ℕ} [NeZero n] (hm : 0 < m)
    {p : PMF (Fin m)} {r : ℝ} (S : Finset (Fin (m - 1) → ℕ))
    (hsum : ∀ f ∈ S, ∑ i : Fin (m - 1), f i ≤ n)
    (hdist : ∀ f ∈ S, (hf : ∑ i : Fin (m - 1), f i ≤ n) →
      pmfL1Dist p (extendPMF (n := n) hm f hf) ≤ r) :
    S.card ≤ (typeBall m n p r).card := by
  classical
  have hsub : S.image (extendPMFOr (m := m) (n := n) hm) ⊆ typeBall m n p r := by
    intro π hπ
    rcases Finset.mem_image.mp hπ with ⟨f, hfS, rfl⟩
    have hf := hsum f hfS
    rw [extendPMFOr_eq hm hf]
    exact (mem_typeBall_iff m n p r _).mpr ⟨extendPMF_mem_nTypes hm hf, hdist f hfS hf⟩
  have hinj : Set.InjOn (extendPMFOr (m := m) (n := n) hm) (S : Set (Fin (m - 1) → ℕ)) :=
    (extendPMFOr_injOn hm).mono (fun f hf ↦ hsum f hf)
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

private theorem le_sqrt_of_ceil_sq_add_one_le {B : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (hn : ⌈B ^ 2⌉₊ + 1 ≤ n) : B ≤ Real.sqrt (n : ℝ) := by
  have h1 : B ^ 2 ≤ (⌈B ^ 2⌉₊ : ℝ) := Nat.le_ceil (B ^ 2)
  have h2 : (⌈B ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_succ ⌈B ^ 2⌉₊).trans hn
  rw [← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt (h1.trans h2)

private theorem mem_Ico_ceil_add_floor {x R₁ R₂ : ℝ} (hx : R₁ ≤ x) (hR : 0 ≤ R₁ + R₂)
    {k : ℕ} (hk : k ∈ Finset.Ico ⌈x - R₁⌉₊ (⌈x - R₁⌉₊ + ⌊R₁ + R₂⌋₊)) :
    x - R₁ ≤ (k : ℝ) ∧ (k : ℝ) ≤ x + R₂ := by
  rw [Finset.mem_Ico] at hk
  have h1 : x - R₁ ≤ (⌈x - R₁⌉₊ : ℝ) := Nat.le_ceil (x - R₁)
  have h2 : (⌈x - R₁⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk.1
  have h3 : (k : ℝ) + 1 ≤ (⌈x - R₁⌉₊ : ℝ) + (⌊R₁ + R₂⌋₊ : ℝ) := by exact_mod_cast hk.2
  have h4 : (⌈x - R₁⌉₊ : ℝ) < (x - R₁) + 1 := Nat.ceil_lt_add_one (sub_nonneg.mpr hx)
  have h5 : (⌊R₁ + R₂⌋₊ : ℝ) ≤ R₁ + R₂ := Nat.floor_le hR
  constructor <;> linarith

private noncomputable def boxSet {d : ℕ} (x r₁ : Fin d → ℝ) (L : ℝ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i : Fin d ↦ Finset.Ico ⌈x i - r₁ i⌉₊ (⌈x i - r₁ i⌉₊ + ⌊L⌋₊))

private theorem card_boxSet {d : ℕ} (x r₁ : Fin d → ℝ) (L : ℝ) :
    (boxSet x r₁ L).card = ⌊L⌋₊ ^ d := by
  dsimp [boxSet]; rw [Fintype.card_piFinset]; simp

private theorem mem_boxSet_bounds {d : ℕ} {x r₁ : Fin d → ℝ} {L : ℝ}
    (hx : ∀ i : Fin d, r₁ i ≤ x i) (hL : 0 ≤ L) {f : Fin d → ℕ}
    (hf : f ∈ boxSet x r₁ L) (i : Fin d) :
    -r₁ i ≤ (f i : ℝ) - x i ∧ (f i : ℝ) - x i ≤ L - r₁ i := by
  have hi := (Fintype.mem_piFinset.mp hf) i
  have hb := mem_Ico_ceil_add_floor (R₁ := r₁ i) (R₂ := L - r₁ i) (hx i)
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private theorem one_sub_mul_le_pow {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ d : ℕ, 1 - (d : ℝ) * ε ≤ (1 - ε) ^ d
  | 0 => by simp
  | d + 1 => by
    have hmul := mul_le_mul_of_nonneg_right (one_sub_mul_le_pow hε0 hε1 d) (sub_nonneg.mpr hε1)
    have hsq : 0 ≤ (d : ℝ) * ε ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; nlinarith

private theorem sum_le_of_forall_le_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p : PMF (Fin m)} {p0 : ℝ} (R : ℝ) (hp_min : ∀ s : Fin m, p0 ≤ (p s).toReal)
    (hR : ((m : ℝ) - 1) * R ≤ (n : ℝ) * p0) {f : Fin (m - 1) → ℕ}
    (hf : ∀ i : Fin (m - 1), (f i : ℝ) ≤ (n : ℝ) * (p (castFin i)).toReal + R) :
    ∑ i : Fin (m - 1), f i ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hsum_x : (∑ i : Fin (m - 1), (n : ℝ) * (p (castFin i)).toReal) +
      (n : ℝ) * (p ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toReal = (n : ℝ) := by
    subst hd; dsimp [castFin]
    have h1 := PMF.sum_toReal_eq_one p
    rw [Fin.sum_univ_castSucc] at h1
    calc
      (∑ i : Fin d, (n : ℝ) * (p (Fin.castSucc i)).toReal) + (n : ℝ) * (p (Fin.last d)).toReal
          = (n : ℝ) * ((∑ i : Fin d, (p (Fin.castSucc i)).toReal) + (p (Fin.last d)).toReal) := by
        rw [← Finset.mul_sum, mul_add]
      _ = (n : ℝ) := by rw [h1, mul_one]
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hf i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one] at hle
  have hlast_ge : (n : ℝ) * p0 ≤ (n : ℝ) * (p ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toReal :=
    mul_le_mul_of_nonneg_left (hp_min _) (le_of_lt hn_pos)
  have hsum_f : ∑ i : Fin (m - 1), (f i : ℝ) ≤ (n : ℝ) := by linarith
  exact_mod_cast hsum_f

private theorem abs_sub_castFin_div_le {m n : ℕ} (hn : 0 < n) {p : PMF (Fin m)}
    {f : Fin (m - 1) → ℕ} {R : ℝ} {i : Fin (m - 1)}
    (h : |(f i : ℝ) - (n : ℝ) * (p (castFin i)).toReal| ≤ R) :
    |(p (castFin i)).toReal - (f i : ℝ) / (n : ℝ)| ≤ R / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : (p (castFin i)).toReal - (f i : ℝ) / (n : ℝ) =
      -((f i : ℝ) - (n : ℝ) * (p (castFin i)).toReal) / (n : ℝ) := by
    field_simp [ne_of_gt hn_pos]; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right h (le_of_lt hn_pos)

/-! ### Type-Region Cardinality Lower Bounds -/

/-- Floor form of the type-region cardinality lower bound: under `HasAssumption1` and `m ≥ 2`,
for all sufficiently large `n` and any nonempty subset `I ⊆ (a_I, b_I)`,
`⌊√n / (m - 1)⌋^{m - 1} ≤ |R_I|`. -/
theorem lemma1_part1_floor {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ} {P : ℝ → PMF (Fin m)}
    (hA1 : HasAssumption1 m J a b P D aI bI) (hm2 : 2 ≤ m) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) [NeZero n], N₀ ≤ n → ∀ I : Set ℝ,
      I.Nonempty → I ⊆ Set.Ioo aI bI →
        (⌊Real.sqrt (n : ℝ) / ((m : ℝ) - 1)⌋₊ : ℝ) ^ (m - 1) ≤
          ((typeRegion m n P I).card : ℝ) := by
  set p0 : ℝ := minProbOn P (Set.Ioo aI bI)
  have hp0_pos : 0 < p0 := hA1.hp0_pos
  have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set B : ℝ := max 1 (1 / p0)
  refine ⟨⌈B ^ 2⌉₊ + 1, by omega, fun n _ hn I ⟨θ', hθ'⟩ hI_sub ↦ ?_⟩
  have hn_pos_nat : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hB_le_sqrt : B ≤ Real.sqrt (n : ℝ) :=
    le_sqrt_of_ceil_sq_add_one_le (le_trans zero_le_one (le_max_left _ _)) hn
  have hsqrt_p0 : 1 ≤ Real.sqrt (n : ℝ) * p0 :=
    (div_le_iff₀ hp0_pos).mp ((le_max_right _ _).trans hB_le_sqrt)
  have hθ'_Ioo : θ' ∈ Set.Ioo aI bI := hI_sub hθ'
  have hp_min : ∀ s : Fin m, p0 ≤ (P θ' s).toReal := fun s ↦ minProbOn_le_apply P hθ'_Ioo s
  set R : ℝ := Real.sqrt (n : ℝ) / (2 * ((m : ℝ) - 1))
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_le_sqrt : R ≤ Real.sqrt (n : ℝ) / 2 :=
    div_le_div_of_nonneg_left (le_of_lt hsqrt_pos) (by norm_num) (by linarith)
  have hsqrt_half_le_np0 : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) * p0 := by
    have hn_sq := (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
    nlinarith [hsqrt_p0, hsqrt_pos]
  have hR_le_np0 : R ≤ (n : ℝ) * p0 := hR_le_sqrt.trans hsqrt_half_le_np0
  let x : Fin (m - 1) → ℝ := fun i ↦ (n : ℝ) * (P θ' (castFin i)).toReal
  have hx_ge : ∀ i : Fin (m - 1), R ≤ x i := fun i ↦
    hR_le_np0.trans (mul_le_mul_of_nonneg_left (hp_min (castFin i)) (le_of_lt hn_pos))
  let S : Finset (Fin (m - 1) → ℕ) := boxSet x (fun _ ↦ R) (Real.sqrt (n : ℝ) / ((m : ℝ) - 1))
  have h2R : Real.sqrt (n : ℝ) / ((m : ℝ) - 1) = R + R := by
    dsimp [R]; field_simp [ne_of_gt hm1_pos]; ring
  have hS_bounds : ∀ f ∈ S, ∀ i : Fin (m - 1), |(f i : ℝ) - x i| ≤ R := by
    intro f hf i
    have hb := mem_boxSet_bounds hx_ge (by positivity) hf i
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2, h2R]⟩
  have hmR : ((m : ℝ) - 1) * R = Real.sqrt (n : ℝ) / 2 := by
    dsimp [R]; field_simp [ne_of_gt hm1_pos]
  have hS_sum : ∀ f ∈ S, ∑ i : Fin (m - 1), f i ≤ n := fun f hf ↦
    sum_le_of_forall_le_add hA1.hm hn_pos_nat R hp_min
      (by linarith [hmR, hsqrt_half_le_np0])
      (fun i ↦ by linarith [(abs_le.mp (hS_bounds f hf i)).2])
  have hS_dist : ∀ f ∈ S, (hf_sum : ∑ i : Fin (m - 1), f i ≤ n) →
      pmfL1Dist (P θ') (extendPMF (n := n) hA1.hm f hf_sum) ≤ 1 / Real.sqrt (n : ℝ) := by
    intro f hf hf_sum
    calc
      pmfL1Dist (P θ') (extendPMF (n := n) hA1.hm f hf_sum)
          ≤ 2 * ∑ i : Fin (m - 1), |(P θ' (castFin i)).toReal - (f i : ℝ) / (n : ℝ)| :=
        pmfL1Dist_extendPMF_le_two_mul_sum hA1.hm (P θ') hf_sum
      _ ≤ 2 * ∑ _i : Fin (m - 1), (R / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun i _ ↦ abs_sub_castFin_div_le hn_pos_nat (hS_bounds f hf i)))
          (by norm_num)
      _ = (2 * (((m : ℝ) - 1) * R)) / (n : ℝ) := by simp [Nat.cast_sub hA1.hm]; ring
      _ = 1 / Real.sqrt (n : ℝ) := by
        rw [hmR, mul_div_cancel₀ _ (by norm_num), sqrt_div_self_eq_one_div_sqrt hn_pos_nat]
  have hcard_le : (S.card : ℝ) ≤ ((typeRegion m n P I).card : ℝ) := by
    exact_mod_cast (card_le_card_typeBall_of_mapsTo hA1.hm S hS_sum hS_dist).trans
      (card_typeBall_le_card_typeRegion hθ')
  simpa [S, card_boxSet] using hcard_le

private theorem abs_add_abs_add_abs_add_le_two_mul {u v r : ℝ}
    (h : (0 ≤ u ∧ u ≤ r ∧ -r ≤ v ∧ v ≤ 0) ∨ (-r ≤ u ∧ u ≤ 0 ∧ 0 ≤ v ∧ v ≤ r)) :
    |u| + |v| + |u + v| ≤ 2 * r := by
  rcases h with ⟨hu0, hur, hvr, hv0⟩ | ⟨hur, hu0, hv0, hvr⟩
  · rw [abs_of_nonneg hu0, abs_of_nonpos hv0]
    rcases le_total 0 (u + v) with huv | huv
    · rw [abs_of_nonneg huv]; linarith
    · rw [abs_of_nonpos huv]; linarith
  · rw [abs_of_nonpos hu0, abs_of_nonneg hv0]
    rcases le_total 0 (u + v) with huv | huv
    · rw [abs_of_nonneg huv]; linarith
    · rw [abs_of_nonpos huv]; linarith

private theorem rpow_neg_sub_one_mul_pow_eq_div_pow {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    ((m : ℝ) - 1) ^ (-((m : ℝ) - 1)) * x ^ (m - 1) = (x / ((m : ℝ) - 1)) ^ (m - 1) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [Real.rpow_neg (by linarith), ← hm1_cast, Real.rpow_natCast, div_pow, inv_mul_eq_div]

/-- Unfloored type-region cardinality lower bound for `m ≠ 2`: under `HasAssumption1` alone and
`m ≠ 2`, for all sufficiently large `n` and any nonempty subset `I ⊆ (a_I, b_I)`,
`(m - 1)^{-(m - 1)} √n^{m - 1} ≤ |R_I|`. -/
theorem lemma1_part1_of_ne_two {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ} {P : ℝ → PMF (Fin m)}
    (hA1 : HasAssumption1 m J a b P D aI bI) (hm_ne : m ≠ 2) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) [NeZero n], N₀ ≤ n → ∀ I : Set ℝ,
      I.Nonempty → I ⊆ Set.Ioo aI bI →
        ((m : ℝ) - 1) ^ (-((m : ℝ) - 1)) * (Real.sqrt (n : ℝ)) ^ (m - 1) ≤
          ((typeRegion m n P I).card : ℝ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hA1.hm) with rfl | hm2
  · refine ⟨1, le_refl 1, fun n _ _ I ⟨θ', hθ'⟩ _ ↦ ?_⟩
    let x₀ : Fin n → Fin 1 := fun _ ↦ 0
    have hp0 : (P θ' 0).toReal = 1 := by simpa using PMF.sum_toReal_eq_one (P θ')
    have hπ0 : (empiricalType x₀ 0).toReal = 1 := by
      simpa using PMF.sum_toReal_eq_one (empiricalType x₀)
    have hdist0 : pmfL1Dist (P θ') (empiricalType x₀) = 0 := by
      rw [pmfL1Dist_def, Fin.sum_univ_one, hp0, hπ0, sub_self, abs_zero]
    have hmem : empiricalType x₀ ∈ typeRegion 1 n P I :=
      (mem_typeRegion_iff 1 n P I _).mpr
        ⟨empiricalType_mem_nTypes x₀, θ', hθ', by rw [hdist0]; positivity⟩
    have hcard_pos : 1 ≤ (typeRegion 1 n P I).card :=
      Finset.card_pos.mpr ⟨empiricalType x₀, hmem⟩
    have hlhs : (((Nat.succ 0 : ℕ) : ℝ) - 1) ^ (-(((Nat.succ 0 : ℕ) : ℝ) - 1)) *
        (Real.sqrt (n : ℝ)) ^ (Nat.succ 0 - 1) = 1 := by simp
    rw [hlhs]
    exact_mod_cast hcard_pos
  · have hm3 : 3 ≤ m := by omega
    set p0 : ℝ := minProbOn P (Set.Ioo aI bI)
    have hp0_pos : 0 < p0 := hA1.hp0_pos
    have hm3_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    set B : ℝ := max (4 * ((m : ℝ) - 1) ^ 2) (1 / p0)
    refine ⟨⌈B ^ 2⌉₊ + 1, by omega, fun n _ hn I ⟨θ', hθ'⟩ hI_sub ↦ ?_⟩
    have hn_pos_nat : 0 < n := NeZero.pos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hB_le_sqrt : B ≤ Real.sqrt (n : ℝ) :=
      le_sqrt_of_ceil_sq_add_one_le (le_trans (by positivity) (le_max_left _ _)) hn
    have hsqrt_p0 : 1 ≤ Real.sqrt (n : ℝ) * p0 :=
      (div_le_iff₀ hp0_pos).mp ((le_max_right _ _).trans hB_le_sqrt)
    have hsqrt_le_np0 : Real.sqrt (n : ℝ) ≤ (n : ℝ) * p0 := by
      have hn_sq := (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
      nlinarith [hsqrt_p0, hsqrt_pos]
    set R₀ : ℝ := Real.sqrt (n : ℝ) / ((m : ℝ) - 1)
    have hR₀_ge : 4 * ((m : ℝ) - 1) ≤ R₀ := by
      dsimp [R₀]; rw [le_div_iff₀ hm1_pos]
      nlinarith [(le_max_left (4 * ((m : ℝ) - 1) ^ 2) (1 / p0)).trans hB_le_sqrt]
    have hR₀_le_np0 : R₀ ≤ (n : ℝ) * p0 :=
      (div_le_self (le_of_lt hsqrt_pos) (by linarith)).trans hsqrt_le_np0
    have hθ'_Ioo : θ' ∈ Set.Ioo aI bI := hI_sub hθ'
    have hp_min : ∀ s : Fin m, p0 ≤ (P θ' s).toReal := fun s ↦ minProbOn_le_apply P hθ'_Ioo s
    let x : Fin (m - 1) → ℝ := fun i ↦ (n : ℝ) * (P θ' (castFin i)).toReal
    have hx_ge : ∀ i : Fin (m - 1), R₀ ≤ x i := fun i ↦
      hR₀_le_np0.trans (mul_le_mul_of_nonneg_left (hp_min (castFin i)) (le_of_lt hn_pos))
    let i₀ : Fin (m - 1) := ⟨0, by omega⟩
    let i₁ : Fin (m - 1) := ⟨1, by omega⟩
    have hi₀_ne_i₁ : i₀ ≠ i₁ := fun h ↦ by
      have hval := congrArg Fin.val h; change (0 : ℕ) = 1 at hval; omega
    let rA : Fin (m - 1) → ℝ := fun i ↦ if i = i₀ then 0 else if i = i₁ then R₀ else R₀ / 2
    let rB : Fin (m - 1) → ℝ := fun i ↦ if i = i₀ then R₀ else if i = i₁ then 0 else R₀ / 2
    have hrA_le : ∀ i, rA i ≤ x i := fun i ↦ by dsimp [rA]; split_ifs <;> linarith [hx_ge i]
    have hrB_le : ∀ i, rB i ≤ x i := fun i ↦ by dsimp [rB]; split_ifs <;> linarith [hx_ge i]
    let BoxA : Finset (Fin (m - 1) → ℕ) := boxSet x rA R₀
    let BoxB : Finset (Fin (m - 1) → ℕ) := boxSet x rB (R₀ - 1)
    have hA_b : ∀ f ∈ BoxA, ∀ i, -rA i ≤ (f i : ℝ) - x i ∧ (f i : ℝ) - x i ≤ R₀ - rA i :=
      fun f hf i ↦ mem_boxSet_bounds hrA_le (by linarith) hf i
    have hB_b : ∀ f ∈ BoxB, ∀ i, -rB i ≤ (f i : ℝ) - x i ∧ (f i : ℝ) - x i ≤ R₀ - 1 - rB i :=
      fun f hf i ↦ mem_boxSet_bounds hrB_le (by linarith) hf i
    have hdisj : Disjoint BoxA BoxB := Finset.disjoint_left.mpr (fun f hfA hfB ↦ by
      have h1 := hA_b f hfA i₀; have h2 := hB_b f hfB i₀
      dsimp [rA] at h1; dsimp [rB] at h2; linarith)
    let S : Finset (Fin (m - 1) → ℕ) := BoxA ∪ BoxB
    have hS_valid : ∀ f ∈ S,
        ((0 ≤ (f i₀ : ℝ) - x i₀ ∧ (f i₀ : ℝ) - x i₀ ≤ R₀ ∧
          -R₀ ≤ (f i₁ : ℝ) - x i₁ ∧ (f i₁ : ℝ) - x i₁ ≤ 0) ∨
         (-R₀ ≤ (f i₀ : ℝ) - x i₀ ∧ (f i₀ : ℝ) - x i₀ ≤ 0 ∧
          0 ≤ (f i₁ : ℝ) - x i₁ ∧ (f i₁ : ℝ) - x i₁ ≤ R₀)) ∧
        (∀ i : Fin (m - 1), i ≠ i₀ → i ≠ i₁ → |(f i : ℝ) - x i| ≤ R₀ / 2) := by
      intro f hf; rcases Finset.mem_union.mp hf with hfA | hfB
      · have h0 := hA_b f hfA i₀; have h1 := hA_b f hfA i₁
        dsimp [rA] at h0 h1; simp only [↓reduceIte, Ne.symm hi₀_ne_i₁] at h0 h1
        refine ⟨Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩, fun i hi0 hi1 ↦ ?_⟩
        have hi := hA_b f hfA i; dsimp [rA] at hi; simp only [hi0, hi1, ↓reduceIte] at hi
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h0 := hB_b f hfB i₀; have h1 := hB_b f hfB i₁
        dsimp [rB] at h0 h1; simp only [↓reduceIte, Ne.symm hi₀_ne_i₁] at h0 h1
        refine ⟨Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩, fun i hi0 hi1 ↦ ?_⟩
        have hi := hB_b f hfB i; dsimp [rB] at hi; simp only [hi0, hi1, ↓reduceIte] at hi
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmR₀ : ((m : ℝ) - 1) * R₀ = Real.sqrt (n : ℝ) := mul_div_cancel₀ _ (ne_of_gt hm1_pos)
    have hS_sum : ∀ f ∈ S, ∑ i : Fin (m - 1), f i ≤ n := by
      intro f hf
      rcases hS_valid f hf with ⟨h01, hrest⟩
      refine sum_le_of_forall_le_add hA1.hm hn_pos_nat R₀ hp_min
        (by linarith [hmR₀, hsqrt_le_np0]) (fun i ↦ ?_)
      by_cases hi0 : i = i₀
      · subst hi0; rcases h01 with h | h <;> linarith
      · by_cases hi1 : i = i₁
        · subst hi1; rcases h01 with h | h <;> linarith
        · linarith [(abs_le.mp (hrest i hi0 hi1)).2]
    have hS_dist : ∀ f ∈ S, (hf_sum : ∑ i : Fin (m - 1), f i ≤ n) →
        pmfL1Dist (P θ') (extendPMF (n := n) hA1.hm f hf_sum) ≤ 1 / Real.sqrt (n : ℝ) := by
      intro f hf hf_sum
      rcases hS_valid f hf with ⟨h01, hrest⟩
      rw [pmfL1Dist_extendPMF_eq hA1.hm (P θ') hf_sum]
      let δ : Fin (m - 1) → ℝ := fun i ↦ (f i : ℝ) - x i
      have hdiff_eq : ∀ i : Fin (m - 1),
          (P θ' (castFin i)).toReal - (f i : ℝ) / (n : ℝ) = -δ i / (n : ℝ) := fun i ↦ by
        dsimp [δ, x]; field_simp [ne_of_gt hn_pos]; ring
      have hsum1 : ∑ i : Fin (m - 1), |(P θ' (castFin i)).toReal - (f i : ℝ) / (n : ℝ)| =
          (∑ i : Fin (m - 1), |δ i|) / (n : ℝ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ ↦ by
          rw [hdiff_eq i, abs_div, abs_neg, abs_of_pos hn_pos])
      have hsum2 : |∑ i : Fin (m - 1), ((P θ' (castFin i)).toReal - (f i : ℝ) / (n : ℝ))| =
          |∑ i : Fin (m - 1), (-δ i)| / (n : ℝ) := by
        rw [Finset.sum_congr rfl (fun i _ ↦ hdiff_eq i), ← Finset.sum_div, abs_div,
          abs_of_pos hn_pos]
      rw [hsum1, hsum2, ← add_div]
      let U : Finset (Fin (m - 1)) := (Finset.univ.erase i₁).erase i₀
      have hi₀_mem : i₀ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨hi₀_ne_i₁, Finset.mem_univ i₀⟩
      have hsplit_abs : ∑ i : Fin (m - 1), |δ i| = |δ i₀| + |δ i₁| + ∑ i ∈ U, |δ i| := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ |δ i|) (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) (fun i ↦ |δ i|) hi₀_mem]
        dsimp [U]; ring
      have hsplit_sum : ∑ i : Fin (m - 1), (-δ i) = -(δ i₀ + δ i₁) + ∑ i ∈ U, (-δ i) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ -δ i) (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) (fun i ↦ -δ i) hi₀_mem]
        dsimp [U]; ring
      have habs_sum_le : |∑ i : Fin (m - 1), (-δ i)| ≤ |δ i₀ + δ i₁| + ∑ i ∈ U, |δ i| := by
        rw [hsplit_sum]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]
        have hU_abs : |∑ i ∈ U, (-δ i)| ≤ ∑ i ∈ U, |δ i| :=
          (Finset.abs_sum_le_sum_abs _ U).trans
            (le_of_eq (Finset.sum_congr rfl (fun i _ ↦ abs_neg (δ i))))
        linarith
      have h01_le : |δ i₀| + |δ i₁| + |δ i₀ + δ i₁| ≤ 2 * R₀ :=
        abs_add_abs_add_abs_add_le_two_mul h01
      have hU_le : ∑ i ∈ U, |δ i| ≤ (U.card : ℝ) * (R₀ / 2) := by
        calc
          ∑ i ∈ U, |δ i| ≤ ∑ _i ∈ U, (R₀ / 2) := Finset.sum_le_sum (fun i hi ↦
            hrest i (Finset.mem_erase.mp hi).1
              (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1)
          _ = (U.card : ℝ) * (R₀ / 2) := by simp
      have hU_card : (U.card : ℝ) = (m : ℝ) - 3 := by
        have hc1 : U.card = m - 3 := by
          dsimp [U]
          rw [Finset.card_erase_of_mem hi₀_mem,
            Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
          omega
        rw [hc1, Nat.cast_sub hm3]; norm_num
      have h2U : 2 * ∑ i ∈ U, |δ i| ≤ ((m : ℝ) - 3) * R₀ := by
        have h1 := mul_le_mul_of_nonneg_left hU_le (by norm_num : (0 : ℝ) ≤ 2)
        rw [hU_card] at h1; linarith
      have htotal_le : (∑ i : Fin (m - 1), |δ i|) + |∑ i : Fin (m - 1), (-δ i)| ≤
          Real.sqrt (n : ℝ) := by linarith [hsplit_abs, habs_sum_le, h01_le, h2U, hmR₀]
      exact (div_le_div_of_nonneg_right htotal_le (le_of_lt hn_pos)).trans
        (le_of_eq (sqrt_div_self_eq_one_div_sqrt hn_pos_nat))
    have hcard_S : 2 * (⌊R₀ - 1⌋₊ : ℝ) ^ (m - 1) ≤ (S.card : ℝ) := by
      have hunion : S.card = BoxA.card + BoxB.card := Finset.card_union_of_disjoint hdisj
      have hpow_le : ⌊R₀ - 1⌋₊ ^ (m - 1) ≤ ⌊R₀⌋₊ ^ (m - 1) :=
        Nat.pow_le_pow_left (Nat.floor_mono (by linarith)) (m - 1)
      have hnat : 2 * ⌊R₀ - 1⌋₊ ^ (m - 1) ≤ S.card := by
        rw [hunion, card_boxSet, card_boxSet]; omega
      exact_mod_cast hnat
    have hpow_R₀ : R₀ ^ (m - 1) ≤ 2 * (⌊R₀ - 1⌋₊ : ℝ) ^ (m - 1) := by
      have hpow1 : (R₀ - 2) ^ (m - 1) ≤ (⌊R₀ - 1⌋₊ : ℝ) ^ (m - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Nat.sub_one_lt_floor (R₀ - 1)]) (m - 1)
      have hbern := one_sub_mul_le_pow (ε := 2 / R₀) (by positivity)
        (by rw [div_le_one (by linarith)]; linarith) (m - 1)
      have hhalf : (1 / 2 : ℝ) ≤ 1 - ((m - 1 : ℕ) : ℝ) * (2 / R₀) := by
        rw [Nat.cast_sub hA1.hm, Nat.cast_one]
        have h1 : 2 * ((m : ℝ) - 1) / R₀ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have h2 : ((m : ℝ) - 1) * (2 / R₀) = 2 * ((m : ℝ) - 1) / R₀ := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right (hhalf.trans hbern)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ R₀) (m - 1))
      have hrew : (1 - 2 / R₀) ^ (m - 1) * R₀ ^ (m - 1) = (R₀ - 2) ^ (m - 1) := by
        rw [← mul_pow]; congr 1; field_simp [show R₀ ≠ 0 by linarith]
      rw [hrew] at hmul; linarith
    have hcard_le : (S.card : ℝ) ≤ ((typeRegion m n P I).card : ℝ) := by
      exact_mod_cast (card_le_card_typeBall_of_mapsTo hA1.hm S hS_sum hS_dist).trans
        (card_typeBall_le_card_typeRegion hθ')
    rw [rpow_neg_sub_one_mul_pow_eq_div_pow hm2 (Real.sqrt (n : ℝ))]
    exact (hpow_R₀.trans hcard_S).trans hcard_le

private theorem card_ge_sqrt_of_typeBall_subset_fin_two {n : ℕ} [NeZero n]
    {p₁ p₂ : PMF (Fin 2)} {p0 c : ℝ} {T : Finset (PMF (Fin 2))}
    (hp₁_min : ∀ s : Fin 2, p0 ≤ (p₁ s).toReal) (hp₂_min : ∀ s : Fin 2, p0 ≤ (p₂ s).toReal)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hsqrt_p0 : 1 ≤ Real.sqrt (n : ℝ) * p0)
    (hc_sqrt : 2 ≤ c * Real.sqrt (n : ℝ))
    (hdiff : 2 * c / Real.sqrt (n : ℝ) ≤ (p₂ 0).toReal - (p₁ 0).toReal)
    (hT₁ : typeBall 2 n p₁ (1 / Real.sqrt (n : ℝ)) ⊆ T)
    (hT₂ : typeBall 2 n p₂ (1 / Real.sqrt (n : ℝ)) ⊆ T) :
    Real.sqrt (n : ℝ) ≤ (T.card : ℝ) := by
  classical
  have hn_pos_nat : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn_sq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
  set R : ℝ := Real.sqrt (n : ℝ) / 2
  have hR_le_np0 : R ≤ (n : ℝ) * p0 := by dsimp [R]; nlinarith [hsqrt_p0, hsqrt_pos]
  set x₁ : ℝ := (n : ℝ) * (p₁ 0).toReal
  set x₂ : ℝ := (n : ℝ) * (p₂ 0).toReal
  have hx₁_ge : R ≤ x₁ :=
    hR_le_np0.trans (mul_le_mul_of_nonneg_left (hp₁_min 0) (le_of_lt hn_pos))
  have hcR : c * Real.sqrt (n : ℝ) - R ≤ R := by dsimp [R]; nlinarith [hc_le, hsqrt_pos]
  have hx₂_ge : c * Real.sqrt (n : ℝ) - R ≤ x₂ :=
    hcR.trans (hR_le_np0.trans (mul_le_mul_of_nonneg_left (hp₂_min 0) (le_of_lt hn_pos)))
  have hx_diff : 2 * c * Real.sqrt (n : ℝ) ≤ x₂ - x₁ := by
    have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt hn_pos)
    have hlhs : (n : ℝ) * (2 * c / Real.sqrt (n : ℝ)) = 2 * c * Real.sqrt (n : ℝ) := by
      have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
      conv_lhs => arg 1; rw [hn_sq]
      field_simp
    dsimp [x₁, x₂]; linarith
  let S₁ : Finset (Fin 1 → ℕ) := boxSet (fun _ ↦ x₁) (fun _ ↦ R) (Real.sqrt (n : ℝ))
  let S₂ : Finset (Fin 1 → ℕ) :=
    boxSet (fun _ ↦ x₂) (fun _ ↦ c * Real.sqrt (n : ℝ) - R) (c * Real.sqrt (n : ℝ))
  have h2R : Real.sqrt (n : ℝ) = R + R := by dsimp [R]; ring
  have hS₁_b : ∀ f ∈ S₁, -R ≤ (f 0 : ℝ) - x₁ ∧ (f 0 : ℝ) - x₁ ≤ R := fun f hf ↦ by
    have hb := mem_boxSet_bounds (fun _ ↦ hx₁_ge) (le_of_lt hsqrt_pos) hf 0
    exact ⟨hb.1, by linarith [hb.2, h2R]⟩
  have hS₂_b : ∀ f ∈ S₂, R - c * Real.sqrt (n : ℝ) ≤ (f 0 : ℝ) - x₂ ∧ (f 0 : ℝ) - x₂ ≤ R :=
    fun f hf ↦ by
      have hb := mem_boxSet_bounds (fun _ ↦ hx₂_ge) (by linarith [hc_sqrt]) hf 0
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr (fun f hf₁ hf₂ ↦ by
    nlinarith [(hS₁_b f hf₁).2, (hS₂_b f hf₂).1, hx_diff, hc_pos, hsqrt_pos])
  have hsum_of_bound : ∀ {p : PMF (Fin 2)}, (∀ s : Fin 2, p0 ≤ (p s).toReal) →
      ∀ f : Fin 1 → ℕ, |(f 0 : ℝ) - (n : ℝ) * (p 0).toReal| ≤ R → ∑ i : Fin 1, f i ≤ n := by
    intro p hp_min f hfb
    exact sum_le_of_forall_le_add (m := 2) (by decide) hn_pos_nat R hp_min
      (by norm_num; linarith [hR_le_np0])
      (fun i ↦ by
        fin_cases i
        change (f 0 : ℝ) ≤ (n : ℝ) * (p 0).toReal + R
        linarith [(abs_le.mp hfb).2])
  have hmap : ∀ {p : PMF (Fin 2)}, (∀ s : Fin 2, p0 ≤ (p s).toReal) →
      ∀ f : Fin 1 → ℕ, |(f 0 : ℝ) - (n : ℝ) * (p 0).toReal| ≤ R →
        extendPMFOr (m := 2) (n := n) (by decide) f ∈ typeBall 2 n p (1 / Real.sqrt (n : ℝ)) := by
    intro p hp_min f hfb
    have hsum := hsum_of_bound hp_min f hfb
    rw [extendPMFOr_eq (by decide) hsum, mem_typeBall_iff]
    refine ⟨extendPMF_mem_nTypes (by decide) hsum, ?_⟩
    have hdist_le := pmfL1Dist_extendPMF_le_two_mul_sum (m := 2) (n := n) (by decide) p hsum
    have h0 : |(p (castFin (m := 2) 0)).toReal - (f 0 : ℝ) / (n : ℝ)| ≤ R / (n : ℝ) :=
      abs_sub_castFin_div_le hn_pos_nat hfb
    calc
      pmfL1Dist p (extendPMF (m := 2) (n := n) (by decide) f hsum)
          ≤ 2 * ∑ i : Fin 1, |(p (castFin (m := 2) i)).toReal - (f i : ℝ) / (n : ℝ)| := hdist_le
      _ = 2 * |(p (castFin (m := 2) 0)).toReal - (f 0 : ℝ) / (n : ℝ)| := by simp
      _ ≤ (2 * R) / (n : ℝ) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h0 (by norm_num)
      _ = 1 / Real.sqrt (n : ℝ) := by
        dsimp [R]; rw [mul_div_cancel₀ _ (by norm_num), sqrt_div_self_eq_one_div_sqrt hn_pos_nat]
  have hsum_union : ∀ f ∈ S₁ ∪ S₂, ∑ i : Fin 1, f i ≤ n := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf₁ | hf₂
    · exact hsum_of_bound hp₁_min f (abs_le.mpr (hS₁_b f hf₁))
    · have hb := hS₂_b f hf₂
      exact hsum_of_bound hp₂_min f (abs_le.mpr ⟨by linarith [hb.1, hcR], hb.2⟩)
  have hsub : (S₁ ∪ S₂).image (extendPMFOr (m := 2) (n := n) (by decide)) ⊆ T := by
    intro π hπ
    rcases Finset.mem_image.mp hπ with ⟨f, hf, rfl⟩
    rcases Finset.mem_union.mp hf with hf₁ | hf₂
    · exact hT₁ (hmap hp₁_min f (abs_le.mpr (hS₁_b f hf₁)))
    · have hb := hS₂_b f hf₂
      exact hT₂ (hmap hp₂_min f (abs_le.mpr ⟨by linarith [hb.1, hcR], hb.2⟩))
  have hinj : Set.InjOn (extendPMFOr (m := 2) (n := n) (by decide))
      ((S₁ ∪ S₂ : Finset (Fin 1 → ℕ)) : Set (Fin 1 → ℕ)) :=
    (extendPMFOr_injOn (m := 2) (n := n) (by decide)).mono (fun f hf ↦ hsum_union f hf)
  have hcard_img : (S₁.card : ℝ) + (S₂.card : ℝ) ≤ (T.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj] at h1
    exact_mod_cast h1
  simp only [S₁, S₂, card_boxSet, pow_one] at hcard_img
  linarith [Nat.sub_one_lt_floor (Real.sqrt (n : ℝ)), Nat.sub_one_lt_floor (c * Real.sqrt (n : ℝ))]

/-- Unfloored type-region cardinality lower bound for all `m ≥ 1` under `HasAssumption1` and
`HasAssumption2`: for all sufficiently large `n` and any subinterval `[u, v] ⊆ (a_I, b_I)` of
length `v - u = 1 / √n`, `(m - 1)^{-(m - 1)} √n^{m - 1} ≤ |R_{[u, v]}|`. -/
theorem lemma1_part1_of_assumption2 {m : ℕ} {J : Set ℝ} {a b D F aI bI : ℝ} {P : ℝ → PMF (Fin m)}
    (hA1 : HasAssumption1 m J a b P D aI bI) (hA2 : HasAssumption2 m J P F) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) [NeZero n], N₀ ≤ n → ∀ u v : ℝ,
      Set.Icc u v ⊆ Set.Ioo aI bI →
      v - u = 1 / Real.sqrt (n : ℝ) →
        ((m : ℝ) - 1) ^ (-((m : ℝ) - 1)) * (Real.sqrt (n : ℝ)) ^ (m - 1) ≤
          ((typeRegion m n P (Set.Icc u v)).card : ℝ) := by
  by_cases hm_ne : m ≠ 2
  · rcases lemma1_part1_of_ne_two hA1 hm_ne with ⟨N₀, hN₀_one, hN₀⟩
    refine ⟨N₀, hN₀_one, fun n _ hn u v hI hlen ↦ ?_⟩
    have hn_pos : 0 < n := NeZero.pos n
    have hpos : 0 < 1 / Real.sqrt (n : ℝ) := by positivity
    exact hN₀ n hn (Set.Icc u v) (Set.nonempty_Icc.mpr (by linarith)) hI
  · push Not at hm_ne; subst hm_ne
    rcases hA1.exists_lipschitz with ⟨δ₁, hδ₁_pos, hlip⟩
    rcases hA2.exists_lower_lipschitz with ⟨ε₂, hε₂_pos, hlow⟩
    set p0 : ℝ := minProbOn P (Set.Ioo aI bI)
    have hp0_pos : 0 < p0 := hA1.hp0_pos
    set c : ℝ := min (F / 4) (1 / 4)
    have hc_pos : 0 < c := lt_min (by linarith [hA2.hF_pos]) (by norm_num)
    have hc_le : c ≤ 1 / 4 := min_le_right _ _
    have hc_le_F : 4 * c ≤ F := by linarith [min_le_left (F / 4) (1 / 4)]
    set B : ℝ := max (1 / δ₁) (max (2 * D / ε₂) (max (1 / p0) (2 / c)))
    refine ⟨⌈B ^ 2⌉₊ + 1, by omega, fun n _ hn u v hI hlen ↦ ?_⟩
    have hn_pos_nat : 0 < n := NeZero.pos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hB_le_sqrt : B ≤ Real.sqrt (n : ℝ) :=
      le_sqrt_of_ceil_sq_add_one_le (le_trans (by positivity) (le_max_left _ _)) hn
    have hvu : u ≤ v := by linarith [show 0 < 1 / Real.sqrt (n : ℝ) by positivity]
    have hu_mem : u ∈ Set.Icc u v := ⟨le_refl u, hvu⟩
    have hv_mem : v ∈ Set.Icc u v := ⟨hvu, le_refl v⟩
    have hI_J : Set.Icc u v ⊆ J := hI.trans hA1.hI_sub
    have habs_uv : |u - v| = 1 / Real.sqrt (n : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu), hlen]
    have huv_le_δ : |u - v| ≤ δ₁ := by
      rw [habs_uv, div_le_iff₀ hsqrt_pos]
      nlinarith [(div_le_iff₀ hδ₁_pos).mp ((le_max_left _ _).trans hB_le_sqrt)]
    have hdist_lt_ε : pmfL1Dist (P u) (P v) < ε₂ := by
      have h1 := hlip u (hI_J hu_mem) v (hI_J hv_mem) huv_le_δ
      rw [habs_uv] at h1
      have h3 : 2 * D ≤ Real.sqrt (n : ℝ) * ε₂ :=
        (div_le_iff₀ hε₂_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hB_le_sqrt)
      have h4 : D * (1 / Real.sqrt (n : ℝ)) < ε₂ := by
        rw [mul_one_div, div_lt_iff₀ hsqrt_pos]; linarith [hA1.hD_pos]
      exact lt_of_le_of_lt h1 h4
    have hdist_ge : F / Real.sqrt (n : ℝ) ≤ pmfL1Dist (P u) (P v) := by
      have h1 := hlow u (hI_J hu_mem) v (hI_J hv_mem) hdist_lt_ε
      rwa [habs_uv, mul_one_div] at h1
    have hl1_eq : pmfL1Dist (P u) (P v) = 2 * |(P u 0).toReal - (P v 0).toReal| := by
      rw [pmfL1Dist_fin_two_eq_two_mul_abs (P u) (P v),
        ← abs_sub_toReal_fin_two_zero_eq_one (P u) (P v)]
    have habs_p0_ge : 2 * c / Real.sqrt (n : ℝ) ≤ |(P u 0).toReal - (P v 0).toReal| := by
      have h1 : 4 * c / Real.sqrt (n : ℝ) ≤ 2 * |(P u 0).toReal - (P v 0).toReal| := by
        rw [← hl1_eq]
        exact (div_le_div_of_nonneg_right hc_le_F (le_of_lt hsqrt_pos)).trans hdist_ge
      have h2 : 4 * c / Real.sqrt (n : ℝ) = 2 * (2 * c / Real.sqrt (n : ℝ)) := by ring
      linarith
    have hsqrt_p0 : 1 ≤ Real.sqrt (n : ℝ) * p0 :=
      (div_le_iff₀ hp0_pos).mp
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB_le_sqrt)
    have hc_sqrt : 2 ≤ c * Real.sqrt (n : ℝ) := by
      have h2 := (div_le_iff₀ hc_pos).mp
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB_le_sqrt)
      linarith
    have hlhs : (((2 : ℕ) : ℝ) - 1) ^ (-(((2 : ℕ) : ℝ) - 1)) * (Real.sqrt (n : ℝ)) ^ (2 - 1) =
        Real.sqrt (n : ℝ) := by norm_num
    rw [hlhs]
    rcases le_total (P u 0).toReal (P v 0).toReal with hp_le | hp_le
    · have hdiff : 2 * c / Real.sqrt (n : ℝ) ≤ (P v 0).toReal - (P u 0).toReal := by
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp_le)] at habs_p0_ge
      exact card_ge_sqrt_of_typeBall_subset_fin_two
        (fun s ↦ minProbOn_le_apply P (hI hu_mem) s) (fun s ↦ minProbOn_le_apply P (hI hv_mem) s)
        hc_pos hc_le hsqrt_p0 hc_sqrt hdiff
        (typeBall_subset_typeRegion hu_mem) (typeBall_subset_typeRegion hv_mem)
    · have hdiff : 2 * c / Real.sqrt (n : ℝ) ≤ (P u 0).toReal - (P v 0).toReal := by
        rwa [abs_of_nonneg (sub_nonneg.mpr hp_le)] at habs_p0_ge
      exact card_ge_sqrt_of_typeBall_subset_fin_two
        (fun s ↦ minProbOn_le_apply P (hI hv_mem) s) (fun s ↦ minProbOn_le_apply P (hI hu_mem) s)
        hc_pos hc_le hsqrt_p0 hc_sqrt hdiff
        (typeBall_subset_typeRegion hv_mem) (typeBall_subset_typeRegion hu_mem)

/-! ### Binary Sharpness Counterexample under Assumption 1 Alone -/

/-- The constant binary uniform family `P_θ = Uniform(Fin 2)` on `Fin 2`. -/
noncomputable def constHalfPMF (_θ : ℝ) : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ENNReal)) (by
    rw [Fin.sum_univ_two]
    exact ENNReal.add_halves 1)

@[simp, grind =]
theorem toReal_constHalfPMF_apply (θ : ℝ) (x : Fin 2) : (constHalfPMF θ x).toReal = 1 / 2 := by
  rw [constHalfPMF, PMF.ofFintype_apply]
  norm_num

/-- The constant binary family `constHalfPMF` satisfies `HasAssumption1` on `[0, 1]` with
upper Lipschitz constant `D = 1` and interior subinterval `(1/4, 3/4)`. -/
theorem hasAssumption1_constHalfPMF :
    HasAssumption1 2 (Set.Icc (0 : ℝ) 1) 0 1 constHalfPMF 1 (1 / 4) (3 / 4) where
  hJ_oo := Set.Ioo_subset_Icc_self
  hJ_cc := Set.Subset.rfl
  hm := by decide
  hD_pos := by norm_num
  exists_lipschitz := ⟨1, by norm_num, fun θ _ θ' _ _ ↦ by
    have h0 : pmfL1Dist (constHalfPMF θ) (constHalfPMF θ') = 0 := by
      rw [pmfL1Dist_def]; simp
    rw [h0]; positivity⟩
  hI_lt := by norm_num
  hI_sub := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  hp0_pos := by
    have hge : (1 / 2 : ℝ) ≤ minProbOn constHalfPMF (Set.Ioo (1 / 4) (3 / 4)) := by
      rw [minProbOn_def]
      refine le_csInf ⟨1 / 2, 1 / 2, ⟨by norm_num, by norm_num⟩, 0,
        toReal_constHalfPMF_apply (1 / 2) 0⟩ ?_
      rintro q ⟨θ, _, x, rfl⟩
      rw [toReal_constHalfPMF_apply]
    linarith

/-- Sharpness counterexample for the binary alphabet (`m = 2`) under `HasAssumption1` alone: for
the constant binary uniform family `constHalfPMF`, at every sample size `n = 4 M² + 4 M + 4`
(`M ≥ 1`), and for any nonempty parameter subset `I`, the type region `R_I` has cardinality
`2 M + 1 < √n`. -/
theorem lemma1_part1_counterexample_m_eq_two {M : ℕ} (hM : 1 ≤ M) {I : Set ℝ}
    (hI : I.Nonempty) :
    let n := 4 * M ^ 2 + 4 * M + 4
    ((typeRegion 2 n constHalfPMF I).card : ℝ) = (2 * (M : ℝ) + 1) ∧
      ((typeRegion 2 n constHalfPMF I).card : ℝ) <
        ((2 : ℝ) - 1) ^ (-((2 : ℝ) - 1)) * (Real.sqrt (n : ℝ)) ^ (2 - 1) := by
  classical
  dsimp only
  set n : ℕ := 4 * M ^ 2 + 4 * M + 4
  set n₀ : ℕ := 2 * M ^ 2 + 2 * M + 2
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_eq_two_n₀ : (n : ℝ) = 2 * (n₀ : ℝ) := by dsimp [n, n₀]; push_cast; ring
  have hn_val : (n : ℝ) = 4 * (M : ℝ) ^ 2 + 4 * (M : ℝ) + 4 := by dsimp [n]; push_cast; ring
  have hn₀_val : (n₀ : ℝ) = 2 * (M : ℝ) ^ 2 + 2 * (M : ℝ) + 2 := by dsimp [n₀]; push_cast; ring
  have hregion_eq : typeRegion 2 n constHalfPMF I =
      (Finset.Icc (2 * M ^ 2 + M + 2) (2 * M ^ 2 + 3 * M + 2)).image
        (fun k : ℕ ↦ extendPMFOr (m := 2) (n := n) (by decide) (fun _ ↦ k)) := by
    rcases hI with ⟨θ₀, hθ₀⟩
    ext π; rw [mem_typeRegion_iff, Finset.mem_image]
    constructor
    · rintro ⟨hπ_nTypes, θ', _, hdist⟩
      rcases (mem_nTypes_iff_exists_count π).mp hπ_nTypes with ⟨c, hc_sum, hπ_eq⟩
      rw [Fin.sum_univ_two] at hc_sum
      let k : ℕ := c 0
      have hk_sum : ∑ i : Fin 1, (fun _ : Fin 1 ↦ k) i ≤ n := by
        simpa [k] using (show c 0 ≤ n by omega)
      have hπ_ext : extendPMFOr (m := 2) (n := n) (by decide) (fun _ ↦ k) = π := by
        rw [extendPMFOr_eq (by decide) hk_sum]
        refine PMF.ext (fun s ↦ ?_)
        refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ s)).mp ?_
        rw [toReal_extendPMF_apply]
        fin_cases s
        · change (extendCount (m := 2) n (fun _ ↦ k) 0 : ℝ) / (n : ℝ) = (π 0).toReal
          rw [hπ_eq 0]; rfl
        · change (extendCount (m := 2) n (fun _ ↦ k) 1 : ℝ) / (n : ℝ) = (π 1).toReal
          have hcnt1 : extendCount (m := 2) n (fun _ ↦ k) 1 = c 1 := by
            dsimp [extendCount]
            change (if h : 1 < 1 then k else n - k) = c 1; simp; omega
          rw [hcnt1, hπ_eq 1]
      have hl1 : pmfL1Dist (constHalfPMF θ') π = 2 * |(k : ℝ) / (n : ℝ) - 1 / 2| := by
        rw [pmfL1Dist_fin_two_eq_two_mul_abs, ← abs_sub_toReal_fin_two_zero_eq_one,
          toReal_constHalfPMF_apply, hπ_eq 0, abs_sub_comm]
      have hdiff_le : 2 * |(k : ℝ) - (n₀ : ℝ)| ≤ Real.sqrt (n : ℝ) := by
        have h1 : 2 * |(k : ℝ) / (n : ℝ) - 1 / 2| ≤ 1 / Real.sqrt (n : ℝ) := by rwa [← hl1]
        have h2 : |(k : ℝ) / (n : ℝ) - 1 / 2| = |(k : ℝ) - (n₀ : ℝ)| / (n : ℝ) := by
          have : (k : ℝ) / (n : ℝ) - 1 / 2 = ((k : ℝ) - (n₀ : ℝ)) / (n : ℝ) := by
            rw [hn_eq_two_n₀]; field_simp [ne_of_gt hn₀_pos]
          rw [this, abs_div, abs_of_pos hn_pos]
        rw [h2] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
        have h3 : (n : ℝ) * (2 * (|(k : ℝ) - (n₀ : ℝ)| / (n : ℝ))) =
            2 * |(k : ℝ) - (n₀ : ℝ)| := by field_simp [ne_of_gt hn_pos]
        have hn_sq := (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
        have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
        have h4 : (n : ℝ) * (1 / Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) := by
          conv_lhs => arg 1; rw [hn_sq]
          field_simp
        linarith
      have hsq_le : 4 * ((k : ℝ) - (n₀ : ℝ)) ^ 2 ≤ (n : ℝ) := by
        have hsq := pow_le_pow_left₀ (by positivity) hdiff_le 2
        rw [Real.sq_sqrt (le_of_lt hn_pos)] at hsq
        nlinarith [sq_abs ((k : ℝ) - (n₀ : ℝ))]
      have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hk_ge : 2 * M ^ 2 + M + 2 ≤ k := by
        by_contra hlt
        have hle_r : (k : ℝ) + 1 ≤ 2 * (M : ℝ) ^ 2 + (M : ℝ) + 2 := by
          exact_mod_cast (show k + 1 ≤ 2 * M ^ 2 + M + 2 by omega)
        nlinarith
      have hk_le : k ≤ 2 * M ^ 2 + 3 * M + 2 := by
        by_contra hgt
        have hge_r : 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) + 3 ≤ (k : ℝ) := by
          exact_mod_cast (show 2 * M ^ 2 + 3 * M + 3 ≤ k by omega)
        nlinarith
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, hπ_ext⟩
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      have hsum : ∑ i : Fin 1, (fun _ : Fin 1 ↦ k) i ≤ n := by
        simpa using (show k ≤ n by omega)
      rw [extendPMFOr_eq (by decide) hsum]
      refine ⟨extendPMF_mem_nTypes (by decide) hsum, θ₀, hθ₀, ?_⟩
      have hl1 := pmfL1Dist_extendPMF_le_two_mul_sum (m := 2) (n := n) (by decide)
        (constHalfPMF θ₀) hsum
      rw [Fin.sum_univ_one] at hl1
      have h0 : (constHalfPMF θ₀ (castFin (m := 2) 0)).toReal - (k : ℝ) / (n : ℝ) =
          -((k : ℝ) - (n₀ : ℝ)) / (n : ℝ) := by
        rw [toReal_constHalfPMF_apply, hn_eq_two_n₀]; field_simp [ne_of_gt hn₀_pos]; ring
      have hk1_r : 2 * (M : ℝ) ^ 2 + (M : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2_r : (k : ℝ) ≤ 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) + 2 := by exact_mod_cast hk.2
      have habs_k : |(k : ℝ) - (n₀ : ℝ)| ≤ (M : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2M_le : 2 * (M : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))]
        exact Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity])
      calc
        pmfL1Dist (constHalfPMF θ₀) (extendPMF (m := 2) (n := n) (by decide) (fun _ ↦ k) hsum)
            ≤ 2 * |(constHalfPMF θ₀ (castFin (m := 2) 0)).toReal - (k : ℝ) / (n : ℝ)| := hl1
        _ = 2 * |(k : ℝ) - (n₀ : ℝ)| / (n : ℝ) := by
          rw [h0, abs_div, abs_neg, abs_of_pos hn_pos, mul_div_assoc]
        _ ≤ Real.sqrt (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left habs_k (by norm_num)).trans h2M_le) (le_of_lt hn_pos)
        _ = 1 / Real.sqrt (n : ℝ) := sqrt_div_self_eq_one_div_sqrt hn_pos_nat
  have hinj : Set.InjOn (fun k : ℕ ↦ extendPMFOr (m := 2) (n := n) (by decide) (fun _ ↦ k))
      ((Finset.Icc (2 * M ^ 2 + M + 2) (2 * M ^ 2 + 3 * M + 2) : Finset ℕ) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    have hsum₁ : ∑ i : Fin 1, (fun _ : Fin 1 ↦ k₁) i ≤ n := by simpa using (show k₁ ≤ n by omega)
    have hsum₂ : ∑ i : Fin 1, (fun _ : Fin 1 ↦ k₂) i ≤ n := by simpa using (show k₂ ≤ n by omega)
    have hfn := extendPMFOr_injOn (m := 2) (n := n) (by decide) hsum₁ hsum₂ h
    exact congrFun hfn 0
  have hcard : (typeRegion 2 n constHalfPMF I).card = 2 * M + 1 := by
    rw [hregion_eq, Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hcard_r : ((typeRegion 2 n constHalfPMF I).card : ℝ) = 2 * (M : ℝ) + 1 := by
    rw [hcard]; push_cast; ring
  refine ⟨hcard_r, ?_⟩
  have hrhs : ((2 : ℝ) - 1) ^ (-((2 : ℝ) - 1)) * (Real.sqrt (n : ℝ)) ^ (2 - 1) =
      Real.sqrt (n : ℝ) := by norm_num
  rw [hcard_r, hrhs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) + 1)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- Explicit negation of the literal `m = 2` Lemma 1, Part 1 bound under `HasAssumption1` alone:
for `constHalfPMF` (which satisfies `hasAssumption1_constHalfPMF`), there is no sample-size
threshold `N₀` above which `(2 - 1)^{-(2 - 1)} √n^{2 - 1} ≤ |R_{[u, v]}|` holds on every
subinterval `[u, v] ⊆ (1/4, 3/4)` of length `1 / √n`. -/
theorem not_lemma1_part1_constHalfPMF :
    ¬ ∃ N₀ : ℕ, ∀ (n : ℕ) [NeZero n], N₀ ≤ n → ∀ u v : ℝ,
      Set.Icc u v ⊆ Set.Ioo (1 / 4 : ℝ) (3 / 4) →
      v - u = 1 / Real.sqrt (n : ℝ) →
        ((2 : ℝ) - 1) ^ (-((2 : ℝ) - 1)) * (Real.sqrt (n : ℝ)) ^ (2 - 1) ≤
          ((typeRegion 2 n constHalfPMF (Set.Icc u v)).card : ℝ) := by
  rintro ⟨N₀, hN₀⟩
  set M : ℕ := max 1 N₀
  have hM : 1 ≤ M := le_max_left 1 N₀
  set n : ℕ := 4 * M ^ 2 + 4 * M + 4
  have hn_pos_nat : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos_nat⟩
  have hn_ge : N₀ ≤ n := by
    have h1 : N₀ ≤ M := le_max_right 1 N₀
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) M
    omega
  have hn_ge12 : (12 : ℝ) ≤ (n : ℝ) := by
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hn_val : (n : ℝ) = 4 * (M : ℝ) ^ 2 + 4 * (M : ℝ) + 4 := by dsimp [n]; push_cast; ring
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge : 3 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  set u : ℝ := 1 / 2 - 1 / (2 * Real.sqrt (n : ℝ))
  set v : ℝ := 1 / 2 + 1 / (2 * Real.sqrt (n : ℝ))
  have huv : u ≤ v := by dsimp [u, v]; linarith [show 0 < 1 / (2 * Real.sqrt (n : ℝ)) by positivity]
  have hsub : Set.Icc u v ⊆ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
    intro θ hθ
    have hinv : 1 / (2 * Real.sqrt (n : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp [u, v] at hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hlen : v - u = 1 / Real.sqrt (n : ℝ) := by dsimp [u, v]; ring
  have hle := hN₀ n hn_ge u v hsub hlen
  have hlt := (lemma1_part1_counterexample_m_eq_two hM (Set.nonempty_Icc.mpr huv)).2
  linarith

end Papers.arxiv_2610_11960
