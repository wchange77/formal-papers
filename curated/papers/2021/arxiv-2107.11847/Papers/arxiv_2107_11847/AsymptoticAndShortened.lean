module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Shutty, Mary Wootters, "Low-bandwidth
   recovery of linear functions of Reed-Solomon-encoded data", arXiv:2107.11847 (v1),
   https://arxiv.org/abs/2107.11847, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.117. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2107_11847.MainScheme

/-!
# Shortened Reed–Solomon Codes, Asymptotic Theorem, and Non-Vacuity Witnesses

This module completes Section 5 (`proofs.tex`) and Section 1 (`intro.tex`) of Shutty and Wootters
(*Low-bandwidth recovery of linear functions of Reed-Solomon-encoded data*, `arXiv:2107.11847v1`):

1. **Shortened Reed–Solomon codes (`exists_faultTolerantEvaluationScheme_shortened`,
   Remark 8, `proofs.tex:89-94`)**: extends Theorem 13 from full-length `n = Q`
   (`Function.Bijective`)
   to arbitrary `[n, k]` Reed–Solomon codes (`Function.Injective α`, `n ≤ Q`) whenever the combined
   count `(Q - n) + |I|` of unused field elements and failed nodes satisfies `(Q - n) + |I| < γ Q`,
   achieving bandwidth at most `(n - |I|) * (1 / (ε - δ)) * ⌈log_2 q⌉`.
2. **Simplified asymptotic theorem (`exists_evaluationScheme_informal`, `intro.tex:90-96`,
   Theorem 3)**: proves with universal constants (`c₁ = 4`, `c₂ = 6`, `C = 8`) quantified
   outside `{ε γ : ℝ}` that for every `0 < γ < ε < 1`, there exists an explicit threshold
   `q₀ : ℕ` satisfying `2 ≤ q₀` and `4 / (ε - γ) ≤ q₀ ≤ 6 / (ε - γ)` (`q₀ = Θ(1 / (ε - γ))`) such
   that every full-length Reed–Solomon code over `F / B` (`|B| = q ≥ q₀`, `[F : B] = t ≥ 2`,
   `n = Q = q^t`, `k ≤ (1 - ε) n`, `|I| < γ n`) admits an `I`-fault-tolerant evaluation scheme for
   all linear functions with bandwidth at most `8 * (n * log_2 q / (ε - γ))`.
3. **Intended-domain non-vacuity witnesses (`rateHalf_nonvacuous_q2_t2`,
   `mainScheme_nonvacuous_q3_t2`, `mainScheme_nonvacuous_highRate_q7_t2`)**: instantiates Theorem 12
   on `𝔽_4 / 𝔽_2` (`[4, 1]` code, `4` bits) and Theorem 13 both on
   `𝔽_9 / 𝔽_3` and in the high-rate, multi-window, non-empty erasure regime on `𝔽_{49} / 𝔽_7`
   (`q = 7, t = 2, n = 49, k = 28 > 49 / 2, |I| = 6`, rate `4 / 7 > 1 / 2`, `s = 3` windows).

## Main declarations

* `Papers.arxiv_2107_11847.exists_faultTolerantEvaluationScheme_shortened`: shortened RS remark
  (Remark 8, `proofs.tex:89-94`).
* `Papers.arxiv_2107_11847.exists_evaluationScheme_informal`: Theorem 3
  (`intro.tex:90-96`).
* `Papers.arxiv_2107_11847.rateHalf_nonvacuous_q2_t2`,
  `Papers.arxiv_2107_11847.mainScheme_nonvacuous_q3_t2`,
  `Papers.arxiv_2107_11847.mainScheme_nonvacuous_highRate_q7_t2`: concrete non-vacuity witnesses.

## Source correspondence

* `proofs.tex:89-94` (Remark 8): `exists_faultTolerantEvaluationScheme_shortened`.
* `intro.tex:90-96` (Theorem 3): `exists_evaluationScheme_informal`.

## Formalization notes

* **`intro.tex:94` (Theorem 3)**: `"let k = (1 - \eps) n"` omits integer rounding; we quantify
  over all integer dimensions `k : ℕ` with `(k : ℝ) ≤ (1 - ε) * n` under `0 < γ < ε < 1`, matching
  Theorem 13 (see `README.md` `## Formalization Notes` Item 3).
* **`proofs.tex:89-94` (Remark 8)**: requires strict `(Q - n) + |I| < γ * Q` to match Theorem 13's
  strict `|I| < γ * Q` hypothesis (see `README.md` `## Formalization Notes` Item 6).
-/

public section

open Finset Function Matrix Polynomial Submodule TauCeti
open scoped Matrix

namespace Papers.arxiv_2107_11847

/-! ### Shortened Reed–Solomon Remark (`proofs.tex:89-94`) -/

section ShortenedRS

/-- **Remark 8 (`proofs.tex:89-94`, shortened Reed–Solomon codes)**: Theorem 13 extends to
shorter `[n, k]` Reed–Solomon codes (`α : ι → F` injective, `n ≤ Q = q^t`) whenever the total
number `(Q - n) + |I|` of omitted evaluation points in `F \ range α` and failed nodes in `I` is
strictly less than `γ Q`, achieving bandwidth at most `(n - |I|) * (1 / (ε - δ)) * ⌈log_2 q⌉`
while tolerating failures in `I`. -/
theorem exists_faultTolerantEvaluationScheme_shortened
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α)
    (ht : 2 ≤ Module.finrank B F)
    {ε γ δ : ℝ} (hγ : 0 < γ) (hδ_ge : γ + 1 / (Fintype.card B : ℝ) ≤ δ) (hεδ : δ < ε)
    {m : ℕ} (hm_eq : (ε - δ) * (Fintype.card B : ℝ) = m)
    {k : ℕ}
    (hk_le : (k : ℝ) ≤ (Fintype.card B ^ Module.finrank B F : ℕ) * (1 - ε))
    (I : Finset ι)
    (hI_short :
      (((Fintype.card B ^ Module.finrank B F - Fintype.card ι) + I.card : ℕ) : ℝ) <
        γ * (Fintype.card B ^ Module.finrank B F : ℕ)) :
    HasFaultTolerantEvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily Set.univ)
      ((Fintype.card ι - I.card : ℝ) * (1 / (ε - δ)) * (Nat.clog 2 (Fintype.card B) : ℝ))
      (I : Set ι) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  have hcardF : Fintype.card F = Q := by
    dsimp only [Q, q, t]
    simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := B) (V := F)
  have hn_le_Q : Fintype.card ι ≤ Q := by
    rw [← hcardF]
    exact Fintype.card_le_of_injective α hα
  let S : Finset F := Finset.univ.image α
  let U : Finset F := Finset.univ \ S
  have hS_card : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ]
  have hU_card : U.card = Q - Fintype.card ι := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcardF, hS_card]
  let αEmb : ι ↪ F := ⟨α, hα⟩
  let I_ext : Finset F := U ∪ I.map αEmb
  have hdisj : Disjoint U (I.map αEmb) := by
    rw [Finset.disjoint_left]
    intro z hzU hzI
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hzI
    exact (Finset.mem_sdiff.mp hzU).2 (Finset.mem_image_of_mem α (Finset.mem_univ j))
  have hI_ext_card : I_ext.card = (Q - Fintype.card ι) + I.card := by
    dsimp only [I_ext]
    rw [Finset.card_union_of_disjoint hdisj, hU_card, Finset.card_map]
  have hI_ext_lt : (I_ext.card : ℝ) < γ * (Q : ℝ) := by
    rw [hI_ext_card]
    exact hI_short
  have hfull := exists_faultTolerantEvaluationScheme_main
    (B := B) (F := F) (ι := F) Function.bijective_id ht hγ hδ_ge hεδ hm_eq hk_le I_ext hI_ext_lt
  rw [hasFaultTolerantEvaluationScheme_iff] at hfull ⊢
  obtain ⟨_, Φ, hbw, htol⟩ := hfull
  rw [EvaluationScheme.hasBandwidth_iff] at hbw
  rw [EvaluationScheme.toleratesFailures_iff] at htol
  have hzero_outside : ∀ (f : linearFunctionFamily (Set.univ : Set (Fin k → F))) (z : F),
      z ∉ S → Φ.bits f z = 0 := by
    intro f z hzS
    have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩
    exact htol f z (Finset.mem_coe.mpr (Finset.mem_union_left _ hzU))
  have hsum_bits_eq : ∀ f : linearFunctionFamily (Set.univ : Set (Fin k → F)),
      (∑ j : ι, Φ.bits f (α j)) = ∑ z : F, Φ.bits f z := by
    intro f
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ S) (f := fun z : F ↦ Φ.bits f z)).symm
    have hU0 : ∑ z ∈ Finset.univ \ S, Φ.bits f z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hzero_outside f z (Finset.mem_sdiff.mp hz).2
    rw [hsplit, hU0, zero_add]
    dsimp only [S]
    rw [Finset.sum_image (fun j₁ _ j₂ _ heq ↦ hα heq)]
  have hsub_eq : (Fintype.card F - I_ext.card : ℝ) = (Fintype.card ι - I.card : ℝ) := by
    have hI_le_ι : I.card ≤ Fintype.card ι := Finset.card_le_univ I
    rw [hcardF, hI_ext_card]
    push_cast
    rw [Nat.cast_sub hn_le_Q]
    ring
  have hεδ_pos : 0 < ε - δ := sub_pos.mpr hεδ
  have hbw_nonneg : 0 ≤ (Fintype.card ι - I.card : ℝ) * (1 / (ε - δ)) * (Nat.clog 2 q : ℝ) := by
    have hI_le_ι : (I.card : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ I)
    exact mul_nonneg (mul_nonneg (by linarith) (le_of_lt (one_div_pos.mpr hεδ_pos)))
      (Nat.cast_nonneg _)
  let castMsg : ∀ f : linearFunctionFamily (Set.univ : Set (Fin k → F)),
      (Fin (∑ j : ι, Φ.bits f (α j)) → Bool) ≃ (Fin (∑ z : F, Φ.bits f z) → Bool) :=
    fun f ↦ Equiv.arrowCongr (finCongr (hsum_bits_eq f)) (Equiv.refl Bool)
  let packFull : ∀ f : linearFunctionFamily (Set.univ : Set (Fin k → F)),
      (∀ j : ι, Fin (Φ.bits f (α j)) → Bool) → (∀ z : F, Fin (Φ.bits f z) → Bool) :=
    fun f w z ↦
      if hz : z ∈ S then
        let j₀ : ι := (Finset.mem_image.mp hz).choose
        have hj₀ : α j₀ = z := (Finset.mem_image.mp hz).choose_spec.2
        w j₀ ∘ finCongr (congrArg (Φ.bits f) hj₀.symm)
      else
        fun r ↦ Fin.elim0 (hzero_outside f z hz ▸ r)
  refine ⟨hbw_nonneg, ⟨{
    bits := fun f j ↦ Φ.bits f (α j)
    localEnc := fun f j sym ↦ Φ.localEnc f (α j) sym
    decode := fun f msg ↦
      Φ.decode f (bitsPiEquiv (Φ.bits f)
        (packFull f ((bitsPiEquiv (fun j : ι ↦ Φ.bits f (α j))).symm msg)))
    correct := fun f x ↦ by
      have hp : packFull f ((bitsPiEquiv (fun j : ι ↦ Φ.bits f (α j))).symm
          (bitsPiEquiv (fun j : ι ↦ Φ.bits f (α j))
            (fun j : ι ↦ Φ.localEnc f (α j) (reedSolomonEncode α k x j)))) =
          fun z : F ↦ Φ.localEnc f z (reedSolomonEncode id k x z) := by
        ext z r
        rw [Equiv.symm_apply_apply]
        dsimp only [packFull]
        split_ifs with hz
        · have haux : ∀ {j₀ : ι} (hj₀ : α j₀ = z) (r : Fin (Φ.bits f z)),
              Φ.localEnc f (α j₀) (reedSolomonEncode α k x j₀)
                (finCongr (congrArg (Φ.bits f) hj₀.symm) r) =
                Φ.localEnc f z (reedSolomonEncode id k x z) r := by
            intro j₀ hj₀ r
            subst hj₀
            have hrs : reedSolomonEncode α k x j₀ = reedSolomonEncode id k x (α j₀) := by
              simp [reedSolomonEncode_apply]
            simp [hrs]
          exact haux (Finset.mem_image.mp hz).choose_spec.2 r
        · exact Fin.elim0 (hzero_outside f z hz ▸ r)
      rw [hp]
      exact Φ.correct f x
  }, ?_, ?_⟩⟩
  · rw [EvaluationScheme.hasBandwidth_iff]
    intro f
    change ((∑ j : ι, Φ.bits f (α j) : ℕ) : ℝ) ≤ _
    rw [hsum_bits_eq f, ← hsub_eq]
    exact hbw f
  · rw [EvaluationScheme.toleratesFailures_iff]
    intro f j hj
    have hj_mem : α j ∈ I_ext :=
      Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_coe.mp hj, rfl⟩)
    exact htol f (α j) (Finset.mem_coe.mpr hj_mem)

end ShortenedRS

/-! ### Simplified Asymptotic Theorem (Theorem 3) and Non-Vacuity Witnesses -/

section InformalAndWitnesses

/-- **Theorem 3 (simplified asymptotic form, `intro.tex:90-96`)**: there exist
universal constants `c₁, c₂, C > 0` (`c₁ = 4`, `c₂ = 6`, `C = 8`) such that for every real
`0 < γ < ε < 1`, there exists an explicit prime-power threshold `q₀ : ℕ` satisfying `2 ≤ q₀` and
`c₁ / (ε - γ) ≤ q₀ ≤ c₂ / (ε - γ)` (`q₀ = Θ(1 / (ε - γ))`) for which every full-length
Reed–Solomon code over `F / B` (`|B| = q ≥ q₀`, `[F : B] = t ≥ 2`, `n = Q = q^t`,
`(k : ℝ) ≤ (1 - ε) n`) and failure set `I` (`|I| < γ n`) admits an evaluation scheme for all linear
functions tolerating failures in `I` with bandwidth at most `C * (n * log_2 q / (ε - γ))`. -/
theorem exists_evaluationScheme_informal :
    ∃ (c₁ c₂ C : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ {ε γ : ℝ}, 0 < γ → γ < ε → ε < 1 →
        ∃ q₀ : ℕ, 2 ≤ q₀ ∧
          c₁ / (ε - γ) ≤ (q₀ : ℝ) ∧ (q₀ : ℝ) ≤ c₂ / (ε - γ) ∧
          ∀ {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
            {α : ι → F}, Function.Bijective α →
            q₀ ≤ Fintype.card B →
            2 ≤ Module.finrank B F →
            ∀ {k : ℕ}, (k : ℝ) ≤ (1 - ε) * (Fintype.card ι : ℝ) →
            ∀ (I : Finset ι), (I.card : ℝ) < γ * (Fintype.card ι : ℝ) →
            HasFaultTolerantEvaluationScheme (reedSolomonEncode α k)
              (linearFunctionFamily Set.univ)
              (C * ((Fintype.card ι : ℝ) * Real.logb 2 (Fintype.card B) / (ε - γ)))
              (I : Set ι) := by
  refine ⟨4, 6, 8, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε γ hγ hγε hε1
  have hdiff_pos : 0 < ε - γ := sub_pos.mpr hγε
  have hdiff_lt1 : ε - γ < 1 := by linarith
  have hceil1 : 1 ≤ ⌈4 / (ε - γ)⌉₊ := Nat.ceil_pos.mpr (div_pos (by norm_num) hdiff_pos)
  have hq₀_lo : 4 / (ε - γ) ≤ ((⌈4 / (ε - γ)⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 : 4 / (ε - γ) ≤ (⌈4 / (ε - γ)⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hq₀_hi : ((⌈4 / (ε - γ)⌉₊ + 1 : ℕ) : ℝ) ≤ 6 / (ε - γ) := by
    have h1 : (⌈4 / (ε - γ)⌉₊ : ℝ) < 4 / (ε - γ) + 1 :=
      Nat.ceil_lt_add_one (le_of_lt (div_pos (by norm_num) hdiff_pos))
    have h2 : (2 : ℝ) < 2 / (ε - γ) := by
      rw [lt_div_iff₀ hdiff_pos]
      linarith
    have hsum_div : 4 / (ε - γ) + 2 / (ε - γ) = 6 / (ε - γ) := by ring
    push_cast
    linarith
  refine ⟨⌈4 / (ε - γ)⌉₊ + 1, by omega, hq₀_lo, hq₀_hi, ?_⟩
  intro B F ι _ _ _ _ _ α hα hq_ge ht k hk_le I hI_card
  let _ : Fintype F := Fintype.ofBijective α hα
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  have hq_ge' : ⌈4 / (ε - γ)⌉₊ + 1 ≤ q := hq_ge
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hcard_ι : Fintype.card ι = Q := by
    have hF : Fintype.card F = Q := by
      dsimp only [Q, q, t]
      simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := B) (V := F)
    rw [Fintype.card_congr (Equiv.ofBijective α hα), hF]
  have h4_lt : 4 / (ε - γ) < (q : ℝ) := by
    have h1 : 4 / (ε - γ) ≤ (⌈4 / (ε - γ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 / (ε - γ)⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq_ge'
    push_cast at h2
    linarith
  have hprod_gt4 : 4 < (ε - γ) * (q : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hdiff_pos).mp h4_lt
  let m : ℕ := ⌊(ε - γ) * (q : ℝ) / 2⌋₊
  have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_pos : 1 ≤ m := by omega
  let δ : ℝ := ε - (m : ℝ) / (q : ℝ)
  have hm_eq : (ε - δ) * (q : ℝ) = (m : ℝ) := by dsimp only [δ]; field_simp [hq_ne]; ring
  have hδ_lt : δ < ε := by
    dsimp only [δ]
    have : 0 < (m : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hm_pos) hq_pos
    linarith
  have hδ_ge : γ + 1 / (q : ℝ) ≤ δ := by
    dsimp only [δ]
    have hm_le : (m : ℝ) ≤ (ε - γ) * (q : ℝ) / 2 := Nat.floor_le (by positivity)
    have hdiv_le : (m : ℝ) / (q : ℝ) ≤ (ε - γ) / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    have h2q : 2 / (q : ℝ) ≤ (ε - γ) / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    linarith [show 1 / (q : ℝ) ≤ 2 / (q : ℝ) by
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hq_pos)]
  have hk_le' : (k : ℝ) ≤ ((Fintype.card B ^ Module.finrank B F : ℕ) : ℝ) * (1 - ε) := by
    change (k : ℝ) ≤ (Q : ℝ) * (1 - ε)
    rw [← hcard_ι, mul_comm]
    exact hk_le
  have hI_card' : (I.card : ℝ) < γ * ((Fintype.card B ^ Module.finrank B F : ℕ) : ℝ) := by
    change (I.card : ℝ) < γ * (Q : ℝ)
    rw [← hcard_ι]
    exact hI_card
  have hmain := exists_faultTolerantEvaluationScheme_main
    hα ht hγ hδ_ge hδ_lt hm_eq hk_le' I hI_card'
  rw [hasFaultTolerantEvaluationScheme_iff] at hmain ⊢
  obtain ⟨_, Φ, hbw, htol⟩ := hmain
  have hlog_pos : 0 < Real.logb 2 (q : ℝ) :=
    Real.logb_pos (by norm_num) (by have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2; linarith)
  have hclog_le : (Nat.clog 2 q : ℝ) ≤ 2 * Real.logb 2 (q : ℝ) := by
    have h1 : 1 ≤ Real.logb 2 (q : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
        hq_pos).mpr (Nat.cast_le.mpr hq2)
    have h2 : (Nat.clog 2 q : ℝ) ≤ Real.logb 2 (q : ℝ) + 1 := by
      rw [← nat_ceil_logb_two_eq_clog hq2]
      exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hlog_pos))
    linarith
  have hm_gt : (ε - γ) * (q : ℝ) / 4 < (m : ℝ) := by
    have h1 : (ε - γ) * (q : ℝ) / 2 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hinv_le : 1 / (ε - δ) ≤ 4 / (ε - γ) := by
    have h1 : ε - δ = (m : ℝ) / (q : ℝ) := by dsimp only [δ]; ring
    rw [h1, one_div_div, div_le_div_iff₀ (Nat.cast_pos.mpr hm_pos) hdiff_pos]
    linarith
  have hbw_bound : ((Fintype.card ι - I.card : ℝ) * (1 / (ε - δ)) * (Nat.clog 2 q : ℝ)) ≤
      8 * ((Fintype.card ι : ℝ) * Real.logb 2 (q : ℝ) / (ε - γ)) := by
    have hsub_le : (Fintype.card ι - I.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      have : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
      linarith
    have hsub_nonneg : 0 ≤ (Fintype.card ι - I.card : ℝ) := by
      have : (I.card : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ I)
      linarith
    calc
      (Fintype.card ι - I.card : ℝ) * (1 / (ε - δ)) * (Nat.clog 2 q : ℝ)
          ≤ (Fintype.card ι : ℝ) * (4 / (ε - γ)) * (2 * Real.logb 2 (q : ℝ)) :=
            mul_le_mul (mul_le_mul hsub_le hinv_le (by positivity) (Nat.cast_nonneg _))
              hclog_le (Nat.cast_nonneg _) (by positivity)
      _ = 8 * ((Fintype.card ι : ℝ) * Real.logb 2 (q : ℝ) / (ε - γ)) := by ring
  refine ⟨by positivity, Φ, ?_, htol⟩
  rw [EvaluationScheme.hasBandwidth_iff] at hbw ⊢
  intro f
  exact (hbw f).trans hbw_bound

/-- Concrete non-vacuity witness for `exists_evaluationScheme_rateHalf`: over `B = ZMod 2`,
`F = GaloisField 2 2` (`q = 2, t = 2, Q = 4`), `k = 1`, the `[4, 1]` Reed–Solomon code admits an
evaluation scheme for all linear functionals with bandwidth at most `4` bits (`1` bit/node). -/
theorem rateHalf_nonvacuous_q2_t2 :
    ∃ α : Fin 4 → GaloisField 2 2, Function.Bijective α ∧
      HasEvaluationScheme (reedSolomonEncode α 1) (linearFunctionFamily Set.univ) 4 := by
  have hcardB : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcardF : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]; norm_num
  have ht : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)
    rw [Nat.card_eq_fintype_card (α := ZMod 2), hcardB, hcardF] at h
    exact Nat.pow_right_injective (by omega)
      (show 2 ^ Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ^ 2 by omega)
  let e := (Finite.equivFinOfCardEq hcardF).symm
  have hclog : Nat.clog 2 (Fintype.card (ZMod 2)) = 1 := by rw [hcardB]; decide
  have hres := exists_evaluationScheme_rateHalf (B := ZMod 2) (F := GaloisField 2 2)
    e.bijective (by omega) (k := 1) (by rw [hcardB, ht]; norm_num)
  rw [Fintype.card_fin, hclog] at hres
  exact ⟨e, e.bijective, by simpa using hres⟩

/-- Concrete non-vacuity witness for `exists_faultTolerantEvaluationScheme_main` on `𝔽_9 / 𝔽_3`. -/
theorem mainScheme_nonvacuous_q3_t2 :
    ∃ α : Fin 9 → GaloisField 3 2, Function.Bijective α ∧
      HasFaultTolerantEvaluationScheme
        (reedSolomonEncode α 1) (linearFunctionFamily Set.univ) 54 (∅ : Set (Fin 9)) := by
  have hcardB : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hcardF : Nat.card (GaloisField 3 2) = 9 := by
    rw [GaloisField.card 3 2 (by norm_num)]; norm_num
  have ht : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 2)
    rw [Nat.card_eq_fintype_card (α := ZMod 3), hcardB, hcardF] at h
    exact Nat.pow_right_injective (by omega)
      (show 3 ^ Module.finrank (ZMod 3) (GaloisField 3 2) = 3 ^ 2 by omega)
  let e := (Finite.equivFinOfCardEq hcardF).symm
  have hclog : Nat.clog 2 (Fintype.card (ZMod 3)) = 2 := by rw [hcardB]; decide
  have hres := exists_faultTolerantEvaluationScheme_main (B := ZMod 3) (F := GaloisField 3 2)
    e.bijective (by omega) (ε := 5 / 6) (γ := 1 / 6) (δ := 1 / 2)
    (by norm_num) (by rw [hcardB]; norm_num) (by norm_num)
    (m := 1) (by rw [hcardB]; norm_num) (k := 1)
    (by rw [hcardB, ht]; norm_num) ∅ (by simp)
  rw [Fintype.card_fin, hclog] at hres
  norm_num at hres
  exact ⟨e, e.bijective, by simpa [Finset.coe_empty] using hres⟩

/-- **Intended-domain high-rate fault-tolerant non-vacuity witness for Theorem 13**: over
`B = ZMod 7`, `F = GaloisField 7 2` (`q = 7, t = 2, n = Q = 49`), with `γ = 1 / 7`, `δ = 2 / 7`,
`ε = 3 / 7` (`m = 1`), code dimension `k = 28` (rate `4 / 7 > 1 / 2`, `2 * k > Q`), and a
`6`-element failure set `I` (`I.Nonempty`, `|I| = 6 < 7 = γ Q`), the `[49, 28]` Reed–Solomon code
admits a fault-tolerant evaluation scheme for all linear functionals with bandwidth at most `903`
bits (`(49 - 6) * 7 * ⌈log_2 7⌉`). -/
theorem mainScheme_nonvacuous_highRate_q7_t2 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fintype (GaloisField 7 2) := Fintype.ofFinite (GaloisField 7 2)
    ∃ I : Finset (GaloisField 7 2),
      Fintype.card (GaloisField 7 2) = 49 ∧ I.card = 6 ∧ I.Nonempty ∧
      2 * 28 > Fintype.card (GaloisField 7 2) ∧
      HasFaultTolerantEvaluationScheme
        (reedSolomonEncode (id : GaloisField 7 2 → GaloisField 7 2) 28)
        (linearFunctionFamily Set.univ) 903 (I : Set (GaloisField 7 2)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fintype (GaloisField 7 2) := Fintype.ofFinite (GaloisField 7 2)
  have hcardB : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hcardF_nat : Nat.card (GaloisField 7 2) = 49 := by
    rw [GaloisField.card 7 2 (by norm_num)]; norm_num
  have hcardF : Fintype.card (GaloisField 7 2) = 49 := by
    rwa [← Nat.card_eq_fintype_card]
  have ht : Module.finrank (ZMod 7) (GaloisField 7 2) = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 7) (V := GaloisField 7 2)
    rw [Nat.card_eq_fintype_card (α := ZMod 7), hcardB, hcardF_nat] at h
    exact Nat.pow_right_injective (by omega)
      (show 7 ^ Module.finrank (ZMod 7) (GaloisField 7 2) = 7 ^ 2 by omega)
  have h6 : 6 ≤ (Finset.univ : Finset (GaloisField 7 2)).card := by
    rw [Finset.card_univ, hcardF]; omega
  obtain ⟨I₀, _, hI₀_card⟩ := Finset.exists_subset_card_eq h6
  have hI₀_ne : I₀.Nonempty := Finset.card_pos.mp (by omega)
  have hclog : Nat.clog 2 (Fintype.card (ZMod 7)) = 3 := by rw [hcardB]; decide
  have hres := exists_faultTolerantEvaluationScheme_main (B := ZMod 7) (F := GaloisField 7 2)
    (ι := GaloisField 7 2) Function.bijective_id (by omega)
    (ε := 3 / 7) (γ := 1 / 7) (δ := 2 / 7)
    (by norm_num) (by rw [hcardB]; norm_num) (by norm_num)
    (m := 1) (by rw [hcardB]; norm_num) (k := 28)
    (by rw [hcardB, ht]; norm_num) I₀ (by rw [hI₀_card, hcardB, ht]; norm_num)
  have hbw_eq : ((49 : ℕ) - (6 : ℕ) : ℝ) * (1 / ((3 / 7 : ℝ) - (2 / 7 : ℝ))) * ((3 : ℕ) : ℝ) =
      903 := by norm_num
  rw [hcardF, hI₀_card, hclog, hbw_eq] at hres
  exact ⟨I₀, hcardF, hI₀_card, hI₀_ne, by omega, hres⟩

end InformalAndWitnesses

end Papers.arxiv_2107_11847
