module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2506_06409.Defs

/-!
# Concavity and Reduction to Two-Token Spike Distributions

This module formalizes Claim 1 (`concave`, `pspike`) of Appendix B.1 (`appendix.tex:204-265`)
for arbitrary real-valued score functions $f : \mathcal{X} \times \mathcal{S} \to \mathbb{R}$:

1. The optimal-transport detection gap $\Psi_f(P_X)$ is concave in the token distribution $P_X$.
2. For $\lambda \in [1/2, 1]$ and $|\mathcal{X}| \ge 2$, every distribution in
   $\mathcal{P}_\lambda = \{P \in \Delta_m \mid \|P\|_\infty \le \lambda\}$ lies in the convex
   hull of the two-token spike distributions $\mathcal{P}_{\mathsf{spike},\lambda}$.
3. Consequently, the worst-case detection gap over $\mathcal{P}_\lambda$ is attained at a
   two-token spike distribution:
   $D_{\mathrm{gap}}^{[f]}(m, k, \lambda) = \min_{i \neq j} \Psi_f(p^{\lambda}_{i,j})$.

## Main declarations

- `mixTransportMatrix`: convex combination of couplings between mixed token distributions and
  fixed side-information distribution (`appendix.tex:224-233`).
- `detectionGapAt_mix_ge`: concavity of $\Psi_f$ on finite distributions (`appendix.tex:213-248`).
- `mem_convexHull_spikeSet`: every $P \in \mathcal{P}_\lambda$ ($\lambda \in [1/2, 1]$) is a
  convex combination of two-token spike distributions (`appendix.tex:256`).
- `exists_spike_le_of_concave`, `exists_spike_eq_worstCaseDetectionGap`,
  `worstCaseDetectionGap_eq_inf_spike`: Claim 1 (`concave`, `pspike`), showing the minimum of
  $\Psi_f$ over $\mathcal{P}_\lambda$ is attained on $\mathcal{P}_{\mathsf{spike},\lambda}$.

## Source correspondence

- `appendix.tex` Section B.1 (`app:prop_HD`): Claim 1 (`concave`, `pspike`, `two-token`,
  lines 204–265).
- `appendix.tex` Section B.5 (`apdx:proof_thm_4`): first part of the two-token Lemma
  (`appendix.tex:739-748`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal
open TauCeti

/-! ### Concavity of the optimal-transport detection gap -/

section Concavity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Convex combination of two transport matrices with the same second marginal `q`
(`appendix.tex:224-233`). -/
noncomputable def mixTransportMatrix {p₁ p₂ : PMF ι} {q : PMF κ} {a b : ℝ≥0}
    (hab : a + b = 1) (A : TransportMatrix p₁ q) (B : TransportMatrix p₂ q) :
    TransportMatrix (p₁.mix hab p₂) q where
  matrix := Matrix.of fun i j ↦ (a : ℝ≥0∞) * A i j + (b : ℝ≥0∞) * B i j
  row_sum i := by
    simp only [Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, A.row_sum i, B.row_sum i,
      PMF.mix_apply]
  col_sum j := by
    simp only [Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, A.col_sum j, B.col_sum j]
    rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

lemma mixTransportMatrix_apply {p₁ p₂ : PMF ι} {q : PMF κ} {a b : ℝ≥0} (hab : a + b = 1)
    (A : TransportMatrix p₁ q) (B : TransportMatrix p₂ q) (i : ι) (j : κ) :
    mixTransportMatrix hab A B i j = (a : ℝ≥0∞) * A i j + (b : ℝ≥0∞) * B i j := rfl

lemma mixTransportMatrix_toRealFun {p₁ p₂ : PMF ι} {q : PMF κ} {a b : ℝ≥0} (hab : a + b = 1)
    (A : TransportMatrix p₁ q) (B : TransportMatrix p₂ q) (z : ι × κ) :
    (mixTransportMatrix hab A B).toRealFun z =
      (a : ℝ) * A.toRealFun z + (b : ℝ) * B.toRealFun z := by
  rw [TransportMatrix.toRealFun_apply, mixTransportMatrix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (A.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (B.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    TransportMatrix.toRealFun_apply, TransportMatrix.toRealFun_apply]

lemma scoreExp_mixTransportMatrix (f : ι → κ → ℝ) {p₁ p₂ : PMF ι} {q : PMF κ} {a b : ℝ≥0}
    (hab : a + b = 1) (A : TransportMatrix p₁ q) (B : TransportMatrix p₂ q) :
    scoreExp f (mixTransportMatrix hab A B) =
      (a : ℝ) * scoreExp f A + (b : ℝ) * scoreExp f B := by
  simp only [scoreExp_eq_sum, mixTransportMatrix_toRealFun, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

lemma indepScoreExp_mix (f : ι → κ → ℝ) {p₁ p₂ : PMF ι} (q : PMF κ) {a b : ℝ≥0}
    (hab : a + b = 1) :
    indepScoreExp f (p₁.mix hab p₂) q =
      (a : ℝ) * indepScoreExp f p₁ q + (b : ℝ) * indepScoreExp f p₂ q := by
  simp only [indepScoreExp_eq_sum, PMF.mix_apply]
  have hterm : ∀ (x : ι) (s : κ),
      f x s * (((a : ℝ≥0∞) * p₁ x + (b : ℝ≥0∞) * p₂ x).toReal * (q s).toReal) =
      (a : ℝ) * (f x s * ((p₁ x).toReal * (q s).toReal)) +
        (b : ℝ) * (f x s * ((p₂ x).toReal * (q s).toReal)) := by
    intro x s
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₂.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma couplingGap_mixTransportMatrix (f : ι → κ → ℝ) {p₁ p₂ : PMF ι} {q : PMF κ} {a b : ℝ≥0}
    (hab : a + b = 1) (A : TransportMatrix p₁ q) (B : TransportMatrix p₂ q) :
    couplingGap f (mixTransportMatrix hab A B) =
      (a : ℝ) * couplingGap f A + (b : ℝ) * couplingGap f B := by
  rw [couplingGap_def, scoreExp_mixTransportMatrix, indepScoreExp_mix,
    couplingGap_def, couplingGap_def]
  ring

/-- Concavity of the inner optimal-transport detection gap $\Psi_f(P_X)$ in $P_X$
(`appendix.tex:213-248`). -/
theorem detectionGapAt_mix_ge [Nonempty κ] (f : ι → κ → ℝ) {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ p₂ : PMF ι) :
    (a : ℝ) * detectionGapAt f p₁ + (b : ℝ) * detectionGapAt f p₂ ≤
      detectionGapAt f (p₁.mix hab p₂) := by
  obtain ⟨A₁, hA₁, _⟩ := exists_couplingGap_eq_detectionGapAt f p₁
  obtain ⟨A₂, hA₂, _⟩ := exists_couplingGap_eq_detectionGapAt f p₂
  rw [← hA₁, ← hA₂, ← couplingGap_mixTransportMatrix f hab A₁ A₂]
  exact couplingGap_le_detectionGapAt f (p₁.mix hab p₂) (mixTransportMatrix hab A₁ A₂)

end Concavity

/-! ### Convex-hull decomposition of $\mathcal{P}_\lambda$ by spike distributions -/

section PmfVec

variable {ι : Type*}

/-- Real probability vector view `(p x).toReal` of a `PMF ι`. -/
noncomputable def pmfVec (p : PMF ι) : ι → ℝ :=
  fun x ↦ (p x).toReal

lemma pmfVec_apply (p : PMF ι) (x : ι) : pmfVec p x = (p x).toReal := rfl

lemma pmfVec_mix {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF ι) :
    pmfVec (p₁.mix hab p₂) = (a : ℝ) • pmfVec p₁ + (b : ℝ) • pmfVec p₂ := by
  funext x
  simp only [pmfVec, PMF.mix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₂.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

end PmfVec

section SpikeHull

variable {ι : Type*} [Fintype ι]

private noncomputable def freeCount (p : PMF ι) (lam : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : ι ↦ 0 < (p x).toReal ∧ (p x).toReal < lam).card

private lemma pmf_ofReal_vec {v : ι → ℝ} (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∑ x : ι, v x = 1) :
    ∃ p : PMF ι, ∀ x, (p x).toReal = v x := by
  refine ⟨PMF.ofFintype (fun x ↦ ENNReal.ofReal (v x)) ?_, fun x ↦ ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hv0 x), hv1, ENNReal.ofReal_one]
  · simp [ENNReal.toReal_ofReal (hv0 x)]

private lemma mem_spikeSet_of_freeCount_le_one [Nontrivial ι] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) {p : PMF ι} (hp : p ∈ lowEntropySet ι lam)
    (hfree : freeCount p lam ≤ 1) : p ∈ spikeSet ι lam := by
  classical
  set Sfree := Finset.univ.filter fun x : ι ↦ 0 < (p x).toReal ∧ (p x).toReal < lam
  set Smax := Finset.univ.filter fun x : ι ↦ (p x).toReal = lam
  have hpart : ∀ x : ι, (p x).toReal = 0 ∨ x ∈ Sfree ∨ x ∈ Smax := by
    intro x
    have h0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have hle : (p x).toReal ≤ lam := hp x
    rcases eq_or_lt_of_le h0 with hz | hpos
    · exact Or.inl hz.symm
    · rcases eq_or_lt_of_le hle with hmax | hlt
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmax⟩))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, hlt⟩))
  have hdisj : Disjoint Sfree Smax := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2.2
    have h2 := (Finset.mem_filter.mp hx2).2
    linarith
  have hsum_eq : ∑ x ∈ Sfree, (p x).toReal + (Smax.card : ℝ) * lam = 1 := by
    have h1 : ∑ x : ι, (p x).toReal = 1 := p.sum_toReal_eq_one
    have hsub : ∑ x : ι, (p x).toReal = ∑ x ∈ Sfree ∪ Smax, (p x).toReal := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rcases hpart x with h0 | hf | hm
      · exact h0
      · exact absurd (Finset.mem_union_left _ hf) hx
      · exact absurd (Finset.mem_union_right _ hm) hx
    rw [hsub, Finset.sum_union hdisj] at h1
    have hmax_sum : ∑ x ∈ Smax, (p x).toReal = (Smax.card : ℝ) * lam := by
      calc ∑ x ∈ Smax, (p x).toReal
          = ∑ _x ∈ Smax, lam := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = (Smax.card : ℝ) * lam := by simp
    linarith
  have hfc : Sfree.card ≤ 1 := hfree
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfc with h0 | h1
  · have hSe : Sfree = ∅ := Finset.card_eq_zero.mp h0
    rw [hSe, Finset.sum_empty, zero_add] at hsum_eq
    have hcard_pos : 0 < Smax.card := by
      by_contra hc
      have hc0 : Smax.card = 0 := Nat.eq_zero_of_not_pos hc
      rw [hc0] at hsum_eq
      norm_num at hsum_eq
    have hcard_le2 : Smax.card ≤ 2 := by
      by_contra hc
      have h3 : (3 : ℝ) ≤ (Smax.card : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hc
      nlinarith
    rcases (show Smax.card = 1 ∨ Smax.card = 2 by omega) with hc1 | hc2
    · have hlam1 : lam = 1 := by rw [hc1] at hsum_eq; norm_num at hsum_eq; exact hsum_eq
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨j, hj⟩ := exists_ne i
      refine ⟨i, j, hj.symm, by linarith, hhi, ?_⟩
      ext x
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
      by_cases hxi : x = i
      · subst hxi
        have hmem : x ∈ Smax := by rw [hi]; exact Finset.mem_singleton_self x
        have hpi : (p x).toReal = lam := (Finset.mem_filter.mp hmem).2
        rw [spikeDist_apply_left, hpi]
      · have hnot : x ∉ Smax := by rw [hi]; simpa using hxi
        have hnotf : x ∉ Sfree := by rw [hSe]; simp
        have hpx0 : (p x).toReal = 0 := by
          rcases hpart x with hz | hf | hm
          · exact hz
          · exact absurd hf hnotf
          · exact absurd hm hnot
        by_cases hxj : x = j
        · subst hxj
          rw [spikeDist_apply_right, hpx0, hlam1]
          simp
        · rw [spikeDist_apply_of_ne i j hj.symm lam (by linarith) hhi hxi hxj, hpx0]
          simp
    · have hlam_half : lam = 1 / 2 := by rw [hc2] at hsum_eq; norm_num at hsum_eq; linarith
      obtain ⟨i, j, hij, hSmax⟩ := Finset.card_eq_two.mp hc2
      refine ⟨i, j, hij, by linarith, hhi, ?_⟩
      ext x
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
      by_cases hxi : x = i
      · subst hxi
        have hmem : x ∈ Smax := by rw [hSmax]; exact Finset.mem_insert_self x {j}
        have hpi : (p x).toReal = lam := (Finset.mem_filter.mp hmem).2
        rw [spikeDist_apply_left, hpi]
      · by_cases hxj : x = j
        · subst hxj
          have hmem : x ∈ Smax := by
            rw [hSmax]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
          have hpj : (p x).toReal = lam := (Finset.mem_filter.mp hmem).2
          rw [spikeDist_apply_right, hpj]
          congr 1
          linarith
        · have hnot : x ∉ Smax := by rw [hSmax]; simp [hxi, hxj]
          have hnotf : x ∉ Sfree := by rw [hSe]; simp
          have hpx0 : (p x).toReal = 0 := by
            rcases hpart x with hz | hf | hm
            · exact hz
            · exact absurd hf hnotf
            · exact absurd hm hnot
          rw [spikeDist_apply_of_ne i j hij lam (by linarith) hhi hxi hxj, hpx0]
          simp
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hj_mem : j ∈ Sfree := by rw [hj]; exact Finset.mem_singleton_self j
    have hj_bounds : 0 < (p j).toReal ∧ (p j).toReal < lam := (Finset.mem_filter.mp hj_mem).2
    rw [hj, Finset.sum_singleton] at hsum_eq
    have hc1 : Smax.card = 1 := by
      have hge1 : 1 ≤ Smax.card := by
        by_contra hc
        have hc0 : Smax.card = 0 := by omega
        rw [hc0] at hsum_eq
        simp at hsum_eq
        linarith
      have hle1 : Smax.card ≤ 1 := by
        by_contra hc
        have hge2 : (2 : ℝ) ≤ (Smax.card : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hc
        nlinarith
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    have hi_mem : i ∈ Smax := by rw [hi]; exact Finset.mem_singleton_self i
    have hpi : (p i).toReal = lam := (Finset.mem_filter.mp hi_mem).2
    have hij : i ≠ j := by
      intro heq
      subst heq
      linarith
    have hpj : (p j).toReal = 1 - lam := by
      rw [hc1] at hsum_eq
      simp at hsum_eq
      linarith
    refine ⟨i, j, hij, by linarith, hhi, ?_⟩
    ext x
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
    by_cases hxi : x = i
    · subst hxi
      rw [spikeDist_apply_left, hpi]
    · by_cases hxj : x = j
      · subst hxj
        rw [spikeDist_apply_right, hpj]
      · have hnotf : x ∉ Sfree := by rw [hj]; simpa using hxj
        have hnotm : x ∉ Smax := by rw [hi]; simpa using hxi
        have hpx0 : (p x).toReal = 0 := by
          rcases hpart x with hz | hf | hm
          · exact hz
          · exact absurd hf hnotf
          · exact absurd hm hnotm
        rw [spikeDist_apply_of_ne i j hij lam (by linarith) hhi hxi hxj, hpx0]
        simp

private lemma split_of_two_le_freeCount {lam : ℝ} {p : PMF ι} (hp : p ∈ lowEntropySet ι lam)
    (hfree : 2 ≤ freeCount p lam) :
    ∃ (a b : ℝ≥0) (hab : a + b = 1) (p₁ p₂ : PMF ι),
      p₁ ∈ lowEntropySet ι lam ∧ p₂ ∈ lowEntropySet ι lam ∧
      freeCount p₁ lam < freeCount p lam ∧ freeCount p₂ lam < freeCount p lam ∧
      p = p₁.mix hab p₂ := by
  classical
  set Sfree := Finset.univ.filter fun x : ι ↦ 0 < (p x).toReal ∧ (p x).toReal < lam
  have hcard : 1 < Sfree.card := hfree
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  have hu_b := (Finset.mem_filter.mp hu).2
  have hv_b := (Finset.mem_filter.mp hv).2
  set t₁ : ℝ := min (lam - (p u).toReal) (p v).toReal
  set t₂ : ℝ := min (p u).toReal (lam - (p v).toReal)
  have ht₁ : 0 < t₁ := lt_min (by linarith) hv_b.1
  have ht₂ : 0 < t₂ := lt_min hu_b.1 (by linarith)
  have ht_pos : 0 < t₁ + t₂ := by linarith
  set w₁ : ι → ℝ := fun x ↦
    if x = u then (p u).toReal + t₁ else if x = v then (p v).toReal - t₁ else (p x).toReal
  set w₂ : ι → ℝ := fun x ↦
    if x = u then (p u).toReal - t₂ else if x = v then (p v).toReal + t₂ else (p x).toReal
  have hw₁_0 : ∀ x, 0 ≤ w₁ x := by
    intro x; simp only [w₁]
    split_ifs
    · linarith
    · have : t₁ ≤ (p v).toReal := min_le_right _ _
      linarith
    · exact ENNReal.toReal_nonneg
  have hw₁_le : ∀ x, w₁ x ≤ lam := by
    intro x; simp only [w₁]
    split_ifs
    · have : t₁ ≤ lam - (p u).toReal := min_le_left _ _
      linarith
    · linarith [hp v]
    · exact hp x
  have hw₁_sum : ∑ x : ι, w₁ x = 1 := by
    have hdiff : ∑ x : ι, (w₁ x - (p x).toReal) = 0 := by
      have hterm : ∀ x : ι, w₁ x - (p x).toReal =
          (if x = u then t₁ else 0) + (if x = v then -t₁ else 0) := by
        intro x; simp only [w₁]
        by_cases hxu : x = u
        · subst hxu; simp [huv]
        · by_cases hxv : x = v
          · subst hxv; simp [huv.symm]
          · simp [hxu, hxv]
      simp [hterm, Finset.sum_add_distrib]
    have hsum_sub := Finset.sum_sub_distrib (s := Finset.univ) (f := w₁) (g := fun x ↦ (p x).toReal)
    linarith [p.sum_toReal_eq_one]
  have hw₂_0 : ∀ x, 0 ≤ w₂ x := by
    intro x; simp only [w₂]
    split_ifs
    · have : t₂ ≤ (p u).toReal := min_le_left _ _
      linarith
    · linarith
    · exact ENNReal.toReal_nonneg
  have hw₂_le : ∀ x, w₂ x ≤ lam := by
    intro x; simp only [w₂]
    split_ifs
    · linarith [hp u]
    · have : t₂ ≤ lam - (p v).toReal := min_le_right _ _
      linarith
    · exact hp x
  have hw₂_sum : ∑ x : ι, w₂ x = 1 := by
    have hdiff : ∑ x : ι, (w₂ x - (p x).toReal) = 0 := by
      have hterm : ∀ x : ι, w₂ x - (p x).toReal =
          (if x = u then -t₂ else 0) + (if x = v then t₂ else 0) := by
        intro x; simp only [w₂]
        by_cases hxu : x = u
        · subst hxu; simp [huv]
        · by_cases hxv : x = v
          · subst hxv; simp [huv.symm]
          · simp [hxu, hxv]
      simp [hterm, Finset.sum_add_distrib]
    have hsum_sub := Finset.sum_sub_distrib (s := Finset.univ) (f := w₂) (g := fun x ↦ (p x).toReal)
    linarith [p.sum_toReal_eq_one]
  obtain ⟨p₁, hp₁⟩ := pmf_ofReal_vec hw₁_0 hw₁_sum
  obtain ⟨p₂, hp₂⟩ := pmf_ofReal_vec hw₂_0 hw₂_sum
  set a : ℝ≥0 := ⟨t₂ / (t₁ + t₂), div_nonneg ht₂.le ht_pos.le⟩
  set b : ℝ≥0 := ⟨t₁ / (t₁ + t₂), div_nonneg ht₁.le ht_pos.le⟩
  have ha_val : (a : ℝ) = t₂ / (t₁ + t₂) := rfl
  have hb_val : (b : ℝ) = t₁ / (t₁ + t₂) := rfl
  have hab : a + b = 1 := by
    apply NNReal.eq
    change (a : ℝ) + (b : ℝ) = 1
    rw [ha_val, hb_val]
    field_simp
    ring
  have hfc₁ : freeCount p₁ lam < freeCount p lam := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxb := (Finset.mem_filter.mp hx).2
      rw [hp₁ x] at hxb
      by_cases hxu : x = u
      · subst hxu; exact hu
      · by_cases hxv : x = v
        · subst hxv; exact hv
        · simp only [w₁, hxu, hxv, ↓reduceIte] at hxb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb⟩
    · intro heq
      rcases min_cases (lam - (p u).toReal) (p v).toReal with ⟨ht, _⟩ | ⟨ht, _⟩
      · have hu' : u ∈ Finset.univ.filter fun x ↦ 0 < (p₁ x).toReal ∧ (p₁ x).toReal < lam :=
          heq ▸ hu
        have hlt := (Finset.mem_filter.mp hu').2.2
        rw [hp₁ u] at hlt
        simp only [w₁, ↓reduceIte, t₁, ht] at hlt
        linarith
      · have hv' : v ∈ Finset.univ.filter fun x ↦ 0 < (p₁ x).toReal ∧ (p₁ x).toReal < lam :=
          heq ▸ hv
        have hgt := (Finset.mem_filter.mp hv').2.1
        rw [hp₁ v] at hgt
        simp only [w₁, huv.symm, ↓reduceIte, t₁, ht] at hgt
        linarith
  have hfc₂ : freeCount p₂ lam < freeCount p lam := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxb := (Finset.mem_filter.mp hx).2
      rw [hp₂ x] at hxb
      by_cases hxu : x = u
      · subst hxu; exact hu
      · by_cases hxv : x = v
        · subst hxv; exact hv
        · simp only [w₂, hxu, hxv, ↓reduceIte] at hxb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb⟩
    · intro heq
      rcases min_cases (p u).toReal (lam - (p v).toReal) with ⟨ht, _⟩ | ⟨ht, _⟩
      · have hu' : u ∈ Finset.univ.filter fun x ↦ 0 < (p₂ x).toReal ∧ (p₂ x).toReal < lam :=
          heq ▸ hu
        have hgt := (Finset.mem_filter.mp hu').2.1
        rw [hp₂ u] at hgt
        simp only [w₂, ↓reduceIte, t₂, ht] at hgt
        linarith
      · have hv' : v ∈ Finset.univ.filter fun x ↦ 0 < (p₂ x).toReal ∧ (p₂ x).toReal < lam :=
          heq ▸ hv
        have hlt := (Finset.mem_filter.mp hv').2.2
        rw [hp₂ v] at hlt
        simp only [w₂, huv.symm, ↓reduceIte, t₂, ht] at hlt
        linarith
  have hmix : p = p₁.mix hab p₂ := by
    ext x
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x),
      ← ENNReal.ofReal_toReal ((p₁.mix hab p₂).apply_ne_top x)]
    congr 1
    have hvec := congr_fun (pmfVec_mix hab p₁ p₂) x
    simp only [pmfVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₁, hp₂] at hvec
    rw [hvec, ha_val, hb_val]
    simp only [w₁, w₂]
    by_cases hxu : x = u
    · subst hxu; simp only [↓reduceIte]; field_simp; ring
    · by_cases hxv : x = v
      · subst hxv; simp only [huv.symm, ↓reduceIte]; field_simp; ring
      · simp only [hxu, hxv, ↓reduceIte]; field_simp; ring
  exact ⟨a, b, hab, p₁, p₂, fun x ↦ (hp₁ x).le.trans (hw₁_le x),
    fun x ↦ (hp₂ x).le.trans (hw₂_le x), hfc₁, hfc₂, hmix⟩

/-- Every distribution $P \in \mathcal{P}_\lambda$ ($\lambda \in [1/2, 1]$, $|\mathcal{X}| \ge 2$)
lies in the convex hull of the two-token spike distributions $\mathcal{P}_{\mathsf{spike},\lambda}$
(`appendix.tex:256`). -/
theorem mem_convexHull_spikeSet [Nontrivial ι] {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam)
    (hhi : lam ≤ 1) {p : PMF ι} (hp : p ∈ lowEntropySet ι lam) :
    pmfVec p ∈ convexHull ℝ (pmfVec '' spikeSet ι lam) := by
  suffices ∀ n : ℕ, ∀ q ∈ lowEntropySet ι lam, freeCount q lam ≤ n →
      pmfVec q ∈ convexHull ℝ (pmfVec '' spikeSet ι lam) from
    this (freeCount p lam) p hp le_rfl
  intro n
  induction n with
  | zero =>
    intro q hq hfc
    exact subset_convexHull ℝ _ ⟨q, mem_spikeSet_of_freeCount_le_one hlo hhi hq (by omega), rfl⟩
  | succ m ih =>
    intro q hq hfc
    by_cases h1 : freeCount q lam ≤ 1
    · exact subset_convexHull ℝ _ ⟨q, mem_spikeSet_of_freeCount_le_one hlo hhi hq h1, rfl⟩
    · obtain ⟨a, b, hab, p₁, p₂, hp₁, hp₂, hfc₁, hfc₂, rfl⟩ :=
        split_of_two_le_freeCount hq (by omega)
      have hm₁ := ih p₁ hp₁ (by omega)
      have hm₂ := ih p₂ hp₂ (by omega)
      rw [pmfVec_mix]
      exact convex_convexHull ℝ _ hm₁ hm₂ a.2 b.2 (by exact_mod_cast hab)

/-- Any functional $\Psi : \mathrm{PMF}\,\iota \to \mathbb{R}$ concave with respect to `PMF.mix`
attains its minimum over $\mathcal{P}_\lambda$ on $\mathcal{P}_{\mathsf{spike},\lambda}$. -/
theorem exists_spike_le_of_concave [Nontrivial ι] {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam)
    (hhi : lam ≤ 1) (Ψ : PMF ι → ℝ)
    (hconc : ∀ (a b : ℝ≥0) (hab : a + b = 1) (p₁ p₂ : PMF ι),
      (a : ℝ) * Ψ p₁ + (b : ℝ) * Ψ p₂ ≤ Ψ (p₁.mix hab p₂))
    {p : PMF ι} (hp : p ∈ lowEntropySet ι lam) :
    ∃ q ∈ spikeSet ι lam, Ψ q ≤ Ψ p := by
  suffices ∀ n : ℕ, ∀ r ∈ lowEntropySet ι lam, freeCount r lam ≤ n →
      ∃ q ∈ spikeSet ι lam, Ψ q ≤ Ψ r from
    this (freeCount p lam) p hp le_rfl
  intro n
  induction n with
  | zero =>
    intro r hr hfc
    exact ⟨r, mem_spikeSet_of_freeCount_le_one hlo hhi hr (by omega), le_rfl⟩
  | succ m ih =>
    intro r hr hfc
    by_cases h1 : freeCount r lam ≤ 1
    · exact ⟨r, mem_spikeSet_of_freeCount_le_one hlo hhi hr h1, le_rfl⟩
    · obtain ⟨a, b, hab, p₁, p₂, hp₁, hp₂, hfc₁, hfc₂, rfl⟩ :=
        split_of_two_le_freeCount hr (by omega)
      obtain ⟨q₁, hq₁, hle₁⟩ := ih p₁ hp₁ (by omega)
      obtain ⟨q₂, hq₂, hle₂⟩ := ih p₂ hp₂ (by omega)
      have hcomb : (a : ℝ) * Ψ p₁ + (b : ℝ) * Ψ p₂ ≤ Ψ (p₁.mix hab p₂) := hconc a b hab p₁ p₂
      have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := b.2
      by_cases hle : Ψ p₁ ≤ Ψ p₂
      · refine ⟨q₁, hq₁, hle₁.trans ?_⟩
        have h1' : (a : ℝ) * Ψ p₁ + (b : ℝ) * Ψ p₁ ≤ (a : ℝ) * Ψ p₁ + (b : ℝ) * Ψ p₂ :=
          add_le_add_right (mul_le_mul_of_nonneg_left hle hb0) _
        rw [← add_mul, habR, one_mul] at h1'
        exact h1'.trans hcomb
      · refine ⟨q₂, hq₂, hle₂.trans ?_⟩
        have hlt : Ψ p₂ ≤ Ψ p₁ := le_of_not_ge hle
        have h2' : (a : ℝ) * Ψ p₂ + (b : ℝ) * Ψ p₂ ≤ (a : ℝ) * Ψ p₁ + (b : ℝ) * Ψ p₂ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hlt ha0) _
        rw [← add_mul, habR, one_mul] at h2'
        exact h2'.trans hcomb

/-- Claim 1 (`concave`, `pspike`, `appendix.tex:204-265`): for any score function `f` and
$\lambda \in [1/2, 1]$, the worst-case detection gap over $\mathcal{P}_\lambda$ equals the
infimum over the two-token spike distributions $\mathcal{P}_{\mathsf{spike},\lambda}$. -/
theorem worstCaseDetectionGap_eq_inf_spike {κ : Type*} [Fintype κ] [Nonempty κ] [Nontrivial ι]
    (f : ι → κ → ℝ) {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    worstCaseDetectionGap f lam = sInf (detectionGapAt f '' spikeSet ι lam) := by
  have hbdd : BddBelow (detectionGapAt f '' lowEntropySet ι lam) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact detectionGapAt_nonneg f p
  have hbdd_spike : BddBelow (detectionGapAt f '' spikeSet ι lam) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact detectionGapAt_nonneg f p
  rw [worstCaseDetectionGap_def]
  apply le_antisymm
  · exact csInf_le_csInf hbdd ((spikeSet_nonempty (by linarith) hhi).image _)
      (Set.image_mono (spikeSet_subset_lowEntropySet hlo hhi))
  · refine le_csInf ((lowEntropySet_nonempty hlo hhi).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hle⟩ := exists_spike_le_of_concave hlo hhi (detectionGapAt f)
      (fun a b hab p₁ p₂ ↦ detectionGapAt_mix_ge f hab p₁ p₂) hp
    exact (csInf_le hbdd_spike ⟨q, hq, rfl⟩).trans hle

/-- Attainment of the worst-case detection gap over $\mathcal{P}_\lambda$ by an explicit ordered
pair of distinct tokens $(i, j)$ with spike distribution $p^{\lambda}_{i,j}$
(Claim 1, `appendix.tex:204-265`, and Lemma `appendix.tex:739-748`). -/
theorem exists_spike_eq_worstCaseDetectionGap {κ : Type*} [Fintype κ] [Nonempty κ] [Nontrivial ι]
    (f : ι → κ → ℝ) {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    ∃ (i j : ι) (hij : i ≠ j),
      detectionGapAt f (spikeDist i j hij lam (by linarith) hhi) = worstCaseDetectionGap f lam ∧
      ∀ (i' j' : ι) (hij' : i' ≠ j'),
        worstCaseDetectionGap f lam ≤
          detectionGapAt f (spikeDist i' j' hij' lam (by linarith) hhi) := by
  classical
  have hne : (Finset.offDiag (Finset.univ : Finset ι)).Nonempty := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩⟩
  let g : ι × ι → ℝ := fun z ↦
    if h : z.1 ≠ z.2 then detectionGapAt f (spikeDist z.1 z.2 h lam (by linarith) hhi) else 0
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (Finset.offDiag Finset.univ) g hne
  have hne_z : z.1 ≠ z.2 := (Finset.mem_offDiag.mp hz).2.2
  have hval_z : g z = detectionGapAt f (spikeDist z.1 z.2 hne_z lam (by linarith) hhi) := by
    simp [g, hne_z]
  have hle_all : ∀ (i' j' : ι) (hij' : i' ≠ j'),
      g z ≤ detectionGapAt f (spikeDist i' j' hij' lam (by linarith) hhi) := by
    intro i' j' hij'
    have hmem : (i', j') ∈ Finset.offDiag (Finset.univ : Finset ι) :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ i', Finset.mem_univ j', hij'⟩
    simpa [g, hij'] using hmin (i', j') hmem
  have heq : worstCaseDetectionGap f lam = g z := by
    rw [worstCaseDetectionGap_eq_inf_spike f hlo hhi]
    refine IsLeast.csInf_eq ⟨⟨spikeDist z.1 z.2 hne_z lam (by linarith) hhi,
      ⟨z.1, z.2, hne_z, by linarith, hhi, rfl⟩, hval_z.symm⟩, ?_⟩
    rintro _ ⟨q, ⟨i', j', hij', _, _, rfl⟩, rfl⟩
    exact hle_all i' j' hij'
  refine ⟨z.1, z.2, hne_z, ?_, fun i' j' hij' ↦ heq ▸ hle_all i' j' hij'⟩
  rw [heq, hval_z]

/-- Characterization of `le_worstCaseDetectionGap`:
$r \le D_{\mathrm{gap}}^{[f]}(m, k, \lambda)$ iff
$r \le \Psi_f(p^{\lambda}_{i,j})$ for all $i \neq j$. -/
theorem le_worstCaseDetectionGap_iff {κ : Type*} [Fintype κ] [Nonempty κ] [Nontrivial ι]
    (f : ι → κ → ℝ) {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) (r : ℝ) :
    r ≤ worstCaseDetectionGap f lam ↔
      ∀ (i j : ι) (hij : i ≠ j),
        r ≤ detectionGapAt f (spikeDist i j hij lam (by linarith) hhi) := by
  obtain ⟨i₀, j₀, hij₀, heq, hle⟩ := exists_spike_eq_worstCaseDetectionGap f hlo hhi
  constructor
  · intro hr i j hij
    exact hr.trans (hle i j hij)
  · intro h
    rw [← heq]
    exact h i₀ j₀ hij₀

end SpikeHull

end Papers.arxiv_2506_06409
