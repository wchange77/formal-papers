/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Asymptotic Zero Orders and Canonical Zero-Set Partitions

This module develops asymptotic zero-order predicates and finite zero-set partitions for real
functions on closed intervals `[a, b]` and `[0, T]`:

1. **Asymptotic zero orders**: `Papers.arxiv_2512_22053.HasZeroAsympOrder` and
   `Papers.arxiv_2512_22053.HasAbsZeroAsympOrder` capturing
   $g(c + t) = h t^\nu + o(t^\nu)$ and $g(c + t) = h |t|^\nu + o(|t|^\nu)$ within a domain `S`,
   together with one-sided and nonnegative-interval bridges, zero-order characterizations, local
   isolation and lower-bound estimates, and uniqueness of the order $\nu$ and leading coefficient
   $h$ at accumulation points of `S`.
2. **Finiteness and canonical zero partition**: finiteness of the zero set of a continuous
   function having finite asymptotic order at each zero on `[0, T]`
   (`Papers.arxiv_2512_22053.finite_zeroSet_of_continuousOn_of_asymp`), and the strictly
   increasing partition `Papers.arxiv_2512_22053.zeroPartition` of `[0, T]` by `0`, all
   interior zeros `Papers.arxiv_2512_22053.interiorZeros`, and `T`.

## Main declarations

* `Papers.arxiv_2512_22053.HasZeroAsympOrder`,
  `Papers.arxiv_2512_22053.hasZeroAsympOrder_def`,
  `Papers.arxiv_2512_22053.hasZeroAsympOrder_iff`,
  `Papers.arxiv_2512_22053.HasZeroAsympOrder.mono_set`.
* `Papers.arxiv_2512_22053.HasAbsZeroAsympOrder`,
  `Papers.arxiv_2512_22053.hasAbsZeroAsympOrder_def`,
  `Papers.arxiv_2512_22053.hasAbsZeroAsympOrder_iff`,
  `Papers.arxiv_2512_22053.HasAbsZeroAsympOrder.mono_set`.
* `Papers.arxiv_2512_22053.hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Ici`,
  `Papers.arxiv_2512_22053.hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Iic`,
  `Papers.arxiv_2512_22053.hasAbsZeroAsympOrder_of_hasZeroAsympOrder_nonneg_on_Icc`.
* `Papers.arxiv_2512_22053.HasZeroAsympOrder.eq_zero_of_pos`,
  `Papers.arxiv_2512_22053.HasZeroAsympOrder.pos_of_eq_zero`,
  `Papers.arxiv_2512_22053.HasZeroAsympOrder.eventually_ne_zero`,
  `Papers.arxiv_2512_22053.HasZeroAsympOrder.unique_exponent`,
  `Papers.arxiv_2512_22053.HasAbsZeroAsympOrder.eventually_ne_zero`,
  `Papers.arxiv_2512_22053.HasAbsZeroAsympOrder.eventually_ge_const_mul_abs_pow`.
* `Papers.arxiv_2512_22053.finite_zeroSet_Icc_of_continuousOn_of_asymp`,
  `Papers.arxiv_2512_22053.finite_zeroSet_of_continuousOn_of_asymp`,
  `Papers.arxiv_2512_22053.finite_interiorZeros_of_continuousOn_of_asymp`,
  `Papers.arxiv_2512_22053.interiorZeros`, `Papers.arxiv_2512_22053.interiorZeros_def`,
  `Papers.arxiv_2512_22053.mem_interiorZeros_iff`,
  `Papers.arxiv_2512_22053.zeroPartitionCount`,
  `Papers.arxiv_2512_22053.zeroPartitionCount_def`,
  `Papers.arxiv_2512_22053.zeroPartitionCount_eq_zero_iff`,
  `Papers.arxiv_2512_22053.zeroPartition`, `Papers.arxiv_2512_22053.zeroPartition_zero`,
  `Papers.arxiv_2512_22053.zeroPartition_last`,
  `Papers.arxiv_2512_22053.zeroPartition_mem_interiorZeros`,
  `Papers.arxiv_2512_22053.strictMono_zeroPartition`,
  `Papers.arxiv_2512_22053.zeroPartition_mem_Icc`,
  `Papers.arxiv_2512_22053.zeroPartition_castSucc_lt_succ`,
  `Papers.arxiv_2512_22053.range_zeroPartition`,
  `Papers.arxiv_2512_22053.range_zeroPartition_eq_Icc`,
  `Papers.arxiv_2512_22053.ne_zero_on_Ioo_zeroPartition`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Class $\mathcal{K}$,
    Lemma, and Class $\mathcal{H}$: `HasZeroAsympOrder`,
    `HasAbsZeroAsympOrder`, and the asymptotic bridge, isolation, and uniqueness lemmas.
  * Lines 213–220 and lines 592–595:
    `finite_zeroSet_of_continuousOn_of_asymp`, `interiorZeros`, `zeroPartitionCount`,
    `zeroPartition`, and the partition API.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2512_22053

section AsymptoticZeroOrder

/-- Signed asymptotic zero order of `g` at `c` along `S`:
$g(c + t) = h t^\nu + o(t^\nu)$ as $t \to 0$ with $c + t \in S$. -/
@[nolint defsWithUnderscore]
def HasZeroAsympOrder (g : ℝ → ℝ) (c : ℝ) (ν : ℕ) (h : ℝ) (S : Set ℝ) : Prop :=
  (fun t : ℝ ↦ g (c + t) - h * t ^ ν) =o[𝓝[{t : ℝ | c + t ∈ S}] 0] fun t ↦ t ^ ν

/-- Definitional unfolding of `HasZeroAsympOrder`. -/
theorem hasZeroAsympOrder_def (g : ℝ → ℝ) (c : ℝ) (ν : ℕ) (h : ℝ) (S : Set ℝ) :
    HasZeroAsympOrder g c ν h S =
      ((fun t : ℝ ↦ g (c + t) - h * t ^ ν) =o[𝓝[{t : ℝ | c + t ∈ S}] 0] fun t ↦ t ^ ν) := by
  rfl

/-- Characterization of `HasZeroAsympOrder`. -/
@[grind =]
theorem hasZeroAsympOrder_iff {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ} :
    HasZeroAsympOrder g c ν h S ↔
      (fun t : ℝ ↦ g (c + t) - h * t ^ ν) =o[𝓝[{t : ℝ | c + t ∈ S}] 0] fun t ↦ t ^ ν :=
  .rfl

/-- Restriction of `HasZeroAsympOrder` to a subset `S₁ ⊆ S₂`. -/
theorem HasZeroAsympOrder.mono_set {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S₁ S₂ : Set ℝ}
    (hasymp : HasZeroAsympOrder g c ν h S₂) (hsub : S₁ ⊆ S₂) :
    HasZeroAsympOrder g c ν h S₁ :=
  hasymp.mono (nhdsWithin_mono _ fun _ ht ↦ hsub ht)

/-- Absolute asymptotic zero order of `g` at `c` along `S`:
$g(c + t) = h |t|^\nu + o(|t|^\nu)$ as $t \to 0$ with $c + t \in S$. -/
@[nolint defsWithUnderscore]
def HasAbsZeroAsympOrder (g : ℝ → ℝ) (c : ℝ) (ν : ℕ) (h : ℝ) (S : Set ℝ) : Prop :=
  (fun t : ℝ ↦ g (c + t) - h * |t| ^ ν) =o[𝓝[{t : ℝ | c + t ∈ S}] 0] fun t ↦ |t| ^ ν

/-- Definitional unfolding of `HasAbsZeroAsympOrder`. -/
theorem hasAbsZeroAsympOrder_def (g : ℝ → ℝ) (c : ℝ) (ν : ℕ) (h : ℝ) (S : Set ℝ) :
    HasAbsZeroAsympOrder g c ν h S =
      ((fun t : ℝ ↦ g (c + t) - h * |t| ^ ν) =o[𝓝[{t : ℝ | c + t ∈ S}] 0] fun t ↦ |t| ^ ν) := by
  rfl

/-- Characterization of `HasAbsZeroAsympOrder`. -/
@[grind =]
theorem hasAbsZeroAsympOrder_iff {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ} :
    HasAbsZeroAsympOrder g c ν h S ↔
      (fun t : ℝ ↦ g (c + t) - h * |t| ^ ν) =o[𝓝[{t : ℝ | c + t ∈ S}] 0] fun t ↦ |t| ^ ν :=
  .rfl

/-- Restriction of `HasAbsZeroAsympOrder` to a subset `S₁ ⊆ S₂`. -/
theorem HasAbsZeroAsympOrder.mono_set {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S₁ S₂ : Set ℝ}
    (hasymp : HasAbsZeroAsympOrder g c ν h S₂) (hsub : S₁ ⊆ S₂) :
    HasAbsZeroAsympOrder g c ν h S₁ :=
  hasymp.mono (nhdsWithin_mono _ fun _ ht ↦ hsub ht)

/-- Right-sided bridge from `HasZeroAsympOrder` to `HasAbsZeroAsympOrder` when
`S ⊆ Set.Ici c`. -/
theorem hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Ici {g : ℝ → ℝ} {c : ℝ} {ν : ℕ}
    {h : ℝ} {S : Set ℝ} (hasymp : HasZeroAsympOrder g c ν h S) (hS : S ⊆ Set.Ici c) :
    HasAbsZeroAsympOrder g c ν h S := by
  refine hasymp.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := by
      have hc := hS ht
      linarith [Set.mem_Ici.mp hc]
    rw [abs_of_nonneg ht0]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := by
      have hc := hS ht
      linarith [Set.mem_Ici.mp hc]
    rw [abs_of_nonneg ht0]

/-- Left-sided bridge from `HasZeroAsympOrder` to `HasAbsZeroAsympOrder` when
`S ⊆ Set.Iic c`, multiplying the leading coefficient by `(-1) ^ ν`. -/
theorem hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Iic {g : ℝ → ℝ} {c : ℝ} {ν : ℕ}
    {h : ℝ} {S : Set ℝ} (hasymp : HasZeroAsympOrder g c ν h S) (hS : S ⊆ Set.Iic c) :
    HasAbsZeroAsympOrder g c ν ((-1 : ℝ) ^ ν * h) S := by
  have heq : (fun t : ℝ ↦ g (c + t) - h * t ^ ν) =ᶠ[𝓝[{t : ℝ | c + t ∈ S}] 0]
      (fun t : ℝ ↦ g (c + t) - ((-1 : ℝ) ^ ν * h) * |t| ^ ν) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≤ 0 := by
      have hc := hS ht
      linarith [Set.mem_Iic.mp hc]
    have hpow : t ^ ν = (-1 : ℝ) ^ ν * |t| ^ ν := by
      rw [abs_of_nonpos ht0, ← mul_pow]
      ring
    rw [hpow]
    ring
  have heq_rhs : (fun t : ℝ ↦ t ^ ν) =O[𝓝[{t : ℝ | c + t ∈ S}] 0] fun t ↦ |t| ^ ν := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [Real.norm_eq_abs]
  exact (heq.symm.trans_isLittleO hasymp).trans_isBigO heq_rhs

private lemma hasZeroAsympOrder_nonneg_right {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ}
    (hasymp : HasZeroAsympOrder g c ν h S)
    (hg : ∀ t ∈ S, 0 ≤ g t)
    (hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ S}] 0)
    (hh : h ≠ 0) :
    0 < h := by
  have hle_lt : 0 ≤ h := by
    by_contra hneg
    push Not at hneg
    have h1 := (hasymp.mono hle).bound (half_pos (abs_pos.mpr hh))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ c + t ∈ S :=
      eventually_mem_set.mpr (Filter.inter_mem self_mem_nhdsWithin (hle self_mem_nhdsWithin))
    obtain ⟨t, ht_bound, ht0, ht_S⟩ := (h1.and h2).exists
    have hpow : 0 < t ^ ν := pow_pos ht0 ν
    have hgt : 0 ≤ g (c + t) := hg (c + t) ht_S
    have habs_h : |h| = -h := abs_of_neg hneg
    have hnorm_t : ‖t ^ ν‖ = t ^ ν := by
      rw [Real.norm_eq_abs, abs_of_pos hpow]
    rw [Real.norm_eq_abs, hnorm_t] at ht_bound
    have h1' : |h| * t ^ ν ≤ g (c + t) - h * t ^ ν := by
      rw [habs_h]; nlinarith
    have h2' : g (c + t) - h * t ^ ν ≤ |g (c + t) - h * t ^ ν| := le_abs_self _
    have h3 : |h| * t ^ ν ≤ (|h| / 2) * t ^ ν := h1'.trans (h2'.trans ht_bound)
    have h4 : 0 < |h| * t ^ ν := mul_pos (abs_pos.mpr hh) hpow
    linarith
  exact lt_of_le_of_ne hle_lt hh.symm

private lemma hasZeroAsympOrder_nonneg_left {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ}
    (hasymp : HasZeroAsympOrder g c ν h S)
    (hg : ∀ t ∈ S, 0 ≤ g t)
    (hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ S}] 0)
    (hh : h ≠ 0) :
    0 < (-1 : ℝ) ^ ν * h := by
  set h' : ℝ := (-1 : ℝ) ^ ν * h
  have hh' : h' ≠ 0 := mul_ne_zero (pow_ne_zero ν (by norm_num)) hh
  by_contra hneg
  push Not at hneg
  have hneg' : h' < 0 := lt_of_le_of_ne hneg hh'
  have h1 := (hasymp.mono hle).bound (half_pos (abs_pos.mpr hh'))
  have h2 : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 ∧ c + t ∈ S :=
    eventually_mem_set.mpr (Filter.inter_mem self_mem_nhdsWithin (hle self_mem_nhdsWithin))
  obtain ⟨t, ht_bound, ht0, ht_S⟩ := (h1.and h2).exists
  have habs_pos : 0 < |t| := abs_pos.mpr ht0.ne
  have hpow : 0 < |t| ^ ν := pow_pos habs_pos ν
  have hgt : 0 ≤ g (c + t) := hg (c + t) ht_S
  have hrewrite : h * t ^ ν = h' * |t| ^ ν := by
    have htp : t ^ ν = (-1 : ℝ) ^ ν * |t| ^ ν := by
      rw [abs_of_neg ht0, ← mul_pow]
      ring
    rw [htp]
    simp only [h']
    ring
  have hnorm_t : ‖t ^ ν‖ = |t| ^ ν := by simp [Real.norm_eq_abs]
  rw [Real.norm_eq_abs, hnorm_t, hrewrite] at ht_bound
  have habs_h' : |h'| = -h' := abs_of_neg hneg'
  have h1' : |h'| * |t| ^ ν ≤ g (c + t) - h' * |t| ^ ν := by
    rw [habs_h']; nlinarith
  have h2' : g (c + t) - h' * |t| ^ ν ≤ |g (c + t) - h' * |t| ^ ν| := le_abs_self _
  have h3 : |h'| * |t| ^ ν ≤ (|h'| / 2) * |t| ^ ν := h1'.trans (h2'.trans ht_bound)
  have h4 : 0 < |h'| * |t| ^ ν := mul_pos (abs_pos.mpr hh') hpow
  linarith

private lemma nhdsGT_le_nhdsWithin_shift_Icc {a b c : ℝ} (ha : a ≤ c) (hcb : c < b) :
    𝓝[>] (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ Set.Icc a b}] 0 :=
  nhdsWithin_le_iff.mpr <|
    Filter.mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hcb)) fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma nhdsLT_le_nhdsWithin_shift_Icc {a b c : ℝ} (hac : a < c) (hb : c ≤ b) :
    𝓝[<] (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ Set.Icc a b}] 0 :=
  nhdsWithin_le_iff.mpr <|
    Filter.mem_of_superset (Ioo_mem_nhdsLT (sub_neg.mpr hac)) fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Bridge from `HasZeroAsympOrder` to `HasAbsZeroAsympOrder` with positive coefficient
`|h|` for a nonnegative function `g` on a nondegenerate closed interval `[a, b]` (`a < b`). -/
theorem hasAbsZeroAsympOrder_of_hasZeroAsympOrder_nonneg_on_Icc {g : ℝ → ℝ} {a b c : ℝ}
    {ν : ℕ} {h : ℝ} (hab : a < b) (hc : c ∈ Set.Icc a b)
    (hg : ∀ t ∈ Set.Icc a b, 0 ≤ g t) (hh : h ≠ 0)
    (hasymp : HasZeroAsympOrder g c ν h (Set.Icc a b)) :
    HasAbsZeroAsympOrder g c ν |h| (Set.Icc a b) := by
  rcases hc.1.eq_or_lt with hca | hac
  · subst hca
    have hle := nhdsGT_le_nhdsWithin_shift_Icc le_rfl hab
    have hhpos : 0 < h := hasZeroAsympOrder_nonneg_right hasymp hg hle hh
    rw [abs_of_pos hhpos]
    exact hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Ici hasymp Set.Icc_subset_Ici_self
  · rcases hc.2.eq_or_lt with hcb | hcb
    · subst hcb
      have hle := nhdsLT_le_nhdsWithin_shift_Icc hab le_rfl
      have hpos' : 0 < (-1 : ℝ) ^ ν * h := hasZeroAsympOrder_nonneg_left hasymp hg hle hh
      have habs_eq : |h| = (-1 : ℝ) ^ ν * h := by
        rw [← abs_of_pos hpos', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [habs_eq]
      exact hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Iic hasymp Set.Icc_subset_Iic_self
    · have hhpos : 0 < h := hasZeroAsympOrder_nonneg_right hasymp hg
        (nhdsGT_le_nhdsWithin_shift_Icc hac.le hcb) hh
      have hpos' : 0 < (-1 : ℝ) ^ ν * h := hasZeroAsympOrder_nonneg_left hasymp hg
        (nhdsLT_le_nhdsWithin_shift_Icc hac hcb.le) hh
      have hpow_pos : 0 < (-1 : ℝ) ^ ν := pos_of_mul_pos_left hpos' hhpos.le
      have heven : Even ν := by
        rcases Nat.even_or_odd ν with he | ho
        · exact he
        · exfalso
          rw [ho.neg_one_pow] at hpow_pos
          linarith
      have hcongr_pow : ∀ t : ℝ, |t| ^ ν = t ^ ν := fun t ↦ heven.pow_abs t
      rw [abs_of_pos hhpos]
      refine hasymp.congr (fun t ↦ by rw [hcongr_pow]) (fun t ↦ by rw [hcongr_pow])

/-- A positive asymptotic zero order at `c ∈ S` forces `g c = 0`. -/
theorem HasZeroAsympOrder.eq_zero_of_pos {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ}
    (hasymp : HasZeroAsympOrder g c ν h S) (hc : c ∈ S) (hν : 0 < ν) : g c = 0 := by
  have hmem0 : (0 : ℝ) ∈ {t : ℝ | c + t ∈ S} := by simpa using hc
  have hle : pure (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ S}] 0 := pure_le_nhdsWithin hmem0
  have h0 := (hasymp.bound one_pos).filter_mono hle
  simp only [Filter.eventually_pure, add_zero, zero_pow hν.ne', mul_zero, sub_zero,
    norm_zero] at h0
  exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))

/-- If `g c = 0` at `c ∈ S` and `h ≠ 0`, any asymptotic zero order must be strictly positive. -/
theorem HasZeroAsympOrder.pos_of_eq_zero {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ}
    (hasymp : HasZeroAsympOrder g c ν h S) (hc : c ∈ S) (hgc : g c = 0) (hh : h ≠ 0) :
    0 < ν := by
  refine Nat.pos_of_ne_zero fun hν0 ↦ ?_
  subst hν0
  have hmem0 : (0 : ℝ) ∈ {t : ℝ | c + t ∈ S} := by simpa using hc
  have hle : pure (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ S}] 0 := pure_le_nhdsWithin hmem0
  have h0 := (hasymp.bound (half_pos (abs_pos.mpr hh))).filter_mono hle
  simp only [Filter.eventually_pure, add_zero, pow_zero, mul_one, hgc, zero_sub,
    Real.norm_eq_abs, abs_neg, norm_one] at h0
  have habs : 0 < |h| := abs_pos.mpr hh
  linarith

private lemma isLittleO_shift_nhdsWithin_bound {f k : ℝ → ℝ} {c : ℝ} {S : Set ℝ}
    (ho : f =o[𝓝[{t : ℝ | c + t ∈ S}] 0] k) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ S, |t - c| < δ → |f (t - c)| ≤ ε * |k (t - c)| := by
  have hbound : {x : ℝ | ‖f x‖ ≤ ε * ‖k x‖} ∈ 𝓝[{t : ℝ | c + t ∈ S}] 0 := ho.bound hε
  rw [Metric.mem_nhdsWithin_iff] at hbound
  obtain ⟨δ, hδ_pos, hδ⟩ := hbound
  refine ⟨δ, hδ_pos, fun t htS ht_lt ↦ ?_⟩
  have hu_ball : t - c ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq] using ht_lt
  have hu_S : t - c ∈ {u : ℝ | c + u ∈ S} := by
    change c + (t - c) ∈ S
    simpa using htS
  simpa [Real.norm_eq_abs] using hδ ⟨hu_ball, hu_S⟩

/-- Nonvanishing in a punctured neighborhood of `c` inside `S` from `HasZeroAsympOrder`
with `h ≠ 0`. -/
theorem HasZeroAsympOrder.eventually_ne_zero {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ}
    (hasymp : HasZeroAsympOrder g c ν h S) (hh : h ≠ 0) :
    ∃ δ > 0, ∀ t ∈ S, 0 < |t - c| → |t - c| < δ → g t ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    isLittleO_shift_nhdsWithin_bound hasymp (half_pos (abs_pos.mpr hh))
  refine ⟨δ, hδ_pos, fun t htS ht_pos ht_lt hgt ↦ ?_⟩
  have h_ineq := hδ t htS ht_lt
  have hadd : c + (t - c) = t := by ring
  rw [hadd, hgt, zero_sub, abs_neg, abs_mul] at h_ineq
  have hpow_pos : 0 < |(t - c) ^ ν| := by
    rw [abs_pow]
    exact pow_pos ht_pos ν
  have : 0 < |h| * |(t - c) ^ ν| := mul_pos (abs_pos.mpr hh) hpow_pos
  linarith

/-- Nonvanishing in a punctured neighborhood of `c` inside `S` from `HasAbsZeroAsympOrder`
with `h ≠ 0`. -/
theorem HasAbsZeroAsympOrder.eventually_ne_zero {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ}
    {S : Set ℝ} (hasymp : HasAbsZeroAsympOrder g c ν h S) (hh : h ≠ 0) :
    ∃ δ > 0, ∀ t ∈ S, 0 < |t - c| → |t - c| < δ → g t ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    isLittleO_shift_nhdsWithin_bound hasymp (half_pos (abs_pos.mpr hh))
  refine ⟨δ, hδ_pos, fun t htS ht_pos ht_lt hgt ↦ ?_⟩
  have h_ineq := hδ t htS ht_lt
  have hadd : c + (t - c) = t := by ring
  rw [hadd, hgt, zero_sub, abs_neg, abs_mul] at h_ineq
  have hpow_pos : 0 < |(|t - c| ^ ν)| := by
    rw [abs_of_nonneg (pow_nonneg ht_pos.le ν)]
    exact pow_pos ht_pos ν
  have : 0 < |h| * |(|t - c| ^ ν)| := mul_pos (abs_pos.mpr hh) hpow_pos
  linarith

/-- Quantitative lower bound $g(t) \ge M |t - c|^\nu$ near `c` inside `S` from
`HasAbsZeroAsympOrder` with `0 < h`. -/
theorem HasAbsZeroAsympOrder.eventually_ge_const_mul_abs_pow {g : ℝ → ℝ} {c : ℝ} {ν : ℕ}
    {h : ℝ} {S : Set ℝ} (hasymp : HasAbsZeroAsympOrder g c ν h S) (hh : 0 < h) :
    ∃ M > 0, ∃ δ > 0, ∀ t ∈ S, |t - c| < δ → M * |t - c| ^ ν ≤ g t := by
  obtain ⟨δ, hδ_pos, hδ⟩ := isLittleO_shift_nhdsWithin_bound hasymp (half_pos hh)
  refine ⟨h / 2, half_pos hh, δ, hδ_pos, fun t htS ht_lt ↦ ?_⟩
  have h_ineq := hδ t htS ht_lt
  have hadd : c + (t - c) = t := by ring
  have hpow_abs : |(|t - c| ^ ν)| = |t - c| ^ ν :=
    abs_of_nonneg (pow_nonneg (abs_nonneg _) ν)
  rw [hadd, hpow_abs] at h_ineq
  have hle : h * |t - c| ^ ν - g t ≤ |g t - h * |t - c| ^ ν| := by
    rw [abs_sub_comm (g t)]
    exact le_abs_self (h * |t - c| ^ ν - g t)
  linarith

/-- Uniqueness of the asymptotic zero order `ν` and nonzero leading coefficient `h` when `c` is
an accumulation point of `S`. -/
theorem HasZeroAsympOrder.unique_exponent {g : ℝ → ℝ} {c : ℝ} {ν₁ ν₂ : ℕ} {h₁ h₂ : ℝ}
    {S : Set ℝ} (hasymp₁ : HasZeroAsympOrder g c ν₁ h₁ S)
    (hc : c ∈ closure (S \ {c})) (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hasymp₂ : HasZeroAsympOrder g c ν₂ h₂ S) :
    ν₁ = ν₂ ∧ h₁ = h₂ := by
  let T₀ : Set ℝ := {t : ℝ | c + t ∈ S ∧ t ≠ 0}
  have hne : (𝓝[T₀] (0 : ℝ)).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot] at hc
    have hmap : Filter.map (fun x : ℝ ↦ x - c) (𝓝[S \ {c}] c) ≤ 𝓝[T₀] (0 : ℝ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ ↦ x - c) (𝓝 c) (𝓝 (c - c)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        refine ⟨?_, sub_ne_zero.mpr hx.2⟩
        simpa using hx.1
    exact (hc.map (fun x : ℝ ↦ x - c)).mono hmap
  have hle : 𝓝[T₀] (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ S}] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ ht ↦ ht.1
  have h1 : (fun t : ℝ ↦ g (c + t) - h₁ * t ^ ν₁) =o[𝓝[T₀] 0] fun t ↦ t ^ ν₁ :=
    hasymp₁.mono hle
  have h2 : (fun t : ℝ ↦ g (c + t) - h₂ * t ^ ν₂) =o[𝓝[T₀] 0] fun t ↦ t ^ ν₂ :=
    hasymp₂.mono hle
  have hpow_littleO : ∀ {m n : ℕ}, m < n →
      (fun t : ℝ ↦ t ^ n) =o[𝓝[T₀] 0] fun t ↦ t ^ m := by
    intro m n hmn
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hball : ∀ᶠ t : ℝ in 𝓝[T₀] 0, |t| ≤ min ε 1 := by
      have : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| ≤ min ε 1 := by
        rw [Metric.eventually_nhds_iff]
        exact ⟨min ε 1, lt_min hε one_pos, fun y hy ↦ by
          simpa [Real.dist_eq] using hy.le⟩
      exact this.filter_mono nhdsWithin_le_nhds
    filter_upwards [hball] with t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have ht1 : |t| ≤ 1 := ht.trans (min_le_right _ _)
    have hpow_le : |t| ^ (k + 1) ≤ |t| := by
      calc |t| ^ (k + 1) = |t| ^ k * |t| := pow_succ _ _
        _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) ht1) (abs_nonneg _)
        _ = |t| := one_mul _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, add_assoc, pow_add]
    calc |t| ^ m * |t| ^ (k + 1) = |t| ^ (k + 1) * |t| ^ m := mul_comm _ _
      _ ≤ |t| * |t| ^ m := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (abs_nonneg _) _)
      _ ≤ ε * |t| ^ m := mul_le_mul_of_nonneg_right (ht.trans (min_le_left _ _))
          (pow_nonneg (abs_nonneg _) _)
  have h_coeff_zero : ∀ {m : ℕ} {a : ℝ},
      ((fun t : ℝ ↦ a * t ^ m) =o[𝓝[T₀] 0] fun t ↦ t ^ m) → a = 0 := by
    intro m a ho
    by_contra ha
    have h1' := ho.bound (half_pos (abs_pos.mpr ha))
    have h2' : ∀ᶠ t : ℝ in 𝓝[T₀] 0, t ∈ T₀ := eventually_mem_set.mpr self_mem_nhdsWithin
    obtain ⟨t, ht_bound, _, ht_ne⟩ := (h1'.and h2').exists
    have hpow_pos : 0 < |t ^ m| := abs_pos.mpr (pow_ne_zero m ht_ne)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at ht_bound
    have : 0 < |a| * |t ^ m| := mul_pos (abs_pos.mpr ha) hpow_pos
    linarith
  have h_lt_absurd : ∀ {m n : ℕ} {a b : ℝ}, a ≠ 0 → m < n →
      ((fun t : ℝ ↦ g (c + t) - a * t ^ m) =o[𝓝[T₀] 0] fun t ↦ t ^ m) →
      ((fun t : ℝ ↦ g (c + t) - b * t ^ n) =o[𝓝[T₀] 0] fun t ↦ t ^ n) → False := by
    intro m n a b ha hmn hm hn
    have hn' : (fun t : ℝ ↦ g (c + t) - b * t ^ n) =o[𝓝[T₀] 0] fun t ↦ t ^ m :=
      hn.trans (hpow_littleO hmn)
    have hsub := hn'.sub hm
    have hterm : (fun t : ℝ ↦ a * t ^ m) =
        (fun t : ℝ ↦ (g (c + t) - b * t ^ n - (g (c + t) - a * t ^ m)) + b * t ^ n) := by
      ext t; ring
    have hmul : (fun t : ℝ ↦ b * t ^ n) =o[𝓝[T₀] 0] fun t ↦ t ^ m :=
      (Asymptotics.IsBigO.const_mul_left (Asymptotics.isBigO_refl _ _) b).trans_isLittleO
        (hpow_littleO hmn)
    have ho : (fun t : ℝ ↦ a * t ^ m) =o[𝓝[T₀] 0] fun t ↦ t ^ m := by
      rw [hterm]
      exact hsub.add hmul
    exact ha (h_coeff_zero ho)
  have hν : ν₁ = ν₂ := by
    rcases lt_trichotomy ν₁ ν₂ with hlt | heq | hgt
    · exact False.elim (h_lt_absurd hh₁ hlt h1 h2)
    · exact heq
    · exact False.elim (h_lt_absurd hh₂ hgt h2 h1)
  refine ⟨hν, ?_⟩
  subst hν
  have hsub := h2.sub h1
  have hterm : (fun t : ℝ ↦ (h₁ - h₂) * t ^ ν₁) =
      (fun t : ℝ ↦ g (c + t) - h₂ * t ^ ν₁ - (g (c + t) - h₁ * t ^ ν₁)) := by
    ext t; ring
  have ho : (fun t : ℝ ↦ (h₁ - h₂) * t ^ ν₁) =o[𝓝[T₀] 0] fun t ↦ t ^ ν₁ := by
    rwa [hterm]
  exact sub_eq_zero.mp (h_coeff_zero ho)

end AsymptoticZeroOrder

section ZeroPartition

/-- Finiteness of the zero set of a continuous function on `[a, b]` that admits a finite
asymptotic zero order with nonzero leading coefficient at each zero in `[a, b]`. -/
theorem finite_zeroSet_Icc_of_continuousOn_of_asymp {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hasymp : ∀ τ ∈ Set.Icc a b, g τ = 0 →
      ∃ (ν : ℕ) (h : ℝ), h ≠ 0 ∧ HasZeroAsympOrder g τ ν h (Set.Icc a b)) :
    ({τ ∈ Set.Icc a b | g τ = 0}).Finite := by
  by_contra hinf
  set Z : Set ℝ := {τ ∈ Set.Icc a b | g τ = 0}
  have hZ_sub : Z ⊆ Set.Icc a b := fun _ hτ ↦ hτ.1
  obtain ⟨τ₀, hτ₀_mem, hτ₀_acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hZ_sub
  have hne : (𝓝[Z \ {τ₀}] τ₀).NeBot := by
    rwa [accPt_principal_iff_clusterPt] at hτ₀_acc
  have hg_cont : Tendsto g (𝓝[Z \ {τ₀}] τ₀) (𝓝 (g τ₀)) :=
    (hg.continuousWithinAt hτ₀_mem).mono (Set.sdiff_subset.trans hZ_sub)
  have hg_zero : Tendsto g (𝓝[Z \ {τ₀}] τ₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht.1.2.symm
  have hgτ₀ : g τ₀ = 0 := tendsto_nhds_unique hg_cont hg_zero
  obtain ⟨ν, h, hh, hasymp₀⟩ := hasymp τ₀ hτ₀_mem hgτ₀
  obtain ⟨δ, hδ_pos, hδ⟩ := hasymp₀.eventually_ne_zero hh
  have hball : Metric.ball τ₀ δ ∈ 𝓝 τ₀ := Metric.ball_mem_nhds τ₀ hδ_pos
  have hnear : ∀ᶠ t in 𝓝[Z \ {τ₀}] τ₀, t ∈ Metric.ball τ₀ δ ∧ t ∈ Z \ {τ₀} :=
    eventually_mem_set.mpr (Filter.inter_mem (nhdsWithin_le_nhds hball) self_mem_nhdsWithin)
  obtain ⟨t, ht_ball, ht_Z, ht_ne⟩ := hnear.exists
  have hdist_pos : 0 < |t - τ₀| := abs_pos.mpr (sub_ne_zero.mpr ht_ne)
  have hdist_lt : |t - τ₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
  exact hδ t ht_Z.1 hdist_pos hdist_lt ht_Z.2

/-- Finiteness of the zero set of a continuous function on `[0, T]` that admits a finite
asymptotic zero order with nonzero leading coefficient at each zero in `[0, T]`. -/
theorem finite_zeroSet_of_continuousOn_of_asymp {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hasymp : ∀ τ ∈ Set.Icc 0 T, g τ = 0 →
      ∃ (ν : ℕ) (h : ℝ), h ≠ 0 ∧ HasZeroAsympOrder g τ ν h (Set.Icc 0 T)) :
    ({τ ∈ Set.Icc 0 T | g τ = 0}).Finite :=
  finite_zeroSet_Icc_of_continuousOn_of_asymp hg hasymp

/-- The set of zeros of `g` lying strictly inside `(0, T)`. -/
@[nolint defsWithUnderscore]
def interiorZeros (g : ℝ → ℝ) (T : ℝ) : Set ℝ :=
  {τ ∈ Set.Ioo 0 T | g τ = 0}

/-- Definitional unfolding of `interiorZeros`. -/
theorem interiorZeros_def (g : ℝ → ℝ) (T : ℝ) :
    interiorZeros g T = {τ ∈ Set.Ioo 0 T | g τ = 0} := by rfl

/-- Membership characterization for `interiorZeros`. -/
@[grind =]
theorem mem_interiorZeros_iff {g : ℝ → ℝ} {T τ : ℝ} :
    τ ∈ interiorZeros g T ↔ τ ∈ Set.Ioo 0 T ∧ g τ = 0 := .rfl

/-- Finiteness of `interiorZeros` for a continuous function on `[0, T]` with finite
asymptotic zero order at each zero in `[0, T]`. -/
theorem finite_interiorZeros_of_continuousOn_of_asymp {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hasymp : ∀ τ ∈ Set.Icc 0 T, g τ = 0 →
      ∃ (ν : ℕ) (h : ℝ), h ≠ 0 ∧ HasZeroAsympOrder g τ ν h (Set.Icc 0 T)) :
    (interiorZeros g T).Finite :=
  (finite_zeroSet_of_continuousOn_of_asymp hg hasymp).subset
    fun _ hτ ↦ ⟨Set.Ioo_subset_Icc_self hτ.1, hτ.2⟩

/-- Number of interior zeros of `g` in `(0, T)`. -/
@[nolint defsWithUnderscore]
noncomputable def zeroPartitionCount (g : ℝ → ℝ) (T : ℝ) : ℕ :=
  Set.ncard (interiorZeros g T)

/-- Definitional unfolding of `zeroPartitionCount`. -/
theorem zeroPartitionCount_def (g : ℝ → ℝ) (T : ℝ) :
    zeroPartitionCount g T = Set.ncard (interiorZeros g T) := by rfl

/-- Vanishing of `zeroPartitionCount` when `interiorZeros g T` is finite. -/
theorem zeroPartitionCount_eq_zero_iff {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) :
    zeroPartitionCount g T = 0 ↔ interiorZeros g T = ∅ := by
  rw [zeroPartitionCount_def, Set.ncard_eq_zero hs]

/-- Canonical sorted partition of `[0, T]` at the interior zeros of `g`, mapping `0 ↦ 0`,
`Fin.last (zeroPartitionCount g T + 1) ↦ T`, and interior indices `1, ..., s` in strictly
increasing order onto `interiorZeros g T`. -/
@[nolint defsWithUnderscore]
noncomputable def zeroPartition (g : ℝ → ℝ) (T : ℝ)
    (j : Fin (zeroPartitionCount g T + 2)) : ℝ :=
  if hj0 : j.val = 0 then 0
  else if hjlast : j.val = zeroPartitionCount g T + 1 then T
  else @dite ℝ (interiorZeros g T).Finite (Classical.propDecidable _)
    (fun hs ↦ hs.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hs).symm
      ⟨j.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hj0)
        (Nat.add_comm 1 (zeroPartitionCount g T) ▸
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjlast)⟩)
    (fun _ ↦ 0)

/-- The initial point of `zeroPartition g T` is `0`. -/
@[simp, grind =]
theorem zeroPartition_zero (g : ℝ → ℝ) (T : ℝ) : zeroPartition g T 0 = 0 := by
  simp [zeroPartition]

/-- The terminal point of `zeroPartition g T` is `T`. -/
@[simp, grind =]
theorem zeroPartition_last (g : ℝ → ℝ) (T : ℝ) :
    zeroPartition g T (Fin.last (zeroPartitionCount g T + 1)) = T := by
  simp [zeroPartition]

private lemma zeroPartition_interior_eq {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) (i : Fin (zeroPartitionCount g T)) :
    zeroPartition g T i.castSucc.succ =
      hs.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hs).symm i := by
  have h1 : (i.castSucc.succ).val ≠ 0 := by simp
  have h2 : (i.castSucc.succ).val ≠ zeroPartitionCount g T + 1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact Nat.succ_ne_succ_iff.mpr i.isLt.ne
  simp only [zeroPartition, h1, ↓reduceDIte, h2, hs]
  congr 1

private lemma zeroPartition_idx_lt {k : ℕ} {j : Fin (k + 2)}
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ k + 1) : j.val - 1 < k := by
  have hj := j.isLt
  omega

/-- Every interior index `0 < j.val < zeroPartitionCount g T + 1` of `zeroPartition g T` maps
to an element of `interiorZeros g T` whenever `interiorZeros g T` is finite. -/
theorem zeroPartition_mem_interiorZeros {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) {j : Fin (zeroPartitionCount g T + 2)}
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ zeroPartitionCount g T + 1) :
    zeroPartition g T j ∈ interiorZeros g T := by
  let i : Fin (zeroPartitionCount g T) := ⟨j.val - 1, zeroPartition_idx_lt hj0 hjlast⟩
  have hj_eq : j = i.castSucc.succ := by
    ext
    dsimp [i]
    omega
  rw [hj_eq, zeroPartition_interior_eq hs]
  exact hs.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ _)

/-- Strict monotonicity of `zeroPartition g T` whenever `0 < T`. -/
theorem strictMono_zeroPartition {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) :
    StrictMono (zeroPartition g T) := by
  classical
  intro i j hij
  have hval : i.val < j.val := hij
  by_cases hs : (interiorZeros g T).Finite
  · rcases eq_or_ne i.val 0 with hi0 | hi0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, zeroPartition_zero]
      rcases eq_or_ne j.val (zeroPartitionCount g T + 1) with hjlast | hjlast
      · have hj_eq : j = Fin.last (zeroPartitionCount g T + 1) := Fin.ext hjlast
        rw [hj_eq, zeroPartition_last]
        exact hT
      · exact (zeroPartition_mem_interiorZeros hs (by omega) hjlast).1.1
    · have himem := zeroPartition_mem_interiorZeros hs hi0 (by have := j.isLt; omega)
      rcases eq_or_ne j.val (zeroPartitionCount g T + 1) with hjlast | hjlast
      · have hj_eq : j = Fin.last (zeroPartitionCount g T + 1) := Fin.ext hjlast
        rw [hj_eq, zeroPartition_last]
        exact himem.1.2
      · let i' : Fin (zeroPartitionCount g T) :=
          ⟨i.val - 1, zeroPartition_idx_lt hi0 (by have := j.isLt; omega)⟩
        let j' : Fin (zeroPartitionCount g T) :=
          ⟨j.val - 1, zeroPartition_idx_lt (by omega) hjlast⟩
        have hi_eq : i = i'.castSucc.succ := by ext; dsimp [i']; omega
        have hj_eq : j = j'.castSucc.succ := by ext; dsimp [j']; omega
        rw [hi_eq, hj_eq, zeroPartition_interior_eq hs, zeroPartition_interior_eq hs]
        exact (hs.toFinset.orderEmbOfFin _).strictMono (by
          change i'.val < j'.val
          dsimp [i', j']
          omega)
  · have hcnt : zeroPartitionCount g T = 0 := by
      rw [zeroPartitionCount_def, Set.Infinite.ncard hs]
    have hi0 : i.val = 0 := by have := j.isLt; omega
    have hj1 : j.val = zeroPartitionCount g T + 1 := by have := j.isLt; omega
    have hi_eq : i = 0 := Fin.ext hi0
    have hj_eq : j = Fin.last (zeroPartitionCount g T + 1) := Fin.ext hj1
    rw [hi_eq, hj_eq, zeroPartition_zero, zeroPartition_last]
    exact hT

/-- Every point of `zeroPartition g T` lies in `[0, T]` when `0 ≤ T`. -/
theorem zeroPartition_mem_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (j : Fin (zeroPartitionCount g T + 2)) :
    zeroPartition g T j ∈ Set.Icc 0 T := by
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    rw [hj_eq, zeroPartition_zero]
    exact Set.left_mem_Icc.mpr hT
  · by_cases hjlast : j.val = zeroPartitionCount g T + 1
    · have hj_eq : j = Fin.last (zeroPartitionCount g T + 1) := Fin.ext hjlast
      rw [hj_eq, zeroPartition_last]
      exact Set.right_mem_Icc.mpr hT
    · by_cases hs : (interiorZeros g T).Finite
      · exact Set.Ioo_subset_Icc_self (zeroPartition_mem_interiorZeros hs hj0 hjlast).1
      · exfalso
        have hcnt : zeroPartitionCount g T = 0 := by
          rw [zeroPartitionCount_def, Set.Infinite.ncard hs]
        have := j.isLt
        omega

/-- Adjacent partition points satisfy `zeroPartition g T i.castSucc < zeroPartition g T i.succ`
when `0 < T`. -/
theorem zeroPartition_castSucc_lt_succ {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (i : Fin (zeroPartitionCount g T + 1)) :
    zeroPartition g T i.castSucc < zeroPartition g T i.succ :=
  strictMono_zeroPartition hT Fin.castSucc_lt_succ

/-- The range of `zeroPartition g T` equals `{0, T} ∪ interiorZeros g T` whenever
`interiorZeros g T` is finite. -/
theorem range_zeroPartition {g : ℝ → ℝ} {T : ℝ} (hs : (interiorZeros g T).Finite) :
    Set.range (zeroPartition g T) = {0, T} ∪ interiorZeros g T := by
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj0 : j.val = 0
    · left; left
      have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, zeroPartition_zero]
    · by_cases hjlast : j.val = zeroPartitionCount g T + 1
      · left; right
        have hj_eq : j = Fin.last (zeroPartitionCount g T + 1) := Fin.ext hjlast
        rw [hj_eq, zeroPartition_last]
      · right; exact zeroPartition_mem_interiorZeros hs hj0 hjlast
  · rintro ((rfl | hT_eq) | hx)
    · exact ⟨0, zeroPartition_zero g T⟩
    · exact ⟨Fin.last (zeroPartitionCount g T + 1),
        (zeroPartition_last g T).trans hT_eq.symm⟩
    · have hx_fin : x ∈ hs.toFinset := hs.mem_toFinset.mpr hx
      have hx_rng : x ∈ Set.range
          (hs.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hs).symm) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx_fin
      obtain ⟨i, rfl⟩ := hx_rng
      exact ⟨i.castSucc.succ, zeroPartition_interior_eq hs i⟩

/-- On `[0, T]` (`0 ≤ T`), the range of `zeroPartition g T` equals
`{τ ∈ Set.Icc 0 T | τ = 0 ∨ τ = T ∨ g τ = 0}` whenever `interiorZeros g T` is finite. -/
theorem range_zeroPartition_eq_Icc {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) (hT : 0 ≤ T) :
    Set.range (zeroPartition g T) = {τ ∈ Set.Icc 0 T | τ = 0 ∨ τ = T ∨ g τ = 0} := by
  rw [range_zeroPartition hs]
  ext τ
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_interiorZeros_iff,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ((rfl | rfl) | ⟨⟨h1, h2⟩, hg0⟩)
    · exact ⟨⟨le_rfl, hT⟩, Or.inl rfl⟩
    · exact ⟨⟨hT, le_rfl⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨h1.le, h2.le⟩, Or.inr (Or.inr hg0)⟩
  · rintro ⟨⟨h1, h2⟩, rfl | rfl | hg0⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · rcases h1.eq_or_lt with rfl | h1'
      · exact Or.inl (Or.inl rfl)
      · rcases h2.eq_or_lt with rfl | h2'
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨⟨h1', h2'⟩, hg0⟩

/-- `g` does not vanish on any open subinterval `(τ_i, τ_{i+1})` of `zeroPartition g T`. -/
theorem ne_zero_on_Ioo_zeroPartition {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) (hT : 0 < T)
    (i : Fin (zeroPartitionCount g T + 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (zeroPartition g T i.castSucc) (zeroPartition g T i.succ)) :
    g t ≠ 0 := by
  intro hg0
  have hleft : 0 ≤ zeroPartition g T i.castSucc := (zeroPartition_mem_Icc hT.le i.castSucc).1
  have hright : zeroPartition g T i.succ ≤ T := (zeroPartition_mem_Icc hT.le i.succ).2
  have ht_mem : t ∈ interiorZeros g T := ⟨⟨hleft.trans_lt ht.1, ht.2.trans_le hright⟩, hg0⟩
  have ht_rng : t ∈ Set.range (zeroPartition g T) := by
    rw [range_zeroPartition hs]
    exact Or.inr ht_mem
  obtain ⟨j, hj⟩ := ht_rng
  have h1 : i.castSucc < j :=
    (strictMono_zeroPartition hT).lt_iff_lt.mp (hj ▸ ht.1)
  have h2 : j < i.succ :=
    (strictMono_zeroPartition hT).lt_iff_lt.mp (hj ▸ ht.2)
  change i.val < j.val at h1
  change j.val < i.val + 1 at h2
  omega

end ZeroPartition

end Papers.arxiv_2512_22053
