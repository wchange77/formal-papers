module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Microscopic Control Regimes, Counterexamples, and Two-Particle Dynamics

This module formalizes the qualitative regime analyses for the microscopic liar dynamics from
Sections 3.1, 3.2, 3.4, and 3.5 of Glendinning, Gomes, and Wolfram (`arXiv:2512.11617`), under
standard Lean axioms:

- `twoClusterState`, `liarEulerStep_twoCluster_plus_iff`, `liarEulerStep_twoCluster_minus_iff`,
  `exists_nonBangBang_twoCluster`, `nonBangBang_twoCluster_full`: symmetric two-cluster
  counterexample proving non-bang-bang interior optimal lies under no regularisation
  (`sec:Micro-model-no-reg` remark).
- `twoParticleClassicStep`, `twoParticleClassicStep_coupled_iff`,
  `twoParticleClassicStep_iterate`, `halfLifeLying`, `halfLifeTruth`, `halfLifeLying_pos`,
  `halfLifeTruth_pos`, `halfLifeLying_lt_halfLifeTruth`, `halfLifeLying_le_div_iff`,
  `rpow_halfLifeLying_div_dt`, `rpow_halfLifeTruth_div_dt`, `tendsto_halfLifeLying_atTop`:
  exact two-particle update, half-life speedup (`t_* < \tilde{t}_*`), threshold criterion,
  exact half-decay exponent identities, and `ν → ∞` recovery (`sec:Micro-model-std-reg`).
- `twoParticleTimeConsistent_recurrence`, `timeConsistentCharDiscriminant`,
  `timeConsistentCharDiscriminant_eq`, `timeConsistentCharDiscriminant_lt_zero_iff`,
  `twoParticleTimeConsistent_no_real_charRoots_iff`: second-order recurrence and oscillatory
  discriminant criterion `ν < 4 Δt^2 (1 - Δt/N)` (`eqn:discrete-dyn-timecon`,
  `sec:Micro-model-timecon`).
- `expectedLiarDrift_eq_zero_of_consensus`, `varTimeConsistent_consensus_fixedPoint`,
  `liarEulerStep_consensus_fixedPoint`, `microscopicRegimes_witness`: consensus fixed points
  (`sec:Micro-model-var-timecon`) and an unconditional joint parameter witness.

## Source correspondence

- `main.tex`, Sections 3.1 (`sec:Micro-model-no-reg`),
  3.2 (`sec:Micro-model-std-reg`), 3.4 (`sec:Micro-model-timecon`, `eqn:discrete-dyn-timecon`),
  and 3.5 (`sec:Micro-model-var-timecon`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

/-! ### 1. Non-Bang-Bang Counterexample Under No Regularisation (Section 3.1 Remark) -/

/-- Symmetric two-cluster opinion profile on `2 m + 1` agents: agent `0` holds `x_d`, agents
`1, …, m` hold `x_d + ε`, and agents `m + 1, …, 2 m` hold `x_d - ε` (Section 3.1 remark). -/
def twoClusterState (m : ℕ) (xd ε : ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  if i = 0 then xd else if i.val ≤ m then xd + ε else xd - ε

lemma twoClusterState_def (m : ℕ) (xd ε : ℝ) (i : Fin (2 * m + 1)) :
    twoClusterState m xd ε i =
      if i = 0 then xd else if i.val ≤ m then xd + ε else xd - ε :=
  rfl

/-- Exact cardinalities and membership of the two symmetric truth-teller clusters in
`twoClusterState` for `ε ≠ 0`. -/
theorem twoClusterState_spec (m : ℕ) (xd : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter
        (fun j ↦ twoClusterState m xd ε j = xd + ε)).card = m ∧
      ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter
        (fun j ↦ twoClusterState m xd ε j = xd - ε)).card = m ∧
      ∀ j ∈ Finset.univ.erase (0 : Fin (2 * m + 1)),
        twoClusterState m xd ε j = xd + ε ∨ twoClusterState m xd ε j = xd - ε := by
  let S := Finset.univ.erase (0 : Fin (2 * m + 1))
  have hpm : xd + ε ≠ xd - ε := fun h ↦ hε (by linarith)
  have hmem : ∀ j ∈ S, twoClusterState m xd ε j = xd + ε ∨ twoClusterState m xd ε j = xd - ε := by
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    rw [twoClusterState_def]; split_ifs with h0 hle
    · exact False.elim (hj0 h0)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcard_plus : (S.filter (fun j ↦ twoClusterState m xd ε j = xd + ε)).card = m := by
    refine Eq.trans ?_ (Fintype.card_fin m)
    refine (Finset.card_bij (fun (k : Fin m) _ ↦ (⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by
        intro h0; have := congrArg Fin.val h0; simp at this, Finset.mem_univ _⟩, ?_⟩)
      (fun a _ b _ hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      (fun j hj ↦ ?_)).symm
    · rw [twoClusterState_def, ite_eq_right_iff.mpr (fun h0 ↦ by
        have := congrArg Fin.val h0; simp at this),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp; omega)))]
    · obtain ⟨hjS, hval⟩ := Finset.mem_filter.mp hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hjS).1
      have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj0)
      have hjle : j.val ≤ m := by
        by_contra hgt
        rw [twoClusterState_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hj0 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))] at hval
        exact hpm hval.symm
      exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hcard_minus : (S.filter (fun j ↦ twoClusterState m xd ε j = xd - ε)).card = m := by
    refine Eq.trans ?_ (Fintype.card_fin m)
    refine (Finset.card_bij (fun (k : Fin m) _ ↦ (⟨k.val + m + 1, by omega⟩ : Fin (2 * m + 1)))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by
        intro h0; have := congrArg Fin.val h0; simp at this, Finset.mem_univ _⟩, ?_⟩)
      (fun a _ b _ hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      (fun j hj ↦ ?_)).symm
    · rw [twoClusterState_def, ite_eq_right_iff.mpr (fun h0 ↦ by
        have := congrArg Fin.val h0; simp at this),
        ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)]
    · obtain ⟨hjS, hval⟩ := Finset.mem_filter.mp hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hjS).1
      have hjgt : ¬ j.val ≤ m := fun hle ↦ by
        rw [twoClusterState_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hj0 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))] at hval
        exact hpm hval
      exact ⟨⟨j.val - (m + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  exact ⟨hcard_plus, hcard_minus, hmem⟩

private lemma twoCluster_peer_sum {m : ℕ} {xd ε : ℝ} {x : Fin (2 * m + 1) → ℝ} (hε : ε ≠ 0)
    (hplus : ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter (fun j ↦ x j = xd + ε)).card = m)
    (hminus : ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter (fun j ↦ x j = xd - ε)).card = m)
    (hmem : ∀ j ∈ Finset.univ.erase (0 : Fin (2 * m + 1)), x j = xd + ε ∨ x j = xd - ε) :
    (∑ j ∈ Finset.univ.erase (0 : Fin (2 * m + 1)), (x j - (xd + ε)) = -2 * (m : ℝ) * ε) ∧
      (∑ j ∈ Finset.univ.erase (0 : Fin (2 * m + 1)), (x j - (xd - ε)) = 2 * (m : ℝ) * ε) := by
  let S := Finset.univ.erase (0 : Fin (2 * m + 1))
  let Sp := S.filter (fun j ↦ x j = xd + ε)
  let Sm := S.filter (fun j ↦ x j = xd - ε)
  have hpm : xd + ε ≠ xd - ε := fun h ↦ hε (by linarith)
  have hdisj : Disjoint Sp Sm := by
    rw [Finset.disjoint_filter]; exact fun j _ h1 h2 ↦ hpm (h1.symm.trans h2)
  have hunion : Sp ∪ Sm = S := by
    ext j; simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj, fun hj ↦
      (hmem j hj).elim (fun h1 ↦ Or.inl ⟨hj, h1⟩) (fun h2 ↦ Or.inr ⟨hj, h2⟩)⟩
  have hsum_x : ∑ j ∈ S, x j = 2 * (m : ℝ) * xd := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
      nsmul_eq_mul, hplus, Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
      Finset.sum_const, nsmul_eq_mul, hminus]; ring
  have hScard : (S.card : ℝ) = 2 * (m : ℝ) := by
    have hc : S.card = 2 * m := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (2 * m + 1)))]
    rw [hc, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;>
    · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hScard, hsum_x]; ring

private lemma twoCluster_linear_solve {dt Nreal xd δ p yi : ℝ}
    (hN : Nreal ≠ 0) (hdt : dt ≠ 0) (hp : p ≠ 0) :
    xd + δ + (dt / Nreal) * p * (yi - xd - Nreal * δ) = xd ↔
      yi = xd - Nreal * δ * (1 / (dt * p) - 1) := by
  constructor
  · intro h
    have h1 : (dt / Nreal) * p * (yi - xd - Nreal * δ) = -δ := by linarith
    have h2 : yi - xd - Nreal * δ = -Nreal * δ / (dt * p) := by
      calc
        yi - xd - Nreal * δ
          = (Nreal / (dt * p)) * ((dt / Nreal) * p * (yi - xd - Nreal * δ)) := by
            field_simp [hN, hdt, hp]
        _ = (Nreal / (dt * p)) * (-δ) := by rw [h1]
        _ = -Nreal * δ / (dt * p) := by ring
    linarith [show xd + Nreal * δ + (-Nreal * δ / (dt * p)) =
      xd - Nreal * δ * (1 / (dt * p) - 1) by ring]
  · intro h; rw [h]; field_simp [hN, hdt, hp]; ring

/-- Exact formula for the one-step target lie `x_i^{n+1} = x_d` for an agent in the `x_d + ε`
cluster (`P(x, ·) = 1 - x^2`, Section 3.1 remark). -/
theorem liarEulerStep_twoCluster_plus_iff {m : ℕ} {dt xd ε : ℝ}
    {x y : Fin (2 * m + 1) → ℝ} {i : Fin (2 * m + 1)}
    (hi : i ∈ Finset.univ.erase 0) (hxi : x i = xd + ε) (hε : ε ≠ 0)
    (hplus : ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter (fun j ↦ x j = xd + ε)).card = m)
    (hminus : ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter (fun j ↦ x j = xd - ε)).card = m)
    (hmem : ∀ j ∈ Finset.univ.erase (0 : Fin (2 * m + 1)), x j = xd + ε ∨ x j = xd - ε)
    (hdt : dt ≠ 0) (hP : (fun u _ ↦ 1 - u ^ 2) (xd + ε) (xd + ε) ≠ 0) :
    liarEulerStep (fun u _ ↦ 1 - u ^ 2) dt x y i = xd ↔
      y i = xd - ((2 * m + 1 : ℕ) : ℝ) * ε *
        (1 / (dt * (fun u _ ↦ 1 - u ^ 2) (xd + ε) (xd + ε)) - 1) := by
  let P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hN : (((2 * m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpeer := (twoCluster_peer_sum hε hplus hminus hmem).1
  have hstep :
      liarEulerStep P dt x y i =
        xd + ε + (dt / ((2 * m + 1 : ℕ) : ℝ)) * P (xd + ε) (xd + ε) *
          (y i - xd - ((2 * m + 1 : ℕ) : ℝ) * ε) := by
    rw [liarEulerStep_of_ne_zero P dt x y hi0, hxi, ← Finset.mul_sum, hpeer]
    push_cast; ring
  rw [hstep]
  exact twoCluster_linear_solve hN hdt hP

/-- Exact formula for the one-step target lie `x_i^{n+1} = x_d` for an agent in the `x_d - ε`
cluster (`P(x, ·) = 1 - x^2`, Section 3.1 remark). -/
theorem liarEulerStep_twoCluster_minus_iff {m : ℕ} {dt xd ε : ℝ}
    {x y : Fin (2 * m + 1) → ℝ} {i : Fin (2 * m + 1)}
    (hi : i ∈ Finset.univ.erase 0) (hxi : x i = xd - ε) (hε : ε ≠ 0)
    (hplus : ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter (fun j ↦ x j = xd + ε)).card = m)
    (hminus : ((Finset.univ.erase (0 : Fin (2 * m + 1))).filter (fun j ↦ x j = xd - ε)).card = m)
    (hmem : ∀ j ∈ Finset.univ.erase (0 : Fin (2 * m + 1)), x j = xd + ε ∨ x j = xd - ε)
    (hdt : dt ≠ 0) (hP : (fun u _ ↦ 1 - u ^ 2) (xd - ε) (xd - ε) ≠ 0) :
    liarEulerStep (fun u _ ↦ 1 - u ^ 2) dt x y i = xd ↔
      y i = xd + ((2 * m + 1 : ℕ) : ℝ) * ε *
        (1 / (dt * (fun u _ ↦ 1 - u ^ 2) (xd - ε) (xd - ε)) - 1) := by
  let P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hN : (((2 * m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpeer := (twoCluster_peer_sum hε hplus hminus hmem).2
  have hstep :
      liarEulerStep P dt x y i =
        xd + (-ε) + (dt / ((2 * m + 1 : ℕ) : ℝ)) * P (xd - ε) (xd - ε) *
          (y i - xd - ((2 * m + 1 : ℕ) : ℝ) * (-ε)) := by
    rw [liarEulerStep_of_ne_zero P dt x y hi0, hxi, ← Finset.mul_sum, hpeer]
    push_cast; ring
  rw [hstep, twoCluster_linear_solve hN hdt hP]
  constructor <;> intro h <;> linarith [show xd - ((2 * m + 1 : ℕ) : ℝ) * (-ε) *
    (1 / (dt * P (xd - ε) (xd - ε)) - 1) = xd + ((2 * m + 1 : ℕ) : ℝ) * ε *
      (1 / (dt * P (xd - ε) (xd - ε)) - 1) by ring]

private lemma nonBangBang_shift_lt {dt mLow Nreal δ p ε : ℝ}
    (hdt : 0 < dt) (hmLow : 0 < mLow) (hp_lo : mLow ≤ p) (hp_hi : p ≤ 1)
    (hNpos : 0 < Nreal) (hε0 : 0 < ε)
    (hε_bound : ε < δ / (Nreal * (|1 / dt - 1| + |1 / (dt * mLow) - 1| + 1))) :
    |Nreal * ε * (1 / (dt * p) - 1)| < δ := by
  have hp_pos : 0 < p := lt_of_lt_of_le hmLow hp_lo
  have h1 := one_div_le_one_div_of_le (mul_pos hdt hp_pos) (by nlinarith : dt * p ≤ dt)
  have h2 := one_div_le_one_div_of_le (mul_pos hdt hmLow) (by nlinarith : dt * mLow ≤ dt * p)
  have habs : |1 / (dt * p) - 1| ≤ |1 / dt - 1| + |1 / (dt * mLow) - 1| + 1 := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (1 / dt - 1), abs_nonneg (1 / (dt * mLow) - 1)],
      by linarith [le_abs_self (1 / (dt * mLow) - 1), abs_nonneg (1 / dt - 1)]⟩
  have hc_pos : 0 < |1 / dt - 1| + |1 / (dt * mLow) - 1| + 1 := by positivity
  have hlt1 : ε * (Nreal * (|1 / dt - 1| + |1 / (dt * mLow) - 1| + 1)) < δ :=
    (lt_div_iff₀ (mul_pos hNpos hc_pos)).mp hε_bound
  rw [abs_mul, abs_mul, abs_of_pos hNpos, abs_of_pos hε0]
  nlinarith [mul_pos hNpos hε0]

private lemma exists_eps_dtP_ne_one {dt : ℝ} (hdt : 0 < dt) (xd : ℝ) :
    ∃ ε₂ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      dt * (1 - (xd + ε) ^ 2) ≠ 1 ∧ dt * (1 - (xd - ε) ^ 2) ≠ 1 := by
  by_cases h1 : dt * (1 - xd ^ 2) = 1
  · by_cases h2 : xd = 0
    · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
      subst h2; constructor <;> intro heq <;> nlinarith [hdt.ne']
    · refine ⟨|xd|, abs_pos.mpr h2, fun ε hε0 hεlt ↦ ?_⟩
      constructor
      · intro heq
        have hsq : (xd + ε) ^ 2 = xd ^ 2 := by nlinarith [hdt.ne']
        have hsum0 : 2 * xd + ε = 0 :=
          (mul_eq_zero.mp (by nlinarith : ε * (2 * xd + ε) = 0)).resolve_left hε0.ne'
        rcases lt_trichotomy xd 0 with hneg | rfl | hpos
        · rw [abs_of_neg hneg] at hεlt; linarith
        · exact h2 rfl
        · linarith
      · intro heq
        have hsq : (xd - ε) ^ 2 = xd ^ 2 := by nlinarith [hdt.ne']
        have hdiff0 : ε - 2 * xd = 0 :=
          (mul_eq_zero.mp (by nlinarith : ε * (ε - 2 * xd) = 0)).resolve_left hε0.ne'
        rcases lt_trichotomy xd 0 with hneg | rfl | hpos
        · linarith
        · exact h2 rfl
        · rw [abs_of_pos hpos] at hεlt; linarith
  · have heta : 0 < |dt * (1 - xd ^ 2) - 1| := abs_pos.mpr (sub_ne_zero.mpr h1)
    have hdenom_pos : 0 < 2 * dt * (2 * |xd| + 1) := by positivity
    refine ⟨min 1 (|dt * (1 - xd ^ 2) - 1| / (2 * dt * (2 * |xd| + 1))),
      lt_min zero_lt_one (div_pos heta hdenom_pos), fun ε hε0 hεlt ↦ ?_⟩
    have hε_lt1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_left _ _)
    have hε_eta : ε < |dt * (1 - xd ^ 2) - 1| / (2 * dt * (2 * |xd| + 1)) :=
      lt_of_lt_of_le hεlt (min_le_right _ _)
    have h_close :
        ∀ s : ℝ, s = 1 ∨ s = -1 →
          |dt * (1 - (xd + s * ε) ^ 2) - dt * (1 - xd ^ 2)| < |dt * (1 - xd ^ 2) - 1| := by
      intro s hs
      have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hdiff :
          dt * (1 - (xd + s * ε) ^ 2) - dt * (1 - xd ^ 2) =
            -(dt * s * ε * (2 * xd + s * ε)) := by ring
      rw [hdiff, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hdt, habs_s, mul_one,
        abs_of_pos hε0]
      have htri : |2 * xd + s * ε| ≤ 2 * |xd| + 1 := by
        have := abs_add_le (2 * xd) (s * ε)
        rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_pos hε0] at this
        norm_num at this; linarith
      have hmul_lt := (lt_div_iff₀ hdenom_pos).mp hε_eta
      nlinarith [mul_nonneg hdt.le hε0.le]
    constructor
    · intro heq; have hc := h_close 1 (Or.inl rfl); rw [one_mul, heq, abs_sub_comm] at hc
      exact lt_irrefl _ hc
    · intro heq; have hc := h_close (-1) (Or.inr rfl)
      rw [show xd + (-1) * ε = xd - ε by ring, heq, abs_sub_comm] at hc; exact lt_irrefl _ hc

/-- For sufficiently small `ε > 0`, both optimal one-step lies `y_plus` and `y_minus` lie strictly
inside `(-1, 1)` (`opinionInterval`) and are distinct from `-1`, `1`, and `x_d`, proving the
existence of non-bang-bang controls under no regularisation (Section 3.1 remark). -/
theorem exists_nonBangBang_twoCluster (m : ℕ) {xd dt : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hdt : 0 < dt) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
      let yPlus := xd - ((2 * m + 1 : ℕ) : ℝ) * ε * (1 / (dt * P (xd + ε) (xd + ε)) - 1)
      let yMinus := xd + ((2 * m + 1 : ℕ) : ℝ) * ε * (1 / (dt * P (xd - ε) (xd - ε)) - 1)
      0 < P (xd + ε) (xd + ε) ∧ 0 < P (xd - ε) (xd - ε) ∧
        yPlus ∈ Set.Ioo (-1 : ℝ) 1 ∧ yPlus ∈ opinionInterval ∧
        yMinus ∈ Set.Ioo (-1 : ℝ) 1 ∧ yMinus ∈ opinionInterval ∧
        yPlus ≠ -1 ∧ yPlus ≠ 1 ∧ yPlus ≠ xd ∧
        yMinus ≠ -1 ∧ yMinus ≠ 1 ∧ yMinus ≠ xd := by
  have hxd_lo : -1 < xd := hxd.1
  have hxd_hi : xd < 1 := hxd.2
  have hδ : 0 < min (1 - xd) (xd + 1) / 2 :=
    div_pos (lt_min (sub_pos.mpr hxd_hi) (by linarith)) (by norm_num)
  have hδ_hi : xd + min (1 - xd) (xd + 1) / 2 < 1 := by
    have := div_le_div_of_nonneg_right (min_le_left (1 - xd) (xd + 1)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hδ_lo : -1 < xd - min (1 - xd) (xd + 1) / 2 := by
    have := div_le_div_of_nonneg_right (min_le_right (1 - xd) (xd + 1)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hmLow : 0 < min (1 - (xd + min (1 - xd) (xd + 1) / 2) ^ 2)
      (1 - (xd - min (1 - xd) (xd + 1) / 2) ^ 2) := lt_min (by nlinarith) (by nlinarith)
  have hNpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rcases exists_eps_dtP_ne_one hdt xd with ⟨ε₂, hε₂, hε₂_prop⟩
  refine ⟨min (min (min (1 - xd) (xd + 1) / 2)
    ((min (1 - xd) (xd + 1) / 2) / (((2 * m + 1 : ℕ) : ℝ) *
      (|1 / dt - 1| + |1 / (dt * min (1 - (xd + min (1 - xd) (xd + 1) / 2) ^ 2)
        (1 - (xd - min (1 - xd) (xd + 1) / 2) ^ 2)) - 1| + 1)))) ε₂, ?_, ?_⟩
  · have hc_pos : 0 < |1 / dt - 1| + |1 / (dt * min (1 - (xd + min (1 - xd) (xd + 1) / 2) ^ 2)
        (1 - (xd - min (1 - xd) (xd + 1) / 2) ^ 2)) - 1| + 1 := by positivity
    exact lt_min (lt_min hδ (div_pos hδ (mul_pos hNpos hc_pos))) hε₂
  · intro ε hε0 hεlt
    have hε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
    have hε_δ : ε < min (1 - xd) (xd + 1) / 2 := lt_of_lt_of_le hε₁ (min_le_left _ _)
    have h_sq_bound : ∀ t : ℝ,
        xd - min (1 - xd) (xd + 1) / 2 ≤ t → t ≤ xd + min (1 - xd) (xd + 1) / 2 →
          min (1 - (xd + min (1 - xd) (xd + 1) / 2) ^ 2)
            (1 - (xd - min (1 - xd) (xd + 1) / 2) ^ 2) ≤ 1 - t ^ 2 := by
      intro t ht_lo ht_hi
      rcases le_or_gt 0 t with ht0 | ht0
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    have hPp_lo := h_sq_bound (xd + ε) (by linarith) (by linarith)
    have hPm_lo := h_sq_bound (xd - ε) (by linarith) (by linarith)
    have h_shift_plus := nonBangBang_shift_lt hdt hmLow hPp_lo
      (by nlinarith [sq_nonneg (xd + ε)]) hNpos hε0 (lt_of_lt_of_le hε₁ (min_le_right _ _))
    have h_shift_minus := nonBangBang_shift_lt hdt hmLow hPm_lo
      (by nlinarith [sq_nonneg (xd - ε)]) hNpos hε0 (lt_of_lt_of_le hε₁ (min_le_right _ _))
    have h_dtP_ne_one := hε₂_prop ε hε0 (lt_of_lt_of_le hεlt (min_le_right _ _))
    have hne : ∀ s : ℝ, (s = 1 ∨ s = -1) → dt * (1 - (xd + s * ε) ^ 2) ≠ 1 →
        xd - s * (((2 * m + 1 : ℕ) : ℝ) * ε *
          (1 / (dt * (1 - (xd + s * ε) ^ 2)) - 1)) ≠ xd := by
      intro s hs1 hs heq
      have hs0 : s ≠ 0 := by rcases hs1 with rfl | rfl <;> norm_num
      have hsub0 : s * (((2 * m + 1 : ℕ) : ℝ) * ε *
          (1 / (dt * (1 - (xd + s * ε) ^ 2)) - 1)) = 0 := by linarith
      have hmul0 := (mul_eq_zero.mp hsub0).resolve_left hs0
      have hfac := (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hNpos.ne' hε0.ne')
      exact hs (by simpa using congrArg Inv.inv (sub_eq_zero.mp hfac))
    refine ⟨lt_of_lt_of_le hmLow hPp_lo, lt_of_lt_of_le hmLow hPm_lo,
      ⟨by linarith [(abs_lt.mp h_shift_plus).2], by linarith [(abs_lt.mp h_shift_plus).1]⟩,
      mem_opinionInterval.mpr
        ⟨by linarith [(abs_lt.mp h_shift_plus).2], by linarith [(abs_lt.mp h_shift_plus).1]⟩,
      ⟨by linarith [(abs_lt.mp h_shift_minus).1], by linarith [(abs_lt.mp h_shift_minus).2]⟩,
      mem_opinionInterval.mpr
        ⟨by linarith [(abs_lt.mp h_shift_minus).1], by linarith [(abs_lt.mp h_shift_minus).2]⟩,
      by linarith [(abs_lt.mp h_shift_plus).2], by linarith [(abs_lt.mp h_shift_plus).1],
      by simpa using hne 1 (Or.inl rfl) (by simpa using h_dtP_ne_one.1),
      by linarith [(abs_lt.mp h_shift_minus).1], by linarith [(abs_lt.mp h_shift_minus).2],
      by simpa [sub_eq_add_neg] using
        hne (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using h_dtP_ne_one.2)⟩

/-- Full profile existence of interior non-bang-bang one-step steering controls on the symmetric
two-cluster state `twoClusterState m xd ε` for `m ≥ 1` and sufficiently small `ε > 0`
(Section 3.1 remark). -/
theorem nonBangBang_twoCluster_full {m : ℕ} (hm : 1 ≤ m) {xd dt : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hdt : 0 < dt) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let x := twoClusterState m xd ε
      ∃ y : Fin (2 * m + 1) → ℝ,
        ∀ i ∈ Finset.univ.erase 0,
          y i ∈ Set.Ioo (-1 : ℝ) 1 ∧ projInterval (y i) = y i ∧
            y i ∉ ({-1, 1, xd} : Set ℝ) ∧
            liarEulerStep (fun u _ ↦ 1 - u ^ 2) dt x y i = xd := by
  have _ : (⟨1, by omega⟩ : Fin (2 * m + 1)) ∈ Finset.univ.erase 0 :=
    Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
  obtain ⟨ε₀, hε₀, hprop⟩ := exists_nonBangBang_twoCluster m hxd hdt
  refine ⟨ε₀, hε₀, fun ε hε0 hεlt ↦ ?_⟩
  let P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
  let yPlus := xd - ((2 * m + 1 : ℕ) : ℝ) * ε * (1 / (dt * P (xd + ε) (xd + ε)) - 1)
  let yMinus := xd + ((2 * m + 1 : ℕ) : ℝ) * ε * (1 / (dt * P (xd - ε) (xd - ε)) - 1)
  obtain ⟨hPp, hPm, hyP_oo, hyP_int, hyM_oo, hyM_int, hP1, hP2, hPd, hM1, hM2, hMd⟩ :=
    hprop ε hε0 hεlt
  obtain ⟨hplus, hminus, hmem⟩ := twoClusterState_spec m xd hε0.ne'
  refine ⟨fun i ↦ if i.val ≤ m then yPlus else yMinus, fun i hi ↦ ?_⟩
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  by_cases hle : i.val ≤ m
  · have hxi : twoClusterState m xd ε i = xd + ε := by
      rw [twoClusterState_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
    have hyi : (fun j : Fin (2 * m + 1) ↦ if j.val ≤ m then yPlus else yMinus) i = yPlus :=
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hyi]; exact hyP_oo
    · rw [hyi]; exact projInterval_of_mem hyP_int
    · rw [hyi]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hP1, hP2, hPd⟩
    · exact (liarEulerStep_twoCluster_plus_iff hi hxi hε0.ne' hplus hminus hmem hdt.ne'
        hPp.ne').mpr hyi
  · have hxi : twoClusterState m xd ε i = xd - ε := by
      rw [twoClusterState_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]
    have hyi : (fun j : Fin (2 * m + 1) ↦ if j.val ≤ m then yPlus else yMinus) i = yMinus :=
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hyi]; exact hyM_oo
    · rw [hyi]; exact projInterval_of_mem hyM_int
    · rw [hyi]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hM1, hM2, hMd⟩
    · exact (liarEulerStep_twoCluster_minus_iff hi hxi hε0.ne' hplus hminus hmem hdt.ne'
        hPm.ne').mpr hyi

/-! ### 2. Two-Particle Classic Regularisation and Half-Life Speedup (Section 3.2) -/

/-- Closed-form two-particle update map under classic regularisation (Section 3.2). -/
def twoParticleClassicStep (dt N ν xd x : ℝ) : ℝ :=
  ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) * (x - xd) + xd

lemma twoParticleClassicStep_def (dt N ν xd x : ℝ) :
    twoParticleClassicStep dt N ν xd x =
      ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) * (x - xd) + xd :=
  rfl

@[simp]
lemma twoParticleClassicStep_apply (dt N ν xd x : ℝ) :
    twoParticleClassicStep dt N ν xd x =
      ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) * (x - xd) + xd :=
  rfl

/-- Equivalence between the coupled two-particle discrete system and `twoParticleClassicStep`
(Section 3.2). -/
theorem twoParticleClassicStep_coupled_iff {dt N ν xd x x' y : ℝ}
    (hN : N ≠ 0) (hν : ν ≠ 0) (hdenom : 1 + dt ^ 2 / (ν * N ^ 2) ≠ 0) :
    (x' = x + (dt / N) * (y - x) ∧ y = xd - (dt / (ν * N)) * (x' - xd)) ↔
      (x' = twoParticleClassicStep dt N ν xd x ∧ y = xd - (dt / (ν * N)) * (x' - xd)) := by
  have hdenom2 : ν * N ^ 2 + dt ^ 2 ≠ 0 := by
    intro h0
    have h1 : 1 + dt ^ 2 / (ν * N ^ 2) = (ν * N ^ 2 + dt ^ 2) / (ν * N ^ 2) := by
      field_simp [hN, hν]
    rw [h1, h0, zero_div] at hdenom
    exact hdenom rfl
  have hdenom2' : N ^ 2 * ν + dt ^ 2 ≠ 0 := by rwa [mul_comm]
  constructor
  · rintro ⟨hx', hy⟩
    refine ⟨?_, hy⟩
    have hlin : (1 + dt ^ 2 / (ν * N ^ 2)) * (x' - xd) = (1 - dt / N) * (x - xd) := by
      have h1 : x' - xd = (1 - dt / N) * (x - xd) - (dt ^ 2 / (ν * N ^ 2)) * (x' - xd) := by
        conv_lhs => rw [hx', hy]
        field_simp [hN, hν]; ring
      linarith
    have hx'sub : x' - xd = ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) * (x - xd) := by
      calc
        x' - xd = ((1 + dt ^ 2 / (ν * N ^ 2)) * (x' - xd)) / (1 + dt ^ 2 / (ν * N ^ 2)) := by
          field_simp [hN, hν, hdenom2]
        _ = ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) * (x - xd) := by rw [hlin]; ring
    rw [twoParticleClassicStep_apply]; linarith
  · rintro ⟨hx', hy⟩
    refine ⟨?_, hy⟩
    rw [hy, hx', twoParticleClassicStep_apply]; field_simp [hN, hν, hdenom2']; ring

/-- Closed-form `n`-step solution for the two-particle classic regularisation limit
(Section 3.2). -/
theorem twoParticleClassicStep_iterate (dt N ν xd x₀ : ℝ) (n : ℕ) :
    Nat.iterate (twoParticleClassicStep dt N ν xd) n x₀ =
      xd * (1 - ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) ^ n) +
        ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) ^ n * x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, twoParticleClassicStep_apply, pow_succ]; ring

/-- Half-life `t_*` of convergence toward `x_d` in the two-particle classic regularisation
model (Section 3.2). -/
def halfLifeLying (dt N ν : ℝ) : ℝ :=
  -dt * Real.log 2 / (Real.log (1 - dt / N) - Real.log (1 + dt ^ 2 / (ν * N ^ 2)))

lemma halfLifeLying_def (dt N ν : ℝ) :
    halfLifeLying dt N ν =
      -dt * Real.log 2 / (Real.log (1 - dt / N) - Real.log (1 + dt ^ 2 / (ν * N ^ 2))) :=
  rfl

/-- Half-life `\tilde{t}_*` when the liar only tells the truth (`ν → ∞`, Section 3.2). -/
def halfLifeTruth (dt N : ℝ) : ℝ :=
  -dt * Real.log 2 / Real.log (1 - dt / N)

lemma halfLifeTruth_def (dt N : ℝ) :
    halfLifeTruth dt N = -dt * Real.log 2 / Real.log (1 - dt / N) :=
  rfl

private lemma div_lt_div_of_neg_of_neg {a b c : ℝ} (hc : c < 0) (ha : a < 0) (hb : b < 0) :
    c / a < c / b ↔ a < b := by
  rw [div_lt_iff_of_neg ha, div_mul_eq_mul_div, div_lt_iff_of_neg hb]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma div_le_div_of_neg_of_neg {a b c : ℝ} (hc : c < 0) (ha : a < 0) (hb : b < 0) :
    c / a ≤ c / b ↔ a ≤ b := by
  rw [div_le_iff_of_neg ha, div_mul_eq_mul_div, div_le_iff_of_neg hb]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma halfLife_aux_bounds {dt N ν : ℝ} (hdt : 0 < dt) (hdtN : dt < N) (hν : 0 < ν) :
    0 < 1 - dt / N ∧ 1 - dt / N < 1 ∧ 1 < 1 + dt ^ 2 / (ν * N ^ 2) ∧
      Real.log (1 - dt / N) < 0 ∧ 0 < Real.log (1 + dt ^ 2 / (ν * N ^ 2)) ∧
      -dt * Real.log 2 < 0 := by
  have hN : 0 < N := lt_trans hdt hdtN
  have ha_pos : 0 < 1 - dt / N := sub_pos.mpr ((div_lt_one hN).mpr hdtN)
  have ha_lt1 : 1 - dt / N < 1 := sub_lt_self 1 (div_pos hdt hN)
  have hb_gt1 : 1 < 1 + dt ^ 2 / (ν * N ^ 2) :=
    lt_add_of_pos_right 1 (div_pos (sq_pos_of_pos hdt) (mul_pos hν (sq_pos_of_pos hN)))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨ha_pos, ha_lt1, hb_gt1, Real.log_neg ha_pos ha_lt1, Real.log_pos hb_gt1, by nlinarith⟩

/-- Positivity of `halfLifeLying` for `0 < Δt < N` and `ν > 0` (Section 3.2). -/
theorem halfLifeLying_pos {dt N ν : ℝ} (hdt : 0 < dt) (hdtN : dt < N) (hν : 0 < ν) :
    0 < halfLifeLying dt N ν := by
  rcases halfLife_aux_bounds hdt hdtN hν with ⟨_, _, _, hlog_a, hlog_b, hnum⟩
  rw [halfLifeLying_def]; exact div_pos_of_neg_of_neg hnum (by linarith)

/-- Positivity of `halfLifeTruth` for `0 < Δt < N` (Section 3.2). -/
theorem halfLifeTruth_pos {dt N : ℝ} (hdt : 0 < dt) (hdtN : dt < N) :
    0 < halfLifeTruth dt N := by
  rcases halfLife_aux_bounds hdt hdtN zero_lt_one with ⟨_, _, _, hlog_a, _, hnum⟩
  rw [halfLifeTruth_def]; exact div_pos_of_neg_of_neg hnum hlog_a

/-- Lying strictly accelerates convergence (`t_* < \tilde{t}_*`) for all `ν > 0` (Section 3.2). -/
theorem halfLifeLying_lt_halfLifeTruth {dt N ν : ℝ} (hdt : 0 < dt) (hdtN : dt < N) (hν : 0 < ν) :
    halfLifeLying dt N ν < halfLifeTruth dt N := by
  rcases halfLife_aux_bounds hdt hdtN hν with ⟨_, _, _, hlog_a, hlog_b, hnum⟩
  rw [halfLifeLying_def, halfLifeTruth_def, div_lt_div_of_neg_of_neg hnum (by linarith) hlog_a]
  linarith

/-- Necessary and sufficient upper bound on `ν` to reduce the convergence half-life by at least
a factor `k > 1` (Section 3.2). -/
theorem halfLifeLying_le_div_iff {dt N ν k : ℝ} (hdt : 0 < dt) (hdtN : dt < N)
    (hν : 0 < ν) (hk : 1 < k) :
    halfLifeLying dt N ν ≤ halfLifeTruth dt N / k ↔
      ν ≤ (dt ^ 2 / N ^ 2) * (1 / ((1 - dt / N) ^ (1 - k) - 1)) := by
  rcases halfLife_aux_bounds hdt hdtN hν with ⟨ha_pos, ha_lt1, hb_gt1, hlog_a, hlog_b, hnum⟩
  have hk0 : 0 < k := lt_trans zero_lt_one hk
  have hb_pos : 0 < 1 + dt ^ 2 / (ν * N ^ 2) := lt_trans zero_lt_one hb_gt1
  have hrpow_gt1 : 1 < (1 - dt / N) ^ (1 - k) := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt ha_pos ha_lt1 (by linarith : 1 - k < 0)
  have hrpow_sub_pos : 0 < (1 - dt / N) ^ (1 - k) - 1 := sub_pos.mpr hrpow_gt1
  rw [halfLifeLying_def, halfLifeTruth_def, div_div,
    div_le_div_of_neg_of_neg hnum (by linarith) (mul_neg_of_neg_of_pos hlog_a hk0)]
  have hstep2 :
      Real.log (1 - dt / N) - Real.log (1 + dt ^ 2 / (ν * N ^ 2)) ≤ Real.log (1 - dt / N) * k ↔
        (1 - k) * Real.log (1 - dt / N) ≤ Real.log (1 + dt ^ 2 / (ν * N ^ 2)) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hstep3 :
      (1 - k) * Real.log (1 - dt / N) ≤ Real.log (1 + dt ^ 2 / (ν * N ^ 2)) ↔
        (1 - dt / N) ^ (1 - k) - 1 ≤ dt ^ 2 / (ν * N ^ 2) := by
    rw [← Real.exp_le_exp, Real.exp_log hb_pos, Real.rpow_def_of_pos ha_pos, mul_comm]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep2, hstep3, show dt ^ 2 / (ν * N ^ 2) = (dt ^ 2 / N ^ 2) / ν by ring,
    le_div_iff₀ hν, ← le_div_iff₀' hrpow_sub_pos, div_eq_mul_one_div]

/-- Exact half-decay exponent identity for `halfLifeLying` (Section 3.2). -/
theorem rpow_halfLifeLying_div_dt {dt N ν : ℝ} (hdt : 0 < dt) (hdtN : dt < N) (hν : 0 < ν) :
    ((1 - dt / N) / (1 + dt ^ 2 / (ν * N ^ 2))) ^ (halfLifeLying dt N ν / dt) = 1 / 2 := by
  rcases halfLife_aux_bounds hdt hdtN hν with ⟨ha_pos, _, hb_gt1, hlog_a, hlog_b, _⟩
  have hb_pos : 0 < 1 + dt ^ 2 / (ν * N ^ 2) := lt_trans zero_lt_one hb_gt1
  have hden_ne : Real.log (1 - dt / N) - Real.log (1 + dt ^ 2 / (ν * N ^ 2)) ≠ 0 := by linarith
  rw [Real.rpow_def_of_pos (div_pos ha_pos hb_pos), Real.log_div ha_pos.ne' hb_pos.ne',
    halfLifeLying_def]
  have hdiv :
      (-dt * Real.log 2 / (Real.log (1 - dt / N) - Real.log (1 + dt ^ 2 / (ν * N ^ 2)))) / dt =
        -Real.log 2 / (Real.log (1 - dt / N) - Real.log (1 + dt ^ 2 / (ν * N ^ 2))) := by
    rw [div_div, mul_comm _ dt, ← div_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hdt.ne',
      neg_div]
  rw [hdiv, mul_div_cancel₀ _ hden_ne, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    one_div]

/-- Exact half-decay exponent identity for `halfLifeTruth` (Section 3.2). -/
theorem rpow_halfLifeTruth_div_dt {dt N : ℝ} (hdt : 0 < dt) (hdtN : dt < N) :
    (1 - dt / N) ^ (halfLifeTruth dt N / dt) = 1 / 2 := by
  rcases halfLife_aux_bounds hdt hdtN zero_lt_one with ⟨ha_pos, _, _, hlog_a, _, _⟩
  rw [Real.rpow_def_of_pos ha_pos, halfLifeTruth_def]
  have hdiv : (-dt * Real.log 2 / Real.log (1 - dt / N)) / dt =
      -Real.log 2 / Real.log (1 - dt / N) := by
    rw [div_div, mul_comm _ dt, ← div_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hdt.ne',
      neg_div]
  rw [hdiv, mul_div_cancel₀ _ hlog_a.ne, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    one_div]

/-- As `ν → ∞`, `halfLifeLying dt N ν` converges to the truth-telling half-life `halfLifeTruth dt N`
(Section 3.2). -/
theorem tendsto_halfLifeLying_atTop {dt N : ℝ} (hdt : 0 < dt) (hdtN : dt < N) :
    Filter.Tendsto (halfLifeLying dt N) Filter.atTop (nhds (halfLifeTruth dt N)) := by
  rcases halfLife_aux_bounds hdt hdtN zero_lt_one with ⟨_, _, _, hlog_a, _, _⟩
  have hb_tendsto :
      Filter.Tendsto (fun ν : ℝ ↦ 1 + dt ^ 2 / (ν * N ^ 2)) Filter.atTop (nhds 1) := by
    rw [show (fun ν : ℝ ↦ 1 + dt ^ 2 / (ν * N ^ 2)) =
      fun ν : ℝ ↦ 1 + (dt ^ 2 / N ^ 2) / ν by ext ν; ring]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := dt ^ 2 / N ^ 2)).div_atTop Filter.tendsto_id)
  have hlogb_tendsto :
      Filter.Tendsto (fun ν : ℝ ↦ Real.log (1 + dt ^ 2 / (ν * N ^ 2))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hb_tendsto
  have hden_tendsto :
      Filter.Tendsto
        (fun ν : ℝ ↦ Real.log (1 - dt / N) - Real.log (1 + dt ^ 2 / (ν * N ^ 2)))
        Filter.atTop (nhds (Real.log (1 - dt / N))) := by
    simpa using tendsto_const_nhds.sub hlogb_tendsto
  exact tendsto_const_nhds.div hden_tendsto hlog_a.ne

/-! ### 3. Two-Particle Time-Consistent Control and Oscillatory Criterion (Section 3.4) -/

/-- Second-order linear recurrence satisfied by the truth-teller opinion `x_n` in the two-particle
time-consistent control limit (`eqn:discrete-dyn-timecon`, Section 3.4). -/
theorem twoParticleTimeConsistent_recurrence {dt N ν : ℝ} {x y : ℕ → ℝ}
    (hN : N ≠ 0) (hν : ν ≠ 0)
    (hx : ∀ n : ℕ, x (n + 1) = x n + (dt / N) * (y n - x n))
    (hy : ∀ n : ℕ, 1 ≤ n → y n = y (n - 1) - (dt ^ 3 / (ν * N)) * x (n + 1)) (n : ℕ) :
    (1 + dt ^ 4 / (ν * N ^ 2)) * x (n + 2) - (2 - dt / N) * x (n + 1) +
      (1 - dt / N) * x n = 0 := by
  have hx0 := hx n
  have hx1 := hx (n + 1)
  have hy1 := hy (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hy1
  have hyn : (dt / N) * y n = x (n + 1) - (1 - dt / N) * x n := by linarith
  have hx2 :
      x (n + 2) =
        (1 - dt / N) * x (n + 1) + (dt / N) * y n - (dt ^ 4 / (ν * N ^ 2)) * x (n + 2) := by
    conv_lhs => rw [hx1, hy1]
    field_simp [hN, hν]; ring
  linarith

/-- Discriminant of the characteristic quadratic
`(1 + Δt^4/(ν N^2)) λ^2 - (2 - Δt/N) λ + (1 - Δt/N)` of the two-particle time-consistent
recurrence (Section 3.4). -/
def timeConsistentCharDiscriminant (dt N ν : ℝ) : ℝ :=
  (-(2 - dt / N)) ^ 2 - 4 * (1 + dt ^ 4 / (ν * N ^ 2)) * (1 - dt / N)

lemma timeConsistentCharDiscriminant_def (dt N ν : ℝ) :
    timeConsistentCharDiscriminant dt N ν =
      (-(2 - dt / N)) ^ 2 - 4 * (1 + dt ^ 4 / (ν * N ^ 2)) * (1 - dt / N) :=
  rfl

/-- Factorization of `timeConsistentCharDiscriminant` for `N ≠ 0` and `ν ≠ 0`. -/
theorem timeConsistentCharDiscriminant_eq {dt N ν : ℝ} (hN : N ≠ 0) (hν : ν ≠ 0) :
    timeConsistentCharDiscriminant dt N ν =
      (dt ^ 2 / (ν * N ^ 2)) * (ν - 4 * dt ^ 2 * (1 - dt / N)) := by
  rw [timeConsistentCharDiscriminant_def]
  field_simp [hN, hν]
  ring

/-- Oscillatory regime criterion `ν < 4 Δt^2 (1 - Δt/N)` for the two-particle time-consistent
control system (Section 3.4). -/
theorem timeConsistentCharDiscriminant_lt_zero_iff {dt N ν : ℝ}
    (hdt : 0 < dt) (hN : 0 < N) (hν : 0 < ν) :
    timeConsistentCharDiscriminant dt N ν < 0 ↔ ν < 4 * dt ^ 2 * (1 - dt / N) := by
  rw [timeConsistentCharDiscriminant_eq hN.ne' hν.ne']
  have hpos : 0 < dt ^ 2 / (ν * N ^ 2) :=
    div_pos (sq_pos_of_pos hdt) (mul_pos hν (sq_pos_of_pos hN))
  rw [mul_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨hneg, _⟩)
    · linarith
    · exact False.elim (lt_irrefl _ (lt_trans hpos hneg))
  · intro h
    exact Or.inl ⟨hpos, sub_neg.mpr h⟩

/-- Absence of real characteristic roots of `(1 + Δt^4/(ν N^2)) r^2 - (2 - Δt/N) r + (1 - Δt/N)`
is equivalent to `ν < 4 Δt^2 (1 - Δt/N)` (Section 3.4). -/
theorem twoParticleTimeConsistent_no_real_charRoots_iff {dt N ν : ℝ}
    (hdt : 0 < dt) (hN : 0 < N) (hν : 0 < ν) :
    (∀ r : ℝ, (1 + dt ^ 4 / (ν * N ^ 2)) * r ^ 2 - (2 - dt / N) * r + (1 - dt / N) ≠ 0) ↔
      ν < 4 * dt ^ 2 * (1 - dt / N) := by
  have ha_pos : 0 < 1 + dt ^ 4 / (ν * N ^ 2) := by positivity
  have hsq_id : ∀ r : ℝ,
      4 * (1 + dt ^ 4 / (ν * N ^ 2)) *
          ((1 + dt ^ 4 / (ν * N ^ 2)) * r ^ 2 - (2 - dt / N) * r + (1 - dt / N)) =
        (2 * (1 + dt ^ 4 / (ν * N ^ 2)) * r - (2 - dt / N)) ^ 2 -
          timeConsistentCharDiscriminant dt N ν := by
    intro r
    rw [timeConsistentCharDiscriminant_def]
    ring
  rw [← timeConsistentCharDiscriminant_lt_zero_iff hdt hN hν]
  constructor
  · intro hno
    by_contra hge
    push Not at hge
    let s := Real.sqrt (timeConsistentCharDiscriminant dt N ν)
    let r := ((2 - dt / N) + s) / (2 * (1 + dt ^ 4 / (ν * N ^ 2)))
    have hr_lin : 2 * (1 + dt ^ 4 / (ν * N ^ 2)) * r - (2 - dt / N) = s := by
      dsimp [r]
      field_simp [ha_pos.ne']
      ring
    have hq0 :
        4 * (1 + dt ^ 4 / (ν * N ^ 2)) *
          ((1 + dt ^ 4 / (ν * N ^ 2)) * r ^ 2 - (2 - dt / N) * r + (1 - dt / N)) = 0 := by
      rw [hsq_id r, hr_lin, Real.sq_sqrt hge, sub_self]
    exact hno r ((mul_eq_zero.mp hq0).resolve_left (by positivity))
  · intro hΔ r hr
    have hq0 := hsq_id r
    rw [hr, mul_zero] at hq0
    nlinarith [sq_nonneg (2 * (1 + dt ^ 4 / (ν * N ^ 2)) * r - (2 - dt / N))]

/-! ### 4. Consensus Fixed Point Under Variant Time-Consistent Control (Section 3.5) -/

/-- When all truth-telling agents share opinion `c` and the liar's previous apparent opinion was
`c`, the expected truth-teller drift `expectedLiarDrift` vanishes identically (Section 3.5). -/
theorem expectedLiarDrift_eq_zero_of_consensus {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    {xPrev yPrev : Fin N → ℝ} {c : ℝ} {i : Fin N}
    (hx : ∀ j ∈ Finset.univ.erase 0, xPrev j = c) (hy : yPrev i = c) :
    expectedLiarDrift P xPrev yPrev i = 0 := by
  rw [expectedLiarDrift_def]
  have hsum : ∑ j ∈ Finset.univ.erase 0, P (yPrev i) (xPrev j) * (xPrev j - yPrev i) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hx j hj, hy]
    ring
  rw [hsum, mul_zero]

/-- Any consensus state `c` (including `c ≠ x_d`) is a fixed point of the large-`ν` limiting
variant time-consistent update `y_i^{n-1} + Δt · expectedLiarDrift`, and the optimal control
converges to `c` as `ν → ∞` (`eq:control_likexi`, Section 3.5). -/
theorem varTimeConsistent_consensus_fixedPoint {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    (xd dt dPhi c : ℝ) {xPrev yPrev xNext : Fin N → ℝ} {i : Fin N}
    (hx : ∀ j ∈ Finset.univ.erase 0, xPrev j = c)
    (hyPrev : yPrev i = c) :
    yPrev i + dt * expectedLiarDrift P xPrev yPrev i = c ∧
      Filter.Tendsto
        (fun ν : ℝ ↦
          yPrev i + dt * expectedLiarDrift P xPrev yPrev i -
            (dt ^ 3 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi)
        Filter.atTop (nhds c) := by
  have hlim : yPrev i + dt * expectedLiarDrift P xPrev yPrev i = c := by
    rw [expectedLiarDrift_eq_zero_of_consensus P hx hyPrev, hyPrev]
    ring
  refine ⟨hlim, ?_⟩
  have hrew :
      (fun ν : ℝ ↦
          yPrev i + dt * expectedLiarDrift P xPrev yPrev i -
            (dt ^ 3 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi) =
        fun ν : ℝ ↦ c - ((dt ^ 3 / (N : ℝ)) * (xNext i - xd) * dPhi) / ν := by
    ext ν; rw [hlim]; ring
  rw [hrew]
  simpa using (tendsto_const_nhds (x := c)).sub
    ((tendsto_const_nhds (x := (dt ^ 3 / (N : ℝ)) * (xNext i - xd) * dPhi)).div_atTop
      Filter.tendsto_id)

/-- Every truth-telling agent remains at `c` under `liarEulerStep` when all truth-tellers and the
liar's apparent opinion equal `c` (Section 3.5). -/
theorem liarEulerStep_consensus_fixedPoint {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    (dt c : ℝ) {x y : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ Finset.univ.erase 0)
    (hx : ∀ j ∈ Finset.univ.erase 0, x j = c) (hy : y i = c) :
    liarEulerStep P dt x y i = c := by
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  rw [liarEulerStep_of_ne_zero P dt x y hi0, hx i hi, hy]
  have hsum : ∑ j ∈ Finset.univ.erase 0, P c (x j) * (x j - c) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hx j hj]
    ring
  rw [hsum]
  ring

/-- Unconditional joint parameter witness inhabiting the non-bang-bang two-cluster regime
(`exists_nonBangBang_twoCluster`), strict half-life speedup (`halfLifeLying_lt_halfLifeTruth`),
and oscillatory discriminant regime (`timeConsistentCharDiscriminant_lt_zero_iff`). -/
theorem microscopicRegimes_witness :
    ∃ (m : ℕ) (xd dt N ν : ℝ),
      1 ≤ m ∧ xd ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < dt ∧ dt < N ∧ 0 < ν ∧
        (∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          let P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
          let yPlus := xd - ((2 * m + 1 : ℕ) : ℝ) * ε * (1 / (dt * P (xd + ε) (xd + ε)) - 1)
          let yMinus := xd + ((2 * m + 1 : ℕ) : ℝ) * ε * (1 / (dt * P (xd - ε) (xd - ε)) - 1)
          yPlus ∈ Set.Ioo (-1 : ℝ) 1 ∧ yMinus ∈ Set.Ioo (-1 : ℝ) 1 ∧
            yPlus ≠ -1 ∧ yPlus ≠ 1 ∧ yPlus ≠ xd ∧
            yMinus ≠ -1 ∧ yMinus ≠ 1 ∧ yMinus ≠ xd) ∧
        halfLifeLying dt N ν < halfLifeTruth dt N ∧
        timeConsistentCharDiscriminant dt N ν < 0 := by
  refine ⟨1, 0, 1 / 2, 1, 1 / 4, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · obtain ⟨ε₀, hε₀, hprop⟩ :=
      exists_nonBangBang_twoCluster 1 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
        (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨ε₀, hε₀, fun ε hε0 hεlt ↦ ?_⟩
    obtain ⟨_, _, hyP, _, hyM, _, hP1, hP2, hPd, hM1, hM2, hMd⟩ := hprop ε hε0 hεlt
    exact ⟨hyP, hyM, hP1, hP2, hPd, hM1, hM2, hMd⟩
  · exact halfLifeLying_lt_halfLifeTruth (by norm_num) (by norm_num) (by norm_num)
  · exact (timeConsistentCharDiscriminant_lt_zero_iff
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

end Papers.arxiv_2512_11617
