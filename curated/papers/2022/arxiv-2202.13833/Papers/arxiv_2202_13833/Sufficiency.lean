module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Avi Tachna-Fram,
   Jean-Baptiste Jeannin, Manos Kapritsos, Dimitra Panagou, "Formally verified asymptotic
   consensus in robust networks", arXiv:2202.13833 (v1), https://arxiv.org/abs/2202.13833.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13833.WmsrDynamics

/-!
# Sufficiency of $(F + 1, F + 1)$-Robustness for Resilient Asymptotic Consensus

This module formalizes the proof of sufficiency (Lemma 2 / `strong_sufficiency`) from
Tekriwal, Tachna-Fram, Jeannin, Kapritsos, and Panagou,
*Formally verified asymptotic consensus in robust networks* (`arXiv:2202.13833v1`).

## Main declarations

- `Papers.arxiv_2202_13833.normalMin_tendsto`, `Papers.arxiv_2202_13833.normalMax_tendsto`
- `Papers.arxiv_2202_13833.epsSeq`, `Papers.arxiv_2202_13833.highSet`,
  `Papers.arxiv_2202_13833.lowSet`
- `Papers.arxiv_2202_13833.highSet_disjoint_lowSet`,
  `Papers.arxiv_2202_13833.exists_in_intersection`
- `Papers.arxiv_2202_13833.sufficiency`

## Source correspondence

- `samplepaper.tex`:
  - Section 3.2 (, Lemma 2 / `strong_sufficiency`,
    `X_m_t_e_i`, `X_M_X_m_disjoint_at_j`, `X_m_normal_exists_at_j`, `exists_in_intersection`,
    `sj_ind_var`): `epsSeq`, `highSet`, `lowSet`, `highSet_disjoint_lowSet`,
    `exists_in_intersection`, `sufficiency`.
  - Appendix B and Appendix C:
    `high_node_step_bound`, `low_node_step_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_13833

open Finset Filter

section LimitExistence

variable {V : Type*} [Fintype V]

/-- Under `F + 1 ≤ Fintype.card V`, `FTotalMalicious`, and `WeightsWellBehaved`, the normal
minimum sequence $m(t)$ converges to its supremum $\sup_t m(t)$. -/
theorem normalMin_tendsto {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) :
    Tendsto (normalMin D F adv mal init w) atTop
      (nhds (⨆ t, normalMin D F adv mal init w t)) := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  refine tendsto_atTop_ciSup (normalMin_mono hcard hmal hwts) ⟨normalMax D F adv mal init w 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_trans (normalMin_le_normalMax (D := D) (F := F) (mal := mal) (init := init)
    (w := w) hne t) (interval_bound hcard hmal hwts t).2

/-- Under `F + 1 ≤ Fintype.card V`, `FTotalMalicious`, and `WeightsWellBehaved`, the normal
maximum sequence $M(t)$ converges to its infimum $\inf_t M(t)$. -/
theorem normalMax_tendsto {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) :
    Tendsto (normalMax D F adv mal init w) atTop
      (nhds (⨅ t, normalMax D F adv mal init w t)) := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  refine tendsto_atTop_ciInf (normalMax_antitone hcard hmal hwts)
    ⟨normalMin D F adv mal init w 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_trans (interval_bound hcard hmal hwts t).1
    (normalMin_le_normalMax (D := D) (F := F) (mal := mal) (init := init) (w := w) hne t)

private lemma bddAbove_normalMin {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) :
    BddAbove (Set.range (normalMin D F adv mal init w)) := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  refine ⟨normalMax D F adv mal init w 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_trans (normalMin_le_normalMax (D := D) (F := F) (mal := mal) (init := init)
    (w := w) hne t) (interval_bound hcard hmal hwts t).2

private lemma bddBelow_normalMax {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) :
    BddBelow (Set.range (normalMax D F adv mal init w)) := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  refine ⟨normalMin D F adv mal init w 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_trans (interval_bound hcard hmal hwts t).1
    (normalMin_le_normalMax (D := D) (F := F) (mal := mal) (init := init) (w := w) hne t)

private lemma normalMin_le_sup {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) (t : ℕ) :
    normalMin D F adv mal init w t ≤ ⨆ s, normalMin D F adv mal init w s :=
  le_ciSup (bddAbove_normalMin hcard hmal hwts) t

private lemma inf_le_normalMax {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) (t : ℕ) :
    ⨅ s, normalMax D F adv mal init w s ≤ normalMax D F adv mal init w t :=
  ciInf_le (bddBelow_normalMax hcard hmal hwts) t

private lemma sup_normalMin_le_inf_normalMax {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) :
    (⨆ t, normalMin D F adv mal init w t) ≤ ⨅ t, normalMax D F adv mal init w t := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  exact le_of_tendsto_of_tendsto' (normalMin_tendsto hcard hmal hwts)
    (normalMax_tendsto hcard hmal hwts)
    (fun t ↦ normalMin_le_normalMax (D := D) (F := F) (mal := mal) (init := init) (w := w) hne t)

end LimitExistence

section ThresholdSequence

/-- The shrinking threshold sequence $\epsilon_l$ defined recursively by $\epsilon_0 = \epsilon_0$
and $\epsilon_{l+1} = \alpha \epsilon_l - (1 - \alpha) \epsilon$. -/
def epsSeq (α ε₀ ε : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | l + 1 => α * epsSeq α ε₀ ε l - (1 - α) * ε

/-- Closed-form expression $\epsilon_l = \alpha^l (\epsilon_0 + \epsilon) - \epsilon$. -/
theorem epsSeq_eq (α ε₀ ε : ℝ) (l : ℕ) :
    epsSeq α ε₀ ε l = α ^ l * (ε₀ + ε) - ε := by
  induction l with
  | zero => simp [epsSeq]
  | succ l ih =>
    simp only [epsSeq, ih, pow_succ]
    ring

/-- Positivity of $\epsilon_l$ for all $l \leq N$ when $\epsilon < \frac{\alpha^N}{1 - \alpha^N}
\epsilon_0$ and $0 < \alpha < 1$. -/
theorem epsSeq_pos {α ε₀ ε : ℝ} {N l : ℕ}
    (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hbound : ε < α ^ N / (1 - α ^ N) * ε₀) (hl : l ≤ N) :
    0 < epsSeq α ε₀ ε l := by
  have hpow_lt : α ^ N < 1 := pow_lt_one₀ hα0.le hα1 (by omega)
  have hden : 0 < 1 - α ^ N := sub_pos.mpr hpow_lt
  have h1 : ε * (1 - α ^ N) < α ^ N * ε₀ := by
    have := (lt_div_iff₀ hden).mp (by
      calc
        ε < α ^ N / (1 - α ^ N) * ε₀ := hbound
        _ = α ^ N * ε₀ / (1 - α ^ N) := by ring)
    linarith
  have h2 : ε < α ^ N * (ε₀ + ε) := by linarith
  have hpow_le : α ^ N ≤ α ^ l := pow_le_pow_of_le_one hα0.le hα1.le hl
  have h3 : α ^ N * (ε₀ + ε) ≤ α ^ l * (ε₀ + ε) :=
    mul_le_mul_of_nonneg_right hpow_le (by linarith)
  rw [epsSeq_eq]
  linarith

/-- Monotone decrease $\epsilon_{l+1} \leq \epsilon_l$ whenever $\epsilon_l \geq 0$, $\epsilon > 0$,
and $\alpha < 1$. -/
theorem epsSeq_succ_le {α ε₀ ε : ℝ} {l : ℕ}
    (hα1 : α < 1) (hε : 0 < ε) (hpos : 0 < epsSeq α ε₀ ε l) :
    epsSeq α ε₀ ε (l + 1) ≤ epsSeq α ε₀ ε l := by
  simp only [epsSeq]
  nlinarith

/-- For $l \leq N$, $\epsilon_l \leq \epsilon_0$. -/
theorem epsSeq_le_zero {α ε₀ ε : ℝ} {N l : ℕ}
    (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hbound : ε < α ^ N / (1 - α ^ N) * ε₀) (hl : l ≤ N) :
    epsSeq α ε₀ ε l ≤ ε₀ := by
  induction l with
  | zero => simp [epsSeq]
  | succ l ih =>
    have hpos : 0 < epsSeq α ε₀ ε l := epsSeq_pos hN hα0 hα1 hε₀ hε hbound (by omega)
    exact le_trans (epsSeq_succ_le hα1 hε hpos) (ih (by omega))

end ThresholdSequence

section ThresholdSetsAndContraction

variable {V : Type*} [Fintype V]

/-- Set of nodes $\mathcal{X}_M(t, \eta) = \{i \in V \mid x_i(t) > A_M - \eta\}$ near the upper
limit $A_M$. -/
noncomputable def highSet (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) (t : ℕ) (A_M η : ℝ) : Finset V := by
  classical exact Finset.univ.filter (fun i ↦ A_M - η < state D F adv mal init w t i)

/-- Set of nodes $\mathcal{X}_m(t, \eta) = \{i \in V \mid x_i(t) < A_m + \eta\}$ near the lower
limit $A_m$. -/
noncomputable def lowSet (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) (t : ℕ) (A_m η : ℝ) : Finset V := by
  classical exact Finset.univ.filter (fun i ↦ state D F adv mal init w t i < A_m + η)

/-- Membership in `highSet`. -/
@[simp, grind =] theorem mem_highSet_iff {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {t : ℕ} {A_M η : ℝ} {i : V} :
    i ∈ highSet D F adv mal init w t A_M η ↔ A_M - η < state D F adv mal init w t i := by
  classical simp [highSet]

/-- Membership in `lowSet`. -/
@[simp, grind =] theorem mem_lowSet_iff {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {t : ℕ} {A_m η : ℝ} {i : V} :
    i ∈ lowSet D F adv mal init w t A_m η ↔ state D F adv mal init w t i < A_m + η := by
  classical simp [lowSet]

/-- **Disjointness of threshold sets (`X_M_X_m_disjoint_at_j`)**: whenever $A_m + \eta \leq
A_M - \eta$, the sets $\mathcal{X}_M(t, \eta)$ and $\mathcal{X}_m(t, \eta)$ are disjoint. -/
theorem highSet_disjoint_lowSet {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {t : ℕ} {A_M A_m η : ℝ}
    (hsep : A_m + η ≤ A_M - η) :
    Disjoint (highSet D F adv mal init w t A_M η) (lowSet D F adv mal init w t A_m η) := by
  rw [Finset.disjoint_left]
  intro i hiM him
  rw [mem_highSet_iff] at hiM
  rw [mem_lowSet_iff] at him
  linarith

/-- Whenever $\eta > 0$ and $A_M \leq M(t)$, $\mathcal{X}_M(t, \eta) \cap \mathcal{N}$ is
nonempty. -/
theorem highSet_normal_nonempty {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hne : (normalNodes adv).Nonempty) {t : ℕ} {A_M η : ℝ}
    (hη : 0 < η) (hAM : A_M ≤ normalMax D F adv mal init w t) :
    ∃ i ∈ highSet D F adv mal init w t A_M η, i ∈ normalNodes adv := by
  obtain ⟨i, hi, hmax⟩ := exists_eq_normalMax (D := D) (F := F) (mal := mal) (init := init)
    (w := w) hne t
  refine ⟨i, mem_highSet_iff.mpr ?_, hi⟩
  linarith

/-- Whenever $\eta > 0$ and $m(t) \leq A_m$, $\mathcal{X}_m(t, \eta) \cap \mathcal{N}$ is
nonempty. -/
theorem lowSet_normal_nonempty {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hne : (normalNodes adv).Nonempty) {t : ℕ} {A_m η : ℝ}
    (hη : 0 < η) (hAm : normalMin D F adv mal init w t ≤ A_m) :
    ∃ i ∈ lowSet D F adv mal init w t A_m η, i ∈ normalNodes adv := by
  obtain ⟨i, hi, hmin⟩ := exists_eq_normalMin (D := D) (F := F) (mal := mal) (init := init)
    (w := w) hne t
  refine ⟨i, mem_lowSet_iff.mpr ?_, hi⟩
  linarith

omit [Fintype V] in
/-- **Pigeonhole intersection lemma (`exists_in_intersection`)**: if $|S| = F + 1$, $|B| \leq F$,
and $S \subseteq A \cup B$, then $S \cap A$ is nonempty. -/
theorem exists_in_intersection {A B S : Finset V} {F : ℕ} [DecidableEq V]
    (hS : S.card = F + 1) (hB : B.card ≤ F) (hsub : S ⊆ A ∪ B) :
    ∃ x ∈ S, x ∈ A := by
  by_contra hnone
  push Not at hnone
  have hSB : S ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hxA | hxB
    · exact False.elim (hnone x hx hxA)
    · exact hxB
  have hle := Finset.card_le_card hSB
  omega

private lemma weighted_sum_upper_of_retained_witness {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hmal : FTotalMalicious D F adv mal init w)
    {α A_M ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {t : ℕ} (hmax : normalMax D F adv mal init w t < A_M + ε)
    (hAM : A_M ≤ normalMax D F adv mal init w t)
    {i : V} (hi : i ∈ normalNodes adv)
    (hw_pos : ∀ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, α ≤ w t i j)
    (hw_sum : ∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, w t i j = 1)
    {k₀ : V} (hk₀_ret : k₀ ∈ retainedNeighbors D F (state D F adv mal init w t) i)
    (hk₀_val : state D F adv mal init w t k₀ ≤ A_M - η) :
    state D F adv mal init w (t + 1) i ≤ A_M - (α * η - (1 - α) * ε) := by
  classical
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  let x := state D F adv mal init w t
  let incl := retainedNeighbors D F x i
  have hw_nonneg : ∀ j ∈ incl, 0 ≤ w t i j := fun j hj ↦ le_trans hα0.le (hw_pos j hj)
  obtain ⟨j₂, _, hj₂_norm, hj₂_ge⟩ := exists_upper_normal_bound (D := D) hadv i hi x
  have hj₂_le_max : x j₂ ≤ normalMax D F adv mal init w t := le_normalMax_of_mem hj₂_norm t
  have h_all_le : ∀ j ∈ incl, x j ≤ normalMax D F adv mal init w t :=
    fun j hj ↦ le_trans (hj₂_ge j hj) hj₂_le_max
  have hsplit : ∑ j ∈ incl, w t i j * x j =
      w t i k₀ * x k₀ + ∑ j ∈ incl.erase k₀, w t i j * x j :=
    (Finset.add_sum_erase incl (fun j ↦ w t i j * x j) hk₀_ret).symm
  have hw_erase_sum : ∑ j ∈ incl.erase k₀, w t i j = 1 - w t i k₀ := by
    have h1 := Finset.add_sum_erase incl (fun j ↦ w t i j) hk₀_ret
    linarith
  have herase_le : ∑ j ∈ incl.erase k₀, w t i j * x j ≤
      (1 - w t i k₀) * normalMax D F adv mal init w t := by
    calc
      ∑ j ∈ incl.erase k₀, w t i j * x j
          ≤ ∑ j ∈ incl.erase k₀, w t i j * normalMax D F adv mal init w t := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact mul_le_mul_of_nonneg_left (h_all_le j (Finset.mem_of_mem_erase hj))
              (hw_nonneg j (Finset.mem_of_mem_erase hj))
      _ = (∑ j ∈ incl.erase k₀, w t i j) * normalMax D F adv mal init w t :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - w t i k₀) * normalMax D F adv mal init w t := by rw [hw_erase_sum]
  have hk₀_term : w t i k₀ * x k₀ ≤ w t i k₀ * (A_M - η) :=
    mul_le_mul_of_nonneg_left hk₀_val (hw_nonneg k₀ hk₀_ret)
  have hwk₀_ge : α ≤ w t i k₀ := hw_pos k₀ hk₀_ret
  have hgap : 0 ≤ normalMax D F adv mal init w t - (A_M - η) := by linarith
  rw [state_succ_of_mem_normalNodes hi t]
  change ∑ j ∈ incl, w t i j * x j ≤ A_M - (α * η - (1 - α) * ε)
  rw [hsplit]
  nlinarith

private lemma weighted_sum_lower_of_retained_witness {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hmal : FTotalMalicious D F adv mal init w)
    {α A_m ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {t : ℕ} (hmin : A_m - ε < normalMin D F adv mal init w t)
    (hAm : normalMin D F adv mal init w t ≤ A_m)
    {i : V} (hi : i ∈ normalNodes adv)
    (hw_pos : ∀ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, α ≤ w t i j)
    (hw_sum : ∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, w t i j = 1)
    {k₀ : V} (hk₀_ret : k₀ ∈ retainedNeighbors D F (state D F adv mal init w t) i)
    (hk₀_val : A_m + η ≤ state D F adv mal init w t k₀) :
    A_m + (α * η - (1 - α) * ε) ≤ state D F adv mal init w (t + 1) i := by
  classical
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  let x := state D F adv mal init w t
  let incl := retainedNeighbors D F x i
  have hw_nonneg : ∀ j ∈ incl, 0 ≤ w t i j := fun j hj ↦ le_trans hα0.le (hw_pos j hj)
  obtain ⟨j₁, _, hj₁_norm, hj₁_le⟩ := exists_lower_normal_bound (D := D) hadv i hi x
  have hj₁_ge_min : normalMin D F adv mal init w t ≤ x j₁ := normalMin_le_of_mem hj₁_norm t
  have h_all_ge : ∀ j ∈ incl, normalMin D F adv mal init w t ≤ x j :=
    fun j hj ↦ le_trans hj₁_ge_min (hj₁_le j hj)
  have hsplit : ∑ j ∈ incl, w t i j * x j =
      w t i k₀ * x k₀ + ∑ j ∈ incl.erase k₀, w t i j * x j :=
    (Finset.add_sum_erase incl (fun j ↦ w t i j * x j) hk₀_ret).symm
  have hw_erase_sum : ∑ j ∈ incl.erase k₀, w t i j = 1 - w t i k₀ := by
    have h1 := Finset.add_sum_erase incl (fun j ↦ w t i j) hk₀_ret
    linarith
  have herase_ge : (1 - w t i k₀) * normalMin D F adv mal init w t ≤
      ∑ j ∈ incl.erase k₀, w t i j * x j := by
    calc
      (1 - w t i k₀) * normalMin D F adv mal init w t
          = (∑ j ∈ incl.erase k₀, w t i j) * normalMin D F adv mal init w t := by rw [hw_erase_sum]
      _ = ∑ j ∈ incl.erase k₀, w t i j * normalMin D F adv mal init w t :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ incl.erase k₀, w t i j * x j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (h_all_ge j (Finset.mem_of_mem_erase hj))
            (hw_nonneg j (Finset.mem_of_mem_erase hj))
  have hk₀_term : w t i k₀ * (A_m + η) ≤ w t i k₀ * x k₀ :=
    mul_le_mul_of_nonneg_left hk₀_val (hw_nonneg k₀ hk₀_ret)
  have hwk₀_ge : α ≤ w t i k₀ := hw_pos k₀ hk₀_ret
  have hgap : 0 ≤ (A_m + η) - normalMin D F adv mal init w t := by linarith
  rw [state_succ_of_mem_normalNodes hi t]
  change A_m + (α * η - (1 - α) * ε) ≤ ∑ j ∈ incl, w t i j * x j
  rw [hsplit]
  nlinarith

/-- **One-step contraction for boundary nodes of $\mathcal{X}_M$** (Appendix B & C,
inequality `\eqref{ineq_2}`): if a normal node $i \in \mathcal{X}_M(t, \eta)$ has at least
$F + 1$ in-neighbors outside $\mathcal{X}_M(t, \eta)$, then at $t + 1$ its value drops to at
most $A_M - (\alpha \eta - (1 - \alpha) \epsilon)$. -/
theorem high_node_step_bound {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hmal : FTotalMalicious D F adv mal init w)
    {α A_M ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {t : ℕ} (hmax : normalMax D F adv mal init w t < A_M + ε)
    (hAM : A_M ≤ normalMax D F adv mal init w t)
    (hw_t : ∀ i : V,
      (∀ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, α ≤ w t i j) ∧
      (∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, w t i j = 1))
    {i : V} (hi : i ∈ normalNodes adv)
    (hi_high : i ∈ highSet D F adv mal init w t A_M η)
    (hbnd : F + 1 ≤ ((inNeighbors D i : Set V) \
      (highSet D F adv mal init w t A_M η : Set V)).ncard) :
    state D F adv mal init w (t + 1) i ≤ A_M - (α * η - (1 - α) * ε) := by
  classical
  let x := state D F adv mal init w t
  let outFin : Finset V := (inNeighbors D i).filter (fun j ↦ j ∉ highSet D F adv mal init w t A_M η)
  have hout_card : F + 1 ≤ outFin.card := by
    have hcoe : (outFin : Set V) =
        (inNeighbors D i : Set V) \ (highSet D F adv mal init w t A_M η : Set V) := by
      ext j
      simp [outFin]
    rwa [← Set.ncard_coe_finset, hcoe]
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hout_card
  have hS_not_high : ∀ k ∈ S, x k ≤ A_M - η := by
    intro k hk
    have hk_out := Finset.mem_filter.mp (hS_sub hk)
    exact not_lt.mp (mem_highSet_iff.not.mp hk_out.2)
  have hS_incl : ∀ k ∈ S, k ∈ inclusiveNeighbors D i := by
    intro k hk
    have hk_in := (Finset.mem_filter.mp (hS_sub hk)).1
    exact mem_inclusiveNeighbors_iff.mpr (Or.inr (mem_inNeighbors_iff.mp hk_in))
  have hS_cover : S ⊆ retainedNeighbors D F x i ∪ (removedBelow D F x i).toFinset := by
    intro k hk
    rw [Finset.mem_union, mem_retainedNeighbors_iff, List.mem_toFinset]
    by_cases hbel : k ∈ removedBelow D F x i
    · exact Or.inr hbel
    · refine Or.inl ⟨hS_incl k hk, hbel, ?_⟩
      intro habv
      have hk_gt : x i < x k := (mem_removedAbove_imp habv).2
      have hi_gt : A_M - η < x i := mem_highSet_iff.mp hi_high
      have hk_le : x k ≤ A_M - η := hS_not_high k hk
      linarith
  have hbel_card : (removedBelow D F x i).toFinset.card ≤ F :=
    le_trans (List.toFinset_card_le _) (length_removedBelow_le D F x i)
  obtain ⟨k₀, hk₀_S, hk₀_ret⟩ := exists_in_intersection hS_card hbel_card hS_cover
  exact weighted_sum_upper_of_retained_witness hmal hα0 hα1 hη hmax hAM hi
    (hw_t i).1 (hw_t i).2 hk₀_ret (hS_not_high k₀ hk₀_S)

/-- **One-step contraction for boundary nodes of $\mathcal{X}_m$**: symmetric counterpart of
`high_node_step_bound`. -/
theorem low_node_step_bound {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hmal : FTotalMalicious D F adv mal init w)
    {α A_m ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {t : ℕ} (hmin : A_m - ε < normalMin D F adv mal init w t)
    (hAm : normalMin D F adv mal init w t ≤ A_m)
    (hw_t : ∀ i : V,
      (∀ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, α ≤ w t i j) ∧
      (∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, w t i j = 1))
    {i : V} (hi : i ∈ normalNodes adv)
    (hi_low : i ∈ lowSet D F adv mal init w t A_m η)
    (hbnd : F + 1 ≤ ((inNeighbors D i : Set V) \
      (lowSet D F adv mal init w t A_m η : Set V)).ncard) :
    A_m + (α * η - (1 - α) * ε) ≤ state D F adv mal init w (t + 1) i := by
  classical
  let x := state D F adv mal init w t
  let outFin : Finset V := (inNeighbors D i).filter (fun j ↦ j ∉ lowSet D F adv mal init w t A_m η)
  have hout_card : F + 1 ≤ outFin.card := by
    have hcoe : (outFin : Set V) =
        (inNeighbors D i : Set V) \ (lowSet D F adv mal init w t A_m η : Set V) := by
      ext j
      simp [outFin]
    rwa [← Set.ncard_coe_finset, hcoe]
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hout_card
  have hS_not_low : ∀ k ∈ S, A_m + η ≤ x k := by
    intro k hk
    have hk_out := Finset.mem_filter.mp (hS_sub hk)
    exact not_lt.mp (mem_lowSet_iff.not.mp hk_out.2)
  have hS_incl : ∀ k ∈ S, k ∈ inclusiveNeighbors D i := by
    intro k hk
    have hk_in := (Finset.mem_filter.mp (hS_sub hk)).1
    exact mem_inclusiveNeighbors_iff.mpr (Or.inr (mem_inNeighbors_iff.mp hk_in))
  have hS_cover : S ⊆ retainedNeighbors D F x i ∪ (removedAbove D F x i).toFinset := by
    intro k hk
    rw [Finset.mem_union, mem_retainedNeighbors_iff, List.mem_toFinset]
    by_cases habv : k ∈ removedAbove D F x i
    · exact Or.inr habv
    · refine Or.inl ⟨hS_incl k hk, ?_, habv⟩
      intro hbel
      have hk_lt : x k < x i := (mem_removedBelow_imp hbel).2
      have hi_lt : x i < A_m + η := mem_lowSet_iff.mp hi_low
      have hk_ge : A_m + η ≤ x k := hS_not_low k hk
      linarith
  have habv_card : (removedAbove D F x i).toFinset.card ≤ F :=
    le_trans (List.toFinset_card_le _) (length_removedAbove_le D F x i)
  obtain ⟨k₀, hk₀_S, hk₀_ret⟩ := exists_in_intersection hS_card habv_card hS_cover
  exact weighted_sum_lower_of_retained_witness hmal hα0 hα1 hη hmin hAm hi
    (hw_t i).1 (hw_t i).2 hk₀_ret (hS_not_low k₀ hk₀_S)

private lemma highSet_normal_subset_succ {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} [DecidableEq V]
    (hmal : FTotalMalicious D F adv mal init w)
    {α A_M ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {t : ℕ} (hmax : normalMax D F adv mal init w t < A_M + ε)
    (hAM : A_M ≤ normalMax D F adv mal init w t)
    (hw_t : ∀ i : V,
      (∀ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, α ≤ w t i j) ∧
      (∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, w t i j = 1)) :
    highSet D F adv mal init w (t + 1) A_M (α * η - (1 - α) * ε) ∩ normalNodes adv ⊆
      highSet D F adv mal init w t A_M η ∩ normalNodes adv := by
  intro j hj
  rcases Finset.mem_inter.mp hj with ⟨hj_next, hj_norm⟩
  refine Finset.mem_inter.mpr ⟨?_, hj_norm⟩
  by_contra hj_not
  have hj_le : state D F adv mal init w t j ≤ A_M - η := not_lt.mp (mem_highSet_iff.not.mp hj_not)
  have hj_step := weighted_sum_upper_of_retained_witness hmal hα0 hα1 hη hmax hAM hj_norm
    (hw_t j).1 (hw_t j).2 (mem_retainedNeighbors_self D F _ j) hj_le
  have hj_gt := mem_highSet_iff.mp hj_next
  linarith

private lemma lowSet_normal_subset_succ {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} [DecidableEq V]
    (hmal : FTotalMalicious D F adv mal init w)
    {α A_m ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {t : ℕ} (hmin : A_m - ε < normalMin D F adv mal init w t)
    (hAm : normalMin D F adv mal init w t ≤ A_m)
    (hw_t : ∀ i : V,
      (∀ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, α ≤ w t i j) ∧
      (∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i, w t i j = 1)) :
    lowSet D F adv mal init w (t + 1) A_m (α * η - (1 - α) * ε) ∩ normalNodes adv ⊆
      lowSet D F adv mal init w t A_m η ∩ normalNodes adv := by
  intro j hj
  rcases Finset.mem_inter.mp hj with ⟨hj_next, hj_norm⟩
  refine Finset.mem_inter.mpr ⟨?_, hj_norm⟩
  by_contra hj_not
  have hj_ge : A_m + η ≤ state D F adv mal init w t j := not_lt.mp (mem_lowSet_iff.not.mp hj_not)
  have hj_step := weighted_sum_lower_of_retained_witness hmal hα0 hα1 hη hmin hAm hj_norm
    (hw_t j).1 (hw_t j).2 (mem_retainedNeighbors_self D F _ j) hj_ge
  have hj_lt := mem_lowSet_iff.mp hj_next
  linarith

end ThresholdSetsAndContraction

section SufficiencyTheorem

variable {V : Type*} [Fintype V]

/-- **Lemma 2 (Sufficiency, `strong_sufficiency`)**: in a time-invariant directed network `D`
with at least $2$ vertices and $F + 1 \leq |V|$, if weights are well-behaved and `D` is
$(F + 1, F + 1)$-robust, then resilient asymptotic consensus is achieved under the $F$-total
malicious model. -/
theorem sufficiency {D : Digraph V} {F : ℕ}
    (hcard : F + 1 ≤ Fintype.card V)
    {adv : Finset V} {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hwts : WeightsWellBehaved D F adv mal init w)
    (hrob : IsRSRobust D (F + 1) (F + 1)) :
    ResilientAsymptoticConsensus D F adv mal init w := by
  classical
  intro hmal
  refine ⟨?_, interval_bound hcard hmal hwts⟩
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  let A_m := ⨆ t, normalMin D F adv mal init w t
  let A_M := ⨅ t, normalMax D F adv mal init w t
  have hlim_m : Tendsto (normalMin D F adv mal init w) atTop (nhds A_m) :=
    normalMin_tendsto hcard hmal hwts
  have hlim_M : Tendsto (normalMax D F adv mal init w) atTop (nhds A_M) :=
    normalMax_tendsto hcard hmal hwts
  have hAm_le_AM : A_m ≤ A_M := sup_normalMin_le_inf_normalMax hcard hmal hwts
  have hAM_eq_Am : A_M = A_m := by
    by_contra hne_lim
    have hlt_lim : A_m < A_M := lt_of_le_of_ne hAm_le_AM (Ne.symm hne_lim)
    have ⟨α, hα0, hα1, hw_all⟩ := hwts
    let N : ℕ := (normalNodes adv).card
    have hN_pos : 0 < N := Finset.card_pos.mpr hne
    let ε₀ : ℝ := (A_M - A_m) / 3
    have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
    have hpow_lt : α ^ N < 1 := pow_lt_one₀ hα0.le hα1 (by omega)
    have hden : 0 < 1 - α ^ N := sub_pos.mpr hpow_lt
    let B : ℝ := α ^ N / (1 - α ^ N) * ε₀
    have hB_pos : 0 < B := mul_pos (div_pos (pow_pos hα0 N) hden) hε₀
    let ε : ℝ := B / 2
    have hε : 0 < ε := half_pos hB_pos
    have hε_bound : ε < α ^ N / (1 - α ^ N) * ε₀ := by dsimp [ε, B]; linarith
    have hev_M : ∀ᶠ t in atTop, normalMax D F adv mal init w t < A_M + ε :=
      (tendsto_order.mp hlim_M).2 (A_M + ε) (by linarith)
    have hev_m : ∀ᶠ t in atTop, A_m - ε < normalMin D F adv mal init w t :=
      (tendsto_order.mp hlim_m).1 (A_m - ε) (by linarith)
    obtain ⟨t_ε, ht_ε⟩ := Filter.eventually_atTop.mp (hev_M.and hev_m)
    have hstep_measure : ∀ l ≤ N,
        (highSet D F adv mal init w (t_ε + l) A_M (epsSeq α ε₀ ε l) ∩ normalNodes adv).card +
        (lowSet D F adv mal init w (t_ε + l) A_m (epsSeq α ε₀ ε l) ∩ normalNodes adv).card +
        l ≤ N := by
      intro l
      induction l with
      | zero =>
        intro _
        simp only [Nat.add_zero]
        have hdisj0 : Disjoint
            (highSet D F adv mal init w t_ε A_M (epsSeq α ε₀ ε 0) ∩ normalNodes adv)
            (lowSet D F adv mal init w t_ε A_m (epsSeq α ε₀ ε 0) ∩ normalNodes adv) := by
          refine Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ?_
          apply highSet_disjoint_lowSet
          simp only [epsSeq, ε₀]
          linarith
        rw [← Finset.card_union_of_disjoint hdisj0]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
          Finset.inter_subset_right)
      | succ l ih =>
        intro hl_succ
        have hl : l ≤ N := Nat.le_of_succ_le hl_succ
        have hih := ih hl
        let η := epsSeq α ε₀ ε l
        have hη_pos : 0 < η := epsSeq_pos hN_pos hα0 hα1 hε₀ hε hε_bound hl
        have hη_le : η ≤ ε₀ := epsSeq_le_zero hN_pos hα0 hα1 hε₀ hε hε_bound hl
        let S₁ := highSet D F adv mal init w (t_ε + l) A_M η
        let S₂ := lowSet D F adv mal init w (t_ε + l) A_m η
        have hAM_le : A_M ≤ normalMax D F adv mal init w (t_ε + l) :=
          inf_le_normalMax hcard hmal hwts (t_ε + l)
        have hAm_ge : normalMin D F adv mal init w (t_ε + l) ≤ A_m :=
          normalMin_le_sup hcard hmal hwts (t_ε + l)
        obtain ⟨i₁, hi₁_S₁, hi₁_norm⟩ := highSet_normal_nonempty (D := D) (F := F)
          (mal := mal) (init := init) (w := w) hne hη_pos hAM_le
        obtain ⟨i₂, hi₂_S₂, hi₂_norm⟩ := lowSet_normal_nonempty (D := D) (F := F)
          (mal := mal) (init := init) (w := w) hne hη_pos hAm_ge
        have hdisj : Disjoint S₁ S₂ := by
          apply highSet_disjoint_lowSet
          dsimp [ε₀] at hη_le
          linarith
        obtain ⟨_, _, _, hrob_pair⟩ := hrob
        have hrob_cases := hrob_pair S₁ S₂ ⟨i₁, hi₁_S₁⟩ ⟨i₂, hi₂_S₂⟩ hdisj
        have hex_norm :
            (∃ i ∈ boundarySet D S₁ (F + 1), i ∈ normalNodes adv) ∨
            (∃ i ∈ boundarySet D S₂ (F + 1), i ∈ normalNodes adv) := by
          rcases hrob_cases with hc₁ | hc₂ | hsum
          · left
            have heq : boundarySet D S₁ (F + 1) = S₁ :=
              Finset.eq_of_subset_of_card_le (boundarySet_subset D S₁ (F + 1)) (by omega)
            rw [heq]
            exact ⟨i₁, hi₁_S₁, hi₁_norm⟩
          · right
            have heq : boundarySet D S₂ (F + 1) = S₂ :=
              Finset.eq_of_subset_of_card_le (boundarySet_subset D S₂ (F + 1)) (by omega)
            rw [heq]
            exact ⟨i₂, hi₂_S₂, hi₂_norm⟩
          · have hdisj_b : Disjoint (boundarySet D S₁ (F + 1)) (boundarySet D S₂ (F + 1)) :=
              Disjoint.mono (boundarySet_subset _ _ _) (boundarySet_subset _ _ _) hdisj
            have hunion_card : (boundarySet D S₁ (F + 1) ∪ boundarySet D S₂ (F + 1)).card ≥
                F + 1 := by
              rw [Finset.card_union_of_disjoint hdisj_b]
              exact hsum
            have hex_not_adv : ∃ i ∈ boundarySet D S₁ (F + 1) ∪ boundarySet D S₂ (F + 1),
                i ∉ adv := by
              by_contra hall
              push Not at hall
              have hle := Finset.card_le_card hall
              omega
            obtain ⟨i, hi_u, hi_not_adv⟩ := hex_not_adv
            rcases Finset.mem_union.mp hi_u with hi_b₁ | hi_b₂
            · exact Or.inl ⟨i, hi_b₁, mem_normalNodes_iff.mpr hi_not_adv⟩
            · exact Or.inr ⟨i, hi_b₂, mem_normalNodes_iff.mpr hi_not_adv⟩
        have ht_ge : t_ε ≤ t_ε + l := Nat.le_add_right t_ε l
        obtain ⟨hmax_lt, hmin_gt⟩ := ht_ε (t_ε + l) ht_ge
        have hw_t : ∀ i : V,
            (∀ j ∈ retainedNeighbors D F (state D F adv mal init w (t_ε + l)) i,
              α ≤ w (t_ε + l) i j) ∧
            (∑ j ∈ retainedNeighbors D F (state D F adv mal init w (t_ε + l)) i,
              w (t_ε + l) i j = 1) :=
          fun i ↦ ⟨(hw_all (t_ε + l) i).2.1, (hw_all (t_ε + l) i).2.2⟩
        let S₁' := highSet D F adv mal init w (t_ε + (l + 1)) A_M (epsSeq α ε₀ ε (l + 1))
        let S₂' := lowSet D F adv mal init w (t_ε + (l + 1)) A_m (epsSeq α ε₀ ε (l + 1))
        have hsub₁ : S₁' ∩ normalNodes adv ⊆ S₁ ∩ normalNodes adv := by
          have hraw := highSet_normal_subset_succ hmal hα0 hα1 hη_pos hmax_lt hAM_le hw_t
          simpa only [S₁', S₁, η, epsSeq, Nat.add_assoc] using hraw
        have hsub₂ : S₂' ∩ normalNodes adv ⊆ S₂ ∩ normalNodes adv := by
          have hraw := lowSet_normal_subset_succ hmal hα0 hα1 hη_pos hmin_gt hAm_ge hw_t
          simpa only [S₂', S₂, η, epsSeq, Nat.add_assoc] using hraw
        have hle₁ : (S₁' ∩ normalNodes adv).card ≤ (S₁ ∩ normalNodes adv).card :=
          Finset.card_le_card hsub₁
        have hle₂ : (S₂' ∩ normalNodes adv).card ≤ (S₂ ∩ normalNodes adv).card :=
          Finset.card_le_card hsub₂
        rcases hex_norm with ⟨i, hi_b₁, hi_norm⟩ | ⟨i, hi_b₂, hi_norm⟩
        · obtain ⟨hi_S₁, hbnd₁⟩ := mem_boundarySet_iff.mp hi_b₁
          have hi_drop := high_node_step_bound hmal hα0 hα1 hη_pos hmax_lt hAM_le hw_t
            hi_norm hi_S₁ hbnd₁
          have hi_not_S₁' : i ∉ S₁' ∩ normalNodes adv := by
            intro hmem
            have hgt := mem_highSet_iff.mp (Finset.mem_inter.mp hmem).1
            simp only [epsSeq] at hgt
            dsimp only [η] at hi_drop
            rw [Nat.add_assoc] at hi_drop
            linarith
          have hssub₁ : S₁' ∩ normalNodes adv ⊂ S₁ ∩ normalNodes adv :=
            ⟨hsub₁, fun h ↦ hi_not_S₁' (h (Finset.mem_inter.mpr ⟨hi_S₁, hi_norm⟩))⟩
          have hlt₁ : (S₁' ∩ normalNodes adv).card < (S₁ ∩ normalNodes adv).card :=
            Finset.card_lt_card hssub₁
          dsimp only [S₁', S₂', S₁, S₂, η] at hlt₁ hle₂
          omega
        · obtain ⟨hi_S₂, hbnd₂⟩ := mem_boundarySet_iff.mp hi_b₂
          have hi_rise := low_node_step_bound hmal hα0 hα1 hη_pos hmin_gt hAm_ge hw_t
            hi_norm hi_S₂ hbnd₂
          have hi_not_S₂' : i ∉ S₂' ∩ normalNodes adv := by
            intro hmem
            have hlt := mem_lowSet_iff.mp (Finset.mem_inter.mp hmem).1
            simp only [epsSeq] at hlt
            dsimp only [η] at hi_rise
            rw [Nat.add_assoc] at hi_rise
            linarith
          have hssub₂ : S₂' ∩ normalNodes adv ⊂ S₂ ∩ normalNodes adv :=
            ⟨hsub₂, fun h ↦ hi_not_S₂' (h (Finset.mem_inter.mpr ⟨hi_S₂, hi_norm⟩))⟩
          have hlt₂ : (S₂' ∩ normalNodes adv).card < (S₂ ∩ normalNodes adv).card :=
            Finset.card_lt_card hssub₂
          dsimp only [S₁', S₂', S₁, S₂, η] at hle₁ hlt₂
          omega
    have hN_measure := hstep_measure N (le_refl N)
    have hηN_pos : 0 < epsSeq α ε₀ ε N := epsSeq_pos hN_pos hα0 hα1 hε₀ hε hε_bound (le_refl N)
    obtain ⟨j₁, hj₁_S₁, hj₁_norm⟩ := highSet_normal_nonempty (D := D) (F := F)
      (mal := mal) (init := init) (w := w) hne hηN_pos
      (inf_le_normalMax hcard hmal hwts (t_ε + N))
    obtain ⟨j₂, hj₂_S₂, hj₂_norm⟩ := lowSet_normal_nonempty (D := D) (F := F)
      (mal := mal) (init := init) (w := w) hne hηN_pos
      (normalMin_le_sup hcard hmal hwts (t_ε + N))
    have hc₁ : 1 ≤ (highSet D F adv mal init w (t_ε + N) A_M (epsSeq α ε₀ ε N) ∩
        normalNodes adv).card :=
      Finset.one_le_card.mpr ⟨j₁, Finset.mem_inter.mpr ⟨hj₁_S₁, hj₁_norm⟩⟩
    have hc₂ : 1 ≤ (lowSet D F adv mal init w (t_ε + N) A_m (epsSeq α ε₀ ε N) ∩
        normalNodes adv).card :=
      Finset.one_le_card.mpr ⟨j₂, Finset.mem_inter.mpr ⟨hj₂_S₂, hj₂_norm⟩⟩
    omega
  refine ⟨A_M, fun i hi ↦ ?_⟩
  have hlim_m' : Tendsto (normalMin D F adv mal init w) atTop (nhds A_M) := by
    rwa [hAM_eq_Am]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_m' hlim_M
    (fun t ↦ normalMin_le_of_mem hi t) (fun t ↦ le_normalMax_of_mem hi t)

end SufficiencyTheorem

end Papers.arxiv_2202_13833
