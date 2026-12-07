module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Jaimin Shah, Martina
   Cardone, Christina Fragouli, Wei Mao, Hosein Nikopour, Rath Vannithamby, "Achieving Low
   Latency at Low Outage: Multilevel Coding for mmWave Channels", arXiv:2402.06941 (v1),
   https://arxiv.org/abs/2402.06941v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06941.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Single-Path Packet Reception PMF and Multi-Path Convolution

This module formalizes the channel blockage probability analysis of Dogan et al., *Achieving Low
Latency at Low Outage: Multilevel Coding for mmWave Channels* (`arXiv:2402.06941v1`):
- the Poisson arrival link `ε_j = 1 - exp(-α_j)` (`eq:eps_alpha`, Section III);
- product Bernoulli cylinder probability identities on `BlockageTrace L T`;
- Proposition 1 (`prop:pmf`, Appendix B), giving the exact single-path packet reception PMF
  `P_{X_j}(r)` for `0 ≤ r ≤ T` when `L ≥ T`;
- the closed-form polynomial simplifications (`Appendix C`, eq. (14)), nonnegativity, and
  normalization of `singlePathPMFFun`;
- the canonical `PMF ℕ` construction `singlePathPMF`, multi-path discrete convolution bounds, and
  finite-support outage/reliability identities (`eq:P_X`, Section III).
-/

namespace Papers.arxiv_2402_06941

public section

open scoped BigOperators ENNReal

/-! ## 1. Poisson Arrival Link to Slot Blockage Probability (`eq:eps_alpha`) -/

/-- Under a Poisson blocker arrival distribution with rate `α ≥ 0` per TTI, the probability of
zero blocker arrivals in a slot is `exp(-α)`. -/
theorem poisson_zero_prob (α : ℝ) (hα : 0 ≤ α) :
    (ProbabilityTheory.poissonMeasure (⟨α, hα⟩ : NNReal) {0}).toReal = Real.exp (-α) := by
  let r : NNReal := ⟨α, hα⟩
  change (ProbabilityTheory.poissonMeasure r {0}).toReal = Real.exp (-α)
  rw [ProbabilityTheory.poissonMeasure_singleton r 0]
  simp only [r, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  exact ENNReal.toReal_ofReal (Real.exp_nonneg (-α))

/-- Under a Poisson blocker arrival distribution with rate `α ≥ 0` per TTI, the probability that
at least one blocker interrupts the slot equals `slotBlockageProb α = 1 - exp(-α)`
(`eq:eps_alpha`, Section III). -/
theorem poisson_at_least_one_prob (α : ℝ) (hα : 0 ≤ α) :
    1 - (ProbabilityTheory.poissonMeasure (⟨α, hα⟩ : NNReal) {0}).toReal =
      slotBlockageProb α := by
  rw [poisson_zero_prob α hα, slotBlockageProb_def]

/-! ## 2. Product Bernoulli Cylinder Lemmas on `BlockageTrace L T` -/

/-- Every trace weight `∏_s ω_s^{ε}` is nonnegative when `0 ≤ ε ≤ 1`. -/
theorem traceWeight_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {L T : ℕ}
    (ω : BlockageTrace L T) : 0 ≤ traceWeight ε ω := by
  rw [traceWeight_def]
  refine Finset.prod_nonneg fun s _ => ?_
  split_ifs <;> linarith

/-- The product Bernoulli(`ε`) weights over all traces `BlockageTrace L T` sum to `1`. -/
theorem sum_traceWeight_univ (ε : ℝ) (L T : ℕ) :
    ∑ ω : BlockageTrace L T, traceWeight ε ω = 1 := by
  simp only [traceWeight_def]
  rw [← Fintype.prod_sum (fun (_ : Fin (L - 1 + T)) (b : Bool) => if b then ε else 1 - ε)]
  simp

private def cylinderFactor (ε : ℝ) {N : ℕ} (S_true S_false : Finset (Fin N))
    (s : Fin N) (b : Bool) : ℝ :=
  if s ∈ S_true then (if b then ε else 0)
  else if s ∈ S_false then (if b then 0 else 1 - ε)
  else (if b then ε else 1 - ε)

private lemma prod_cylinderFactor_eq {ε : ℝ} {N : ℕ} {S_true S_false : Finset (Fin N)}
    (hdisj : Disjoint S_true S_false) (ω : Fin N → Bool) :
    (∏ s : Fin N, cylinderFactor ε S_true S_false s (ω s)) =
      if (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false, ω s = false) then
        ∏ s : Fin N, (if ω s then ε else 1 - ε)
      else 0 := by
  split_ifs with h
  · refine Finset.prod_congr rfl fun s _ => ?_
    unfold cylinderFactor
    by_cases ht : s ∈ S_true
    · simp [ht, h.1 s ht]
    · by_cases hf : s ∈ S_false <;> simp [ht, hf, h.2 s]
  · push Not at h
    by_cases ht : ∀ s ∈ S_true, ω s = true
    · obtain ⟨s, hs, hws⟩ := h ht
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        (by simp [cylinderFactor, Finset.disjoint_right.mp hdisj hs, hs,
          Bool.eq_true_of_not_eq_false hws])
    · push Not at ht; obtain ⟨s, hs, hws⟩ := ht
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        (by simp [cylinderFactor, hs, Bool.eq_false_of_not_eq_true hws])

/-- Cylinder product identity: fixing `ω s = true` on `S_true` and `ω s = false` on a disjoint
set `S_false` yields total probability `ε ^ |S_true| * (1 - ε) ^ |S_false|`. -/
theorem sum_traceWeight_cylinder {ε : ℝ} {L T : ℕ}
    {S_true S_false : Finset (Fin (L - 1 + T))} (hdisj : Disjoint S_true S_false) :
    ∑ ω ∈ Finset.univ.filter (fun ω : BlockageTrace L T =>
        (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false, ω s = false)), traceWeight ε ω =
      ε ^ S_true.card * (1 - ε) ^ S_false.card := by
  rw [Finset.sum_filter]
  have hrew :
      (∑ ω : BlockageTrace L T,
        if (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false, ω s = false) then traceWeight ε ω else 0) =
      ∑ ω : BlockageTrace L T, ∏ s : Fin (L - 1 + T), cylinderFactor ε S_true S_false s (ω s) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [traceWeight_def, prod_cylinderFactor_eq hdisj]
  rw [hrew, ← Fintype.prod_sum (cylinderFactor ε S_true S_false)]
  let g : Fin (L - 1 + T) → ℝ := fun s => ∑ b : Bool, cylinderFactor ε S_true S_false s b
  change ∏ s : Fin (L - 1 + T), g s = _
  have hg_true : ∀ s ∈ S_true, g s = ε := fun s hs => by simp [g, cylinderFactor, hs]
  have hg_false : ∀ s ∈ S_false, g s = 1 - ε := fun s hs => by
    have hnt : s ∉ S_true := Finset.disjoint_right.mp hdisj hs
    simp [g, cylinderFactor, hnt, hs]
  have hg_other : ∀ s ∈ (Finset.univ \ (S_true ∪ S_false)), g s = 1 := fun s hs => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hs
    simp [g, cylinderFactor, hs.1, hs.2]
  rw [← Finset.prod_sdiff (Finset.subset_univ (S_true ∪ S_false)),
    Finset.prod_congr rfl hg_other, Finset.prod_const_one, one_mul,
    Finset.prod_union hdisj, Finset.prod_congr rfl hg_true, Finset.prod_congr rfl hg_false,
    Finset.prod_const, Finset.prod_const]

/-- Cylinder product identity with an additional disjoint existential requirement
`∃ s ∈ S_any, ω s = true`. -/
theorem sum_traceWeight_cylinder_exists {ε : ℝ} {L T : ℕ}
    {S_true S_false S_any : Finset (Fin (L - 1 + T))}
    (h12 : Disjoint S_true S_false) (h13 : Disjoint S_true S_any)
    (h23 : Disjoint S_false S_any) :
    ∑ ω ∈ Finset.univ.filter (fun ω : BlockageTrace L T =>
        (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false, ω s = false) ∧
          (∃ s ∈ S_any, ω s = true)), traceWeight ε ω =
      ε ^ S_true.card * (1 - ε) ^ S_false.card * (1 - (1 - ε) ^ S_any.card) := by
  let P_all : BlockageTrace L T → Prop :=
    fun ω => (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false, ω s = false)
  let Q : BlockageTrace L T → Prop := fun ω => ∃ s ∈ S_any, ω s = true
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter P_all) Q (fun ω => traceWeight ε ω)
  have hf1 : (Finset.univ.filter P_all).filter Q =
      Finset.univ.filter (fun ω : BlockageTrace L T =>
        (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false, ω s = false) ∧
          (∃ s ∈ S_any, ω s = true)) := by
    ext ω; simp [P_all, Q, and_assoc]
  have hf2 : (Finset.univ.filter P_all).filter (fun ω => ¬ Q ω) =
      Finset.univ.filter (fun ω : BlockageTrace L T =>
        (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false ∪ S_any, ω s = false)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_all, Q, Finset.mem_union]
    refine ⟨fun ⟨⟨ht, hf⟩, hnq⟩ => ⟨ht, fun s hs => hs.elim (hf s) fun hs2 =>
      Bool.eq_false_iff.mpr fun hst => hnq ⟨s, hs2, hst⟩⟩,
      fun ⟨ht, hfu⟩ => ⟨⟨ht, fun s hs => hfu s (Or.inl hs)⟩, fun ⟨s, hs, hst⟩ => by
        have := hfu s (Or.inr hs); simp [hst] at this⟩⟩
  rw [hf1, hf2] at hsplit
  have h_all : ∑ ω ∈ Finset.univ.filter P_all, traceWeight ε ω =
      ε ^ S_true.card * (1 - ε) ^ S_false.card :=
    sum_traceWeight_cylinder h12
  have h_none : ∑ ω ∈ Finset.univ.filter (fun ω : BlockageTrace L T =>
      (∀ s ∈ S_true, ω s = true) ∧ (∀ s ∈ S_false ∪ S_any, ω s = false)), traceWeight ε ω =
      ε ^ S_true.card * (1 - ε) ^ (S_false.card + S_any.card) := by
    rw [sum_traceWeight_cylinder (Finset.disjoint_union_right.mpr ⟨h12, h13⟩),
      Finset.card_union_of_disjoint h23]
  rw [h_all, h_none, pow_add] at hsplit
  linarith

/-! ## 3. Proposition 1: Single-Path Packet Reception PMF (`prop:pmf`, Appendix B) -/

private lemma card_fin_filter_Ico {N a b : ℕ} (hN : 1 ≤ N) (hb : b ≤ N) :
    (Finset.univ.filter fun s : Fin N => a ≤ s.1 ∧ s.1 < b).card = b - a := by
  have himg : (Finset.univ.filter fun s : Fin N => a ≤ s.1 ∧ s.1 < b) =
      (Finset.Ico a b).image (fun x => (⟨min x (N - 1), by omega⟩ : Fin N)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_Ico, Fin.ext_iff]
    exact ⟨fun h => ⟨s.1, h, by omega⟩, fun ⟨x, hx, hEq⟩ => by omega⟩
  rw [himg, Finset.card_image_of_injOn, Nat.card_Ico]
  intro x hx y hy hxy
  simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
  have hval := congrArg Fin.val hxy; dsimp at hval; omega

private lemma card_fin_filter_cond_eq {N v : ℕ} (P : Prop) [Decidable P] (hP : P → v < N) :
    (Finset.univ.filter fun s : Fin N => P ∧ s.1 = v).card = if P then 1 else 0 := by
  split_ifs with h
  · rw [show (Finset.univ.filter fun s : Fin N => P ∧ s.1 = v) = {⟨v, hP h⟩} by
      ext s; simp [Fin.ext_iff, h], Finset.card_singleton]
  · rw [show (Finset.univ.filter fun s : Fin N => P ∧ s.1 = v) = ∅ by ext s; simp [h],
      Finset.card_empty]

private def posTrueSet (T L r i : ℕ) : Finset (Fin (L - 1 + T)) :=
  Finset.univ.filter fun s : Fin (L - 1 + T) =>
    (0 < i ∧ s.1 = i - 1) ∨ (i < T - r ∧ s.1 = L - 1 + i + r)

private def posFalseSet (T L r i : ℕ) : Finset (Fin (L - 1 + T)) :=
  Finset.univ.filter fun s : Fin (L - 1 + T) => i ≤ s.1 ∧ s.1 < L - 1 + i + r

private lemma posSets_disjoint {T L r i : ℕ} :
    Disjoint (posTrueSet T L r i) (posFalseSet T L r i) := by
  rw [Finset.disjoint_left]; intro s hst hsf
  simp only [posTrueSet, posFalseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hst hsf
  rcases hst with ⟨hi0, hs⟩ | ⟨hir, hs⟩ <;> omega

private lemma card_posTrueSet {T L r i : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (hi : i ≤ T - r) :
    (posTrueSet T L r i).card = min i 1 + min (T - r - i) 1 := by
  have hunion : posTrueSet T L r i =
      (Finset.univ.filter fun s : Fin (L - 1 + T) => 0 < i ∧ s.1 = i - 1) ∪
      (Finset.univ.filter fun s : Fin (L - 1 + T) => i < T - r ∧ s.1 = L - 1 + i + r) := by
    ext s; simp [posTrueSet]
  have hdisj : Disjoint
      (Finset.univ.filter fun s : Fin (L - 1 + T) => 0 < i ∧ s.1 = i - 1)
      (Finset.univ.filter fun s : Fin (L - 1 + T) => i < T - r ∧ s.1 = L - 1 + i + r) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2; simp at hs1 hs2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_fin_filter_cond_eq (0 < i) (fun _ => by omega),
    card_fin_filter_cond_eq (i < T - r) (fun _ => by omega)]
  split_ifs <;> omega

private lemma card_posFalseSet {T L r i : ℕ} (_hT : 1 ≤ T) (hLT : T ≤ L) (hr0 : 0 < r)
    (hrT : r ≤ T) (hi : i ≤ T - r) : (posFalseSet T L r i).card = (r + i) + (L - 1 - i) := by
  have h1 : 1 ≤ L - 1 + T := by omega
  have h2 : L - 1 + i + r ≤ L - 1 + T := by omega
  unfold posFalseSet; rw [card_fin_filter_Ico h1 h2]
  have hiL : i ≤ L - 1 := by omega
  omega

private def posCyl (T L r i : ℕ) (ω : BlockageTrace L T) : Prop :=
  (∀ s ∈ posTrueSet T L r i, ω s = true) ∧ (∀ s ∈ posFalseSet T L r i, ω s = false)

private instance instDecidablePosCyl (T L r i : ℕ) (ω : BlockageTrace L T) :
    Decidable (posCyl T L r i ω) := instDecidableAnd

private lemma unblocked_iff_of_posCyl {T L r i : ℕ} (_hT : 1 ≤ T) (hLT : T ≤ L)
    (hi : i ≤ T - r) {ω : BlockageTrace L T} (hω : posCyl T L r i ω) (k : Fin T) :
    ¬ isSlotBlocked ω k ↔ i ≤ k.1 ∧ k.1 < i + r := by
  rw [isSlotBlocked_iff]
  constructor
  · intro hnb; push Not at hnb; refine ⟨?_, ?_⟩
    · by_contra hlt; have hi0 : 0 < i := by omega
      have htrue := hω.1 ⟨i - 1, by omega⟩ (by simp [posTrueSet, hi0])
      have hfalse := hnb ⟨i - 1, by omega⟩ (by simp; omega) (by simp; omega)
      simp [htrue] at hfalse
    · by_contra hge; have hir : i < T - r := by omega
      have htrue := hω.1 ⟨L - 1 + i + r, by omega⟩ (by simp [posTrueSet, hir])
      have hfalse := hnb ⟨L - 1 + i + r, by omega⟩ (by simp; omega) (by simp; omega)
      simp [htrue] at hfalse
  · rintro ⟨hk1, hk2⟩ ⟨s, hs1, hs2, hst⟩
    have hfalse := hω.2 s (by
      simp only [posFalseSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    simp [hst] at hfalse

private lemma receivedPackets_eq_of_posCyl {T L r i : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L)
    (hrT : r ≤ T) (hi : i ≤ T - r) {ω : BlockageTrace L T} (hω : posCyl T L r i ω) :
    receivedPackets ω = r := by
  rw [receivedPackets_def]
  have hfilt : (Finset.univ.filter fun k : Fin T => ¬ isSlotBlocked ω k) =
      (Finset.univ.filter fun k : Fin T => i ≤ k.1 ∧ k.1 < i + r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      unblocked_iff_of_posCyl hT hLT hi hω k]
  rw [hfilt, card_fin_filter_Ico hT (by omega)]; omega

private lemma existsUnique_posCyl_of_receivedPackets {T L r : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L)
    (hr0 : 0 < r) {ω : BlockageTrace L T} (hω : receivedPackets ω = r) :
    ∃! i ∈ Finset.Icc 0 (T - r), posCyl T L r i ω := by
  let U := Finset.univ.filter (fun k : Fin T => ¬ isSlotBlocked ω k)
  have hUcard : U.card = r := by simpa [U, receivedPackets_def] using hω
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  let kmin := U.min' hUne; let kmax := U.max' hUne
  have hkmin_mem : kmin ∈ U := Finset.min'_mem U hUne
  have hkmax_mem : kmax ∈ U := Finset.max'_mem U hUne
  have hconv : ∀ k : Fin T, kmin ≤ k → k ≤ kmax → k ∈ U := by
    intro k hk1 hk2
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, isSlotBlocked_iff]
      at hkmin_mem hkmax_mem ⊢
    rintro ⟨s, hs1, hs2, hst⟩
    by_cases hsplit : s.1 ≤ L - 1 + kmin.1
    · exact hkmin_mem ⟨s, le_trans hk1 hs1, hsplit, hst⟩
    · exact hkmax_mem ⟨s, by omega, by omega, hst⟩
  have hUeq : U = Finset.Icc kmin kmax := by
    ext k; simp only [Finset.mem_Icc]
    exact ⟨fun hk => ⟨Finset.min'_le U k hk, Finset.le_max' U k hk⟩, fun ⟨h1, h2⟩ => hconv k h1 h2⟩
  have hmax_eq : kmax.1 = kmin.1 + r - 1 := by rw [hUeq, Fin.card_Icc] at hUcard; omega
  have hi_le : kmin.1 ≤ T - r := by omega
  refine ⟨kmin.1, ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi_le⟩, ?_, ?_⟩, ?_⟩
  · intro s hst
    simp only [posTrueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hst
    rcases hst with ⟨hi0, hs⟩ | ⟨hir, hs⟩
    · have hnotU : (⟨kmin.1 - 1, by omega⟩ : Fin T) ∉ U := fun hmem => by
        have hle : kmin.1 ≤ kmin.1 - 1 := Fin.val_fin_le.mp
          (Finset.min'_le U ⟨kmin.1 - 1, by omega⟩ hmem)
        omega
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        isSlotBlocked_iff] at hnotU
      obtain ⟨s', hs1', hs2', hst'⟩ := hnotU
      by_cases heq : s'.1 = kmin.1 - 1
      · rwa [show s = s' from Fin.ext (by omega)]
      · exfalso
        exact (isSlotBlocked_iff ω kmin).not.mp (Finset.mem_filter.mp hkmin_mem).2
          ⟨s', by omega, by omega, hst'⟩
    · have hnotU : (⟨kmin.1 + r, by omega⟩ : Fin T) ∉ U := fun hmem => by
        have hle : kmin.1 + r ≤ kmax.1 := Fin.val_fin_le.mp
          (Finset.le_max' U ⟨kmin.1 + r, by omega⟩ hmem)
        omega
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        isSlotBlocked_iff] at hnotU
      obtain ⟨s', hs1', hs2', hst'⟩ := hnotU
      by_cases heq : s'.1 = L - 1 + kmin.1 + r
      · rwa [show s = s' from Fin.ext (by omega)]
      · exfalso
        exact (isSlotBlocked_iff ω kmax).not.mp (Finset.mem_filter.mp hkmax_mem).2
          ⟨s', by omega, by omega, hst'⟩
  · intro s hsf
    simp only [posFalseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsf
    by_contra hne
    have hst : ω s = true := Bool.eq_true_of_not_eq_false hne
    by_cases hsplit : s.1 ≤ L - 1 + kmin.1
    · exact (isSlotBlocked_iff ω kmin).not.mp (Finset.mem_filter.mp hkmin_mem).2
        ⟨s, hsf.1, hsplit, hst⟩
    · exact (isSlotBlocked_iff ω kmax).not.mp (Finset.mem_filter.mp hkmax_mem).2
        ⟨s, by omega, by omega, hst⟩
  · rintro j ⟨hj, hcyl⟩
    have hj_le : j ≤ T - r := (Finset.mem_Icc.mp hj).2
    have hkmin_in := (unblocked_iff_of_posCyl hT hLT hj_le hcyl kmin).mp
      (Finset.mem_filter.mp hkmin_mem).2
    by_contra hne
    have hj_lt : j < T := by have := kmin.2; omega
    have hj_mem : (⟨j, hj_lt⟩ : Fin T) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (unblocked_iff_of_posCyl hT hLT hj_le hcyl ⟨j, hj_lt⟩).mpr ⟨by simp, by simp; omega⟩⟩
    have hle : kmin.1 ≤ j := Fin.val_fin_le.mp (Finset.min'_le U ⟨j, hj_lt⟩ hj_mem)
    omega

/-- Proposition 1 (`prop:pmf`, positive case): for `0 < r ≤ T ≤ L`, the exact probability of
receiving `r` packets equals `singlePathPosProb T L ε r`. -/
theorem prop_pmf_pos {T L r : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (hr0 : 0 < r) (hrT : r ≤ T)
    (ε : ℝ) :
    traceEventProb ε (fun ω : BlockageTrace L T => receivedPackets ω = r) =
      singlePathPosProb T L ε r := by
  rw [traceEventProb_def, singlePathPosProb_def]
  have hpart : (Finset.univ.filter fun ω : BlockageTrace L T => receivedPackets ω = r) =
      (Finset.Icc 0 (T - r)).biUnion
        (fun i => Finset.univ.filter fun ω : BlockageTrace L T => posCyl T L r i ω) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => let ⟨i, ⟨hi, hc⟩, _⟩ := existsUnique_posCyl_of_receivedPackets hT hLT hr0 h
        ⟨i, hi, hc⟩,
      fun ⟨i, hi, hc⟩ => receivedPackets_eq_of_posCyl hT hLT hrT (Finset.mem_Icc.mp hi).2 hc⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.Icc 0 (T - r))
      (fun i => Finset.univ.filter fun ω : BlockageTrace L T => posCyl T L r i ω) := by
    intro i hi j hj hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro ω hwi hwj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    have hrec := receivedPackets_eq_of_posCyl hT hLT hrT (Finset.mem_Icc.mp hi).2 hwi
    obtain ⟨_, _, huniq⟩ := existsUnique_posCyl_of_receivedPackets hT hLT hr0 hrec
    exact hij ((huniq i ⟨hi, hwi⟩).trans (huniq j ⟨hj, hwj⟩).symm)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ T - r := (Finset.mem_Icc.mp hi).2
  have hcyl : ∑ ω ∈ Finset.univ.filter (fun ω : BlockageTrace L T => posCyl T L r i ω),
      traceWeight ε ω =
      ε ^ (posTrueSet T L r i).card * (1 - ε) ^ (posFalseSet T L r i).card :=
    sum_traceWeight_cylinder posSets_disjoint
  rw [hcyl, card_posTrueSet hT hLT hi_le, card_posFalseSet hT hLT hr0 hrT hi_le, pow_add, pow_add]
  ring

private def zeroTrueSet (T L i : ℕ) : Finset (Fin (L - 1 + T)) :=
  Finset.univ.filter fun s : Fin (L - 1 + T) => i < T ∧ s.1 = L - 1 + i

private def zeroFalseSet (T L i : ℕ) : Finset (Fin (L - 1 + T)) :=
  Finset.univ.filter fun s : Fin (L - 1 + T) => L - 1 ≤ s.1 ∧ s.1 < L - 1 + i

private def zeroAnySet (T L i : ℕ) : Finset (Fin (L - 1 + T)) :=
  Finset.univ.filter fun s : Fin (L - 1 + T) => i - 1 ≤ s.1 ∧ s.1 < L - 1

private def zeroCyl (T L i : ℕ) (ω : BlockageTrace L T) : Prop :=
  (∀ s ∈ zeroTrueSet T L i, ω s = true) ∧
  (∀ s ∈ zeroFalseSet T L i, ω s = false) ∧
  (∃ s ∈ zeroAnySet T L i, ω s = true)

private instance instDecidableZeroCyl (T L i : ℕ) (ω : BlockageTrace L T) :
    Decidable (zeroCyl T L i ω) := instDecidableAnd

private lemma zeroSets_disjoint {T L i : ℕ} (hi1 : 1 ≤ i) :
    Disjoint (zeroTrueSet T L i) (zeroFalseSet T L i) ∧
    Disjoint (zeroTrueSet T L i) (zeroAnySet T L i) ∧
    Disjoint (zeroFalseSet T L i) (zeroAnySet T L i) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro s h1 h2 <;>
    simp only [zeroTrueSet, zeroFalseSet, zeroAnySet, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2 <;> omega

private lemma card_zeroSets {T L i : ℕ} (_hT : 1 ≤ T) (hLT : T ≤ L) (hi1 : 1 ≤ i) (hiT : i ≤ T) :
    (zeroTrueSet T L i).card = min (T - i) 1 ∧
    (zeroFalseSet T L i).card = i ∧
    (zeroAnySet T L i).card = L - i := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zeroTrueSet
    rw [card_fin_filter_cond_eq (i < T) (fun _ => by omega)]
    split_ifs <;> omega
  · unfold zeroFalseSet; rw [card_fin_filter_Ico (by omega) (by omega)]; omega
  · unfold zeroAnySet; rw [card_fin_filter_Ico (by omega) (by omega)]; omega

private lemma receivedPackets_zero_of_head {T L : ℕ} (_hT : 1 ≤ T) (hLT : T ≤ L)
    {ω : BlockageTrace L T} (h0 : ω ⟨L - 1, by omega⟩ = true) :
    receivedPackets ω = 0 := by
  rw [receivedPackets_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ hnb => hnb ((isSlotBlocked_iff ω k).mpr ⟨⟨L - 1, by omega⟩, by simp; omega,
    by simp, h0⟩)

private lemma receivedPackets_zero_of_zeroCyl {T L i : ℕ} (_hT : 1 ≤ T) (hLT : T ≤ L)
    (hiT : i ≤ T) {ω : BlockageTrace L T} (hω : zeroCyl T L i ω) :
    receivedPackets ω = 0 := by
  rw [receivedPackets_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hnb
  by_cases hk : k.1 < i
  · obtain ⟨s, hs, hst⟩ := hω.2.2
    simp only [zeroAnySet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hnb ((isSlotBlocked_iff ω k).mpr ⟨s, by omega, by omega, hst⟩)
  · have hi : i < T := by omega
    exact hnb ((isSlotBlocked_iff ω k).mpr ⟨⟨L - 1 + i, by omega⟩, by simp; omega,
      by simp; omega, hω.1 ⟨L - 1 + i, by omega⟩ (by simp [zeroTrueSet, hi])⟩)

private lemma existsUnique_zeroCyl_of_receivedPackets_zero {T L : ℕ} (hT : 1 ≤ T) (_hLT : T ≤ L)
    {ω : BlockageTrace L T} (hω : receivedPackets ω = 0)
    (h0 : ω ⟨L - 1, by omega⟩ = false) :
    ∃! i ∈ Finset.Icc 1 T, zeroCyl T L i ω := by
  have hall_blk : ∀ k : Fin T, isSlotBlocked ω k := fun k => by
    by_contra hnb
    have hpos : 0 < receivedPackets ω := by
      rw [receivedPackets_def]
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩⟩
    omega
  let S := Finset.univ.filter (fun k : Fin T => ω ⟨L - 1 + k.1, by omega⟩ = true)
  let i := if hS : S.Nonempty then (S.min' hS).1 else T
  have hi1 : 1 ≤ i := by
    dsimp [i]; split_ifs with hS
    · by_contra hlt
      have h0mem : (⟨0, hT⟩ : Fin T) = S.min' hS := Fin.ext (by simp; omega)
      have := (Finset.mem_filter.mp (h0mem ▸ Finset.min'_mem S hS)).2
      simp [h0] at this
    · exact hT
  have hiT : i ≤ T := by
    dsimp [i]; split_ifs with hS
    · exact le_of_lt (S.min' hS).2
    · exact le_rfl
  have hSne_of_lt : i < T → S.Nonempty := fun hi_lt => by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    dsimp [i] at hi_lt; split_ifs at hi_lt with hS
    · rw [hempty] at hS; exact Finset.not_nonempty_empty hS
    · omega
  have hmin_of_lt : ∀ hi_lt : i < T, (S.min' (hSne_of_lt hi_lt)).1 = i := fun hi_lt => by
    dsimp [i]
    split_ifs with hS
    · rfl
    · exact absurd (hSne_of_lt hi_lt) hS
  have hfalse_prefix : ∀ k : Fin T, k.1 < i → ω ⟨L - 1 + k.1, by omega⟩ = false := fun k hk => by
    by_contra hne
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hne⟩
    have hle : (S.min' ⟨k, hmem⟩).1 ≤ k.1 := Fin.val_fin_le.mp (Finset.min'_le S k hmem)
    dsimp [i] at hk
    split_ifs at hk with hS
    · omega
    · exact absurd ⟨k, hmem⟩ hS
  refine ⟨i, ⟨Finset.mem_Icc.mpr ⟨hi1, hiT⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro s hst
    simp only [zeroTrueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hst
    obtain ⟨hi, hs⟩ := hst
    have hmin_eq := hmin_of_lt hi
    rw [show s = ⟨L - 1 + (S.min' (hSne_of_lt hi)).1, by omega⟩ from Fin.ext (by simp; omega)]
    exact (Finset.mem_filter.mp (Finset.min'_mem S (hSne_of_lt hi))).2
  · intro s hsf
    simp only [zeroFalseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsf
    rw [show s = ⟨L - 1 + (s.1 - (L - 1)), by omega⟩ from Fin.ext (by simp; omega)]
    exact hfalse_prefix ⟨s.1 - (L - 1), by omega⟩ (by simp; omega)
  · obtain ⟨s, hs1, hs2, hst⟩ := (isSlotBlocked_iff ω ⟨i - 1, by omega⟩).mp
      (hall_blk ⟨i - 1, by omega⟩)
    simp only at hs1 hs2
    refine ⟨s, ?_, hst⟩
    simp only [zeroAnySet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hs1, ?_⟩
    by_contra hge
    have hfalse := hfalse_prefix ⟨s.1 - (L - 1), by omega⟩ (by simp; omega)
    rw [← show s = ⟨L - 1 + (s.1 - (L - 1)), by omega⟩ from Fin.ext (by simp; omega), hst]
      at hfalse
    simp at hfalse
  · rintro j ⟨hj, hcyl⟩
    obtain ⟨hj1, hjT⟩ := Finset.mem_Icc.mp hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj_lt : j < T := by omega
      have htrue := hcyl.1 ⟨L - 1 + j, by omega⟩ (by simp [zeroTrueSet, hj_lt])
      have hfalse := hfalse_prefix ⟨j, hj_lt⟩ hlt
      simp [htrue] at hfalse
    · have hi_lt : i < T := by omega
      have hmin_eq := hmin_of_lt hi_lt
      have htrue : ω ⟨L - 1 + i, by omega⟩ = true := by
        rw [show (⟨L - 1 + i, by omega⟩ : Fin (L - 1 + T)) =
          ⟨L - 1 + (S.min' (hSne_of_lt hi_lt)).1, by omega⟩ from Fin.ext (by simp; omega)]
        exact (Finset.mem_filter.mp (Finset.min'_mem S (hSne_of_lt hi_lt))).2
      have hfalse := hcyl.2.1 ⟨L - 1 + i, by omega⟩ (by
        simp only [zeroFalseSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      simp [htrue] at hfalse

/-- Proposition 1 (`prop:pmf`, zero case): for `1 ≤ T ≤ L`, the exact probability of receiving
zero packets equals `singlePathZeroProb T L ε`. -/
theorem prop_pmf_zero {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ) :
    traceEventProb ε (fun ω : BlockageTrace L T => receivedPackets ω = 0) =
      singlePathZeroProb T L ε := by
  rw [traceEventProb_def, singlePathZeroProb_def]
  let E := Finset.univ.filter (fun ω : BlockageTrace L T => receivedPackets ω = 0)
  have hsplit := Finset.sum_filter_add_sum_filter_not E
    (fun ω : BlockageTrace L T => ω ⟨L - 1, by omega⟩ = true) (fun ω => traceWeight ε ω)
  have hE1 : E.filter (fun ω : BlockageTrace L T => ω ⟨L - 1, by omega⟩ = true) =
      Finset.univ.filter (fun ω : BlockageTrace L T =>
        (∀ s ∈ ({⟨L - 1, by omega⟩} : Finset (Fin (L - 1 + T))), ω s = true) ∧
        (∀ s ∈ (∅ : Finset (Fin (L - 1 + T))), ω s = false)) := by
    ext ω
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq,
      Finset.notMem_empty, false_implies, implies_true, and_true]
    exact ⟨fun h => h.2, fun h => ⟨receivedPackets_zero_of_head hT hLT h, h⟩⟩
  have hhead_sum : ∑ ω ∈ E.filter (fun ω : BlockageTrace L T => ω ⟨L - 1, by omega⟩ = true),
      traceWeight ε ω = ε := by
    rw [hE1, sum_traceWeight_cylinder (Finset.disjoint_empty_right _)]; simp
  have hE2 : E.filter (fun ω : BlockageTrace L T => ¬ ω ⟨L - 1, by omega⟩ = true) =
      (Finset.Icc 1 T).biUnion
        (fun i => Finset.univ.filter fun ω : BlockageTrace L T => zeroCyl T L i ω) := by
    ext ω; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Bool.not_eq_true]
    exact ⟨fun ⟨hrec, h0⟩ =>
        let ⟨i, ⟨hi, hc⟩, _⟩ := existsUnique_zeroCyl_of_receivedPackets_zero hT hLT hrec h0
        ⟨i, hi, hc⟩,
      fun ⟨i, hi, hc⟩ => ⟨receivedPackets_zero_of_zeroCyl hT hLT (Finset.mem_Icc.mp hi).2 hc,
        hc.2.1 ⟨L - 1, by omega⟩ (by
          simp only [zeroFalseSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have := (Finset.mem_Icc.mp hi).1; omega)⟩⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.Icc 1 T)
      (fun i => Finset.univ.filter fun ω : BlockageTrace L T => zeroCyl T L i ω) := by
    intro i hi j hj hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro ω hwi hwj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    obtain ⟨hi1, hiT⟩ := Finset.mem_Icc.mp hi
    have hrec := receivedPackets_zero_of_zeroCyl hT hLT hiT hwi
    have h0 := hwi.2.1 ⟨L - 1, by omega⟩ (by
      simp only [zeroFalseSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    obtain ⟨_, _, huniq⟩ := existsUnique_zeroCyl_of_receivedPackets_zero hT hLT hrec h0
    exact hij ((huniq i ⟨hi, hwi⟩).trans (huniq j ⟨hj, hwj⟩).symm)
  rw [← hsplit, hhead_sum, hE2, Finset.sum_biUnion hdisj]
  congr 1; refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi1, hiT⟩ := Finset.mem_Icc.mp hi
  obtain ⟨d12, d13, d23⟩ := zeroSets_disjoint hi1
  obtain ⟨c1, c2, c3⟩ := card_zeroSets hT hLT hi1 hiT
  dsimp only [zeroCyl]
  rw [sum_traceWeight_cylinder_exists d12 d13 d23, c1, c2, c3]; ring

/-- Proposition 1 (`prop:pmf`, unified): for all `0 ≤ r ≤ T ≤ L` with `1 ≤ T`, the exact packet
reception probability equals `singlePathPMFFun T L ε r`. -/
theorem prop_pmf {T L r : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (hrT : r ≤ T) (ε : ℝ) :
    traceEventProb ε (fun ω : BlockageTrace L T => receivedPackets ω = r) =
      singlePathPMFFun T L ε r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [singlePathPMFFun_zero]; exact prop_pmf_zero hT hLT ε
  · rw [singlePathPMFFun_pos_of_le hr0 hrT]; exact prop_pmf_pos hT hLT hr0 hrT ε

/-! ## 4. Closed-Form Polynomial Simplifications (`Appendix C` eq. (14)) & Normalization -/

private lemma singlePathZeroProb_succ_sub {T L : ℕ} (hT : 1 ≤ T) (hTL : T + 1 ≤ L) (ε : ℝ) :
    singlePathZeroProb (T + 1) L ε - singlePathZeroProb T L ε = -ε * (1 - ε) ^ L := by
  rw [singlePathZeroProb_def, singlePathZeroProb_def]
  have hIcc1 : Finset.Icc 1 (T + 1) = insert (T + 1) (insert T (Finset.Icc 1 (T - 1))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 1 T = insert T (Finset.Icc 1 (T - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc1, hIcc2, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega)]
  have hrest :
      (∑ i ∈ Finset.Icc 1 (T - 1),
        (1 - ε) ^ i * ε ^ min (T + 1 - i) 1 * (1 - (1 - ε) ^ (L - i))) =
      (∑ i ∈ Finset.Icc 1 (T - 1),
        (1 - ε) ^ i * ε ^ min (T - i) 1 * (1 - (1 - ε) ^ (L - i))) :=
    Finset.sum_congr rfl fun i hi => by
      have hi_le : i ≤ T - 1 := (Finset.mem_Icc.mp hi).2
      rw [show min (T + 1 - i) 1 = 1 by omega, show min (T - i) 1 = 1 by omega]
  rw [hrest, show min (T + 1 - T) 1 = 1 by omega, show min (T - T) 1 = 0 by omega,
    show min (T + 1 - (T + 1)) 1 = 0 by omega]
  simp only [pow_zero, pow_one, mul_one]
  have hp1 : (1 - ε) ^ (T + 1) * (1 - (1 - ε) ^ (L - (T + 1))) =
      (1 - ε) ^ (T + 1) - (1 - ε) ^ L := by
    rw [mul_sub, mul_one, ← pow_add, show T + 1 + (L - (T + 1)) = L by omega]
  have hp3 : (1 - ε) ^ T * (1 - (1 - ε) ^ (L - T)) = (1 - ε) ^ T - (1 - ε) ^ L := by
    rw [mul_sub, mul_one, ← pow_add, show T + (L - T) = L by omega]
  have hp2 : (1 - ε) ^ T * ε * (1 - (1 - ε) ^ (L - T)) =
      ε * (1 - ε) ^ T - ε * (1 - ε) ^ L := by
    calc (1 - ε) ^ T * ε * (1 - (1 - ε) ^ (L - T)) =
        ε * ((1 - ε) ^ T * (1 - (1 - ε) ^ (L - T))) := by ring
      _ = ε * ((1 - ε) ^ T - (1 - ε) ^ L) := by rw [hp3]
      _ = ε * (1 - ε) ^ T - ε * (1 - ε) ^ L := by ring
  rw [hp1, hp2, hp3, pow_succ]; ring

/-- Closed-form polynomial expression for `P_{X_j}(0)` (`Appendix C` eq. (14)):
`P_{X_j}(0) = 1 - ε (T - 1) (1 - ε)^L - (1 - ε)^L`. -/
theorem singlePathZeroProb_closed {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ) :
    singlePathZeroProb T L ε = 1 - ε * ((T : ℝ) - 1) * (1 - ε) ^ L - (1 - ε) ^ L := by
  induction T, hT using Nat.le_induction with
  | base =>
    rw [singlePathZeroProb_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.zero_min, pow_zero,
      pow_one, mul_one, Nat.cast_one]
    rw [mul_sub, mul_one, ← pow_succ' (1 - ε) (L - 1), show L - 1 + 1 = L by omega]; ring
  | succ T hT ih =>
    have hstep := singlePathZeroProb_succ_sub hT hLT ε
    have ih' := ih (Nat.le_of_succ_le hLT)
    push_cast; linarith

/-- Closed-form polynomial expression for `P_{X_j}(r)` when `0 < r < T` (`Appendix C`). -/
theorem singlePathPosProb_lt_closed {T L r : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L)
    (hr0 : 0 < r) (hrT : r < T) (ε : ℝ) :
    singlePathPosProb T L ε r =
      (2 * ε + ((T - r - 1 : ℕ) : ℝ) * ε ^ 2) * (1 - ε) ^ (L + r - 1) := by
  rw [singlePathPosProb_def]
  have hfactor : ∀ i ∈ Finset.Icc 0 (T - r),
      (1 - ε) ^ (r + i) * ε ^ min (T - r - i) 1 * (1 - ε) ^ (L - 1 - i) * ε ^ min i 1 =
      (ε ^ min (T - r - i) 1 * ε ^ min i 1) * (1 - ε) ^ (L + r - 1) := fun i hi => by
    have hi_le : i ≤ T - r := (Finset.mem_Icc.mp hi).2
    calc (1 - ε) ^ (r + i) * ε ^ min (T - r - i) 1 * (1 - ε) ^ (L - 1 - i) * ε ^ min i 1 =
        (ε ^ min (T - r - i) 1 * ε ^ min i 1) *
          ((1 - ε) ^ (r + i) * (1 - ε) ^ (L - 1 - i)) := by ring
      _ = (ε ^ min (T - r - i) 1 * ε ^ min i 1) * (1 - ε) ^ (L + r - 1) := by
        rw [← pow_add (1 - ε) (r + i) (L - 1 - i), show (r + i) + (L - 1 - i) = L + r - 1 by omega]
  rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]; congr 1
  have hIcc : Finset.Icc 0 (T - r) =
      insert 0 (insert (T - r) (Finset.Icc 1 (T - r - 1))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0ne : (0 : ℕ) ∉ insert (T - r) (Finset.Icc 1 (T - r - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert h0ne, Finset.sum_insert (by simp; omega)]
  have hmid : (∑ i ∈ Finset.Icc 1 (T - r - 1), ε ^ min (T - r - i) 1 * ε ^ min i 1) =
      ((T - r - 1 : ℕ) : ℝ) * ε ^ 2 := by
    have hterm : ∀ i ∈ Finset.Icc 1 (T - r - 1),
        ε ^ min (T - r - i) 1 * ε ^ min i 1 = ε ^ 2 := fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      rw [show min (T - r - i) 1 = 1 by omega, show min i 1 = 1 by omega]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  simp only [Nat.sub_zero, Nat.zero_min, pow_zero, pow_one, mul_one, one_mul,
    show min (T - r - (T - r)) 1 = 0 by omega, show min (T - r) 1 = 1 by omega, hmid]; ring

/-- Closed-form monomial expression for `P_{X_j}(T)` (`Appendix C`):
`P_{X_j}(T) = (1 - ε)^{T + L - 1}`. -/
theorem singlePathPosProb_top_closed {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ) :
    singlePathPosProb T L ε T = (1 - ε) ^ (T + L - 1) := by
  rw [singlePathPosProb_def]
  simp only [Nat.sub_self, Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, add_zero,
    Nat.zero_min, pow_zero, mul_one]
  rw [← pow_add (1 - ε) T (L - 1), show T + (L - 1) = T + L - 1 by omega]

/-- Every entry `singlePathPMFFun T L ε r` is nonnegative when `1 ≤ T ≤ L` and `0 ≤ ε ≤ 1`. -/
theorem singlePathPMFFun_nonneg {T L r : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : 0 ≤ singlePathPMFFun T L ε r := by
  by_cases hrT : r ≤ T
  · rw [← prop_pmf hT hLT hrT ε, traceEventProb_def]
    exact Finset.sum_nonneg fun ω _ => traceWeight_nonneg hε0 hε1 ω
  · rw [singlePathPMFFun_of_gt (Nat.lt_of_not_le hrT)]

/-- Normalization of the single-path PMF formula: `∑_{r=0}^T singlePathPMFFun T L ε r = 1`. -/
theorem sum_singlePathPMFFun {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ) :
    ∑ r ∈ Finset.range (T + 1), singlePathPMFFun T L ε r = 1 := by
  have hcongr : ∀ r ∈ Finset.range (T + 1),
      singlePathPMFFun T L ε r =
        ∑ ω ∈ Finset.univ.filter (fun ω : BlockageTrace L T => receivedPackets ω = r),
          traceWeight ε ω := by
    intro r hr
    have hrT : r ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← prop_pmf hT hLT hrT ε, traceEventProb_def]
  rw [Finset.sum_congr rfl hcongr,
    Finset.sum_fiberwise_of_maps_to (fun ω _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (receivedPackets_le ω)))]
  exact sum_traceWeight_univ ε L T

/-! ## 5. Canonical `PMF ℕ` and Multi-Path Convolution (`eq:P_X`, Section III) -/

/-- Canonical `PMF ℕ` representing the number of received packets `X_j` on a single path
with code duration `T`, blockage duration `L ≥ T`, and slot blockage probability `ε ∈ [0, 1]`. -/
noncomputable def singlePathPMF (T L : ℕ) (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF ℕ :=
  PMF.ofFinset (fun r => ENNReal.ofReal (singlePathPMFFun T L ε r)) (Finset.range (T + 1))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => singlePathPMFFun_nonneg hT hLT hε0 hε1),
        sum_singlePathPMFFun hT hLT ε, ENNReal.ofReal_one])
    (fun r hr => by
      have hgt : T < r := by simp only [Finset.mem_range, not_lt] at hr; omega
      rw [singlePathPMFFun_of_gt hgt ε, ENNReal.ofReal_zero])

@[simp]
theorem singlePathPMF_apply (T L : ℕ) (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (r : ℕ) :
    (singlePathPMF T L hT hLT ε hε0 hε1 r).toReal = singlePathPMFFun T L ε r := by
  rw [singlePathPMF, PMF.ofFinset_apply]
  exact ENNReal.toReal_ofReal (singlePathPMFFun_nonneg hT hLT hε0 hε1)

/-- `singlePathPMF` vanishes strictly above `T`. -/
theorem singlePathPMF_eq_zero_of_gt (T L : ℕ) (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {r : ℕ} (hr : T < r) :
    singlePathPMF T L hT hLT ε hε0 hε1 r = 0 := by
  rw [singlePathPMF, PMF.ofFinset_apply, singlePathPMFFun_of_gt hr ε, ENNReal.ofReal_zero]

private lemma pmfConv_apply_ennreal (p q : PMF ℕ) (r : ℕ) :
    pmfConv p q r = ∑ a ∈ Finset.range (r + 1), p a * q (r - a) := by
  rw [pmfConv_def, PMF.bind_apply]
  have hinner : ∀ a : ℕ, p a * (q.bind fun b => PMF.pure (a + b)) r =
      if a ≤ r then p a * q (r - a) else 0 := fun a => by
    rw [PMF.bind_apply]; split_ifs with har
    · congr 1; rw [tsum_eq_single (r - a)]
      · simp [PMF.pure_apply, Nat.add_sub_of_le har]
      · exact fun b hb => by simp [PMF.pure_apply, show r ≠ a + b by omega]
    · rw [(tsum_eq_zero_iff).mpr fun b => by simp [PMF.pure_apply, show r ≠ a + b by omega],
        mul_zero]
  simp_rw [hinner]
  rw [tsum_eq_sum (s := Finset.range (r + 1))]
  · exact Finset.sum_congr rfl fun a ha => by
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)]
  · exact fun a ha => by
      simp [show ¬ a ≤ r by simp only [Finset.mem_range, not_lt] at ha; omega]

/-- Discrete convolution formula for `pmfConv p q` on `ℕ` (`eq:P_X`). -/
theorem pmfConv_apply (p q : PMF ℕ) (r : ℕ) :
    (pmfConv p q r).toReal =
      ∑ a ∈ Finset.range (r + 1), (p a).toReal * (q (r - a)).toReal := by
  rw [pmfConv_apply_ennreal, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top q (r - a)))]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul

/-- If `p` is supported on `[0, M]` and `q` on `[0, N]`, then `pmfConv p q` vanishes above
`M + N`. -/
theorem pmfConv_eq_zero_of_gt {p q : PMF ℕ} {M N r : ℕ}
    (hp : ∀ a > M, p a = 0) (hq : ∀ b > N, q b = 0) (hr : M + N < r) :
    pmfConv p q r = 0 := by
  rw [pmfConv_apply_ennreal]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a > M
  · simp [hp a ha]
  · simp [hq (r - a) (by omega)]

/-- If each of `H` path PMFs is supported on `[0, T]`, then `multiPathPMF H P` vanishes above
`H * T`. -/
theorem multiPathPMF_eq_zero_of_gt (H T : ℕ) (P : Fin H → PMF ℕ)
    (hP : ∀ j r, T < r → P j r = 0) {r : ℕ} (hr : H * T < r) :
    multiPathPMF H P r = 0 := by
  induction H generalizing r with
  | zero =>
    rw [multiPathPMF_zero, PMF.pure_apply]
    simp [Nat.ne_of_gt (by simpa using hr)]
  | succ H ih =>
    rw [multiPathPMF_succ]
    exact pmfConv_eq_zero_of_gt (fun a ha => hP 0 a ha)
      (fun b hb => ih (fun j => P j.succ) (fun j s hs => hP j.succ s hs) hb)
      (by rw [Nat.succ_mul] at hr; omega)

private lemma sum_pmf_toReal_eq_one {Q : PMF ℕ} {N : ℕ} (hQ : ∀ r > N, Q r = 0) :
    ∑ r ∈ Finset.range (N + 1), (Q r).toReal = 1 := by
  have htsum : ∑' r : ℕ, Q r = 1 := Q.tsum_coe
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun r hr =>
    hQ r (by simp only [Finset.mem_range, not_lt] at hr; omega))] at htsum
  simpa [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top Q _)] using
    congrArg ENNReal.toReal htsum

/-- Total probability mass of `multiPathPMF H P` over `[0, H * T]` equals `1`. -/
theorem sum_multiPathPMF_eq_one (H T : ℕ) (P : Fin H → PMF ℕ)
    (hP : ∀ j r, T < r → P j r = 0) :
    ∑ r ∈ Finset.range (H * T + 1), (multiPathPMF H P r).toReal = 1 :=
  sum_pmf_toReal_eq_one (fun _ hr => multiPathPMF_eq_zero_of_gt H T P hP hr)

/-- For a `PMF ℕ` supported on `[0, N]` and `k ≤ N + 1`, reliability equals `∑_{r=k}^N P(r)`. -/
theorem successProb_eq_sum_Icc {P : PMF ℕ} {N k : ℕ}
    (hP : ∀ r > N, P r = 0) (hk : k ≤ N + 1) :
    successProb P k = ∑ r ∈ Finset.Icc k N, (P r).toReal := by
  rw [successProb_def, outageProb_def]
  have htot := sum_pmf_toReal_eq_one hP
  have hunion : Finset.range (N + 1) = Finset.range k ∪ Finset.Icc k N := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc k N) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Icc] at hr1 hr2; omega
  rw [hunion, Finset.sum_union hdisj] at htot
  linarith

/-- For a `PMF ℕ` supported on `[0, N]`, any threshold `k > N` has outage probability `1`. -/
theorem outageProb_eq_one_of_gt {P : PMF ℕ} {N k : ℕ}
    (hP : ∀ r > N, P r = 0) (hk : N < k) :
    outageProb P k = 1 := by
  rw [outageProb_def, ← sum_pmf_toReal_eq_one hP]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hk)) fun r _ hrn => ?_
  have hgt : r > N := by simp only [Finset.mem_range, not_lt] at hrn; omega
  rw [hP r hgt, ENNReal.toReal_zero]

end

end Papers.arxiv_2402_06941
