module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29627.AlternatingOptimization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall Alternating Optimization Framework and Benchmark Validation

This module formalizes Algorithm 5 (the overall alternating optimization framework) and the
Section IV non-vacuous multi-waveguide PTFE intended-domain benchmark instantiations for
Li, Sun, Hou, Li, Liu, and Nallanathan (*Rate Maximization for Multi-Waveguide PASS: A
Hierarchical User Scheduling and Joint Optimization Framework*, `arXiv:2605.29627v1`).

## Main declarations

- `uniformMidSectionPaPos`, `isSeqPositions_uniformMidSectionPaPos`, `equalPowerInit`,
  `powerBudgetLeft_equalPowerInit_eq`, `canonicalOrthogonalSlot`,
  `orthogonal_canonicalOrthogonalSlot`: Algorithm 5 middle-section uniform PA initialization,
  equal waveguide power initialization, and orthogonal TDMA time-slot construction.
- `IsPowerScaChain`, `IsAoStep`, `aoStep_feasible_and_mono`, `ao_feasible_monotone_converges`:
  Preservation of joint feasibility, monotonic sum-rate ascent, and convergence of the overall
  alternating optimization algorithm.
- `benchmarkUserXY`, `benchmarkPassGeometry_ao_init_feasible`, `ptfePosMinRateGeom`,
  `multiWaveguide_ptfe_posMinRate_ao_witness`,
  `multiWaveguide_ptfe_posMinRate_nontrivial_ao_witness`: Non-vacuous multi-waveguide PTFE
  intended-domain instantiations (`M = 3, N = 5, T = 3`, strictly positive `R_{\min}`, dissipative
  waveguide propagation, and non-constant `paSweep` iterates).
- `husOrthogonalSlotAlg`, `husOrthogonalSlotAlg_spec`,
  `erratum6_hus_inSlotSelection_not_orthogonal`: Orthogonality-preserving HUS slot-selection
  wrapper for Algorithm 5 and 4-user, 2-waveguide, 2-slot counterexample showing that Problems
  `(27)`, `(31)`, `(35)` and Algorithm 2 omit Section II-C cross-waveguide orthogonality.

## Source correspondence (`arXiv:2605.29627v1`)

- Section III-B.2 / Section II-C (Problems `(27)`, `(31)`, `(35)` and Algorithm 2 vs. Section II-C
  orthogonality): `husOrthogonalSlotAlg`, `husOrthogonalSlotAlg_spec`, and
  `erratum6_hus_inSlotSelection_not_orthogonal`.
- Section III-D and Algorithm 5: `uniformMidSectionPaPos`,
  `equalPowerInit`, `IsAoStep`, `aoStep_feasible_and_mono`, and `ao_feasible_monotone_converges`.
- Section IV benchmark configuration: `benchmarkPassGeometry_ao_init_feasible`,
  `multiWaveguide_ptfe_posMinRate_ao_witness`, and
  `multiWaveguide_ptfe_posMinRate_nontrivial_ao_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

private lemma exists_unique_one_of_binary_ofw {α : Type*} [Fintype α] (f : α → ℝ)
    (h01 : ∀ a, f a = 0 ∨ f a = 1) (hsum : ∑ a, f a = 1) : ∃ a, f a = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ a, f a = 0 := fun a => (h01 a).resolve_right (hnone a)
  have : (∑ a, f a) = 0 := Finset.sum_eq_zero fun a _ => hzero a
  linarith

private lemma activeSigPow_nonneg_ofw {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ activeSigPow H m_of w k := by
  rw [activeSigPow_def]; exact sq_nonneg _

private lemma activeInterfPlusNoise_pos_ofw {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    {σSq : ℝ} (hσ : 0 < σSq) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 < activeInterfPlusNoise H m_of t_of κ σSq w k := by
  rw [activeInterfPlusNoise_def]
  linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖]

/-! ### Algorithm 5 Initialization and Orthogonal Slot Construction -/

/-- Middle-section uniform PA position initialization from Algorithm 5: distributes `N` PAs
uniformly at subinterval midpoints inside `[D / 4, 3 D / 4]`. -/
noncomputable def uniformMidSectionPaPos (D : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  D / 4 + ((2 * (n.val : ℝ) + 1) / (4 * (N : ℝ))) * D

/-- Definitional unfolding lemma for `uniformMidSectionPaPos`. -/
theorem uniformMidSectionPaPos_def (D : ℝ) (N : ℕ) (n : Fin N) :
    uniformMidSectionPaPos D N n = D / 4 + ((2 * (n.val : ℝ) + 1) / (4 * (N : ℝ))) * D := rfl

/-- Every coordinate of `uniformMidSectionPaPos D N` lies strictly in `(D / 4, 3 D / 4)` when
`0 < D` and `0 < N`. -/
theorem uniformMidSectionPaPos_mem_Ioo {D : ℝ} (hD : 0 < D) {N : ℕ} (hN : 0 < N) (n : Fin N) :
    uniformMidSectionPaPos D N n ∈ Set.Ioo (D / 4) (3 * D / 4) := by
  rw [uniformMidSectionPaPos_def, Set.mem_Ioo]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn_nn : (0 : ℝ) ≤ n.val := Nat.cast_nonneg _
  have hn_le : (n.val : ℝ) + 1 ≤ N := by exact_mod_cast (n.isLt : n.val + 1 ≤ N)
  refine ⟨?_, ?_⟩
  · have hterm : 0 < ((2 * (n.val : ℝ) + 1) / (4 * (N : ℝ))) * D := by positivity
    linarith
  · have hfrac : (2 * (n.val : ℝ) + 1) / (4 * (N : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmul : ((2 * (n.val : ℝ) + 1) / (4 * (N : ℝ))) * D < (1 / 2) * D :=
      mul_lt_mul_of_pos_right hfrac hD
    linarith

/-- Every coordinate of `uniformMidSectionPaPos D N` lies in `[D / 4, 3 D / 4]`. -/
theorem uniformMidSectionPaPos_mem_Icc {D : ℝ} (hD : 0 < D) {N : ℕ} (hN : 0 < N) (n : Fin N) :
    uniformMidSectionPaPos D N n ∈ Set.Icc (D / 4) (3 * D / 4) :=
  Set.Ioo_subset_Icc_self (uniformMidSectionPaPos_mem_Ioo hD hN n)

/-- Whenever `0 < D` and every PA coupling length satisfies `L n \le D / (2 N)`,
`uniformMidSectionPaPos D N` satisfies the sequential placement constraint `IsSeqPositions`. -/
theorem isSeqPositions_uniformMidSectionPaPos {N : ℕ} (L : Fin N → ℝ) {D : ℝ} (hD : 0 < D)
    (hL : ∀ n : Fin N, L n ≤ D / (2 * (N : ℝ))) :
    IsSeqPositions N L D (uniformMidSectionPaPos D N) := by
  intro hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hL ⟨0, hN⟩
    have hcomp : D / (2 * (N : ℝ)) ≤ uniformMidSectionPaPos D N ⟨0, hN⟩ := by
      rw [uniformMidSectionPaPos_def]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      have hdiff : D / 4 + 1 / (4 * (N : ℝ)) * D - D / (2 * (N : ℝ)) =
          ((N : ℝ) - 1) * D / (4 * (N : ℝ)) := by field_simp; ring
      have hnn : 0 ≤ ((N : ℝ) - 1) * D / (4 * (N : ℝ)) :=
        div_nonneg (mul_nonneg (by linarith) hD.le) (by positivity)
      linarith
    exact h0.trans hcomp
  · have hmem := uniformMidSectionPaPos_mem_Icc hD hN ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    linarith [hmem.2]
  · intro i
    have hi := hL ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    have hstep : uniformMidSectionPaPos D N ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        uniformMidSectionPaPos D N ⟨i.val, Nat.lt_trans i.isLt (Nat.sub_lt hN Nat.one_pos)⟩ =
        D / (2 * (N : ℝ)) := by
      simp only [uniformMidSectionPaPos_def, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    linarith

/-- Equal-power initialization `w_{k,m}^{(0)} = \sqrt{P / M}` from Algorithm 5. -/
noncomputable def equalPowerInit (K M : ℕ) (P : ℝ) (_k : Fin K) (_m : Fin M) : ℂ :=
  ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ)

/-- Entrywise unfolding lemma for `equalPowerInit`. -/
@[simp, grind =]
theorem equalPowerInit_apply (K M : ℕ) (P : ℝ) (k : Fin K) (m : Fin M) :
    equalPowerInit K M P k m = ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) := rfl

/-- Exact per-slot power usage of `equalPowerInit` under any orthogonal binary schedule:
`powerBudgetLeft ... = P` for every slot `t` when `0 \le P` and `0 < M`. -/
theorem powerBudgetLeft_equalPowerInit_eq (g : PassGeometry) {P : ℝ} (hP : 0 ≤ P)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (t : Fin g.T) :
    powerBudgetLeft g.numUsers g.M g.T (equalPowerInit g.numUsers g.M P) δM δT t = P := by
  rw [powerBudgetLeft_eq_active g _ δM δT hδM hδT horth t]
  have hterm : ∀ m : Fin g.M,
      ‖equalPowerInit g.numUsers g.M P (scheduledActiveUser g δM δT m t) m‖ ^ 2 =
        P / (g.M : ℝ) := fun m => by
    rw [equalPowerInit_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg hP (Nat.cast_nonneg g.M))]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ P (Nat.cast_ne_zero.mpr g.hM.ne')

/-- Equal-power initialization satisfies `IsPowerBudgetFeasible` (`C3`) under any orthogonal
binary schedule whenever `0 \le P`. -/
theorem isPowerBudgetFeasible_equalPowerInit (g : PassGeometry) {P : ℝ} (hP : 0 ≤ P)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1) :
    IsPowerBudgetFeasible (scheduledActiveUser g δM δT) P (equalPowerInit g.numUsers g.M P) :=
  (isPowerBudgetFeasible_iff_powerBudgetLeft g _ δM δT hδM hδT horth P).mpr fun t =>
    (powerBudgetLeft_equalPowerInit_eq g hP δM δT hδM hδT horth t).le

/-- Set of users assigned to waveguide `m` under binary pairing matrix `δM`. -/
noncomputable def waveguidePairedFinset {K M : ℕ} (δM : Fin K → Fin M → ℝ) (m : Fin M) :
    Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun k : Fin K => δM k m = 1

private lemma waveguidePairedFinset_card {K M T : ℕ} {δM : Fin K → Fin M → ℝ}
    (hδM : IsBinaryBipartiteAssign K M T δM) (m : Fin M) :
    (waveguidePairedFinset δM m).card = T := by
  classical
  have hM' := (isBinaryBipartiteAssign_def K M T δM).mp hδM
  have hsum : (∑ k : Fin K, δM k m) = ((waveguidePairedFinset δM m).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hcongr : ∀ k : Fin K,
        δM k m = if k ∈ waveguidePairedFinset δM m then (1 : ℝ) else 0 := fun k => by
      simp only [waveguidePairedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h1
      · exact h1
      · exact (hM'.1 k m).resolve_right h1
    simp_rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]
  have hcast : ((waveguidePairedFinset δM m).card : ℝ) = (T : ℝ) := hsum.symm.trans (hM'.2.2 m)
  exact Nat.cast_injective hcast

/-- Zero-based rank of user `k` among all users paired with waveguide `m` under `δM`. -/
noncomputable def pairedRank {K M : ℕ} (δM : Fin K → Fin M → ℝ) (m : Fin M)
    (k : Fin K) : ℕ :=
  ((waveguidePairedFinset δM m).filter fun u : Fin K => u < k).card

private lemma pairedRank_lt_card {K M : ℕ} (δM : Fin K → Fin M → ℝ) (m : Fin M)
    {k : Fin K} (hk : k ∈ waveguidePairedFinset δM m) :
    pairedRank δM m k < (waveguidePairedFinset δM m).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
    ⟨k, hk, fun hmem => lt_irrefl k (Finset.mem_filter.mp hmem).2⟩)

private lemma pairedRank_injOn {K M : ℕ} (δM : Fin K → Fin M → ℝ) (m : Fin M) :
    Set.InjOn (pairedRank δM m) ↑(waveguidePairedFinset δM m) := by
  intro a ha b hb hEq
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hlt : pairedRank δM m a < pairedRank δM m b :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, fun h => lt_irrefl a (Finset.mem_filter.mp h).2⟩)
    · exact False.elim (lt_irrefl _ (hEq ▸ hlt))
    · intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans hu.2 hab⟩
  · rfl
  · have hlt : pairedRank δM m b < pairedRank δM m a :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hba⟩, fun h => lt_irrefl b (Finset.mem_filter.mp h).2⟩)
    · exact False.elim (lt_irrefl _ (hEq ▸ hlt))
    · intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans hu.2 hba⟩

private lemma exists_unique_pairedRank {K M T : ℕ} {δM : Fin K → Fin M → ℝ}
    (hδM : IsBinaryBipartiteAssign K M T δM) (m : Fin M) (t : Fin T) :
    ∃! k : Fin K, k ∈ waveguidePairedFinset δM m ∧ pairedRank δM m k = t.val := by
  have hcard : (waveguidePairedFinset δM m).card = T := waveguidePairedFinset_card hδM m
  let s := waveguidePairedFinset δM m
  let f : s → Fin T := fun x => ⟨pairedRank δM m x.1, hcard ▸ pairedRank_lt_card δM m x.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    have hval : pairedRank δM m a = pairedRank δM m b := congrArg Fin.val hEq
    exact Subtype.ext (pairedRank_injOn δM m ha hb hval)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [s, hcard]⟩
  obtain ⟨⟨k, hk⟩, hfk⟩ := hbij.2 t
  refine ⟨k, ⟨hk, congrArg Fin.val hfk⟩, fun k' ⟨hk', hrk'⟩ => ?_⟩
  have hfk' : f ⟨k', hk'⟩ = f ⟨k, hk⟩ := Fin.ext (hrk'.trans (congrArg Fin.val hfk).symm)
  exact congrArg Subtype.val (@hinj ⟨k', hk'⟩ ⟨k, hk⟩ hfk')

/-- Canonical orthogonal slot assignment derived from any binary waveguide-user pairing `δM`:
assigns user `k` to its rank among users paired with `scheduledWaveguide hM δM k`, guaranteeing
both `IsBinarySlotAssign` and `∀ m t, ∑ k, δM k m * δT k t = 1`. -/
noncomputable def canonicalOrthogonalSlot {K M T : ℕ} (hM : 0 < M)
    (δM : Fin K → Fin M → ℝ) (k : Fin K) (t : Fin T) : ℝ :=
  if pairedRank δM (scheduledWaveguide hM δM k) k = t.val then 1 else 0

/-- Entrywise unfolding lemma for `canonicalOrthogonalSlot`. -/
theorem canonicalOrthogonalSlot_def {K M T : ℕ} (hM : 0 < M)
    (δM : Fin K → Fin M → ℝ) (k : Fin K) (t : Fin T) :
    canonicalOrthogonalSlot hM δM k t =
      if pairedRank δM (scheduledWaveguide hM δM k) k = t.val then 1 else 0 := rfl

/-- `canonicalOrthogonalSlot` produces a feasible binary slot assignment whenever `K = T * M`,
`0 < M`, and `δM` is a feasible binary waveguide-user pairing. -/
theorem isBinarySlotAssign_canonicalOrthogonalSlot {K M T : ℕ} (hM : 0 < M)
    (δM : Fin K → Fin M → ℝ) (hδM : IsBinaryBipartiteAssign K M T δM) :
    IsBinarySlotAssign K M T (canonicalOrthogonalSlot hM δM) := by
  classical
  have hM' := (isBinaryBipartiteAssign_def K M T δM).mp hδM
  refine ⟨fun k t => by rw [canonicalOrthogonalSlot_def]; split_ifs <;> norm_num, ?_, ?_⟩
  · intro t
    have hsplit : (∑ k : Fin K, canonicalOrthogonalSlot hM δM k t) =
        ∑ m : Fin M, ∑ k ∈ waveguidePairedFinset δM m,
          if pairedRank δM m k = t.val then (1 : ℝ) else 0 := by
      have hpart : ∀ k : Fin K,
          canonicalOrthogonalSlot hM δM k t =
            ∑ m : Fin M, if δM k m = 1 then
              (if pairedRank δM m k = t.val then (1 : ℝ) else 0) else 0 := fun k => by
        have hex : ∃ m : Fin M, δM k m = 1 :=
          exists_unique_one_of_binary_ofw (δM k) (hM'.1 k) (hM'.2.1 k)
        let mk : Fin M := scheduledWaveguide hM δM k
        have hmk : δM k mk = 1 := by
          dsimp only [mk]
          rw [scheduledWaveguide_def, dite_eq_left hex]
          exact Classical.choose_spec hex
        have huniq : ∀ m : Fin M, δM k m = 1 → m = mk := fun m hm => by
          by_contra hne
          have hnn : ∀ m', 0 ≤ δM k m' := fun m' => by rcases hM'.1 k m' with h0 | h1 <;> linarith
          linarith [Finset.add_le_sum (fun m' _ => hnn m')
            (Finset.mem_univ m) (Finset.mem_univ mk) hne, hM'.2.1 k]
        rw [Finset.sum_eq_single mk]
        · rw [ite_eq_left hmk, canonicalOrthogonalSlot_def]
        · intro m _ hne
          have hm0 : δM k m ≠ 1 := fun h1 => hne (huniq m h1)
          rw [ite_eq_right hm0]
        · exact fun hm => False.elim (hm (Finset.mem_univ _))
      simp_rw [hpart]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [waveguidePairedFinset, Finset.sum_filter]
    rw [hsplit]
    have heach : ∀ m : Fin M,
        (∑ k ∈ waveguidePairedFinset δM m,
          if pairedRank δM m k = t.val then (1 : ℝ) else 0) = 1 := fun m => by
      obtain ⟨k₀, ⟨hk₀_mem, hk₀_rank⟩, hk₀_uniq⟩ := exists_unique_pairedRank hδM m t
      rw [Finset.sum_eq_single k₀]
      · rw [ite_eq_left hk₀_rank]
      · intro k hk hne
        rw [ite_eq_right fun hrank => hne (hk₀_uniq k ⟨hk, hrank⟩)]
      · exact fun hnot => False.elim (hnot hk₀_mem)
    simp_rw [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  · intro k
    have hex : ∃ m : Fin M, δM k m = 1 :=
      exists_unique_one_of_binary_ofw (δM k) (hM'.1 k) (hM'.2.1 k)
    let mk : Fin M := scheduledWaveguide hM δM k
    have hmk : δM k mk = 1 := by
      dsimp only [mk]
      rw [scheduledWaveguide_def, dite_eq_left hex]
      exact Classical.choose_spec hex
    have hk_mem : k ∈ waveguidePairedFinset δM mk := by
      simp [waveguidePairedFinset, hmk]
    have hlt : pairedRank δM mk k < T :=
      waveguidePairedFinset_card hδM mk ▸ pairedRank_lt_card δM mk hk_mem
    let tk : Fin T := ⟨pairedRank δM mk k, hlt⟩
    rw [Finset.sum_eq_single tk]
    · rw [canonicalOrthogonalSlot_def, ite_eq_left rfl]
    · intro t _ hne
      rw [canonicalOrthogonalSlot_def, ite_eq_right (fun heq => hne (Fin.ext heq.symm))]
    · exact fun hmem => False.elim (hmem (Finset.mem_univ _))

/-- Single-user-per-(waveguide, slot) orthogonality for `canonicalOrthogonalSlot`. -/
theorem orthogonal_canonicalOrthogonalSlot {K M T : ℕ} (hM : 0 < M)
    (δM : Fin K → Fin M → ℝ) (hδM : IsBinaryBipartiteAssign K M T δM)
    (m : Fin M) (t : Fin T) :
    ∑ k : Fin K, δM k m * canonicalOrthogonalSlot hM δM k t = 1 := by
  classical
  have hM' := (isBinaryBipartiteAssign_def K M T δM).mp hδM
  obtain ⟨k₀, ⟨hk₀_mem, hk₀_rank⟩, hk₀_uniq⟩ := exists_unique_pairedRank hδM m t
  have hk₀_δ : δM k₀ m = 1 := by simpa [waveguidePairedFinset] using hk₀_mem
  have hmk_eq : ∀ k, δM k m = 1 → scheduledWaveguide hM δM k = m := fun k hk => by
    have hex : ∃ m' : Fin M, δM k m' = 1 := ⟨m, hk⟩
    have hchoose := Classical.choose_spec hex
    have huniq : ∀ m₁ m₂ : Fin M, δM k m₁ = 1 → δM k m₂ = 1 → m₁ = m₂ := fun m₁ m₂ h1 h2 => by
      by_contra hne
      have hnn : ∀ m', 0 ≤ δM k m' := fun m' => by rcases hM'.1 k m' with h0 | h1' <;> linarith
      linarith [Finset.add_le_sum (fun m' _ => hnn m')
        (Finset.mem_univ m₁) (Finset.mem_univ m₂) hne, hM'.2.1 k]
    rw [scheduledWaveguide_def, dite_eq_left hex]
    exact huniq _ m hchoose hk
  rw [Finset.sum_eq_single k₀]
  · rw [hk₀_δ, canonicalOrthogonalSlot_def, hmk_eq k₀ hk₀_δ, ite_eq_left hk₀_rank, mul_one]
  · intro k _ hne
    rcases hM'.1 k m with h0 | h1
    · rw [h0, zero_mul]
    · have hmem : k ∈ waveguidePairedFinset δM m := by simp [waveguidePairedFinset, h1]
      have hneq_rank : pairedRank δM (scheduledWaveguide hM δM k) k ≠ t.val := by
        rw [hmk_eq k h1]
        exact fun hr => hne (hk₀_uniq k ⟨hmem, hr⟩)
      rw [canonicalOrthogonalSlot_def, ite_eq_right hneq_rank, mul_zero]
  · exact fun hmem => False.elim (hmem (Finset.mem_univ _))

/-! ### Overall Alternating Optimization (AO) Framework & Convergence (Algorithm 5) -/

/-- Multi-step feasible SCA power-allocation chain from `w₀` to `w₁` (Algorithm 4 inner loop). -/
def IsPowerScaChain {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ w₁ : Fin K → Fin M → ℂ) : Prop :=
  ∃ (n : ℕ) (v : ℕ → Fin K → Fin M → ℂ),
    v 0 = w₀ ∧ v n = w₁ ∧
    ∀ r < n,
      let ν_r : Fin K → ℝ :=
        fun k => activeSigPow H m_of (v r) k / activeInterfPlusNoise H m_of t_of κ σSq (v r) k
      let y_r : Fin K → ℝ :=
        fun k => Real.sqrt (activeSigPow H m_of (v r) k) /
          (activeSigPow H m_of (v r) k + activeInterfPlusNoise H m_of t_of κ σSq (v r) k)
      IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min (v (r + 1)) (v r) ∧
      IsPowerBudgetFeasible κ P (v (r + 1)) ∧
      powerScaObj H m_of t_of κ σSq (v r) (v r) ν_r y_r ≤
        powerScaObj H m_of t_of κ σSq (v (r + 1)) (v r) ν_r y_r

/-- Definitional unfolding lemma for `IsPowerScaChain`. -/
theorem isPowerScaChain_def {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ w₁ : Fin K → Fin M → ℂ) :
    IsPowerScaChain H m_of t_of κ σSq P R_min w₀ w₁ ↔
      ∃ (n : ℕ) (v : ℕ → Fin K → Fin M → ℂ),
        v 0 = w₀ ∧ v n = w₁ ∧
        ∀ r < n,
          let ν_r : Fin K → ℝ :=
            fun k => activeSigPow H m_of (v r) k / activeInterfPlusNoise H m_of t_of κ σSq (v r) k
          let y_r : Fin K → ℝ :=
            fun k => Real.sqrt (activeSigPow H m_of (v r) k) /
              (activeSigPow H m_of (v r) k + activeInterfPlusNoise H m_of t_of κ σSq (v r) k)
          IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min (v (r + 1)) (v r) ∧
          IsPowerBudgetFeasible κ P (v (r + 1)) ∧
          powerScaObj H m_of t_of κ σSq (v r) (v r) ν_r y_r ≤
            powerScaObj H m_of t_of κ σSq (v (r + 1)) (v r) ν_r y_r := Iff.rfl

/-- Reflexivity of `IsPowerScaChain` (`0` inner iterations). -/
theorem isPowerScaChain_refl {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w : Fin K → Fin M → ℂ) : IsPowerScaChain H m_of t_of κ σSq P R_min w w :=
  ⟨0, fun _ => w, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Single outer alternating optimization (AO) iteration of Algorithm 5: updates PA positions via
`k₁` sweeps of Algorithm 3 (`paSweep`) with fixed power allocation `w`, then updates power
allocation via a feasible SCA chain (`IsPowerScaChain`) at the updated channel `paX'`. -/
def IsAoStep (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq P R_min : ℝ) (G : ℕ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (paX' : Fin g.M → Fin g.N → ℝ) (w' : Fin g.numUsers → Fin g.M → ℂ) : Prop :=
  (∃ k₁ : ℕ, paX' = (paSweep g userXY γ_g σSq R_min w δM δT G)^[k₁] paX) ∧
  IsPowerScaChain (passChannelMatrix g userXY γ_g paX')
    (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT) (scheduledActiveUser g δM δT)
    σSq P R_min w w'

/-- Definitional unfolding lemma for `IsAoStep`. -/
theorem isAoStep_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq P R_min : ℝ) (G : ℕ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (paX' : Fin g.M → Fin g.N → ℝ) (w' : Fin g.numUsers → Fin g.M → ℂ) :
    IsAoStep g userXY γ_g σSq P R_min G δM δT paX w paX' w' ↔
      (∃ k₁ : ℕ, paX' = (paSweep g userXY γ_g σSq R_min w δM δT G)^[k₁] paX) ∧
      IsPowerScaChain (passChannelMatrix g userXY γ_g paX')
        (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT) (scheduledActiveUser g δM δT)
        σSq P R_min w w' := Iff.rfl

/-- Reflexivity of `IsAoStep` (`0` inner sweeps and `0` SCA steps). -/
theorem isAoStep_refl (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq P R_min : ℝ) (G : ℕ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) :
    IsAoStep g userXY γ_g σSq P R_min G δM δT paX w paX w :=
  ⟨⟨0, rfl⟩, isPowerScaChain_refl _ _ _ _ σSq P R_min w⟩

/-- Whenever `0 < R_{\min}`, `0 < \sigma^2`, and `IsMinRateFeasible` holds, every user's active
effective channel `H k (m_of k)` and active weight `w k (m_of k)` are nonzero. -/
theorem activeChannel_and_weight_ne_zero_of_pos_minRate {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) {σSq : ℝ} (hσ : 0 < σSq) {R_min : ℝ} (hR : 0 < R_min)
    {w : Fin K → Fin M → ℂ} (hmin : IsMinRateFeasible H m_of t_of κ σSq R_min w) (k : Fin K) :
    H k (m_of k) ≠ 0 ∧ w k (m_of k) ≠ 0 := by
  have hw := activeWeight_ne_zero_of_pos_minRate hT H m_of t_of κ hσ hR hmin k
  refine ⟨fun hH0 => ?_, hw⟩
  have hle := (minRate_iff_pow_ineq hT (activeSigPow_nonneg_ofw H m_of w k)
    (activeInterfPlusNoise_pos_ofw H m_of t_of κ hσ w k) R_min).mp
    ((isMinRateFeasible_def H m_of t_of κ σSq R_min w).mp hmin k)
  have ha0 : activeSigPow H m_of w k = 0 := by simp [activeSigPow_def, hH0]
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ ((T : ℝ) * R_min) :=
    Real.one_lt_rpow (by norm_num) (mul_pos (Nat.cast_pos.mpr hT) hR)
  have hpos : 0 < activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) :=
    mul_pos (activeInterfPlusNoise_pos_ofw H m_of t_of κ hσ w k) (by linarith)
  linarith

private lemma powerScaChain_feasible_and_mono {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq)
    (P : ℝ) {R_min : ℝ} (hR : 0 < R_min) {w₀ w₁ : Fin K → Fin M → ℂ}
    (hw₀_rate : IsMinRateFeasible H m_of t_of κ σSq R_min w₀)
    (hw₀_pow : IsPowerBudgetFeasible κ P w₀)
    (hchain : IsPowerScaChain H m_of t_of κ σSq P R_min w₀ w₁) :
    IsMinRateFeasible H m_of t_of κ σSq R_min w₁ ∧
      IsPowerBudgetFeasible κ P w₁ ∧
      powerSumRate H m_of t_of κ σSq w₀ ≤ powerSumRate H m_of t_of κ σSq w₁ := by
  obtain ⟨n, v, hv0, hvn, hsteps⟩ := (isPowerScaChain_def H m_of t_of κ σSq P R_min w₀ w₁).mp hchain
  have hrec : ∀ r ≤ n,
      IsMinRateFeasible H m_of t_of κ σSq R_min (v r) ∧
      IsPowerBudgetFeasible κ P (v r) ∧
      powerSumRate H m_of t_of κ σSq (v 0) ≤ powerSumRate H m_of t_of κ σSq (v r) := by
    intro r hr
    induction r with
    | zero => rw [hv0]; exact ⟨hw₀_rate, hw₀_pow, le_rfl⟩
    | succ r ih =>
      have hr_lt : r < n := Nat.lt_of_succ_le hr
      obtain ⟨ih_rate, _, ih_le⟩ := ih hr_lt.le
      obtain ⟨hsurr, hpow, hobj⟩ := hsteps r hr_lt
      have hw_ne : ∀ k, v r k (m_of k) ≠ 0 :=
        fun k => activeWeight_ne_zero_of_pos_minRate hT H m_of t_of κ hσ hR ih_rate k
      obtain ⟨hr1, hp1, hmono⟩ :=
        powerScaStep_feasible_and_mono hT H m_of t_of κ hH hσ P R_min hw_ne hsurr hpow hobj
      exact ⟨hr1, hp1, ih_le.trans hmono⟩
  have hres := hrec n le_rfl
  rwa [hv0, hvn] at hres

/-- Single outer AO iteration preservation and monotonicity: when `0 < \sigma^2`, `0 < R_{\min}`,
and `(paX, w)` is jointly feasible, any outer AO step `(paX, w) ↦ (paX', w')` preserves
`IsJointFeasible` and guarantees `jointSumRate ... paX w \le jointSumRate ... paX' w'`. -/
theorem aoStep_feasible_and_mono (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) {σSq : ℝ} (hσ : 0 < σSq) (P : ℝ) {R_min : ℝ} (hR : 0 < R_min)
    (G : ℕ) (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (paX' : Fin g.M → Fin g.N → ℝ) (w' : Fin g.numUsers → Fin g.M → ℂ)
    (hfeas : IsJointFeasible g userXY γ_g σSq P R_min paX w δM δT)
    (hstep : IsAoStep g userXY γ_g σSq P R_min G δM δT paX w paX' w') :
    IsJointFeasible g userXY γ_g σSq P R_min paX' w' δM δT ∧
      jointSumRate g userXY γ_g paX σSq w δM δT ≤
        jointSumRate g userXY γ_g paX' σSq w' δM δT := by
  obtain ⟨⟨k₁, hpaX'⟩, hchain⟩ :=
    (isAoStep_def g userXY γ_g σSq P R_min G δM δT paX w paX' w').mp hstep
  have hgrid := paSweep_converges_finite_steps g userXY γ_g σSq P R_min paX w δM δT G hfeas
  have hfeas_mid : IsJointFeasible g userXY γ_g σSq P R_min paX' w δM δT := by
    rw [hpaX']; exact hgrid.1 k₁
  have hrate_mid : jointSumRate g userXY γ_g paX σSq w δM δT ≤
      jointSumRate g userXY γ_g paX' σSq w δM δT := by
    have hm := hgrid.2.1 (Nat.zero_le k₁)
    change jointSumRate g userXY γ_g ((paSweep g userXY γ_g σSq R_min w δM δT G)^[0] paX)
        σSq w δM δT ≤
      jointSumRate g userXY γ_g ((paSweep g userXY γ_g σSq R_min w δM δT G)^[k₁] paX)
        σSq w δM δT at hm
    rwa [Function.iterate_zero_apply, ← hpaX'] at hm
  rcases (isJointFeasible_iff_powerConstraints g userXY γ_g σSq P R_min paX' w δM δT).mp
      hfeas_mid with ⟨hC1', hδM, hδT, horth, hmin_mid, hpow_mid⟩
  have horth_le : ∀ m t, (∑ k : Fin g.numUsers, δM k m * δT k t) ≤ 1 := fun m t => (horth m t).le
  have hH' : ∀ k, passChannelMatrix g userXY γ_g paX' k (scheduledWaveguide g.hM δM k) ≠ 0 :=
    fun k => (activeChannel_and_weight_ne_zero_of_pos_minRate g.hT
      (passChannelMatrix g userXY γ_g paX') (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)
      (scheduledActiveUser g δM δT) hσ hR hmin_mid k).1
  obtain ⟨hmin', hpow', hrate_end⟩ := powerScaChain_feasible_and_mono g.hT
    (passChannelMatrix g userXY γ_g paX') (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)
    (scheduledActiveUser g δM δT) hH' hσ P hR hmin_mid hpow_mid hchain
  refine ⟨(isJointFeasible_iff_powerConstraints g userXY γ_g σSq P R_min paX' w' δM δT).mpr
    ⟨hC1', hδM, hδT, horth, hmin', hpow'⟩, ?_⟩
  rw [jointSumRate_eq_powerSumRate g userXY γ_g paX' σSq w δM δT hδM hδT horth_le] at hrate_mid
  rw [jointSumRate_eq_powerSumRate g userXY γ_g paX' σSq w' δM δT hδM hδT horth_le]
  exact hrate_mid.trans hrate_end

/-- Overall convergence theorem for Algorithm 5: under passive waveguides
(`0 \le \mathrm{Re}(\gamma_g)`), positive noise variance (`0 < \sigma^2`), and positive minimum
rate (`0 < R_{\min}`), any alternating optimization trajectory starting from a jointly feasible
point remains jointly feasible at every iteration, produces monotonically non-decreasing sum rates,
and converges to a finite limit bounded by the passive-waveguide Shannon ceiling. -/
theorem ao_feasible_monotone_converges (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    {γ_g : ℂ} (hγ : 0 ≤ γ_g.re) {σSq : ℝ} (hσ : 0 < σSq) (P : ℝ) {R_min : ℝ} (hR : 0 < R_min)
    (G : ℕ) (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (paX : ℕ → Fin g.M → Fin g.N → ℝ) (w : ℕ → Fin g.numUsers → Fin g.M → ℂ)
    (hfeas0 : IsJointFeasible g userXY γ_g σSq P R_min (paX 0) (w 0) δM δT)
    (hsteps : ∀ i : ℕ, IsAoStep g userXY γ_g σSq P R_min G δM δT
      (paX i) (w i) (paX (i + 1)) (w (i + 1))) :
    (∀ i : ℕ, IsJointFeasible g userXY γ_g σSq P R_min (paX i) (w i) δM δT) ∧
    Monotone (fun i => jointSumRate g userXY γ_g (paX i) σSq (w i) δM δT) ∧
    ∃ L : ℝ,
      Filter.Tendsto (fun i => jointSumRate g userXY γ_g (paX i) σSq (w i) δM δT)
        Filter.atTop (nhds L) ∧
      L ≤ (g.numUsers : ℝ) / (g.T : ℝ) *
        Real.logb 2 (1 + g.N * g.pathLossConst ^ 2 * P / (g.h ^ 2 * σSq)) := by
  have hinv : ∀ i : ℕ, IsJointFeasible g userXY γ_g σSq P R_min (paX i) (w i) δM δT := by
    intro i
    induction i with
    | zero => exact hfeas0
    | succ i ih =>
      exact (aoStep_feasible_and_mono g userXY γ_g hσ P hR G δM δT
        (paX i) (w i) (paX (i + 1)) (w (i + 1)) ih (hsteps i)).1
  have hmono : Monotone (fun i => jointSumRate g userXY γ_g (paX i) σSq (w i) δM δT) :=
    monotone_nat_of_le_succ fun i =>
      (aoStep_feasible_and_mono g userXY γ_g hσ P hR G δM δT
        (paX i) (w i) (paX (i + 1)) (w (i + 1)) (hinv i) (hsteps i)).2
  let ub := (g.numUsers : ℝ) / (g.T : ℝ) *
    Real.logb 2 (1 + g.N * g.pathLossConst ^ 2 * P / (g.h ^ 2 * σSq))
  have hbdd : ∀ i : ℕ, jointSumRate g userXY γ_g (paX i) σSq (w i) δM δT ≤ ub := fun i =>
    jointSumRate_le_upperBound g userXY γ_g σSq P R_min (paX i) (w i) δM δT (hinv i) hγ hσ
  have htend := tendsto_atTop_ciSup hmono ⟨ub, by rintro _ ⟨i, rfl⟩; exact hbdd i⟩
  have hlim_le : (⨆ i, jointSumRate g userXY γ_g (paX i) σSq (w i) δM δT) ≤ ub :=
    ciSup_le hbdd
  exact ⟨hinv, hmono, _, htend, hlim_le⟩

/-! ### Non-Vacuous Multi-Waveguide Intended-Domain Instantiations -/

/-- Canonical user ground positions `[1 + k / 2, 5 + (k mod M) * D_{wg}]` inside the benchmark
rectangular deployment area `[0, d_1] × [0, d_2]`. -/
noncomputable def benchmarkUserXY (g : PassGeometry) : Fin g.numUsers → Fin 2 → ℝ :=
  fun k => ![1 + (k.val : ℝ) / 2, 5 + ((k.val % g.M : ℕ) : ℝ) * g.Dwg]

/-- Entrywise unfolding lemma for `benchmarkUserXY`. -/
theorem benchmarkUserXY_apply (g : PassGeometry) (k : Fin g.numUsers) :
    benchmarkUserXY g k = ![1 + (k.val : ℝ) / 2, 5 + ((k.val % g.M : ℕ) : ℝ) * g.Dwg] := rfl

private lemma userRate_nonneg_of_sinr {T : ℕ} {sinr : ℝ} (hs : 0 ≤ sinr) :
    0 ≤ userRate T sinr := by
  rw [userRate_def]
  exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by linarith))

/-- Multi-waveguide middle-section uniform PA position initialization `\psi_{m,n}^{(0)}` from
Algorithm 5 across all `M` waveguides. -/
noncomputable def uniformMidSectionPaMatrix (g : PassGeometry) : Fin g.M → Fin g.N → ℝ :=
  fun _ => uniformMidSectionPaPos g.D g.N

/-- Entrywise unfolding lemma for `uniformMidSectionPaMatrix`. -/
@[simp, grind =]
theorem uniformMidSectionPaMatrix_apply (g : PassGeometry) (m : Fin g.M) (n : Fin g.N) :
    uniformMidSectionPaMatrix g m n = uniformMidSectionPaPos g.D g.N n := rfl

/-- Waveguide-user pairing produced by Algorithm 1 (`waveguidePairingAlg`) on squared
user-to-waveguide distances `(passWaveguideDistMatrix g userXY k m) ^ 2`. -/
noncomputable def passWaveguidePairing (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) : Fin g.numUsers → Fin g.M → ℝ :=
  waveguidePairingAlg g.numUsers g.M g.T
    (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2)

/-- Definitional unfolding lemma for `passWaveguidePairing`. -/
theorem passWaveguidePairing_def (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) :
    passWaveguidePairing g userXY =
      waveguidePairingAlg g.numUsers g.M g.T
        (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) := rfl

/-- `passWaveguidePairing` always produces a feasible binary waveguide-user pairing. -/
theorem isBinaryBipartiteAssign_passWaveguidePairing (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) :
    IsBinaryBipartiteAssign g.numUsers g.M g.T (passWaveguidePairing g userXY) :=
  isBinaryBipartiteAssign_waveguidePairingAlg g.numUsers_def g.hM _

/-- Joint feasibility of Algorithm 5's initialization (`uniformMidSectionPaPos`, `equalPowerInit`,
`waveguidePairingAlg`, and `canonicalOrthogonalSlot`) on `benchmarkPassGeometry` (`M = 3`, `N = 5`,
`T = 3`, `K = 9`, `28` GHz, `D = 10` m, `\varepsilon_c = 2.08`, `\tan\delta = 0.0004`,
`R_{\min} = 0`). -/
theorem benchmarkPassGeometry_ao_init_feasible :
    let g := benchmarkPassGeometry
    let δM := passWaveguidePairing g (benchmarkUserXY g)
    let δT := canonicalOrthogonalSlot g.hM δM
    IsJointFeasible g (benchmarkUserXY g) (propConst g.highFreqAtten g.highFreqPhase) 1 1 0
        (uniformMidSectionPaMatrix g) (equalPowerInit g.numUsers g.M 1) δM δT ∧
      (∀ m n, uniformMidSectionPaMatrix g m n ∈ Set.Icc (g.D / 4) (3 * g.D / 4)) ∧
      (∀ t, powerBudgetLeft g.numUsers g.M g.T (equalPowerInit g.numUsers g.M 1) δM δT t = 1) := by
  intro g δM δT
  have hD : g.D = 10 := rfl
  have hN : g.N = 5 := rfl
  have hL : ∀ m n, g.paLength m n = 0.05 := fun _ _ => rfl
  have hC1 : ∀ m, IsSeqPositions g.N (g.paLength m) g.D (uniformMidSectionPaMatrix g m) := fun m =>
    isSeqPositions_uniformMidSectionPaPos (g.paLength m) g.hD fun n => by
      rw [hL m n, hD, hN]; norm_num
  have hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM :=
    isBinaryBipartiteAssign_passWaveguidePairing g (benchmarkUserXY g)
  have hδT : IsBinarySlotAssign g.numUsers g.M g.T δT :=
    isBinarySlotAssign_canonicalOrthogonalSlot g.hM δM hδM
  have horth : ∀ m t, (∑ k : Fin g.numUsers, δM k m * δT k t) = 1 :=
    orthogonal_canonicalOrthogonalSlot g.hM δM hδM
  have hC2 : ∀ k : Fin g.numUsers, (0 : ℝ) ≤ userRate g.T (userSinr g (benchmarkUserXY g)
      (propConst g.highFreqAtten g.highFreqPhase) (uniformMidSectionPaMatrix g) 1
      (equalPowerInit g.numUsers g.M 1) δM δT
      (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k)) := fun k => by
    apply userRate_nonneg_of_sinr
    rw [userSinr_def]
    exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) zero_le_one)
  have hpow : ∀ t, powerBudgetLeft g.numUsers g.M g.T
      (equalPowerInit g.numUsers g.M 1) δM δT t = 1 :=
    powerBudgetLeft_equalPowerInit_eq g zero_le_one δM δT hδM hδT (fun m t => (horth m t).le)
  exact ⟨(isJointFeasible_def g (benchmarkUserXY g) (propConst g.highFreqAtten g.highFreqPhase)
      1 1 0 (uniformMidSectionPaMatrix g) (equalPowerInit g.numUsers g.M 1) δM δT).mpr
      ⟨hC1, hC2, fun t => (hpow t).le, hδM, hδT, horth⟩,
    fun _ n => uniformMidSectionPaPos_mem_Icc g.hD g.hN n, hpow⟩

/-- Dissipative multi-waveguide PTFE `PassGeometry` witness (`M = 3`, `N = 5`, `T = 3`,
`\varepsilon_c = 2.08`, `\tan\delta = 0.0004`, `1` MHz carrier) used to verify joint
satisfiability of `IsJointFeasible` and `ao_feasible_monotone_converges` with strictly
positive `R_{\min} > 0`. -/
noncomputable def ptfePosMinRateGeom : PassGeometry where
  M := 3
  N := 5
  T := 3
  hM := by norm_num
  hN := by norm_num
  hT := by norm_num
  d1 := 10
  d2 := 30
  h := 3
  Dwg := 10
  D := 10
  hd1 := by norm_num
  hd2 := by norm_num
  hh := by norm_num
  hDwg := by norm_num
  hD := by norm_num
  paLength := fun _ _ => 0.05
  hpaLength := fun _ _ => by norm_num
  freq := 1e6
  hfreq := by norm_num
  cLight := 3e8
  hcLight := by norm_num
  epsC := 2.08
  hepsC := by norm_num
  tanDelta := 0.0004
  htanDelta := by norm_num
  chi := 1

private lemma complex_exp_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]

private lemma channelTerm_im_neg {g : PassGeometry} (hg_f : g.freq = 1e6) (hg_c : g.cLight = 3e8)
    (hg_e : g.epsC = 2.08) (hg_h : g.h = 3) (hg_Dwg : g.Dwg = 10)
    (hg_M : g.M = 3) (hg_χ : g.chi = 1) (hg_L : ∀ m n, g.paLength m n = 0.05)
    {x_u y_u : ℝ} (hxu : x_u ∈ Set.Icc 0 10) (hyu : y_u ∈ Set.Icc 0 30)
    (m : Fin g.M) {x_m : Fin g.N → ℝ} (hx_m : ∀ n, x_m n ∈ Set.Icc 0 10) (n : Fin g.N) :
    (losChannelVec g x_u y_u m x_m n *
      effectiveWaveguideGain g (propConst g.highFreqAtten g.highFreqPhase)
        x_m (g.paLength m) n).im < 0 := by
  have hwl : g.wavelength = 300 := by rw [wavelength_def, hg_c, hg_f]; norm_num
  have hβ_pos : 0 < g.highFreqPhase := highFreqPhase_pos g
  have hsqrt_lt : Real.sqrt 2.08 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hβ_lt : g.highFreqPhase < Real.pi / 75 := by
    rw [highFreqPhase_def, hwl, hg_e]
    nlinarith [Real.pi_pos]
  have hy_m_mem : g.waveguideY m ∈ Set.Icc 5 25 := by
    rw [waveguideY_def, hg_Dwg]
    have hm_lt : m.val < 3 := hg_M ▸ m.isLt
    have hm_le : (m.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hm_lt
    have hm_nn : (0 : ℝ) ≤ m.val := Nat.cast_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  have hdist_lt : userPaDist g x_u y_u m (x_m n) < 30 := by
    rw [userPaDist_eq_sqrt]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have h1 : (x_u - x_m n) ^ 2 ≤ 100 := by
      have hsq : (x_u - x_m n) ^ 2 ≤ (10 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hxu.1, (hx_m n).2]) (by linarith [hxu.2, (hx_m n).1])
      linarith
    have h2 : (y_u - g.waveguideY m) ^ 2 ≤ 625 := by
      have hsq : (y_u - g.waveguideY m) ^ 2 ≤ (25 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hyu.1, hy_m_mem.2]) (by linarith [hyu.2, hy_m_mem.1])
      linarith
    have h3 : g.h ^ 2 = 9 := by rw [hg_h]; norm_num
    linarith
  have hdist_pos : 0 < userPaDist g x_u y_u m (x_m n) := userPaDist_pos g x_u y_u m (x_m n)
  let θ : ℝ := (2 * Real.pi / g.wavelength) * userPaDist g x_u y_u m (x_m n) +
    g.highFreqPhase * x_m n
  have hθ_pos : 0 < θ := by
    have h1 : 0 < (2 * Real.pi / g.wavelength) * userPaDist g x_u y_u m (x_m n) :=
      mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) g.wavelength_pos) hdist_pos
    have h2 : 0 ≤ g.highFreqPhase * x_m n := mul_nonneg hβ_pos.le (hx_m n).1
    linarith
  have hθ_lt : θ < Real.pi / 2 := by
    have h1 : (2 * Real.pi / g.wavelength) * userPaDist g x_u y_u m (x_m n) < Real.pi / 5 := by
      rw [hwl]
      nlinarith [Real.pi_pos]
    have h2 : g.highFreqPhase * x_m n ≤ Real.pi / 75 * 10 := by
      nlinarith [(hx_m n).1, (hx_m n).2]
    nlinarith [Real.pi_pos]
  have hcos_θ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcoupling_pos : 0 < couplingCoeff g.chi (g.paLength m) n := by
    rw [couplingCoeff_def]
    have h05 : (0 : ℝ) < 0.05 ∧ (0.05 : ℝ) < Real.pi / 2 :=
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    have hsin : 0 < Real.sin (g.chi * g.paLength m n) := by
      rw [hg_χ, hg_L m n, one_mul]
      exact Real.sin_pos_of_pos_of_lt_pi h05.1 (by linarith [h05.2, Real.pi_pos])
    have hprod : 0 < ∏ i : Fin n.val,
        Real.cos (g.chi * g.paLength m ⟨i.val, Nat.lt_trans i.isLt n.isLt⟩) := by
      refine Finset.prod_pos fun i _ => ?_
      rw [hg_χ, hg_L m _, one_mul]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h05.2⟩
    exact mul_pos hprod hsin
  have hamp_pos : 0 < (g.pathLossConst / userPaDist g x_u y_u m (x_m n)) *
      couplingCoeff g.chi (g.paLength m) n * Real.exp (-g.highFreqAtten * x_m n) :=
    mul_pos (mul_pos (div_pos g.pathLossConst_pos hdist_pos) hcoupling_pos) (Real.exp_pos _)
  have hprod_eq : losChannelVec g x_u y_u m x_m n *
      effectiveWaveguideGain g (propConst g.highFreqAtten g.highFreqPhase) x_m (g.paLength m) n =
      ((g.pathLossConst / userPaDist g x_u y_u m (x_m n) *
        couplingCoeff g.chi (g.paLength m) n * Real.exp (-g.highFreqAtten * x_m n) : ℝ) : ℂ) *
        Complex.exp (((-(θ + Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [losChannelVec_apply, effectiveWaveguideGain_apply, propConst_def]
    have hexp_re : Complex.exp (-(⟨g.highFreqAtten, g.highFreqPhase⟩ : ℂ) * (x_m n : ℂ) -
        Complex.I * (Real.pi / 2)) =
        ((Real.exp (-g.highFreqAtten * x_m n) : ℝ) : ℂ) *
          Complex.exp (((-(g.highFreqPhase * x_m n + Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      have hga : (⟨g.highFreqAtten, g.highFreqPhase⟩ : ℂ) =
          (g.highFreqAtten : ℂ) + (g.highFreqPhase : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im]
          ring
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im]
          ring
      rw [hga, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_re]
    have hmul_exp : Complex.exp (-Complex.I * ((2 * Real.pi / g.wavelength : ℝ) : ℂ) *
          (userPaDist g x_u y_u m (x_m n) : ℂ)) *
        Complex.exp (((-(g.highFreqPhase * x_m n + Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(θ + Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [θ]
      push_cast
      ring
    calc
      ((g.pathLossConst / userPaDist g x_u y_u m (x_m n) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi / g.wavelength : ℝ) : ℂ) *
            (userPaDist g x_u y_u m (x_m n) : ℂ)) *
          ((couplingCoeff g.chi (g.paLength m) n : ℂ) *
            (((Real.exp (-g.highFreqAtten * x_m n) : ℝ) : ℂ) *
              Complex.exp (((-(g.highFreqPhase * x_m n + Real.pi / 2) : ℝ) : ℂ) * Complex.I)))
          = ((g.pathLossConst / userPaDist g x_u y_u m (x_m n) *
              couplingCoeff g.chi (g.paLength m) n * Real.exp (-g.highFreqAtten * x_m n) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((2 * Real.pi / g.wavelength : ℝ) : ℂ) *
                (userPaDist g x_u y_u m (x_m n) : ℂ)) *
              Complex.exp (((-(g.highFreqPhase * x_m n + Real.pi / 2) : ℝ) : ℂ) * Complex.I)) := by
            push_cast; ring
      _ = _ := by rw [hmul_exp]
  rw [hprod_eq, Complex.im_ofReal_mul, complex_exp_mul_I_im, Real.sin_neg,
    Real.sin_add_pi_div_two]
  nlinarith

/-- Non-vacuous intended-domain witness satisfying ALL hypotheses of `IsJointFeasible` and
`ao_feasible_monotone_converges` (`M = 3` dissipative PTFE waveguides with `\varepsilon_c = 2.08`
and `\tan\delta = 0.0004`, `N = 5` PAs per waveguide, `T = 3` TDMA slots, `K = 9` distinct
users, `0 < \mathrm{Re}(\gamma_g)`, and strictly positive minimum rate requirement `0 < R_{\min}`)
using Algorithm 5's initialization and HUS scheduling. -/
theorem multiWaveguide_ptfe_posMinRate_ao_witness :
    let g := ptfePosMinRateGeom
    let userXY := benchmarkUserXY g
    let γ_g : ℂ := propConst g.highFreqAtten g.highFreqPhase
    let paX₀ : Fin g.M → Fin g.N → ℝ := fun _ => uniformMidSectionPaPos g.D g.N
    let w₀ := equalPowerInit g.numUsers g.M 1
    let δM := waveguidePairingAlg g.numUsers g.M g.T
      (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2)
    let δT := canonicalOrthogonalSlot g.hM δM
    ∃ R_min > 0,
      0 < γ_g.re ∧
      Pairwise (fun i k => userXY i ≠ userXY k) ∧
      IsJointFeasible g userXY γ_g 1 1 R_min paX₀ w₀ δM δT ∧
      ((∀ _ : ℕ, IsJointFeasible g userXY γ_g 1 1 R_min paX₀ w₀ δM δT) ∧
        Monotone (fun _ : ℕ => jointSumRate g userXY γ_g paX₀ 1 w₀ δM δT) ∧
        ∃ L : ℝ,
          Filter.Tendsto (fun _ : ℕ => jointSumRate g userXY γ_g paX₀ 1 w₀ δM δT)
            Filter.atTop (nhds L) ∧
          L ≤ (g.numUsers : ℝ) / (g.T : ℝ) *
            Real.logb 2 (1 + g.N * g.pathLossConst ^ 2 * 1 / (g.h ^ 2 * 1))) := by
  intro g userXY γ_g paX₀ w₀ δM δT
  have hM : g.M = 3 := rfl
  have hN : g.N = 5 := rfl
  have hT : g.T = 3 := rfl
  have hK : g.numUsers = 9 := rfl
  have hf : g.freq = 1e6 := rfl
  have hc : g.cLight = 3e8 := rfl
  have he : g.epsC = 2.08 := rfl
  have hD : g.D = 10 := rfl
  have hh : g.h = 3 := rfl
  have hDwg : g.Dwg = 10 := rfl
  have hχ : g.chi = 1 := rfl
  have htan : g.tanDelta = 0.0004 := rfl
  have hL : ∀ m n, g.paLength m n = 0.05 := fun _ _ => rfl
  have hC1 : ∀ m, IsSeqPositions g.N (g.paLength m) g.D (paX₀ m) := fun m =>
    isSeqPositions_uniformMidSectionPaPos (g.paLength m) g.hD fun n => by
      rw [hL m n, hD, hN]; norm_num
  have hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM :=
    isBinaryBipartiteAssign_waveguidePairingAlg g.numUsers_def g.hM _
  have hδT : IsBinarySlotAssign g.numUsers g.M g.T δT :=
    isBinarySlotAssign_canonicalOrthogonalSlot g.hM δM hδM
  have horth : ∀ m t, (∑ k : Fin g.numUsers, δM k m * δT k t) = 1 :=
    orthogonal_canonicalOrthogonalSlot g.hM δM hδM
  have horth_le : ∀ m t, (∑ k : Fin g.numUsers, δM k m * δT k t) ≤ 1 := fun m t => (horth m t).le
  have hpow : ∀ t, powerBudgetLeft g.numUsers g.M g.T w₀ δM δT t ≤ 1 := fun t =>
    (powerBudgetLeft_equalPowerInit_eq g zero_le_one δM δT hδM hδT horth_le t).le
  have hγ_pos : 0 < γ_g.re := by
    dsimp only [γ_g]
    rw [propConst_def, highFreqAtten_def, wavelength_def, hc, hf, he, htan]
    positivity
  have hpair : Pairwise fun i k => userXY i ≠ userXY k := by
    intro i k hik hEq
    have h0 : userXY i 0 = userXY k 0 := congrArg (· 0) hEq
    dsimp [userXY, benchmarkUserXY] at h0
    have hval : (i.val : ℝ) = (k.val : ℝ) := by linarith
    exact hik (Fin.ext (Nat.cast_injective hval))
  have hxu : ∀ k : Fin g.numUsers, userXY k 0 ∈ Set.Icc 0 10 := fun k => by
    have hk_lt : k.val < 9 := hK ▸ k.isLt
    have hk_le : (k.val : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ hk_lt
    dsimp [userXY, benchmarkUserXY]
    exact ⟨by positivity, by linarith⟩
  have hyu : ∀ k : Fin g.numUsers, userXY k 1 ∈ Set.Icc 0 30 := fun k => by
    have hm_lt : k.val % g.M < 3 := hM ▸ Nat.mod_lt k.val g.hM
    have hm_le : ((k.val % g.M : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hm_lt
    dsimp [userXY, benchmarkUserXY]
    rw [hDwg]
    exact ⟨by positivity, by linarith⟩
  have hpa_mem : ∀ m : Fin g.M, ∀ n : Fin g.N, paX₀ m n ∈ Set.Icc 0 10 := fun _ n => by
    have hmem := uniformMidSectionPaPos_mem_Icc g.hD g.hN n
    dsimp only [paX₀]
    rw [hD] at hmem ⊢
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hch_ne : ∀ (k : Fin g.numUsers) (m : Fin g.M), channelInner g userXY γ_g paX₀ m k ≠ 0 := by
    intro k m heq0
    have him : (channelInner g userXY γ_g paX₀ m k).im < 0 := by
      rw [channelInner_apply, Complex.im_sum]
      exact Finset.sum_neg
        (fun n _ => channelTerm_im_neg hf hc he hh hDwg hM hχ hL
          (hxu k) (hyu k) m (hpa_mem m) n)
        ⟨⟨0, g.hN⟩, Finset.mem_univ _⟩
    rw [heq0, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hw_ne : ∀ (k : Fin g.numUsers) (m : Fin g.M), w₀ k m ≠ 0 := fun k m => by
    dsimp only [w₀]
    rw [equalPowerInit_apply, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (div_pos one_pos (Nat.cast_pos.mpr g.hM))).ne'
  let rates : Fin g.numUsers → ℝ := fun k =>
    userRate g.T (userSinr g userXY γ_g paX₀ 1 w₀ δM δT
      (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k))
  have hrate_pos : ∀ k : Fin g.numUsers, 0 < rates k := fun k => by
    dsimp only [rates]
    rw [userRate_def]
    refine mul_pos (by positivity) (Real.logb_pos (by norm_num) ?_)
    have hsinr_pos : 0 < userSinr g userXY γ_g paX₀ 1 w₀ δM δT
        (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k) := by
      rw [userSinr_eq_activeDiv g userXY γ_g paX₀ 1 w₀ δM δT hδM hδT horth_le k]
      refine div_pos ?_ (activeInterfPlusNoise_pos_ofw _ _ _ _ one_pos w₀ k)
      rw [activeSigPow_def, passChannelMatrix_apply]
      exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (hch_ne k _) (hw_ne k _)))
    linarith
  let R_min : ℝ := Finset.univ.inf' ⟨⟨0, g.numUsers_pos⟩, Finset.mem_univ _⟩ rates
  have hR_pos : 0 < R_min :=
    (Finset.lt_inf'_iff ⟨⟨0, g.numUsers_pos⟩, Finset.mem_univ _⟩).mpr fun k _ => hrate_pos k
  have hC2 : ∀ k : Fin g.numUsers, R_min ≤ rates k :=
    fun k => Finset.inf'_le rates (Finset.mem_univ k)
  have hfeas : IsJointFeasible g userXY γ_g 1 1 R_min paX₀ w₀ δM δT :=
    (isJointFeasible_def g userXY γ_g 1 1 R_min paX₀ w₀ δM δT).mpr
      ⟨hC1, hC2, hpow, hδM, hδT, horth⟩
  have hao := ao_feasible_monotone_converges g userXY hγ_pos.le one_pos 1 hR_pos 10 δM δT
    (fun _ => paX₀) (fun _ => w₀) hfeas
    (fun _ => isAoStep_refl g userXY γ_g 1 1 R_min 10 δM δT paX₀ w₀)
  exact ⟨R_min, hR_pos, hγ_pos, hpair, hfeas, hao⟩

/-! ### Non-Constant Alternating Optimization Trajectory Witness -/

/-- Non-constant `paSweep` alternating optimization trajectory witness on `ptfePosMinRateGeom`:
starting from `uniformMidSectionPaPos` and `equalPowerInit` with strictly positive `R_{\min} > 0`,
running one full Algorithm 3 sweep (`k₁ = 1`, grid size `G = 10`) followed by remaining sweeps
produces an authentic `IsAoStep` sequence (`paX 0 → paSweep^[1] paX 0 → ...`) satisfying every
hypothesis and conclusion of `ao_feasible_monotone_converges`. -/
theorem multiWaveguide_ptfe_posMinRate_nontrivial_ao_witness :
    let g := ptfePosMinRateGeom
    let δM := passWaveguidePairing g (benchmarkUserXY g)
    let δT := canonicalOrthogonalSlot g.hM δM
    ∃ R_min : ℝ, 0 < R_min ∧
      let paSeq : ℕ → Fin g.M → Fin g.N → ℝ := fun i =>
        (paSweep g (benchmarkUserXY g) (propConst g.highFreqAtten g.highFreqPhase) 1 R_min
          (equalPowerInit g.numUsers g.M 1) δM δT 10)^[i] (uniformMidSectionPaMatrix g)
      (∀ i : ℕ, IsAoStep g (benchmarkUserXY g) (propConst g.highFreqAtten g.highFreqPhase) 1 1
        R_min 10 δM δT (paSeq i) (equalPowerInit g.numUsers g.M 1)
        (paSeq (i + 1)) (equalPowerInit g.numUsers g.M 1)) ∧
      (∀ i : ℕ, IsJointFeasible g (benchmarkUserXY g) (propConst g.highFreqAtten g.highFreqPhase)
        1 1 R_min (paSeq i) (equalPowerInit g.numUsers g.M 1) δM δT) ∧
      Monotone (fun i => jointSumRate g (benchmarkUserXY g)
        (propConst g.highFreqAtten g.highFreqPhase) (paSeq i) 1
        (equalPowerInit g.numUsers g.M 1) δM δT) ∧
      ∃ L : ℝ,
        Filter.Tendsto (fun i => jointSumRate g (benchmarkUserXY g)
          (propConst g.highFreqAtten g.highFreqPhase) (paSeq i) 1
          (equalPowerInit g.numUsers g.M 1) δM δT) Filter.atTop (nhds L) ∧
        L ≤ (g.numUsers : ℝ) / (g.T : ℝ) *
          Real.logb 2 (1 + g.N * g.pathLossConst ^ 2 * 1 / (g.h ^ 2 * 1)) := by
  intro g δM δT
  obtain ⟨R_min, hR_pos, hγ_pos, _, hfeas, _⟩ := multiWaveguide_ptfe_posMinRate_ao_witness
  let γ_g : ℂ := propConst g.highFreqAtten g.highFreqPhase
  let w₀ := equalPowerInit g.numUsers g.M 1
  let stepFn := paSweep g (benchmarkUserXY g) γ_g 1 R_min w₀ δM δT 10
  let paSeq : ℕ → Fin g.M → Fin g.N → ℝ := fun i => stepFn^[i] (uniformMidSectionPaMatrix g)
  have hsteps : ∀ i : ℕ,
      IsAoStep g (benchmarkUserXY g) γ_g 1 1 R_min 10 δM δT
        (paSeq i) w₀ (paSeq (i + 1)) w₀ := fun i => by
    refine ⟨⟨1, ?_⟩, isPowerScaChain_refl _ _ _ _ _ _ _ _⟩
    change stepFn^[i + 1] (uniformMidSectionPaMatrix g) =
      stepFn^[1] (stepFn^[i] (uniformMidSectionPaMatrix g))
    rw [Function.iterate_succ_apply', Function.iterate_one]
  obtain ⟨hinv, hmono, L, hL, hL_le⟩ :=
    ao_feasible_monotone_converges g (benchmarkUserXY g) hγ_pos.le one_pos 1 hR_pos 10 δM δT
      paSeq (fun _ => w₀) hfeas hsteps
  exact ⟨R_min, hR_pos, hsteps, hinv, hmono, L, hL, hL_le⟩

/-! ### Orthogonality-Preserving HUS Slot Selection & Erratum 6 Counterexample -/

/-- Orthogonality-enforcing HUS slot selection wrapper for Algorithm 5: accepts the binary slot
assignment `inSlotSelectionAlg K M T δ'` from Algorithm 2 whenever it satisfies the Section II-C
single-user-per-(waveguide, slot) orthogonality constraint `∀ m t, ∑ k, δM k m * δT k t = 1`, and
otherwise repairs it via `canonicalOrthogonalSlot`. -/
noncomputable def husOrthogonalSlotAlg {K M T : ℕ} (hM : 0 < M)
    (δM : Fin K → Fin M → ℝ) (δ' : Fin K → Fin T → ℝ) : Fin K → Fin T → ℝ := by
  classical
  exact let δT := inSlotSelectionAlg K M T δ'
    if ∀ m t, ∑ k : Fin K, δM k m * δT k t = 1 then δT else canonicalOrthogonalSlot hM δM

/-- Whenever `K = T * M`, `0 < M`, `0 < T`, and `δM` is a feasible binary waveguide-user pairing,
`husOrthogonalSlotAlg` always satisfies both `IsBinarySlotAssign` and cross-waveguide orthogonality
`∀ m t, ∑ k, δM k m * δT k t = 1` (and agrees with `inSlotSelectionAlg` whenever Algorithm 2's
output is already orthogonal). -/
theorem husOrthogonalSlotAlg_spec {K M T : ℕ} (hK : K = T * M) (hM : 0 < M) (hT : 0 < T)
    (δM : Fin K → Fin M → ℝ) (hδM : IsBinaryBipartiteAssign K M T δM)
    (δ' : Fin K → Fin T → ℝ) :
    IsBinarySlotAssign K M T (husOrthogonalSlotAlg hM δM δ') ∧
    (∀ m t, ∑ k : Fin K, δM k m * husOrthogonalSlotAlg hM δM δ' k t = 1) ∧
    ((∀ m t, ∑ k : Fin K, δM k m * inSlotSelectionAlg K M T δ' k t = 1) →
      husOrthogonalSlotAlg hM δM δ' = inSlotSelectionAlg K M T δ') := by
  classical
  unfold husOrthogonalSlotAlg
  dsimp only
  split_ifs with h
  · exact ⟨isBinarySlotAssign_inSlotSelectionAlg hK hT δ', h, fun _ => rfl⟩
  · exact ⟨isBinarySlotAssign_canonicalOrthogonalSlot hM δM hδM,
      orthogonal_canonicalOrthogonalSlot hM δM hδM, fun h' => absurd h' h⟩

/-- Concrete `M = 2, T = 2, K = 4` `PassGeometry` used to prove Erratum 6: Problem `(27)` /
Problem `(31)` / Problem `(35)` and Algorithm 2 omit the Section II-C cross-waveguide orthogonality
constraint `∀ m t, ∑ k, δM k m * δT k t = 1`. -/
private noncomputable def erratum6Geom : PassGeometry where
  M := 2
  N := 1
  T := 2
  hM := by norm_num
  hN := by norm_num
  hT := by norm_num
  d1 := 20
  d2 := 20
  h := 1
  Dwg := 10
  D := 20
  hd1 := by norm_num
  hd2 := by norm_num
  hh := by norm_num
  hDwg := by norm_num
  hD := by norm_num
  paLength := fun _ _ => 1
  hpaLength := fun _ _ => by norm_num
  freq := 28e9
  hfreq := by norm_num
  cLight := 3e8
  hcLight := by norm_num
  epsC := 2.08
  hepsC := by norm_num
  tanDelta := 0.0004
  htanDelta := by norm_num
  chi := 1

/-- Ground coordinates of 4 distinct users inside `[0, 20] × [0, 20]` for Erratum 6: users `0, 1`
lie at `(5, 9)` and `(15, 9)` closer to waveguide `0` (`y = 5`), while users `2, 3` lie at
`(10, 11)` and `(10, 20)` closer to waveguide `1` (`y = 15`). In this T-shaped layout,
`d_{0,1} = 10` and `d_{2,3} = 9` yield `d_{0,1} d_{2,3} = 90 > √(29 · 146) ≈ 65.07`, so scheduling
same-waveguide pairs `{0, 1}` and `{2, 3}` strictly beats every orthogonal slot assignment on
Problem `(31)`. -/
private def erratum6UserXY : Fin 4 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![5, 9]
  | ⟨1, _⟩ => ![15, 9]
  | ⟨2, _⟩ => ![10, 11]
  | ⟨3, _⟩ => ![10, 20]

/-- Optimal waveguide-user pairing `δM` for `erratum6Geom` and `erratum6UserXY`:
users `0, 1` pair with waveguide `0` and users `2, 3` pair with waveguide `1`. -/
private def erratum6Pairing : Fin 4 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 1

/-- Non-orthogonal binary slot assignment `δT*` for `erratum6Geom`: schedules `{0, 1}` in slot `0`
and `{2, 3}` in slot `1`. -/
private def erratum6OptSlot : Fin 4 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 1

private lemma erratum6_dWg_sq (k : Fin 4) (m : Fin 2) :
    (passWaveguideDistMatrix erratum6Geom erratum6UserXY k m) ^ 2 =
      match k.val, m.val with
      | 0, 0 => 17 | 0, 1 => 37
      | 1, 0 => 17 | 1, 1 => 37
      | 2, 0 => 37 | 2, 1 => 17
      | _, 0 => 226 | _, _ => 26 := by
  rw [passWaveguideDistMatrix_apply erratum6Geom erratum6UserXY k m,
    userWaveguideDist_def erratum6Geom _ _ m, PassGeometry.waveguideY_def erratum6Geom m]
  fin_cases k <;> fin_cases m <;>
    (simp only [erratum6Geom, erratum6UserXY, Fin.isValue, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val_fin_one]
     rw [Real.sq_sqrt (by positivity)]
     norm_num [max_eq_left, max_eq_right, min_eq_left, min_eq_right])

private lemma erratum6_dUser_sq (i k : Fin 4) :
    (passUserDist2D erratum6UserXY i k) ^ 2 =
      match i.val, k.val with
      | 0, 0 => 0 | 0, 1 => 100 | 0, 2 => 29 | 0, 3 => 146
      | 1, 0 => 100 | 1, 1 => 0 | 1, 2 => 29 | 1, 3 => 146
      | 2, 0 => 29 | 2, 1 => 29 | 2, 2 => 0 | 2, 3 => 81
      | 3, 0 => 146 | 3, 1 => 146 | 3, 2 => 81 | _, _ => 0 := by
  fin_cases i <;> fin_cases k <;>
    (rw [passUserDist2D_apply, EuclideanSpace.dist_eq, Fin.sum_univ_two]
     simp only [erratum6UserXY, Fin.isValue, Real.dist_eq, WithLp.equiv_symm_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
     rw [Real.sq_sqrt (by positivity)]
     norm_num)

/-- **Erratum 6 counterexample**: in `arXiv:2605.29627v1`, Section II-C (`line 234`) requires
cross-waveguide TDMA orthogonality (`∀ m t, ∑ k, δM k m * δT k t = 1`), yet Problem `(27)`,
Problem `(31)`, Problem `(35)`, and Algorithm 2 omit `δM` and this orthogonality
constraint. On a concrete 4-user, 2-waveguide, 2-slot `PassGeometry` with distinct users inside
`[0, 20] × [0, 20]` and `\sigma^2 = 1/1000`:
1. `δM` globally minimizes Problem `(28)` (`pairingObj`) over all `IsBinaryBipartiteAssign 4 2 2`,
2. `δT` is a feasible binary slot assignment (`IsBinarySlotAssign 4 2 2`) that equals
   `inSlotSelectionAlg 4 2 2 δT` and strictly beats EVERY orthogonal binary slot assignment on
   Problem `(31)` (`slotAssignedObj` at `slotOf = scheduledSlot`),
3. yet `δT` violates cross-waveguide orthogonality:
   `∃ m t, ∑ k, δM k m * δT k t = 2` (so `(δM, δT)` cannot satisfy `IsJointFeasible`). -/
theorem erratum6_hus_inSlotSelection_not_orthogonal :
    ∃ (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
      (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
      (σSq : ℝ),
      g.M = 2 ∧ g.T = 2 ∧ 0 < σSq ∧
      Pairwise (fun i k => userXY i ≠ userXY k) ∧
      IsBinaryBipartiteAssign g.numUsers g.M g.T δM ∧
      IsBinarySlotAssign g.numUsers g.M g.T δT ∧
      inSlotSelectionAlg g.numUsers g.M g.T δT = δT ∧
      (∀ η, IsBinaryBipartiteAssign g.numUsers g.M g.T η →
        pairingObj (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) δM ≤
          pairingObj (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) η) ∧
      (∀ δT_orth : Fin g.numUsers → Fin g.T → ℝ,
        IsBinarySlotAssign g.numUsers g.M g.T δT_orth →
        (∀ m t, ∑ k : Fin g.numUsers, δM k m * δT_orth k t = 1) →
        let dWg := fun k => passWaveguideDistMatrix g userXY k (scheduledWaveguide g.hM δM k)
        let dUser := passUserDist2D userXY
        slotAssignedObj g.T dWg dUser σSq (scheduledSlot g.hT δT_orth) δT_orth <
          slotAssignedObj g.T dWg dUser σSq (scheduledSlot g.hT δT) δT) ∧
      ∃ m t, (∑ k : Fin g.numUsers, δM k m * δT k t) = 2 := by
  let g := erratum6Geom
  let userXY : Fin 4 → Fin 2 → ℝ := erratum6UserXY
  let δM : Fin 4 → Fin 2 → ℝ := erratum6Pairing
  let δT : Fin 4 → Fin 2 → ℝ := erratum6OptSlot
  have hM2 : (0 : ℕ) < 2 := by decide
  let m_of : Fin 4 → Fin 2 := fun k => scheduledWaveguide (M := 2) hM2 δM k
  let dWg : Fin 4 → ℝ := fun k => passWaveguideDistMatrix g userXY k (m_of k)
  let dUser : Fin 4 → Fin 4 → ℝ := passUserDist2D userXY
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> simp
  have hpair : Pairwise fun i k => userXY i ≠ userXY k := by
    intro i k hik hEq
    fin_cases i <;> fin_cases k
    all_goals first
      | exact hik rfl
      | (have h0 := congrArg (· (0 : Fin 2)) hEq
         have h1 := congrArg (· (1 : Fin 2)) hEq
         simp [userXY, erratum6UserXY] at h0 h1)
  have hδM : IsBinaryBipartiteAssign 4 2 2 δM := by
    rw [isBinaryBipartiteAssign_def]
    refine ⟨fun k m => ?_, fun k => ?_, fun m => ?_⟩
    · fin_cases k <;> fin_cases m <;> simp [δM, erratum6Pairing]
    · fin_cases k <;> simp [Fin.sum_univ_two, δM, erratum6Pairing]
    · fin_cases m <;> (simp [Fin.sum_univ_four, δM, erratum6Pairing]; norm_num)
  have hδT : IsBinarySlotAssign 4 2 2 δT := by
    rw [isBinarySlotAssign_iff_bipartite, isBinaryBipartiteAssign_def]
    refine ⟨fun k t => ?_, fun k => ?_, fun t => ?_⟩
    · fin_cases k <;> fin_cases t <;> simp [δT, erratum6OptSlot]
    · fin_cases k <;> simp [Fin.sum_univ_two, δT, erratum6OptSlot]
    · fin_cases t <;> (simp [Fin.sum_univ_four, δT, erratum6OptSlot]; norm_num)
  have hround : inSlotSelectionAlg 4 2 2 δT = δT :=
    inSlotSelectionAlg_eq_of_binary hM2 hδT
  have hm_of : ∀ k : Fin 4, m_of k = if k.val < 2 then 0 else 1 := by
    intro k
    have hspec : δM k (m_of k) = 1 := scheduledWaveguide_spec (g := g) hδM k
    rcases hfin2 (m_of k) with h0 | h1
    · fin_cases k
      · exact h0
      · exact h0
      · rw [h0] at hspec; simp [δM, erratum6Pairing] at hspec
      · rw [h0] at hspec; simp [δM, erratum6Pairing] at hspec
    · fin_cases k
      · rw [h1] at hspec; simp [δM, erratum6Pairing] at hspec
      · rw [h1] at hspec; simp [δM, erratum6Pairing] at hspec
      · exact h1
      · exact h1
  have hpairing_opt : ∀ η : Fin 4 → Fin 2 → ℝ, IsBinaryBipartiteAssign 4 2 2 η →
      pairingObj (K := 4) (M := 2) (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) δM ≤
        pairingObj (K := 4) (M := 2) (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) η := by
    intro η hη
    have hη' := (isBinaryBipartiteAssign_def 4 2 2 η).mp hη
    have hdist_δM :
        pairingObj (K := 4) (M := 2) (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) δM =
          77 := by
      rw [pairingObj_apply]
      dsimp only [g, userXY]
      simp_rw [Fin.sum_univ_four, Fin.sum_univ_two, erratum6_dWg_sq]
      simp [δM, erratum6Pairing]
      norm_num
    rw [hdist_δM, pairingObj_apply]
    dsimp only [g, userXY]
    simp_rw [Fin.sum_univ_four, Fin.sum_univ_two, erratum6_dWg_sq]
    have h0 := hη'.2.1 0
    have h1 := hη'.2.1 1
    have h2 := hη'.2.1 2
    have h3 := hη'.2.1 3
    simp only [Fin.sum_univ_two] at h0 h1 h2 h3
    have hnn : ∀ k m, 0 ≤ η k m := fun k m => by rcases hη'.1 k m with h | h <;> linarith
    have h00 := hnn 0 0; have h01 := hnn 0 1
    have h10 := hnn 1 0; have h11 := hnn 1 1
    have h20 := hnn 2 0; have h21 := hnn 2 1
    have h30 := hnn 3 0; have h31 := hnn 3 1
    norm_num at *
    linarith
  have hdWg_sq : ∀ k : Fin 4, (dWg k) ^ 2 =
      match k.val with
      | 0 => 17 | 1 => 17 | 2 => 17 | _ => 26 := fun k => by
    dsimp only [dWg]
    rw [hm_of k, erratum6_dWg_sq]
    fin_cases k <;> norm_num
  have hslot_strict : ∀ δT_orth : Fin 4 → Fin 2 → ℝ,
      IsBinarySlotAssign 4 2 2 δT_orth →
      (∀ m t, ∑ k : Fin 4, δM k m * δT_orth k t = 1) →
      slotAssignedObj 2 dWg dUser (1 / 1000) (scheduledSlot (T := 2) hM2 δT_orth) δT_orth <
        slotAssignedObj 2 dWg dUser (1 / 1000) (scheduledSlot (T := 2) hM2 δT) δT := by
    intro δT_orth hδTo horth
    have hδTo' := (isBinaryBipartiteAssign_def 4 2 2 δT_orth).mp
      ((isBinarySlotAssign_iff_bipartite 4 2 2 δT_orth).mp hδTo)
    have hI_expand : ∀ (δ' : Fin 4 → Fin 2 → ℝ) (k : Fin 4) (t : Fin 2) (v0 v1 v2 v3 : ℝ),
        δ' 0 t = v0 → δ' 1 t = v1 → δ' 2 t = v2 → δ' 3 t = v3 →
        slotInterference dWg dUser (1 / 1000) δ' k t =
          (dWg k) ^ 2 * ((1 / 1000) +
            (if (0 : Fin 4) = k then 0 else v0 / (passUserDist2D erratum6UserXY 0 k) ^ 2) +
            (if (1 : Fin 4) = k then 0 else v1 / (passUserDist2D erratum6UserXY 1 k) ^ 2) +
            (if (2 : Fin 4) = k then 0 else v2 / (passUserDist2D erratum6UserXY 2 k) ^ 2) +
            (if (3 : Fin 4) = k then 0 else v3 / (passUserDist2D erratum6UserXY 3 k) ^ 2)) := by
      intro δ' k t v0 v1 v2 v3 h0 h1 h2 h3
      rw [slotInterference_def]
      have herase : (∑ i ∈ Finset.univ.erase k, δ' i t / dUser i k ^ 2) =
          ∑ i : Fin 4, if i = k then (0 : ℝ) else δ' i t / dUser i k ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp [Finset.mem_erase]
      rw [herase, Fin.sum_univ_four]
      dsimp only [dUser, userXY]
      rw [h0, h1, h2, h3]
      ring
    have ht_opt : ∀ k : Fin 4, scheduledSlot (T := 2) hM2 δT k =
        if k.val < 2 then 0 else 1 := fun k => by
      have hspec : δT k (scheduledSlot (T := 2) hM2 δT k) = 1 :=
        scheduledSlot_spec (g := g) hδT k
      rcases hfin2 (scheduledSlot (T := 2) hM2 δT k) with h0 | h1
      · fin_cases k
        · exact h0
        · exact h0
        · rw [h0] at hspec; simp [δT, erratum6OptSlot] at hspec
        · rw [h0] at hspec; simp [δT, erratum6OptSlot] at hspec
      · fin_cases k
        · rw [h1] at hspec; simp [δT, erratum6OptSlot] at hspec
        · rw [h1] at hspec; simp [δT, erratum6OptSlot] at hspec
        · exact h1
        · exact h1
    have hI_opt0 :
        slotInterference dWg dUser (1 / 1000) δT 0 (scheduledSlot (T := 2) hM2 δT 0) =
          187 / 1000 := by
      rw [ht_opt 0]
      change slotInterference dWg dUser (1 / 1000) δT 0 0 = 187 / 1000
      rw [hI_expand δT 0 0 1 1 0 0 rfl rfl rfl rfl, hdWg_sq 0]
      simp_rw [erratum6_dUser_sq]; norm_num
    have hI_opt1 :
        slotInterference dWg dUser (1 / 1000) δT 1 (scheduledSlot (T := 2) hM2 δT 1) =
          187 / 1000 := by
      rw [ht_opt 1]
      change slotInterference dWg dUser (1 / 1000) δT 1 0 = 187 / 1000
      rw [hI_expand δT 1 0 1 1 0 0 rfl rfl rfl rfl, hdWg_sq 1]
      simp_rw [erratum6_dUser_sq]; norm_num
    have hI_opt2 :
        slotInterference dWg dUser (1 / 1000) δT 2 (scheduledSlot (T := 2) hM2 δT 2) =
          18377 / 81000 := by
      rw [ht_opt 2]
      change slotInterference dWg dUser (1 / 1000) δT 2 1 = 18377 / 81000
      rw [hI_expand δT 2 1 0 0 1 1 rfl rfl rfl rfl, hdWg_sq 2]
      simp_rw [erratum6_dUser_sq]; norm_num
    have hI_opt3 :
        slotInterference dWg dUser (1 / 1000) δT 3 (scheduledSlot (T := 2) hM2 δT 3) =
          14053 / 40500 := by
      rw [ht_opt 3]
      change slotInterference dWg dUser (1 / 1000) δT 3 1 = 14053 / 40500
      rw [hI_expand δT 3 1 0 0 1 1 rfl rfl rfl rfl, hdWg_sq 3]
      simp_rw [erratum6_dUser_sq]; norm_num
    have h01_0 : δT_orth 0 0 + δT_orth 1 0 = 1 := by
      have h := horth 0 0
      rw [Fin.sum_univ_four] at h
      simp [δM, erratum6Pairing] at h
      linarith
    have h23_0 : δT_orth 2 0 + δT_orth 3 0 = 1 := by
      have h := horth 1 0
      rw [Fin.sum_univ_four] at h
      simp [δM, erratum6Pairing] at h
      linarith
    have hrow_o : ∀ k : Fin 4, δT_orth k 0 + δT_orth k 1 = 1 := fun k => by
      have h := hδTo'.2.1 k
      rw [Fin.sum_univ_two] at h
      exact h
    have hval0 : ∀ (k : Fin 4) (t : Fin 2), δT_orth k t = 0 ∨ δT_orth k t = 1 := hδTo'.1
    have hsched_eq : ∀ k : Fin 4,
        (δT_orth k 0 = 1 → scheduledSlot (T := 2) hM2 δT_orth k = 0) ∧
        (δT_orth k 1 = 1 → scheduledSlot (T := 2) hM2 δT_orth k = 1) := fun k => by
      have hspec : δT_orth k (scheduledSlot (T := 2) hM2 δT_orth k) = 1 :=
        scheduledSlot_spec (g := g) hδTo k
      have hr := hrow_o k
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · rcases hfin2 (scheduledSlot (T := 2) hM2 δT_orth k) with hs0 | hs1
        · exact hs0
        · rw [hs1] at hspec; linarith
      · rcases hfin2 (scheduledSlot (T := 2) hM2 δT_orth k) with hs0 | hs1
        · rw [hs0] at hspec; linarith
        · exact hs1
    have hlog_sum4 : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
        Real.logb 2 a + Real.logb 2 b + Real.logb 2 c + Real.logb 2 d =
          Real.logb 2 (a * b * c * d) := fun a b c d ha hb hc hd => by
      rw [← Real.logb_mul ha.ne' hb.ne', ← Real.logb_mul (mul_pos ha hb).ne' hc.ne',
        ← Real.logb_mul (mul_pos (mul_pos ha hb) hc).ne' hd.ne']
    have hrhs_eq : slotAssignedObj 2 dWg dUser (1 / 1000) (scheduledSlot (T := 2) hM2 δT) δT =
        (1 / (2 : ℝ)) * Real.logb 2
          ((1 + 1 / ((187 : ℝ) / 1000)) * (1 + 1 / ((187 : ℝ) / 1000)) *
           (1 + 1 / ((18377 : ℝ) / 81000)) * (1 + 1 / ((14053 : ℝ) / 40500))) := by
      rw [slotAssignedObj_def, Fin.sum_univ_four]
      simp_rw [slotRateTerm_def]
      rw [hI_opt0, hI_opt1, hI_opt2, hI_opt3]
      push_cast
      have hfact : ∀ x y z w : ℝ,
          (1 / (2 : ℝ)) * x + (1 / (2 : ℝ)) * y + (1 / (2 : ℝ)) * z + (1 / (2 : ℝ)) * w =
            (1 / (2 : ℝ)) * (x + y + z + w) := fun _ _ _ _ => by ring
      rw [hfact, hlog_sum4 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hlhs_eq : slotAssignedObj 2 dWg dUser (1 / 1000)
          (scheduledSlot (T := 2) hM2 δT_orth) δT_orth =
        (1 / (2 : ℝ)) * Real.logb 2
          ((1 + 1 / ((17493 : ℝ) / 29000)) * (1 + 1 / ((9741 : ℝ) / 73000)) *
           (1 + 1 / ((17493 : ℝ) / 29000)) * (1 + 1 / ((7449 : ℝ) / 36500))) := by
      have hI_cases :
          (slotInterference dWg dUser (1 / 1000) δT_orth 0
              (scheduledSlot (T := 2) hM2 δT_orth 0) = 17493 / 29000 ∧
            slotInterference dWg dUser (1 / 1000) δT_orth 1
              (scheduledSlot (T := 2) hM2 δT_orth 1) = 9741 / 73000 ∧
            slotInterference dWg dUser (1 / 1000) δT_orth 2
              (scheduledSlot (T := 2) hM2 δT_orth 2) = 17493 / 29000 ∧
            slotInterference dWg dUser (1 / 1000) δT_orth 3
              (scheduledSlot (T := 2) hM2 δT_orth 3) = 7449 / 36500) ∨
          (slotInterference dWg dUser (1 / 1000) δT_orth 0
              (scheduledSlot (T := 2) hM2 δT_orth 0) = 9741 / 73000 ∧
            slotInterference dWg dUser (1 / 1000) δT_orth 1
              (scheduledSlot (T := 2) hM2 δT_orth 1) = 17493 / 29000 ∧
            slotInterference dWg dUser (1 / 1000) δT_orth 2
              (scheduledSlot (T := 2) hM2 δT_orth 2) = 17493 / 29000 ∧
            slotInterference dWg dUser (1 / 1000) δT_orth 3
              (scheduledSlot (T := 2) hM2 δT_orth 3) = 7449 / 36500) := by
        rcases hval0 0 0 with h00 | h00 <;>
        rcases hval0 2 0 with h20 | h20
        · left
          have h01 : δT_orth 0 1 = 1 := by linarith [hrow_o 0]
          have h10 : δT_orth 1 0 = 1 := by linarith
          have h11 : δT_orth 1 1 = 0 := by linarith [hrow_o 1]
          have h21 : δT_orth 2 1 = 1 := by linarith [hrow_o 2]
          have h30 : δT_orth 3 0 = 1 := by linarith
          have h31 : δT_orth 3 1 = 0 := by linarith [hrow_o 3]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [(hsched_eq 0).2 h01, hI_expand δT_orth 0 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 1).1 h10, hI_expand δT_orth 1 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 2).2 h21, hI_expand δT_orth 2 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 3).1 h30, hI_expand δT_orth 3 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
        · right
          have h01 : δT_orth 0 1 = 1 := by linarith [hrow_o 0]
          have h10 : δT_orth 1 0 = 1 := by linarith
          have h11 : δT_orth 1 1 = 0 := by linarith [hrow_o 1]
          have h21 : δT_orth 2 1 = 0 := by linarith [hrow_o 2]
          have h30 : δT_orth 3 0 = 0 := by linarith
          have h31 : δT_orth 3 1 = 1 := by linarith [hrow_o 3]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [(hsched_eq 0).2 h01, hI_expand δT_orth 0 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 1).1 h10, hI_expand δT_orth 1 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 2).1 h20, hI_expand δT_orth 2 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 3).2 h31, hI_expand δT_orth 3 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
        · right
          have h01 : δT_orth 0 1 = 0 := by linarith [hrow_o 0]
          have h10 : δT_orth 1 0 = 0 := by linarith
          have h11 : δT_orth 1 1 = 1 := by linarith [hrow_o 1]
          have h21 : δT_orth 2 1 = 1 := by linarith [hrow_o 2]
          have h30 : δT_orth 3 0 = 1 := by linarith
          have h31 : δT_orth 3 1 = 0 := by linarith [hrow_o 3]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [(hsched_eq 0).1 h00, hI_expand δT_orth 0 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 1).2 h11, hI_expand δT_orth 1 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 2).2 h21, hI_expand δT_orth 2 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 3).1 h30, hI_expand δT_orth 3 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
        · left
          have h01 : δT_orth 0 1 = 0 := by linarith [hrow_o 0]
          have h10 : δT_orth 1 0 = 0 := by linarith
          have h11 : δT_orth 1 1 = 1 := by linarith [hrow_o 1]
          have h21 : δT_orth 2 1 = 0 := by linarith [hrow_o 2]
          have h30 : δT_orth 3 0 = 0 := by linarith
          have h31 : δT_orth 3 1 = 1 := by linarith [hrow_o 3]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [(hsched_eq 0).1 h00, hI_expand δT_orth 0 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 1).2 h11, hI_expand δT_orth 1 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 2).1 h20, hI_expand δT_orth 2 0 _ _ _ _ h00 h10 h20 h30, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
          · rw [(hsched_eq 3).2 h31, hI_expand δT_orth 3 1 _ _ _ _ h01 h11 h21 h31, hdWg_sq]
            simp_rw [erratum6_dUser_sq]; norm_num
      rw [slotAssignedObj_def, Fin.sum_univ_four]
      simp_rw [slotRateTerm_def]
      push_cast
      have hfact : ∀ x y z w : ℝ,
          (1 / (2 : ℝ)) * x + (1 / (2 : ℝ)) * y + (1 / (2 : ℝ)) * z + (1 / (2 : ℝ)) * w =
            (1 / (2 : ℝ)) * (x + y + z + w) := fun _ _ _ _ => by ring
      rcases hI_cases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · rw [h0, h1, h2, h3, hfact,
          hlog_sum4 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      · rw [h0, h1, h2, h3, hfact,
          hlog_sum4 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        congr 2; ring
    rw [hlhs_eq, hrhs_eq]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hviol : (∑ k : Fin 4, δM k 0 * δT k 0) = 2 := by
    rw [Fin.sum_univ_four]
    simp [δM, δT, erratum6Pairing, erratum6OptSlot]
    norm_num
  exact ⟨g, userXY, δM, δT, 1 / 1000, rfl, rfl, by norm_num, hpair, hδM, hδT, hround,
    hpairing_opt, hslot_strict, ⟨0, g.hM⟩, ⟨0, g.hT⟩, hviol⟩

end Papers.arxiv_2605_29627
