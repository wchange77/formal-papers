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

public import Papers.arxiv_2402_06941.ChannelPMF
public import Papers.arxiv_2402_06941.AsymptoticsAndCoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# End-to-End Multi-Path Trace Equivalence, Diversity Guarantees, and Concrete Witnesses

This module connects the discrete-time multi-path blockage process to the convolution PMF,
establishes the diversity-support and QoS-constrained optimization guarantees of `MC`, `MC-RC`,
and `EC-RO`, and proves joint satisfiability of all standing hypotheses on concrete mmWave channel
configurations from Dogan et al., *Achieving Low Latency at Low Outage: Multilevel Coding for
mmWave Channels* (`arXiv:2402.06941v1`).
-/

namespace Papers.arxiv_2402_06941

public section

open scoped BigOperators ENNReal

/-! ## 1. Multi-Path Trace Equivalence to `multiPathPMF` (Section III, `eq:P_X`) -/

/-- Joint blockage trace across `H` independent edge-disjoint paths over the window of `L - 1`
preceding slots and `T` code slots (`Section III`). -/
abbrev MultiPathTrace (H L T : ℕ) : Type :=
  Fin H → BlockageTrace L T

/-- Product Bernoulli weight across `H` uncorrelated edge-disjoint paths with per-slot blockage
probabilities `ε : Fin H → ℝ`. -/
def multiPathTraceWeight {H L T : ℕ} (ε : Fin H → ℝ) (Ω : MultiPathTrace H L T) : ℝ :=
  ∏ j : Fin H, traceWeight (ε j) (Ω j)

theorem multiPathTraceWeight_def {H L T : ℕ} (ε : Fin H → ℝ) (Ω : MultiPathTrace H L T) :
    multiPathTraceWeight ε Ω = ∏ j : Fin H, traceWeight (ε j) (Ω j) := by
  unfold multiPathTraceWeight; rfl

/-- Total number of packets received across all `H` paths in `T` time slots for joint trace `Ω`.
-/
def multiPathReceivedPackets {H L T : ℕ} (Ω : MultiPathTrace H L T) : ℕ :=
  ∑ j : Fin H, receivedPackets (Ω j)

theorem multiPathReceivedPackets_def {H L T : ℕ} (Ω : MultiPathTrace H L T) :
    multiPathReceivedPackets Ω = ∑ j : Fin H, receivedPackets (Ω j) := by
  unfold multiPathReceivedPackets; rfl

/-- Probability of a decidable event `P` on `MultiPathTrace H L T` under independent per-path
Bernoulli(`ε j`) blockage arrivals. -/
def multiPathTraceEventProb {H L T : ℕ} (ε : Fin H → ℝ)
    (P : MultiPathTrace H L T → Prop) [DecidablePred P] : ℝ :=
  ∑ Ω ∈ Finset.univ.filter P, multiPathTraceWeight ε Ω

theorem multiPathTraceEventProb_def {H L T : ℕ} (ε : Fin H → ℝ)
    (P : MultiPathTrace H L T → Prop) [DecidablePred P] :
    multiPathTraceEventProb ε P = ∑ Ω ∈ Finset.univ.filter P, multiPathTraceWeight ε Ω := by
  unfold multiPathTraceEventProb; rfl

private lemma traceEventProb_eq_singlePathPMF {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (r : ℕ) :
    traceEventProb ε (fun ω : BlockageTrace L T => receivedPackets ω = r) =
      (singlePathPMF T L hT hLT ε hε0 hε1 r).toReal := by
  rw [singlePathPMF_apply]
  by_cases hr : r ≤ T
  · exact prop_pmf hT hLT hr ε
  · have hr_gt : T < r := Nat.lt_of_not_le hr
    rw [singlePathPMFFun_of_gt hr_gt ε, traceEventProb_def]
    refine Finset.sum_eq_zero fun ω hω => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hle := receivedPackets_le ω
    omega

/-- Exact multi-path PMF correspondence: for `H` independent edge-disjoint paths with `1 ≤ T ≤ L`
and `ε j ∈ [0, 1]`, the probability of receiving `r` total packets over the product blockage space
`MultiPathTrace H L T` equals the `H`-fold discrete convolution `(multiPathPMF H P r).toReal`
(`Section III`, `eq:P_X`). -/
theorem multiPath_traceEventProb_eq_multiPathPMF {H T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L)
    (ε : Fin H → ℝ) (hε : ∀ j, 0 ≤ ε j ∧ ε j ≤ 1) (r : ℕ) :
    multiPathTraceEventProb ε (fun Ω : MultiPathTrace H L T => multiPathReceivedPackets Ω = r) =
      (multiPathPMF H (fun j => singlePathPMF T L hT hLT (ε j) (hε j).1 (hε j).2) r).toReal := by
  induction H generalizing r with
  | zero =>
    rw [multiPathTraceEventProb_def, multiPathPMF_zero, PMF.pure_apply]
    have huniq : ∀ Ω : MultiPathTrace 0 L T, multiPathReceivedPackets Ω = 0 := fun Ω => by
      rw [multiPathReceivedPackets_def]
      simp
    rcases eq_or_ne r 0 with rfl | hr0
    · have hfilt : (Finset.univ.filter fun Ω : MultiPathTrace 0 L T =>
          multiPathReceivedPackets Ω = 0) = Finset.univ := by
        ext Ω; simp [huniq Ω]
      rw [hfilt, Fintype.sum_unique, multiPathTraceWeight_def]
      simp
    · have hfilt : (Finset.univ.filter fun Ω : MultiPathTrace 0 L T =>
          multiPathReceivedPackets Ω = r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun Ω _ => by rw [huniq Ω]; exact hr0.symm
      rw [hfilt, Finset.sum_empty]
      simp [hr0]
  | succ H ih =>
    rw [multiPathTraceEventProb_def, multiPathPMF_succ, pmfConv_apply]
    let e : MultiPathTrace (H + 1) L T ≃ BlockageTrace L T × MultiPathTrace H L T :=
      { toFun := fun Ω => (Ω 0, fun j => Ω j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun Ω => Fin.cons_self_tail Ω
        right_inv := fun p => Prod.ext rfl (by ext j; simp) }
    have hweight : ∀ Ω : MultiPathTrace (H + 1) L T,
        multiPathTraceWeight ε Ω =
          traceWeight (ε 0) (Ω 0) *
            multiPathTraceWeight (fun j => ε j.succ) (fun j => Ω j.succ) := fun Ω => by
      rw [multiPathTraceWeight_def, multiPathTraceWeight_def, Fin.prod_univ_succ]
    have hrec : ∀ Ω : MultiPathTrace (H + 1) L T,
        multiPathReceivedPackets Ω =
          receivedPackets (Ω 0) + multiPathReceivedPackets (fun j => Ω j.succ) := fun Ω => by
      rw [multiPathReceivedPackets_def, multiPathReceivedPackets_def, Fin.sum_univ_succ]
    have hsum_eq :
        (∑ Ω ∈ Finset.univ.filter (fun Ω : MultiPathTrace (H + 1) L T =>
            multiPathReceivedPackets Ω = r), multiPathTraceWeight ε Ω) =
          ∑ p : BlockageTrace L T × MultiPathTrace H L T,
            if receivedPackets p.1 + multiPathReceivedPackets p.2 = r then
              traceWeight (ε 0) p.1 * multiPathTraceWeight (fun j => ε j.succ) p.2
            else 0 := by
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv e _ _ fun Ω => ?_
      change (if multiPathReceivedPackets Ω = r then multiPathTraceWeight ε Ω else 0) =
        if receivedPackets (Ω 0) + multiPathReceivedPackets (fun j => Ω j.succ) = r then
          traceWeight (ε 0) (Ω 0) *
            multiPathTraceWeight (fun j => ε j.succ) (fun j => Ω j.succ)
        else 0
      rw [hrec Ω, hweight Ω]
    rw [hsum_eq, Fintype.sum_prod_type]
    have hsplit :
        (∑ ω : BlockageTrace L T, ∑ Ω' : MultiPathTrace H L T,
            if receivedPackets ω + multiPathReceivedPackets Ω' = r then
              traceWeight (ε 0) ω * multiPathTraceWeight (fun j => ε j.succ) Ω'
            else 0) =
          ∑ a ∈ Finset.range (r + 1),
            (∑ ω : BlockageTrace L T, if receivedPackets ω = a then traceWeight (ε 0) ω else 0) *
              (∑ Ω' : MultiPathTrace H L T,
                if multiPathReceivedPackets Ω' = r - a then
                  multiPathTraceWeight (fun j => ε j.succ) Ω'
                else 0) := by
      have hfactor : ∀ a : ℕ,
          (∑ ω : BlockageTrace L T, if receivedPackets ω = a then traceWeight (ε 0) ω else 0) *
            (∑ Ω' : MultiPathTrace H L T,
              if multiPathReceivedPackets Ω' = r - a then
                multiPathTraceWeight (fun j => ε j.succ) Ω'
              else 0) =
            ∑ ω : BlockageTrace L T, ∑ Ω' : MultiPathTrace H L T,
              if receivedPackets ω = a ∧ multiPathReceivedPackets Ω' = r - a then
                traceWeight (ε 0) ω * multiPathTraceWeight (fun j => ε j.succ) Ω'
              else 0 := fun a => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Ω' _ => ?_
        by_cases ha1 : receivedPackets ω = a <;> by_cases ha2 : multiPathReceivedPackets Ω' = r - a
        · simp [ha1, ha2]
        · simp [ha1, ha2]
        · simp [ha1, ha2]
        · simp [ha1, ha2]
      simp_rw [hfactor]
      calc
        ∑ ω : BlockageTrace L T, ∑ Ω' : MultiPathTrace H L T,
            (if receivedPackets ω + multiPathReceivedPackets Ω' = r then
              traceWeight (ε 0) ω * multiPathTraceWeight (fun j => ε j.succ) Ω'
            else 0)
            = ∑ ω : BlockageTrace L T, ∑ Ω' : MultiPathTrace H L T,
                ∑ a ∈ Finset.range (r + 1),
                  if receivedPackets ω = a ∧ multiPathReceivedPackets Ω' = r - a then
                    traceWeight (ε 0) ω * multiPathTraceWeight (fun j => ε j.succ) Ω'
                  else 0 := by
              refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun Ω' _ => ?_
              by_cases hsum : receivedPackets ω + multiPathReceivedPackets Ω' = r
              · have hle : receivedPackets ω ≤ r := by omega
                have hsub : multiPathReceivedPackets Ω' = r - receivedPackets ω := by omega
                rw [ite_eq_left_iff.mpr (fun h => absurd hsum h)]
                symm
                rw [Finset.sum_eq_single (receivedPackets ω)]
                · rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl, hsub⟩ h]
                · intro a _ hne
                  rw [ite_eq_right_iff.mpr (fun h => absurd h.1.symm hne)]
                · intro hnot
                  exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hsum)]
                symm
                refine Finset.sum_eq_zero fun a ha => ?_
                have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => absurd (by omega) hsum]
        _ = ∑ a ∈ Finset.range (r + 1), ∑ ω : BlockageTrace L T, ∑ Ω' : MultiPathTrace H L T,
              if receivedPackets ω = a ∧ multiPathReceivedPackets Ω' = r - a then
                traceWeight (ε 0) ω * multiPathTraceWeight (fun j => ε j.succ) Ω'
              else 0 := by
            simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (r + 1))]
    rw [hsplit]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← traceEventProb_def,
      traceEventProb_eq_singlePathPMF hT hLT (hε 0).1 (hε 0).2 a,
      ← multiPathTraceEventProb_def,
      ih (fun j => ε j.succ) (fun j => hε j.succ) (r - a)]

/-- Poisson-parameterized multi-path reception distribution (`eq:eps_alpha`, `eq:P_X`): connecting
path intensities `α_j ≥ 0` directly to `multiPathPMF`. -/
theorem poisson_multiPath_traceEventProb {H T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L)
    (α : Fin H → ℝ) (hα : ∀ j, 0 ≤ α j) (r : ℕ) :
    multiPathTraceEventProb (fun j => slotBlockageProb (α j))
        (fun Ω : MultiPathTrace H L T => multiPathReceivedPackets Ω = r) =
      (multiPathPMF H (fun j =>
        singlePathPMF T L hT hLT (slotBlockageProb (α j))
          (slotBlockageProb_nonneg (hα j)) (slotBlockageProb_le_one (α j))) r).toReal :=
  multiPath_traceEventProb_eq_multiPathPMF hT hLT (fun j => slotBlockageProb (α j))
    (fun j => ⟨slotBlockageProb_nonneg (hα j), slotBlockageProb_le_one (α j)⟩) r

/-! ## 2. Diversity Support Size & Large-`μ` Full Support (`Section IV-A`) -/

/-- Number of erasure codes assigned a nonzero packet fraction (`activeCodeCount f`). -/
noncomputable def activeCodeCount {H T : ℕ} (f : Fin (H * T) → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (H * T) => f i ≠ 0).card

theorem activeCodeCount_def {H T : ℕ} (f : Fin (H * T) → ℝ) :
    activeCodeCount f = (Finset.univ.filter fun i : Fin (H * T) => f i ≠ 0).card := by
  unfold activeCodeCount; rfl

/-- Any feasible allocation `f ∈ mcSimplex H T` activates at least one erasure code. -/
theorem activeCodeCount_pos_of_mem_mcSimplex {H T : ℕ} {f : Fin (H * T) → ℝ}
    (hf : f ∈ mcSimplex H T) : 1 ≤ activeCodeCount f := by
  obtain ⟨_, hfsum⟩ := mem_mcSimplex_iff.mp hf
  rw [activeCodeCount_def, Finset.one_le_card]
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
  have hzero : ∑ i : Fin (H * T), f i = 0 :=
    Finset.sum_eq_zero fun i _ => not_not.mp (hempty (Finset.mem_univ i))
  linarith

/-- Cauchy-Schwarz diversity lower bound (`Section IV-A`): for any `f ∈ mcSimplex H T`,
`1 ≤ |supp f| * ‖f‖₂²`, so reducing `‖f‖₂²` strictly increases the lower bound `1 / ‖f‖₂²` on
the number of active erasure codes. -/
theorem inv_sum_sq_le_activeCodeCount {H T : ℕ} {f : Fin (H * T) → ℝ}
    (hf : f ∈ mcSimplex H T) :
    (1 : ℝ) ≤ (activeCodeCount f : ℝ) * ∑ i : Fin (H * T), (f i) ^ 2 := by
  obtain ⟨_, hfsum⟩ := mem_mcSimplex_iff.mp hf
  let S : Finset (Fin (H * T)) := Finset.univ.filter fun i : Fin (H * T) => f i ≠ 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  have h1 : ∑ i ∈ S, (1 : ℝ) * f i = 1 := by
    simp_rw [one_mul]
    rw [← hfsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have h2 : ∑ _i ∈ S, (1 : ℝ) = (activeCodeCount f : ℝ) := by
    rw [activeCodeCount_def, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∑ i ∈ S, (f i) ^ 2 = ∑ i : Fin (H * T), (f i) ^ 2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [h1, one_pow, h2, h3] at hcs
  exact hcs

private lemma successProb_nonneg_of_le_one {P : PMF ℕ} {N k : ℕ} (hk : k ≤ N + 1)
    (hP : ∀ r > N, P r = 0) : 0 ≤ successProb P k := by
  rw [successProb_eq_sum_Icc hP hk]
  exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private lemma successProb_le_one (P : PMF ℕ) (k : ℕ) : successProb P k ≤ 1 := by
  rw [successProb_def]
  linarith [outageProb_nonneg P k]

/-- Full-support regularization theorem (`Section IV-A`): when `P` is supported on `[0, H * T]`
and the tradeoff weight satisfies `μ > (H * T : ℝ) / 2`, the unique maximizer `f^* ∈ mcSimplex H T`
of `mcObjective P μ` assigns strictly positive probability fraction to all `H * T` erasure codes
(`activeCodeCount f^* = H * T`). -/
theorem strict_support_of_large_mu {H T : ℕ} (hHT : 0 < H * T) {P : PMF ℕ}
    (hP : ∀ r > H * T, P r = 0) {μ : ℝ} (hμ : (H * T : ℝ) / 2 < μ)
    {f : Fin (H * T) → ℝ} (hf : f ∈ mcSimplex H T)
    (hmax : IsMaxOn (mcObjective P μ) (mcSimplex H T) f) :
    (∀ i, 0 < f i) ∧ activeCodeCount f = H * T := by
  obtain ⟨hf0, hfsum⟩ := mem_mcSimplex_iff.mp hf
  have hpos_all : ∀ i₀ : Fin (H * T), 0 < f i₀ := by
    intro i₀
    by_contra hle
    have hi₀_zero : f i₀ = 0 := le_antisymm (not_lt.mp hle) (hf0 i₀)
    have hHT_pos : (0 : ℝ) < (H * T : ℝ) := by exact_mod_cast hHT
    have hHT_ne : (H * T : ℝ) ≠ 0 := ne_of_gt hHT_pos
    have hex_large : ∃ i₁ : Fin (H * T), (1 : ℝ) / (H * T : ℝ) ≤ f i₁ := by
      by_contra hnone
      push Not at hnone
      have hsum_lt : ∑ i : Fin (H * T), f i <
          ∑ _i : Fin (H * T), (1 : ℝ) / (H * T : ℝ) :=
        Finset.sum_lt_sum (fun i _ => le_of_lt (hnone i))
          ⟨i₀, Finset.mem_univ i₀, by rw [hi₀_zero]; positivity⟩
      have hconst : ∑ _i : Fin (H * T), (1 : ℝ) / (H * T : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
        push_cast
        exact div_self hHT_ne
      linarith
    obtain ⟨i₁, hi₁⟩ := hex_large
    have hi₁_pos : 0 < f i₁ := lt_of_lt_of_le (by positivity) hi₁
    have hne : i₀ ≠ i₁ := fun h => by rw [h] at hi₀_zero; linarith
    let c : Fin (H * T) → ℝ := fun i => successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ))
    have hc_mem : ∀ i : Fin (H * T), 0 ≤ c i ∧ c i ≤ 1 := fun i => by
      have hi_le : i.1 + 1 ≤ H * T + 1 := Nat.le_succ_of_le (Nat.succ_le_of_lt i.2)
      have hs0 : 0 ≤ successProb P (i.1 + 1) := successProb_nonneg_of_le_one hi_le hP
      have hs1 : successProb P (i.1 + 1) ≤ 1 := successProb_le_one P (i.1 + 1)
      have hr0 : (0 : ℝ) ≤ (i.1 + 1 : ℝ) / (H * T : ℝ) := by positivity
      have hr1 : (i.1 + 1 : ℝ) / (H * T : ℝ) ≤ 1 := by
        rw [div_le_one hHT_pos]; exact_mod_cast Nat.succ_le_of_lt i.2
      exact ⟨mul_nonneg hs0 hr0, (mul_le_mul_of_nonneg_right hs1 hr0).trans (by linarith)⟩
    have hgap_pos : 0 < (c i₀ - c i₁) + 2 * μ * f i₁ := by
      have hdiff : -1 ≤ c i₀ - c i₁ := by linarith [(hc_mem i₀).1, (hc_mem i₁).2]
      have hmul : 1 < 2 * μ * f i₁ := by
        have h2μ : (H * T : ℝ) < 2 * μ := by linarith
        calc (1 : ℝ) = (H * T : ℝ) * ((1 : ℝ) / (H * T : ℝ)) := by
              rw [mul_one_div]; exact (div_self hHT_ne).symm
          _ ≤ (H * T : ℝ) * f i₁ := mul_le_mul_of_nonneg_left hi₁ (le_of_lt hHT_pos)
          _ < (2 * μ) * f i₁ := mul_lt_mul_of_pos_right h2μ hi₁_pos
          _ = 2 * μ * f i₁ := by ring
      linarith
    have hμ_pos : 0 < μ := lt_trans (by positivity) hμ
    let δ : ℝ := min (f i₁) (((c i₀ - c i₁) + 2 * μ * f i₁) / (4 * μ))
    have hδ_pos : 0 < δ := lt_min hi₁_pos (by positivity)
    have hδ_le_f : δ ≤ f i₁ := min_le_left _ _
    have hδ_bound : 2 * μ * δ < (c i₀ - c i₁) + 2 * μ * f i₁ := by
      have hle : δ ≤ ((c i₀ - c i₁) + 2 * μ * f i₁) / (4 * μ) := min_le_right _ _
      have h2 : δ * (4 * μ) ≤ (c i₀ - c i₁) + 2 * μ * f i₁ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * μ)).mp hle
      linarith [mul_pos hμ_pos hδ_pos]
    let g : Fin (H * T) → ℝ := fun i => if i = i₀ then f i + δ else if i = i₁ then f i - δ else f i
    have hg_mem : g ∈ mcSimplex H T := by
      rw [mem_mcSimplex_iff]
      refine ⟨fun i => ?_, ?_⟩
      · dsimp [g]; split_ifs with h1 h2
        · linarith [hf0 i]
        · subst h2; linarith
        · exact hf0 i
      · have hsplit : ∀ i : Fin (H * T),
            g i = f i + (if i = i₀ then δ else 0) - (if i = i₁ then δ else 0) := fun i => by
          dsimp [g]
          by_cases h1 : i = i₀
          · subst h1; simp [hne]
          · by_cases h2 : i = i₁
            · subst h2; simp [hne.symm]
            · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ _) h)]
        linarith
    have havg_diff : mcAvgRate P g - mcAvgRate P f = δ * (c i₀ - c i₁) := by
      rw [mcAvgRate_def, mcAvgRate_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin (H * T),
          g i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ)) -
            f i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ)) =
          (if i = i₀ then δ * c i₀ else 0) - (if i = i₁ then δ * c i₁ else 0) := fun i => by
        dsimp [g, c]
        by_cases h1 : i = i₀
        · subst h1; simp [hne]; ring
        · by_cases h2 : i = i₁
          · subst h2; simp [hne.symm]; ring
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ _) h)]
      ring
    have hsq_diff : ∑ i : Fin (H * T), (g i) ^ 2 - ∑ i : Fin (H * T), (f i) ^ 2 =
        2 * δ ^ 2 - 2 * δ * f i₁ := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin (H * T), (g i) ^ 2 - (f i) ^ 2 =
          (if i = i₀ then δ ^ 2 else 0) +
            (if i = i₁ then δ ^ 2 - 2 * δ * f i₁ else 0) := fun i => by
        dsimp [g]
        by_cases h1 : i = i₀
        · subst h1; simp [hne, hi₀_zero]
        · by_cases h2 : i = i₁
          · subst h2; simp [hne.symm]; ring
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ _) h)]
      ring
    have hobj_lt : mcObjective P μ f < mcObjective P μ g := by
      have hdiff : mcObjective P μ g - mcObjective P μ f =
          δ * ((c i₀ - c i₁) + 2 * μ * f i₁ - 2 * μ * δ) := by
        rw [mcObjective_def, mcObjective_def]
        calc mcAvgRate P g - μ * ∑ i, g i ^ 2 - (mcAvgRate P f - μ * ∑ i, f i ^ 2)
            = (mcAvgRate P g - mcAvgRate P f) - μ * (∑ i, g i ^ 2 - ∑ i, f i ^ 2) := by ring
          _ = δ * (c i₀ - c i₁) - μ * (2 * δ ^ 2 - 2 * δ * f i₁) := by rw [havg_diff, hsq_diff]
          _ = δ * ((c i₀ - c i₁) + 2 * μ * f i₁ - 2 * μ * δ) := by ring
      have hpos : 0 < δ * ((c i₀ - c i₁) + 2 * μ * f i₁ - 2 * μ * δ) :=
        mul_pos hδ_pos (by linarith)
      linarith
    exact absurd (hmax hg_mem) (not_le_of_gt hobj_lt)
  refine ⟨hpos_all, ?_⟩
  rw [activeCodeCount_def, Finset.filter_true_of_mem (fun i _ => ne_of_gt (hpos_all i)),
    Finset.card_fin]

/-! ## 3. Rate-Outage Tradeoff, Graceful Degradation & QoS Optimization (`Sections IV–V`) -/

/-- Outage probability `P(R_{MC,inst}(X) < τ)` of failing to achieve instantaneous rate `τ`
under a multilevel code `f` over a channel with received-packet distribution `P` supported on
`[0, H * T]` (`Section V`, `Fig. 5a`). -/
noncomputable def rateOutageProb (P : PMF ℕ) {H T : ℕ} (f : Fin (H * T) → ℝ) (τ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (H * T + 1), if mcInstRate f r < τ then (P r).toReal else 0

theorem rateOutageProb_def (P : PMF ℕ) {H T : ℕ} (f : Fin (H * T) → ℝ) (τ : ℝ) :
    rateOutageProb P f τ =
      ∑ r ∈ Finset.range (H * T + 1), if mcInstRate f r < τ then (P r).toReal else 0 := by
  unfold rateOutageProb; rfl

theorem rateOutageProb_nonneg (P : PMF ℕ) {H T : ℕ} (f : Fin (H * T) → ℝ) (τ : ℝ) :
    0 ≤ rateOutageProb P f τ := by
  rw [rateOutageProb_def]
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem rateOutageProb_mono (P : PMF ℕ) {H T : ℕ} (f : Fin (H * T) → ℝ) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) : rateOutageProb P f τ₁ ≤ rateOutageProb P f τ₂ := by
  rw [rateOutageProb_def, rateOutageProb_def]
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Graceful performance degradation (`Sections I & IV`): whenever code `i₀` carries positive
fraction `0 < f i₀`, receiving enough packets `r₂ ≥ i₀.1 + 1` strictly increases the achieved
information rate over any `r₁ < i₀.1 + 1`. -/
theorem mcInstRate_strict_mono_of_pos {H T : ℕ} {f : Fin (H * T) → ℝ} (hf : ∀ i, 0 ≤ f i)
    {i₀ : Fin (H * T)} (hpos : 0 < f i₀) {r₁ r₂ : ℕ} (hr1 : r₁ < i₀.1 + 1)
    (hr2 : i₀.1 + 1 ≤ r₂) :
    mcInstRate f r₁ < mcInstRate f r₂ := by
  rw [mcInstRate_def, mcInstRate_def]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · omega
    · have hfi := hf i; positivity
    · exact le_rfl
  · have hnot : ¬ (i₀.1 + 1 ≤ r₁) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), ite_eq_left_iff.mpr (fun h => absurd hr2 h)]
    have hHT : (0 : ℝ) < (H * T : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i₀.2
    positivity

/-- Priority reliability bound (`Sections I & IV`): for any nonnegative allocation `f`, any
threshold `τ ≤ mcInstRate f k` is achieved with outage probability at most `P(X < k)`. -/
theorem mc_priority_level_outage_le {P : PMF ℕ} {H T : ℕ}
    {f : Fin (H * T) → ℝ} (hf : ∀ i, 0 ≤ f i) {k : ℕ} (hk : k ≤ H * T) {τ : ℝ}
    (hτ : τ ≤ mcInstRate f k) :
    rateOutageProb P f τ ≤ outageProb P k := by
  rw [rateOutageProb_def, outageProb_def]
  calc
    ∑ r ∈ Finset.range (H * T + 1), (if mcInstRate f r < τ then (P r).toReal else 0)
        ≤ ∑ r ∈ Finset.range (H * T + 1), if r < k then (P r).toReal else 0 := by
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · have hle : mcInstRate f k ≤ mcInstRate f r := mcInstRate_mono hf (not_lt.mp h2)
        linarith
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    _ = ∑ r ∈ Finset.range k, (P r).toReal := by
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega

/-- Card bound on QoS-augmented `MC-RC` support (`Section V`): adding the QoS anchor code `iStar`
to `mcrcSupport H T` combines at most `H + 1` erasure codes (e.g. `4` codes when `H = 3`). -/
theorem mcrc_qos_augmented_card {H T : ℕ} (hT : 0 < T) (iStar : Fin (H * T)) :
    (insert iStar (mcrcSupport H T)).card ≤ H + 1 :=
  (Finset.card_insert_le iStar (mcrcSupport H T)).trans (by rw [card_mcrcSupport hT])

/-- When `R ≤ ecroRate P H T γ`, the QoS-constrained simplex `mcQoSSimplex P H T γ R` is
nonempty (`Section V`, footnote 6). -/
theorem mcQoSSimplex_nonempty {P : PMF ℕ} {H T : ℕ} (hHT : 0 < H * T) {γ R : ℝ}
    (hR : R ≤ ecroRate P H T γ) :
    (mcQoSSimplex P H T γ R).Nonempty := by
  have hk_mem := Finset.mem_Icc.mp (ecroIndex_mem_Icc (P := P) hHT γ)
  let iStar : Fin (H * T) := ⟨ecroIndex P H T γ - 1, by omega⟩
  have hiStar_eq : iStar.1 + 1 = ecroIndex P H T γ := by dsimp [iStar]; omega
  refine ⟨Pi.single iStar (1 : ℝ), mem_mcQoSSimplex_iff.mpr
    ⟨mem_mcSimplex_iff.mpr ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩⟩
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp
  · have hieq : i = iStar := Fin.ext (by omega)
    subst hieq
    simp only [Pi.single_eq_same]
    have hrate_pos : 0 < ecroRate P H T γ := by
      rw [ecroRate_def]
      have hk_pos : (0 : ℝ) < (ecroIndex P H T γ : ℝ) := by exact_mod_cast hk_mem.1
      have hHT_pos : (0 : ℝ) < (H * T : ℝ) := by exact_mod_cast hHT
      positivity
    exact (div_le_one hrate_pos).mpr hR

/-- The QoS-constrained simplex `mcQoSSimplex P H T γ R` is compact. -/
theorem isCompact_mcQoSSimplex (P : PMF ℕ) (H T : ℕ) (γ R : ℝ) :
    IsCompact (mcQoSSimplex P H T γ R) := by
  have heq : mcQoSSimplex P H T γ R = mcSimplex H T ∩
      ⋂ i : Fin (H * T), {f : Fin (H * T) → ℝ |
        i.1 + 1 = ecroIndex P H T γ → R / ecroRate P H T γ ≤ f i} := by
    ext f
    simp only [mem_mcQoSSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine (isCompact_mcSimplex H T).inter_right (isClosed_iInter fun i => ?_)
  by_cases hi : i.1 + 1 = ecroIndex P H T γ
  · simp only [hi, true_implies]
    exact isClosed_le continuous_const (continuous_apply i)
  · simp only [hi, false_implies, Set.ofPred_true]
    exact isClosed_univ

/-- The QoS-constrained simplex `mcQoSSimplex P H T γ R` is convex. -/
theorem convex_mcQoSSimplex (P : PMF ℕ) (H T : ℕ) (γ R : ℝ) :
    Convex ℝ (mcQoSSimplex P H T γ R) := by
  rw [convex_iff_forall_pos]
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  obtain ⟨hf₁_s, hf₁_q⟩ := mem_mcQoSSimplex_iff.mp hf₁
  obtain ⟨hf₂_s, hf₂_q⟩ := mem_mcQoSSimplex_iff.mp hf₂
  rw [mem_mcQoSSimplex_iff]
  refine ⟨convex_iff_forall_pos.mp (convex_mcSimplex H T) hf₁_s hf₂_s ha hb hab, fun i hi => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := hf₁_q i hi
  have h2 := hf₂_q i hi
  calc R / ecroRate P H T γ = (a + b) * (R / ecroRate P H T γ) := by rw [hab, one_mul]
    _ = a * (R / ecroRate P H T γ) + b * (R / ecroRate P H T γ) := by ring
    _ ≤ a * f₁ i + b * f₂ i := add_le_add (mul_le_mul_of_nonneg_left h1 (le_of_lt ha))
        (mul_le_mul_of_nonneg_left h2 (le_of_lt hb))

/-- Existence and uniqueness (`μ > 0`) of the QoS-constrained optimal multilevel allocation
(`Section V`, footnote 6). -/
theorem exists_unique_mcQoS_maximizer {P : PMF ℕ} {H T : ℕ} (hHT : 0 < H * T) {γ R μ : ℝ}
    (hR : R ≤ ecroRate P H T γ) (hμ : 0 < μ) :
    ∃! fStar, fStar ∈ mcQoSSimplex P H T γ R ∧
      IsMaxOn (mcObjective P μ) (mcQoSSimplex P H T γ R) fStar := by
  have hcont : Continuous (mcObjective (H := H) (T := T) P μ) := by
    have heq : mcObjective (H := H) (T := T) P μ = fun f =>
        (∑ i : Fin (H * T), f i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ))) -
          μ * ∑ i : Fin (H * T), (f i) ^ 2 := by
      ext f; rw [mcObjective_def, mcAvgRate_def]
    rw [heq]; fun_prop
  obtain ⟨fStar, hfStar_mem, hfStar_max⟩ := (isCompact_mcQoSSimplex P H T γ R).exists_isMaxOn
    (mcQoSSimplex_nonempty hHT hR) hcont.continuousOn
  refine ⟨fStar, ⟨hfStar_mem, hfStar_max⟩, fun g ⟨hg_mem, hg_max⟩ => ?_⟩
  by_contra hne
  let fmid : Fin (H * T) → ℝ := fun i => (1 / 2 : ℝ) * g i + (1 - 1 / 2 : ℝ) * fStar i
  have hmid_mem : fmid ∈ mcQoSSimplex P H T γ R :=
    convex_iff_forall_pos.mp (convex_mcQoSSimplex P H T γ R) hg_mem hfStar_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hstrict := mcObjective_strictly_concave P hμ hne (t := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hle1 : mcObjective P μ fmid ≤ mcObjective P μ g := hg_max hmid_mem
  have hle2 : mcObjective P μ fmid ≤ mcObjective P μ fStar := hfStar_max hmid_mem
  change _ < mcObjective P μ fmid at hstrict
  linarith

/-- End-to-end QoS outage guarantee (`Section V`): any allocation `f ∈ mcQoSSimplex P H T γ R`
with `0 ≤ R` achieves rate at least `R` with outage probability no greater than `EC-RO`, and at
most `γ` whenever `ecroFeasible P H T γ` is nonempty. -/
theorem mcQoS_outage_prob_le {P : PMF ℕ} {H T : ℕ} (hHT : 0 < H * T)
    {γ R : ℝ} (hR : 0 ≤ R) {f : Fin (H * T) → ℝ} (hf : f ∈ mcQoSSimplex P H T γ R) :
    rateOutageProb P f R ≤ outageProb P (ecroIndex P H T γ) ∧
      ((ecroFeasible P H T γ).Nonempty → rateOutageProb P f R ≤ γ) := by
  have hk_mem := Finset.mem_Icc.mp (ecroIndex_mem_Icc (P := P) hHT γ)
  have hhf0 : ∀ i, 0 ≤ f i := (mem_mcSimplex_iff.mp (mem_mcQoSSimplex_iff.mp hf).1).1
  have hrate : R ≤ mcInstRate f (ecroIndex P H T γ) :=
    mcQoS_rate_guarantee hHT hR hf le_rfl
  have hout := mc_priority_level_outage_le (P := P) hhf0 hk_mem.2 hrate
  exact ⟨hout, fun hne => hout.trans (ecroIndex_outage_le hne)⟩

/-- Small-`T` rate decrease of `EC-RO` (`Section V`, Fig. 5b): while all codes violate the
outage threshold `γ`, `EC-RO` selects `(HT, 1)` so `R_{EC-RO} = 1 / (HT)` decreases as `T` grows.
-/
theorem ecroRate_infeasible_anti {P₁ P₂ : PMF ℕ} {H T₁ T₂ : ℕ} (hH : 0 < H) (hT1 : 0 < T₁)
    (hT : T₁ ≤ T₂) {γ : ℝ} (h1 : ¬ (ecroFeasible P₁ H T₁ γ).Nonempty)
    (h2 : ¬ (ecroFeasible P₂ H T₂ γ).Nonempty) :
    ecroRate P₂ H T₂ γ ≤ ecroRate P₁ H T₁ γ := by
  rw [ecroRate_def, ecroRate_def, ecroIndex_eq_one_of_infeasible h1,
    ecroIndex_eq_one_of_infeasible h2, Nat.cast_one]
  have hHT1 : (0 : ℝ) < (H * T₁ : ℝ) := by exact_mod_cast Nat.mul_pos hH hT1
  have hle : (H * T₁ : ℝ) ≤ (H * T₂ : ℝ) := by exact_mod_cast Nat.mul_le_mul_left H hT
  exact one_div_le_one_div_of_le hHT1 hle

/-! ## 4. Joint Non-Vacuity & Concrete mmWave Domain Witnesses (`Fig. 4`, `Section V`) -/

/-- Concrete domain witness for the symmetric multilevel design in `Fig. 4` (`H = 2`, `T = 3`,
`L = 4`, arrival intensity `α = 7.5e-4` per TTI): jointly verifies nondegenerate slot blockage
probabilities `ε ∈ (0, 1)`, single-path and multi-path PMF normalization, Proposition 2's
polarization bound, existence/uniqueness of the optimal packet fractions, full-support expansion at
`μ = 4`, and `EC-RO` index feasibility. -/
theorem witness_fig4_design :
    let H : ℕ := 2
    let T : ℕ := 3
    let L : ℕ := 4
    let α : Fin H → ℝ := fun _ => (7.5e-4 : ℝ)
    let ε : Fin H → ℝ := fun j => slotBlockageProb (α j)
    let P_path : Fin H → PMF ℕ := fun j =>
      singlePathPMF T L (by omega) (by omega) (ε j)
        (slotBlockageProb_nonneg (by norm_num)) (slotBlockageProb_le_one (α j))
    let P : PMF ℕ := multiPathPMF H P_path
    (∀ j, 0 < ε j ∧ ε j < 1) ∧
    (∑ r ∈ Finset.range (H * T + 1), (P r).toReal = 1) ∧
    (∀ j, 1 - 2 * ε j * ((T : ℝ) - 1) * (1 - ε j) ^ L ≤
      singlePathZeroProb T L (ε j) + singlePathPosProb T L (ε j) T) ∧
    (∃! fStar, fStar ∈ mcSimplex H T ∧ IsMaxOn (mcObjective P 4) (mcSimplex H T) fStar ∧
      activeCodeCount fStar = H * T) ∧
    (ecroIndex P H T 0.005 ∈ Finset.Icc 1 (H * T)) := by
  dsimp only
  have hα_pos : (0 : ℝ) < 7.5e-4 := by norm_num
  have hε_bounds : ∀ j : Fin 2, 0 < slotBlockageProb (7.5e-4 : ℝ) ∧
      slotBlockageProb (7.5e-4 : ℝ) < 1 := fun _ =>
    ⟨slotBlockageProb_pos hα_pos, slotBlockageProb_lt_one _⟩
  let P_path : Fin 2 → PMF ℕ := fun j =>
    singlePathPMF 3 4 (by norm_num) (by norm_num) (slotBlockageProb (7.5e-4 : ℝ))
      (slotBlockageProb_nonneg (by norm_num)) (slotBlockageProb_le_one _)
  let P : PMF ℕ := multiPathPMF 2 P_path
  have hP_supp : ∀ j r, 3 < r → P_path j r = 0 := fun j r hr =>
    singlePathPMF_eq_zero_of_gt 3 4 (by norm_num) (by norm_num) _ _ _ hr
  have hP_total_supp : ∀ r > 2 * 3, P r = 0 := fun r hr =>
    multiPathPMF_eq_zero_of_gt 2 3 P_path hP_supp hr
  have hnorm : ∑ r ∈ Finset.range (2 * 3 + 1), (P r).toReal = 1 :=
    sum_multiPathPMF_eq_one 2 3 P_path hP_supp
  have hpol : ∀ j : Fin 2,
      1 - 2 * slotBlockageProb (7.5e-4 : ℝ) * ((3 : ℝ) - 1) *
        (1 - slotBlockageProb (7.5e-4 : ℝ)) ^ 4 ≤
      singlePathZeroProb 3 4 (slotBlockageProb (7.5e-4 : ℝ)) +
        singlePathPosProb 3 4 (slotBlockageProb (7.5e-4 : ℝ)) 3 := fun j =>
    prop_asymptotic_regime_one (by norm_num) (by norm_num)
      (slotBlockageProb_nonneg (by norm_num)) (slotBlockageProb_le_one _)
  obtain ⟨fStar, hfStar_mem, hfStar_max⟩ :=
    exists_mcObjective_maximizer (H := 2) (T := 3) (by norm_num) P 4
  have hsupp := (strict_support_of_large_mu (H := 2) (T := 3) (by norm_num) hP_total_supp
    (μ := 4) (by norm_num) hfStar_mem hfStar_max).2
  refine ⟨hε_bounds, hnorm, hpol, ⟨fStar, ⟨hfStar_mem, hfStar_max, hsupp⟩, ?_⟩,
    ecroIndex_mem_Icc (P := P) (H := 2) (T := 3) (by norm_num) 0.005⟩
  rintro g ⟨hg_mem, hg_max, _⟩
  exact unique_mcObjective_maximizer P (μ := 4) (by norm_num) hg_mem hg_max hfStar_mem hfStar_max

/-- Concrete domain witness for the `Section V` mmWave experiment (`H = 3` paths, `T = 200` slots,
`L = 400` slots, `t_d = 250 μs`, PPP intensity `3` blockers/sec so `α = 7.5e-4` per TTI,
`γ = 0.005`, `R = 0.1 * R_{EC-RO}`): jointly verifies delay values (`50 ms` transmission, `100 ms`
blockage), `MC-RC` augmented support cardinality `≤ 4`, unique QoS-constrained maximizer `f^*`, and
its outage probability bound `rateOutageProb P f^* R ≤ outageProb P (ecroIndex P 3 200 0.005)`. -/
theorem witness_section5_qos :
    let H : ℕ := 3
    let T : ℕ := 200
    let L : ℕ := 400
    let t_d : ℝ := 250e-6
    let α : Fin H → ℝ := fun _ => 3 * t_d
    let ε : Fin H → ℝ := fun j => slotBlockageProb (α j)
    let P_path : Fin H → PMF ℕ := fun j =>
      singlePathPMF T L (by omega) (by omega) (ε j)
        (slotBlockageProb_nonneg (by norm_num)) (slotBlockageProb_le_one (α j))
    let P : PMF ℕ := multiPathPMF H P_path
    let γ : ℝ := 0.005
    let R : ℝ := 0.1 * ecroRate P H T γ
    (transmissionDelay T t_d = 0.05) ∧
    (transmissionDelay L t_d = 0.1) ∧
    (∀ j, α j = 7.5e-4 ∧ 0 < ε j ∧ ε j < 1) ∧
    (∀ iStar : Fin (H * T), (insert iStar (mcrcSupport H T)).card ≤ 4) ∧
    (0 < R ∧ R ≤ ecroRate P H T γ) ∧
    (∃ fStar, fStar ∈ mcQoSSimplex P H T γ R ∧
      IsMaxOn (mcObjective P 1) (mcQoSSimplex P H T γ R) fStar ∧
      rateOutageProb P fStar R ≤ outageProb P (ecroIndex P H T γ)) := by
  dsimp only
  have hα_val : (3 : ℝ) * (250e-6 : ℝ) = 7.5e-4 := by norm_num
  let P_path : Fin 3 → PMF ℕ := fun j =>
    singlePathPMF 200 400 (by norm_num) (by norm_num) (slotBlockageProb ((3 : ℝ) * 250e-6))
      (slotBlockageProb_nonneg (by norm_num)) (slotBlockageProb_le_one _)
  let P : PMF ℕ := multiPathPMF 3 P_path
  have hk_mem := Finset.mem_Icc.mp (ecroIndex_mem_Icc (P := P) (H := 3) (T := 200)
    (by norm_num) 0.005)
  have hrate_pos : 0 < ecroRate P 3 200 0.005 := by
    rw [ecroRate_def]
    have hk_pos : (0 : ℝ) < (ecroIndex P 3 200 0.005 : ℝ) := by exact_mod_cast hk_mem.1
    positivity
  have hR_pos : 0 < 0.1 * ecroRate P 3 200 0.005 := by positivity
  have hR_le : 0.1 * ecroRate P 3 200 0.005 ≤ ecroRate P 3 200 0.005 := by linarith
  obtain ⟨fStar, ⟨hfStar_mem, hfStar_max⟩, _⟩ :=
    exists_unique_mcQoS_maximizer (P := P) (H := 3) (T := 200) (by norm_num) hR_le (μ := 1)
      (by norm_num)
  have hout := (mcQoS_outage_prob_le (P := P) (H := 3) (T := 200) (by norm_num)
    (le_of_lt hR_pos) hfStar_mem).1
  refine ⟨?_, ?_, fun _ => ⟨hα_val, slotBlockageProb_pos (by norm_num), slotBlockageProb_lt_one _⟩,
    fun iStar => mcrc_qos_augmented_card (H := 3) (T := 200) (by norm_num) iStar,
    ⟨hR_pos, hR_le⟩, ⟨fStar, hfStar_mem, hfStar_max, hout⟩⟩
  · rw [transmissionDelay_def]; norm_num
  · rw [transmissionDelay_def]; norm_num

end

end Papers.arxiv_2402_06941
