module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Finite Time Privacy Preserving Quantized Average Consensus
   with Transmission Stopping", arXiv:2207.08244 (v1), https://arxiv.org/abs/2207.08244.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08244.Defs
public import Papers.arxiv_2207_08244.Invariants
public import Papers.arxiv_2207_08244.LemmaTwo

/-!
# Finite-Time Convergence, Transmission Stopping, and Ratio Identity

Formalizes finite-time convergence and transmission stopping of Algorithm 1
(`algo_converges_and_stops_of_substates`, `algo_converges_and_stops`) for `arXiv:2207.08244v1`
under standard Lean axioms, together with the exact stabilization denominator-factor identity
(`eq_alpha_z_y_at_stabilization`) and a `Fin 2` counterexample refuting the literal
`z_j^s = n / α` formula of `\eqref{alpha_z_y}` (`eq_alpha_z_y_counterexample`).

## Main declarations

- `Papers.arxiv_2207_08244.exists_all_leading_of_substates`
- `Papers.arxiv_2207_08244.algo_converges_and_stops_of_substates`
- `Papers.arxiv_2207_08244.algo_converges_and_stops`
- `Papers.arxiv_2207_08244.eq_alpha_z_y_at_stabilization_of_substates`
- `Papers.arxiv_2207_08244.eq_alpha_z_y_at_stabilization`
- `Papers.arxiv_2207_08244.eq_alpha_z_y_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Theorem 1 (`\label{PROP1_max}`, lines 663-684): `algo_converges_and_stops`
  - Equations `\eqref{alpha_z_y}`-`\eqref{alpha_q}` (lines 354-360):
    `eq_alpha_z_y_at_stabilization`, `eq_alpha_z_y_counterexample`
-/

public section

namespace Papers.arxiv_2207_08244

section ConvergenceHelpers

variable {V : Type*} [Fintype V]

private lemma prod_eq_of_lexLe {z₁ z₂ : ℕ} {y₁ y₂ : ℤ}
    (h₁ : lexLe z₁ y₁ z₂ y₂) (h₂ : lexLe z₂ y₂ z₁ y₁) : z₁ = z₂ ∧ y₁ = y₂ :=
  Prod.mk.inj (toLex.injective (le_antisymm (lexLe_iff_toLex.mp h₁) (lexLe_iff_toLex.mp h₂)))

private lemma post_eq_of_inMass_none {D : Digraph V} {st : AlgoState V} {j : V}
    (h : ∀ i, st.inMass i j = none) :
    zPost D st j = st.zBuf j ∧ yPost D st j = st.yBuf j := by
  classical
  constructor <;> [rw [zPost_eq_sum]; rw [yPost_eq_sum]] <;>
    · rw [Finset.sum_eq_zero, add_zero]; intro i _; by_cases hadj : D.Adj i j <;> simp [hadj, h i]

private lemma post_eq_of_inMass_single {D : Digraph V} {st : AlgoState V}
    {i j : V} {ym : ℤ} {zm : ℕ} (hadj : D.Adj i j) (hin : st.inMass i j = some (ym, zm))
    (hother : ∀ i', i' ≠ i → st.inMass i' j = none) :
    zPost D st j = st.zBuf j + zm ∧ yPost D st j = st.yBuf j + ym := by
  classical
  constructor <;> [rw [zPost_eq_sum]; rw [yPost_eq_sum]] <;>
    · rw [Finset.sum_eq_single i]
      · simp only [hadj, ↓reduceIte, hin]
      · intro i' _ hne; by_cases hadj' : D.Adj i' j <;> simp [hadj', hother i' hne]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim

private noncomputable def nzSet (D : Digraph V) (st : AlgoState V) : Finset V := by
  classical exact Finset.univ.filter fun j ↦ 0 < zPost D st j

private lemma mem_nzSet_iff {D : Digraph V} {st : AlgoState V} {j : V} :
    j ∈ nzSet D st ↔ 0 < zPost D st j := by classical simp [nzSet]

private noncomputable def nzCount (D : Digraph V) (st : AlgoState V) : ℕ := (nzSet D st).card

private noncomputable def massDest (D : Digraph V) (outOrder : OutOrder D)
    (uz : V → ℕ → ℕ) (st : AlgoState V) (i : V) : V := by
  classical exact if mTrFlag D uz st i then rrNext D outOrder i (st.rrPtr i) else i

private lemma massDest_pos {D : Digraph V} {outOrder : OutOrder D} {uz : V → ℕ → ℕ}
    {st : AlgoState V} {i : V} (h : mTrFlag D uz st i) :
    massDest D outOrder uz st i = rrNext D outOrder i (st.rrPtr i) := by
  classical simp [massDest, h]

private lemma massDest_neg {D : Digraph V} {outOrder : OutOrder D} {uz : V → ℕ → ℕ}
    {st : AlgoState V} {i : V} (h : ¬ mTrFlag D uz st i) :
    massDest D outOrder uz st i = i := by classical simp [massDest, h]

private lemma zPost_pos_of_mTrFlag {D : Digraph V} {outOrder : OutOrder D}
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) {k : ℕ} (hk : Dmax + 1 ≤ k)
    {i : V} (hm : mTrFlag D uz (algoExec D outOrder uy uz k) i) :
    0 < zPost D (algoExec D outOrder uy uz k) i := by
  have huz0 : ∀ j, 1 ≤ uz j 0 := fun j ↦ ((hSub j).uz_one_le 0 (Nat.zero_le _)).symm.le
  have h3 := ((mTrFlag_iff_of_ge hSub hk i).mp hm).2
  rw [etc3Cond_def] at h3
  rcases h3 with ⟨hz, _⟩ | ⟨_, _⟩
  · exact hz
  · have hzs := zs_pos (D := D) (outOrder := outOrder) (uy := uy) huz0 k i
    have hle := lexLe_self_nextStatePair D (algoExec D outOrder uy uz k) i
    rw [lexLe_def] at hle; rcases hle with hlt | ⟨_, _⟩ <;> omega

private lemma nzSet_succ_subset_image [DecidableEq V] {D : Digraph V} {outOrder : OutOrder D}
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) {k : ℕ} (hk : Dmax + 1 ≤ k) :
    nzSet D (algoExec D outOrder uy uz (k + 1)) ⊆ (nzSet D (algoExec D outOrder uy uz k)).image
        (massDest D outOrder uz (algoExec D outOrder uy uz k)) := by
  classical
  intro j hj; rw [mem_nzSet_iff] at hj
  by_cases hzb : 0 < (algoExec D outOrder uy uz (k + 1)).zBuf j
  · have hnm : ¬ mTrFlag D uz (algoExec D outOrder uy uz k) j := fun hm ↦ by
      rw [algoExec_succ, algoStep_zBuf_pos hm] at hzb; omega
    exact Finset.mem_image.mpr ⟨j, mem_nzSet_iff.mpr
      (by rwa [algoExec_succ, algoStep_zBuf_neg hnm] at hzb), massDest_neg hnm⟩
  · have hzb0 : (algoExec D outOrder uy uz (k + 1)).zBuf j = 0 := Nat.le_zero.mp (not_lt.mp hzb)
    let fz : V → ℕ := fun i ↦ if D.Adj i j then
      match (algoExec D outOrder uy uz (k + 1)).inMass i j with
      | some (_, zm) => zm | none => 0 else 0
    have hz := zPost_eq_sum D (algoExec D outOrder uy uz (k + 1)) j
    change zPost D _ j = (algoExec D outOrder uy uz (k + 1)).zBuf j + ∑ i : V, fz i at hz
    obtain ⟨i, _, hfi⟩ : ∃ i ∈ (Finset.univ : Finset V), fz i ≠ 0 := by
      by_contra hnone; push Not at hnone; have := Finset.sum_eq_zero hnone; omega
    by_cases hadj : D.Adj i j
    · simp only [fz, hadj, ↓reduceIte] at hfi
      cases hin : (algoExec D outOrder uy uz (k + 1)).inMass i j with
      | none => rw [hin] at hfi; simp at hfi
      | some p =>
        rw [algoExec_succ, algoStep_inMass] at hin; split_ifs at hin with hm
        exact Finset.mem_image.mpr ⟨i, mem_nzSet_iff.mpr (zPost_pos_of_mTrFlag hSub hk hm.1),
          (massDest_pos hm.1).trans hm.2⟩
    · simp [fz, hadj] at hfi

private lemma nzCount_succ_le {D : Digraph V} {outOrder : OutOrder D}
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) {k : ℕ} (hk : Dmax + 1 ≤ k) :
    nzCount D (algoExec D outOrder uy uz (k + 1)) ≤ nzCount D (algoExec D outOrder uy uz k) := by
  classical
  exact (Finset.card_le_card (nzSet_succ_subset_image hSub hk)).trans Finset.card_image_le

private lemma no_merge_step [DecidableEq V] {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v)
    (hLoopless : D.IsLoopless) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) {k : ℕ} (hk : Dmax + 1 ≤ k)
    (heq : nzCount D (algoExec D outOrder uy uz (k + 1)) =
      nzCount D (algoExec D outOrder uy uz k)) :
    nzSet D (algoExec D outOrder uy uz (k + 1)) = (nzSet D (algoExec D outOrder uy uz k)).image
        (massDest D outOrder uz (algoExec D outOrder uy uz k)) ∧
    ∀ i ∈ nzSet D (algoExec D outOrder uy uz k),
      zPost D (algoExec D outOrder uy uz (k + 1))
        (massDest D outOrder uz (algoExec D outOrder uy uz k) i) =
        zPost D (algoExec D outOrder uy uz k) i ∧
      yPost D (algoExec D outOrder uy uz (k + 1))
        (massDest D outOrder uz (algoExec D outOrder uy uz k) i) =
        yPost D (algoExec D outOrder uy uz k) i := by
  classical
  let dest := massDest D outOrder uz (algoExec D outOrder uy uz k)
  have huz0 : ∀ j, 1 ≤ uz j 0 := fun j ↦ ((hSub j).uz_one_le 0 (Nat.zero_le _)).symm.le
  have hsub_img := nzSet_succ_subset_image (D := D) (outOrder := outOrder) hSub hk
  have hcard_img : ((nzSet D (algoExec D outOrder uy uz k)).image dest).card =
      (nzSet D (algoExec D outOrder uy uz k)).card := le_antisymm Finset.card_image_le <| by
    change nzCount D (algoExec D outOrder uy uz k) ≤ _; rw [← heq]
    exact Finset.card_le_card hsub_img
  have hinj : Set.InjOn dest (nzSet D (algoExec D outOrder uy uz k)) :=
    Finset.card_image_iff.mp hcard_img
  refine ⟨Finset.eq_of_subset_of_card_le hsub_img ?_, fun i hi ↦ ?_⟩
  · change _ ≤ nzCount D (algoExec D outOrder uy uz (k + 1)); rw [heq, hcard_img]; rfl
  · set j := dest i
    have hother : ∀ i' : V, i' ≠ i → (algoExec D outOrder uy uz (k + 1)).inMass i' j = none :=
      fun i' hne ↦ by
        by_contra hnot; obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hnot
        rw [algoExec_succ, algoStep_inMass] at hp; split_ifs at hp with hm'
        exact hne (hinj (mem_nzSet_iff.mpr (zPost_pos_of_mTrFlag hSub hk hm'.1)) hi
          ((massDest_pos hm'.1).trans hm'.2))
    by_cases hm : mTrFlag D uz (algoExec D outOrder uy uz k) i
    · have hj_eq : j = rrNext D outOrder i ((algoExec D outOrder uy uz k).rrPtr i) :=
        massDest_pos (outOrder := outOrder) hm
      have hadj : D.Adj i j := hj_eq ▸ rrNext_adj outOrder (hPos i) _
      have hzbuf0 : (algoExec D outOrder uy uz (k + 1)).zBuf j = 0 := by
        by_contra hpos
        have hpos' : 0 < (algoExec D outOrder uy uz (k + 1)).zBuf j := Nat.pos_of_ne_zero hpos
        have hnm_j : ¬ mTrFlag D uz (algoExec D outOrder uy uz k) j := fun hmj ↦ by
          rw [algoExec_succ, algoStep_zBuf_pos hmj] at hpos'; omega
        have hzp_j : 0 < zPost D (algoExec D outOrder uy uz k) j := by
          rwa [algoExec_succ, algoStep_zBuf_neg hnm_j] at hpos'
        exact hLoopless i ((hinj hi (mem_nzSet_iff.mpr hzp_j) (massDest_neg hnm_j).symm) ▸ hadj)
      have hybuf0 := zBuf_eq_zero_imp_yBuf huz0 (k + 1) j hzbuf0
      have h0 := uy_uz_subCnt_eq_zero (D := D) (outOrder := outOrder) hSub hk i
      have hin_i : (algoExec D outOrder uy uz (k + 1)).inMass i j =
          some (yPost D (algoExec D outOrder uy uz k) i,
            zPost D (algoExec D outOrder uy uz k) i) := by
        have hs := algoStep_inMass_pos (D := D) (outOrder := outOrder) (uy := uy) hm hj_eq.symm
        rw [h0.1, h0.2, add_zero, add_zero] at hs; rwa [algoExec_succ]
      obtain ⟨hzp, hyp⟩ := post_eq_of_inMass_single hadj hin_i hother
      rw [hzbuf0, zero_add] at hzp; rw [hybuf0, zero_add] at hyp; exact ⟨hzp, hyp⟩
    · have hj_eq : j = i := massDest_neg hm
      have hnone : ∀ i' : V, (algoExec D outOrder uy uz (k + 1)).inMass i' j = none := fun i' ↦ by
        by_cases h : i' = i
        · subst h; rw [hj_eq, algoExec_succ]; exact algoStep_inMass_neg fun h ↦ hm h.1
        · exact hother i' h
      obtain ⟨hzp, hyp⟩ := post_eq_of_inMass_none hnone
      rw [hzp, hyp, hj_eq, algoExec_succ, algoStep_zBuf_neg hm, algoStep_yBuf_neg hm]
      exact ⟨rfl, rfl⟩

private noncomputable def valPairs (D : Digraph V) (st : AlgoState V) : Finset (ℕ × ℤ) := by
  classical exact (nzSet D st).image fun j ↦ (zPost D st j, yPost D st j)

private lemma valPairs_const_of_no_merge {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v)
    (hLoopless : D.IsLoopless) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀)
    (hNoMerge : ∀ k ≥ k₀, nzCount D (algoExec D outOrder uy uz k) =
      nzCount D (algoExec D outOrder uy uz k₀)) :
    ∀ k ≥ k₀, valPairs D (algoExec D outOrder uy uz k) =
      valPairs D (algoExec D outOrder uy uz k₀) := by
  classical
  intro k hk; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep_eq := (hNoMerge (k₀ + t + 1) (by omega)).trans (hNoMerge (k₀ + t) (by omega)).symm
    obtain ⟨hset, hpres⟩ :=
      no_merge_step hPos hLoopless outOrder hSub (by omega : Dmax + 1 ≤ k₀ + t) hstep_eq
    rw [show k₀ + (t + 1) = k₀ + t + 1 from by omega, ← ih (by omega)]
    ext p; simp only [valPairs, Finset.mem_image]; constructor
    · rintro ⟨j, hj, rfl⟩; rw [hset, Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj; exact ⟨i, hi, Prod.ext (hpres i hi).1.symm (hpres i hi).2.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨massDest D outOrder uz (algoExec D outOrder uy uz (k₀ + t)) i,
        by rw [hset]; exact Finset.mem_image_of_mem _ hi, Prod.ext (hpres i hi).1 (hpres i hi).2⟩

private lemma zBuf_eq_zPost_of_not_trigger {D : Digraph V} {st : AlgoState V} {j : V}
    (ht : ¬ triggerCond D st j) : st.zBuf j = zPost D st j ∧ st.yBuf j = yPost D st j := by
  classical
  have hnoMass : ∀ i, D.Adj i j → st.inMass i j = none := fun i hij ↦ by
    by_contra hsome; apply ht; rw [triggerCond_def]
    exact ⟨i, hij, Or.inl (Option.ne_none_iff_isSome.mp hsome)⟩
  constructor <;> [rw [zPost_eq_sum]; rw [yPost_eq_sum]] <;>
    · rw [Finset.sum_eq_zero, add_zero]; intro i _; by_cases hij : D.Adj i j
      · simp only [hij, ↓reduceIte, hnoMass i hij]
      · simp only [hij, ↓reduceIte]

private lemma lexLe_etc1Pair_of_bound {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {k : ℕ} {zStar : ℕ} {yStar : ℤ} (hzPos : 0 < zStar)
    (hBound : ∀ i : V, lexLe ((algoExec D outOrder uy uz k).zs i)
      ((algoExec D outOrder uy uz k).ys i) zStar yStar) (j : V) :
    lexLe (etc1Pair D (algoExec D outOrder uy uz k) j).1
      (etc1Pair D (algoExec D outOrder uy uz k) j).2 zStar yStar := by
  by_cases h1 : etc1Cond D (algoExec D outOrder uy uz k) j
  · obtain ⟨_, nbr, _, heq⟩ := etc1Pair_of_cond h1; rw [heq]
    rcases rxState_eq_ys_zs_or_zero k j nbr with h0 | ⟨_, hrx⟩
    · rw [h0, lexLe_def]; exact Or.inl hzPos
    · rw [hrx]; exact hBound nbr
  · rw [etc1Pair_eq_self_of_not D (algoExec D outOrder uy uz k) j h1]; exact hBound j

private lemma leader_const_of_no_merge {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀)
    (hNoMerge : ∀ k ≥ k₀, nzCount D (algoExec D outOrder uy uz k) =
      nzCount D (algoExec D outOrder uy uz k₀)) :
    ∃ (zStar : ℕ) (yStar : ℤ), 0 < zStar ∧
      (∀ p ∈ valPairs D (algoExec D outOrder uy uz k₀), lexLe p.1 p.2 zStar yStar) ∧
      (∀ k ≥ k₀ + Fintype.card V, ∀ j : V,
        (algoExec D outOrder uy uz k).zs j = zStar ∧
          (algoExec D outOrder uy uz k).ys j = yStar) ∧
      (∃ ℓ : V, ∀ k ≥ k₀ + Fintype.card V + 1,
        zPost D (algoExec D outOrder uy uz k) ℓ = zStar ∧
          yPost D (algoExec D outOrder uy uz k) ℓ = yStar) := by
  classical
  have hPos : ∀ v, 0 < D.outDegree v := outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC
  have hvp := valPairs_const_of_no_merge hPos hLoopless outOrder hSub hk₀ hNoMerge
  obtain ⟨v₀, hv₀, hz₀⟩ := exists_isLeadingMass hNontriv hPos outOrder hSub k₀
  let zStar := zPost D (algoExec D outOrder uy uz k₀) v₀
  let yStar := yPost D (algoExec D outOrder uy uz k₀) v₀
  have hmem0 : (zStar, yStar) ∈ valPairs D (algoExec D outOrder uy uz k₀) :=
    Finset.mem_image.mpr ⟨v₀, mem_nzSet_iff.mpr hz₀, rfl⟩
  have hmax0 : ∀ p ∈ valPairs D (algoExec D outOrder uy uz k₀), lexLe p.1 p.2 zStar yStar :=
    fun p hp ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp hp; hj ▸ isLeadingMass_iff_lexLe.mp hv₀ j
  have hbd : ∀ k ≥ k₀, ∀ j : V, lexLe ((algoExec D outOrder uy uz k).zs j)
      ((algoExec D outOrder uy uz k).ys j) zStar yStar := fun k hk j ↦ by
    obtain ⟨v, hv, hdom⟩ := before_second_lemma_sharp hNontriv hLoopless hSC outOrder hSub k
    obtain ⟨w, hw, hzw⟩ := exists_isLeadingMass hNontriv hPos outOrder hSub k
    have hvw :=
      prod_eq_of_lexLe (isLeadingMass_iff_lexLe.mp hv w) (isLeadingMass_iff_lexLe.mp hw v)
    obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp (hvp k hk ▸ hmem0)
    have hu := isLeadingMass_iff_lexLe.mp hw u
    rw [(Prod.mk.inj hu_eq).1, (Prod.mk.inj hu_eq).2] at hu
    have hmem_w : (zPost D (algoExec D outOrder uy uz k) w,
        yPost D (algoExec D outOrder uy uz k) w) ∈ valPairs D (algoExec D outOrder uy uz k₀) :=
      hvp k hk ▸ Finset.mem_image.mpr ⟨w, mem_nzSet_iff.mpr hzw, rfl⟩
    have heq := prod_eq_of_lexLe (hmax0 _ hmem_w) hu
    dsimp only at heq; have hdj := hdom j; rwa [← hvw.1, ← hvw.2, heq.1, heq.2] at hdj
  have hv0_next : (algoExec D outOrder uy uz (k₀ + 1)).zs v₀ = zStar ∧
      (algoExec D outOrder uy uz (k₀ + 1)).ys v₀ = yStar := by
    rw [algoExec_succ, algoStep_zs, algoStep_ys]
    by_cases ht : triggerCond D (algoExec D outOrder uy uz k₀) v₀
    · by_cases h2 : etc2Cond D (algoExec D outOrder uy uz k₀) v₀
      · rw [nextStatePair_of_etc2 ht h2]; exact ⟨rfl, rfl⟩
      · rw [nextStatePair_of_not_etc2 ht h2]
        exact prod_eq_of_lexLe (lexLe_etc1Pair_of_bound hz₀ (hbd k₀ le_rfl) v₀)
          (by rwa [etc2Cond_def, not_lexLt_iff_lexLe] at h2)
    · obtain ⟨hzb, hyb⟩ := zBuf_eq_zPost_of_not_trigger ht
      obtain ⟨hz_eq, hy_eq⟩ := zBuf_pos_eq_zs_ys k₀ v₀ (by rw [hzb]; exact hz₀)
      rw [nextStatePair_of_not_trigger ht, ← hz_eq, ← hy_eq, hzb, hyb]; exact ⟨rfl, rfl⟩
  have hknow_univ : ∀ k ≥ k₀ + Fintype.card V, ∀ j : V,
      (algoExec D outOrder uy uz k).zs j = zStar ∧
        (algoExec D outOrder uy uz k).ys j = yStar := by
    let f : ℕ → Finset V := fun t ↦ Finset.univ.filter fun u : V ↦
      (algoExec D outOrder uy uz (k₀ + 1 + t)).zs u = zStar ∧
        (algoExec D outOrder uy uz (k₀ + 1 + t)).ys u = yStar
    have hmono : ∀ t : ℕ, f t ⊆ f (t + 1) := fun t u hu ↦ by
      rw [Finset.mem_filter] at hu ⊢; refine ⟨Finset.mem_univ u, ?_⟩
      have hle1 := lexLe_zs_ys_succ (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
        (k₀ + 1 + t) u
      rw [hu.2.1, hu.2.2] at hle1; rw [show k₀ + 1 + (t + 1) = (k₀ + 1 + t) + 1 from by omega]
      exact prod_eq_of_lexLe (hbd (k₀ + 1 + t + 1) (by omega) u) hle1
    have hmin : ∀ t : ℕ, min (1 + t) (Fintype.card V) ≤ (f t).card := fun t ↦ by
      induction t with
      | zero => exact le_trans (min_le_left _ _) <|
          Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv0_next⟩⟩
      | succ t iht =>
        by_cases hlt : (f t).card < Fintype.card V
        · obtain ⟨u, hu, w, hw, hadj⟩ := hSC.exists_adj_mem_notMem
            (Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega : 0 < (f t).card)))
            fun heq ↦ hlt.ne ((congrArg Finset.card
              (Finset.coe_injective (heq.trans Finset.coe_univ.symm))).trans Finset.card_univ)
          rw [Finset.mem_coe, Finset.mem_filter] at hu hw
          have hw_mem : w ∈ f (t + 1) := by
            rw [Finset.mem_filter, show k₀ + 1 + (t + 1) = (k₀ + 1 + t) + 1 from by omega]
            exact ⟨Finset.mem_univ w, know_adj_succ_from_zero hz₀ (k₀ + 1 + t)
              (hbd ((k₀ + 1 + t) + 1) (by omega)) hu.2 hadj⟩
          have hlt' := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hmono t, fun heq ↦ hw (Finset.mem_filter.mp (heq ▸ hw_mem))⟩)
          omega
        · exact le_trans (min_le_right _ _)
            ((not_lt.mp hlt).trans (Finset.card_le_card (hmono t)))
    have huniv : f (Fintype.card V - 1) = Finset.univ := Finset.eq_univ_of_card _ <|
      le_antisymm (Finset.card_le_univ _) <|
        by simpa [show 1 + (Fintype.card V - 1) = Fintype.card V from by omega] using
          hmin (Fintype.card V - 1)
    intro k hk j
    have hj0 := (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ j :
      j ∈ f (Fintype.card V - 1))).2
    rw [show k₀ + 1 + (Fintype.card V - 1) = k₀ + Fintype.card V from by omega] at hj0
    have hle1 := lexLe_zs_ys_of_le (D := D) (outOrder := outOrder) (uy := uy) (uz := uz) hk j
    rw [hj0.1, hj0.2] at hle1; exact prod_eq_of_lexLe (hbd k (by omega) j) hle1
  refine ⟨zStar, yStar, hz₀, hmax0, hknow_univ, ?_⟩
  let t₂ := k₀ + Fintype.card V + 1
  obtain ⟨ℓ, _, hℓ_eq⟩ := Finset.mem_image.mp (hvp t₂ (by omega) ▸ hmem0)
  refine ⟨ℓ, fun k hk ↦ ?_⟩; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction s with
  | zero => exact Prod.mk.inj hℓ_eq
  | succ s ih =>
    have ih' := ih (by omega)
    have hnm : ¬ mTrFlag D uz (algoExec D outOrder uy uz (t₂ + s)) ℓ := fun hm ↦ by
      have h3 := ((mTrFlag_iff_of_ge hSub (by omega : Dmax + 1 ≤ t₂ + s) ℓ).mp hm).2
      have hns := hknow_univ (t₂ + s + 1) (by omega) ℓ
      rw [algoExec_succ, algoStep_zs, algoStep_ys] at hns
      rw [etc3Cond_def, hns.1, hns.2, ih'.1, ih'.2] at h3; omega
    obtain ⟨_, hpres⟩ := no_merge_step hPos hLoopless outOrder hSub (by omega : Dmax + 1 ≤ t₂ + s)
      ((hNoMerge (t₂ + s + 1) (by omega)).trans (hNoMerge (t₂ + s) (by omega)).symm)
    have hres := hpres ℓ (mem_nzSet_iff.mpr (ih'.1 ▸ hz₀)); rw [massDest_neg hnm] at hres
    rw [show t₂ + (s + 1) = t₂ + s + 1 from by omega, hres.1, hres.2]; exact ih'

private noncomputable def txCount {D : Digraph V} (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (t₀ : ℕ) (u : V) (m : ℕ) : ℕ := by
  classical
  exact ∑ s ∈ Finset.range m, if mTrFlag D uz (algoExec D outOrder uy uz (t₀ + s)) u then 1 else 0

private lemma txCount_succ {D : Digraph V} (outOrder : OutOrder D)
    (uy : V → ℕ → ℤ) (uz : V → ℕ → ℕ) (t₀ : ℕ) (u : V) (m : ℕ) :
    txCount outOrder uy uz t₀ u (m + 1) = txCount outOrder uy uz t₀ u m +
      @ite _ (mTrFlag D uz (algoExec D outOrder uy uz (t₀ + m)) u)
        (Classical.propDecidable _) 1 0 := by
  classical rw [txCount, txCount, Finset.sum_range_succ]

private lemma rrPtr_add_eq_mod {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (t₀ : ℕ) {u : V} (hpos : 0 < D.outDegree u) (m : ℕ) :
    (algoExec D outOrder uy uz (t₀ + m)).rrPtr u =
      ((algoExec D outOrder uy uz t₀).rrPtr u +
        txCount outOrder uy uz t₀ u m) % D.outDegree u := by
  classical
  induction m with
  | zero =>
    rw [Nat.add_zero, show txCount outOrder uy uz t₀ u 0 = 0 from by simp [txCount], add_zero]
    exact (Nat.mod_eq_of_lt (rrPtr_lt_outDegree (D := D) (outOrder := outOrder)
      (uy := uy) (uz := uz) t₀ hpos)).symm
  | succ m ih =>
    rw [show t₀ + (m + 1) = (t₀ + m) + 1 from by omega, algoExec_succ, algoStep_rrPtr,
      txCount_succ, ih]
    by_cases hm : mTrFlag D uz (algoExec D outOrder uy uz (t₀ + m)) u <;>
      simp only [hm, ↓reduceIte, Nat.mod_add_mod, add_assoc, add_zero]

private lemma exists_step_of_stepwise (g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hstep : ∀ s, g (s + 1) = g s ∨ g (s + 1) = g s + 1)
    {N j : ℕ} (hj : j < g N) : ∃ s < N, g s = j ∧ g (s + 1) = j + 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hlt : j < g N
    · obtain ⟨s, hs, h1, h2⟩ := ih hlt; exact ⟨s, Nat.lt_succ_of_lt hs, h1, h2⟩
    · rcases hstep N with h | h <;> [omega; exact ⟨N, Nat.lt_succ_self N, by omega, by omega⟩]

private lemma exists_merge_of_follower {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀)
    {f₀ : V} (hf₀_pos : 0 < zPost D (algoExec D outOrder uy uz k₀) f₀)
    (hf₀_not : ¬ IsLeadingMass D (algoExec D outOrder uy uz k₀) f₀) :
    ∃ k₁ > k₀, nzCount D (algoExec D outOrder uy uz k₁) <
      nzCount D (algoExec D outOrder uy uz k₀) := by
  classical
  have hPos : ∀ v, 0 < D.outDegree v := outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC
  have huz0 : ∀ j, 1 ≤ uz j 0 := fun j ↦ ((hSub j).uz_one_le 0 (Nat.zero_le _)).symm.le
  by_contra hnone; push Not at hnone
  have hNoMerge : ∀ k ≥ k₀, nzCount D (algoExec D outOrder uy uz k) =
      nzCount D (algoExec D outOrder uy uz k₀) := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with | zero => simp | succ d ih =>
      rw [show k₀ + (d + 1) = (k₀ + d) + 1 from by omega]
      exact le_antisymm ((nzCount_succ_le (D := D) (outOrder := outOrder) hSub
        (by omega : Dmax + 1 ≤ k₀ + d)).trans_eq (ih (by omega))) (hnone _ (by omega))
  obtain ⟨zStar, yStar, hz₀, hmax0, hknow_univ, ⟨ℓ, hℓ⟩⟩ :=
    leader_const_of_no_merge hNontriv hLoopless hSC outOrder hSub hk₀ hNoMerge
  have hvp := valPairs_const_of_no_merge hPos hLoopless outOrder hSub hk₀ hNoMerge
  have hf₀_lt : lexLt (zPost D (algoExec D outOrder uy uz k₀) f₀)
      (yPost D (algoExec D outOrder uy uz k₀) f₀) zStar yStar := by
    by_contra hnot; rw [not_lexLt_iff_lexLe] at hnot
    obtain ⟨h1, h2⟩ := prod_eq_of_lexLe (hmax0 _ (Finset.mem_image.mpr
      ⟨f₀, mem_nzSet_iff.mpr hf₀_pos, rfl⟩)) hnot
    dsimp only at h1 h2; refine hf₀_not (isLeadingMass_iff_lexLe.mpr fun i ↦ ?_)
    by_cases hi : 0 < zPost D (algoExec D outOrder uy uz k₀) i
    · rw [h1, h2]; exact hmax0 _ (Finset.mem_image.mpr ⟨i, mem_nzSet_iff.mpr hi, rfl⟩)
    · have hi0 : zPost D (algoExec D outOrder uy uz k₀) i = 0 := Nat.le_zero.mp (not_lt.mp hi)
      rw [hi0, zPost_eq_zero_imp_yPost huz0 k₀ i hi0, lexLe_def]; exact Or.inl hf₀_pos
  let t₂ := k₀ + Fintype.card V + 1
  let P : Finset (ℕ × ℤ) := insert (0, 0) (valPairs D (algoExec D outOrder uy uz k₀))
  let Q : Finset (Option (ℤ × ℕ)) := insert none (P.image fun p ↦ some (p.2, p.1))
  let Snap := (V → ↥P) × (V → V → ↥Q) × (∀ j : V, Fin (D.outDegree j))
  have hP_post : ∀ t ≥ k₀, ∀ j : V,
      (zPost D (algoExec D outOrder uy uz t) j,
        yPost D (algoExec D outOrder uy uz t) j) ∈ P := fun t ht j ↦ by
    by_cases hz : 0 < zPost D (algoExec D outOrder uy uz t) j
    · exact Finset.mem_insert_of_mem <|
        (hvp t ht).symm ▸ Finset.mem_image.mpr ⟨j, mem_nzSet_iff.mpr hz, rfl⟩
    · have hz0 : zPost D (algoExec D outOrder uy uz t) j = 0 := Nat.le_zero.mp (not_lt.mp hz)
      rw [hz0, zPost_eq_zero_imp_yPost huz0 t j hz0]; exact Finset.mem_insert_self _ _
  have hP_buf : ∀ t ≥ k₀ + 1, ∀ j : V,
      ((algoExec D outOrder uy uz t).zBuf j, (algoExec D outOrder uy uz t).yBuf j) ∈ P :=
    fun t ht j ↦ by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [algoExec_succ, algoStep_zBuf, algoStep_yBuf]
      split_ifs <;> [exact Finset.mem_insert_self _ _; exact hP_post t' (by omega) j]
  have hQ_mass : ∀ t ≥ k₀ + 1, ∀ i j : V, (algoExec D outOrder uy uz t).inMass i j ∈ Q :=
    fun t ht i j ↦ by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [algoExec_succ, algoStep_inMass]; split_ifs with hm
      · have h0 := uy_uz_subCnt_eq_zero (D := D) (outOrder := outOrder) hSub
          (by omega : Dmax + 1 ≤ t') i
        rw [h0.1, h0.2, add_zero, add_zero]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hP_post t' (by omega) i, rfl⟩)
      · exact Finset.mem_insert_self _ _
  let snap : Fin (Fintype.card Snap + 1) → Snap := fun m ↦
    (fun j ↦ ⟨(_, _), hP_buf (t₂ + m.1) (by omega) j⟩,
     fun i j ↦ ⟨_, hQ_mass (t₂ + m.1) (by omega) i j⟩,
     fun j ↦ ⟨_, rrPtr_lt_outDegree (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
       (t₂ + m.1) (hPos j)⟩)
  obtain ⟨m₁, m₂, hne_m, heq_snap⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt snap (by simp : Fintype.card Snap < _)
  obtain ⟨x, y, hxy, hsxy⟩ : ∃ x y : Fin (Fintype.card Snap + 1), x.1 < y.1 ∧ snap x = snap y :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne_m)).elim
      (fun h ↦ ⟨m₁, m₂, h, heq_snap⟩) (fun h ↦ ⟨m₂, m₁, h, heq_snap.symm⟩)
  let a := x.1; let b := y.1; let N := b - a; have hN_pos : 0 < N := by omega
  let S : Set V := {v : V | ∃ s < N, 0 < zPost D (algoExec D outOrder uy uz (t₂ + a + s)) v ∧
    lexLt (zPost D (algoExec D outOrder uy uz (t₂ + a + s)) v)
      (yPost D (algoExec D outOrder uy uz (t₂ + a + s)) v) zStar yStar}
  have hS_ne : S.Nonempty := by
    have hmem_f₀ : (zPost D (algoExec D outOrder uy uz k₀) f₀,
        yPost D (algoExec D outOrder uy uz k₀) f₀) ∈
        valPairs D (algoExec D outOrder uy uz (t₂ + a)) :=
      (hvp (t₂ + a) (by omega)).symm ▸
        Finset.mem_image.mpr ⟨f₀, mem_nzSet_iff.mpr hf₀_pos, rfl⟩
    obtain ⟨f, hf_nz, hf_eq⟩ := Finset.mem_image.mp hmem_f₀
    obtain ⟨h1, h2⟩ := Prod.mk.inj hf_eq
    exact ⟨f, 0, hN_pos, by rwa [Nat.add_zero, ← mem_nzSet_iff], by rwa [Nat.add_zero, h1, h2]⟩
  have hS_nu : S ≠ Set.univ := fun heq_univ ↦ by
    obtain ⟨s, _, _, hlt⟩ := (heq_univ.symm ▸ Set.mem_univ ℓ : ℓ ∈ S)
    have hℓ_s := hℓ (t₂ + a + s) (by omega)
    rw [hℓ_s.1, hℓ_s.2, lexLt_def] at hlt; rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  obtain ⟨u, hu, w, hw, hadj⟩ := hSC.exists_adj_mem_notMem hS_ne hS_nu
  obtain ⟨s₀, hs₀, hzu₀, _⟩ := hu
  let tx := txCount outOrder uy uz (t₂ + a) u
  have hm_s0 : mTrFlag D uz (algoExec D outOrder uy uz (t₂ + a + s₀)) u :=
    mTrFlag_of_lexLt_zs_ys hzu₀ <|
      by have hst := hknow_univ (t₂ + a + s₀) (by omega) u; rwa [hst.1, hst.2]
  have htx_pos : 1 ≤ tx N :=
    (by dsimp only [tx]; rw [txCount_succ, ite_eq_left_iff.mpr fun h ↦ absurd hm_s0 h]; omega :
      1 ≤ tx (s₀ + 1)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : s₀ + 1 ≤ N)))
  have hrr_N : ((algoExec D outOrder uy uz (t₂ + a)).rrPtr u + tx N) % D.outDegree u =
      (algoExec D outOrder uy uz (t₂ + a)).rrPtr u := by
    have h1 := rrPtr_add_eq_mod (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
      (t₂ + a) (hPos u) N
    have hrr_ab := congrArg Fin.val (congrFun (congrArg (fun s : Snap ↦ s.2.2) hsxy) u)
    dsimp only [snap] at hrr_ab; rw [show t₂ + a + N = t₂ + b from by omega, ← hrr_ab] at h1
    exact h1.symm
  have hr₀_lt := rrPtr_lt_outDegree (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
    (t₂ + a) (hPos u)
  have hd_le_tx : D.outDegree u ≤ tx N := by
    by_contra hlt; push Not at hlt
    by_cases hlt2 : (algoExec D outOrder uy uz (t₂ + a)).rrPtr u + tx N < D.outDegree u
    · rw [Nat.mod_eq_of_lt hlt2] at hrr_N; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hrr_N; omega
  obtain ⟨idx, hidx⟩ := rrNext_eq_of_mem outOrder hadj
  let j := (idx.1 + D.outDegree u - (algoExec D outOrder uy uz (t₂ + a)).rrPtr u) % D.outDegree u
  have hj_mod : ((algoExec D outOrder uy uz (t₂ + a)).rrPtr u + j) % D.outDegree u = idx.1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show (algoExec D outOrder uy uz (t₂ + a)).rrPtr u +
        (idx.1 + D.outDegree u - (algoExec D outOrder uy uz (t₂ + a)).rrPtr u) =
        idx.1 + D.outDegree u from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
  obtain ⟨s, hs_lt, htx_s, _⟩ := exists_step_of_stepwise tx (by simp [tx, txCount] : tx 0 = 0)
    (fun s ↦ by dsimp only [tx]; rw [txCount_succ]; split_ifs <;> simp)
    (lt_of_lt_of_le (Nat.mod_lt _ (hPos u)) hd_le_tx)
  have hm_s : mTrFlag D uz (algoExec D outOrder uy uz (t₂ + a + s)) u := by
    have hdiff := txCount_succ outOrder uy uz (t₂ + a) u s
    change tx (s + 1) = tx s + _ at hdiff; split_ifs at hdiff with h <;> [exact h; omega]
  have hdest_s : massDest D outOrder uz (algoExec D outOrder uy uz (t₂ + a + s)) u = w := by
    rw [massDest_pos hm_s, rrPtr_add_eq_mod (t₂ + a) (hPos u) s]
    dsimp only [tx] at htx_s; rw [htx_s, hj_mod, hidx]
  have hzp_s := zPost_pos_of_mTrFlag hSub (by omega : Dmax + 1 ≤ t₂ + a + s) hm_s
  have hlt_s : lexLt (zPost D (algoExec D outOrder uy uz (t₂ + a + s)) u)
      (yPost D (algoExec D outOrder uy uz (t₂ + a + s)) u) zStar yStar := by
    have h3 := ((mTrFlag_iff_of_ge hSub (by omega : Dmax + 1 ≤ t₂ + a + s) u).mp hm_s).2
    have hns := hknow_univ (t₂ + a + s + 1) (by omega) u
    rw [algoExec_succ, algoStep_zs, algoStep_ys] at hns
    rw [etc3Cond_def, hns.1, hns.2] at h3; rw [lexLt_def]
    exact h3.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h)
  obtain ⟨_, hpres⟩ :=
    no_merge_step hPos hLoopless outOrder hSub (by omega : Dmax + 1 ≤ t₂ + a + s)
      ((hNoMerge (t₂ + a + s + 1) (by omega)).trans (hNoMerge (t₂ + a + s) (by omega)).symm)
  have hnext := hpres u (mem_nzSet_iff.mpr hzp_s); rw [hdest_s] at hnext; refine hw ?_
  by_cases hs1 : s + 1 < N
  · have hss : t₂ + a + (s + 1) = t₂ + a + s + 1 := by omega
    exact ⟨s + 1, hs1, by rw [hss, hnext.1]; exact hzp_s,
      by rw [hss, hnext.1, hnext.2]; exact hlt_s⟩
  · have hpost_ab : zPost D (algoExec D outOrder uy uz (t₂ + a)) w =
        zPost D (algoExec D outOrder uy uz (t₂ + b)) w ∧
        yPost D (algoExec D outOrder uy uz (t₂ + a)) w =
        yPost D (algoExec D outOrder uy uz (t₂ + b)) w := by
      have hw1 := congrArg Subtype.val (congrFun (congrArg Prod.fst hsxy) w)
      dsimp only [snap] at hw1
      have hm_w : ∀ i, (algoExec D outOrder uy uz (t₂ + a)).inMass i w =
          (algoExec D outOrder uy uz (t₂ + b)).inMass i w := fun i ↦
        congrArg Subtype.val (congrFun (congrFun (congrArg (fun s : Snap ↦ s.2.1) hsxy) i) w)
      constructor <;> [rw [zPost_eq_sum, zPost_eq_sum, (Prod.mk.inj hw1).1];
        rw [yPost_eq_sum, yPost_eq_sum, (Prod.mk.inj hw1).2]] <;>
        · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hm_w i]
    rw [show t₂ + a + s + 1 = t₂ + b from by omega] at hnext
    exact ⟨0, hN_pos, by rw [Nat.add_zero, hpost_ab.1, hnext.1]; exact hzp_s,
      by rw [Nat.add_zero, hpost_ab.1, hpost_ab.2, hnext.1, hnext.2]; exact hlt_s⟩

omit [Fintype V] in
private lemma substates_of_assign {Dmax : ℕ} {Vp : Set V} {yInit : V → ℤ}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (hAssign : IsValidAssignment Dmax Vp yInit uy uz) :
    ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v) := fun v ↦ by
  classical
  by_cases hv : v ∈ Vp
  · exact (((isValidAssignment_def Dmax Vp yInit uy uz).mp hAssign).1 v hv).toIsValidSubstates
  · exact ((isValidAssignment_def Dmax Vp yInit uy uz).mp hAssign).2 v hv

end ConvergenceHelpers

section ConvergenceTheorems

variable {V : Type*} [Fintype V]

/-- Finite-time stabilization to leading masses for any valid substate initialization. -/
theorem exists_all_leading_of_substates {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) :
    ∃ k₀ ≥ Dmax + 1, ∀ j : V,
      0 < zPost D (algoExec D outOrder uy uz k₀) j →
      IsLeadingMass D (algoExec D outOrder uy uz k₀) j := by
  classical
  have haux : ∀ m k₀ : ℕ, Dmax + 1 ≤ k₀ → nzCount D (algoExec D outOrder uy uz k₀) = m →
      ∃ k ≥ Dmax + 1, ∀ j : V, 0 < zPost D (algoExec D outOrder uy uz k) j →
        IsLeadingMass D (algoExec D outOrder uy uz k) j := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
      intro k₀ hk₀ hm
      by_cases hAll : ∀ j : V, 0 < zPost D (algoExec D outOrder uy uz k₀) j →
          IsLeadingMass D (algoExec D outOrder uy uz k₀) j
      · exact ⟨k₀, hk₀, hAll⟩
      · push Not at hAll; obtain ⟨f₀, hf₀_pos, hf₀_not⟩ := hAll
        obtain ⟨k₁, _, hlt⟩ := exists_merge_of_follower hNontriv hLoopless hSC outOrder hSub
          hk₀ hf₀_pos hf₀_not
        exact ih (nzCount D (algoExec D outOrder uy uz k₁)) (hm ▸ hlt) k₁ (by omega) rfl
  exact haux _ (Dmax + 1) le_rfl rfl

/-- **Sharp stabilization denominator-factor identity (general substates)**: once Algorithm 1
stabilizes (`k ≥ K`), letting `c` be the number of nodes holding nonzero post-reception mass,
every node satisfies `0 < zs j`, `c * zs j = Fintype.card V * (Dmax + 2)`, and
`(c : ℤ) * ys j = (Dmax + 2 : ℤ) * ∑ l, yInit l`. -/
theorem eq_alpha_z_y_at_stabilization_of_substates {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) :
    ∃ K : ℕ, Dmax + 1 ≤ K ∧ ∀ k ≥ K,
      HasReachedConsensus (algoExec D outOrder uy uz k) yInit ∧
      IsSilent D uz (algoExec D outOrder uy uz k) ∧
      let c := {j : V | 0 < zPost D (algoExec D outOrder uy uz k) j}.ncard
      1 ≤ c ∧ ∀ j : V,
        0 < (algoExec D outOrder uy uz k).zs j ∧
        c * (algoExec D outOrder uy uz k).zs j = Fintype.card V * (Dmax + 2) ∧
        (c : ℤ) * (algoExec D outOrder uy uz k).ys j = (Dmax + 2 : ℤ) * ∑ l : V, yInit l := by
  classical
  have hPos : ∀ v, 0 < D.outDegree v := outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC
  have huz0 : ∀ j, 1 ≤ uz j 0 := fun j ↦ ((hSub j).uz_one_le 0 (Nat.zero_le _)).symm.le
  obtain ⟨k₀, hk₀, hAll⟩ := exists_all_leading_of_substates hNontriv hLoopless hSC outOrder hSub
  obtain ⟨zStar, yStar, hzPos, hM, _, hCons⟩ :=
    second_lemma_repaired hNontriv hLoopless hSC outOrder hSub hk₀ hAll
  refine ⟨k₀ + Fintype.card V, by omega, fun k hk ↦ ?_⟩
  obtain ⟨hState, hReach, hSil⟩ := hCons k hk; refine ⟨hReach, hSil, ?_⟩
  let S : Finset V := Finset.univ.filter fun j : V ↦ 0 < zPost D (algoExec D outOrder uy uz k) j
  dsimp only
  rw [show {j : V | 0 < zPost D (algoExec D outOrder uy uz k) j}.ncard = S.card from by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext j; simp [S]]
  obtain ⟨v₀, _, hv₀⟩ := exists_isLeadingMass hNontriv hPos outOrder hSub k
  have hz0 : ∀ j ∉ S, zPost D (algoExec D outOrder uy uz k) j = 0 := fun j hj ↦
    Nat.le_zero.mp (not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  have hcz : S.card * zStar = Fintype.card V * (Dmax + 2) := by
    rw [← sum_zPost_eq hPos outOrder hSub (by omega : Dmax + 1 ≤ k),
      show S.card * zStar = ∑ j : V, if j ∈ S then zStar else 0 from by simp [Finset.sum_ite_mem]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : j ∈ S <;> simp only [hmem, ↓reduceIte]
    · exact ((hM k (by omega) j).2 (Finset.mem_filter.mp hmem).2).2.1.symm
    · exact (hz0 j hmem).symm
  have hcy : (S.card : ℤ) * yStar = (Dmax + 2 : ℤ) * ∑ l : V, yInit l := by
    rw [← sum_yPost_eq hPos outOrder hSub (by omega : Dmax + 1 ≤ k),
      show (S.card : ℤ) * yStar = ∑ j : V, if j ∈ S then yStar else 0 from by
        simp [Finset.sum_ite_mem]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : j ∈ S <;> simp only [hmem, ↓reduceIte]
    · exact ((hM k (by omega) j).2 (Finset.mem_filter.mp hmem).2).2.2.symm
    · exact (zPost_eq_zero_imp_yPost huz0 k j (hz0 j hmem)).symm
  refine ⟨Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩, fun j ↦ ?_⟩
  rw [(hState j).1, (hState j).2]; exact ⟨hzPos, hcz, hcy⟩

/-- **Finite-time convergence and transmission stopping (general substates)**: under `hNontriv`,
`D.IsLoopless`, `D.IsStronglyConnected`, and valid substates `IsValidSubstates`, Algorithm 1
reaches exact quantized average consensus (`HasReachedConsensus`) and complete transmission
silence (`IsSilent`) in finite time, with `0 < zs j` and `(card V) * ys j = zs j * ∑ yInit`. -/
theorem algo_converges_and_stops_of_substates {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) :
    ∃ K : ℕ, Dmax + 1 ≤ K ∧ ∀ k ≥ K,
      HasReachedConsensus (algoExec D outOrder uy uz k) yInit ∧
      IsSilent D uz (algoExec D outOrder uy uz k) ∧
      ∀ j : V,
        0 < (algoExec D outOrder uy uz k).zs j ∧
        (Fintype.card V : ℤ) * (algoExec D outOrder uy uz k).ys j =
          ((algoExec D outOrder uy uz k).zs j : ℤ) * ∑ l : V, yInit l := by
  obtain ⟨K, hK, h⟩ :=
    eq_alpha_z_y_at_stabilization_of_substates hNontriv hLoopless hSC outOrder hSub
  refine ⟨K, hK, fun k hk ↦ ?_⟩
  obtain ⟨hReach, hSil, hc1, hAll⟩ := h k hk
  refine ⟨hReach, hSil, fun j ↦ ⟨(hAll j).1, ?_⟩⟩
  obtain ⟨_, hcz, hcy⟩ := hAll j
  set c := {j : V | 0 < zPost D (algoExec D outOrder uy uz k) j}.ncard
  have hcz' : (c : ℤ) * ((algoExec D outOrder uy uz k).zs j : ℤ) =
      (Fintype.card V : ℤ) * (Dmax + 2 : ℤ) := by exact_mod_cast hcz
  apply Int.eq_of_mul_eq_mul_left (by omega : (c : ℤ) ≠ 0)
  calc (c : ℤ) * ((Fintype.card V : ℤ) * (algoExec D outOrder uy uz k).ys j)
      = (Fintype.card V : ℤ) * ((c : ℤ) * (algoExec D outOrder uy uz k).ys j) := by ring
    _ = (Fintype.card V : ℤ) * ((Dmax + 2 : ℤ) * ∑ l : V, yInit l) := by rw [hcy]
    _ = ((c : ℤ) * ((algoExec D outOrder uy uz k).zs j : ℤ)) * ∑ l : V, yInit l := by
          rw [← mul_assoc, hcz']
    _ = (c : ℤ) * (((algoExec D outOrder uy uz k).zs j : ℤ) * ∑ l : V, yInit l) := by ring

/-- **Theorem 1 (`\label{PROP1_max}`, `main.tex:663-684`)**: under `2 ≤ Fintype.card V`,
`D.IsLoopless`, `D.IsStronglyConnected`, `outOrder : OutOrder D`, and a valid privacy substate
assignment `IsValidAssignment D.maxOutDegree Vp yInit uy uz`, Algorithm 1 reaches exact
quantized average consensus (`HasReachedConsensus`) and complete transmission silence
(`IsSilent`) in finite time. -/
theorem algo_converges_and_stops {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Vp : Set V} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hAssign : IsValidAssignment D.maxOutDegree Vp yInit uy uz) :
    ∃ K : ℕ, D.maxOutDegree + 1 ≤ K ∧ ∀ k ≥ K,
      HasReachedConsensus (algoExec D outOrder uy uz k) yInit ∧
      IsSilent D uz (algoExec D outOrder uy uz k) ∧
      ∀ j : V,
        0 < (algoExec D outOrder uy uz k).zs j ∧
        (Fintype.card V : ℤ) * (algoExec D outOrder uy uz k).ys j =
          ((algoExec D outOrder uy uz k).zs j : ℤ) * ∑ l : V, yInit l :=
  algo_converges_and_stops_of_substates hNontriv hLoopless hSC outOrder
    (substates_of_assign hAssign)

end ConvergenceTheorems

section RatioIdentityAndCounterexample

variable {V : Type*} [Fintype V]

/-- **Sharp stabilization denominator-factor identity**: specialization of
`eq_alpha_z_y_at_stabilization_of_substates` to `IsValidAssignment D.maxOutDegree Vp uy uz`.
-/
theorem eq_alpha_z_y_at_stabilization {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Vp : Set V} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hAssign : IsValidAssignment D.maxOutDegree Vp yInit uy uz) :
    ∃ K : ℕ, D.maxOutDegree + 1 ≤ K ∧ ∀ k ≥ K,
      HasReachedConsensus (algoExec D outOrder uy uz k) yInit ∧
      IsSilent D uz (algoExec D outOrder uy uz k) ∧
      let c := {j : V | 0 < zPost D (algoExec D outOrder uy uz k) j}.ncard
      1 ≤ c ∧ ∀ j : V,
        0 < (algoExec D outOrder uy uz k).zs j ∧
        c * (algoExec D outOrder uy uz k).zs j = Fintype.card V * (D.maxOutDegree + 2) ∧
        (c : ℤ) * (algoExec D outOrder uy uz k).ys j =
          (D.maxOutDegree + 2 : ℤ) * ∑ l : V, yInit l :=
  eq_alpha_z_y_at_stabilization_of_substates hNontriv hLoopless hSC outOrder
    (substates_of_assign hAssign)

section CounterexampleAlpha

private def finTwoDigraph : Digraph (Fin 2) := Digraph.ofArcSet {(0, 1), (1, 0)}

private lemma finTwoDigraph_adj_iff (i j : Fin 2) : finTwoDigraph.Adj i j ↔ i = 1 - j := by
  fin_cases i <;> fin_cases j <;> simp [finTwoDigraph]

private lemma finTwoDigraph_outDegree (u : Fin 2) : finTwoDigraph.outDegree u = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]; fin_cases u <;> dsimp
  · rw [show Finset.univ.filter (fun w : Fin 2 ↦ finTwoDigraph.Adj 0 w) = {1} from by
      ext w; fin_cases w <;> simp [finTwoDigraph_adj_iff], Finset.card_singleton]
  · rw [show Finset.univ.filter (fun w : Fin 2 ↦ finTwoDigraph.Adj 1 w) = {0} from by
      ext w; fin_cases w <;> simp [finTwoDigraph_adj_iff], Finset.card_singleton]

private lemma finTwoDigraph_maxOutDegree : finTwoDigraph.maxOutDegree = 1 := by
  rw [Digraph.maxOutDegree_def]
  exact le_antisymm (Finset.sup_le fun u _ ↦ (finTwoDigraph_outDegree u).le)
    ((finTwoDigraph_outDegree 0).symm ▸ Finset.le_sup (Finset.mem_univ (0 : Fin 2)))

private lemma finTwoDigraph_rrNext (outOrder : OutOrder finTwoDigraph) (j : Fin 2) (r : ℕ) :
    rrNext finTwoDigraph outOrder j r = 1 - j := by
  have hpos : 0 < finTwoDigraph.outDegree j := by rw [finTwoDigraph_outDegree]; omega
  have hadj := (finTwoDigraph_adj_iff j _).mp (rrNext_adj outOrder hpos r)
  fin_cases j <;> simp only [Fin.isValue] at hadj ⊢ <;> omega

private def ceConvUy : Fin 2 → ℕ → ℤ
  | 0, 0 => -3 | 0, 1 => 1 | 0, 2 => 2 | 0, _ + 3 => 0 | 1, _ => 0

private def ceConvUz : Fin 2 → ℕ → ℕ
  | _, 0 | _, 1 | _, 2 => 1 | _, _ + 3 => 0

private lemma ceConvUz_one_le (j : Fin 2) : ∀ s ≤ 2, ceConvUz j s = 1 := by
  intro s hs; match s with | 0 | 1 | 2 => rfl | _ + 3 => omega

private lemma ceConvUz_zero_after (j : Fin 2) : ∀ s, 2 < s → ceConvUz j s = 0 := by
  intro s hs; match s with | 0 | 1 | 2 => omega | _ + 3 => rfl

private lemma ceConvValidPriv : IsValidPrivateSubstates 1 0 (ceConvUy 0) (ceConvUz 0) := by
  refine ⟨⟨fun s hs ↦ by match s with | 0 | 1 | 2 => omega | _ + 3 => rfl,
    ceConvUz_one_le 0, ceConvUz_zero_after 0, by decide⟩, ?_, ?_⟩
  · intro s s' hs hs' hne; interval_cases s <;> interval_cases s' <;> simp_all [ceConvUy]
  · intro s hs; interval_cases s <;> simp [ceConvUy]

private structure TwoSnap where
  (yb ys : Fin 2 → ℤ)
  (zb zs sc : Fin 2 → ℕ)
  (inM inS : Fin 2 → Option (ℤ × ℕ))

private def TwoSnap.rx (s : TwoSnap) (j : Fin 2) : ℤ × ℕ :=
  match s.inS j with | some p => p | none => (0, 0)
private def TwoSnap.yp (s : TwoSnap) (j : Fin 2) : ℤ :=
  s.yb j + match s.inM j with | some (ym, _) => ym | none => 0
private def TwoSnap.zp (s : TwoSnap) (j : Fin 2) : ℕ :=
  s.zb j + match s.inM j with | some (_, zm) => zm | none => 0
private def decLexLt (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) : Bool :=
  decide (z₁ < z₂) || (decide (z₁ = z₂) && decide (y₁ < y₂))
private lemma decLexLt_iff (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) :
    decLexLt z₁ y₁ z₂ y₂ = true ↔ lexLt z₁ y₁ z₂ y₂ := by simp [decLexLt, lexLt_def]
private def TwoSnap.trig (s : TwoSnap) (j : Fin 2) : Bool :=
  (s.inM j).isSome || decide ((s.rx j).2 ≠ 0)
private def TwoSnap.etc1 (s : TwoSnap) (j : Fin 2) : Bool :=
  decLexLt (s.zs j) (s.ys j) (s.rx j).2 (s.rx j).1
private def TwoSnap.e1p (s : TwoSnap) (j : Fin 2) : ℕ × ℤ :=
  if s.etc1 j then ((s.rx j).2, (s.rx j).1) else (s.zs j, s.ys j)
private def TwoSnap.etc2 (s : TwoSnap) (j : Fin 2) : Bool :=
  decLexLt (s.e1p j).1 (s.e1p j).2 (s.zp j) (s.yp j)
private def TwoSnap.ns (s : TwoSnap) (j : Fin 2) : ℕ × ℤ :=
  if s.trig j then (if s.etc2 j then (s.zp j, s.yp j) else s.e1p j) else (s.zs j, s.ys j)
private def TwoSnap.sbr (s : TwoSnap) (j : Fin 2) : Bool :=
  s.trig j && (s.etc1 j || s.etc2 j)
private def TwoSnap.etc3 (s : TwoSnap) (j : Fin 2) : Bool :=
  (decide (0 < s.zp j) && decide (s.zp j < (s.ns j).1)) ||
    (decide (s.zp j = (s.ns j).1) && decide (s.yp j < (s.ns j).2))
private def TwoSnap.mtr (uz : Fin 2 → ℕ → ℕ) (s : TwoSnap) (j : Fin 2) : Bool :=
  (s.trig j && s.etc3 j) || decide (uz j (s.sc j) = 1)
private def TwoSnap.step (uy : Fin 2 → ℕ → ℤ) (uz : Fin 2 → ℕ → ℕ) (s : TwoSnap) : TwoSnap where
  yb j := if s.mtr uz j then 0 else s.yp j
  zb j := if s.mtr uz j then 0 else s.zp j
  ys j := (s.ns j).2
  zs j := (s.ns j).1
  sc j := if s.mtr uz j then s.sc j + 1 else s.sc j
  inM j := if s.mtr uz (1 - j) then
    some (s.yp (1 - j) + uy (1 - j) (s.sc (1 - j)),
      s.zp (1 - j) + uz (1 - j) (s.sc (1 - j))) else none
  inS j := if s.sbr (1 - j) then some ((s.ns (1 - j)).2, (s.ns (1 - j)).1) else none

private def TwoSnap.Matches (s : TwoSnap) (st : AlgoState (Fin 2)) : Prop :=
  ∀ j, st.yBuf j = s.yb j ∧ st.zBuf j = s.zb j ∧ st.ys j = s.ys j ∧
    st.zs j = s.zs j ∧ st.subCnt j = s.sc j ∧
    st.inMass (1 - j) j = s.inM j ∧ st.inState (1 - j) j = s.inS j

private lemma TwoSnap.Matches.post {s : TwoSnap} {st : AlgoState (Fin 2)} (hm : s.Matches st)
    (j : Fin 2) : yPost finTwoDigraph st j = s.yp j ∧ zPost finTwoDigraph st j = s.zp j := by
  classical
  constructor <;> [rw [yPost_eq_sum, TwoSnap.yp, (hm j).1];
    rw [zPost_eq_sum, TwoSnap.zp, (hm j).2.1]] <;>
    · rw [Fin.sum_univ_two]; fin_cases j
      · have h0 : ¬ finTwoDigraph.Adj 0 0 := fun h ↦ by
          have := (finTwoDigraph_adj_iff 0 0).mp h; contradiction
        have h1 : finTwoDigraph.Adj 1 0 := (finTwoDigraph_adj_iff 1 0).mpr rfl
        simp only [Fin.zero_eta, Fin.isValue, h0, ↓reduceIte, h1, zero_add]
        rw [show (1 : Fin 2) = 1 - 0 from rfl, (hm 0).2.2.2.2.2.1]; rfl
      · have h0 : finTwoDigraph.Adj 0 1 := (finTwoDigraph_adj_iff 0 1).mpr rfl
        have h1 : ¬ finTwoDigraph.Adj 1 1 := fun h ↦ by
          have := (finTwoDigraph_adj_iff 1 1).mp h; contradiction
        simp only [Fin.mk_one, Fin.isValue, h0, ↓reduceIte, h1, add_zero]
        rw [show (0 : Fin 2) = 1 - 1 from rfl, (hm 1).2.2.2.2.2.1]; rfl

private lemma twoSnap_matches_step (outOrder : OutOrder finTwoDigraph) (uy : Fin 2 → ℕ → ℤ)
    (uz : Fin 2 → ℕ → ℕ) {s : TwoSnap} {st : AlgoState (Fin 2)} (hm : s.Matches st) :
    (s.step uy uz).Matches (algoStep finTwoDigraph outOrder uy uz st) := by
  classical
  have hrx : ∀ j, rxState st j (1 - j) = s.rx j := fun j ↦ by
    rw [TwoSnap.rx]; cases h : s.inS j with
    | none => rw [rxState_none ((hm j).2.2.2.2.2.2.trans h)]
    | some p => rw [rxState_some ((hm j).2.2.2.2.2.2.trans h)]
  have hyp := fun j ↦ (hm.post j).1; have hzp := fun j ↦ (hm.post j).2
  have htrig : ∀ j, triggerCond finTwoDigraph st j ↔ s.trig j = true := fun j ↦ by
    rw [triggerCond_def, TwoSnap.trig, Bool.or_eq_true, decide_eq_true_iff]
    refine ⟨fun ⟨i, hij, h⟩ ↦ ?_, fun h ↦ ⟨1 - j, (finTwoDigraph_adj_iff (1 - j) j).mpr rfl, ?_⟩⟩
    · obtain rfl := (finTwoDigraph_adj_iff i j).mp hij; rwa [(hm j).2.2.2.2.2.1, hrx j] at h
    · rwa [(hm j).2.2.2.2.2.1, hrx j]
  have hetc1 : ∀ j, etc1Cond finTwoDigraph st j ↔ s.etc1 j = true := fun j ↦ by
    rw [etc1Cond_def, TwoSnap.etc1, decLexLt_iff]
    refine ⟨fun ⟨i, hij, h⟩ ↦ ?_, fun h ↦ ⟨1 - j, (finTwoDigraph_adj_iff (1 - j) j).mpr rfl, ?_⟩⟩
    · obtain rfl := (finTwoDigraph_adj_iff i j).mp hij
      rwa [(hm j).2.2.2.1, (hm j).2.2.1, hrx j] at h
    · rwa [(hm j).2.2.2.1, (hm j).2.2.1, hrx j]
  have he1p : ∀ j, etc1Pair finTwoDigraph st j = s.e1p j := fun j ↦ by
    rw [TwoSnap.e1p]
    by_cases h : s.etc1 j = true
    · obtain ⟨_, i, hij, heq⟩ := etc1Pair_of_cond ((hetc1 j).mpr h)
      obtain rfl := (finTwoDigraph_adj_iff i j).mp hij; simp only [h, ↓reduceIte, heq, hrx j]
    · have hf := Bool.eq_false_iff.mpr h
      have h' := etc1Pair_eq_self_of_not finTwoDigraph st j (fun hc ↦ h ((hetc1 j).mp hc))
      simp only [hf, Bool.false_eq_true, ↓reduceIte, h', (hm j).2.2.2.1, (hm j).2.2.1]
  have hetc2 : ∀ j, etc2Cond finTwoDigraph st j ↔ s.etc2 j = true := fun j ↦ by
    rw [etc2Cond_def, TwoSnap.etc2, decLexLt_iff, he1p j, hzp j, hyp j]
  have hns : ∀ j, nextStatePair finTwoDigraph st j = s.ns j := fun j ↦ by
    rw [nextStatePair_def, TwoSnap.ns]
    by_cases ht : triggerCond finTwoDigraph st j
    · by_cases h2 : etc2Cond finTwoDigraph st j
      · simp [ht, h2, (htrig j).mp ht, (hetc2 j).mp h2, hzp j, hyp j]
      · simp [ht, h2, (htrig j).mp ht, mt (hetc2 j).mpr h2, he1p j]
    · simp [ht, mt (htrig j).mpr ht, (hm j).2.2.2.1, (hm j).2.2.1]
  have hsbr : ∀ j, sBrFlag finTwoDigraph st j ↔ s.sbr j = true := fun j ↦ by
    rw [sBrFlag_def, TwoSnap.sbr, Bool.and_eq_true, Bool.or_eq_true, htrig j, hetc1 j, hetc2 j]
  have hetc3 : ∀ j, etc3Cond finTwoDigraph st j ↔ s.etc3 j = true := fun j ↦ by
    rw [etc3Cond_def, TwoSnap.etc3, hns j, hzp j, hyp j]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hmtr : ∀ j, mTrFlag finTwoDigraph uz st j ↔ s.mtr uz j = true := fun j ↦ by
    rw [mTrFlag_def, TwoSnap.mtr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      htrig j, hetc3 j, (hm j).2.2.2.2.1]
  have hrr : ∀ j : Fin 2, rrNext finTwoDigraph outOrder (1 - j) (st.rrPtr (1 - j)) = j :=
    fun j ↦ by rw [finTwoDigraph_rrNext]; fin_cases j <;> rfl
  intro j
  refine ⟨by simp [TwoSnap.step, hmtr j, hyp j], by simp [TwoSnap.step, hmtr j, hzp j],
    by simp [TwoSnap.step, hns j], by simp [TwoSnap.step, hns j],
    by simp [TwoSnap.step, hmtr j, (hm j).2.2.2.2.1], ?_, ?_⟩
  · rw [algoStep_inMass]
    by_cases h1 : s.mtr uz (1 - j) = true <;> simp [TwoSnap.step, hmtr (1 - j), hrr j,
      hyp (1 - j), hzp (1 - j), (hm (1 - j)).2.2.2.2.1, h1]
  · rw [algoStep_inState]
    have hadj : finTwoDigraph.Adj (1 - j) j := (finTwoDigraph_adj_iff (1 - j) j).mpr rfl
    by_cases h1 : s.sbr (1 - j) = true <;> simp [TwoSnap.step, hsbr (1 - j), hadj,
      hns (1 - j), h1]

private lemma twoSnap_matches_exec (outOrder : OutOrder finTwoDigraph) (uy : Fin 2 → ℕ → ℤ)
    (uz : Fin 2 → ℕ → ℕ) {s0 : TwoSnap}
    (hm0 : s0.Matches (algoExec finTwoDigraph outOrder uy uz 0)) (k : ℕ) :
    ((TwoSnap.step uy uz)^[k] s0).Matches (algoExec finTwoDigraph outOrder uy uz k) := by
  induction k with
  | zero => simpa using hm0
  | succ k ih =>
    rw [Function.iterate_succ_apply', algoExec_succ]; exact twoSnap_matches_step _ _ _ ih

/-- **Counterexample refuting the literal `\eqref{alpha_z_y}` formula (`main.tex:354-355`)**:
on the strongly connected 2-node digraph (`maxOutDegree = 1`, `Fintype.card (Fin 2) = 2`) with a
valid private assignment, Algorithm 1 stabilizes in finite time (`k ≥ 6`) with
`HasReachedConsensus` and `IsSilent`, holding `zs j = 6` (`c = 1`, `c * zs j = 2 * (1 + 2)`),
so no `α : ℕ` (`0 < α`) satisfies `(zs j : ℚ) = (Fintype.card (Fin 2) : ℚ) / (α : ℚ)`. -/
theorem eq_alpha_z_y_counterexample :
    ∃ (D : Digraph (Fin 2)) (outOrder : OutOrder D) (Vp Vc : Set (Fin 2))
      (yInit : Fin 2 → ℤ) (uy : Fin 2 → ℕ → ℤ) (uz : Fin 2 → ℕ → ℕ),
      2 ≤ Fintype.card (Fin 2) ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
        Disjoint Vp Vc ∧ Vp.Nonempty ∧ Vc.Nonempty ∧
        IsValidAssignment D.maxOutDegree Vp yInit uy uz ∧
        ∃ K : ℕ, ∀ k ≥ K,
          HasReachedConsensus (algoExec D outOrder uy uz k) yInit ∧
          IsSilent D uz (algoExec D outOrder uy uz k) ∧
          ∀ j : Fin 2,
            (algoExec D outOrder uy uz k).zs j = 6 ∧
            ¬ ∃ α : ℕ, 0 < α ∧
              ((algoExec D outOrder uy uz k).zs j : ℚ) =
                (Fintype.card (Fin 2) : ℚ) / (α : ℚ) := by
  classical
  have hLoopless : finTwoDigraph.IsLoopless := fun u hu ↦ by
    rw [finTwoDigraph_adj_iff] at hu; fin_cases u <;> simp at hu
  have hSC : finTwoDigraph.IsStronglyConnected := fun u v ↦ by
    fin_cases u <;> fin_cases v <;>
      first | exact .refl | exact .single ((finTwoDigraph_adj_iff _ _).mpr rfl)
  have outOrder : OutOrder finTwoDigraph := fun j ↦ (Fintype.equivFinOfCardEq (by
    rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']; simp)).symm
  let Vp : Set (Fin 2) := {0}; let Vc : Set (Fin 2) := {1}; let yInit : Fin 2 → ℤ := ![0, 0]
  have hDisj : Disjoint Vp Vc := Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
    simp only [Vp, Vc, Set.mem_singleton_iff] at hx1 hx2; omega
  have hAssign : IsValidAssignment finTwoDigraph.maxOutDegree Vp yInit ceConvUy ceConvUz := by
    rw [isValidAssignment_def, finTwoDigraph_maxOutDegree]
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : j = 0 := by simpa [Vp] using hj
      exact ceConvValidPriv
    · have hi1 : i = 1 := by fin_cases i <;> simp_all [Vp]
      subst hi1; exact ⟨fun _ _ ↦ rfl, ceConvUz_one_le 1, ceConvUz_zero_after 1, by decide⟩
  let s0 : TwoSnap :=
    { yb := fun j ↦ ceConvUy j 0, zb := fun j ↦ ceConvUz j 0,
      ys := fun j ↦ ceConvUy j 0, zs := fun j ↦ ceConvUz j 0,
      sc := fun _ ↦ 1, inM := fun _ ↦ none,
      inS := fun j ↦ some (ceConvUy (1 - j) 0, ceConvUz (1 - j) 0) }
  have hm4 := twoSnap_matches_exec outOrder ceConvUy ceConvUz (s0 := s0) (fun j ↦ by
    have hadj : finTwoDigraph.Adj (1 - j) j := (finTwoDigraph_adj_iff (1 - j) j).mpr rfl
    simp [s0, hadj]) 4
  have hz4_0 : zPost finTwoDigraph (algoExec finTwoDigraph outOrder ceConvUy ceConvUz 4) 0 = 0 :=
    (hm4.post 0).2.trans (by decide)
  have hz4_1 : zPost finTwoDigraph (algoExec finTwoDigraph outOrder ceConvUy ceConvUz 4) 1 = 6 :=
    (hm4.post 1).2.trans (by decide)
  have h4_all : ∀ j : Fin 2,
      0 < zPost finTwoDigraph (algoExec finTwoDigraph outOrder ceConvUy ceConvUz 4) j →
      IsLeadingMass finTwoDigraph (algoExec finTwoDigraph outOrder ceConvUy ceConvUz 4) j := by
    intro j hj; fin_cases j
    · dsimp at hj; omega
    · rw [isLeadingMass_def]; refine ⟨fun i ↦ ?_, fun l hl ↦ ?_⟩
      · fin_cases i <;> dsimp
        · rw [hz4_0, hz4_1]; decide
        · exact le_rfl
      · fin_cases l <;> dsimp at hl ⊢
        · rw [hz4_0, hz4_1] at hl; omega
        · exact le_rfl
  obtain ⟨zStar, yStar, _, hM, _, hCons⟩ :=
    second_lemma_repaired (by decide : 2 ≤ Fintype.card (Fin 2)) hLoopless hSC outOrder
      (substates_of_assign hAssign)
      (by rw [finTwoDigraph_maxOutDegree]; decide : finTwoDigraph.maxOutDegree + 1 ≤ 4) h4_all
  have hzStar : zStar = 6 := by have h1 := ((hM 4 le_rfl 1).2 (by omega)).2.1; omega
  refine ⟨finTwoDigraph, outOrder, Vp, Vc, yInit, ceConvUy, ceConvUz, by decide,
    hLoopless, hSC, hDisj, ⟨0, by simp [Vp]⟩, ⟨1, by simp [Vc]⟩, hAssign,
    4 + Fintype.card (Fin 2), fun k hk ↦ ?_⟩
  obtain ⟨hState, hReach, hSil⟩ := hCons k hk
  refine ⟨hReach, hSil, fun j ↦ ⟨(hState j).1.trans hzStar, ?_⟩⟩
  rintro ⟨α, hα, hq⟩; rw [(hState j).1, hzStar] at hq; norm_num at hq
  have hmul : (6 : ℚ) * (α : ℚ) = 2 := by
    rw [hq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hα.ne')]
  have hnat : 6 * α = 2 := by exact_mod_cast hmul
  omega

end CounterexampleAlpha

end RatioIdentityAndCounterexample

end Papers.arxiv_2207_08244
