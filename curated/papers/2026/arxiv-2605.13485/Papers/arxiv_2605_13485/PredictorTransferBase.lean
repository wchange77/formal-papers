module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13485.Defs
public import Papers.arxiv_2605_13485.GreedyVocab

/-!
# Transferred Token-Level Predictor Construction and Finite-Sequence Bounds

Constructs the sequential source-predictor extension `seqExtendPMF`, the greedy stop probability
`stopFactor`, the suffix-based transferred token predictor `transferPredictorOfSuffix`, and the
context-window predictor `transferPredictor` from Section 4 and Appendix Proof A.2 of
`arXiv:2605.13485v1`. Proves well-definedness of the
transferred probability mass functions via maximal greedy prefix partitioning, and establishes the
sharp finite-sequence transfer bounds (`predictor_transfer_interior` and
`predictor_transfer_of_nonfull_last`) accounting for the terminal-token boundary case.

## Main declarations

- `Papers.arxiv_2605_13485.sufWindow`, `Papers.arxiv_2605_13485.pushWindow`,
  `Papers.arxiv_2605_13485.seqProb`, `Papers.arxiv_2605_13485.seqExtendPMF`.
- `Papers.arxiv_2605_13485.stopFactor`,
  `Papers.arxiv_2605_13485.transferPredictorOfSuffix`,
  `Papers.arxiv_2605_13485.transferPredictorBySpan`,
  `Papers.arxiv_2605_13485.transferPredictor`.
- `Papers.arxiv_2605_13485.transferPredictorOfSuffix_apply_eq`,
  `Papers.arxiv_2605_13485.transferPredictor_eq_ofSuffix`,
  `Papers.arxiv_2605_13485.transferPredictor_depends_only_on_last_and_suf`.
- `Papers.arxiv_2605_13485.predictorTransferConst`,
  `Papers.arxiv_2605_13485.predictor_transfer_interior`,
  `Papers.arxiv_2605_13485.predictor_transfer_of_nonfull_last`.

## Source correspondence

In `main.tex`:
- `\mathrm{suf}_{w_s}` (`main.tex:1567-1575`): `sufWindow`.
- Sequential extension `q^{\mathrm{seq}}` (`main.tex:1576-1590`): `seqProb`, `seqExtendPMF`.
- Stop probability `1 - \sum_{a \in \mathrm{Ext}_{\mathcal Z}(z)} q(a \mid c)`
  (`main.tex:1625-1643, 1727-1745`): `stopFactor`.
- Transferred token predictor `\tilde q` (`main.tex:1616-1683`):
  `transferPredictorOfSuffix`, `transferPredictorBySpan`, `transferPredictor`.
- Finite-sequence log-loss telescoping (`main.tex:1684-1836`): `predictor_transfer_interior`,
  `predictor_transfer_of_nonfull_last`.

## Formalization Notes

- `thm:predictor_transfer` (`main.tex:940-969`) does not exclude a terminal token `z_m` whose
  extension set equals the full alphabet (`extSet 𝒵 z_m = Finset.univ`), for which `R_m = 0` is
  forced and any single-token predictor achieving bounded loss discrepancy across periodic
  families must assign zero probability to `z_m` after certain contexts (refuted in
  `PredictorTransfer.lean`). Here we prove the sharp repairs `predictor_transfer_interior`
  (interior tokens) and `predictor_transfer_of_nonfull_last` (when `extSet 𝒵 z_m ≠ Finset.univ`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2605_13485

/-! ### 1. Suffix Windows and Sequential Source Extension -/

section SufAndSeqExtend

variable {𝒴 : Type*}

/-- Suffix window `s_{m - w_s + 1}^m` of length `w_s` from a source string `h` of length
`≥ w_s`. -/
def sufWindow (w_s : ℕ) (h : List 𝒴) (hw : w_s ≤ h.length) : Fin w_s → 𝒴 :=
  fun j ↦ h[h.length - w_s + j.1]'(by omega)

lemma sufWindow_def (w_s : ℕ) (h : List 𝒴) (hw : w_s ≤ h.length) :
    sufWindow w_s h hw = fun j ↦ h[h.length - w_s + j.1]'(by omega) := by rfl

@[simp]
lemma sufWindow_apply (w_s : ℕ) (h : List 𝒴) (hw : w_s ≤ h.length) (j : Fin w_s) :
    sufWindow w_s h hw j = h[h.length - w_s + j.1]'(by omega) := by rfl

lemma sufWindow_congr {w_s : ℕ} {h₁ h₂ : List 𝒴} (heq : h₁ = h₂)
    (hw₁ : w_s ≤ h₁.length) (hw₂ : w_s ≤ h₂.length) :
    sufWindow w_s h₁ hw₁ = sufWindow w_s h₂ hw₂ := by
  subst heq; rfl

@[simp]
lemma sufWindow_ofFn {w_s : ℕ} (c : Fin w_s → 𝒴) :
    sufWindow w_s (List.ofFn c) (by simp) = c := by
  ext j
  simp [sufWindow_apply]

lemma sufWindow_append_left {w_s : ℕ} (h₁ h₂ : List 𝒴) (hw : w_s ≤ h₂.length) :
    sufWindow w_s (h₁ ++ h₂) (by simp; omega) = sufWindow w_s h₂ hw := by
  ext j
  simp only [sufWindow_apply, List.length_append]
  have hge : h₁.length ≤ h₁.length + h₂.length - w_s + j.1 := by omega
  rw [List.getElem_append_right hge]
  congr 1; omega

lemma list_ofFn_sufWindow {w_s : ℕ} (h : List 𝒴) (hw : w_s ≤ h.length) :
    List.ofFn (sufWindow w_s h hw) = h.drop (h.length - w_s) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp [sufWindow_apply, List.getElem_drop]

lemma sufWindow_append_right_eq {w_s : ℕ} (h₁ : List 𝒴) (hw₁ : w_s ≤ h₁.length)
    (t : List 𝒴) :
    sufWindow w_s (h₁ ++ t) (by simp; omega) =
      sufWindow w_s (List.ofFn (sufWindow w_s h₁ hw₁) ++ t) (by simp) := by
  have hsplit : h₁ = h₁.take (h₁.length - w_s) ++ List.ofFn (sufWindow w_s h₁ hw₁) := by
    rw [list_ofFn_sufWindow, List.take_append_drop]
  conv_lhs =>
    arg 2; rw [hsplit, List.append_assoc]
  exact sufWindow_append_left (h₁.take (h₁.length - w_s))
    (List.ofFn (sufWindow w_s h₁ hw₁) ++ t) (by simp)

/-- One-step shifted suffix window obtained by appending `a` on the right and dropping the
oldest symbol when `1 ≤ w_s`. -/
def pushWindow {w_s : ℕ} (c : Fin w_s → 𝒴) (a : 𝒴) : Fin w_s → 𝒴 :=
  fun j ↦ if hj : j.1 + 1 < w_s then c ⟨j.1 + 1, hj⟩ else a

lemma pushWindow_def {w_s : ℕ} (c : Fin w_s → 𝒴) (a : 𝒴) :
    pushWindow c a = fun j ↦ if hj : j.1 + 1 < w_s then c ⟨j.1 + 1, hj⟩ else a := by rfl

lemma sufWindow_append_singleton {w_s : ℕ} (h : List 𝒴) (hw : w_s ≤ h.length) (a : 𝒴) :
    sufWindow w_s (h ++ [a]) (by simp; omega) = pushWindow (sufWindow w_s h hw) a := by
  ext j
  simp only [sufWindow_apply, List.length_append, List.length_singleton, pushWindow]
  split_ifs with hj
  · rw [List.getElem_append_left (by omega)]
    congr 1; omega
  · have hjw : j.1 + 1 = w_s := by omega
    have hidx : h.length + 1 - w_s + j.1 = h.length := by omega
    simp_rw [hidx]
    simp

/-- Sequential product probability `q^{seq}(s ∣ c)` assigned by `w_s`-context source predictor
`q` to string `s` following context `c`. -/
def seqProb {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) (s : List 𝒴) : ℝ≥0∞ :=
  ∏ j : Fin s.length, q (sufWindow w_s (List.ofFn c ++ s.take j.1) (by simp)) s[j.1]

lemma seqProb_def {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) (s : List 𝒴) :
    seqProb q c s =
      ∏ j : Fin s.length,
        q (sufWindow w_s (List.ofFn c ++ s.take j.1) (by simp)) s[j.1] := by rfl

@[simp]
lemma seqProb_nil {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) :
    seqProb q c [] = 1 := by
  simp [seqProb_def]

lemma seqProb_append_singleton {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴)
    (s : List 𝒴) (a : 𝒴) :
    seqProb q c (s ++ [a]) = seqProb q c s * q (sufWindow w_s (List.ofFn c ++ s) (by simp)) a := by
  rw [seqProb_def, seqProb_def]
  have hlen : (s ++ [a]).length = s.length + 1 := by simp
  let e : Fin (s ++ [a]).length ≃ Fin (s.length + 1) := finCongr hlen
  refine (Fintype.prod_equiv e _
    (fun j : Fin (s.length + 1) ↦
      q (sufWindow w_s (List.ofFn c ++ (s ++ [a]).take j.1) (by simp))
        ((s ++ [a])[j.1]'(by have := j.isLt; omega)))
    fun j ↦ rfl).trans ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : j.1 < s.length := j.isLt
    have htake : (s ++ [a]).take j.castSucc.1 = s.take j.1 := List.take_append_of_le_length hj.le
    have hget : (s ++ [a])[j.castSucc.1]'(by simp [Nat.lt_succ_of_lt hj]) = s[j.1] :=
      List.getElem_append_left hj
    have hsuf : sufWindow w_s (List.ofFn c ++ (s ++ [a]).take j.castSucc.1) (by simp) =
        sufWindow w_s (List.ofFn c ++ s.take j.1) (by simp) :=
      sufWindow_congr (by rw [htake]) _ _
    rw [hsuf, hget]
  · have htake : (s ++ [a]).take (Fin.last s.length).1 = s := by simp
    have hget : (s ++ [a])[(Fin.last s.length).1]'(by simp) = a := by simp
    have hsuf : sufWindow w_s (List.ofFn c ++ (s ++ [a]).take (Fin.last s.length).1) (by simp) =
        sufWindow w_s (List.ofFn c ++ s) (by simp) :=
      sufWindow_congr (by rw [htake]) _ _
    rw [hsuf, hget]

lemma seqProb_singleton {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) (a : 𝒴) :
    seqProb q c [a] = q c a := by
  rw [seqProb_def]
  dsimp only [List.length_cons, List.length_nil]
  rw [Fin.prod_univ_one]
  have hsuf : sufWindow w_s (List.ofFn c ++ [a].take (0 : Fin 1).1) (by simp) = c :=
    (sufWindow_congr (by simp) _ (by simp)).trans (sufWindow_ofFn c)
  rw [hsuf]
  simp

theorem seqProb_append {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴)
    (s₁ s₂ : List 𝒴) :
    seqProb q c (s₁ ++ s₂) =
      seqProb q c s₁ * seqProb q (sufWindow w_s (List.ofFn c ++ s₁) (by simp)) s₂ := by
  induction s₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton s₂ a ih =>
    have hw : w_s ≤ (List.ofFn c ++ s₁).length := by simp
    rw [← List.append_assoc, seqProb_append_singleton, ih, seqProb_append_singleton, mul_assoc]
    congr 4
    exact (sufWindow_congr (List.append_assoc (List.ofFn c) s₁ s₂).symm _ _).trans
      (sufWindow_append_right_eq (List.ofFn c ++ s₁) hw s₂)

lemma seqProb_cons {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴)
    (a : 𝒴) (s : List 𝒴) :
    seqProb q c (a :: s) = q c a * seqProb q (pushWindow c a) s := by
  have hcons : a :: s = [a] ++ s := rfl
  have hsuf : sufWindow w_s (List.ofFn c ++ [a]) (by simp) = pushWindow c a := by
    rw [sufWindow_append_singleton (List.ofFn c) (by simp) a, sufWindow_ofFn]
  rw [hcons, seqProb_append, seqProb_singleton, hsuf]

lemma seqProb_ne_zero {w_s : ℕ} {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0)
    (c : Fin w_s → 𝒴) (s : List 𝒴) : seqProb q c s ≠ 0 := by
  rw [seqProb_def, Finset.prod_ne_zero_iff]
  intro j _
  exact hq _ _

lemma seqProb_le_one {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) (s : List 𝒴) :
    seqProb q c s ≤ 1 := by
  rw [seqProb_def]
  exact Finset.prod_le_one fun j _ ↦ PMF.coe_le_one _ _

lemma seqProb_ne_top {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) (s : List 𝒴) :
    seqProb q c s ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (seqProb_le_one q c s)

/-- Sequential `n`-step rollout `PMF` over `Fin n → 𝒴` obtained by iteratively sampling from `q`
conditioned on the rolling length-`w_s` suffix window. -/
def seqExtendPMF {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) :
    (n : ℕ) → PMF (Fin n → 𝒴)
  | 0 => PMF.pure Fin.elim0
  | n + 1 =>
    (seqExtendPMF q c n).bind fun u ↦
      (q (sufWindow w_s (List.ofFn c ++ List.ofFn u) (by simp))).map fun a ↦ Fin.snoc u a

theorem seqExtendPMF_apply {w_s : ℕ} (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) :
    ∀ (n : ℕ) (u : Fin n → 𝒴), seqExtendPMF q c n u = seqProb q c (List.ofFn u)
  | 0, u => by
    have hu : u = Fin.elim0 := Subsingleton.elim u Fin.elim0
    subst hu
    simp [seqExtendPMF]
  | n + 1, v => by
    classical
    rw [seqExtendPMF, PMF.bind_apply]
    have hinit : ∀ u : Fin n → 𝒴,
        ((q (sufWindow w_s (List.ofFn c ++ List.ofFn u) (by simp))).map fun a ↦
          Fin.snoc u a) v =
          if u = Fin.init v then
            q (sufWindow w_s (List.ofFn c ++ List.ofFn (Fin.init v)) (by simp)) (v (Fin.last n))
          else 0 := fun u ↦ by
      rw [PMF.map_apply]
      by_cases hu : u = Fin.init v
      · subst hu
        simp only [↓reduceIte]
        refine (tsum_congr fun a ↦ ?_).trans (tsum_ite_eq (v (Fin.last n)) _)
        by_cases ha : a = v (Fin.last n)
        · subst ha; simp [Fin.snoc_init_self]
        · have hne : v ≠ Fin.snoc (Fin.init v) a := fun h ↦ by
            have h1 := congrFun h (Fin.last n)
            simp only [Fin.snoc_last] at h1
            exact ha h1.symm
          simp [hne, ha]
      · have hzero : ∀ a : 𝒴, v ≠ Fin.snoc u a := fun a h ↦ by
          apply hu
          ext i
          have h1 := congrFun h i.castSucc
          simpa [Fin.init, Fin.snoc_castSucc] using h1.symm
        simp [hu, hzero]
    simp_rw [hinit, mul_ite, mul_zero, tsum_ite_eq, seqExtendPMF_apply q c n (Fin.init v)]
    have hlist : List.ofFn v = List.ofFn (Fin.init v) ++ [v (Fin.last n)] := by
      rw [← List.concat_eq_append]
      exact List.ofFn_succ' v
    rw [hlist, seqProb_append_singleton]

lemma sum_seqProb_ofFn [Fintype 𝒴] {w_s : ℕ} (q : ContextPredictor w_s 𝒴)
    (c : Fin w_s → 𝒴) (n : ℕ) :
    ∑ u : Fin n → 𝒴, seqProb q c (List.ofFn u) = 1 := by
  simp_rw [← seqExtendPMF_apply q c n]
  exact (tsum_fintype (seqExtendPMF q c n)).symm.trans (PMF.tsum_coe (seqExtendPMF q c n))

end SufAndSeqExtend

/-! ### 2. Stop Factor and Transferred Token-Level Predictor -/

section TransferPredictor

variable {𝒴 : Type*}

/-- Greedy stop probability `1 - ∑_{a ∈ Ext_𝒵(z)} q(a ∣ c) = ∑_{a ∉ Ext_𝒵(z)} q(a ∣ c)`
that token `z` terminates after source context `c` instead of extending inside `𝒵`. -/
def stopFactor [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ) (q : ContextPredictor w_s 𝒴)
    (c : Fin w_s → 𝒴) (z : Token 𝒵) : ℝ≥0∞ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a ↦ a ∉ extSet 𝒵 z), q c a

lemma stopFactor_def [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ) (q : ContextPredictor w_s 𝒴)
    (c : Fin w_s → 𝒴) (z : Token 𝒵) :
    stopFactor 𝒵 w_s q c z =
      by classical
         exact ∑ a ∈ Finset.univ.filter (fun a ↦ a ∉ extSet 𝒵 z), q c a := by rfl

lemma stopFactor_add_sum_extSet [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) (c : Fin w_s → 𝒴) (z : Token 𝒵) :
    stopFactor 𝒵 w_s q c z + ∑ a ∈ extSet 𝒵 z, q c a = 1 := by
  classical
  rw [stopFactor_def]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset 𝒴)
    (fun a ↦ a ∉ extSet 𝒵 z) (fun a ↦ q c a)
  simp only [not_not] at hpart
  have h1 : Finset.univ.filter (fun a ↦ a ∈ extSet 𝒵 z) = extSet 𝒵 z := by
    ext a; simp
  have hsum : ∑ a : 𝒴, q c a = 1 := (tsum_fintype (q c)).symm.trans (PMF.tsum_coe (q c))
  rw [h1] at hpart
  exact hpart.trans hsum

lemma stopFactor_le_one [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ) (q : ContextPredictor w_s 𝒴)
    (c : Fin w_s → 𝒴) (z : Token 𝒵) : stopFactor 𝒵 w_s q c z ≤ 1 :=
  le_of_le_of_eq le_self_add (stopFactor_add_sum_extSet 𝒵 w_s q c z)

lemma stopFactor_ne_top [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ) (q : ContextPredictor w_s 𝒴)
    (c : Fin w_s → 𝒴) (z : Token 𝒵) : stopFactor 𝒵 w_s q c z ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (stopFactor_le_one 𝒵 w_s q c z)

lemma le_stopFactor_of_ne_univ [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) {w_s : ℕ}
    {q : ContextPredictor w_s 𝒴} {r : ℝ≥0∞} (hr : ∀ c a, r ≤ q c a)
    (c : Fin w_s → 𝒴) {z : Token 𝒵} (hz : extSet 𝒵 z ≠ Finset.univ) :
    r ≤ stopFactor 𝒵 w_s q c z := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : 𝒴, a ∉ extSet 𝒵 z := by
    by_contra h
    push Not at h
    exact hz (Finset.eq_univ_iff_forall.mpr h)
  rw [stopFactor_def]
  exact (hr c a).trans (Finset.single_le_sum (fun _ _ ↦ zero_le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))

lemma stopFactor_ne_zero_of_ne_univ [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) {w_s : ℕ}
    {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0) (c : Fin w_s → 𝒴)
    {z : Token 𝒵} (hz : extSet 𝒵 z ≠ Finset.univ) :
    stopFactor 𝒵 w_s q c z ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : 𝒴, a ∉ extSet 𝒵 z := by
    by_contra h
    push Not at h
    exact hz (Finset.eq_univ_iff_forall.mpr h)
  rw [stopFactor_def]
  intro h0
  have hle : q c a ≤ ∑ b ∈ Finset.univ.filter (fun b ↦ b ∉ extSet 𝒵 z), q c b :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
  rw [h0, nonpos_iff_eq_zero] at hle
  exact hq c a hle

private def transferWeight [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) (u_last : Token 𝒵) (c_suf : Fin w_s → 𝒴)
    (z : Token 𝒵) : ℝ≥0∞ := by
  classical
  exact if (decodeToken z).head (decodeToken_ne_nil z) ∈ extSet 𝒵 u_last then 0
    else seqProb q c_suf (decodeToken z) *
      stopFactor 𝒵 w_s q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z) (by simp)) z /
      stopFactor 𝒵 w_s q c_suf u_last

private def unrollOfTokenTail {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) (z : Token 𝒵)
    (a : 𝒴) (t : Fin (maxTokenLen 𝒵 - (decodeToken z).length) → 𝒴) :
    Fin (maxTokenLen 𝒵 + 1) → 𝒴 :=
  fun i ↦ (decodeToken z ++ a :: List.ofFn t)[i.1]'(by
    have hle := length_decodeToken_le_maxTokenLen z
    simp only [List.length_append, List.length_cons, List.length_ofFn]
    omega)

private lemma list_ofFn_unrollOfTokenTail {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) (z : Token 𝒵)
    (a : 𝒴) (t : Fin (maxTokenLen 𝒵 - (decodeToken z).length) → 𝒴) :
    List.ofFn (unrollOfTokenTail 𝒵 z a t) = decodeToken z ++ a :: List.ofFn t := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · have hle := length_decodeToken_le_maxTokenLen z
    simp only [List.length_ofFn, List.length_append, List.length_cons]
    omega
  · simp only [List.getElem_ofFn, unrollOfTokenTail]

private lemma sum_transferWeight_eq_one [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) (u_last : Token 𝒵) (c_suf : Fin w_s → 𝒴)
    (hstop : stopFactor 𝒵 w_s q c_suf u_last ≠ 0) :
    ∑ z : Token 𝒵, transferWeight 𝒵 w_s q u_last c_suf z = 1 := by
  classical
  let L := maxTokenLen 𝒵
  let Rlast := stopFactor 𝒵 w_s q c_suf u_last
  let S_tok : Finset (Token 𝒵) := Finset.univ.filter fun z : Token 𝒵 ↦
    (decodeToken z).head (decodeToken_ne_nil z) ∉ extSet 𝒵 u_last
  have hsum_w : ∑ z : Token 𝒵, transferWeight 𝒵 w_s q u_last c_suf z =
      (∑ z ∈ S_tok, seqProb q c_suf (decodeToken z) *
        stopFactor 𝒵 w_s q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z) (by simp)) z) /
      Rlast := by
    rw [ENNReal.sum_div]
    have hsplit : ∑ z : Token 𝒵, transferWeight 𝒵 w_s q u_last c_suf z =
        ∑ z ∈ S_tok, transferWeight 𝒵 w_s q u_last c_suf z := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Token 𝒵 ↦
        (decodeToken z).head (decodeToken_ne_nil z) ∉ extSet 𝒵 u_last)]
      have h0 : ∑ z ∈ Finset.univ.filter (fun z : Token 𝒵 ↦
          ¬ ((decodeToken z).head (decodeToken_ne_nil z) ∉ extSet 𝒵 u_last)),
          transferWeight 𝒵 w_s q u_last c_suf z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          have hz' : (decodeToken z).head (decodeToken_ne_nil z) ∈ extSet 𝒵 u_last := by
            simpa using (Finset.mem_filter.mp hz).2
          simp [transferWeight, hz']
      rw [h0, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := (Finset.mem_filter.mp hz).2
    simp [transferWeight, hz', Rlast]
  rw [hsum_w]
  suffices hnum : ∑ z ∈ S_tok, seqProb q c_suf (decodeToken z) *
      stopFactor 𝒵 w_s q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z) (by simp)) z =
      Rlast by
    rw [hnum, ENNReal.div_self hstop (stopFactor_ne_top 𝒵 w_s q c_suf u_last)]
  let E : Finset (Fin (L + 1) → 𝒴) := Finset.univ.filter fun u ↦ u 0 ∉ extSet 𝒵 u_last
  have hE_eq : ∑ u ∈ E, seqProb q c_suf (List.ofFn u) = Rlast := by
    let e : (𝒴 × (Fin L → 𝒴)) ≃ (Fin (L + 1) → 𝒴) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨a, t⟩ ↦ by ext <;> simp
        right_inv := fun u ↦ Fin.cons_self_tail u }
    let E' : Finset (𝒴 × (Fin L → 𝒴)) :=
      (Finset.univ.filter (fun a : 𝒴 ↦ a ∉ extSet 𝒵 u_last)) ×ˢ Finset.univ
    have hbij : ∑ u ∈ E, seqProb q c_suf (List.ofFn u) =
        ∑ p ∈ E', seqProb q c_suf (List.ofFn (e p)) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ e p) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ e.injective h)
        (fun u hu ↦ ⟨e.symm u, ?_, e.apply_symm_apply u⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩
      · rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _⟩
    rw [hbij, Finset.sum_product]
    have he_ofFn : ∀ a t, List.ofFn (e (a, t)) = a :: List.ofFn t := fun a t ↦ by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      cases i with
      | zero => simp [e]
      | succ i => simp [e]
    simp_rw [he_ofFn, seqProb_cons]
    have hinner : ∀ a : 𝒴,
        (∑ t : Fin L → 𝒴, q c_suf a * seqProb q (pushWindow c_suf a) (List.ofFn t)) =
        q c_suf a := fun a ↦ by
      rw [← Finset.mul_sum, sum_seqProb_ofFn, mul_one]
    simp_rw [hinner]
    rw [show Rlast = stopFactor 𝒵 w_s q c_suf u_last from rfl, stopFactor_def]
  let matchTok : (Fin (L + 1) → 𝒴) → Token 𝒵 := fun u ↦
    (greedyMatchAux 𝒵 [u 0] (𝒵.singletons_mem (u 0)) (List.ofFn (Fin.tail u))).1
  have hfib := Finset.sum_fiberwise E matchTok (fun u ↦ seqProb q c_suf (List.ofFn u))
  have hmatch_head : ∀ u : Fin (L + 1) → 𝒴,
      (decodeToken (matchTok u)).head (decodeToken_ne_nil (matchTok u)) = u 0 := fun u ↦ by
    set res := greedyMatchAux 𝒵 [u 0] (𝒵.singletons_mem (u 0)) (List.ofFn (Fin.tail u))
    have hdec : decodeToken res.1 ++ res.2 = [u 0] ++ List.ofFn (Fin.tail u) :=
      decodeToken_fst_append_snd_greedyMatchAux 𝒵 [u 0] (𝒵.singletons_mem (u 0)) _
    have h1 : (decodeToken res.1 ++ res.2).head
        (List.append_ne_nil_of_left_ne_nil (decodeToken_ne_nil res.1) _) =
        (decodeToken res.1).head (decodeToken_ne_nil res.1) :=
      List.head_append_left (decodeToken_ne_nil res.1)
    rw [← h1]
    simp [hdec]
  have hfib_zero : ∀ z : Token 𝒵, z ∉ S_tok →
      ∑ u ∈ E with matchTok u = z, seqProb q c_suf (List.ofFn u) = 0 := fun z hz ↦ by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_filter] at hu
    have hmem : u 0 ∉ extSet 𝒵 u_last := (Finset.mem_filter.mp hu.1).2
    exfalso; apply hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ z, ?_⟩
    rw [← hu.2, hmatch_head u]
    exact hmem
  have hfib_S : ∑ z : Token 𝒵, ∑ u ∈ E with matchTok u = z, seqProb q c_suf (List.ofFn u) =
      ∑ z ∈ S_tok, ∑ u ∈ E with matchTok u = z, seqProb q c_suf (List.ofFn u) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ z ∈ S_tok)]
    have h0 : ∑ z ∈ Finset.univ.filter (fun z ↦ z ∉ S_tok),
        ∑ u ∈ E with matchTok u = z, seqProb q c_suf (List.ofFn u) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hfib_zero z (Finset.mem_filter.mp hz).2
    have h1 : Finset.univ.filter (fun z ↦ z ∈ S_tok) = S_tok := by ext z; simp
    rw [h0, add_zero, h1]
  rw [← hE_eq, ← hfib, hfib_S]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz_head : (decodeToken z).head (decodeToken_ne_nil z) ∉ extSet 𝒵 u_last :=
    (Finset.mem_filter.mp hz).2
  let P_at : Finset ({a : 𝒴 // a ∉ extSet 𝒵 z} × (Fin (L - (decodeToken z).length) → 𝒴)) :=
    Finset.univ
  have hbij_z : ∑ u ∈ E with matchTok u = z, seqProb q c_suf (List.ofFn u) =
      ∑ p ∈ P_at, seqProb q c_suf (List.ofFn (unrollOfTokenTail 𝒵 z p.1.1 p.2)) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ unrollOfTokenTail 𝒵 z p.1.1 p.2)
      (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    · have hlist := list_ofFn_unrollOfTokenTail 𝒵 z p.1.1 p.2
      obtain ⟨b, ztail, hbz⟩ := List.exists_cons_of_ne_nil (decodeToken_ne_nil z)
      have hu0 : unrollOfTokenTail 𝒵 z p.1.1 p.2 0 = b := by
        simp only [unrollOfTokenTail, Fin.val_zero, hbz, List.cons_append,
          List.getElem_cons_zero]
      have hhead : (decodeToken z).head (decodeToken_ne_nil z) = b := by simp [hbz]
      have hu_mem : unrollOfTokenTail 𝒵 z p.1.1 p.2 ∈ E := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hu0 ▸ hhead ▸ hz_head⟩
      have hutail : List.ofFn (Fin.tail (unrollOfTokenTail 𝒵 z p.1.1 p.2)) =
          ztail ++ p.1.1 :: List.ofFn p.2 := by
        have h2 : decodeToken z ++ p.1.1 :: List.ofFn p.2 =
            b :: (ztail ++ p.1.1 :: List.ofFn p.2) :=
          (congrArg (· ++ p.1.1 :: List.ofFn p.2) hbz).trans List.cons_append
        have h1 : unrollOfTokenTail 𝒵 z p.1.1 p.2 0 ::
            List.ofFn (fun i : Fin L ↦ unrollOfTokenTail 𝒵 z p.1.1 p.2 i.succ) =
            b :: (ztail ++ p.1.1 :: List.ofFn p.2) := by
          rw [← List.ofFn_succ, hlist, h2]
        exact (List.cons.inj h1).2
      have hmatch : matchTok (unrollOfTokenTail 𝒵 z p.1.1 p.2) = z := by
        dsimp only [matchTok]
        simp_rw [hu0, hutail]
        have hmem : [b] ++ ztail ∈ 𝒵.vocab := by simpa [hbz] using decodeToken_mem z
        rw [greedyMatchAux_append_of_mem 𝒵 [b] (𝒵.singletons_mem b) ztail _ hmem]
        have hnot : decodeToken z ++ [p.1.1] ∉ 𝒵.vocab := by
          simpa [mem_extSet_iff] using p.1.2
        have hnot' : [b] ++ ztail ++ [p.1.1] ∉ 𝒵.vocab := by simpa [hbz] using hnot
        rw [greedyMatchAux_cons_notMem _ _ _ _ _ hnot']
        apply decodeToken_injective 𝒵
        rw [decodeToken_mkToken, hbz]
        simp
      exact Finset.mem_filter.mpr ⟨hu_mem, hmatch⟩
    · have hl := congrArg List.ofFn h
      rw [list_ofFn_unrollOfTokenTail, list_ofFn_unrollOfTokenTail] at hl
      have hl' := List.append_cancel_left hl
      have ha : p₁.1 = p₂.1 := Subtype.ext (List.cons.inj hl').1
      have ht : p₁.2 = p₂.2 := List.ofFn_injective (List.cons.inj hl').2
      exact Prod.ext ha ht
    · rw [Finset.mem_filter] at hu
      set res := greedyMatchAux 𝒵 [u 0] (𝒵.singletons_mem (u 0)) (List.ofFn (Fin.tail u))
      have hres1 : res.1 = z := hu.2
      have hdec : decodeToken z ++ res.2 = List.ofFn u := by
        have h := decodeToken_fst_append_snd_greedyMatchAux 𝒵 [u 0] (𝒵.singletons_mem (u 0))
          (List.ofFn (Fin.tail u))
        rw [← hres1, h, List.singleton_append]
        exact (List.ofFn_succ (f := u)).symm
      have hlen_z : (decodeToken z).length ≤ L := length_decodeToken_le_maxTokenLen z
      have hne_rem : res.2 ≠ [] := fun hnil ↦ by
        have hlen := congrArg List.length hdec
        simp only [hnil, List.append_nil, List.length_ofFn] at hlen
        omega
      rcases greedyMatchAux_maximal 𝒵 [u 0] (𝒵.singletons_mem (u 0))
          (List.ofFn (Fin.tail u)) with hnil | ⟨a, rest, hrem, ha⟩
      · exact (hne_rem hnil).elim
      · rw [hres1] at ha
        have ha_ext : a ∉ extSet 𝒵 z := by simpa [mem_extSet_iff] using ha
        have hdec' : decodeToken z ++ (a :: rest) = List.ofFn u := by
          have hrem' : res.2 = a :: rest := hrem
          rwa [← hrem']
        have hlen_rest : rest.length = L - (decodeToken z).length := by
          have hlen := congrArg List.length hdec'
          simp only [List.length_append, List.length_cons, List.length_ofFn] at hlen
          omega
        let t : Fin (L - (decodeToken z).length) → 𝒴 := fun j ↦ rest[j.1]'(by omega)
        have ht_list : List.ofFn t = rest := List.ext_getElem (by simp [hlen_rest])
          fun i hi1 hi2 ↦ by simp [t]
        refine ⟨(⟨a, ha_ext⟩, t), Finset.mem_univ _, ?_⟩
        refine List.ofFn_injective ?_
        rw [list_ofFn_unrollOfTokenTail, ht_list, hdec']
  rw [hbij_z, Fintype.sum_prod_type]
  have hterm : ∀ (a : {a : 𝒴 // a ∉ extSet 𝒵 z})
      (t : Fin (L - (decodeToken z).length) → 𝒴),
      seqProb q c_suf (List.ofFn (unrollOfTokenTail 𝒵 z a.1 t)) =
        seqProb q c_suf (decodeToken z) *
          (q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z) (by simp)) a.1 *
            seqProb q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z ++ [a.1]) (by simp))
              (List.ofFn t)) := fun a t ↦ by
    rw [list_ofFn_unrollOfTokenTail, seqProb_append]
    have hcons : a.1 :: List.ofFn t = [a.1] ++ List.ofFn t := rfl
    have hw : w_s ≤ (List.ofFn c_suf ++ decodeToken z).length := by simp
    rw [hcons, seqProb_append, seqProb_singleton]
    congr 3
    rw [sufWindow_append_right_eq (List.ofFn c_suf ++ decodeToken z) hw [a.1]]
  simp_rw [hterm]
  have hinner : ∀ a : {a : 𝒴 // a ∉ extSet 𝒵 z},
      (∑ t : Fin (L - (decodeToken z).length) → 𝒴,
        seqProb q c_suf (decodeToken z) *
          (q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z) (by simp)) a.1 *
            seqProb q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z ++ [a.1]) (by simp))
              (List.ofFn t))) =
      seqProb q c_suf (decodeToken z) *
        q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z) (by simp)) a.1 := fun a ↦ by
    simp_rw [← mul_assoc, ← Finset.mul_sum, sum_seqProb_ofFn, mul_one]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  rw [stopFactor_def, ← Finset.sum_subtype (Finset.univ.filter (fun a ↦ a ∉ extSet 𝒵 z))
    (fun a ↦ by simp)]

/-- Transferred next-token `PMF` over `Token 𝒵` induced by source predictor `q`, conditioned
only on the immediately preceding token `u_last` and the trailing length-`w_s` source suffix
`c_suf`. Falls back to `PMF.uniformFintype (Token 𝒵)` if `stopFactor = 0`. -/
def transferPredictorOfSuffix [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) (u_last : Token 𝒵) (c_suf : Fin w_s → 𝒴) : PMF (Token 𝒵) :=
  let _ : Nonempty 𝒴 := ⟨(decodeToken u_last).head (decodeToken_ne_nil u_last)⟩
  if h : stopFactor 𝒵 w_s q c_suf u_last = 0 then
    PMF.uniformFintype (Token 𝒵)
  else
    PMF.ofFintype (transferWeight 𝒵 w_s q u_last c_suf)
      (sum_transferWeight_eq_one 𝒵 w_s q u_last c_suf h)

theorem transferPredictorOfSuffix_apply_eq [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) (u_last : Token 𝒵) (c_suf : Fin w_s → 𝒴)
    (hstop : stopFactor 𝒵 w_s q c_suf u_last ≠ 0) {z : Token 𝒵}
    (hadj : IsGreedyAdjacent 𝒵 u_last z) :
    transferPredictorOfSuffix 𝒵 w_s q u_last c_suf z =
      seqProb q c_suf (decodeToken z) *
        stopFactor 𝒵 w_s q (sufWindow w_s (List.ofFn c_suf ++ decodeToken z) (by simp)) z /
        stopFactor 𝒵 w_s q c_suf u_last := by
  have hnot : (decodeToken z).head (decodeToken_ne_nil z) ∉ extSet 𝒵 u_last :=
    (isGreedyAdjacent_iff_notMem_extSet 𝒵 u_last z).mp hadj
  simp [transferPredictorOfSuffix, hstop, transferWeight, hnot]

theorem transferPredictorOfSuffix_apply_eq_zero [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) (u_last : Token 𝒵) (c_suf : Fin w_s → 𝒴)
    (hstop : stopFactor 𝒵 w_s q c_suf u_last ≠ 0) {z : Token 𝒵}
    (hnot : ¬ IsGreedyAdjacent 𝒵 u_last z) :
    transferPredictorOfSuffix 𝒵 w_s q u_last c_suf z = 0 := by
  have hmem : (decodeToken z).head (decodeToken_ne_nil z) ∈ extSet 𝒵 u_last := by
    rwa [isGreedyAdjacent_iff_notMem_extSet, not_not] at hnot
  simp [transferPredictorOfSuffix, hstop, transferWeight, hmem]

/-- Span-guarded transferred token predictor of arbitrary token window `w ≥ 1` and source context
`w_s`: applies `transferPredictorOfSuffix` whenever `w_s ≤ sourceSpan (List.ofFn c)`, and falls
back to `PMF.uniformFintype (Token 𝒵)` otherwise. -/
def transferPredictorBySpan [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) {w : ℕ}
    (hw : 1 ≤ w) (w_s : ℕ) (q : ContextPredictor w_s 𝒴) : ContextPredictor w (Token 𝒵) :=
  fun c ↦
    if h : w_s ≤ sourceSpan (List.ofFn c) then
      transferPredictorOfSuffix 𝒵 w_s q (c ⟨w - 1, by omega⟩)
        (sufWindow w_s (decodeTokens (List.ofFn c)) ((sourceSpan_def _).symm ▸ h))
    else
      PMF.uniformFintype (Token 𝒵)

lemma transferPredictorBySpan_eq_ofSuffix [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w : ℕ} (hw : 1 ≤ w) (w_s : ℕ) (q : ContextPredictor w_s 𝒴) (c : Fin w → Token 𝒵)
    (hspan : w_s ≤ sourceSpan (List.ofFn c)) :
    transferPredictorBySpan 𝒵 hw w_s q c =
      transferPredictorOfSuffix 𝒵 w_s q (c ⟨w - 1, by omega⟩)
        (sufWindow w_s (decodeTokens (List.ofFn c)) ((sourceSpan_def _).symm ▸ hspan)) := by
  simp [transferPredictorBySpan, hspan]

lemma transferPredictorBySpan_eq_uniform_of_lt [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w : ℕ} (hw : 1 ≤ w) (w_s : ℕ) (q : ContextPredictor w_s 𝒴) (c : Fin w → Token 𝒵)
    (hlt : sourceSpan (List.ofFn c) < w_s) :
    transferPredictorBySpan 𝒵 hw w_s q c = PMF.uniformFintype (Token 𝒵) := by
  have hnot : ¬ w_s ≤ sourceSpan (List.ofFn c) := by omega
  simp [transferPredictorBySpan, hnot]

lemma transferPredictorBySpan_depends_only_on_last_and_suf [Fintype 𝒴] [Nonempty 𝒴]
    (𝒵 : GreedyVocab 𝒴) {w₁ w₂ w_s : ℕ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (q : ContextPredictor w_s 𝒴) (c₁ : Fin w₁ → Token 𝒵) (c₂ : Fin w₂ → Token 𝒵)
    (h₁ : w_s ≤ sourceSpan (List.ofFn c₁)) (h₂ : w_s ≤ sourceSpan (List.ofFn c₂))
    (hlast : c₁ ⟨w₁ - 1, by omega⟩ = c₂ ⟨w₂ - 1, by omega⟩)
    (hsuf : sufWindow w_s (decodeTokens (List.ofFn c₁)) ((sourceSpan_def _).symm ▸ h₁) =
      sufWindow w_s (decodeTokens (List.ofFn c₂)) ((sourceSpan_def _).symm ▸ h₂)) :
    transferPredictorBySpan 𝒵 hw₁ w_s q c₁ = transferPredictorBySpan 𝒵 hw₂ w_s q c₂ := by
  rw [transferPredictorBySpan_eq_ofSuffix 𝒵 hw₁ w_s q c₁ h₁,
    transferPredictorBySpan_eq_ofSuffix 𝒵 hw₂ w_s q c₂ h₂, hlast, hsuf]

/-- Transferred `w`-token predictor `\tilde q ∈ 𝒬_w^𝒵` constructed from a `w_s`-context source
predictor `q` whenever `w_s ≤ worstCaseSpan 𝒵 w`. -/
def transferPredictor [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) {w w_s : ℕ}
    (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w) (q : ContextPredictor w_s 𝒴) :
    ContextPredictor w (Token 𝒵) :=
  fun c ↦ by
    classical
    exact if hc : IsValidTokenWindow 𝒵 w c then
      transferPredictorOfSuffix 𝒵 w_s q (c ⟨w - 1, by omega⟩)
        (sufWindow w_s (decodeTokens (List.ofFn c))
          ((sourceSpan_def _).symm ▸ hws.trans (worstCaseSpan_le_sourceSpan hc)))
    else
      PMF.uniformFintype (Token 𝒵)

theorem transferPredictor_eq_ofSuffix [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w) (q : ContextPredictor w_s 𝒴)
    {c : Fin w → Token 𝒵} (hc : IsValidTokenWindow 𝒵 w c) :
    transferPredictor 𝒵 hw hws q c =
      transferPredictorOfSuffix 𝒵 w_s q (c ⟨w - 1, by omega⟩)
        (sufWindow w_s (decodeTokens (List.ofFn c))
          ((sourceSpan_def _).symm ▸ hws.trans (worstCaseSpan_le_sourceSpan hc))) := by
  classical
  rw [transferPredictor]
  split_ifs
  rfl

theorem transferPredictor_eq_bySpan [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w) (q : ContextPredictor w_s 𝒴)
    {c : Fin w → Token 𝒵} (hc : IsValidTokenWindow 𝒵 w c) :
    transferPredictor 𝒵 hw hws q c = transferPredictorBySpan 𝒵 hw w_s q c := by
  have hspan : w_s ≤ sourceSpan (List.ofFn c) := hws.trans (worstCaseSpan_le_sourceSpan hc)
  rw [transferPredictor_eq_ofSuffix 𝒵 hw hws q hc,
    transferPredictorBySpan_eq_ofSuffix 𝒵 hw w_s q c hspan]

theorem transferPredictor_depends_only_on_last_and_suf [Fintype 𝒴] [Nonempty 𝒴]
    (𝒵 : GreedyVocab 𝒴) {w₁ w₂ w_s : ℕ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (hws₁ : w_s ≤ worstCaseSpan 𝒵 w₁) (hws₂ : w_s ≤ worstCaseSpan 𝒵 w₂)
    (q : ContextPredictor w_s 𝒴) {c₁ : Fin w₁ → Token 𝒵} {c₂ : Fin w₂ → Token 𝒵}
    (hc₁ : IsValidTokenWindow 𝒵 w₁ c₁) (hc₂ : IsValidTokenWindow 𝒵 w₂ c₂)
    (hlast : c₁ ⟨w₁ - 1, by omega⟩ = c₂ ⟨w₂ - 1, by omega⟩)
    (hsuf : sufWindow w_s (decodeTokens (List.ofFn c₁))
        ((sourceSpan_def _).symm ▸ hws₁.trans (worstCaseSpan_le_sourceSpan hc₁)) =
      sufWindow w_s (decodeTokens (List.ofFn c₂))
        ((sourceSpan_def _).symm ▸ hws₂.trans (worstCaseSpan_le_sourceSpan hc₂))) :
    transferPredictor 𝒵 hw₁ hws₁ q c₁ = transferPredictor 𝒵 hw₂ hws₂ q c₂ := by
  rw [transferPredictor_eq_ofSuffix 𝒵 hw₁ hws₁ q hc₁,
    transferPredictor_eq_ofSuffix 𝒵 hw₂ hws₂ q hc₂, hlast, hsuf]

end TransferPredictor

/-! ### 3. Sharp Finite-Sequence Predictor Transfer Repairs -/

section FiniteSequenceRepairs

variable {𝒴 : Type*}

/-- Explicit additive boundary slack `(w * L + L + 2) * (-log₂ λ_q)` for finite-sequence
predictor transfer on greedy parses. -/
def predictorTransferConst {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) (w : ℕ) (lq : ℝ) : ℝ :=
  (w * maxTokenLen 𝒵 + maxTokenLen 𝒵) * (-Real.logb 2 lq) + 2 * (-Real.logb 2 lq)

lemma predictorTransferConst_def {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) (w : ℕ) (lq : ℝ) :
    predictorTransferConst 𝒵 w lq =
      (w * maxTokenLen 𝒵 + maxTokenLen 𝒵) * (-Real.logb 2 lq) + 2 * (-Real.logb 2 lq) := by
  rfl

private lemma lq_le_one_of_pmf_lb {𝒴 : Type*} [Nonempty 𝒴] {w_s : ℕ}
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) :
    lq ≤ 1 := by
  let a₀ : 𝒴 := Classical.arbitrary 𝒴
  exact ENNReal.ofReal_le_one.mp ((hq (fun _ ↦ a₀) a₀).trans (PMF.coe_le_one _ _))

private lemma neg_logb_nonneg_of_pos_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ -Real.logb 2 x := by
  rw [neg_nonneg]
  exact Real.logb_nonpos (by norm_num) hx0.le hx1

private lemma neg_logb_le_of_le {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) :
    -Real.logb 2 y ≤ -Real.logb 2 x :=
  neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hx0 hxy)

private lemma isValidTokenWindow_greedyParse_slice {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴)
    (y : List 𝒴) {i w : ℕ} (hiw : i + w ≤ (greedyParse 𝒵 y).length) :
    IsValidTokenWindow 𝒵 w fun j : Fin w ↦ (greedyParse 𝒵 y)[i + j.1]'(by omega) := by
  rw [isValidTokenWindow_iff]
  intro r hr
  have hg := isGreedyAdjacent_greedyParse 𝒵 y (i + r.1) (by omega)
  simpa [add_assoc] using hg

private lemma length_decodeTokens_take {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵))
    {k : ℕ} (hk : k ≤ zs.length) : (decodeTokens (zs.take k)).length = tokOffset zs k := by
  induction k with
  | zero => simp [tokOffset_zero]
  | succ k ih =>
    have hk' : k < zs.length := by omega
    rw [List.take_succ_eq_append_getElem hk', decodeTokens_append, decodeTokens_singleton,
      List.length_append, ih hk'.le, tokOffset_succ zs hk']

private lemma tokOffset_mono {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ zs.length) : tokOffset zs k₁ ≤ tokOffset zs k₂ := by
  rw [← length_decodeTokens_take zs (h12.trans hk₂), ← length_decodeTokens_take zs hk₂]
  have htake : zs.take k₂ = zs.take k₁ ++ (zs.drop k₁).take (k₂ - k₁) := by
    have h := List.take_append_drop k₁ (zs.take k₂)
    rw [List.take_take, min_eq_left h12, List.drop_take] at h
    exact h.symm
  rw [htake, decodeTokens_append, List.length_append]
  omega

private lemma tokOffset_length {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) :
    tokOffset zs zs.length = sourceSpan zs := by
  rw [← length_decodeTokens_take zs le_rfl, List.take_length, sourceSpan_def]

private lemma tokOffset_le_greedyParse_length {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) (y : List 𝒴)
    {k : ℕ} : tokOffset (greedyParse 𝒵 y) k ≤ y.length := by
  have h := tokOffset_le_sourceSpan (greedyParse 𝒵 y) k
  rwa [sourceSpan_def, decodeTokens_greedyParse] at h

private lemma take_decodeTokens_greedyParse {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) (y : List 𝒴)
    {k : ℕ} (hk : k ≤ (greedyParse 𝒵 y).length) :
    y.take (tokOffset (greedyParse 𝒵 y) k) =
      decodeTokens ((greedyParse 𝒵 y).take k) := by
  set zs := greedyParse 𝒵 y
  have hsplit : decodeTokens (zs.take k) ++ decodeTokens (zs.drop k) = y := by
    rw [← decodeTokens_append, List.take_append_drop, decodeTokens_greedyParse]
  have hlen := length_decodeTokens_take zs hk
  rw [← hsplit, List.take_append, ← hlen, List.take_of_length_le le_rfl]
  simp

private lemma sum_Ico_tokOffset_eq {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵))
    (g : ℕ → ℝ) (w N : ℕ) (hwN : w ≤ N) (hNz : N ≤ zs.length) :
    (∑ i : Fin (N - w),
        ∑ p ∈ Finset.Ico (tokOffset zs (i.1 + w)) (tokOffset zs (i.1 + w + 1)), g p) =
      ∑ p ∈ Finset.Ico (tokOffset zs w) (tokOffset zs N), g p := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    ∑ p ∈ Finset.Ico (tokOffset zs (k + w)) (tokOffset zs (k + w + 1)), g p) (N - w)]
  have hconsec : ∀ M : ℕ, w + M ≤ zs.length →
      (∑ k ∈ Finset.range M,
        ∑ p ∈ Finset.Ico (tokOffset zs (k + w)) (tokOffset zs (k + w + 1)), g p) =
      ∑ p ∈ Finset.Ico (tokOffset zs w) (tokOffset zs (w + M)), g p := by
    intro M hM
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hk : w + M < zs.length := by omega
      have hle1 : tokOffset zs w ≤ tokOffset zs (w + M) :=
        tokOffset_mono zs (by omega) (by omega)
      have hle2 : tokOffset zs (w + M) ≤ tokOffset zs (w + M + 1) := by
        rw [tokOffset_succ zs hk]; omega
      rw [add_comm M w, show w + (M + 1) = w + M + 1 by omega]
      exact Finset.sum_Ico_consecutive g hle1 hle2
  simpa [show w + (N - w) = N by omega] using hconsec (N - w) (by omega)

private lemma tokOffset_add_getElem_eq (𝒵 : GreedyVocab 𝒴) (y : List 𝒴)
    {k r : ℕ} (hk : k < (greedyParse 𝒵 y).length)
    (hr : r < (decodeToken (greedyParse 𝒵 y)[k]).length)
    (hpy : tokOffset (greedyParse 𝒵 y) k + r < y.length) :
    (decodeToken (greedyParse 𝒵 y)[k])[r] = y[tokOffset (greedyParse 𝒵 y) k + r] := by
  have h1 := decodeTokens_take_tokOffset_add (greedyParse 𝒵 y) hk (Nat.succ_le_of_lt hr)
  rw [decodeTokens_greedyParse, Nat.succ_eq_add_one] at h1
  have hlen1 := length_decodeTokens_take (greedyParse 𝒵 y) hk.le
  have hgetL :
      (y.take (tokOffset (greedyParse 𝒵 y) k + (r + 1)))[tokOffset (greedyParse 𝒵 y) k + r]'(by
        simp; omega) = y[tokOffset (greedyParse 𝒵 y) k + r] := List.getElem_take
  set lhs := decodeTokens ((greedyParse 𝒵 y).take k) ++
    (decodeToken (greedyParse 𝒵 y)[k]).take (r + 1)
  have hlhs_len : lhs.length = tokOffset (greedyParse 𝒵 y) k + (r + 1) := by
    dsimp [lhs]
    rw [List.length_append, hlen1, List.length_take_of_le (Nat.add_one_le_iff.mpr hr)]
  have hgetR : lhs[tokOffset (greedyParse 𝒵 y) k + r]'(by rw [hlhs_len]; omega) =
      (decodeToken (greedyParse 𝒵 y)[k])[r] := by
    dsimp [lhs]
    rw [List.getElem_append_right (by omega)]
    have hidx : tokOffset (greedyParse 𝒵 y) k + r -
        (decodeTokens ((greedyParse 𝒵 y).take k)).length = r := by omega
    simp_rw [hidx]
    exact List.getElem_take
  have h1' : y.take (tokOffset (greedyParse 𝒵 y) k + (r + 1)) = lhs := h1
  have hget_eq := List.getElem_of_eq h1'.symm (i := tokOffset (greedyParse 𝒵 y) k + r)
    (by rw [hlhs_len]; omega)
  rw [← hgetL, ← hgetR, hget_eq]

private def parseSufAt [Nonempty 𝒴] (w_s : ℕ) (y : List 𝒴) (t : ℕ) : Fin w_s → 𝒴 :=
  if ht : w_s ≤ t ∧ t ≤ y.length then sufWindow w_s (y.take t) (by simp; omega)
  else fun _ ↦ Classical.arbitrary 𝒴

private def parseStopAt [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) (y : List 𝒴) (r : ℕ) : ℝ≥0∞ :=
  if hr : r < (greedyParse 𝒵 y).length then
    stopFactor 𝒵 w_s q (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (r + 1)))
      (greedyParse 𝒵 y)[r]
  else 1

private lemma parseSufAt_tokOffset [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) (y : List 𝒴)
    {k w_s : ℕ} (hkz : k ≤ (greedyParse 𝒵 y).length)
    (hws_tok : w_s ≤ tokOffset (greedyParse 𝒵 y) k) :
    parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) k) =
      sufWindow w_s (decodeTokens ((greedyParse 𝒵 y).take k))
        (by rw [length_decodeTokens_take _ hkz]; exact hws_tok) := by
  have hle := tokOffset_le_greedyParse_length 𝒵 y (k := k)
  simp only [parseSufAt, hws_tok, hle, and_self, ↓reduceDIte]
  exact sufWindow_congr (take_decodeTokens_greedyParse 𝒵 y hkz) _ _

private lemma parseSufAt_tokOffset_add [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) (y : List 𝒴)
    {w_s k : ℕ} (hk : k < (greedyParse 𝒵 y).length)
    (hws_k : w_s ≤ tokOffset (greedyParse 𝒵 y) k)
    (r : ℕ) (hr : r ≤ (decodeToken (greedyParse 𝒵 y)[k]).length) :
    sufWindow w_s
        (List.ofFn (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) k)) ++
          (decodeToken (greedyParse 𝒵 y)[k]).take r) (by simp) =
      parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) k + r) := by
  have hle_k : tokOffset (greedyParse 𝒵 y) k ≤ y.length :=
    tokOffset_le_greedyParse_length 𝒵 y
  have hle_next : tokOffset (greedyParse 𝒵 y) k + r ≤ y.length := by
    have := tokOffset_succ (greedyParse 𝒵 y) hk
    have := tokOffset_le_greedyParse_length 𝒵 y (k := k + 1)
    omega
  have htake_eq : y.take (tokOffset (greedyParse 𝒵 y) k + r) =
      y.take (tokOffset (greedyParse 𝒵 y) k) ++ (decodeToken (greedyParse 𝒵 y)[k]).take r := by
    have h1 := decodeTokens_take_tokOffset_add (greedyParse 𝒵 y) hk hr
    rw [decodeTokens_greedyParse] at h1
    rw [h1, take_decodeTokens_greedyParse 𝒵 y hk.le]
  have hL : parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) k) =
      sufWindow w_s (y.take (tokOffset (greedyParse 𝒵 y) k)) (by simp; omega) := by
    simp [parseSufAt, hws_k, hle_k]
  have hR : parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) k + r) =
      sufWindow w_s (y.take (tokOffset (greedyParse 𝒵 y) k + r)) (by simp; omega) := by
    have h1 : w_s ≤ tokOffset (greedyParse 𝒵 y) k + r := by omega
    simp [parseSufAt, h1, hle_next]
  rw [hR]
  have hw1 : w_s ≤ (y.take (tokOffset (greedyParse 𝒵 y) k)).length := by simp; omega
  have hcongr1 : sufWindow w_s
      (List.ofFn (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) k)) ++
        (decodeToken (greedyParse 𝒵 y)[k]).take r) (by simp) =
      sufWindow w_s
        (List.ofFn (sufWindow w_s (y.take (tokOffset (greedyParse 𝒵 y) k)) hw1) ++
          (decodeToken (greedyParse 𝒵 y)[k]).take r) (by simp) :=
    sufWindow_congr (by rw [hL]) _ _
  rw [hcongr1, ← sufWindow_append_right_eq (y.take (tokOffset (greedyParse 𝒵 y) k)) hw1]
  exact sufWindow_congr htake_eq.symm _ _

private lemma parseStopAt_bounds [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) (w_s : ℕ)
    (q : ContextPredictor w_s 𝒴) {lq : ℝ} (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a)
    (y : List 𝒴) (N r : ℕ) (hr2 : r < N) (hNm : N ≤ (greedyParse 𝒵 y).length)
    (hlast : N < (greedyParse 𝒵 y).length ∨
      ∀ h : 0 < N, extSet 𝒵 ((greedyParse 𝒵 y)[N - 1]'(by omega)) ≠ Finset.univ) :
    ENNReal.ofReal lq ≤ parseStopAt 𝒵 w_s q y r ∧ parseStopAt 𝒵 w_s q y r ≤ 1 := by
  have hrz : r < (greedyParse 𝒵 y).length := by omega
  have hext : extSet 𝒵 (greedyParse 𝒵 y)[r] ≠ Finset.univ := by
    by_cases hnext : r + 1 < (greedyParse 𝒵 y).length
    · have hadj := isGreedyAdjacent_greedyParse 𝒵 y r hnext
      rw [isGreedyAdjacent_iff_notMem_extSet] at hadj
      intro huniv
      exact hadj (huniv ▸ Finset.mem_univ _)
    · rcases hlast with hlt | hne
      · omega
      · simpa [show r = N - 1 by omega] using hne (by omega : 0 < N)
  have hdef : parseStopAt 𝒵 w_s q y r =
      stopFactor 𝒵 w_s q (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (r + 1)))
        (greedyParse 𝒵 y)[r] := by
    simp [parseStopAt, hrz]
  rw [hdef]
  exact ⟨le_stopFactor_of_ne_univ 𝒵 hq _ hext, stopFactor_le_one 𝒵 w_s q _ _⟩

private lemma tokOffset_greedyParse_ge (𝒵 : GreedyVocab 𝒴) (y : List 𝒴)
    {w w_s k : ℕ} (hws : w_s ≤ worstCaseSpan 𝒵 w) (hwk : w ≤ k)
    (hkz : k ≤ (greedyParse 𝒵 y).length) :
    w_s ≤ tokOffset (greedyParse 𝒵 y) k := by
  have hcW := isValidTokenWindow_greedyParse_slice 𝒵 y (i := 0) (w := w) (by omega)
  have hspan := hws.trans (worstCaseSpan_le_sourceSpan hcW)
  have hlist : List.ofFn (fun j : Fin w ↦ (greedyParse 𝒵 y)[0 + j.1]'(by omega)) =
      (greedyParse 𝒵 y).take w :=
    List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ by simp
  rw [hlist, sourceSpan_def, length_decodeTokens_take (greedyParse 𝒵 y) (by omega)] at hspan
  exact hspan.trans (tokOffset_mono (greedyParse 𝒵 y) hwk hkz)

private lemma transferPredictor_greedyParse_step [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hlq : 0 < lq)
    (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) (y : List 𝒴) (N : ℕ)
    (hNm : N ≤ (greedyParse 𝒵 y).length)
    (hlast : N < (greedyParse 𝒵 y).length ∨
      ∀ h : 0 < N, extSet 𝒵 ((greedyParse 𝒵 y)[N - 1]'(by omega)) ≠ Finset.univ)
    (i : Fin (N - w)) :
    let c_i : Fin w → Token 𝒵 :=
      fun j ↦ ((greedyParse 𝒵 y).take N)[i.1 + j.1]'(by
        rw [List.length_take_of_le hNm]; omega);
    let target : Token 𝒵 :=
      ((greedyParse 𝒵 y).take N)[i.1 + w]'(by rw [List.length_take_of_le hNm]; omega);
    transferPredictor 𝒵 hw hws q c_i target =
      seqProb q (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w)))
          (decodeToken target) *
        parseStopAt 𝒵 w_s q y (i.1 + w) / parseStopAt 𝒵 w_s q y (i.1 + w - 1) := by
  intro c_i target
  have hc_val : IsValidTokenWindow 𝒵 w c_i := by
    have hc' := isValidTokenWindow_greedyParse_slice 𝒵 y (i := i.1) (w := w) (by omega)
    have hce : c_i = fun j : Fin w ↦ (greedyParse 𝒵 y)[i.1 + j.1]'(by omega) := by
      ext j; simp [c_i, List.getElem_take]
    rwa [hce]
  have htarget : target = (greedyParse 𝒵 y)[i.1 + w]'(by omega) := by
    simp [target, List.getElem_take]
  have hlast_c : c_i ⟨w - 1, by omega⟩ = (greedyParse 𝒵 y)[i.1 + w - 1]'(by omega) := by
    simp only [c_i, List.getElem_take]; congr 1; omega
  have hws_iw : w_s ≤ tokOffset (greedyParse 𝒵 y) (i.1 + w) :=
    tokOffset_greedyParse_ge 𝒵 y hws (by omega) (by omega)
  have hsuf_c : sufWindow w_s (decodeTokens (List.ofFn c_i))
      ((sourceSpan_def _).symm ▸ hws.trans (worstCaseSpan_le_sourceSpan hc_val)) =
      parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w)) := by
    have hzs_take : (greedyParse 𝒵 y).take (i.1 + w) =
        (greedyParse 𝒵 y).take i.1 ++ List.ofFn c_i := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 ↦ ?_
      by_cases hri : r < i.1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
      · have hlen_t : ((greedyParse 𝒵 y).take i.1).length = i.1 :=
          List.length_take_of_le (by omega)
        rw [List.getElem_append_right (by omega), List.getElem_ofFn]
        simp only [c_i, List.getElem_take, hlen_t]
        congr 1; omega
    have hspan_c : w_s ≤ (decodeTokens (List.ofFn c_i)).length :=
      (sourceSpan_def _).symm ▸ hws.trans (worstCaseSpan_le_sourceSpan hc_val)
    rw [parseSufAt_tokOffset 𝒵 y (by omega) hws_iw]
    refine (sufWindow_append_left (decodeTokens ((greedyParse 𝒵 y).take i.1)) _ hspan_c).symm.trans
      (sufWindow_congr ?_ _ _)
    rw [← decodeTokens_append, ← hzs_take]
  have hadj : IsGreedyAdjacent 𝒵 (c_i ⟨w - 1, by omega⟩) target := by
    rw [hlast_c, htarget]
    simpa [show i.1 + w - 1 + 1 = i.1 + w by omega] using
      isGreedyAdjacent_greedyParse 𝒵 y (i.1 + w - 1) (by omega)
  have hstop_prev_def : parseStopAt 𝒵 w_s q y (i.1 + w - 1) =
      stopFactor 𝒵 w_s q (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w)))
        (c_i ⟨w - 1, by omega⟩) := by
    have hlt : i.1 + w - 1 < (greedyParse 𝒵 y).length := by omega
    simp only [parseStopAt, hlt, ↓reduceDIte, show i.1 + w - 1 + 1 = i.1 + w by omega, hlast_c]
  have hstop_prev_ne : stopFactor 𝒵 w_s q
      (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w)))
      (c_i ⟨w - 1, by omega⟩) ≠ 0 := by
    rw [← hstop_prev_def]
    intro h0
    have hlb := (parseStopAt_bounds 𝒵 w_s q hq y N (i.1 + w - 1) (by omega) hNm hlast).1
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlb
    linarith
  have hstop_cur_def : parseStopAt 𝒵 w_s q y (i.1 + w) =
      stopFactor 𝒵 w_s q
        (sufWindow w_s (List.ofFn (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w))) ++
          decodeToken target) (by simp)) target := by
    have hlt : i.1 + w < (greedyParse 𝒵 y).length := by omega
    have hsuf_s := parseSufAt_tokOffset_add 𝒵 y hlt hws_iw
      (decodeToken (greedyParse 𝒵 y)[i.1 + w]).length le_rfl
    have hcongr_s : sufWindow w_s
        (List.ofFn (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w))) ++
          decodeToken target) (by simp) =
        parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w + 1)) := by
      have harg : List.ofFn (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w))) ++
          decodeToken target =
        List.ofFn (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w))) ++
          (decodeToken (greedyParse 𝒵 y)[i.1 + w]).take
            (decodeToken (greedyParse 𝒵 y)[i.1 + w]).length := by
        rw [htarget, List.take_length]
      refine (sufWindow_congr harg _ _).trans (hsuf_s.trans ?_)
      rw [tokOffset_succ (greedyParse 𝒵 y) hlt]
    simp only [parseStopAt, hlt, ↓reduceDIte, htarget, hcongr_s]
  rw [transferPredictor_eq_ofSuffix 𝒵 hw hws q hc_val, hsuf_c,
    transferPredictorOfSuffix_apply_eq 𝒵 w_s q _ _ hstop_prev_ne hadj,
    ← hstop_prev_def, ← hstop_cur_def]

private lemma neg_logb_transferPredictor_step [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hlq : 0 < lq)
    (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) (y : List 𝒴) (N : ℕ)
    (hNm : N ≤ (greedyParse 𝒵 y).length)
    (hlast : N < (greedyParse 𝒵 y).length ∨
      ∀ h : 0 < N, extSet 𝒵 ((greedyParse 𝒵 y)[N - 1]'(by omega)) ≠ Finset.univ)
    (i : Fin (N - w)) :
    let g_y : ℕ → ℝ := fun p ↦
      if hp : w_s ≤ p ∧ p < y.length then
        -Real.logb 2 (q (parseSufAt w_s y p) (y[p]'hp.2)).toReal
      else 0;
    -Real.logb 2 (transferPredictor 𝒵 hw hws q
        (fun j : Fin w ↦ ((greedyParse 𝒵 y).take N)[i.1 + j.1]'(by
          rw [List.length_take_of_le hNm]; omega))
        (((greedyParse 𝒵 y).take N)[i.1 + w]'(by
          rw [List.length_take_of_le hNm]; omega))).toReal =
      (∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) (i.1 + w))
          (tokOffset (greedyParse 𝒵 y) (i.1 + w + 1)), g_y p) +
        ((-Real.logb 2 (parseStopAt 𝒵 w_s q y (i.1 + w)).toReal) -
          (-Real.logb 2 (parseStopAt 𝒵 w_s q y (i.1 + w - 1)).toReal)) := by
  intro g_y
  have hq_pos : ∀ c a, q c a ≠ 0 := fun c a h0 ↦ by
    have hle := hq c a
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have hk_lt : i.1 + w < (greedyParse 𝒵 y).length := by omega
  have htarget : ((greedyParse 𝒵 y).take N)[i.1 + w]'(by
      rw [List.length_take_of_le hNm]; omega) = (greedyParse 𝒵 y)[i.1 + w]'hk_lt := by
    simp [List.getElem_take]
  have hseq_pos : 0 < (seqProb q (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w)))
      (decodeToken (greedyParse 𝒵 y)[i.1 + w])).toReal :=
    ENNReal.toReal_pos (seqProb_ne_zero hq_pos _ _) (seqProb_ne_top _ _ _)
  have hstop_pos : ∀ r, r < N → 0 < (parseStopAt 𝒵 w_s q y r).toReal :=
    fun r hr2 ↦ by
      have hb := parseStopAt_bounds 𝒵 w_s q hq y N r hr2 hNm hlast
      have hne0 : parseStopAt 𝒵 w_s q y r ≠ 0 := fun h0 ↦ by
        rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hb; linarith [hb.1]
      exact ENNReal.toReal_pos hne0 (ne_top_of_le_ne_top ENNReal.one_ne_top hb.2)
  have hstop1_pos := hstop_pos (i.1 + w) (by omega)
  have hstop0_pos := hstop_pos (i.1 + w - 1) (by omega)
  have hstep := transferPredictor_greedyParse_step 𝒵 hw hws hlq hq y N hNm hlast i
  rw [hstep, htarget, ENNReal.toReal_div, ENNReal.toReal_mul,
    Real.logb_div (mul_pos hseq_pos hstop1_pos).ne' hstop0_pos.ne',
    Real.logb_mul hseq_pos.ne' hstop1_pos.ne']
  have hlog_seq : -Real.logb 2 (seqProb q
        (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w)))
        (decodeToken (greedyParse 𝒵 y)[i.1 + w])).toReal =
      ∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) (i.1 + w))
          (tokOffset (greedyParse 𝒵 y) (i.1 + w + 1)), g_y p := by
    have hsucc := tokOffset_succ (greedyParse 𝒵 y) hk_lt
    rw [seqProb_def, ENNReal.toReal_prod,
      Real.logb_prod _ _ fun r _ ↦ (ENNReal.toReal_pos (hq_pos _ _) (PMF.apply_ne_top _ _)).ne',
      ← Finset.sum_neg_distrib, hsucc]
    refine Finset.sum_bij (fun (r : Fin (decodeToken (greedyParse 𝒵 y)[i.1 + w]).length) _ ↦
        tokOffset (greedyParse 𝒵 y) (i.1 + w) + r.1)
      (fun r _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (by omega))
      (fun p hp ↦ ⟨⟨p - tokOffset (greedyParse 𝒵 y) (i.1 + w),
        by rw [Finset.mem_Ico] at hp; omega⟩, Finset.mem_univ _,
        Nat.add_sub_cancel' (Finset.mem_Ico.mp hp).1⟩)
      (fun r _ ↦ ?_)
    have hws_iw : w_s ≤ tokOffset (greedyParse 𝒵 y) (i.1 + w) :=
      tokOffset_greedyParse_ge 𝒵 y hws (by omega) hk_lt.le
    have hpy : tokOffset (greedyParse 𝒵 y) (i.1 + w) + r.1 < y.length := by
      have := tokOffset_le_greedyParse_length 𝒵 y (k := i.1 + w + 1)
      have := r.isLt
      omega
    have hcond : w_s ≤ tokOffset (greedyParse 𝒵 y) (i.1 + w) + r.1 ∧
        tokOffset (greedyParse 𝒵 y) (i.1 + w) + r.1 < y.length := ⟨by omega, hpy⟩
    dsimp only [g_y]
    split_ifs
    rw [parseSufAt_tokOffset_add 𝒵 y hk_lt hws_iw r.1 r.isLt.le,
      tokOffset_add_getElem_eq 𝒵 y hk_lt r.isLt hpy]
  have hneg : ∀ x₁ x₂ x₃ : ℝ, -(x₁ + x₂ - x₃) = (-x₁) + ((-x₂) - (-x₃)) :=
    fun _ _ _ ↦ by ring
  rw [hneg, hlog_seq]

private lemma empiricalLossReal_source_eq_Ico [Nonempty 𝒴] {w_s : ℕ} {q : ContextPredictor w_s 𝒴}
    (hq_pos : ∀ c a, q c a ≠ 0) (y : List 𝒴) :
    empiricalLossReal q y =
      ∑ p ∈ Finset.Ico w_s y.length,
        (if hp : w_s ≤ p ∧ p < y.length then
          -Real.logb 2 (q (parseSufAt w_s y p) (y[p]'hp.2)).toReal
        else 0) := by
  rw [empiricalLossReal_eq_sum_of_ne_top fun _ ↦ hq_pos _ _]
  refine Finset.sum_bij (fun (t : Fin (y.length - w_s)) _ ↦ t.1 + w_s)
    (fun t _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := t.isLt; omega⟩)
    (fun t₁ _ t₂ _ h ↦ Fin.ext (by omega))
    (fun p hp ↦ ⟨⟨p - w_s, by rw [Finset.mem_Ico] at hp; omega⟩, Finset.mem_univ _,
      Nat.sub_add_cancel (Finset.mem_Ico.mp hp).1⟩)
    (fun t _ ↦ ?_)
  have hpy : t.1 + w_s < y.length := by have := t.isLt; omega
  have hcond : w_s ≤ t.1 + w_s ∧ t.1 + w_s < y.length := ⟨by omega, hpy⟩
  split_ifs
  have h_eq : parseSufAt w_s y (t.1 + w_s) =
      fun j : Fin w_s ↦ y[t.1 + j.1]'(by omega) := by
    simp only [parseSufAt, hcond.1, hpy.le, and_self, ↓reduceDIte]
    ext j
    rw [sufWindow_apply, List.getElem_take]
    congr 1; rw [List.length_take_of_le hpy.le]; omega
  exact congrArg (fun c ↦ -Real.logb 2 (q c (y[t.1 + w_s]'hpy)).toReal) h_eq.symm

private lemma sum_Ico_bounded_le {g_y : ℕ → ℝ} {a b M : ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (hdiff : b - a ≤ M) (hg : ∀ p ∈ Finset.Ico a b, 0 ≤ g_y p ∧ g_y p ≤ L) :
    |∑ p ∈ Finset.Ico a b, g_y p| ≤ (M : ℝ) * L := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun p hp ↦ (hg p hp).1)]
  calc ∑ p ∈ Finset.Ico a b, g_y p
      ≤ ∑ _p ∈ Finset.Ico a b, L := Finset.sum_le_sum fun p hp ↦ (hg p hp).2
    _ = ((b - a : ℕ) : ℝ) * L := by simp [Nat.card_Ico]
    _ ≤ (M : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff) hL0

private lemma predictor_transfer_prefix_short [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hlq : 0 < lq)
    (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) (y : List 𝒴) (N : ℕ)
    (hmN : (greedyParse 𝒵 y).length - 1 ≤ N) (hNm : N ≤ (greedyParse 𝒵 y).length)
    (hNw : N ≤ w) :
    empiricalLossENNReal (transferPredictor 𝒵 hw hws q) ((greedyParse 𝒵 y).take N) ≠ ∞ ∧
      |empiricalLossReal (transferPredictor 𝒵 hw hws q) ((greedyParse 𝒵 y).take N) -
          empiricalLossReal q y| ≤
        predictorTransferConst 𝒵 w lq := by
  let qtilde := transferPredictor 𝒵 hw hws q
  have hlq1 : lq ≤ 1 := lq_le_one_of_pmf_lb hq
  let L : ℝ := -Real.logb 2 lq
  have hL0 : 0 ≤ L := neg_logb_nonneg_of_pos_le_one hlq hlq1
  have hq_pos : ∀ c a, q c a ≠ 0 := fun c a h0 ↦ by
    have hle := hq c a
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have hq_term_mem : ∀ c a, 0 ≤ -Real.logb 2 (q c a).toReal ∧
      -Real.logb 2 (q c a).toReal ≤ L := fun c a ↦ by
    have hge : lq ≤ (q c a).toReal := by
      have := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hq c a)
      rwa [ENNReal.toReal_ofReal hlq.le] at this
    have hle : (q c a).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (q c) a)
    exact ⟨neg_logb_nonneg_of_pos_le_one (lt_of_lt_of_le hlq hge) hle,
      neg_logb_le_of_le hlq hge⟩
  have htake_len : ((greedyParse 𝒵 y).take N).length = N := List.length_take_of_le hNm
  have he0 : empiricalLossENNReal qtilde ((greedyParse 𝒵 y).take N) = 0 :=
    empiricalLossENNReal_of_le qtilde (by omega)
  refine ⟨by change empiricalLossENNReal qtilde ((greedyParse 𝒵 y).take N) ≠ ∞; simp [he0], ?_⟩
  rw [empiricalLossReal_def, he0, ENNReal.toReal_zero, zero_sub, abs_neg]
  have hy_len : y.length ≤ (w + 1) * maxTokenLen 𝒵 := by
    calc y.length = sourceSpan (greedyParse 𝒵 y) := by
              rw [sourceSpan_def, decodeTokens_greedyParse]
      _ ≤ (greedyParse 𝒵 y).length * maxTokenLen 𝒵 := sourceSpan_le_length_mul_maxTokenLen _
      _ ≤ (w + 1) * maxTokenLen 𝒵 := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at hy_len
  rw [empiricalLossReal_eq_sum_of_ne_top fun _ ↦ hq_pos _ _,
    abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hq_term_mem _ _).1)]
  calc ∑ i : Fin (y.length - w_s), -Real.logb 2 (q _ _).toReal
      ≤ ∑ _i : Fin (y.length - w_s), L := Finset.sum_le_sum fun i _ ↦ (hq_term_mem _ _).2
    _ = ((y.length - w_s : ℕ) : ℝ) * L := by simp
    _ ≤ ((w * maxTokenLen 𝒵 + maxTokenLen 𝒵 : ℕ) : ℝ) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
          y.length - w_s ≤ w * maxTokenLen 𝒵 + maxTokenLen 𝒵)) hL0
    _ ≤ predictorTransferConst 𝒵 w lq := by
        rw [predictorTransferConst_def]; push_cast
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL0]

private lemma predictor_transfer_prefix_long_eq [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hlq : 0 < lq)
    (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) (y : List 𝒴) (N : ℕ)
    (hNm : N ≤ (greedyParse 𝒵 y).length)
    (hlast : N < (greedyParse 𝒵 y).length ∨
      ∀ h : 0 < N, extSet 𝒵 ((greedyParse 𝒵 y)[N - 1]'(by omega)) ≠ Finset.univ)
    (hwN : w < N) :
    let qtilde := transferPredictor 𝒵 hw hws q;
    let g_y : ℕ → ℝ := fun p ↦
      if hp : w_s ≤ p ∧ p < y.length then
        -Real.logb 2 (q (parseSufAt w_s y p) (y[p]'hp.2)).toReal
      else 0;
    empiricalLossENNReal qtilde ((greedyParse 𝒵 y).take N) ≠ ∞ ∧
      empiricalLossReal qtilde ((greedyParse 𝒵 y).take N) =
        (∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) w) (tokOffset (greedyParse 𝒵 y) N),
            g_y p) +
          ((-Real.logb 2 (parseStopAt 𝒵 w_s q y (N - 1)).toReal) -
            (-Real.logb 2 (parseStopAt 𝒵 w_s q y (w - 1)).toReal)) := by
  classical
  intro qtilde g_y
  have hq_pos : ∀ c a, q c a ≠ 0 := fun c a h0 ↦ by
    have hle := hq c a
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have htake_len : ((greedyParse 𝒵 y).take N).length = N := List.length_take_of_le hNm
  have hqtilde_nz : ∀ i : Fin (N - w),
      qtilde (fun j : Fin w ↦ ((greedyParse 𝒵 y).take N)[i.1 + j.1]'(by omega))
        (((greedyParse 𝒵 y).take N)[i.1 + w]'(by omega)) ≠ 0 := fun i ↦ by
    dsimp only [qtilde]
    rw [transferPredictor_greedyParse_step 𝒵 hw hws hlq hq y N hNm hlast i]
    have h1 : seqProb q (parseSufAt w_s y (tokOffset (greedyParse 𝒵 y) (i.1 + w)))
        (decodeToken (((greedyParse 𝒵 y).take N)[i.1 + w]'(by omega))) ≠ 0 :=
      seqProb_ne_zero hq_pos _ _
    have hb1 := parseStopAt_bounds 𝒵 w_s q hq y N (i.1 + w) (by omega) hNm hlast
    have h2 : parseStopAt 𝒵 w_s q y (i.1 + w) ≠ 0 := fun h0 ↦ by
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hb1; linarith [hb1.1]
    have hb0 := parseStopAt_bounds 𝒵 w_s q hq y N (i.1 + w - 1) (by omega) hNm hlast
    have h3 : parseStopAt 𝒵 w_s q y (i.1 + w - 1) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hb0.2
    exact ENNReal.div_ne_zero.mpr ⟨mul_ne_zero h1 h2, h3⟩
  have hne_top_qtilde : empiricalLossENNReal qtilde ((greedyParse 𝒵 y).take N) ≠ ∞ := by
    rw [empiricalLossENNReal_def, ENNReal.sum_ne_top]
    intro i _
    let e : Fin (((greedyParse 𝒵 y).take N).length - w) ≃ Fin (N - w) :=
      finCongr (by rw [htake_len])
    exact (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 (hqtilde_nz (e i))
  refine ⟨hne_top_qtilde, ?_⟩
  have hqtilde_sum : empiricalLossReal qtilde ((greedyParse 𝒵 y).take N) =
      ∑ i : Fin (N - w), -Real.logb 2
        (qtilde (fun j : Fin w ↦ ((greedyParse 𝒵 y).take N)[i.1 + j.1]'(by omega))
          (((greedyParse 𝒵 y).take N)[i.1 + w]'(by omega))).toReal := by
    rw [empiricalLossReal_eq_sum_of_ne_top fun i ↦ by
      let e : Fin (((greedyParse 𝒵 y).take N).length - w) ≃ Fin (N - w) :=
        finCongr (by rw [htake_len])
      exact hqtilde_nz (e i)]
    exact Finset.sum_equiv (finCongr (by rw [htake_len])) (fun _ ↦ by simp) fun _ _ ↦ rfl
  have htele : (∑ i : Fin (N - w),
      ((-Real.logb 2 (parseStopAt 𝒵 w_s q y (i.1 + w)).toReal) -
        (-Real.logb 2 (parseStopAt 𝒵 w_s q y (i.1 + w - 1)).toReal))) =
      (-Real.logb 2 (parseStopAt 𝒵 w_s q y (N - 1)).toReal) -
        (-Real.logb 2 (parseStopAt 𝒵 w_s q y (w - 1)).toReal) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (-Real.logb 2 (parseStopAt 𝒵 w_s q y (k + w)).toReal) -
        (-Real.logb 2 (parseStopAt 𝒵 w_s q y (k + w - 1)).toReal)) (N - w)]
    have hcongr : ∀ k ∈ Finset.range (N - w),
        (-Real.logb 2 (parseStopAt 𝒵 w_s q y (k + w)).toReal) -
          (-Real.logb 2 (parseStopAt 𝒵 w_s q y (k + w - 1)).toReal) =
        (-Real.logb 2 (parseStopAt 𝒵 w_s q y ((k + 1) + (w - 1))).toReal) -
          (-Real.logb 2 (parseStopAt 𝒵 w_s q y (k + (w - 1))).toReal) := fun k _ ↦ by
      rw [show k + w - 1 = k + (w - 1) by omega, show k + w = k + 1 + (w - 1) by omega]
    rw [Finset.sum_congr rfl hcongr,
      Finset.sum_range_sub (fun k ↦ -Real.logb 2 (parseStopAt 𝒵 w_s q y (k + (w - 1))).toReal)
        (N - w),
      show N - w + (w - 1) = N - 1 by omega, show 0 + (w - 1) = w - 1 by omega]
  have hsum_step : (∑ i : Fin (N - w), -Real.logb 2
        (qtilde (fun j : Fin w ↦ ((greedyParse 𝒵 y).take N)[i.1 + j.1]'(by omega))
          (((greedyParse 𝒵 y).take N)[i.1 + w]'(by omega))).toReal) =
      ∑ i : Fin (N - w),
        ((∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) (i.1 + w))
            (tokOffset (greedyParse 𝒵 y) (i.1 + w + 1)), g_y p) +
          ((-Real.logb 2 (parseStopAt 𝒵 w_s q y (i.1 + w)).toReal) -
            (-Real.logb 2 (parseStopAt 𝒵 w_s q y (i.1 + w - 1)).toReal))) :=
    Finset.sum_congr rfl fun i _ ↦
      neg_logb_transferPredictor_step 𝒵 hw hws hlq hq y N hNm hlast i
  rw [hqtilde_sum, hsum_step, Finset.sum_add_distrib,
    sum_Ico_tokOffset_eq (greedyParse 𝒵 y) g_y w N hwN.le hNm, htele]

private lemma predictor_transfer_prefix [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hlq : 0 < lq)
    (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) (y : List 𝒴) (N : ℕ)
    (hmN : (greedyParse 𝒵 y).length - 1 ≤ N) (hNm : N ≤ (greedyParse 𝒵 y).length)
    (hlast : N < (greedyParse 𝒵 y).length ∨
      ∀ h : 0 < N, extSet 𝒵 ((greedyParse 𝒵 y)[N - 1]'(by omega)) ≠ Finset.univ) :
    empiricalLossENNReal (transferPredictor 𝒵 hw hws q) ((greedyParse 𝒵 y).take N) ≠ ∞ ∧
      |empiricalLossReal (transferPredictor 𝒵 hw hws q) ((greedyParse 𝒵 y).take N) -
          empiricalLossReal q y| ≤
        predictorTransferConst 𝒵 w lq := by
  classical
  by_cases hNw : N ≤ w
  · exact predictor_transfer_prefix_short 𝒵 hw hws hlq hq y N hmN hNm hNw
  · have hwN : w < N := by omega
    have hlong := predictor_transfer_prefix_long_eq 𝒵 hw hws hlq hq y N hNm hlast hwN
    refine ⟨hlong.1, ?_⟩
    have hlq1 : lq ≤ 1 := lq_le_one_of_pmf_lb hq
    let L : ℝ := -Real.logb 2 lq
    have hL0 : 0 ≤ L := neg_logb_nonneg_of_pos_le_one hlq hlq1
    have hq_pos : ∀ c a, q c a ≠ 0 := fun c a h0 ↦ by
      have hle := hq c a
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      linarith
    have hq_term_mem : ∀ c a, 0 ≤ -Real.logb 2 (q c a).toReal ∧
        -Real.logb 2 (q c a).toReal ≤ L := fun c a ↦ by
      have hge : lq ≤ (q c a).toReal := by
        have := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hq c a)
        rwa [ENNReal.toReal_ofReal hlq.le] at this
      have hle : (q c a).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (q c) a)
      exact ⟨neg_logb_nonneg_of_pos_le_one (lt_of_lt_of_le hlq hge) hle,
        neg_logb_le_of_le hlq hge⟩
    have hws_tokW : w_s ≤ tokOffset (greedyParse 𝒵 y) w :=
      tokOffset_greedyParse_ge 𝒵 y hws le_rfl (by omega)
    let g_y (p : ℕ) : ℝ :=
      if hp : w_s ≤ p ∧ p < y.length then
        -Real.logb 2 (q (parseSufAt w_s y p) (y[p]'hp.2)).toReal
      else 0
    have hg_mem : ∀ p, w_s ≤ p → p < y.length → 0 ≤ g_y p ∧ g_y p ≤ L := fun p h1 h2 ↦ by
      have hcond : w_s ≤ p ∧ p < y.length := ⟨h1, h2⟩
      dsimp only [g_y]
      split_ifs
      exact hq_term_mem _ _
    rw [hlong.2, empiricalLossReal_source_eq_Ico hq_pos y]
    have h1 : tokOffset (greedyParse 𝒵 y) w ≤ tokOffset (greedyParse 𝒵 y) N :=
      tokOffset_mono (greedyParse 𝒵 y) hwN.le hNm
    have h2 : tokOffset (greedyParse 𝒵 y) N ≤ y.length :=
      tokOffset_le_greedyParse_length 𝒵 y
    have hsplit_q : ∑ p ∈ Finset.Ico w_s y.length, g_y p =
        (∑ p ∈ Finset.Ico w_s (tokOffset (greedyParse 𝒵 y) w), g_y p) +
        (∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) w)
          (tokOffset (greedyParse 𝒵 y) N), g_y p) +
        (∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) N) y.length, g_y p) := by
      rw [← Finset.sum_Ico_consecutive g_y (hws_tokW.trans h1) h2,
        ← Finset.sum_Ico_consecutive g_y hws_tokW h1]
    change |(_ + _) - ∑ p ∈ Finset.Ico w_s y.length, g_y p| ≤ _
    rw [hsplit_q]
    have hlen_w : tokOffset (greedyParse 𝒵 y) w - w_s ≤ w * maxTokenLen 𝒵 := by
      have : tokOffset (greedyParse 𝒵 y) w ≤ w * maxTokenLen 𝒵 := by
        calc tokOffset (greedyParse 𝒵 y) w = sourceSpan ((greedyParse 𝒵 y).take w) := by
                rw [← length_decodeTokens_take (greedyParse 𝒵 y) (by omega), sourceSpan_def]
          _ ≤ ((greedyParse 𝒵 y).take w).length * maxTokenLen 𝒵 :=
                sourceSpan_le_length_mul_maxTokenLen _
          _ ≤ w * maxTokenLen 𝒵 :=
                Nat.mul_le_mul_right _ (List.length_take_le w (greedyParse 𝒵 y))
      omega
    have hpref_bd : |∑ p ∈ Finset.Ico w_s (tokOffset (greedyParse 𝒵 y) w), g_y p| ≤
        ((w * maxTokenLen 𝒵 : ℕ) : ℝ) * L :=
      sum_Ico_bounded_le hL0 hlen_w fun p hp ↦
        hg_mem p (Finset.mem_Ico.mp hp).1
          ((Finset.mem_Ico.mp hp).2.trans_le (tokOffset_le_greedyParse_length 𝒵 y))
    have hdiff_le : y.length - tokOffset (greedyParse 𝒵 y) N ≤ maxTokenLen 𝒵 := by
      have hy_eq : tokOffset (greedyParse 𝒵 y) (greedyParse 𝒵 y).length = y.length := by
        rw [tokOffset_length, sourceSpan_def, decodeTokens_greedyParse]
      by_cases hNm' : N = (greedyParse 𝒵 y).length
      · rw [hNm', hy_eq, Nat.sub_self]; exact Nat.zero_le _
      · have hN_pred : N + 1 = (greedyParse 𝒵 y).length := by omega
        rw [← hy_eq, ← hN_pred, tokOffset_succ (greedyParse 𝒵 y) (by omega)]
        simpa [Nat.add_sub_cancel_left] using
          length_decodeToken_le_maxTokenLen ((greedyParse 𝒵 y)[N]'(by omega))
    have hsuf_bd : |∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) N) y.length, g_y p| ≤
        (maxTokenLen 𝒵 : ℝ) * L :=
      sum_Ico_bounded_le hL0 hdiff_le fun p hp ↦
        hg_mem p (hws_tokW.trans (h1.trans (Finset.mem_Ico.mp hp).1)) (Finset.mem_Ico.mp hp).2
    have htele_bd : |(-Real.logb 2 (parseStopAt 𝒵 w_s q y (N - 1)).toReal) -
        (-Real.logb 2 (parseStopAt 𝒵 w_s q y (w - 1)).toReal)| ≤ 2 * L := by
      have hbd : ∀ r, r < N →
          0 ≤ -Real.logb 2 (parseStopAt 𝒵 w_s q y r).toReal ∧
            -Real.logb 2 (parseStopAt 𝒵 w_s q y r).toReal ≤ L := fun r hr2 ↦ by
        have hb := parseStopAt_bounds 𝒵 w_s q hq y N r hr2 hNm hlast
        have hle := ENNReal.toReal_mono ENNReal.one_ne_top hb.2
        have hge := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hb.2) hb.1
        rw [ENNReal.toReal_one] at hle; rw [ENNReal.toReal_ofReal hlq.le] at hge
        exact ⟨neg_logb_nonneg_of_pos_le_one (lt_of_lt_of_le hlq hge) hle,
          neg_logb_le_of_le hlq hge⟩
      have hbd1 := hbd (N - 1) (by omega)
      have hbd0 := hbd (w - 1) (by omega)
      rw [abs_le]; constructor <;> linarith
    have halg : (∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) w)
            (tokOffset (greedyParse 𝒵 y) N), g_y p +
          (-Real.logb 2 (parseStopAt 𝒵 w_s q y (N - 1)).toReal -
            -Real.logb 2 (parseStopAt 𝒵 w_s q y (w - 1)).toReal)) -
        (∑ p ∈ Finset.Ico w_s (tokOffset (greedyParse 𝒵 y) w), g_y p +
          ∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) w)
            (tokOffset (greedyParse 𝒵 y) N), g_y p +
          ∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) N) y.length, g_y p) =
        (-Real.logb 2 (parseStopAt 𝒵 w_s q y (N - 1)).toReal -
          -Real.logb 2 (parseStopAt 𝒵 w_s q y (w - 1)).toReal) -
          (∑ p ∈ Finset.Ico w_s (tokOffset (greedyParse 𝒵 y) w), g_y p +
            ∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) N) y.length, g_y p) := by ring
    rw [halg]
    calc |(-Real.logb 2 (parseStopAt 𝒵 w_s q y (N - 1)).toReal -
          -Real.logb 2 (parseStopAt 𝒵 w_s q y (w - 1)).toReal) -
          (∑ p ∈ Finset.Ico w_s (tokOffset (greedyParse 𝒵 y) w), g_y p +
            ∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) N) y.length, g_y p)|
        ≤ |(-Real.logb 2 (parseStopAt 𝒵 w_s q y (N - 1)).toReal -
            -Real.logb 2 (parseStopAt 𝒵 w_s q y (w - 1)).toReal)| +
          |∑ p ∈ Finset.Ico w_s (tokOffset (greedyParse 𝒵 y) w), g_y p +
            ∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) N) y.length, g_y p| := abs_sub _ _
      _ ≤ 2 * L + (|∑ p ∈ Finset.Ico w_s (tokOffset (greedyParse 𝒵 y) w), g_y p| +
            |∑ p ∈ Finset.Ico (tokOffset (greedyParse 𝒵 y) N) y.length, g_y p|) :=
          add_le_add htele_bd (abs_add_le _ _)
      _ ≤ 2 * L + (((w * maxTokenLen 𝒵 : ℕ) : ℝ) * L + (maxTokenLen 𝒵 : ℝ) * L) :=
          add_le_add le_rfl (add_le_add hpref_bd hsuf_bd)
      _ = predictorTransferConst 𝒵 w lq := by
          rw [predictorTransferConst_def]; push_cast; ring

/-- **Sharp interior predictor transfer (`thm:predictor_transfer`, interior repair).**
For any `w ≥ 1`, `w_s ≤ worstCaseSpan 𝒵 w`, strictly positive `q`
(`∀ c a, ENNReal.ofReal lq ≤ q c a` with `0 < lq`), and every source sequence `y : List 𝒴`, the
transferred predictor `transferPredictor 𝒵 hw hws q` has finite empirical log-loss on the interior
token prefix `(greedyParse 𝒵 y).dropLast` matching `empiricalLossReal q y` within
`predictorTransferConst 𝒵 w lq`. -/
theorem predictor_transfer_interior [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hlq : 0 < lq)
    (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) (y : List 𝒴) :
    empiricalLossENNReal (transferPredictor 𝒵 hw hws q)
        (greedyParse 𝒵 y).dropLast ≠ ∞ ∧
      |empiricalLossReal (transferPredictor 𝒵 hw hws q)
          (greedyParse 𝒵 y).dropLast - empiricalLossReal q y| ≤
        predictorTransferConst 𝒵 w lq := by
  have hdrop : (greedyParse 𝒵 y).dropLast =
      (greedyParse 𝒵 y).take ((greedyParse 𝒵 y).length - 1) :=
    List.dropLast_eq_take
  rw [hdrop]
  refine predictor_transfer_prefix 𝒵 hw hws hlq hq y ((greedyParse 𝒵 y).length - 1)
    le_rfl (Nat.sub_le _ _) ?_
  by_cases h0 : (greedyParse 𝒵 y).length = 0
  · right; intro h; omega
  · left; omega

/-- **Sharp full-sequence predictor transfer under non-full terminal token
(`thm:predictor_transfer`, terminal boundary repair).** Whenever `greedyParse 𝒵 y = []` or its
terminal token `z_m` admits at least one non-extending source symbol (`extSet 𝒵 z_m ≠ Finset.univ`),
the transferred predictor has finite empirical log-loss on the full token sequence
`greedyParse 𝒵 y` within `predictorTransferConst 𝒵 w lq` of `empiricalLossReal q y`. -/
theorem predictor_transfer_of_nonfull_last [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} {lq : ℝ} (hlq : 0 < lq)
    (hq : ∀ c a, ENNReal.ofReal lq ≤ q c a) (y : List 𝒴)
    (hlast : greedyParse 𝒵 y = [] ∨
      ∃ h : greedyParse 𝒵 y ≠ [],
        extSet 𝒵 ((greedyParse 𝒵 y).getLast h) ≠ Finset.univ) :
    empiricalLossENNReal (transferPredictor 𝒵 hw hws q) (greedyParse 𝒵 y) ≠ ∞ ∧
      |empiricalLossReal (transferPredictor 𝒵 hw hws q) (greedyParse 𝒵 y) -
          empiricalLossReal q y| ≤
        predictorTransferConst 𝒵 w lq := by
  have htake : greedyParse 𝒵 y = (greedyParse 𝒵 y).take (greedyParse 𝒵 y).length :=
    (List.take_length).symm
  rw [htake]
  refine predictor_transfer_prefix 𝒵 hw hws hlq hq y (greedyParse 𝒵 y).length
    (Nat.sub_le _ _) le_rfl ?_
  right
  intro hpos
  rcases hlast with hnil | ⟨hne, hext⟩
  · simp [hnil] at hpos
  · simpa [List.getLast_eq_getElem] using hext

end FiniteSequenceRepairs

end Papers.arxiv_2605_13485
