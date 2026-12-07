module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Noel Teku, Ravi Tandon,
   "Speeding up Speculative Decoding via Sequential Approximate Verification", arXiv:2502.04557
   (v1), https://arxiv.org/abs/2502.04557v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04557.TokenDistribution

/-!
# Prefix-Level Sequential Approximate Verification Algorithms

Autoregressive prefix-level formalization of the *SPRINTER* sampling round over arbitrary token
vocabularies `X` and feature spaces `S`, connecting thresholded classifier decisions
`thresholdAccepts V τ (s(x, Prefix))`, single-call target-model fallback verification and
resampling, prefix-extension support invariants, and exact target-model next-token consistency
under `idealVerifier`.

## Main declarations

- `Papers.arxiv_2502_04557.targetFallbackPMF`, `bind_targetFallbackPMF_eq_speculativePMF`,
  `bind_targetFallbackPMF_eq_target`: target-model fallback verification/resampling step
  (`min(1, p(x)/q(x))` acceptance with `residualPMF p q` resampling) and its exact marginal `p`.
- `Papers.arxiv_2502_04557.sprinterThresholdStepPMF`,
  `sprinterThresholdStepPMF_idealVerifier`: single-position thresholded *SPRINTER* sampling step
  and exact recovery of `p` under `idealVerifier` for `τ ∈ (0, 1]`.
- `Papers.arxiv_2502_04557.sprinterRoundPMF`, `mem_support_sprinterRoundPMF`,
  `sprinterRoundPMF_of_forall_not_accepts`, `map_firstToken_sprinterRoundPMF_idealVerifier`:
  prefix-extending autoregressive *SPRINTER* round with sequential draft budget `K`, prefix and
  length invariants on all supported output sequences, single-step fallback reduction when all
  draft tokens are rejected, and exact target-distribution consistency `(Mp pref).map some` of the
  first generated token under `idealVerifier` for arbitrary `K : ℕ`.

## Source correspondence

In `EsFoMo_version.tex` (`arXiv:2502.04557v1`):
- Section 3, Algorithm 1 (`\label{alg:alg_short}`, lines 229–271): `sprinterThresholdStepPMF`,
  `sprinterThresholdStepPMF_idealVerifier`, `sprinterRoundPMF`.
- Appendix A.5, Algorithm 2 (`\label{sec:algorithm_hyper}`,
  lines 1008–1042): `targetFallbackPMF`, `bind_targetFallbackPMF_eq_speculativePMF`,
  `bind_targetFallbackPMF_eq_target`, `mem_support_sprinterRoundPMF`,
  `sprinterRoundPMF_of_forall_not_accepts`, `map_firstToken_sprinterRoundPMF_idealVerifier`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace Papers.arxiv_2502_04557

section PrefixAlgorithm
variable {X S : Type*}

/-- Target-model fallback verification and resampling law invoked once the verifier rejects draft
token `x`: accepts `x` with probability `min(1, p(x)/q(x))` and otherwise resamples a replacement
token from `residualPMF p q`. -/
def targetFallbackPMF (p q : PMF X) (x : X) : PMF X :=
  (bernoulliBoolPMF (targetAcceptProb p q x)
      (targetAcceptProb_nonneg p q x) (targetAcceptProb_le_one p q x)).bind fun tAcc ↦
    if tAcc then PMF.pure x else residualPMF p q

lemma targetFallbackPMF_def (p q : PMF X) (x : X) :
    targetFallbackPMF p q x =
      (bernoulliBoolPMF (targetAcceptProb p q x)
          (targetAcceptProb_nonneg p q x) (targetAcceptProb_le_one p q x)).bind fun tAcc ↦
        if tAcc then PMF.pure x else residualPMF p q := by rfl

/-- For an acceptable draft token `x ∈ q.support` (`q x ≤ p x`), `targetFallbackPMF p q x`
deterministically accepts `x` (`PMF.pure x`). -/
theorem targetFallbackPMF_of_acceptable {p q : PMF X} {x : X}
    (hx : x ∈ q.support) (hacc : IsAcceptableToken p q x) :
    targetFallbackPMF p q x = PMF.pure x := by
  ext y
  rw [targetFallbackPMF_def, PMF.bind_apply, tsum_bool]
  simp [targetAcceptProb_of_acceptable hx hacc]

/-- Conditional emitted-token marginal of `sprinterGivenDraftPMF` at `(η_FP, η_TP) = (0, 0)` equals
`targetFallbackPMF p q x`. -/
theorem map_snd_sprinterGivenDraftPMF_zero_zero (p q : PMF X) (x : X) :
    (sprinterGivenDraftPMF p q 0 0 le_rfl zero_le_one le_rfl zero_le_one x).map Prod.snd =
      targetFallbackPMF p q x := by
  have hv0 : verifierAcceptProb p q 0 0 x = 0 := by
    by_cases h : q x ≤ p x
    · exact verifierAcceptProb_of_acceptable h
    · exact verifierAcceptProb_of_rejected (not_le.mp h)
  have hfalse : ((residualPMF p q).map (fun t ↦ (false, t))).map Prod.snd = residualPMF p q := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  have hbern0 : ∀ f : Bool → PMF X,
      (bernoulliBoolPMF (verifierAcceptProb p q 0 0 x)
        (verifierAcceptProb_nonneg p q le_rfl le_rfl x)
        (verifierAcceptProb_le_one p q zero_le_one zero_le_one x)).bind f = f false := by
    intro f
    ext y
    rw [PMF.bind_apply, tsum_bool]
    simp [hv0]
  rw [sprinterGivenDraftPMF_def, targetFallbackPMF_def, PMF.map_bind, hbern0]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
  congr 1
  ext tAcc : 1
  cases tAcc
  · simpa using hfalse
  · simp [PMF.pure_map]

/-- Sampling a draft token `x ~ q` and running `targetFallbackPMF p q x` coincides with
`speculativePMF p q`. -/
theorem bind_targetFallbackPMF_eq_speculativePMF (p q : PMF X) :
    q.bind (targetFallbackPMF p q) = speculativePMF p q := by
  rw [speculativePMF_def, sprinterPMF_def, sprinterOutcomePMF_def, PMF.map_bind]
  congr 1
  ext x : 1
  exact (map_snd_sprinterGivenDraftPMF_zero_zero p q x).symm

/-- Sampling `x ~ q` and running `targetFallbackPMF p q x` exactly reproduces the target
distribution `p`. -/
@[simp]
theorem bind_targetFallbackPMF_eq_target (p q : PMF X) :
    q.bind (targetFallbackPMF p q) = p := by
  rw [bind_targetFallbackPMF_eq_speculativePMF, speculativePMF_eq]

/-- Single-position thresholded *SPRINTER* step given prefix `pref`: samples `x ~ q`, accepts `x`
immediately if `thresholdAccepts V tau (feat x pref)` holds, and otherwise runs
`targetFallbackPMF p q x`. -/
def sprinterThresholdStepPMF (p q : PMF X) (feat : X → List X → S) (V : S → ℝ) (tau : ℝ)
    (pref : List X) : PMF X := by
  classical
  exact q.bind fun x ↦
    if thresholdAccepts V tau (feat x pref) then PMF.pure x else targetFallbackPMF p q x

lemma sprinterThresholdStepPMF_def (p q : PMF X) (feat : X → List X → S) (V : S → ℝ) (tau : ℝ)
    (pref : List X) :
    sprinterThresholdStepPMF p q feat V tau pref =
      q.bind fun x ↦
        @ite (PMF X) (thresholdAccepts V tau (feat x pref)) (Classical.propDecidable _)
          (PMF.pure x) (targetFallbackPMF p q x) := by rfl

/-- When the score `V (feat x pref)` equals `idealVerifier p q x` and `0 < tau ≤ 1`,
`thresholdAccepts` coincides with `IsAcceptableToken p q x`. -/
theorem thresholdAccepts_idealVerifier_iff {p q : PMF X} {tau : ℝ}
    (htau₀ : 0 < tau) (htau₁ : tau ≤ 1) (x : X) :
    thresholdAccepts (idealVerifier p q) tau x ↔ IsAcceptableToken p q x := by
  by_cases h : q x ≤ p x
  · simp [h, htau₁]
  · have hlt : p x < q x := not_le.mp h
    simp [h, idealVerifier_of_rejected hlt, not_le.mpr htau₀]

/-- Under `idealVerifier` with any threshold `tau ∈ (0, 1]`, the single-position thresholded
*SPRINTER* step exactly reproduces the target distribution `p`. -/
theorem sprinterThresholdStepPMF_idealVerifier (p q : PMF X) (feat : X → List X → S) (V : S → ℝ)
    {tau : ℝ} (htau₀ : 0 < tau) (htau₁ : tau ≤ 1) (pref : List X)
    (hV : ∀ x : X, V (feat x pref) = idealVerifier p q x) :
    sprinterThresholdStepPMF p q feat V tau pref = p := by
  rw [sprinterThresholdStepPMF_def]
  nth_rw 2 [← bind_targetFallbackPMF_eq_target p q]
  rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  refine congrArg (q.bindOnSupport ·) (funext fun x ↦ funext fun hx ↦ ?_)
  have hiff : thresholdAccepts V tau (feat x pref) ↔ IsAcceptableToken p q x := by
    rw [thresholdAccepts_iff, hV x, ← thresholdAccepts_iff,
      thresholdAccepts_idealVerifier_iff htau₀ htau₁]
  split_ifs with hacc
  · exact (targetFallbackPMF_of_acceptable hx (hiff.mp hacc)).symm
  · rfl

/-- Prefix-extending autoregressive *SPRINTER* round with sequential draft budget `K`:
repeatedly samples a draft token `x ~ Mq pref` and appends `x` while
`thresholdAccepts V tau (feat x pref)` holds (up to `K` consecutive verifier acceptances), and upon
the first verifier rejection (or budget exhaustion) invokes `Mp` once via `targetFallbackPMF` to
append the verified/resampled final token `t`. -/
def sprinterRoundPMF (Mp Mq : List X → PMF X) (feat : X → List X → S) (V : S → ℝ) (tau : ℝ) :
    ℕ → List X → PMF (List X)
  | 0, pref =>
      (Mq pref).bind fun x ↦
        (targetFallbackPMF (Mp pref) (Mq pref) x).map (fun t ↦ pref ++ [t])
  | K + 1, pref => by
      classical
      exact (Mq pref).bind fun x ↦
        if thresholdAccepts V tau (feat x pref) then
          sprinterRoundPMF Mp Mq feat V tau K (pref ++ [x])
        else
          (targetFallbackPMF (Mp pref) (Mq pref) x).map (fun t ↦ pref ++ [t])

@[simp]
lemma sprinterRoundPMF_zero (Mp Mq : List X → PMF X) (feat : X → List X → S) (V : S → ℝ)
    (tau : ℝ) (pref : List X) :
    sprinterRoundPMF Mp Mq feat V tau 0 pref =
      (Mq pref).bind fun x ↦
        (targetFallbackPMF (Mp pref) (Mq pref) x).map (fun t ↦ pref ++ [t]) := by rfl

lemma sprinterRoundPMF_succ (Mp Mq : List X → PMF X) (feat : X → List X → S) (V : S → ℝ)
    (tau : ℝ) (K : ℕ) (pref : List X) :
    sprinterRoundPMF Mp Mq feat V tau (K + 1) pref =
      (Mq pref).bind fun x ↦
        @ite (PMF (List X)) (thresholdAccepts V tau (feat x pref)) (Classical.propDecidable _)
          (sprinterRoundPMF Mp Mq feat V tau K (pref ++ [x]))
          ((targetFallbackPMF (Mp pref) (Mq pref) x).map (fun t ↦ pref ++ [t])) := by rfl

/-- Every output sequence in the support of `sprinterRoundPMF Mp Mq feat V tau K pref` extends
`pref` as a prefix and appends between `1` and `K + 1` generated tokens. -/
theorem mem_support_sprinterRoundPMF (Mp Mq : List X → PMF X) (feat : X → List X → S)
    (V : S → ℝ) (tau : ℝ) (K : ℕ) (pref out : List X)
    (hout : out ∈ (sprinterRoundPMF Mp Mq feat V tau K pref).support) :
    pref <+: out ∧ pref.length + 1 ≤ out.length ∧ out.length ≤ pref.length + K + 1 := by
  induction K generalizing pref with
  | zero =>
    rw [sprinterRoundPMF_zero, PMF.mem_support_bind_iff] at hout
    obtain ⟨x, _, ht⟩ := hout
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨t, _, rfl⟩ := ht
    exact ⟨List.prefix_append pref [t], by simp, by simp⟩
  | succ n ih =>
    rw [sprinterRoundPMF_succ, PMF.mem_support_bind_iff] at hout
    obtain ⟨x, _, hbranch⟩ := hout
    split_ifs at hbranch with hacc
    · obtain ⟨hpref, hlo, hhi⟩ := ih (pref ++ [x]) hbranch
      refine ⟨(List.prefix_append pref [x]).trans hpref, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hlo
        omega
      · simp only [List.length_append, List.length_singleton] at hhi
        omega
    · rw [PMF.mem_support_map_iff] at hbranch
      obtain ⟨t, _, rfl⟩ := hbranch
      exact ⟨List.prefix_append pref [t], by simp, by simp⟩

/-- When the verifier rejects every candidate draft token at prefix `pref`, `sprinterRoundPMF`
reduces immediately to a single target-verified Speculative Decoding step appending
`t ~ Mp pref`. -/
theorem sprinterRoundPMF_of_forall_not_accepts (Mp Mq : List X → PMF X) (feat : X → List X → S)
    (V : S → ℝ) (tau : ℝ) (K : ℕ) (pref : List X)
    (hrej : ∀ x : X, ¬ thresholdAccepts V tau (feat x pref)) :
    sprinterRoundPMF Mp Mq feat V tau K pref =
      (Mp pref).map (fun t ↦ pref ++ [t]) := by
  cases K with
  | zero =>
    rw [sprinterRoundPMF_zero, ← PMF.map_bind, bind_targetFallbackPMF_eq_target]
  | succ n =>
    have hfun : (fun x : X ↦
        @ite (PMF (List X)) (thresholdAccepts V tau (feat x pref)) (Classical.propDecidable _)
          (sprinterRoundPMF Mp Mq feat V tau n (pref ++ [x]))
          ((targetFallbackPMF (Mp pref) (Mq pref) x).map (fun t ↦ pref ++ [t]))) =
        fun x : X ↦ (targetFallbackPMF (Mp pref) (Mq pref) x).map (fun t ↦ pref ++ [t]) := by
      ext x : 1
      have hx := hrej x
      simp_all
    rw [sprinterRoundPMF_succ, hfun, ← PMF.map_bind, bind_targetFallbackPMF_eq_target]

/-- First token appended after `pref` in an extended sequence `out`. -/
def firstGeneratedToken (pref out : List X) : Option X :=
  (out.drop pref.length).head?

@[simp]
lemma firstGeneratedToken_append_cons (pref : List X) (x : X) (rest : List X) :
    firstGeneratedToken pref (pref ++ x :: rest) = some x := by
  simp [firstGeneratedToken]

private lemma firstGeneratedToken_comp_append_singleton (pref : List X) :
    firstGeneratedToken pref ∘ (fun t : X ↦ pref ++ [t]) = some :=
  funext fun t ↦ firstGeneratedToken_append_cons pref t []

/-- Under an ideal verifier (`V (feat x pref) = idealVerifier (Mp pref) (Mq pref) x` with
`0 < tau ≤ 1`), for **every** sequential draft budget `K : ℕ` and **every** pair of autoregressive
models `Mp, Mq`, the first token generated after `pref` by `sprinterRoundPMF` has exact target law
`(Mp pref).map some`. -/
theorem map_firstToken_sprinterRoundPMF_idealVerifier
    (Mp Mq : List X → PMF X) (feat : X → List X → S) (V : S → ℝ) {tau : ℝ}
    (htau₀ : 0 < tau) (htau₁ : tau ≤ 1) (K : ℕ) (pref : List X)
    (hV : ∀ x : X, V (feat x pref) = idealVerifier (Mp pref) (Mq pref) x) :
    (sprinterRoundPMF Mp Mq feat V tau K pref).map (firstGeneratedToken pref) =
      (Mp pref).map some := by
  cases K with
  | zero =>
    rw [sprinterRoundPMF_zero, PMF.map_bind]
    simp_rw [PMF.map_comp, firstGeneratedToken_comp_append_singleton]
    rw [← PMF.map_bind, bind_targetFallbackPMF_eq_target]
  | succ n =>
    have hbranch : ∀ x ∈ (Mq pref).support,
        ((@ite (PMF (List X)) (thresholdAccepts V tau (feat x pref)) (Classical.propDecidable _)
          (sprinterRoundPMF Mp Mq feat V tau n (pref ++ [x]))
          ((targetFallbackPMF (Mp pref) (Mq pref) x).map (fun t ↦ pref ++ [t]))).map
            (firstGeneratedToken pref)) =
          (targetFallbackPMF (Mp pref) (Mq pref) x).map some := by
      intro x hx
      have hiff :
          thresholdAccepts V tau (feat x pref) ↔ IsAcceptableToken (Mp pref) (Mq pref) x := by
        rw [thresholdAccepts_iff, hV x, ← thresholdAccepts_iff,
          thresholdAccepts_idealVerifier_iff htau₀ htau₁]
      split_ifs with hacc
      · rw [targetFallbackPMF_of_acceptable hx (hiff.mp hacc), PMF.pure_map]
        set sub := sprinterRoundPMF Mp Mq feat V tau n (pref ++ [x])
        have hconst : ∀ out ∈ sub.support, firstGeneratedToken pref out = some x := by
          intro out hout
          obtain ⟨hpref, _, _⟩ := mem_support_sprinterRoundPMF Mp Mq feat V tau n (pref ++ [x])
            out hout
          obtain ⟨rest, rfl⟩ := hpref
          simp [List.append_assoc]
        ext opt
        rw [PMF.map_apply, PMF.pure_apply]
        calc
          (∑' out : List X, @ite ℝ≥0∞ (opt = firstGeneratedToken pref out)
              (Classical.propDecidable _) (sub out) 0)
            = ∑' out : List X, @ite ℝ≥0∞ (opt = some x)
                (Classical.propDecidable _) (sub out) 0 := by
              refine tsum_congr fun out ↦ ?_
              by_cases hm : out ∈ sub.support
              · have hc := hconst out hm
                split_ifs <;> simp_all
              · have hz : sub out = 0 := not_not.mp ((sub.mem_support_iff out).not.mp hm)
                rw [hz]
                split_ifs <;> rfl
          _ = @ite ℝ≥0∞ (opt = some x) (Classical.propDecidable _) 1 0 := by
              split_ifs with hopt
              · exact sub.tsum_coe
              · exact tsum_zero
      · rw [PMF.map_comp, firstGeneratedToken_comp_append_singleton]
    rw [sprinterRoundPMF_succ, PMF.map_bind]
    nth_rw 2 [← bind_targetFallbackPMF_eq_target (Mp pref) (Mq pref)]
    rw [PMF.map_bind, ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    exact congrArg ((Mq pref).bindOnSupport ·) (funext fun x ↦ funext fun hx ↦ hbranch x hx)

end PrefixAlgorithm

end Papers.arxiv_2502_04557
