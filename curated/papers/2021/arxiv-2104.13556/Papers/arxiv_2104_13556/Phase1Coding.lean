module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, "Topological Content
   Delivery with Feedback and Random Receiver Cache", arXiv:2104.13556 (v1),
   https://arxiv.org/abs/2104.13556, DOI: https://doi.org/10.1109/JSAIT.2021.3126209. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13556.Phase1Helpers
public import Papers.arxiv_2104_13556.AchievabilityGeometry

/-!
# Three-Stage Block Code Combinator, Phase-1 Codec, and Asymptotic Error-Decay Helpers

Shared operational coding infrastructure for the Section V three-phase achievability schemes of
Alireza Vahid, *Topological Content Delivery with Feedback and Random Receiver Cache*
(`arXiv:2104.13556v1`), proved under standard Lean axioms:
- `ThreeStageCode`: general three-stage `DelayedCSITBlockCode (n₁ + n₂ + n₃) m` combinator
  (`stage1Emb`, `stage2Emb`, `stage3Emb`, `stage1RxTrajectory`, `stage2RxTrajectory`,
  `stage3RxTrajectory`, `threeStageCode`, `decodedMsg_threeStageCode`,
  `decodingErrorProb_threeStageCode_le`).
- `Phase1Codec`: uncoded Phase-1 encoder (`phase1UncachedVec`, `phase1CachedList`, `phase1Encode`),
  receiver-side bit extractors (`rxPhase1StateBits`, `rxPhase1CachedList`), exact Topology $A/B/C$
  and cache extraction lemmas, $\mathbb{F}_2$ XOR list cancellation, and exact Phase-1 and
  full-message reconstruction (`reconstructPhase1Vec`, `reconstructFullMsg`).
- `AsymptoticDecay`: Chebyshev $O(m^{-1/3})$ and exponential $2^k / 2^c$ convergence wrappers for
  $O(m^{2/3})$ rate margins.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set Real

namespace Papers.arxiv_2104_13556

/-! ### Section 1: Three-stage `DelayedCSITBlockCode` combinator -/

section ThreeStageCode

variable (n₁ n₂ n₃ : ℕ) {m : Fin 2 → ℕ}
  (enc₁ : ∀ (i : Fin 2) (t : Fin n₁),
    (Fin (m i) → ZMod 2) → (Fin (m i) → ZMod 2) → (Fin t.val → ChannelState) → ZMod 2)
  (enc₂ : ∀ (i : Fin 2) (t : Fin n₂),
    (Fin (m i) → ZMod 2) → (Fin (m i) → ZMod 2) →
    (Fin n₁ → ChannelState) → (Fin t.val → ChannelState) → ZMod 2)
  (enc₃ : ∀ (i : Fin 2) (t : Fin n₃),
    (Fin (m i) → ZMod 2) → (Fin (m i) → ZMod 2) →
    (Fin n₁ → ChannelState) → (Fin n₂ → ChannelState) →
    (Fin t.val → ChannelState) → ZMod 2)
  (dec : ∀ i : Fin 2,
    (Fin n₁ → ZMod 2) → (Fin n₂ → ZMod 2) → (Fin n₃ → ZMod 2) →
    (Fin n₁ → ChannelState) → (Fin n₂ → ChannelState) → (Fin n₃ → ChannelState) →
    (Fin (m (otherUser i)) → Option (ZMod 2)) → (Fin (m i) → ZMod 2) →
    (Fin (m i) → ZMod 2))

/-- Embedding of Stage 1 time slots `Fin n₁` into `Fin (n₁ + n₂ + n₃)`. -/
def stage1Emb : Fin n₁ ↪ Fin (n₁ + n₂ + n₃) where
  toFun t := ⟨t.val, by omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

lemma stage1Emb_def :
    stage1Emb n₁ n₂ n₃ = ⟨fun t ↦ ⟨t.val, by omega⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by rfl
@[simp, grind =] lemma val_stage1Emb (t : Fin n₁) : (stage1Emb n₁ n₂ n₃ t).val = t.val := by rfl

/-- Embedding of Stage 2 time slots `Fin n₂` into `Fin (n₁ + n₂ + n₃)`. -/
def stage2Emb : Fin n₂ ↪ Fin (n₁ + n₂ + n₃) where
  toFun t := ⟨n₁ + t.val, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

lemma stage2Emb_def :
    stage2Emb n₁ n₂ n₃ = ⟨fun t ↦ ⟨n₁ + t.val, by omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ := by rfl
@[simp, grind =] lemma val_stage2Emb (t : Fin n₂) :
    (stage2Emb n₁ n₂ n₃ t).val = n₁ + t.val := by rfl

/-- Embedding of Stage 3 time slots `Fin n₃` into `Fin (n₁ + n₂ + n₃)`. -/
def stage3Emb : Fin n₃ ↪ Fin (n₁ + n₂ + n₃) where
  toFun t := ⟨n₁ + n₂ + t.val, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

lemma stage3Emb_def :
    stage3Emb n₁ n₂ n₃ = ⟨fun t ↦ ⟨n₁ + n₂ + t.val, by omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ := by rfl
@[simp, grind =] lemma val_stage3Emb (t : Fin n₃) :
    (stage3Emb n₁ n₂ n₃ t).val = n₁ + n₂ + t.val := by rfl

/-- Stage-1 received signal trajectory induced by a strictly causal Stage-1 encoder `enc₁`. -/
def stage1RxTrajectory (W E : ∀ i, Fin (m i) → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (i : Fin 2) (t : Fin n₁) : ZMod 2 :=
  receivedSignal (G₁ t) (fun j ↦ enc₁ j t (W j) (E j) (causalPrefix G₁ t)) i

lemma stage1RxTrajectory_def (W E : ∀ i, Fin (m i) → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (i : Fin 2) :
    stage1RxTrajectory n₁ enc₁ W E G₁ i =
      fun t ↦ receivedSignal (G₁ t) (fun j ↦ enc₁ j t (W j) (E j) (causalPrefix G₁ t)) i := by rfl
@[simp, grind =] lemma stage1RxTrajectory_apply (W E : ∀ i, Fin (m i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (i : Fin 2) (t : Fin n₁) :
    stage1RxTrajectory n₁ enc₁ W E G₁ i t =
      receivedSignal (G₁ t) (fun j ↦ enc₁ j t (W j) (E j) (causalPrefix G₁ t)) i := by rfl

/-- Pointwise congruence for `stage1RxTrajectory`. -/
theorem stage1RxTrajectory_congr
    {enc₁' : ∀ (i : Fin 2) (t : Fin n₁),
      (Fin (m i) → ZMod 2) → (Fin (m i) → ZMod 2) → (Fin t.val → ChannelState) → ZMod 2}
    {W E : ∀ i, Fin (m i) → ZMod 2} {G₁ : Fin n₁ → ChannelState} {i : Fin 2}
    (h : ∀ j t, enc₁ j t (W j) (E j) (causalPrefix G₁ t) =
      enc₁' j t (W j) (E j) (causalPrefix G₁ t)) :
    stage1RxTrajectory n₁ enc₁ W E G₁ i = stage1RxTrajectory n₁ enc₁' W E G₁ i :=
  funext fun t ↦ by
    rw [stage1RxTrajectory_apply, stage1RxTrajectory_apply]
    congr 1; funext j; exact h j t

/-- Stage-2 received signal trajectory induced by a strictly causal Stage-2 encoder `enc₂`
with access to the completed Stage-1 channel history `G₁`. -/
def stage2RxTrajectory (W E : ∀ i, Fin (m i) → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (G₂ : Fin n₂ → ChannelState) (i : Fin 2) (t : Fin n₂) : ZMod 2 :=
  receivedSignal (G₂ t) (fun j ↦ enc₂ j t (W j) (E j) G₁ (causalPrefix G₂ t)) i

lemma stage2RxTrajectory_def (W E : ∀ i, Fin (m i) → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (G₂ : Fin n₂ → ChannelState) (i : Fin 2) :
    stage2RxTrajectory n₁ n₂ enc₂ W E G₁ G₂ i =
      fun t ↦ receivedSignal (G₂ t) (fun j ↦ enc₂ j t (W j) (E j) G₁ (causalPrefix G₂ t)) i := by
  rfl
@[simp, grind =] lemma stage2RxTrajectory_apply (W E : ∀ i, Fin (m i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (G₂ : Fin n₂ → ChannelState) (i : Fin 2) (t : Fin n₂) :
    stage2RxTrajectory n₁ n₂ enc₂ W E G₁ G₂ i t =
      receivedSignal (G₂ t) (fun j ↦ enc₂ j t (W j) (E j) G₁ (causalPrefix G₂ t)) i := by rfl

/-- Stage-3 received signal trajectory induced by a strictly causal Stage-3 encoder `enc₃`
with access to the completed Stage-1 and Stage-2 channel histories `G₁` and `G₂`. -/
def stage3RxTrajectory (W E : ∀ i, Fin (m i) → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (G₂ : Fin n₂ → ChannelState) (G₃ : Fin n₃ → ChannelState) (i : Fin 2) (t : Fin n₃) : ZMod 2 :=
  receivedSignal (G₃ t) (fun j ↦ enc₃ j t (W j) (E j) G₁ G₂ (causalPrefix G₃ t)) i

lemma stage3RxTrajectory_def (W E : ∀ i, Fin (m i) → ZMod 2) (G₁ : Fin n₁ → ChannelState)
    (G₂ : Fin n₂ → ChannelState) (G₃ : Fin n₃ → ChannelState) (i : Fin 2) :
    stage3RxTrajectory n₁ n₂ n₃ enc₃ W E G₁ G₂ G₃ i =
      fun t ↦
        receivedSignal (G₃ t) (fun j ↦ enc₃ j t (W j) (E j) G₁ G₂ (causalPrefix G₃ t)) i := by rfl
@[simp, grind =] lemma stage3RxTrajectory_apply (W E : ∀ i, Fin (m i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (G₂ : Fin n₂ → ChannelState) (G₃ : Fin n₃ → ChannelState)
    (i : Fin 2) (t : Fin n₃) :
    stage3RxTrajectory n₁ n₂ n₃ enc₃ W E G₁ G₂ G₃ i t =
      receivedSignal (G₃ t) (fun j ↦ enc₃ j t (W j) (E j) G₁ G₂ (causalPrefix G₃ t)) i := by rfl

/-- Assembles three strictly causal stage encoders `(enc₁, enc₂, enc₃)` of blocklengths
`n₁, n₂, n₃` and a joint stage decoder `dec` into a `DelayedCSITBlockCode (n₁ + n₂ + n₃) m`. -/
def threeStageCode : DelayedCSITBlockCode (n₁ + n₂ + n₃) m where
  encode i t w e hist :=
    if h₁ : t.val < n₁ then
      enc₁ i ⟨t.val, h₁⟩ w e hist
    else if h₂ : t.val < n₁ + n₂ then
      let t₂ : Fin n₂ := ⟨t.val - n₁, by omega⟩
      let G₁ : Fin n₁ → ChannelState := fun s ↦ hist (Fin.castLE (by omega) s)
      let hist₂ : Fin t₂.val → ChannelState :=
        fun s ↦ hist ⟨n₁ + s.val, by have hs := s.isLt; dsimp only [t₂] at hs; omega⟩
      enc₂ i t₂ w e G₁ hist₂
    else
      let t₃ : Fin n₃ := ⟨t.val - (n₁ + n₂), by omega⟩
      let G₁ : Fin n₁ → ChannelState := fun s ↦ hist (Fin.castLE (by omega) s)
      let G₂ : Fin n₂ → ChannelState := fun s ↦ hist ⟨n₁ + s.val, by omega⟩
      let hist₃ : Fin t₃.val → ChannelState :=
        fun s ↦ hist ⟨n₁ + n₂ + s.val, by have hs := s.isLt; dsimp only [t₃] at hs; omega⟩
      enc₃ i t₃ w e G₁ G₂ hist₃
  decode i y G cache e :=
    dec i
      (y ∘ stage1Emb n₁ n₂ n₃) (y ∘ stage2Emb n₁ n₂ n₃) (y ∘ stage3Emb n₁ n₂ n₃)
      (G ∘ stage1Emb n₁ n₂ n₃) (G ∘ stage2Emb n₁ n₂ n₃) (G ∘ stage3Emb n₁ n₂ n₃)
      cache e

private lemma apply_fin_hist_congr {n : ℕ} {α : Type*}
    (f : ∀ t : Fin n, (Fin t.val → ChannelState) → α)
    {t₁ t₂ : Fin n} (ht : t₁ = t₂)
    {h₁ : Fin t₁.val → ChannelState} {h₂ : Fin t₂.val → ChannelState}
    (hh : ∀ (k : ℕ) (hk₁ : k < t₁.val) (hk₂ : k < t₂.val), h₁ ⟨k, hk₁⟩ = h₂ ⟨k, hk₂⟩) :
    f t₁ h₁ = f t₂ h₂ := by
  subst ht; congr 1; funext s; exact hh s.val s.isLt s.isLt

private lemma rxTrajectory_threeStageCode_comp_stage1
    (ω : CodeSample (n₁ + n₂ + n₃) m) (i : Fin 2) :
    (threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).rxTrajectory ω i ∘ stage1Emb n₁ n₂ n₃ =
      stage1RxTrajectory n₁ enc₁ ω.1 ω.2.1 (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) i := by
  funext t
  rw [Function.comp_apply, DelayedCSITBlockCode.rxTrajectory_def]; dsimp only
  rw [DelayedCSITBlockCode.rxSignal_def, stage1RxTrajectory_apply]; congr 1; funext j
  rw [DelayedCSITBlockCode.txSignal_def]; dsimp only [threeStageCode]
  simp only [val_stage1Emb, t.isLt, ↓reduceDIte]
  refine apply_fin_hist_congr (fun t' h ↦ enc₁ j t' (ω.1 j) (ω.2.1 j) h) (Fin.ext rfl)
    fun _ _ _ ↦ by rw [causalPrefix_def, causalPrefix_def]; rfl

private lemma rxTrajectory_threeStageCode_comp_stage2
    (ω : CodeSample (n₁ + n₂ + n₃) m) (i : Fin 2) :
    (threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).rxTrajectory ω i ∘ stage2Emb n₁ n₂ n₃ =
      stage2RxTrajectory n₁ n₂ enc₂ ω.1 ω.2.1
        (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) i := by
  funext t
  rw [Function.comp_apply, DelayedCSITBlockCode.rxTrajectory_def]; dsimp only
  rw [DelayedCSITBlockCode.rxSignal_def, stage2RxTrajectory_apply]; congr 1; funext j
  rw [DelayedCSITBlockCode.txSignal_def]; dsimp only [threeStageCode]
  have h1 : ¬ (stage2Emb n₁ n₂ n₃ t).val < n₁ := by simp
  have h2 : (stage2Emb n₁ n₂ n₃ t).val < n₁ + n₂ := by simp [t.isLt]
  simp only [h1, h2, ↓reduceDIte]
  have hG1 : (fun s : Fin n₁ ↦
      causalPrefix ω.2.2 (stage2Emb n₁ n₂ n₃ t) (Fin.castLE (by omega) s)) =
      ω.2.2 ∘ stage1Emb n₁ n₂ n₃ := funext fun _ ↦ by rw [causalPrefix_def]; rfl
  rw [hG1]
  refine apply_fin_hist_congr (fun t' h ↦ enc₂ j t' (ω.1 j) (ω.2.1 j) _ h) (Fin.ext (by simp))
    fun _ _ _ ↦ by rw [causalPrefix_def, causalPrefix_def]; rfl

private lemma rxTrajectory_threeStageCode_comp_stage3
    (ω : CodeSample (n₁ + n₂ + n₃) m) (i : Fin 2) :
    (threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).rxTrajectory ω i ∘ stage3Emb n₁ n₂ n₃ =
      stage3RxTrajectory n₁ n₂ n₃ enc₃ ω.1 ω.2.1
        (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) (ω.2.2 ∘ stage2Emb n₁ n₂ n₃)
        (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) i := by
  funext t
  rw [Function.comp_apply, DelayedCSITBlockCode.rxTrajectory_def]; dsimp only
  rw [DelayedCSITBlockCode.rxSignal_def, stage3RxTrajectory_apply]; congr 1; funext j
  rw [DelayedCSITBlockCode.txSignal_def]; dsimp only [threeStageCode]
  have h1 : ¬ (stage3Emb n₁ n₂ n₃ t).val < n₁ := by simp; omega
  have h2 : ¬ (stage3Emb n₁ n₂ n₃ t).val < n₁ + n₂ := by simp
  simp only [h1, h2, ↓reduceDIte]
  have hG1 : (fun s : Fin n₁ ↦
      causalPrefix ω.2.2 (stage3Emb n₁ n₂ n₃ t) (Fin.castLE (by omega) s)) =
      ω.2.2 ∘ stage1Emb n₁ n₂ n₃ := funext fun _ ↦ by rw [causalPrefix_def]; rfl
  have hG2 : (fun s : Fin n₂ ↦
      causalPrefix ω.2.2 (stage3Emb n₁ n₂ n₃ t) ⟨n₁ + s.val, by omega⟩) =
      ω.2.2 ∘ stage2Emb n₁ n₂ n₃ := funext fun _ ↦ by rw [causalPrefix_def]; rfl
  rw [hG1, hG2]
  refine apply_fin_hist_congr (fun t' h ↦ enc₃ j t' (ω.1 j) (ω.2.1 j) _ _ h) (Fin.ext (by simp))
    fun _ _ _ ↦ by rw [causalPrefix_def, causalPrefix_def]; rfl

/-- Decoded message formula for `threeStageCode` in terms of the three stage received trajectories
and channel slices. -/
theorem decodedMsg_threeStageCode (ω : CodeSample (n₁ + n₂ + n₃) m) (i : Fin 2) :
    (threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).decodedMsg ω i =
      dec i
        (stage1RxTrajectory n₁ enc₁ ω.1 ω.2.1 (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) i)
        (stage2RxTrajectory n₁ n₂ enc₂ ω.1 ω.2.1
          (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) i)
        (stage3RxTrajectory n₁ n₂ n₃ enc₃ ω.1 ω.2.1
          (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) (ω.2.2 ∘ stage2Emb n₁ n₂ n₃)
          (ω.2.2 ∘ stage3Emb n₁ n₂ n₃) i)
        (ω.2.2 ∘ stage1Emb n₁ n₂ n₃)
        (ω.2.2 ∘ stage2Emb n₁ n₂ n₃)
        (ω.2.2 ∘ stage3Emb n₁ n₂ n₃)
        (cacheSideInfo ω (otherUser i)) (ω.2.1 i) := by
  rw [DelayedCSITBlockCode.decodedMsg_def]
  change dec i
      ((threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).rxTrajectory ω i ∘ stage1Emb n₁ n₂ n₃)
      ((threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).rxTrajectory ω i ∘ stage2Emb n₁ n₂ n₃)
      ((threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).rxTrajectory ω i ∘ stage3Emb n₁ n₂ n₃)
      (ω.2.2 ∘ stage1Emb n₁ n₂ n₃) (ω.2.2 ∘ stage2Emb n₁ n₂ n₃) (ω.2.2 ∘ stage3Emb n₁ n₂ n₃)
      (cacheSideInfo ω (otherUser i)) (ω.2.1 i) = _
  rw [rxTrajectory_threeStageCode_comp_stage1, rxTrajectory_threeStageCode_comp_stage2,
    rxTrajectory_threeStageCode_comp_stage3]

/-- Three-event union bound for the decoding error probability of `threeStageCode`. -/
theorem decodingErrorProb_threeStageCode_le
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (i : Fin 2) (Bad₁ Bad₂ Bad₃ : CodeSample (n₁ + n₂ + n₃) m → Prop)
    [DecidablePred Bad₁] [DecidablePred Bad₂] [DecidablePred Bad₃]
    (hBad : ∀ ω, (threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).decodedMsg ω i ≠ ω.1 i →
      Bad₁ ω ∨ Bad₂ ω ∨ Bad₃ ω) :
    (threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).decodingErrorProb P_G ε hε0 hε1 i ≤
      (∑ ω with Bad₁ ω, (codeJointPMF P_G ε hε0 hε1 (n₁ + n₂ + n₃) m ω).toReal) +
      (∑ ω with Bad₂ ω, (codeJointPMF P_G ε hε0 hε1 (n₁ + n₂ + n₃) m ω).toReal) +
      (∑ ω with Bad₃ ω, (codeJointPMF P_G ε hε0 hε1 (n₁ + n₂ + n₃) m ω).toReal) := by
  rw [DelayedCSITBlockCode.decodingErrorProb_def]
  have hsub :
      (∑ ω : CodeSample (n₁ + n₂ + n₃) m with
          (threeStageCode n₁ n₂ n₃ enc₁ enc₂ enc₃ dec).decodedMsg ω i ≠ ω.1 i,
        (codeJointPMF P_G ε hε0 hε1 (n₁ + n₂ + n₃) m ω).toReal) ≤
      (∑ ω : CodeSample (n₁ + n₂ + n₃) m with Bad₁ ω ∨ (Bad₂ ω ∨ Bad₃ ω),
        (codeJointPMF P_G ε hε0 hε1 (n₁ + n₂ + n₃) m ω).toReal) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω hω ↦ Finset.mem_filter.2 ⟨Finset.mem_univ ω, hBad ω (Finset.mem_filter.1 hω).2⟩)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have h123 := codeJointPMF_prob_filter_le_add P_G ε hε0 hε1 (n₁ + n₂ + n₃) m
    Bad₁ (fun ω ↦ Bad₂ ω ∨ Bad₃ ω)
  have h23 := codeJointPMF_prob_filter_le_add P_G ε hε0 hε1 (n₁ + n₂ + n₃) m Bad₂ Bad₃
  linarith

end ThreeStageCode

/-! ### Section 2: Uncoded Phase-1 encoder, receiver extractors, and exact reconstruction -/

section Phase1Codec

/-- Zero-padded length-`k₁` vector of uncached message bits extracted from `(w, e)`. -/
def phase1UncachedVec {m_i : ℕ} (w e : Fin m_i → ZMod 2) (k₁ : ℕ) : Fin k₁ → ZMod 2 :=
  getBitD ((uncachedIndices e).map w) k₁

lemma phase1UncachedVec_def {m_i : ℕ} (w e : Fin m_i → ZMod 2) (k₁ : ℕ) :
    phase1UncachedVec w e k₁ = getBitD ((uncachedIndices e).map w) k₁ := by rfl
@[simp, grind =] lemma phase1UncachedVec_apply {m_i : ℕ} (w e : Fin m_i → ZMod 2) (k₁ : ℕ)
    (j : Fin k₁) : phase1UncachedVec w e k₁ j = ((uncachedIndices e).map w).getD j.val 0 := by
  rw [phase1UncachedVec_def, getBitD_apply]

/-- Taking the first `(uncachedIndices e).length` entries of `List.ofFn (phase1UncachedVec w e k₁)`
recovers `(uncachedIndices e).map w` whenever `(uncachedIndices e).length ≤ k₁`. -/
theorem take_ofFn_phase1UncachedVec {m_i : ℕ} (w e : Fin m_i → ZMod 2) {k₁ : ℕ}
    (hk : (uncachedIndices e).length ≤ k₁) :
    (List.ofFn (phase1UncachedVec w e k₁)).take (uncachedIndices e).length =
      (uncachedIndices e).map w := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hk]) fun j _ hj₂ ↦ ?_
  rw [List.length_map] at hj₂
  rw [List.getElem_take, List.getElem_ofFn, phase1UncachedVec_apply]
  have hlt : j < ((uncachedIndices e).map w).length := by simpa using hj₂
  simp [List.getElem?_eq_getElem hlt]

/-- Ordered list of cached message bits `(cachedIndices e).map w`. -/
def phase1CachedList {m_i : ℕ} (w e : Fin m_i → ZMod 2) : List (ZMod 2) :=
  (cachedIndices e).map w

lemma phase1CachedList_def {m_i : ℕ} (w e : Fin m_i → ZMod 2) :
    phase1CachedList w e = (cachedIndices e).map w := by rfl
@[simp, grind =] lemma length_phase1CachedList {m_i : ℕ} (w e : Fin m_i → ZMod 2) :
    (phase1CachedList w e).length = (cachedIndices e).length := by
  rw [phase1CachedList_def, List.length_map]

/-- Strictly causal uncoded Phase-1 encoder: transmits the next uncoded bit indexed by the number
of past non-Topology-$D$ slots, and `0` once `k₁` non-$D$ slots have occurred. -/
def phase1Encode (n₁ k₁ : ℕ) (u : Fin k₁ → ZMod 2) (t : Fin n₁)
    (hist : Fin t.val → ChannelState) : ZMod 2 :=
  if h : nonDCountPrefix hist < k₁ then u ⟨_, h⟩ else 0

lemma phase1Encode_def (n₁ k₁ : ℕ) (u : Fin k₁ → ZMod 2) (t : Fin n₁)
    (hist : Fin t.val → ChannelState) :
    phase1Encode n₁ k₁ u t hist = if h : nonDCountPrefix hist < k₁ then u ⟨_, h⟩ else 0 := by rfl

/-- Evaluates a message/mask-dependent Phase-1 encoder on fixed `(W, E)` as a fixed-vector
Phase-1 encoder inside `stage1RxTrajectory`. -/
theorem stage1RxTrajectory_phase1Encode {n₁ k₁ : ℕ} {m : Fin 2 → ℕ}
    (uFun : ∀ j, (Fin (m j) → ZMod 2) → (Fin (m j) → ZMod 2) → Fin k₁ → ZMod 2)
    (W E : ∀ j, Fin (m j) → ZMod 2) (G₁ : Fin n₁ → ChannelState) (i : Fin 2) :
    stage1RxTrajectory n₁ (fun j t w e hist ↦ phase1Encode n₁ k₁ (uFun j w e) t hist) W E G₁ i =
      stage1RxTrajectory n₁ (fun j t _ _ hist ↦ phase1Encode n₁ k₁ (uFun j (W j) (E j)) t hist)
        W E G₁ i :=
  stage1RxTrajectory_congr n₁ _ fun _ _ ↦ rfl

/-- Receiver-side extraction of received symbols during state-`g₀` slots among the first `k₁`
non-$D$ slots of Phase 1. -/
def rxPhase1StateBits {n₁ : ℕ} (G₁ : Fin n₁ → ChannelState) (Y : Fin n₁ → ZMod 2)
    (k₁ : ℕ) (g₀ : ChannelState) : List (ZMod 2) :=
  ((phase1PrefixSlots G₁ k₁).filter (fun t ↦ decide (G₁ t = g₀))).map Y

lemma rxPhase1StateBits_def {n₁ : ℕ} (G₁ : Fin n₁ → ChannelState) (Y : Fin n₁ → ZMod 2)
    (k₁ : ℕ) (g₀ : ChannelState) :
    rxPhase1StateBits G₁ Y k₁ g₀ =
      ((phase1PrefixSlots G₁ k₁).filter (fun t ↦ decide (G₁ t = g₀))).map Y := by rfl
@[simp, grind =] lemma length_rxPhase1StateBits {n₁ : ℕ} (G₁ : Fin n₁ → ChannelState)
    (Y : Fin n₁ → ZMod 2) (k₁ : ℕ) (g₀ : ChannelState) :
    (rxPhase1StateBits G₁ Y k₁ g₀).length = phase1StateCount G₁ k₁ g₀ := by
  rw [rxPhase1StateBits_def, List.length_map, phase1StateCount_def]

/-- Receiver-side extraction of the ordered list of cached bits from an erasure-cache output. -/
def rxPhase1CachedList {m_other : ℕ} (cache : Fin m_other → Option (ZMod 2)) : List (ZMod 2) :=
  (cachedIndices (cacheMaskOfOutput cache)).map (fun ℓ ↦ (cache ℓ).getD 0)

lemma rxPhase1CachedList_def {m_other : ℕ} (cache : Fin m_other → Option (ZMod 2)) :
    rxPhase1CachedList cache =
      (cachedIndices (cacheMaskOfOutput cache)).map (fun ℓ ↦ (cache ℓ).getD 0) := by rfl

/-- Applying `rxPhase1CachedList` to receiver `i`'s cache side-information recovers the exact
cached bit list `phase1CachedList` of the other user. -/
theorem rxPhase1CachedList_cacheSideInfo {n : ℕ} {m : Fin 2 → ℕ} (ω : CodeSample n m) (i : Fin 2) :
    rxPhase1CachedList (cacheSideInfo ω (otherUser i)) =
      phase1CachedList (ω.1 (otherUser i)) (ω.2.1 (otherUser i)) := by
  rw [rxPhase1CachedList_def, phase1CachedList_def, cacheSideInfo_def,
    cacheMaskOfOutput_cacheOutput]
  refine List.map_congr_left fun ℓ hℓ ↦ ?_
  rw [cacheOutput_eq_some_of_eq_one _ _ ((mem_cachedIndices_iff _ ℓ).1 hℓ)]; rfl

/-- Exact Phase-1 extraction on Topology-$C$ (direct-only) slots: receiver `i` observes its own
coded bits `phase1StateBits G₁ k₁ (u i) topologyC`. -/
theorem rxPhase1StateBits_topologyC {n₁ k₁ : ℕ} {m : Fin 2 → ℕ}
    (u : ∀ _ : Fin 2, Fin k₁ → ZMod 2) (W E : ∀ i, Fin (m i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (i : Fin 2) :
    rxPhase1StateBits G₁
        (stage1RxTrajectory n₁ (fun j t _ _ hist ↦ phase1Encode n₁ k₁ (u j) t hist) W E G₁ i)
        k₁ topologyC =
      phase1StateBits G₁ k₁ (u i) topologyC := by
  rw [rxPhase1StateBits_def, phase1StateBits_def]
  refine List.map_congr_left fun t ht ↦ ?_
  have hGt : G₁ t = topologyC := by simpa using (List.mem_filter.1 ht).2
  rw [stage1RxTrajectory_apply, hGt, receivedSignal_topologyC, phase1Encode_def]

/-- Exact Phase-1 extraction on Topology-$B$ (cross-only) slots: receiver `i` observes the other
user's coded bits `phase1StateBits G₁ k₁ (u (otherUser i)) topologyB`. -/
theorem rxPhase1StateBits_topologyB {n₁ k₁ : ℕ} {m : Fin 2 → ℕ}
    (u : ∀ _ : Fin 2, Fin k₁ → ZMod 2) (W E : ∀ i, Fin (m i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (i : Fin 2) :
    rxPhase1StateBits G₁
        (stage1RxTrajectory n₁ (fun j t _ _ hist ↦ phase1Encode n₁ k₁ (u j) t hist) W E G₁ i)
        k₁ topologyB =
      phase1StateBits G₁ k₁ (u (otherUser i)) topologyB := by
  rw [rxPhase1StateBits_def, phase1StateBits_def]
  refine List.map_congr_left fun t ht ↦ ?_
  have hGt : G₁ t = topologyB := by simpa using (List.mem_filter.1 ht).2
  rw [stage1RxTrajectory_apply, hGt, receivedSignal_topologyB, phase1Encode_def]

private lemma zipWith_map_map {α β γ δ : Type*} (op : β → γ → δ) (f : α → β) (g : α → γ)
    (L : List α) : List.zipWith op (L.map f) (L.map g) = L.map (fun x ↦ op (f x) (g x)) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Exact Phase-1 extraction on Topology-$A$ (full interference) slots: receiver `i` observes the
componentwise $\mathbb{F}_2$ XOR of both users' Topology-$A$ bit lists. -/
theorem rxPhase1StateBits_topologyA {n₁ k₁ : ℕ} {m : Fin 2 → ℕ}
    (u : ∀ _ : Fin 2, Fin k₁ → ZMod 2) (W E : ∀ i, Fin (m i) → ZMod 2)
    (G₁ : Fin n₁ → ChannelState) (i : Fin 2) :
    rxPhase1StateBits G₁
        (stage1RxTrajectory n₁ (fun j t _ _ hist ↦ phase1Encode n₁ k₁ (u j) t hist) W E G₁ i)
        k₁ topologyA =
      List.zipWith (· + ·) (phase1StateBits G₁ k₁ (u 0) topologyA)
        (phase1StateBits G₁ k₁ (u 1) topologyA) := by
  rw [rxPhase1StateBits_def, phase1StateBits_def, phase1StateBits_def, zipWith_map_map]
  refine List.map_congr_left fun t ht ↦ ?_
  have hGt : G₁ t = topologyA := by simpa using (List.mem_filter.1 ht).2
  rw [stage1RxTrajectory_apply, hGt, receivedSignal_topologyA_eq_add, phase1Encode_def,
    phase1Encode_def]

/-- Right $\mathbb{F}_2$ XOR cancellation on equal-length bit lists: `(a ⊕ b) ⊕ b = a`. -/
theorem zipWith_add_cancel_right {a b : List (ZMod 2)} (hlen : a.length = b.length) :
    List.zipWith (· + ·) (List.zipWith (· + ·) a b) b = a := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.cons.injEq]
      exact ⟨(by decide : ∀ u v : ZMod 2, u + v + v = u) x y, ih (by simpa using hlen)⟩

/-- Left $\mathbb{F}_2$ XOR cancellation on equal-length bit lists: `(a ⊕ b) ⊕ a = b`. -/
theorem zipWith_add_cancel_left {a b : List (ZMod 2)} (hlen : a.length = b.length) :
    List.zipWith (· + ·) (List.zipWith (· + ·) a b) a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.cons.injEq]
      exact ⟨(by decide : ∀ u v : ZMod 2, u + v + u = v) x y, ih (by simpa using hlen)⟩

private lemma getD_idxOf_of_take_eq_map {α : Type*} [DecidableEq α]
    {L : List α} {f : α → ZMod 2} {bits : List (ZMod 2)}
    (htake : bits.take L.length = L.map f) {x : α} (hx : x ∈ L) :
    bits.getD (L.idxOf x) 0 = f x := by
  have hidx : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
  have hlen : L.length ≤ bits.length := by
    have h1 := congrArg List.length htake
    rw [List.length_take, List.length_map] at h1; omega
  have hget : (bits.take L.length)[L.idxOf x]'(by rw [List.length_take]; omega) =
      (L.map f)[L.idxOf x]'(by rw [List.length_map]; exact hidx) := by simp_rw [htake]
  rw [List.getElem_take, List.getElem_map, List.getElem_idxOf] at hget
  simp [List.getElem?_eq_getElem (hidx.trans_le hlen), hget]

/-- Reconstructs the length-`k₁` Phase-1 uncoded vector from the three per-topology bit lists
`bitsA`, `bitsB`, `bitsC` by placing each bit at its original non-$D$ slot position. -/
def reconstructPhase1Vec {n₁ : ℕ} (G₁ : Fin n₁ → ChannelState) (k₁ : ℕ)
    (bitsA bitsB bitsC : List (ZMod 2)) : Fin k₁ → ZMod 2 :=
  fun r ↦ match (nonDSlots G₁)[r.val]? with
    | none => 0
    | some t =>
      if G₁ t = topologyA then
        bitsA.getD (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyA))).idxOf t)
          0
      else if G₁ t = topologyB then
        bitsB.getD (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyB))).idxOf t)
          0
      else
        bitsC.getD (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyC))).idxOf t)
          0

lemma reconstructPhase1Vec_def {n₁ : ℕ} (G₁ : Fin n₁ → ChannelState) (k₁ : ℕ)
    (bitsA bitsB bitsC : List (ZMod 2)) :
    reconstructPhase1Vec G₁ k₁ bitsA bitsB bitsC = fun r ↦ match (nonDSlots G₁)[r.val]? with
      | none => 0
      | some t =>
        if G₁ t = topologyA then
          bitsA.getD
            (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyA))).idxOf t) 0
        else if G₁ t = topologyB then
          bitsB.getD
            (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyB))).idxOf t) 0
        else
          bitsC.getD
            (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyC))).idxOf t) 0 :=
  by rfl

@[simp, grind =] lemma reconstructPhase1Vec_apply {n₁ : ℕ} (G₁ : Fin n₁ → ChannelState) (k₁ : ℕ)
    (bitsA bitsB bitsC : List (ZMod 2)) (r : Fin k₁) :
    reconstructPhase1Vec G₁ k₁ bitsA bitsB bitsC r = match (nonDSlots G₁)[r.val]? with
      | none => 0
      | some t =>
        if G₁ t = topologyA then
          bitsA.getD
            (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyA))).idxOf t) 0
        else if G₁ t = topologyB then
          bitsB.getD
            (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyB))).idxOf t) 0
        else
          bitsC.getD
            (((phase1PrefixSlots G₁ k₁).filter (fun s ↦ decide (G₁ s = topologyC))).idxOf t) 0 :=
  by rfl

/-- Exact reconstruction of a length-`k₁` Phase-1 vector `u` from prefixes of its Topology $A$,
$B$, and $C$ bit lists whenever at least `k₁` non-$D$ slots occur in `G₁`. -/
theorem reconstructPhase1Vec_eq {n₁ k₁ : ℕ} {G₁ : Fin n₁ → ChannelState} {u : Fin k₁ → ZMod 2}
    {bitsA bitsB bitsC : List (ZMod 2)} (hk₁ : k₁ ≤ totalNonD G₁)
    (hSupp : ∀ t : Fin n₁,
      G₁ t = topologyA ∨ G₁ t = topologyB ∨ G₁ t = topologyC ∨ G₁ t = topologyD)
    (hA : bitsA.take (phase1StateCount G₁ k₁ topologyA) = phase1StateBits G₁ k₁ u topologyA)
    (hB : bitsB.take (phase1StateCount G₁ k₁ topologyB) = phase1StateBits G₁ k₁ u topologyB)
    (hC : bitsC.take (phase1StateCount G₁ k₁ topologyC) = phase1StateBits G₁ k₁ u topologyC) :
    reconstructPhase1Vec G₁ k₁ bitsA bitsB bitsC = u := by
  funext r; rw [reconstructPhase1Vec_apply]
  have hr : r.val < (nonDSlots G₁).length := by
    rw [length_nonDSlots]; exact lt_of_lt_of_le r.isLt hk₁
  rw [List.getElem?_eq_getElem hr]
  set t : Fin n₁ := (nonDSlots G₁)[r.val]'hr
  have hmem_prefix : t ∈ phase1PrefixSlots G₁ k₁ := by
    rw [phase1PrefixSlots_def]
    have hlt : r.val < ((nonDSlots G₁).take k₁).length := by
      rw [List.length_take]; exact lt_min r.isLt hr
    have heq : ((nonDSlots G₁).take k₁)[r.val]'hlt = t := by rw [List.getElem_take]
    rw [← heq]; exact List.getElem_mem hlt
  have hcnt := nonDCountPrefix_nonDSlots_getElem G₁ hr
  have hfu : (if h : nonDCountPrefix (causalPrefix G₁ t) < k₁ then u ⟨_, h⟩ else 0) = u r := by
    have hlt : nonDCountPrefix (causalPrefix G₁ t) < k₁ := by rw [hcnt.1]; exact r.isLt
    simp only [hlt, ↓reduceDIte]; congr 1; exact Fin.ext hcnt.1
  rw [phase1StateCount_def, phase1StateBits_def] at hA hB hC
  rcases hSupp t with htA | htB | htC | htD
  · simp only [htA, ↓reduceIte]
    exact (getD_idxOf_of_take_eq_map hA (List.mem_filter.2 ⟨hmem_prefix, by simp [htA]⟩)).trans hfu
  · simp only [htB, topologyA_ne_topologyB.symm, ↓reduceIte]
    exact (getD_idxOf_of_take_eq_map hB (List.mem_filter.2 ⟨hmem_prefix, by simp [htB]⟩)).trans hfu
  · simp only [htC, topologyA_ne_topologyC.symm, topologyB_ne_topologyC.symm, ↓reduceIte]
    exact (getD_idxOf_of_take_eq_map hC (List.mem_filter.2 ⟨hmem_prefix, by simp [htC]⟩)).trans hfu
  · exact absurd htD hcnt.2

/-- Reconstructs a full $m_i$-bit message vector from its uncached and cached bit lists according
to the cache mask `e`. -/
def reconstructFullMsg {m_i : ℕ} (e : Fin m_i → ZMod 2)
    (uncachedBits cachedBits : List (ZMod 2)) : Fin m_i → ZMod 2 :=
  fun ℓ ↦ if e ℓ = 0 then uncachedBits.getD ((uncachedIndices e).idxOf ℓ) 0
    else cachedBits.getD ((cachedIndices e).idxOf ℓ) 0

lemma reconstructFullMsg_def {m_i : ℕ} (e : Fin m_i → ZMod 2)
    (uncachedBits cachedBits : List (ZMod 2)) :
    reconstructFullMsg e uncachedBits cachedBits = fun ℓ ↦
      if e ℓ = 0 then uncachedBits.getD ((uncachedIndices e).idxOf ℓ) 0
      else cachedBits.getD ((cachedIndices e).idxOf ℓ) 0 := by rfl
@[simp, grind =] lemma reconstructFullMsg_apply {m_i : ℕ} (e : Fin m_i → ZMod 2)
    (uncachedBits cachedBits : List (ZMod 2)) (ℓ : Fin m_i) :
    reconstructFullMsg e uncachedBits cachedBits ℓ =
      if e ℓ = 0 then uncachedBits.getD ((uncachedIndices e).idxOf ℓ) 0
      else cachedBits.getD ((cachedIndices e).idxOf ℓ) 0 := by rfl

/-- Exact full-message reconstruction whenever prefixes of `uncachedBits` and `cachedBits` match
`(uncachedIndices e).map w` and `(cachedIndices e).map w`. -/
theorem reconstructFullMsg_eq {m_i : ℕ} (e w : Fin m_i → ZMod 2)
    {uncachedBits cachedBits : List (ZMod 2)}
    (hU : uncachedBits.take (uncachedIndices e).length = (uncachedIndices e).map w)
    (hC : cachedBits.take (cachedIndices e).length = (cachedIndices e).map w) :
    reconstructFullMsg e uncachedBits cachedBits = w := by
  funext ℓ; rw [reconstructFullMsg_apply]
  rcases mem_uncached_or_cached e ℓ with h0 | h1
  · simp only [h0, ↓reduceIte]
    exact getD_idxOf_of_take_eq_map hU ((mem_uncachedIndices_iff e ℓ).2 h0)
  · have hne : e ℓ ≠ 0 := by rw [h1]; decide
    simp only [hne, ↓reduceIte]
    exact getD_idxOf_of_take_eq_map hC ((mem_cachedIndices_iff e ℓ).2 h1)

end Phase1Codec

/-! ### Section 3: Asymptotic Chebyshev and $2^k / 2^c$ error-decay wrappers -/

section AsymptoticDecay

/-- Chebyshev $O(m^{-1/3})$ decay wrapper for an $O(m^{2/3})$ deviation threshold. -/
theorem tendsto_linear_div_sq_rpow_two_thirds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (a * (m : ℝ) + b * (m : ℝ) ^ ((2 : ℝ) / 3) + 1) / (4 * ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 2))
      Filter.atTop (nhds 0) := by
  have hrpow : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hdom : Filter.Tendsto
      (fun m : ℕ ↦ ((a + b + 1) / 4) * (m : ℝ) ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) := by
    simpa using hrpow.const_mul ((a + b + 1) / 4)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ div_nonneg (by positivity)
    (by positivity)) ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h23_le : (m : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hnum_le : a * (m : ℝ) + b * (m : ℝ) ^ ((2 : ℝ) / 3) + 1 ≤ (a + b + 1) * (m : ℝ) := by
    nlinarith
  have hden_eq : ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (m : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hsplit : (m : ℝ) / (m : ℝ) ^ ((4 : ℝ) / 3) = (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show -(1 / 3 : ℝ) = 1 - (4 : ℝ) / 3 by norm_num, Real.rpow_sub hm_pos, Real.rpow_one]
  calc (a * (m : ℝ) + b * (m : ℝ) ^ ((2 : ℝ) / 3) + 1) / (4 * ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 2)
      ≤ ((a + b + 1) * (m : ℝ)) / (4 * (m : ℝ) ^ ((4 : ℝ) / 3)) := by
        rw [hden_eq]; exact div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = ((a + b + 1) / 4) * ((m : ℝ) / (m : ℝ) ^ ((4 : ℝ) / 3)) := by ring
    _ = ((a + b + 1) / 4) * (m : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hsplit]

private lemma tendsto_rpow_two_thirds_sub_atTop {α : ℝ} (hα : 0 < α) (d : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ α * (m : ℝ) ^ ((2 : ℝ) / 3) - d) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ α * (m : ℝ) ^ ((2 : ℝ) / 3)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hα
  simpa only [sub_eq_add_neg] using h1.atTop_add (tendsto_const_nhds (x := -d))

/-- Exponential vanishing of $2^{k_1(m)} (2^{k_2(m)} - 1) / 2^{c(m)}$ whenever
$c(m) - (k_1(m) + k_2(m)) \to \infty$. -/
theorem tendsto_two_pow_mul_sub_one_div_two_pow_linear (k₁ k₂ c : ℕ → ℕ)
    (h : Filter.Tendsto (fun m ↦ (c m : ℝ) - ((k₁ m : ℝ) + (k₂ m : ℝ)))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m ↦ ((2 : ℝ) ^ (k₁ m) * ((2 : ℝ) ^ (k₂ m) - 1)) / (2 : ℝ) ^ (c m))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun m ↦ div_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast Nat.one_le_two_pow)))
      (by positivity)) (fun m ↦ ?_)
    (tendsto_two_pow_sub_one_div_two_pow_linear (fun m ↦ k₁ m + k₂ m) c
      (by simpa only [Nat.cast_add] using h))
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k₁ m) := by exact_mod_cast Nat.one_le_two_pow
  rw [pow_add]; linarith

/-- Exponential vanishing of $(2^{k(m)} - 1) / 2^{c(m)}$ under a margin
$\alpha m^{2/3} - 2 \le c(m) - k(m)$. -/
theorem tendsto_two_pow_sub_one_div_two_pow_of_rpow_margin (k c : ℕ → ℕ) {α : ℝ} (hα : 0 < α)
    (hm : ∀ᶠ m : ℕ in Filter.atTop, α * (m : ℝ) ^ ((2 : ℝ) / 3) - 2 ≤ (c m : ℝ) - (k m : ℝ)) :
    Filter.Tendsto (fun m ↦ ((2 : ℝ) ^ (k m) - 1) / (2 : ℝ) ^ (c m)) Filter.atTop (nhds 0) :=
  tendsto_two_pow_sub_one_div_two_pow_linear k c
    (Filter.tendsto_atTop_mono' Filter.atTop hm (tendsto_rpow_two_thirds_sub_atTop hα 2))

/-- Exponential vanishing of $(2^{k_1(m)} - 1)(2^{k_2(m)} - 1) / 2^{c(m)}$ under a margin
$\alpha m^{2/3} - 2 \le c(m) - (k_1(m) + k_2(m))$. -/
theorem tendsto_two_pow_prod_div_two_pow_of_rpow_margin (k₁ k₂ c : ℕ → ℕ) {α : ℝ} (hα : 0 < α)
    (hm : ∀ᶠ m : ℕ in Filter.atTop,
      α * (m : ℝ) ^ ((2 : ℝ) / 3) - 2 ≤ (c m : ℝ) - ((k₁ m : ℝ) + (k₂ m : ℝ))) :
    Filter.Tendsto
      (fun m ↦ (((2 : ℝ) ^ (k₁ m) - 1) * ((2 : ℝ) ^ (k₂ m) - 1)) / (2 : ℝ) ^ (c m))
      Filter.atTop (nhds 0) :=
  tendsto_two_pow_prod_div_two_pow_linear k₁ k₂ c
    (Filter.tendsto_atTop_mono' Filter.atTop hm (tendsto_rpow_two_thirds_sub_atTop hα 2))

/-- Exponential vanishing of $2^{k_1(m)} (2^{k_2(m)} - 1) / 2^{c(m)}$ under a margin
$\alpha m^{2/3} - 2 \le c(m) - (k_1(m) + k_2(m))$. -/
theorem tendsto_two_pow_mul_sub_one_div_two_pow_of_rpow_margin (k₁ k₂ c : ℕ → ℕ) {α : ℝ}
    (hα : 0 < α)
    (hm : ∀ᶠ m : ℕ in Filter.atTop,
      α * (m : ℝ) ^ ((2 : ℝ) / 3) - 2 ≤ (c m : ℝ) - ((k₁ m : ℝ) + (k₂ m : ℝ))) :
    Filter.Tendsto
      (fun m ↦ ((2 : ℝ) ^ (k₁ m) * ((2 : ℝ) ^ (k₂ m) - 1)) / (2 : ℝ) ^ (c m))
      Filter.atTop (nhds 0) :=
  tendsto_two_pow_mul_sub_one_div_two_pow_linear k₁ k₂ c
    (Filter.tendsto_atTop_mono' Filter.atTop hm (tendsto_rpow_two_thirds_sub_atTop hα 2))

end AsymptoticDecay

end Papers.arxiv_2104_13556

end
